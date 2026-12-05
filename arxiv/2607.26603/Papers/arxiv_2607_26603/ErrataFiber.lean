module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiao Tang, "Holder regularity of Hartman-Grobman theorem on vector bundle", arXiv:2607.26603,
https://arxiv.org/abs/2607.26603. Original paper copyright (c) 2026 Xiao Tang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Papers.arxiv_2607_26603.JointWitness
public import TauCeti.Geometry.Manifold.Instances.Comap
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic

/-!
# Fiber-Direction and Smooth Zero-Section Counterexamples for `arXiv:2607.26603`

This module provides compiling counterexamples on genuine compact bases and vector bundles for
the fiber-direction and smooth local statement discrepancies in `arXiv:2607.26603`:

- `erratum1_sup_bound_counterexample`: replacing the fiberwise lower bound by
  `ℓ ≤ sup_x ‖A_x‖ ≤ L` (Section 1, line 208) admits `α` in the predicted exponent interval with
  no bounded fiberwise `α`-Hölder conjugacy.
- `erratum1_degenerate_splitting_nonpos_ratio`: when `P = 0` (trivial stable subbundle),
  `ℓ = L > 1 > τ` satisfies all standing assumptions yet gives `log (τ + δ) / log (ℓ - δ) < 0`.
- `erratum4_nonzero_zeroSection_smooth_counterexample`: on the compact smooth Riemannian circle
  `SmoothRiemCircle` and `C^2` vector bundle `Bundle.Trivial SmoothRiemCircle ℝ`, the `C^2`
  bundle diffeomorphism `F(x, v) = (x, 2v + 1)` covering `id` has hyperbolic fiberwise derivative
  `A(x, v) = (x, 2v)` along the zero section, yet admits no zero-section-preserving local
  topological conjugacy to `A` near the zero section because `F(0_x) ≠ 0_{f(x)}`.

All declarations live in `namespace Papers.arxiv_2607_26603`.

## Main declarations

- `erratum1A`, `erratum1Phi`, `erratum1_sup_bound_counterexample`,
  `erratum1_degenerate_splitting_nonpos_ratio`
- `SmoothRiemCircle`, `erratum4Diffeo`, `erratum4_nonzero_zeroSection_smooth_counterexample`

## Source correspondence

- Section 1 (`arXiv:2607.26603`, lines 207–237): unnumbered two-sided bound (line 208),
  Eq. `(1.6)`, and Theorem 1.
- Section 1 & Section 4 (`arXiv:2607.26603`, lines 284–286, 913–915, 952): Theorem 3 and the
  implicit hypothesis `F(O_x) = O_{f(x)}`.
-/

@[expose] public section

open Bundle Filter Function Manifold MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2607_26603

noncomputable section

section Erratum1Defs

/-- Hyperbolic bundle automorphism `(u, s) ↦ (4u, s/4)` for the operator-norm counterexample. -/
def erratum1A (x : AddCircle (1 : ℝ)) :
    Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)) x ≃L[ℝ]
      Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)) x :=
  diag2CLE 4 (1 / 4) (by norm_num) (by norm_num)

/-- Perturbation `(u, s) ↦ (0, -(6/25) * clampUnit s)` for the operator-norm counterexample. -/
def erratum1Phi (x : AddCircle (1 : ℝ))
    (v : Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)) x) :
    Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)) x :=
  vec2 0 (-(6 / 25 : ℝ) * clampUnit (v 1))

end Erratum1Defs

section Erratum1Proof

private lemma log_ratio_erratum1_left :
    (7 / 20 : ℝ) < Real.log (1 / 4 + 3 / 10) / Real.log (1 / 2 - 3 / 10) := by
  have h1 : (1 / 4 + 3 / 10 : ℝ) = (20 / 11 : ℝ)⁻¹ := by norm_num
  have h2 : (1 / 2 - 3 / 10 : ℝ) = (5 : ℝ)⁻¹ := by norm_num
  rw [h1, h2, Real.log_inv, Real.log_inv, neg_div_neg_eq]
  rw [lt_div_iff₀ (Real.log_pos (by norm_num)), div_mul_eq_mul_div, div_lt_iff₀ (by norm_num)]
  have hlogpow := Real.log_lt_log (by positivity) (by norm_num : (5 : ℝ) ^ 7 < (20 / 11 : ℝ) ^ 20)
  rw [Real.log_pow, Real.log_pow] at hlogpow; push_cast at hlogpow; linarith

private lemma log_ratio_erratum1_right :
    (7 / 20 : ℝ) < Real.log ((1 - 3 / 10) / (1 / 4)) / Real.log (4 + 3 / 10) := by
  rw [lt_div_iff₀ (Real.log_pos (by norm_num)), div_mul_eq_mul_div, div_lt_iff₀ (by norm_num)]
  have hlogpow := Real.log_lt_log (by positivity)
    (by norm_num : (4 + 3 / 10 : ℝ) ^ 7 < ((1 - 3 / 10) / (1 / 4) : ℝ) ^ 20)
  rw [Real.log_pow, Real.log_pow] at hlogpow; push_cast at hlogpow; linarith

private lemma erratum1_iter (n : ℕ) :
    ((fun v : EuclideanSpace ℝ (Fin 2) ↦ erratum1A 0 v + erratum1Phi 0 v)^[n])
      (vec2 0 1) = vec2 0 ((100 : ℝ)⁻¹ ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hclamp : clampUnit ((100 : ℝ)⁻¹ ^ n) = (100 : ℝ)⁻¹ ^ n := by
      rw [clampUnit_def, min_eq_right (pow_le_one₀ (by norm_num) (by norm_num)),
        max_eq_right (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 100⁻¹) n])]
    simp only [erratum1A, diag2CLE_apply, vec2_zero, mul_zero, erratum1Phi, vec2_one, hclamp,
      vec2_add]
    congr 1 <;> ring

private lemma erratum1_fiber_sup_eq (x : AddCircle (1 : ℝ)) :
    (⨆ v ∈ {v : EuclideanSpace ℝ (Fin 2) | maxCoordNorm v ≤ 1},
      maxCoordNorm (erratum1A x v)) = 4 := by
  have hle : ∀ v ∈ {v : EuclideanSpace ℝ (Fin 2) | maxCoordNorm v ≤ 1},
      maxCoordNorm (erratum1A x v) ≤ 4 := fun v hv ↦ by
    simp only [Set.mem_ofPred_eq, maxCoordNorm_def] at hv
    simp only [maxCoordNorm_def, erratum1A, diag2CLE_apply, vec2_zero, vec2_one, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact max_le (by linarith [(le_max_left _ _).trans hv])
      (by linarith [(le_max_right _ _).trans hv])
  have hle_val : ∀ v : EuclideanSpace ℝ (Fin 2),
      (⨆ (_ : v ∈ {v : EuclideanSpace ℝ (Fin 2) | maxCoordNorm v ≤ 1}),
        maxCoordNorm (erratum1A x v)) ≤ 4 := fun v ↦ by
    by_cases hv : v ∈ {v : EuclideanSpace ℝ (Fin 2) | maxCoordNorm v ≤ 1}
    · simp only [hv, ciSup_pos]; exact hle v hv
    · simp [hv]
  apply le_antisymm
  · exact ciSup_le hle_val
  · have hbdd : BddAbove (Set.range fun v : EuclideanSpace ℝ (Fin 2) ↦
        ⨆ (_ : v ∈ {v : EuclideanSpace ℝ (Fin 2) | maxCoordNorm v ≤ 1}),
          maxCoordNorm (erratum1A x v)) := ⟨4, by rintro _ ⟨v, rfl⟩; exact hle_val v⟩
    refine le_trans ?_ (le_ciSup hbdd (vec2 1 0))
    have hv₀ : vec2 1 0 ∈ {v : EuclideanSpace ℝ (Fin 2) | maxCoordNorm v ≤ 1} := by
      simp [maxCoordNorm_def]
    rw [ciSup_pos hv₀]; simp [erratum1A, maxCoordNorm_def]

private lemma erratum1_opNorm_eq : ‖(erratum1A 0).toContinuousLinearMap‖ = 4 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
    simp only [ContinuousLinearEquiv.coe_coe, erratum1A, diag2CLE_apply, norm_vec2]; rw [norm_eucl2]
    calc √((4 * v 0) ^ 2 + (1 / 4 * v 1) ^ 2)
        ≤ √(16 * (v 0 ^ 2 + v 1 ^ 2)) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])
      _ = 4 * √(v 0 ^ 2 + v 1 ^ 2) := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_mul (sq_nonneg 4),
            Real.sqrt_sq (by norm_num)]
  · have h1 := ContinuousLinearMap.le_opNorm (erratum1A 0).toContinuousLinearMap (vec2 1 0)
    have hn1 : ‖vec2 1 0‖ = 1 := by simp [norm_vec2]
    have hn2 : ‖(erratum1A 0).toContinuousLinearMap (vec2 1 0)‖ = 4 := by
      simp [erratum1A, norm_vec2]
    rw [hn1, hn2, mul_one] at h1; exact h1

private lemma erratum1_isAdmissible :
    IsAdmissiblePerturbation (EuclideanSpace ℝ (Fin 2))
      (Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)))
      (Homeomorph.refl (AddCircle (1 : ℝ))) erratum1A (fun _ ↦ maxCoordNorm)
      (1 / 4) (1 / 2) (3 / 10) erratum1Phi := by
  refine isAdmissible_const_diag_second _ continuous_id 4 (1 / 4) (by norm_num) (by norm_num)
    (1 / 4) (1 / 2) (3 / 10) (6 / 25) (6 / 25) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun _ s ↦ -(6 / 25 : ℝ) * clampUnit s)
    (continuous_const.mul (continuous_const.max (continuous_const.min
      (continuous_trivial_coord 1))))
    (fun _ ↦ continuous_const.mul (continuous_const.max (continuous_const.min continuous_id)))
    ?_ ?_
  · intro _ s; rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6 / 25)]
    linarith [clampUnit_abs_le_one s]
  · intro _ s₁ s₂; rw [← mul_sub, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6 / 25)]
    exact mul_le_mul_of_nonneg_left (clampUnit_lipschitz s₁ s₂) (by norm_num)

/-- **Operator-norm vs fiberwise lower bound counterexample**: replacing the uniform fiberwise
lower bound `ℓ ‖v‖_x ≤ ‖A_x v‖_{f(x)}` with `ℓ ≤ sup_x ‖A_x‖ ≤ L` permits `A(u, s) = (4u, s/4)`
with `ℓ = 1/2`, `L = 4`, `τ = 1/4`, and `φ(u, s) = (0, -(6/25) clampUnit(s))` (`δ = 3/10`), where
`α = 7/20` lies strictly inside the predicted exponent interval yet no bounded fiberwise
`α`-Hölder conjugacy to `A` exists. -/
theorem erratum1_sup_bound_counterexample :
    IsHyperbolicBundleAutoWith (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)))
        (Homeomorph.refl (AddCircle (1 : ℝ))) erratum1A (fun _ ↦ projSecondCLM) 1 (1 / 4) ∧
      IsContinuousBundleNorm (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2))) (fun _ ↦ maxCoordNorm) ∧
      IsUniformlyEquivBundleNorms (Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)))
        (riemannianBundleNorm (Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2))))
        (fun _ ↦ maxCoordNorm) ∧
      IsMaxSplittingNorm
        (E := Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)))
        (fun _ ↦ projSecondCLM) (fun _ ↦ maxCoordNorm) ∧
      IsAdaptedBundleNorm (Homeomorph.refl (AddCircle (1 : ℝ))) erratum1A
        (fun _ ↦ projSecondCLM) (fun _ ↦ maxCoordNorm) (1 / 4) ∧
      ((0 : ℝ) < 1 / 2 ∧
        (1 / 2 : ℝ) ≤ sSup (Set.range fun x : AddCircle (1 : ℝ) ↦
          (⨆ v ∈ {v : EuclideanSpace ℝ (Fin 2) | maxCoordNorm v ≤ 1},
            maxCoordNorm (erratum1A x v))) ∧
        sSup (Set.range fun x : AddCircle (1 : ℝ) ↦
          (⨆ v ∈ {v : EuclideanSpace ℝ (Fin 2) | maxCoordNorm v ≤ 1},
            maxCoordNorm (erratum1A x v))) ≤ 4) ∧
      ((0 : ℝ) < 1 / 2 ∧
        (1 / 2 : ℝ) ≤ ‖(erratum1A 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ]
          EuclideanSpace ℝ (Fin 2))‖ ∧
        ‖(erratum1A 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ 4) ∧
      IsAdmissiblePerturbation (EuclideanSpace ℝ (Fin 2))
        (Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)))
        (Homeomorph.refl (AddCircle (1 : ℝ))) erratum1A (fun _ ↦ maxCoordNorm)
        (1 / 4) (1 / 2) (3 / 10) erratum1Phi ∧
      ((0 : ℝ) < 7 / 20 ∧
        (7 / 20 : ℝ) < Real.log (1 / 4 + 3 / 10) / Real.log (1 / 2 - 3 / 10) ∧
        (7 / 20 : ℝ) < Real.log ((1 - 3 / 10) / (1 / 4)) / Real.log (4 + 3 / 10)) ∧
      ¬ ∃ (H : TotalSpace (EuclideanSpace ℝ (Fin 2))
            (Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2))) ≃ₜ
          TotalSpace (EuclideanSpace ℝ (Fin 2))
            (Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2))))
        (h : ∀ x : AddCircle (1 : ℝ),
          Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)) x →
            Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)) x)
        (M : ℝ),
        (∀ x v, H ⟨x, v⟩ = ⟨x, v + h x v⟩) ∧
        IsConjugacyOverId (Homeomorph.refl (AddCircle (1 : ℝ)))
          (fun x v ↦ erratum1A x v + erratum1Phi x v) (fun x v ↦ erratum1A x v)
          (fun x v ↦ v + h x v) ∧
        IsFiberBounded (Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)))
          (fun _ ↦ maxCoordNorm) h ∧
        IsFiberHolder (Bundle.Trivial (AddCircle (1 : ℝ)) (EuclideanSpace ℝ (Fin 2)))
          (fun _ ↦ maxCoordNorm) M (7 / 20) h := by
  have hSupEq : sSup (Set.range fun x : AddCircle (1 : ℝ) ↦
      (⨆ v ∈ {v : EuclideanSpace ℝ (Fin 2) | maxCoordNorm v ≤ 1},
        maxCoordNorm (erratum1A x v))) = 4 := by
    simp_rw [erratum1_fiber_sup_eq]; rw [Set.range_const, csSup_singleton]
  have hOp := erratum1_opNorm_eq
  refine ⟨isHyperbolic_const_diag _ 4 (1 / 4) (by norm_num) (by norm_num) (1 / 4) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    isContinuousBundleNorm_maxCoord, maxCoordNorm_equiv_riemannian, isMaxSplittingNorm_maxCoord,
    isAdapted_const_diag _ 4 (1 / 4) (by norm_num) (by norm_num) (1 / 4) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num),
    ⟨by norm_num, by linarith, by linarith⟩, ⟨by norm_num, by linarith, by linarith⟩,
    erratum1_isAdmissible, ⟨by norm_num, log_ratio_erratum1_left, log_ratio_erratum1_right⟩, ?_⟩
  rintro ⟨H, h, M, hH, hconj, ⟨B, hbd⟩, _, _, hhold⟩
  rw [isConjugacyOverId_iff] at hconj
  let A₀ := erratum1A 0
  let G₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v ↦ A₀ v + erratum1Phi 0 v
  let H₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v ↦ v + h 0 v
  have hH₀_inj : Function.Injective H₀ := fun v₁ v₂ hv ↦ by
    have htot : H ⟨0, v₁⟩ = H ⟨0, v₂⟩ := by
      rw [hH 0 v₁, hH 0 v₂]
      exact congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (0 : AddCircle (1 : ℝ))) hv
    exact eq_of_heq (TotalSpace.ext_iff.mp (H.injective htot)).2
  have hconj₀ : ∀ v, H₀ (G₁ v) = A₀ (H₀ v) := fun v ↦ hconj 0 v
  have hG₁0 : G₁ 0 = 0 := by
    ext i; fin_cases i <;> simp [G₁, A₀, erratum1A, erratum1Phi, clampUnit_def]
  have hH₀0 : H₀ 0 = 0 := by
    have hfix : A₀ (H₀ 0) = H₀ 0 := (hconj₀ 0).symm.trans (by rw [hG₁0])
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hfix
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hfix
    simp only [A₀, erratum1A, diag2CLE_apply, vec2_zero, vec2_one] at h0 h1
    ext i; fin_cases i <;> (simp; linarith)
  have hh0 : h 0 0 = 0 := by simpa [H₀] using hH₀0
  have hiter_conj : ∀ n : ℕ, H₀ ((G₁^[n]) (vec2 0 1)) = (A₀^[n]) (H₀ (vec2 0 1)) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hconj₀, ih]
  have hA₀_iter : ∀ n : ℕ, ∀ w : EuclideanSpace ℝ (Fin 2),
      (A₀^[n]) w = vec2 (4 ^ n * w 0) ((4 : ℝ)⁻¹ ^ n * w 1) := fun n w ↦ by
    induction n with
    | zero => simpa using eq_vec2 w
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]; ext i; fin_cases i <;> simp [A₀, erratum1A] <;> ring
  have hu1 : (H₀ (vec2 0 1)) 0 = 0 := by
    refine pow_bounded_implies_zero (a := 4) (B := B) (by norm_num) fun n ↦ ?_
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (hiter_conj n)
    rw [hA₀_iter n, erratum1_iter n] at hc
    simp only [vec2_zero, H₀, PiLp.add_apply, zero_add] at hc
    have hnrm := hbd 0 ((G₁^[n]) (vec2 0 1)); rw [erratum1_iter n] at hnrm
    have habs : |(h 0 (vec2 0 ((100 : ℝ)⁻¹ ^ n))) 0| ≤ B := (le_max_left _ _).trans hnrm
    rw [hc, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at habs
    simpa [H₀] using habs
  have hs1_ne : (H₀ (vec2 0 1)) 1 ≠ 0 := fun hs1 ↦ by
    have hzero : H₀ (vec2 0 1) = 0 := by ext i; fin_cases i <;> simp [hu1, hs1]
    have hne : vec2 0 1 ≠ (0 : EuclideanSpace ℝ (Fin 2)) := fun hvec ↦ by
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hvec; simp at h1
    exact hne (hH₀_inj (hzero.trans hH₀0.symm))
  have hbound_n : ∀ n : ℕ, (4 : ℝ)⁻¹ ^ n * |(H₀ (vec2 0 1)) 1| ≤
      (1 + M) * ((100 : ℝ)⁻¹ ^ n) ^ (7 / 20 : ℝ) := fun n ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (hiter_conj n)
    rw [hA₀_iter n, erratum1_iter n] at hc; simp only [vec2_one] at hc
    have h1 : (4 : ℝ)⁻¹ ^ n * |(H₀ (vec2 0 1)) 1| = |(H₀ (vec2 0 ((100 : ℝ)⁻¹ ^ n))) 1| := by
      rw [hc, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹)]
    have h0_100 : 0 ≤ (100 : ℝ)⁻¹ ^ n := by positivity
    have h2 : |(H₀ (vec2 0 ((100 : ℝ)⁻¹ ^ n))) 1| ≤
        (100 : ℝ)⁻¹ ^ n + maxCoordNorm (h 0 (vec2 0 ((100 : ℝ)⁻¹ ^ n)) - h 0 0) := by
      simp only [H₀, PiLp.add_apply, vec2_one, hh0, sub_zero]
      have hb2 : |(h 0 (vec2 0 ((100 : ℝ)⁻¹ ^ n))) 1| ≤
          maxCoordNorm (h 0 (vec2 0 ((100 : ℝ)⁻¹ ^ n))) := le_max_right _ _
      exact (abs_add_le _ _).trans (add_le_add (by rw [abs_of_nonneg h0_100]) hb2)
    have h4 : maxCoordNorm (h 0 (vec2 0 ((100 : ℝ)⁻¹ ^ n)) - h 0 0) ≤
        M * ((100 : ℝ)⁻¹ ^ n) ^ (7 / 20 : ℝ) := by
      simpa [sub_zero, maxCoordNorm_def, abs_of_nonneg h0_100] using
        hhold 0 (vec2 0 ((100 : ℝ)⁻¹ ^ n)) 0
    have h5 : (100 : ℝ)⁻¹ ^ n ≤ ((100 : ℝ)⁻¹ ^ n) ^ (7 / 20 : ℝ) := by
      have hp0 : (0 : ℝ) < (100 : ℝ)⁻¹ ^ n := by positivity
      calc (100 : ℝ)⁻¹ ^ n = ((100 : ℝ)⁻¹ ^ n) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((100 : ℝ)⁻¹ ^ n) ^ (7 / 20 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hp0 (pow_le_one₀ (by norm_num) (by norm_num))
              (by norm_num)
    linarith
  have hcontra : ∀ m : ℕ, ((10 ^ 7 / 4 ^ 10 : ℝ)) ^ m * |(H₀ (vec2 0 1)) 1| ≤ 1 + M := fun m ↦ by
    have hb := hbound_n (10 * m)
    have hpow4 : (4 : ℝ)⁻¹ ^ (10 * m) = ((4 ^ 10 : ℝ)⁻¹) ^ m := by rw [pow_mul, inv_pow]
    have hpow100 : ((100 : ℝ)⁻¹ ^ (10 * m)) ^ (7 / 20 : ℝ) = ((10 ^ 7 : ℝ)⁻¹) ^ m := by
      have h100 : (100 : ℝ)⁻¹ ^ (10 * m) = (10 : ℝ)⁻¹ ^ (20 * m) := by
        rw [show (100 : ℝ)⁻¹ = (10 : ℝ)⁻¹ ^ 2 by norm_num, ← pow_mul]; congr 1; ring
      rw [h100, ← Real.rpow_natCast (10 : ℝ)⁻¹ (20 * m),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ (10 : ℝ)⁻¹)]
      have hexp : ((20 * m : ℕ) : ℝ) * (7 / 20 : ℝ) = ((7 * m : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast, pow_mul, inv_pow]
    rw [hpow4, hpow100] at hb
    calc ((10 ^ 7 / 4 ^ 10 : ℝ)) ^ m * |(H₀ (vec2 0 1)) 1|
        = (((4 ^ 10 : ℝ)⁻¹) ^ m * |(H₀ (vec2 0 1)) 1|) / ((10 ^ 7 : ℝ)⁻¹) ^ m := by
          rw [div_pow, inv_pow, inv_pow, div_eq_mul_inv, div_eq_mul_inv, inv_inv]; ring
      _ ≤ 1 + M := (div_le_iff₀ (by positivity)).mpr (by linarith [hb])
  exact hs1_ne (abs_eq_zero.mp (abs_eq_zero.mp (pow_bounded_implies_zero
    (by norm_num : (1 : ℝ) < 10 ^ 7 / 4 ^ 10) fun m ↦ by simpa [abs_abs] using hcontra m)))

/-- **Degenerate splitting (`P = 0`) counterexample**: when the stable subbundle is trivial
(`P = 0`), a hyperbolic bundle automorphism (`A x v = 2 * v`) with adapted norm constant `τ = 1/2`
and two-sided bounds `ℓ = L = 2` satisfies all standing hypotheses, yet
`Real.log (τ + δ) / Real.log (ℓ - δ) < 0` at `δ = 0`. -/
theorem erratum1_degenerate_splitting_nonpos_ratio :
    IsHyperbolicBundleAutoWith ℝ (Bundle.Trivial (AddCircle (1 : ℝ)) ℝ)
        (Homeomorph.refl (AddCircle (1 : ℝ))) (fun _ ↦ scale1DCLE 2 two_ne_zero)
        (fun _ ↦ (0 : ℝ →L[ℝ] ℝ)) 1 (1 / 2) ∧
      HasTwoSidedBundleBounds (Homeomorph.refl (AddCircle (1 : ℝ)))
        (fun _ ↦ scale1DCLE 2 two_ne_zero) (fun _ v ↦ |v|) 2 2 ∧
      IsAdaptedBundleNorm (Homeomorph.refl (AddCircle (1 : ℝ)))
        (fun _ ↦ scale1DCLE 2 two_ne_zero) (fun _ ↦ (0 : ℝ →L[ℝ] ℝ)) (fun _ v ↦ |v|)
        (1 / 2) ∧
      Real.log (1 / 2 + 0) / Real.log (2 - 0) < 0 := by
  have hinv : ∀ (x : AddCircle (1 : ℝ)) (v : ℝ),
      bundleInvStep (Homeomorph.refl (AddCircle (1 : ℝ)))
        (fun _ ↦ scale1DCLE 2 two_ne_zero) x v = (1 / 2 : ℝ) * v := fun x v ↦ by
    apply (scale1DCLE 2 two_ne_zero).injective
    have hA := A_apply_bundleInvStep (Homeomorph.refl (AddCircle (1 : ℝ)))
      (fun _ ↦ scale1DCLE 2 two_ne_zero) x v
    rw [bundleFiberTransport_trivial] at hA; rw [hA]; simp
  let hp := Bundle.Trivial.homeomorphProd (AddCircle (1 : ℝ)) ℝ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isHyperbolicBundleAutoWith_iff]
    refine ⟨one_pos, by norm_num, by norm_num, ?_, fun _ ↦ IsIdempotentElem.zero,
      fun _ ↦ by ext; simp, ?_, ?_, ?_⟩
    · rw [isContinuousBundleMap_iff, ← hp.comp_continuous_iff]
      exact (continuous_fst.comp hp.continuous).prodMk
        (continuous_const.mul (continuous_snd.comp hp.continuous))
    · rw [isContinuousBundleMap_iff, ← hp.comp_continuous_iff]; simp only [zero_apply]
      exact (continuous_fst.comp hp.continuous).prodMk continuous_const
    · intro x n v hv
      simp only [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, Submodule.mem_bot]
        at hv
      subst hv; rw [map_zero, norm_zero, mul_zero]
    · intro x n v _
      have hbwd : ∀ m : ℕ, ∀ y : AddCircle (1 : ℝ), ∀ w : ℝ,
          bundleBwdIter (Homeomorph.refl (AddCircle (1 : ℝ)))
            (fun _ ↦ scale1DCLE 2 two_ne_zero) m y w = (1 / 2 : ℝ) ^ m * w := fun m ↦ by
        induction m with
        | zero => intro y w; simp [bundleBwdIter_zero]
        | succ m ih => intro y w; rw [bundleBwdIter_succ, hinv, ih]; ring
      rw [hbwd, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_mul]
  · rw [hasTwoSidedBundleBounds_iff]; refine ⟨by norm_num, le_rfl, fun _ v ↦ ?_⟩; simp [abs_mul]
  · rw [isAdaptedBundleNorm_iff]; refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · intro _ v hv
      simp only [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, Submodule.mem_bot]
        at hv
      rw [hv, map_zero]; simp
    · intro x v _; rw [hinv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  · norm_num; exact div_neg_of_neg_of_pos (Real.log_neg (by norm_num) (by norm_num))
      (Real.log_pos (by norm_num))

end Erratum1Proof

section Erratum4

/-- Wrapper around `Circle` carrying its intrinsic arc-length Riemannian metric structure without
registering orphan global instances on `Circle`. -/
@[ext]
structure SmoothRiemCircle where
  /-- The underlying point of the unit circle `Circle`. -/
  toCircle : Circle

namespace SmoothRiemCircle

attribute [local instance] finrank_real_complex_fact'

/-- Equivalence between `SmoothRiemCircle` and `Circle`. -/
def equivCircle : SmoothRiemCircle ≃ Circle where
  toFun := toCircle
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : TopologicalSpace SmoothRiemCircle :=
  TopologicalSpace.induced toCircle inferInstance

/-- Homeomorphism between `SmoothRiemCircle` and `Circle`. -/
def homeomorphCircle : SmoothRiemCircle ≃ₜ Circle where
  __ := equivCircle
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

instance : T2Space SmoothRiemCircle := homeomorphCircle.isEmbedding.t2Space
instance : CompactSpace SmoothRiemCircle := homeomorphCircle.symm.compactSpace
instance : Nonempty SmoothRiemCircle := ⟨⟨1⟩⟩

instance : ChartedSpace (EuclideanSpace ℝ (Fin 1)) SmoothRiemCircle :=
  homeomorphCircle.isLocalHomeomorph.chartedSpaceComap

instance : IsManifold (𝓡 1) ω SmoothRiemCircle :=
  homeomorphCircle.isLocalHomeomorph.isManifold_chartedSpaceComap (I := 𝓡 1) (n := ω)

/-- `homeomorphCircle` is smooth (`C^ω`) for the pulled-back charts. -/
theorem contMDiff_homeomorphCircle : ContMDiff (𝓡 1) (𝓡 1) ω homeomorphCircle :=
  homeomorphCircle.isLocalHomeomorph.contMDiff_chartedSpaceComap (I := 𝓡 1) (n := ω)

/-- `homeomorphCircle.symm` is smooth (`C^ω`) for the pulled-back charts. -/
theorem contMDiff_homeomorphCircle_symm : ContMDiff (𝓡 1) (𝓡 1) ω homeomorphCircle.symm :=
  (homeomorphCircle.isLocalHomeomorph.contMDiff_chartedSpaceComap_iff (I := 𝓡 1) (I' := 𝓡 1)
    (n := ω)).mpr ⟨homeomorphCircle.symm.continuous, contMDiff_id⟩

/-- Smooth embedding of `SmoothRiemCircle` into `ℂ`. -/
theorem contMDiff_embedComplex :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ω (fun x : SmoothRiemCircle ↦ (x.toCircle : ℂ)) := by
  let c : Circle → ℂ := (↑)
  change ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ω (c ∘ homeomorphCircle)
  exact contMDiff_coe_sphere.comp contMDiff_homeomorphCircle

/-- Injectivity of the differential of the embedding `SmoothRiemCircle → ℂ`. -/
theorem injective_mfderiv_embedComplex (x : SmoothRiemCircle) :
    Function.Injective
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun y : SmoothRiemCircle ↦ (y.toCircle : ℂ)) x) := by
  let c : Circle → ℂ := (↑)
  have hcomp :
      mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (c ∘ homeomorphCircle) x =
        (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) c x.toCircle).comp
          (mfderiv (𝓡 1) (𝓡 1) homeomorphCircle x) :=
    mfderiv_comp x (contMDiff_coe_sphere.mdifferentiableAt (by norm_num : (ω : ℕ∞ω) ≠ 0))
      (contMDiff_homeomorphCircle.mdifferentiableAt (by norm_num : (ω : ℕ∞ω) ≠ 0))
  have hleft :
      Function.LeftInverse homeomorphCircle.symm homeomorphCircle := homeomorphCircle.left_inv
  have hinv :
      (mfderiv (𝓡 1) (𝓡 1) homeomorphCircle.symm (homeomorphCircle x)).comp
        (mfderiv (𝓡 1) (𝓡 1) homeomorphCircle x) = ContinuousLinearMap.id ℝ _ := by
    rw [← mfderiv_comp x (contMDiff_homeomorphCircle_symm.mdifferentiableAt
      (by norm_num : (ω : ℕ∞ω) ≠ 0))
      (contMDiff_homeomorphCircle.mdifferentiableAt (by norm_num : (ω : ℕ∞ω) ≠ 0))]
    have hid : (homeomorphCircle.symm ∘ homeomorphCircle) = id := funext hleft
    rw [hid, mfderiv_id]
  have hinj_homeo : Function.Injective (mfderiv (𝓡 1) (𝓡 1) homeomorphCircle x) :=
    Function.LeftInverse.injective fun v ↦
      congrArg (fun L : TangentSpace (𝓡 1) x →L[ℝ] TangentSpace (𝓡 1) x ↦ L v) hinv
  change Function.Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (c ∘ homeomorphCircle) x)
  rw [hcomp]
  exact (injective_mvfderiv_subtypeVal_sphere (homeomorphCircle x)).comp hinj_homeo

/-- Analytic Riemannian metric on `SmoothRiemCircle` induced by embedding into `ℂ`. -/
def riemannianMetric :
    ContMDiffRiemannianMetric (𝓡 1) ω (EuclideanSpace ℝ (Fin 1))
      (fun x : SmoothRiemCircle ↦ TangentSpace (𝓡 1) x) :=
  (riemannianMetricVectorSpace ℂ).pullback (fun x : SmoothRiemCircle ↦ (x.toCircle : ℂ))
    contMDiff_embedComplex injective_mfderiv_embedComplex

instance : RiemannianBundle (fun x : SmoothRiemCircle ↦ TangentSpace (𝓡 1) x) :=
  ⟨riemannianMetric.toRiemannianMetric⟩

instance :
    IsContMDiffRiemannianBundle (𝓡 1) ω (EuclideanSpace ℝ (Fin 1))
      (fun x : SmoothRiemCircle ↦ TangentSpace (𝓡 1) x) :=
  Bundle.instIsContMDiffRiemannianBundle riemannianMetric

instance :
    IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1))
      (fun x : SmoothRiemCircle ↦ TangentSpace (𝓡 1) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 1) (n := ω)

instance : EMetricSpace SmoothRiemCircle :=
  EMetricSpace.ofRiemannianMetric (𝓡 1) SmoothRiemCircle

instance : IsRiemannianManifold (𝓡 1) SmoothRiemCircle :=
  inferInstanceAs <|
    let _ : PseudoEMetricSpace SmoothRiemCircle := .ofRiemannianMetric (𝓡 1) SmoothRiemCircle
    IsRiemannianManifold (𝓡 1) SmoothRiemCircle

private def expPath (t : ℝ) : SmoothRiemCircle := ⟨Circle.exp t⟩

private lemma contMDiff_expPath : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) 1 expPath :=
  (contMDiff_homeomorphCircle_symm.of_le le_top).comp (contMDiff_circleExp (m := 1))

private lemma pathELength_expPath_ne_top (a b : ℝ) :
    pathELength (𝓡 1) expPath a b ≠ ⊤ := by
  have hcont : ContinuousOn (fun t : ℝ ↦ ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 1) expPath t 1‖) Set.univ :=
    contMDiff_expPath.contMDiffOn.continuousOn_norm_mfderiv le_rfl isOpen_univ 1
  obtain ⟨C, hC⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hcont.mono (Set.subset_univ (Icc a b)))
  have hle : pathELength (𝓡 1) expPath a b ≤ ∫⁻ _ in Icc a b, ENNReal.ofReal (max C 0) := by
    rw [pathELength_eq_lintegral_mfderiv_Icc]
    refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans ((hC t ht).trans (le_max_left C 0)))
  have hfin : (∫⁻ _ in Icc a b, ENNReal.ofReal (max C 0)) ≠ ⊤ := by
    rw [MeasureTheory.setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_Icc_lt_top.ne
  exact ne_top_of_le_ne_top hfin hle

private lemma riemannianEDist_ne_top (x y : SmoothRiemCircle) :
    riemannianEDist (𝓡 1) x y ≠ ⊤ := by
  have h0 : ∀ z : SmoothRiemCircle, riemannianEDist (𝓡 1) ⟨1⟩ z ≠ ⊤ := fun z ↦ by
    let θ := Complex.arg (z.toCircle : ℂ)
    rcases le_total 0 θ with hθ | hθ
    · have hle : riemannianEDist (𝓡 1) ⟨1⟩ z ≤ pathELength (𝓡 1) expPath 0 θ :=
        riemannianEDist_le_pathELength (contMDiff_expPath.contMDiffOn)
          (by simp [expPath]) (by simp [expPath, θ, Circle.exp_arg]) hθ
      exact ne_top_of_le_ne_top (pathELength_expPath_ne_top 0 θ) hle
    · have hle : riemannianEDist (𝓡 1) z ⟨1⟩ ≤ pathELength (𝓡 1) expPath θ 0 :=
        riemannianEDist_le_pathELength (contMDiff_expPath.contMDiffOn)
          (by simp [expPath, θ, Circle.exp_arg]) (by simp [expPath]) hθ
      rw [riemannianEDist_comm]
      exact ne_top_of_le_ne_top (pathELength_expPath_ne_top θ 0) hle
  have htri : riemannianEDist (𝓡 1) x y ≤
      riemannianEDist (𝓡 1) x ⟨1⟩ + riemannianEDist (𝓡 1) ⟨1⟩ y := riemannianEDist_triangle
  rw [riemannianEDist_comm (x := x) (y := ⟨1⟩)] at htri
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨h0 x, h0 y⟩) htri

instance : MetricSpace SmoothRiemCircle :=
  EMetricSpace.toMetricSpace fun x y ↦ by
    rw [IsRiemannianManifold.out (I := 𝓡 1) x y]
    exact riemannianEDist_ne_top x y

end SmoothRiemCircle

/-- Smooth (`C^2`) bundle diffeomorphism `F(x, v) = (x, 2v + 1)` on
`Bundle.Trivial SmoothRiemCircle ℝ` covering `id`, which fails to preserve the zero section. -/
def erratum4Diffeo :
    TotalSpace ℝ (Bundle.Trivial SmoothRiemCircle ℝ) ≃ₘ^2⟮(𝓡 1).prod 𝓘(ℝ, ℝ), (𝓡 1).prod 𝓘(ℝ, ℝ)⟯
      TotalSpace ℝ (Bundle.Trivial SmoothRiemCircle ℝ) :=
  let e := trivializationAt ℝ (Bundle.Trivial SmoothRiemCircle ℝ) ⟨1⟩
  have he_eq : e = Bundle.Trivial.trivialization SmoothRiemCircle ℝ :=
    Bundle.Trivial.eq_trivialization SmoothRiemCircle ℝ e
  have he_src : ∀ p : TotalSpace ℝ (Bundle.Trivial SmoothRiemCircle ℝ), p ∈ e.source := fun p ↦ by
    rw [he_eq]; simp
  have he_tgt : ∀ q : SmoothRiemCircle × ℝ, q ∈ e.target := fun q ↦ by
    rw [he_eq]; simp
  let hProd : (SmoothRiemCircle × ℝ) ≃ₘ^2⟮(𝓡 1).prod 𝓘(ℝ, ℝ), (𝓡 1).prod 𝓘(ℝ, ℝ)⟯
      (SmoothRiemCircle × ℝ) :=
    { toFun := fun p ↦ (p.1, 2 * p.2 + 1)
      invFun := fun p ↦ (p.1, (1 / 2 : ℝ) * (p.2 - 1))
      left_inv := fun p ↦ Prod.ext rfl (by dsimp; ring)
      right_inv := fun p ↦ Prod.ext rfl (by dsimp; ring)
      contMDiff_toFun := contMDiff_fst.prodMk
        (by
          have hlin : ContDiff ℝ 2 (fun t : ℝ ↦ 2 * t + 1) :=
            (contDiff_const.mul contDiff_id).add contDiff_const
          exact hlin.contMDiff.comp contMDiff_snd)
      contMDiff_invFun := contMDiff_fst.prodMk
        (by
          have hinv : ContDiff ℝ 2 (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - 1)) :=
            contDiff_const.mul (contDiff_id.sub contDiff_const)
          exact hinv.contMDiff.comp contMDiff_snd) }
  { toFun := fun p ↦ e.toOpenPartialHomeomorph.symm (hProd (e p))
    invFun := fun p ↦ e.toOpenPartialHomeomorph.symm (hProd.symm (e p))
    left_inv := fun p ↦ by
      have h1 : e (e.toOpenPartialHomeomorph.symm (hProd (e p))) = hProd (e p) :=
        e.toOpenPartialHomeomorph.right_inv (he_tgt (hProd (e p)))
      have h2 : e.toOpenPartialHomeomorph.symm (e p) = p :=
        e.toOpenPartialHomeomorph.left_inv (he_src p)
      dsimp only
      rw [h1, hProd.symm_apply_apply, h2]
    right_inv := fun p ↦ by
      have h1 : e (e.toOpenPartialHomeomorph.symm (hProd.symm (e p))) = hProd.symm (e p) :=
        e.toOpenPartialHomeomorph.right_inv (he_tgt (hProd.symm (e p)))
      have h2 : e.toOpenPartialHomeomorph.symm (e p) = p :=
        e.toOpenPartialHomeomorph.left_inv (he_src p)
      dsimp only
      rw [h1, hProd.apply_symm_apply, h2]
    contMDiff_toFun := fun p ↦
      (e.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds (he_tgt _))).comp p
        (hProd.contMDiff.contMDiffAt.comp p
          (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds (he_src p))))
    contMDiff_invFun := fun p ↦
      (e.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds (he_tgt _))).comp p
        (hProd.symm.contMDiff.contMDiffAt.comp p
          (e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds (he_src p)))) }

@[simp] lemma erratum4Diffeo_apply (x : SmoothRiemCircle) (v : ℝ) :
    erratum4Diffeo (⟨x, v⟩ : TotalSpace ℝ (Bundle.Trivial SmoothRiemCircle ℝ)) =
      ⟨x, 2 * v + 1⟩ := by
  let e := trivializationAt ℝ (Bundle.Trivial SmoothRiemCircle ℝ) ⟨1⟩
  have he_eq : e = Bundle.Trivial.trivialization SmoothRiemCircle ℝ :=
    Bundle.Trivial.eq_trivialization SmoothRiemCircle ℝ e
  change e.toOpenPartialHomeomorph.symm ((e ⟨x, v⟩).1, 2 * (e ⟨x, v⟩).2 + 1) = ⟨x, 2 * v + 1⟩
  rw [he_eq]; rfl

/-- **Zero-section invariance counterexample for Theorem 3**: on the compact `C^1` Riemannian
manifold `SmoothRiemCircle` and `C^2` Riemannian vector bundle `Bundle.Trivial SmoothRiemCircle ℝ`,
`erratum4Diffeo (x, v) = (x, 2v + 1)` is a `C^2` diffeomorphism covering `id` whose vertical
derivative `A(x, v) = (x, 2v)` along the zero section is hyperbolic (`τ = 1/2`), yet
`F(0_x) ≠ 0_x` prevents any zero-section-preserving local topological conjugacy between `F` and `A`
on any open neighborhoods `U, V` of the zero section. -/
theorem erratum4_nonzero_zeroSection_smooth_counterexample :
    let f : SmoothRiemCircle ≃ₘ^1⟮𝓡 1, 𝓡 1⟯ SmoothRiemCircle :=
      Diffeomorph.refl (𝓡 1) SmoothRiemCircle 1
    let A : ∀ x : SmoothRiemCircle,
        Bundle.Trivial SmoothRiemCircle ℝ x ≃L[ℝ] Bundle.Trivial SmoothRiemCircle ℝ (f x) :=
      fun _ ↦ scale1DCLE 2 two_ne_zero
    CompactSpace SmoothRiemCircle ∧
      (𝓡 1).Boundaryless ∧
      IsManifold (𝓡 1) 1 SmoothRiemCircle ∧
      IsRiemannianManifold (𝓡 1) SmoothRiemCircle ∧
      ContMDiffVectorBundle 2 ℝ (Bundle.Trivial SmoothRiemCircle ℝ) (𝓡 1) ∧
      IsContinuousRiemannianBundle ℝ (Bundle.Trivial SmoothRiemCircle ℝ) ∧
      (∀ p : TotalSpace ℝ (Bundle.Trivial SmoothRiemCircle ℝ),
        (erratum4Diffeo p).proj = f p.proj) ∧
      (∀ x : SmoothRiemCircle,
        HasFDerivAt (fun v : ℝ ↦ (erratum4Diffeo ⟨x, v⟩).2) (A x).toContinuousLinearMap 0) ∧
      IsHyperbolicBundleAuto ℝ (Bundle.Trivial SmoothRiemCircle ℝ) f.toHomeomorph A ∧
      ¬ ∃ (U V : Set (TotalSpace ℝ (Bundle.Trivial SmoothRiemCircle ℝ)))
          (H : U ≃ₜ V),
        IsOpen U ∧ IsOpen V ∧
        (∀ x : SmoothRiemCircle,
          zeroSection ℝ (Bundle.Trivial SmoothRiemCircle ℝ) x ∈ U) ∧
        (∀ x : SmoothRiemCircle,
          ∃ (hxU : zeroSection ℝ (Bundle.Trivial SmoothRiemCircle ℝ) x ∈ U),
            zeroSection ℝ (Bundle.Trivial SmoothRiemCircle ℝ) x ∈ V ∧
            (H ⟨zeroSection ℝ (Bundle.Trivial SmoothRiemCircle ℝ) x, hxU⟩ :
              TotalSpace ℝ (Bundle.Trivial SmoothRiemCircle ℝ)) =
              zeroSection ℝ (Bundle.Trivial SmoothRiemCircle ℝ) x) ∧
        (∀ (p : U) (hp : erratum4Diffeo p.1 ∈ U),
          (H ⟨erratum4Diffeo p.1, hp⟩ : TotalSpace ℝ (Bundle.Trivial SmoothRiemCircle ℝ)) =
            ⟨f p.1.proj, A p.1.proj (H p).1.2⟩) ∧
        (∀ (q : V) (hq : (⟨f q.1.proj, A q.1.proj q.1.2⟩ :
            TotalSpace ℝ (Bundle.Trivial SmoothRiemCircle ℝ)) ∈ V),
          (H.symm ⟨⟨f q.1.proj, A q.1.proj q.1.2⟩, hq⟩ :
            TotalSpace ℝ (Bundle.Trivial SmoothRiemCircle ℝ)) =
            erratum4Diffeo (H.symm q).1) := by
  intro f A
  let hp := Bundle.Trivial.homeomorphProd SmoothRiemCircle ℝ
  have hT2 : T2Space (TotalSpace ℝ (Bundle.Trivial SmoothRiemCircle ℝ)) := hp.isEmbedding.t2Space
  have hinv : ∀ (x : SmoothRiemCircle) (v : ℝ),
      bundleInvStep f.toHomeomorph A x v = (1 / 2 : ℝ) * v := fun x v ↦ by
    apply (scale1DCLE 2 two_ne_zero).injective
    have hA := A_apply_bundleInvStep f.toHomeomorph A x v
    rw [bundleFiberTransport_trivial] at hA; rw [hA]; simp
  have hHyp : IsHyperbolicBundleAuto ℝ (Bundle.Trivial SmoothRiemCircle ℝ) f.toHomeomorph A := by
    rw [isHyperbolicBundleAuto_iff]
    refine ⟨fun _ ↦ (0 : ℝ →L[ℝ] ℝ), 1, 1 / 2, ?_⟩
    rw [isHyperbolicBundleAutoWith_iff]
    refine ⟨one_pos, by norm_num, by norm_num, ?_, fun _ ↦ IsIdempotentElem.zero,
      fun _ ↦ by ext; simp, ?_, ?_, ?_⟩
    · rw [isContinuousBundleMap_iff, ← hp.comp_continuous_iff]
      exact (continuous_fst.comp hp.continuous).prodMk
        (continuous_const.mul (continuous_snd.comp hp.continuous))
    · rw [isContinuousBundleMap_iff, ← hp.comp_continuous_iff]; simp only [zero_apply]
      exact (continuous_fst.comp hp.continuous).prodMk continuous_const
    · intro x n v hv
      simp only [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero, Submodule.mem_bot]
        at hv
      subst hv; rw [map_zero, norm_zero, mul_zero]
    · intro x n v _
      have hbwd : ∀ m : ℕ, ∀ y : SmoothRiemCircle, ∀ w : ℝ,
          bundleBwdIter f.toHomeomorph A m y w = (1 / 2 : ℝ) ^ m * w := fun m ↦ by
        induction m with
        | zero => intro y w; simp [bundleBwdIter_zero]
        | succ m ih => intro y w; rw [bundleBwdIter_succ, hinv, ih]; ring
      rw [hbwd, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_mul]
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun p ↦ ?_, fun x ↦ ?_, hHyp, ?_⟩
  · cases p with
    | mk x v => rw [erratum4Diffeo_apply]; rfl
  · have hd : HasDerivAt (fun v : ℝ ↦ 2 * v + 1) (2 * 1) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).const_mul 2).add_const 1
    have hfderiv := hd.hasFDerivAt
    have hfn : (fun v : ℝ ↦ (erratum4Diffeo ⟨x, v⟩).2) = fun v : ℝ ↦ 2 * v + 1 :=
      funext fun v ↦ congrArg TotalSpace.snd (erratum4Diffeo_apply x v)
    rw [hfn]
    convert hfderiv using 1
    ext; simp [A]
  · rintro ⟨U, V, H, _, hV, _, hH0, _, hconjA⟩
    let x₀ : SmoothRiemCircle := ⟨1⟩
    let z₀ : TotalSpace ℝ (Bundle.Trivial SmoothRiemCircle ℝ) :=
      zeroSection ℝ (Bundle.Trivial SmoothRiemCircle ℝ) x₀
    rcases hH0 x₀ with ⟨hzU, hzV, hHz₀⟩
    have hV_nhds : V ∈ 𝓝 z₀ := hV.mem_nhds hzV
    have htend_pair : Tendsto (fun k : ℕ ↦ (x₀, (1 / 2 : ℝ) ^ k)) atTop (𝓝 (x₀, (0 : ℝ))) := by
      rw [nhds_prod_eq]
      exact tendsto_const_nhds.prodMk
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1))
    have htend_q : Tendsto (fun k : ℕ ↦ (⟨x₀, (1 / 2 : ℝ) ^ k⟩ :
        TotalSpace ℝ (Bundle.Trivial SmoothRiemCircle ℝ))) atTop (𝓝 z₀) :=
      (hp.symm.continuous.tendsto (x₀, (0 : ℝ))).comp htend_pair
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (htend_q.eventually hV_nhds)
    let q : ℕ → V := fun k ↦
      ⟨⟨x₀, (1 / 2 : ℝ) ^ (K + k)⟩, hK (K + k) (Nat.le_add_right K k)⟩
    have hAq : ∀ k : ℕ, (⟨f (q (k + 1)).1.proj, A (q (k + 1)).1.proj (q (k + 1)).1.2⟩ :
        TotalSpace ℝ (Bundle.Trivial SmoothRiemCircle ℝ)) = (q k).1 := fun k ↦ by
      exact TotalSpace.ext rfl (heq_of_eq (by
        change 2 * ((1 / 2 : ℝ) ^ (K + (k + 1))) = (1 / 2 : ℝ) ^ (K + k)
        rw [Nat.add_succ, pow_succ']; ring))
    let p : ℕ → TotalSpace ℝ (Bundle.Trivial SmoothRiemCircle ℝ) := fun k ↦ (H.symm (q k)).1
    have hFp : ∀ k : ℕ, erratum4Diffeo (p (k + 1)) = p k := fun k ↦ by
      have hmem : (⟨f (q (k + 1)).1.proj, A (q (k + 1)).1.proj (q (k + 1)).1.2⟩ :
          TotalSpace ℝ (Bundle.Trivial SmoothRiemCircle ℝ)) ∈ V := by
        rw [hAq k]; exact (q k).2
      have hc := hconjA (q (k + 1)) hmem
      have hq_eq : (⟨⟨f (q (k + 1)).1.proj, A (q (k + 1)).1.proj (q (k + 1)).1.2⟩, hmem⟩ : V) =
          q k := Subtype.ext (hAq k)
      rw [hq_eq] at hc
      exact hc.symm
    have htend_shift : Tendsto (fun k : ℕ ↦ (⟨x₀, (1 / 2 : ℝ) ^ (K + k)⟩ :
        TotalSpace ℝ (Bundle.Trivial SmoothRiemCircle ℝ))) atTop (𝓝 z₀) :=
      (htend_q.comp (tendsto_add_atTop_nat K)).congr fun k ↦ by
        dsimp only [Function.comp_apply]; rw [Nat.add_comm k K]
    have htend_sub : Tendsto q atTop (𝓝 ⟨z₀, hzV⟩) :=
      tendsto_subtype_rng.mpr htend_shift
    have hHsymm_z₀ : H.symm ⟨z₀, hzV⟩ = ⟨z₀, hzU⟩ := by
      apply H.injective
      rw [H.apply_symm_apply]
      exact Subtype.ext hHz₀.symm
    have htend_p : Tendsto p atTop (𝓝 z₀) := by
      have h1 : Tendsto (fun k ↦ (H.symm (q k)).1) atTop (𝓝 (H.symm ⟨z₀, hzV⟩).1) :=
        (continuous_subtype_val.tendsto _).comp ((H.symm.continuous.tendsto _).comp htend_sub)
      rwa [hHsymm_z₀] at h1
    have htend_Fp : Tendsto (fun k ↦ erratum4Diffeo (p (k + 1))) atTop (𝓝 (erratum4Diffeo z₀)) :=
      ((erratum4Diffeo.continuous.tendsto z₀).comp htend_p).comp (tendsto_add_atTop_nat 1)
    have htend_Fp' : Tendsto (fun k ↦ erratum4Diffeo (p (k + 1))) atTop (𝓝 z₀) := by
      simp_rw [hFp]; exact htend_p
    have hfix : erratum4Diffeo z₀ = z₀ := tendsto_nhds_unique htend_Fp htend_Fp'
    have hval := congrArg (fun r : TotalSpace ℝ (Bundle.Trivial SmoothRiemCircle ℝ) ↦ r.2) hfix
    change (erratum4Diffeo ⟨x₀, (0 : ℝ)⟩).2 = (0 : ℝ) at hval
    rw [erratum4Diffeo_apply] at hval
    norm_num at hval

end Erratum4

end

end Papers.arxiv_2607_26603
