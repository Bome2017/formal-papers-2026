module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Giacomo Landi, "Unstable
   Manifolds for the Kuramoto Model: Convergence to the Ott-Antonsen Manifold",
   arXiv:2608.24453, https://arxiv.org/abs/2608.24453. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Dynamics.Flow
public import TauCeti.Dynamics.Flow.OfLipschitz
public import TauCeti.Dynamics.Flow.Stable

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Homogeneous All-to-All Kuramoto Model, Global Flows, and Equilibria

This module formalizes the foundational objects of Kuehn and Landi, *Unstable Manifolds for the
Kuramoto Model: Convergence to the Ott-Antonsen Manifold* (`arXiv:2608.24453`): the homogeneous
all-to-all Kuramoto vector field on $\mathbb{R}^N$ and on the $N$-torus
$\mathbb{T}^N = (\mathbb{R}/2\pi\mathbb{Z})^N$, the corresponding global dynamical flows and
unstable sets, the Jacobian matrix and Fréchet derivative, the classification of all equilibrium
configurations, and the complementary trigonometric identities from Appendix A.

## Main declarations

- `kuramotoField`, `kuramotoMeanPhase`, `kuramotoJacobian`, `kuramotoJacobianCLM`: homogeneous
  Kuramoto vector field, conserved mean phase, and Jacobian matrix/operator.
- `kuramotoRealFlow`, `torusProj`, `kuramotoTorusField`, `kuramotoTorusFlow`,
  `kuramotoUnstableSet`: global flows on `EuclideanSpace ℝ (Fin N)` and
  `Fin N → AddCircle (2 * Real.pi)` and the unstable set $W^{\mathrm{u}}(\theta^\star)$.
- `coherentEquilibrium`, `partiallyCoherentEquilibrium`, `incoherentEquilibrium`,
  `IsGeneralIncoherent`, `HasPiMultipleDiff`, `kuramotoField_eq_zero_iff_or`: classification of all
  equilibrium points of the homogeneous Kuramoto model.
- `arg_one_sub_mul_cexp_div`, `arctan_tan_half_sub_arctan`: complementary argument and arctangent
  identities.

## Source correspondence (`arXiv:2608.24453`)

- `Intro.tex` (`\label{KMH}`, `\label{mean_phase}`): `kuramotoField`, `kuramotoMeanPhase`,
  `kuramotoMeanPhase_flow_eq`, `incoherentEquilibrium`.
- `Spectral_Analysis.tex` (`\label{A}`, `\label{B}`, `\label{gen_jacobian}`, Definition 0.1):
  `HasPiMultipleDiff`, `IsGeneralIncoherent`, `kuramotoField_eq_zero_iff_or`,
  `coherentEquilibrium`, `partiallyCoherentEquilibrium`, `incoherentEquilibrium`,
  `kuramotoJacobian`, `hasFDerivAt_kuramotoField`.
- `Appendix.tex` (`\label{App_A}`, `\label{trig_1}`, `\label{trig_2}`):
  `arg_one_sub_mul_cexp_div`, `arctan_tan_half_sub_arctan`.
-/

public section

open Filter Function Metric Set Topology
open scoped Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2608_24453

/-! ### 1. Homogeneous Kuramoto Vector Field and Mean Phase -/

section VectorField

/-- The homogeneous all-to-all Kuramoto vector field on `EuclideanSpace ℝ (Fin N)` with coupling
strength `K` and `N` oscillators:
`V(θ)_i = (K / N) * ∑ j, sin (θ_j - θ_i)`. -/
noncomputable def kuramotoField (K : ℝ) (N : ℕ) (θ : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ (K / N) * ∑ j : Fin N, Real.sin (θ j - θ i)

theorem kuramotoField_def (K : ℝ) (N : ℕ) (θ : EuclideanSpace ℝ (Fin N)) :
    kuramotoField K N θ =
      (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦
        (K / N) * ∑ j : Fin N, Real.sin (θ j - θ i) := by rfl

@[simp, grind =]
theorem kuramotoField_apply (K : ℝ) (N : ℕ) (θ : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    kuramotoField K N θ i = (K / N) * ∑ j : Fin N, Real.sin (θ j - θ i) := by rfl

/-- The homogeneous Kuramoto vector field is invariant under uniform phase translations. -/
theorem kuramotoField_add_const (K : ℝ) (N : ℕ) (θ : EuclideanSpace ℝ (Fin N)) (c : ℝ) :
    kuramotoField K N (θ + (WithLp.equiv 2 (Fin N → ℝ)).symm (fun _ ↦ c)) =
      kuramotoField K N θ := by
  ext i
  simp [add_sub_add_right_eq_sub]

/-- Shifting coordinates of `θ` by integer multiples of `2π` leaves `kuramotoField` unchanged. -/
theorem kuramotoField_add_two_pi_mul (K : ℝ) (N : ℕ) (θ : EuclideanSpace ℝ (Fin N))
    (k : Fin N → ℤ) :
    kuramotoField K N (θ + (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ (k i : ℝ) * (2 * Real.pi)) =
      kuramotoField K N θ := by
  ext i
  simp only [kuramotoField_apply, PiLp.add_apply, WithLp.equiv_symm_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : (θ j + (k j : ℝ) * (2 * Real.pi)) - (θ i + (k i : ℝ) * (2 * Real.pi)) =
      (θ j - θ i) + ((k j - k i : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [hsub, Real.sin_add_int_mul_two_pi]

/-- Mean phase `Θ(θ) = N⁻¹ ∑ i, θ_i` of `N` oscillators on `ℝ^N`. -/
noncomputable def kuramotoMeanPhase {N : ℕ} (θ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, θ i

theorem kuramotoMeanPhase_def {N : ℕ} (θ : EuclideanSpace ℝ (Fin N)) :
    kuramotoMeanPhase θ = (N : ℝ)⁻¹ * ∑ i : Fin N, θ i := by rfl

@[simp]
theorem kuramotoMeanPhase_const {N : ℕ} (hN : 0 < N) (q : ℝ) :
    kuramotoMeanPhase (WithLp.toLp 2 (fun _ : Fin N ↦ q)) = q := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [kuramotoMeanPhase_def, Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hN0]

/-- The sum of all components of `kuramotoField K N θ` vanishes by skew-symmetry of `sin`. -/
theorem sum_kuramotoField_eq_zero (K : ℝ) (N : ℕ) (θ : EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin N, kuramotoField K N θ i = 0 := by
  simp only [kuramotoField_apply, ← Finset.mul_sum]
  have hdouble :
      (∑ i : Fin N, ∑ j : Fin N, Real.sin (θ j - θ i)) =
        ∑ i : Fin N, ∑ j : Fin N, (-Real.sin (θ i - θ j)) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Real.sin_neg, neg_sub]
  have hswap :
      (∑ i : Fin N, ∑ j : Fin N, Real.sin (θ j - θ i)) =
        -(∑ i : Fin N, ∑ j : Fin N, Real.sin (θ j - θ i)) := by
    calc (∑ i : Fin N, ∑ j : Fin N, Real.sin (θ j - θ i))
        = ∑ i : Fin N, ∑ j : Fin N, (-Real.sin (θ i - θ j)) := hdouble
      _ = -(∑ i : Fin N, ∑ j : Fin N, Real.sin (θ i - θ j)) := by
          simp only [Finset.sum_neg_distrib]
      _ = -(∑ i : Fin N, ∑ j : Fin N, Real.sin (θ j - θ i)) := by
          rw [neg_inj, Finset.sum_comm]
  have hzero : ∑ i : Fin N, ∑ j : Fin N, Real.sin (θ j - θ i) = 0 := by linarith
  rw [hzero, mul_zero]

/-- Derivative of `kuramotoMeanPhase` along any trajectory of `(KMH)` vanishes. -/
theorem hasDerivAt_kuramotoMeanPhase_of_solution {K : ℝ} {N : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hγ : ∀ t, HasDerivAt γ (kuramotoField K N (γ t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ kuramotoMeanPhase (γ s)) 0 t := by
  have hcoord : ∀ i : Fin N, HasDerivAt (fun s ↦ γ s i) (kuramotoField K N (γ t) i) t := by
    intro i
    exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hsum : HasDerivAt (fun s ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, γ s i)
      ((N : ℝ)⁻¹ * ∑ i : Fin N, kuramotoField K N (γ t) i) t := by
    simpa only [Finset.sum_apply] using (HasDerivAt.sum fun i _ ↦ hcoord i).const_mul (N : ℝ)⁻¹
  simpa only [kuramotoMeanPhase_def, sum_kuramotoField_eq_zero, mul_zero] using hsum

/-- Conservation of the mean phase along any global solution of `(KMH)`. -/
theorem kuramotoMeanPhase_eq_of_solution {K : ℝ} {N : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hγ : ∀ t, HasDerivAt γ (kuramotoField K N (γ t)) t) (t : ℝ) :
    kuramotoMeanPhase (γ t) = kuramotoMeanPhase (γ 0) :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (hasDerivAt_kuramotoMeanPhase_of_solution hγ s).differentiableAt)
    (fun s ↦ (hasDerivAt_kuramotoMeanPhase_of_solution hγ s).deriv) t 0

end VectorField

/-! ### 2. Jacobian, Fréchet Derivative, and Global Lipschitz Property -/

section Jacobian

/-- The Jacobian matrix `DV(θ)` of the homogeneous Kuramoto vector field `kuramotoField K N`
at `θ : Fin N → ℝ`. -/
noncomputable def kuramotoJacobian (K : ℝ) (N : ℕ) (θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    (K / N) * if i = j then -∑ k ∈ Finset.univ.erase i, Real.cos (θ k - θ i)
      else Real.cos (θ j - θ i)

theorem kuramotoJacobian_def (K : ℝ) (N : ℕ) (θ : Fin N → ℝ) :
    kuramotoJacobian K N θ =
      Matrix.of fun i j ↦
        (K / N) * if i = j then -∑ k ∈ Finset.univ.erase i, Real.cos (θ k - θ i)
          else Real.cos (θ j - θ i) := by rfl

@[simp, grind =]
theorem kuramotoJacobian_apply_diag (K : ℝ) (N : ℕ) (θ : Fin N → ℝ) (i : Fin N) :
    kuramotoJacobian K N θ i i =
      (K / N) * (-∑ k ∈ Finset.univ.erase i, Real.cos (θ k - θ i)) := by
  simp [kuramotoJacobian_def]

@[simp, grind =]
theorem kuramotoJacobian_apply_ne (K : ℝ) (N : ℕ) (θ : Fin N → ℝ) {i j : Fin N} (hij : i ≠ j) :
    kuramotoJacobian K N θ i j = (K / N) * Real.cos (θ j - θ i) := by
  simp [kuramotoJacobian_def, hij]

/-- Row action of `kuramotoJacobian`: `(DV(θ) v)_i = (K / N) ∑_j cos(θ_j - θ_i) (v_j - v_i)`. -/
theorem kuramotoJacobian_mulVec_apply (K : ℝ) (N : ℕ) (θ v : Fin N → ℝ) (i : Fin N) :
    (kuramotoJacobian K N θ *ᵥ v) i =
      (K / N) * ∑ j : Fin N, Real.cos (θ j - θ i) * (v j - v i) := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit :
      (∑ j : Fin N, kuramotoJacobian K N θ i j * v j) =
        kuramotoJacobian K N θ i i * v i +
          ∑ j ∈ Finset.univ.erase i, kuramotoJacobian K N θ i j * v j :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ kuramotoJacobian K N θ i j * v j)
      (Finset.mem_univ i)).symm
  rw [hsplit, kuramotoJacobian_apply_diag]
  have herase :
      (∑ j ∈ Finset.univ.erase i, kuramotoJacobian K N θ i j * v j) =
        (K / N) * ∑ j ∈ Finset.univ.erase i, Real.cos (θ j - θ i) * v j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [kuramotoJacobian_apply_ne K N θ (Finset.ne_of_mem_erase hj).symm]
    ring
  rw [herase]
  have hfull :
      (∑ j : Fin N, Real.cos (θ j - θ i) * (v j - v i)) =
        ∑ j ∈ Finset.univ.erase i, Real.cos (θ j - θ i) * (v j - v i) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ Real.cos (θ j - θ i) * (v j - v i))
      (Finset.mem_univ i)]
    simp
  rw [hfull]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- The continuous linear map on `EuclideanSpace ℝ (Fin N)` represented by `kuramotoJacobian`. -/
noncomputable def kuramotoJacobianCLM (K : ℝ) (N : ℕ) (θ : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ((EuclideanSpace.equiv (Fin N) ℝ).symm.toContinuousLinearMap).comp
    ((kuramotoJacobian K N θ).mulVecLin.toContinuousLinearMap.comp
      (EuclideanSpace.equiv (Fin N) ℝ).toContinuousLinearMap)

@[simp, grind =]
theorem kuramotoJacobianCLM_apply (K : ℝ) (N : ℕ) (θ v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    kuramotoJacobianCLM K N θ v i = (kuramotoJacobian K N θ *ᵥ v) i := by rfl

private lemma hasFDerivAt_kuramoto_coord (K : ℝ) (N : ℕ) (θ : EuclideanSpace ℝ (Fin N))
    (i : Fin N) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ kuramotoField K N x i)
      ((EuclideanSpace.proj i).comp (kuramotoJacobianCLM K N θ)) θ := by
  have hterm : ∀ j : Fin N, HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin N) ↦ Real.sin (x j - x i))
      (Real.cos (θ j - θ i) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j -
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i)) θ := by
    intro j
    have hd : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ x j - x i)
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j -
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i) θ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).hasFDerivAt.sub
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i).hasFDerivAt
    exact hd.sin
  have hsum : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ ∑ j : Fin N, Real.sin (x j - x i))
      (∑ j : Fin N, Real.cos (θ j - θ i) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j -
          EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i)) θ := by
    convert HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ hterm j
    simp
  refine (hsum.const_mul (K / N)).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply, kuramotoJacobianCLM_apply,
    kuramotoJacobian_mulVec_apply, smul_apply, sum_apply, sub_apply, smul_eq_mul]

/-- The homogeneous Kuramoto vector field is Fréchet differentiable everywhere with derivative
`kuramotoJacobianCLM K N θ`. -/
theorem hasFDerivAt_kuramotoField (K : ℝ) (N : ℕ) (θ : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (kuramotoField K N) (kuramotoJacobianCLM K N θ) θ := by
  have hfun : kuramotoField K N =
      (EuclideanSpace.equiv (Fin N) ℝ).symm ∘ (fun x i ↦ kuramotoField K N x i) := by
    ext x i; rfl
  rw [hfun]
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] (Fin N → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ (EuclideanSpace.proj i).comp (kuramotoJacobianCLM K N θ)
  have hpi : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ fun i : Fin N ↦ kuramotoField K N x i)
      L θ :=
    hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_kuramoto_coord K N θ i
  have hcomp := (EuclideanSpace.equiv (Fin N) ℝ).symm.hasFDerivAt.comp θ hpi
  refine hcomp.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ ?_
  simp [L]

/-- Smoothness (`C^∞`) of the homogeneous Kuramoto vector field on `EuclideanSpace ℝ (Fin N)`. -/
theorem contDiff_kuramotoField (K : ℝ) (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (kuramotoField K N) := by
  have hcomp : ∀ i : Fin N, ContDiff ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin N) ↦ kuramotoField K N x i) := by
    intro i
    refine contDiff_const.mul (ContDiff.sum fun j _ ↦ ?_)
    have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin N) ↦ x j - x i) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) j).contDiff).sub
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i).contDiff)
    exact Real.contDiff_sin.comp hsub
  have hpi : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin N) ↦ fun i : Fin N ↦ kuramotoField K N x i) :=
    contDiff_pi.mpr hcomp
  exact (EuclideanSpace.equiv (Fin N) ℝ).symm.contDiff.comp hpi

/-- Operator norm bound on the Kuramoto Jacobian linear map `‖DV(θ)‖ ≤ 2 |K|`. -/
theorem norm_kuramotoJacobianCLM_le (K : ℝ) (N : ℕ) (θ : EuclideanSpace ℝ (Fin N)) :
    ‖kuramotoJacobianCLM K N θ‖ ≤ 2 * |K| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  by_cases hN : N = 0
  · subst hN
    simp [PiLp.norm_eq_of_L2]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hcoord : ∀ i : Fin N,
      |kuramotoJacobianCLM K N θ v i| ≤
        (|K| / N) * (∑ j : Fin N, |v j|) + |K| * |v i| := by
    intro i
    rw [kuramotoJacobianCLM_apply, kuramotoJacobian_mulVec_apply, abs_mul, abs_div,
      Nat.abs_cast]
    have hsum :
        |∑ j : Fin N, Real.cos (θ j - θ i) * (v j - v i)| ≤
          ∑ j : Fin N, (|v j| + |v i|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      calc |Real.cos (θ j - θ i)| * |v j - v i|
          ≤ 1 * |v j - v i| := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
        _ ≤ |v j| + |v i| := by rw [one_mul]; exact abs_sub _ _
    have hsum' : (∑ j : Fin N, (|v j| + |v i|)) = (∑ j : Fin N, |v j|) + N * |v i| := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hcalc : |K| / (N : ℝ) * |∑ j : Fin N, Real.cos (θ j - θ i) * (v j - v i)| ≤
        (|K| / N) * (∑ j : Fin N, |v j|) + |K| * |v i| := by
      calc |K| / (N : ℝ) * |∑ j : Fin N, Real.cos (θ j - θ i) * (v j - v i)|
          ≤ |K| / (N : ℝ) * ((∑ j : Fin N, |v j|) + N * |v i|) :=
            mul_le_mul_of_nonneg_left (hsum.trans_eq hsum') (by positivity)
        _ = (|K| / N) * (∑ j : Fin N, |v j|) + |K| * |v i| := by
            field_simp [hNpos.ne']
    exact hcalc
  have hcs : ∑ j : Fin N, |v j| ≤ Real.sqrt N * ‖v‖ := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin N))
      (fun _ ↦ (1 : ℝ)) (fun j ↦ |v j|)
    simpa [PiLp.norm_eq_of_L2, Real.norm_eq_abs, Finset.sum_const, nsmul_eq_mul] using h1
  have hsq : ∑ i : Fin N, (kuramotoJacobianCLM K N θ v i) ^ 2 ≤ (2 * |K| * ‖v‖) ^ 2 := by
    have hpt : ∀ i : Fin N,
        (kuramotoJacobianCLM K N θ v i) ^ 2 ≤
          2 * ((|K| / N * (Real.sqrt N * ‖v‖)) ^ 2 + (|K| * |v i|) ^ 2) := by
      intro i
      have hi1 : |kuramotoJacobianCLM K N θ v i| ≤
          (|K| / N) * (Real.sqrt N * ‖v‖) + |K| * |v i| :=
        (hcoord i).trans (add_le_add (mul_le_mul_of_nonneg_left hcs (by positivity)) le_rfl)
      have hi2 : (kuramotoJacobianCLM K N θ v i) ^ 2 ≤
          ((|K| / N) * (Real.sqrt N * ‖v‖) + |K| * |v i|) ^ 2 := by
        rw [← sq_abs (kuramotoJacobianCLM K N θ v i)]
        exact sq_le_sq' (by linarith [abs_nonneg (kuramotoJacobianCLM K N θ v i)]) hi1
      exact hi2.trans (add_sq_le)
    calc ∑ i : Fin N, (kuramotoJacobianCLM K N θ v i) ^ 2
        ≤ ∑ i : Fin N, 2 * ((|K| / N * (Real.sqrt N * ‖v‖)) ^ 2 + (|K| * |v i|) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hpt i
      _ = 2 * ((N : ℝ) * (|K| / N * (Real.sqrt N * ‖v‖)) ^ 2 +
            |K| ^ 2 * ∑ i : Fin N, |v i| ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          congr 1; congr 1
          simp_rw [mul_pow, ← Finset.mul_sum]
      _ = 2 * (|K| ^ 2 * ‖v‖ ^ 2 + |K| ^ 2 * ‖v‖ ^ 2) := by
          have hnorm_sq : ∑ i : Fin N, |v i| ^ 2 = ‖v‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Real.norm_eq_abs]
          rw [hnorm_sq]
          have hNsq : (N : ℝ) * (|K| / N * (Real.sqrt N * ‖v‖)) ^ 2 = |K| ^ 2 * ‖v‖ ^ 2 := by
            rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hNpos.le]
            field_simp [hNpos.ne']
          rw [hNsq]
      _ = (2 * |K| * ‖v‖) ^ 2 := by ring
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * |K| * ‖v‖)]
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt (hsq.trans_eq' ?_)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Real.norm_eq_abs]

/-- Global Lipschitz bound `2 * |K|` for `kuramotoField K N` on `EuclideanSpace ℝ (Fin N)`. -/
theorem lipschitzWith_kuramotoField (K : ℝ) (N : ℕ) :
    LipschitzWith ⟨2 * |K|, by positivity⟩ (kuramotoField K N) := by
  refine lipschitzWith_of_nnNorm_fderiv_le
    (fun x ↦ (hasFDerivAt_kuramotoField K N x).differentiableAt) fun x ↦ ?_
  change ‖fderiv ℝ (kuramotoField K N) x‖ ≤ 2 * |K|
  rw [(hasFDerivAt_kuramotoField K N x).fderiv]
  exact norm_kuramotoJacobianCLM_le K N x

end Jacobian

/-! ### 3. Global Flows on `ℝ^N` and `𝕋^N` and Unstable Sets -/

section Flows

/-- Global flow of `(KMH)` on `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def kuramotoRealFlow (K : ℝ) (N : ℕ) : Flow ℝ (EuclideanSpace ℝ (Fin N)) :=
  TauCeti.flowOfLipschitz (kuramotoField K N) (lipschitzWith_kuramotoField K N)

theorem kuramotoRealFlow_def (K : ℝ) (N : ℕ) :
    kuramotoRealFlow K N =
      TauCeti.flowOfLipschitz (kuramotoField K N) (lipschitzWith_kuramotoField K N) := by rfl

theorem hasDerivAt_kuramotoRealFlow (K : ℝ) (N : ℕ) (θ : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    HasDerivAt (fun s ↦ kuramotoRealFlow K N s θ)
      (kuramotoField K N (kuramotoRealFlow K N t θ)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz (lipschitzWith_kuramotoField K N) θ t

theorem eq_kuramotoRealFlow_of_hasDerivAt {K : ℝ} {N : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hγ : ∀ t, HasDerivAt γ (kuramotoField K N (γ t)) t) (t : ℝ) :
    γ t = kuramotoRealFlow K N t (γ 0) :=
  TauCeti.eq_flowOfLipschitz (lipschitzWith_kuramotoField K N) hγ t

/-- Conservation of `kuramotoMeanPhase` along `kuramotoRealFlow`. -/
theorem kuramotoMeanPhase_flow_eq (K : ℝ) (N : ℕ) (t : ℝ) (θ : EuclideanSpace ℝ (Fin N)) :
    kuramotoMeanPhase (kuramotoRealFlow K N t θ) = kuramotoMeanPhase θ := by
  simpa using kuramotoMeanPhase_eq_of_solution (fun s ↦ hasDerivAt_kuramotoRealFlow K N θ s) t

/-- Shifting initial phase by `2π k` (`k : Fin N → ℤ`) shifts the Kuramoto flow by `2π k`. -/
theorem kuramotoRealFlow_add_two_pi_mul (K : ℝ) (N : ℕ) (t : ℝ)
    (θ : EuclideanSpace ℝ (Fin N)) (k : Fin N → ℤ) :
    kuramotoRealFlow K N t
        (θ + (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ (k i : ℝ) * (2 * Real.pi)) =
      kuramotoRealFlow K N t θ +
        (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ (k i : ℝ) * (2 * Real.pi) := by
  let c : EuclideanSpace ℝ (Fin N) :=
    (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ (k i : ℝ) * (2 * Real.pi)
  let γ : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦ kuramotoRealFlow K N s θ + c
  have hγ : ∀ s, HasDerivAt γ (kuramotoField K N (γ s)) s := fun s ↦ by
    have hd := (hasDerivAt_kuramotoRealFlow K N θ s).add (hasDerivAt_const s c)
    rw [add_zero] at hd
    have hvf : kuramotoField K N (kuramotoRealFlow K N s θ) = kuramotoField K N (γ s) := by
      exact (kuramotoField_add_two_pi_mul K N (kuramotoRealFlow K N s θ) k).symm
    exact hvf ▸ hd
  have huniq := eq_kuramotoRealFlow_of_hasDerivAt hγ t
  have hγ0 : γ 0 = θ + c := by simp [γ, Flow.map_zero_apply]
  simpa only [γ, hγ0] using huniq.symm

/-- Canonical projection from `EuclideanSpace ℝ (Fin N)` onto the $N$-torus
`Fin N → AddCircle (2 * Real.pi)`. -/
noncomputable def torusProj {N : ℕ} (θ : EuclideanSpace ℝ (Fin N)) :
    Fin N → AddCircle (2 * Real.pi) :=
  fun i ↦ (θ i : AddCircle (2 * Real.pi))

theorem torusProj_def {N : ℕ} (θ : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    torusProj θ i = (θ i : AddCircle (2 * Real.pi)) := by rfl

@[continuity, fun_prop]
theorem continuous_torusProj (N : ℕ) :
    Continuous (torusProj (N := N)) :=
  continuous_pi fun i ↦
    (AddCircle.continuous_mk' (2 * Real.pi)).comp (EuclideanSpace.proj i).continuous

theorem torusProj_surjective (N : ℕ) : Function.Surjective (torusProj (N := N)) := by
  intro θ
  choose r hr using fun i ↦ QuotientAddGroup.mk_surjective (θ i)
  refine ⟨(WithLp.equiv 2 (Fin N → ℝ)).symm r, funext fun i ↦ ?_⟩
  exact hr i

theorem torusProj_eq_iff {N : ℕ} {θ₁ θ₂ : EuclideanSpace ℝ (Fin N)} :
    torusProj θ₁ = torusProj θ₂ ↔
      ∃ k : Fin N → ℤ,
        θ₁ = θ₂ + (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ (k i : ℝ) * (2 * Real.pi) := by
  constructor
  · intro h
    have hi : ∀ i : Fin N, ∃ k : ℤ, θ₁ i = θ₂ i + (k : ℝ) * (2 * Real.pi) := by
      intro i
      have hq : (θ₁ i : AddCircle (2 * Real.pi)) = (θ₂ i : AddCircle (2 * Real.pi)) := congrFun h i
      rw [QuotientAddGroup.eq] at hq
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hq
      refine ⟨-k, ?_⟩
      have hneg : -θ₁ i + θ₂ i = (k : ℝ) * (2 * Real.pi) := by simpa [zsmul_eq_mul] using hk.symm
      push_cast
      linarith
    choose k hk using hi
    exact ⟨k, by ext i; exact hk i⟩
  · rintro ⟨k, rfl⟩
    ext i
    simp only [torusProj_def, PiLp.add_apply, WithLp.equiv_symm_apply]
    have hmem : (k i : ℝ) * (2 * Real.pi) ∈ AddSubgroup.zmultiples (2 * Real.pi) :=
      AddSubgroup.mem_zmultiples_iff.mpr ⟨k i, by simp [zsmul_eq_mul]⟩
    rw [QuotientAddGroup.eq]
    convert AddSubgroup.neg_mem _ hmem using 1
    ring

/-- `torusProj` is injective on any hypercube `θstar + (-π, π)^N`. -/
theorem torusProj_injOn_cube {N : ℕ} (θstar : EuclideanSpace ℝ (Fin N)) :
    Set.InjOn torusProj {θ | ∀ i : Fin N, |θ i - θstar i| < Real.pi} := by
  intro θ₁ h₁ θ₂ h₂ heq
  obtain ⟨k, hk⟩ := torusProj_eq_iff.mp heq
  ext i
  have hdiff : θ₁ i - θ₂ i = (k i : ℝ) * (2 * Real.pi) := by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x i) hk
    simp only [PiLp.add_apply, WithLp.equiv_symm_apply] at this
    rw [this]
    ring
  have hlt : |θ₁ i - θ₂ i| < 2 * Real.pi := by
    calc |θ₁ i - θ₂ i| = |(θ₁ i - θstar i) - (θ₂ i - θstar i)| := by ring_nf
      _ ≤ |θ₁ i - θstar i| + |θ₂ i - θstar i| := abs_sub _ _
      _ < Real.pi + Real.pi := add_lt_add (h₁ i) (h₂ i)
      _ = 2 * Real.pi := by ring
  rw [hdiff, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
  have hk_abs : |(k i : ℝ)| < 1 := by nlinarith [Real.two_pi_pos]
  have hk0 : k i = 0 := by
    have hki : |k i| < 1 := by exact_mod_cast hk_abs
    have hki' := abs_lt.mp hki
    omega
  simp [hk0] at hdiff
  linarith

/-- Sine of the difference of two circle angles `a, b ∈ ℝ / (2πℤ)`. -/
noncomputable def sinDiffAddCircle (a b : AddCircle (2 * Real.pi)) : ℝ :=
  Quotient.liftOn₂ a b (fun x y ↦ Real.sin (x - y)) fun x₁ y₁ x₂ y₂ hx hy ↦ by
    have hx' := QuotientAddGroup.leftRel_apply.mp hx
    have hy' := QuotientAddGroup.leftRel_apply.mp hy
    obtain ⟨k₁, hk₁⟩ := AddSubgroup.mem_zmultiples_iff.mp hx'
    obtain ⟨k₂, hk₂⟩ := AddSubgroup.mem_zmultiples_iff.mp hy'
    have hk1 : -x₁ + x₂ = (k₁ : ℝ) * (2 * Real.pi) := by simpa [zsmul_eq_mul] using hk₁.symm
    have hk2 : -y₁ + y₂ = (k₂ : ℝ) * (2 * Real.pi) := by simpa [zsmul_eq_mul] using hk₂.symm
    have hdiff : x₂ - y₂ = (x₁ - y₁) + ((k₁ - k₂ : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; linarith
    rw [hdiff, Real.sin_add_int_mul_two_pi]

@[simp]
theorem sinDiffAddCircle_mk (x y : ℝ) :
    sinDiffAddCircle (x : AddCircle (2 * Real.pi)) (y : AddCircle (2 * Real.pi)) =
      Real.sin (x - y) := by rfl

/-- The Kuramoto vector field descended to the $N$-torus `Fin N → AddCircle (2 * Real.pi)`. -/
noncomputable def kuramotoTorusField (K : ℝ) (N : ℕ) (θ : Fin N → AddCircle (2 * Real.pi)) :
    EuclideanSpace ℝ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦
    (K / N) * ∑ j : Fin N, sinDiffAddCircle (θ j) (θ i)

@[simp, grind =]
theorem kuramotoTorusField_torusProj (K : ℝ) (N : ℕ) (θ : EuclideanSpace ℝ (Fin N)) :
    kuramotoTorusField K N (torusProj θ) = kuramotoField K N θ := by
  refine PiLp.ext fun i ↦ ?_
  simp [kuramotoTorusField, torusProj_def, sinDiffAddCircle_mk]

private lemma torusProj_realFlow_out (K : ℝ) (N : ℕ) (t : ℝ) (θ : EuclideanSpace ℝ (Fin N)) :
    torusProj (kuramotoRealFlow K N t
      ((WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ Quotient.out (torusProj θ i))) =
      torusProj (kuramotoRealFlow K N t θ) := by
  have hsame :
      torusProj ((WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ Quotient.out (torusProj θ i)) =
        torusProj θ := by
    ext i
    exact Quotient.out_eq' (torusProj θ i)
  obtain ⟨k, hk⟩ := torusProj_eq_iff.mp hsame
  rw [hk, kuramotoRealFlow_add_two_pi_mul, torusProj_eq_iff]
  exact ⟨k, rfl⟩

private lemma isOpenMap_torusProj (N : ℕ) : IsOpenMap (torusProj (N := N)) := by
  have heq : torusProj (N := N) =
      (fun (f : Fin N → ℝ) i ↦ (f i : AddCircle (2 * Real.pi))) ∘
        (EuclideanSpace.equiv (Fin N) ℝ) := rfl
  rw [heq]
  refine IsOpenMap.comp ?_ (EuclideanSpace.equiv (Fin N) ℝ).toHomeomorph.isOpenMap
  intro U hU
  rw [isOpen_pi_iff]
  rintro y ⟨x, hxU, rfl⟩
  rw [isOpen_pi_iff] at hU
  obtain ⟨I, u, hx_mem, hI_sub⟩ := hU x hxU
  refine ⟨I, fun i ↦ (QuotientAddGroup.mk) '' u i, ?_, ?_⟩
  · intro i hi
    exact ⟨QuotientAddGroup.isOpenMap_coe _ (hx_mem i hi).1, ⟨x i, (hx_mem i hi).2, rfl⟩⟩
  · rintro z hz
    have hpre : ∀ i, ∃ w, (i ∈ I → w ∈ u i) ∧ (w : AddCircle (2 * Real.pi)) = z i := by
      intro i
      by_cases hi : i ∈ I
      · rcases hz i hi with ⟨w, hw, hwz⟩
        exact ⟨w, fun _ ↦ hw, hwz⟩
      · obtain ⟨w, hw⟩ := QuotientAddGroup.mk_surjective (z i)
        exact ⟨w, fun h ↦ absurd h hi, hw⟩
    choose w hw_mem hwz using hpre
    refine ⟨w, hI_sub fun i hi ↦ hw_mem i hi, funext hwz⟩

/-- Global flow of `(KMH)` on the $N$-torus `Fin N → AddCircle (2 * Real.pi)`. -/
noncomputable def kuramotoTorusFlow (K : ℝ) (N : ℕ) :
    Flow ℝ (Fin N → AddCircle (2 * Real.pi)) where
  toFun t θ := torusProj (kuramotoRealFlow K N t
    ((WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ Quotient.out (θ i)))
  cont' := by
    have hprod : IsQuotientMap (Prod.map (id : ℝ → ℝ) (torusProj (N := N))) :=
      (IsOpenMap.id.prodMap (isOpenMap_torusProj N)).isQuotientMap
        (continuous_id.prodMap (continuous_torusProj N))
        (surjective_id.prodMap (torusProj_surjective N))
    rw [hprod.continuous_iff]
    have hcomp :
        Function.uncurry (fun t (θ : Fin N → AddCircle (2 * Real.pi)) ↦
          torusProj (kuramotoRealFlow K N t
            ((WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ Quotient.out (θ i)))) ∘
          Prod.map (id : ℝ → ℝ) (torusProj (N := N)) =
        torusProj ∘ Function.uncurry (kuramotoRealFlow K N) := by
      ext ⟨t, θ⟩ i
      exact congrFun (torusProj_realFlow_out K N t θ) i
    rw [hcomp]
    exact (continuous_torusProj N).comp
      ((kuramotoRealFlow K N).continuous continuous_fst continuous_snd)
  map_add' t₁ t₂ θ := by
    obtain ⟨θ0, rfl⟩ := torusProj_surjective N θ
    change torusProj (kuramotoRealFlow K N (t₁ + t₂)
      ((WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ Quotient.out (torusProj θ0 i))) =
      torusProj (kuramotoRealFlow K N t₁ ((WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦
        Quotient.out (torusProj (kuramotoRealFlow K N t₂ ((WithLp.equiv 2 (Fin N → ℝ)).symm
          fun j ↦ Quotient.out (torusProj θ0 j))) i)))
    have hinner :
        torusProj (kuramotoRealFlow K N t₂ ((WithLp.equiv 2 (Fin N → ℝ)).symm fun j ↦
          Quotient.out (torusProj θ0 j))) = torusProj (kuramotoRealFlow K N t₂ θ0) :=
      torusProj_realFlow_out K N t₂ θ0
    rw [torusProj_realFlow_out, hinner, torusProj_realFlow_out, (kuramotoRealFlow K N).map_add]
  map_zero' θ := by
    obtain ⟨θ0, rfl⟩ := torusProj_surjective N θ
    change torusProj (kuramotoRealFlow K N 0
      ((WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ Quotient.out (torusProj θ0 i))) = torusProj θ0
    rw [torusProj_realFlow_out, (kuramotoRealFlow K N).map_zero_apply]

@[simp]
theorem kuramotoTorusFlow_torusProj (K : ℝ) (N : ℕ) (t : ℝ) (θ : EuclideanSpace ℝ (Fin N)) :
    kuramotoTorusFlow K N t (torusProj θ) = torusProj (kuramotoRealFlow K N t θ) :=
  torusProj_realFlow_out K N t θ

/-- Global unstable manifold/set `W^u(θ^\star)` of an equilibrium `θ^\star` on `𝕋^N`. -/
noncomputable def kuramotoUnstableSet (K : ℝ) (N : ℕ) (θstar : Fin N → AddCircle (2 * Real.pi)) :
    Set (Fin N → AddCircle (2 * Real.pi)) :=
  Flow.unstableSet (kuramotoTorusFlow K N) θstar

theorem kuramotoUnstableSet_def (K : ℝ) (N : ℕ) (θstar : Fin N → AddCircle (2 * Real.pi)) :
    kuramotoUnstableSet K N θstar = Flow.unstableSet (kuramotoTorusFlow K N) θstar := by rfl

@[simp, grind =]
theorem mem_kuramotoUnstableSet_iff {K : ℝ} {N : ℕ}
    {θstar ψ : Fin N → AddCircle (2 * Real.pi)} :
    ψ ∈ kuramotoUnstableSet K N θstar ↔
      Tendsto (fun t ↦ kuramotoTorusFlow K N t ψ) atBot (𝓝 θstar) := Flow.mem_unstableSet

/-- `torusProj` maps the real unstable set `Flow.unstableSet (kuramotoRealFlow K N) θstar` onto
`kuramotoUnstableSet K N (torusProj θstar)` (`Step 1–4` bridge between `ℝ^N` and `𝕋^N`). -/
theorem mem_kuramotoUnstableSet_iff_exists_real_unstable (K : ℝ) (N : ℕ)
    (θstar : EuclideanSpace ℝ (Fin N)) (ψ : Fin N → AddCircle (2 * Real.pi)) :
    ψ ∈ kuramotoUnstableSet K N (torusProj θstar) ↔
      ∃ ψlift ∈ Flow.unstableSet (kuramotoRealFlow K N) θstar, torusProj ψlift = ψ := by
  constructor
  · intro hψ
    rw [mem_kuramotoUnstableSet_iff] at hψ
    have hpi : ∀ i : Fin N, ∀ᶠ t in atBot,
        dist (kuramotoTorusFlow K N t ψ i) (torusProj θstar i) < Real.pi / 2 :=
      fun i ↦ ((continuous_apply i).continuousAt.tendsto.comp hψ)
        (Metric.ball_mem_nhds _ (by positivity))
    have hall : ∀ᶠ t in atBot, ∀ i : Fin N,
        dist (kuramotoTorusFlow K N t ψ i) (torusProj θstar i) < Real.pi / 2 :=
      eventually_all.mpr hpi
    obtain ⟨T, hT⟩ := eventually_atBot.mp hall
    obtain ⟨ψ₀, hψ₀⟩ := torusProj_surjective N ψ
    have hflowT := (kuramotoTorusFlow_torusProj K N T ψ₀).symm
    rw [hψ₀] at hflowT
    have hex_near : ∀ i : Fin N, ∃ r : ℝ, |r - θstar i| < Real.pi / 2 ∧
        (r : AddCircle (2 * Real.pi)) = kuramotoTorusFlow K N T ψ i := by
      intro i
      have hdist := hT T le_rfl i
      rw [dist_comm, dist_eq_norm] at hdist
      obtain ⟨d, hd⟩ :=
        QuotientAddGroup.mk_surjective (kuramotoTorusFlow K N T ψ i - torusProj θstar i)
      let d₀ : ℝ := d - round ((2 * Real.pi)⁻¹ * d) * (2 * Real.pi)
      have hmk_d₀ :
          (d₀ : AddCircle (2 * Real.pi)) = kuramotoTorusFlow K N T ψ i - torusProj θstar i := by
        have hmem : (round ((2 * Real.pi)⁻¹ * d) : ℝ) * (2 * Real.pi) ∈
            AddSubgroup.zmultiples (2 * Real.pi) :=
          AddSubgroup.mem_zmultiples_iff.mpr ⟨round ((2 * Real.pi)⁻¹ * d), by simp [zsmul_eq_mul]⟩
        have hq : (d₀ : AddCircle (2 * Real.pi)) = (d : AddCircle (2 * Real.pi)) := by
          rw [QuotientAddGroup.eq]
          dsimp [d₀]
          convert hmem using 1
          ring
        exact hq.trans hd
      have hnorm_d₀ : ‖(d₀ : AddCircle (2 * Real.pi))‖ = |d₀| := by
        rw [hmk_d₀, ← hd]
        exact AddCircle.norm_eq (2 * Real.pi) (x := d)
      have hd₀_abs : |d₀| < Real.pi / 2 := by
        rw [← hnorm_d₀, hmk_d₀]
        simpa [dist_eq_norm, norm_sub_rev] using hdist
      refine ⟨θstar i + d₀, by simpa using hd₀_abs, ?_⟩
      change ((θstar i + d₀ : ℝ) : AddCircle (2 * Real.pi)) = kuramotoTorusFlow K N T ψ i
      have : ((θstar i + d₀ : ℝ) : AddCircle (2 * Real.pi)) =
          torusProj θstar i + (d₀ : AddCircle (2 * Real.pi)) := rfl
      rw [this, hmk_d₀, add_sub_cancel]
    choose r hr_abs hr_eq using hex_near
    let xT : EuclideanSpace ℝ (Fin N) := (WithLp.equiv 2 (Fin N → ℝ)).symm r
    have hxT_proj : torusProj xT = kuramotoTorusFlow K N T ψ := funext hr_eq
    have hxT_orig : torusProj xT = torusProj (kuramotoRealFlow K N T ψ₀) :=
      hxT_proj.trans hflowT.symm
    obtain ⟨k, hk⟩ := torusProj_eq_iff.mp hxT_orig
    let ψlift : EuclideanSpace ℝ (Fin N) :=
      ψ₀ + (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ (k i : ℝ) * (2 * Real.pi)
    have hψlift_proj : torusProj ψlift = ψ := by
      rw [← hψ₀]
      exact torusProj_eq_iff.mpr ⟨k, rfl⟩
    have hflow_ψlift : kuramotoRealFlow K N T ψlift = xT := by
      rw [show ψlift = ψ₀ + _ from rfl, kuramotoRealFlow_add_two_pi_mul, ← hk]
    refine ⟨ψlift, ?_, hψlift_proj⟩
    rw [Flow.mem_unstableSet, Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := min (Real.pi / 2) (ε / (Real.sqrt N + 1))
    have hδ : 0 < δ := lt_min (by positivity) (div_pos hε (by positivity))
    have hev_torus : ∀ᶠ t in atBot, ∀ i : Fin N,
        dist (kuramotoTorusFlow K N t ψ i) (torusProj θstar i) < δ :=
      eventually_all.mpr fun i ↦
        ((continuous_apply i).continuousAt.tendsto.comp hψ)
          (Metric.ball_mem_nhds _ hδ)
    obtain ⟨T₁, hT₁⟩ := eventually_atBot.mp hev_torus
    refine eventually_atBot.mpr ⟨min T T₁, fun t ht ↦ ?_⟩
    have htT : t ≤ T := ht.trans (min_le_left _ _)
    have htT₁ : t ≤ T₁ := ht.trans (min_le_right _ _)
    have hstep_bound : ∀ s ∈ Icc t T, ∀ i : Fin N,
        |kuramotoRealFlow K N s ψlift i - θstar i| < Real.pi / 2 := by
      have hcoord_cont :
          ∀ i : Fin N, Continuous (fun s ↦ |kuramotoRealFlow K N s ψlift i - θstar i|) :=
        fun i ↦ ((EuclideanSpace.proj i).continuous.comp
          ((kuramotoRealFlow K N).continuous continuous_id continuous_const) |>.sub
            continuous_const).abs
      intro s hs i
      by_contra hnot
      push Not at hnot
      let S : Set ℝ := {u ∈ Icc s T | Real.pi / 2 ≤ |kuramotoRealFlow K N u ψlift i - θstar i|}
      have hS_ne : S.Nonempty := ⟨s, ⟨le_rfl, hs.2⟩, hnot⟩
      have hS_closed : IsClosed S :=
        (isClosed_Icc.inter (isClosed_le continuous_const (hcoord_cont i)))
      have hS_bdd : BddAbove S := ⟨T, fun _ hu ↦ hu.1.2⟩
      have hmax_mem : sSup S ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have hT_lt : |kuramotoRealFlow K N T ψlift i - θstar i| < Real.pi / 2 := by
        rw [hflow_ψlift]
        exact hr_abs i
      have hm_lt_T : sSup S < T := by
        rcases eq_or_lt_of_le hmax_mem.1.2 with heq | hlt
        · exfalso; rw [heq] at hmax_mem; linarith [hmax_mem.2, hT_lt]
        · exact hlt
      have hm_gt : Real.pi / 2 ≤ |kuramotoRealFlow K N (sSup S) ψlift i - θstar i| := hmax_mem.2
      have hlt_pi : |kuramotoRealFlow K N (sSup S) ψlift i - θstar i| < Real.pi := by
        have hcont_at :
            ContinuousAt (fun u ↦ |kuramotoRealFlow K N u ψlift i - θstar i|) (sSup S) :=
          (hcoord_cont i).continuousAt
        have heq_pi2 : |kuramotoRealFlow K N (sSup S) ψlift i - θstar i| = Real.pi / 2 := by
          refine le_antisymm ?_ hm_gt
          by_contra hgt
          push Not at hgt
          obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hcont_at
            (|kuramotoRealFlow K N (sSup S) ψlift i - θstar i| - Real.pi / 2) (by linarith)
          let u := min T (sSup S + η / 2)
          have hu_gt : sSup S < u := lt_min hm_lt_T (by linarith)
          have hu_mem : u ∈ S := by
            refine ⟨⟨le_trans hmax_mem.1.1 hu_gt.le, min_le_left _ _⟩, ?_⟩
            have hdu : dist u (sSup S) < η := by
              rw [Real.dist_eq, abs_of_nonneg (by linarith [hu_gt])]
              linarith [min_le_right T (sSup S + η / 2)]
            have hdiff := hball hdu
            rw [Real.dist_eq] at hdiff
            have hsub_le :
                |kuramotoRealFlow K N (sSup S) ψlift i - θstar i| -
                  |kuramotoRealFlow K N u ψlift i - θstar i| ≤
                |(|kuramotoRealFlow K N u ψlift i - θstar i| -
                  |kuramotoRealFlow K N (sSup S) ψlift i - θstar i|)| :=
              (le_abs_self _).trans_eq (abs_sub_comm _ _)
            linarith
          exact absurd (le_csSup hS_bdd hu_mem) (not_le_of_gt hu_gt)
        linarith [Real.pi_pos]
      have htorus_eq : (kuramotoRealFlow K N (sSup S) ψlift i : AddCircle (2 * Real.pi)) =
          kuramotoTorusFlow K N (sSup S) ψ i := by
        rw [← hψlift_proj, kuramotoTorusFlow_torusProj]
        rfl
      have hnorm_eq :
          ‖((kuramotoRealFlow K N (sSup S) ψlift i - θstar i : ℝ) : AddCircle (2 * Real.pi))‖ =
            |kuramotoRealFlow K N (sSup S) ψlift i - θstar i| := by
        rw [AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne']
        rw [abs_of_pos Real.two_pi_pos]
        linarith
      have hdist_lt :
          dist (kuramotoTorusFlow K N (sSup S) ψ i) (torusProj θstar i) < Real.pi / 2 :=
        hT (sSup S) hmax_mem.1.2 i
      rw [dist_eq_norm, ← htorus_eq, torusProj_def] at hdist_lt
      have hsub_coe : (kuramotoRealFlow K N (sSup S) ψlift i : AddCircle (2 * Real.pi)) -
          (θstar i : AddCircle (2 * Real.pi)) =
          ((kuramotoRealFlow K N (sSup S) ψlift i - θstar i : ℝ) :
            AddCircle (2 * Real.pi)) := rfl
      rw [hsub_coe, hnorm_eq] at hdist_lt
      linarith
    have hcoord_t : ∀ i : Fin N, |kuramotoRealFlow K N t ψlift i - θstar i| < δ := by
      intro i
      have hlt_pi2 := hstep_bound t ⟨le_rfl, htT⟩ i
      have hnorm_eq :
          ‖((kuramotoRealFlow K N t ψlift i - θstar i : ℝ) : AddCircle (2 * Real.pi))‖ =
            |kuramotoRealFlow K N t ψlift i - θstar i| := by
        rw [AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne',
          abs_of_pos Real.two_pi_pos]
        linarith [Real.pi_pos]
      have htorus_t := hT₁ t htT₁ i
      rw [dist_eq_norm, ← hψlift_proj, kuramotoTorusFlow_torusProj, torusProj_def,
        torusProj_def] at htorus_t
      have hsub_coe : ((kuramotoRealFlow K N t ψlift i : ℝ) : AddCircle (2 * Real.pi)) -
          (θstar i : AddCircle (2 * Real.pi)) =
          ((kuramotoRealFlow K N t ψlift i - θstar i : ℝ) : AddCircle (2 * Real.pi)) := rfl
      rwa [hsub_coe, hnorm_eq] at htorus_t
    rw [dist_eq_norm, PiLp.norm_eq_of_L2]
    have hsq : ∑ i : Fin N, ‖kuramotoRealFlow K N t ψlift i - θstar i‖ ^ 2 ≤
        (Real.sqrt N * δ) ^ 2 := by
      calc ∑ i : Fin N, ‖kuramotoRealFlow K N t ψlift i - θstar i‖ ^ 2
          ≤ ∑ _i : Fin N, δ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Real.norm_eq_abs]
            have hlb : -δ ≤ |kuramotoRealFlow K N t ψlift i - θstar i| := by
              linarith [abs_nonneg (kuramotoRealFlow K N t ψlift i - θstar i)]
            exact sq_le_sq' hlb (hcoord_t i).le
        _ = (N : ℝ) * δ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = (Real.sqrt N * δ) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    have hsqrt : Real.sqrt (∑ i : Fin N, ‖kuramotoRealFlow K N t ψlift i - θstar i‖ ^ 2) ≤
        Real.sqrt N * δ :=
      (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    refine hsqrt.trans_lt ?_
    have hδ_le : δ ≤ ε / (Real.sqrt N + 1) := min_le_right _ _
    calc Real.sqrt N * δ ≤ Real.sqrt N * (ε / (Real.sqrt N + 1)) :=
          mul_le_mul_of_nonneg_left hδ_le (Real.sqrt_nonneg _)
      _ < (Real.sqrt N + 1) * (ε / (Real.sqrt N + 1)) := by
          gcongr
          linarith
      _ = ε := mul_div_cancel₀ _ (by positivity)
  · rintro ⟨ψlift, hψlift, rfl⟩
    rw [mem_kuramotoUnstableSet_iff]
    rw [Flow.mem_unstableSet] at hψlift
    have hfun : (fun t ↦ kuramotoTorusFlow K N t (torusProj ψlift)) =
        torusProj ∘ (fun t ↦ kuramotoRealFlow K N t ψlift) := by
      ext t i
      exact congrFun (kuramotoTorusFlow_torusProj K N t ψlift) i
    rw [hfun]
    exact ((continuous_torusProj N).continuousAt.tendsto).comp hψlift

end Flows

/-! ### 4. Equilibria Classification -/

section Equilibria

/-- Condition `(A)`: all components of `θ` differ by integer multiples of `π`. -/
def HasPiMultipleDiff {N : ℕ} (θ : Fin N → ℝ) : Prop :=
  ∀ i j : Fin N, ∃ k : ℤ, θ i - θ j = k * Real.pi

theorem hasPiMultipleDiff_def {N : ℕ} (θ : Fin N → ℝ) :
    HasPiMultipleDiff θ = ∀ i j : Fin N, ∃ k : ℤ, θ i - θ j = k * Real.pi := by rfl

@[simp, grind =]
theorem hasPiMultipleDiff_iff {N : ℕ} {θ : Fin N → ℝ} :
    HasPiMultipleDiff θ ↔ ∀ i j : Fin N, ∃ k : ℤ, θ i - θ j = k * Real.pi := by rfl

/-- Condition `(B)`: general incoherent equilibrium `∑_j exp(i θ_j) = 0`. -/
def IsGeneralIncoherent {N : ℕ} (θ : Fin N → ℝ) : Prop :=
  ∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ)) = 0

theorem isGeneralIncoherent_def {N : ℕ} (θ : Fin N → ℝ) :
    IsGeneralIncoherent θ = (∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ)) = 0) := by rfl

@[simp, grind =]
theorem isGeneralIncoherent_iff {N : ℕ} {θ : Fin N → ℝ} :
    IsGeneralIncoherent θ ↔ ∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ)) = 0 := by rfl

/-- Coherent equilibrium `(q, ..., q)` in `EuclideanSpace ℝ (Fin N)`. -/
noncomputable def coherentEquilibrium (N : ℕ) (q : ℝ) : EuclideanSpace ℝ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm fun _ ↦ q

@[simp, grind =]
theorem coherentEquilibrium_apply (N : ℕ) (q : ℝ) (i : Fin N) :
    coherentEquilibrium N q i = q := by rfl

/-- `J`-partially coherent equilibrium: `J` oscillators at `q + π`, remaining `N - J` at `q`. -/
noncomputable def partiallyCoherentEquilibrium (N J : ℕ) (q : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ if (i : ℕ) < J then q + Real.pi else q

@[simp, grind =]
theorem partiallyCoherentEquilibrium_apply (N J : ℕ) (q : ℝ) (i : Fin N) :
    partiallyCoherentEquilibrium N J q i = if (i : ℕ) < J then q + Real.pi else q := by rfl

/-- Symmetric incoherent equilibrium `θ^N_q` with `(θ^N_q)_i = π(2i + 1 - N)/N + q` (for
`0`-indexed `i : Fin N`), having exact mean phase `q`. -/
noncomputable def incoherentEquilibrium (N : ℕ) (q : ℝ) : EuclideanSpace ℝ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦
    Real.pi * ((2 * (i : ℝ) + 1 - N) / N) + q

@[simp, grind =]
theorem incoherentEquilibrium_apply (N : ℕ) (q : ℝ) (i : Fin N) :
    incoherentEquilibrium N q i = Real.pi * ((2 * (i : ℝ) + 1 - N) / N) + q := by rfl

theorem kuramotoMeanPhase_incoherentEquilibrium {N : ℕ} (hN : 0 < N) (q : ℝ) :
    kuramotoMeanPhase (incoherentEquilibrium N q) = q := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [kuramotoMeanPhase_def]
  have hsum_idx : ∑ i : Fin N, (i : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    have hnat : 2 * ∑ i : Fin N, (i : ℕ) = N * (N - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k), mul_comm]
      exact Finset.sum_range_id_mul_two N
    have hcast : ((2 * ∑ i : Fin N, (i : ℕ) : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    push_cast at hcast
    rw [Nat.cast_sub hN] at hcast
    have hreal : (2 : ℝ) * ∑ i : Fin N, (i : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
      simpa using hcast
    linarith
  have hsum :
      (∑ i : Fin N, (Real.pi * ((2 * (i : ℝ) + 1 - N) / N) + q)) = (N : ℝ) * q := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hnum : (∑ i : Fin N, (2 * (i : ℝ) + 1 - N) / N) = 0 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        nsmul_eq_mul, hsum_idx]
      have hzero : 2 * ((N : ℝ) * ((N : ℝ) - 1) / 2) + (N : ℝ) * 1 - (N : ℝ) * (N : ℝ) = 0 := by
        ring
      rw [hzero, zero_div]
    rw [hnum, mul_zero, zero_add]
  simp_rw [incoherentEquilibrium_apply]
  rw [hsum, inv_mul_cancel_left₀ hN0]

private lemma sin_sub_eq_im_cexp {N : ℕ} (θ : Fin N → ℝ) (i : Fin N) :
    (∑ j : Fin N, Real.sin (θ j - θ i)) =
      (Complex.exp (-Complex.I * (θ i : ℂ)) *
        ∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ))).im := by
  rw [Finset.mul_sum]
  simp only [Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Complex.exp_add]
  have harg : -Complex.I * (θ i : ℂ) + Complex.I * (θ j : ℂ) =
      ↑(θ j - θ i) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]

/-- Algebraic classification of equilibria (`Nguyen et al. 2023, Prop. 5`): for `K > 0` and
`N ≥ 1`, `θ` is an equilibrium of `(KMH)` if and only if either all pairwise differences are
integer multiples of `π` (`HasPiMultipleDiff θ`) or
`∑_j exp(i θ_j) = 0` (`IsGeneralIncoherent θ`). -/
theorem kuramotoField_eq_zero_iff_or {K : ℝ} (hK : 0 < K) {N : ℕ} (hN : 0 < N)
    (θ : EuclideanSpace ℝ (Fin N)) :
    kuramotoField K N θ = 0 ↔ HasPiMultipleDiff θ ∨ IsGeneralIncoherent θ := by
  have hKN : K / N ≠ 0 := div_ne_zero hK.ne' (Nat.cast_ne_zero.mpr hN.ne')
  constructor
  · intro h0
    by_cases hZ : ∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ)) = 0
    · exact Or.inr hZ
    · left
      intro i j
      let Z : ℂ := ∑ l : Fin N, Complex.exp (Complex.I * (θ l : ℂ))
      have hZ_ne : Z ≠ 0 := hZ
      have hcoord : ∀ k : Fin N, (Complex.exp (-Complex.I * (θ k : ℂ)) * Z).im = 0 := by
        intro k
        have hk := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x k) h0
        simp only [kuramotoField_apply, PiLp.zero_apply, mul_eq_zero, hKN, false_or] at hk
        rwa [sin_sub_eq_im_cexp] at hk
      have harg_k : ∀ k : Fin N, ∃ m : ℤ, Z.arg - θ k = m * Real.pi := by
        intro k
        let w : ℂ := Complex.exp (-Complex.I * (θ k : ℂ)) * Z
        have hw_im : w.im = 0 := hcoord k
        have hZ_polar : Z = (‖Z‖ : ℂ) * Complex.exp (Complex.I * (Z.arg : ℂ)) := by
          have h := (Complex.norm_mul_exp_arg_mul_I Z).symm
          rwa [mul_comm (Z.arg : ℂ) Complex.I] at h
        have hw_polar : w = (‖Z‖ : ℂ) * Complex.exp (↑(Z.arg - θ k) * Complex.I) := by
          dsimp [w]
          conv_lhs => rw [hZ_polar]
          calc Complex.exp (-Complex.I * (θ k : ℂ)) *
                ((‖Z‖ : ℂ) * Complex.exp (Complex.I * (Z.arg : ℂ)))
              = (‖Z‖ : ℂ) *
                  (Complex.exp (-Complex.I * (θ k : ℂ)) *
                    Complex.exp (Complex.I * (Z.arg : ℂ))) := by
                ring
            _ = (‖Z‖ : ℂ) * Complex.exp (↑(Z.arg - θ k) * Complex.I) := by
                rw [← Complex.exp_add]
                congr 2; push_cast; ring
        have hsin : Real.sin (Z.arg - θ k) = 0 := by
          have him := congrArg Complex.im hw_polar
          rw [hw_im, Complex.exp_mul_I] at him
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
            Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add, zero_mul,
            Complex.cos_ofReal_im, Complex.sin_ofReal_re] at him
          have hnorm_pos : ‖Z‖ ≠ 0 := norm_ne_zero_iff.mpr hZ_ne
          exact (mul_eq_zero.mp him.symm).resolve_left hnorm_pos
        obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin
        exact ⟨m, hm.symm⟩
      obtain ⟨mi, hmi⟩ := harg_k i
      obtain ⟨mj, hmj⟩ := harg_k j
      refine ⟨mj - mi, ?_⟩
      push_cast
      linarith
  · rintro (hA | hB)
    · ext i
      simp only [kuramotoField_apply, PiLp.zero_apply, mul_eq_zero, hKN, false_or]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      obtain ⟨k, hk⟩ := hA j i
      rw [hk]
      exact Real.sin_int_mul_pi k
    · ext i
      simp only [kuramotoField_apply, PiLp.zero_apply, mul_eq_zero, hKN, false_or]
      rw [sin_sub_eq_im_cexp, hB, mul_zero, Complex.zero_im]

/-- Every coherent configuration is an equilibrium of `(KMH)`. -/
theorem kuramotoField_coherentEquilibrium (K : ℝ) (N : ℕ) (q : ℝ) :
    kuramotoField K N (coherentEquilibrium N q) = 0 := by
  ext i; simp [kuramotoField_apply]

/-- Every `J`-partially coherent configuration is an equilibrium of `(KMH)`. -/
theorem kuramotoField_partiallyCoherentEquilibrium (K : ℝ) (N J : ℕ) (q : ℝ) :
    kuramotoField K N (partiallyCoherentEquilibrium N J q) = 0 := by
  ext i
  simp only [kuramotoField_apply, partiallyCoherentEquilibrium_apply, PiLp.zero_apply]
  suffices h : ∀ j : Fin N,
      Real.sin ((if (j : ℕ) < J then q + Real.pi else q) -
        (if (i : ℕ) < J then q + Real.pi else q)) = 0 by
    simp [h]
  intro j
  split_ifs <;> simp

private lemma complex_geom_sum_eq_zero {z : ℂ} {N : ℕ} (hz1 : z ≠ 1) (hzN : z ^ N = 1) :
    ∑ j : Fin N, z ^ (j : ℕ) = 0 := by
  have hmul : ∀ n : ℕ, (z - 1) * ∑ j : Fin n, z ^ (j : ℕ) = z ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [mul_add, ih]
        ring
  have hN := hmul N
  rw [hzN, sub_self] at hN
  exact (mul_eq_zero.mp hN).resolve_left (sub_ne_zero.mpr hz1)

/-- Every incoherent equilibrium `θ^N_q` (`2 ≤ N`) satisfies condition `(B)`:
`∑_j exp(i (θ^N_q)_j) = 0`. -/
theorem isGeneralIncoherent_incoherentEquilibrium {N : ℕ} (hN : 2 ≤ N) (q : ℝ) :
    IsGeneralIncoherent (incoherentEquilibrium N q) := by
  rw [isGeneralIncoherent_iff]
  have hNpos : 0 < N := by omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hN0c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  let ζ : ℂ := Complex.exp (↑(2 * Real.pi / N) * Complex.I)
  have hζ1 : ζ ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have hm_re : 2 * Real.pi / N = m * (2 * Real.pi) := by
      have him := congrArg Complex.im hm
      simpa [mul_comm] using him
    have hm_eq : (m : ℝ) * N = 1 := by
      have : 2 * Real.pi = m * (2 * Real.pi) * N := (div_eq_iff hN0).mp hm_re
      nlinarith [Real.pi_pos]
    have hmi : m * (N : ℤ) = 1 := by exact_mod_cast hm_eq
    have hdvd : (N : ℤ) ∣ 1 := ⟨m, by rw [mul_comm]; exact hmi.symm⟩
    have hN_le : (N : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hdvd
    omega
  have hζN : ζ ^ N = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have harg : (N : ℂ) * (↑(2 * Real.pi / N) * Complex.I) = 2 * Real.pi * Complex.I := by
      push_cast
      field_simp [hN0c]
    rw [harg, Complex.exp_two_pi_mul_I]
  have hgeom : ∑ j : Fin N, ζ ^ (j : ℕ) = 0 := complex_geom_sum_eq_zero hζ1 hζN
  let c₀ : ℂ := Complex.exp (↑(Real.pi * ((1 - (N : ℝ)) / N) + q) * Complex.I)
  have hterm : ∀ j : Fin N,
      Complex.exp (Complex.I * (incoherentEquilibrium N q j : ℂ)) = c₀ * ζ ^ (j : ℕ) := by
    intro j
    dsimp [c₀, ζ]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    change Complex.I * (Real.pi * ((2 * (j : ℝ) + 1 - N) / N) + q : ℝ) = _
    push_cast
    field_simp [hN0c]
    ring
  simp_rw [hterm, ← Finset.mul_sum, hgeom, mul_zero]

/-- For `N ≥ 3`, the incoherent equilibrium `θ^N_q` also satisfies `∑_j exp(2i (θ^N_q)_j) = 0`. -/
theorem sum_cexp_two_incoherentEquilibrium {N : ℕ} (hN : 3 ≤ N) (q : ℝ) :
    ∑ j : Fin N, Complex.exp (2 * Complex.I * (incoherentEquilibrium N q j : ℂ)) = 0 := by
  have hNpos : 0 < N := by omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hN0c : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  let ζ : ℂ := Complex.exp (↑(4 * Real.pi / N) * Complex.I)
  have hζ1 : ζ ≠ 1 := by
    intro h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have hm_re : 4 * Real.pi / N = m * (2 * Real.pi) := by
      have him := congrArg Complex.im hm
      simpa [mul_comm] using him
    have hm_eq : (m : ℝ) * N = 2 := by
      have : 4 * Real.pi = m * (2 * Real.pi) * N := (div_eq_iff hN0).mp hm_re
      nlinarith [Real.pi_pos]
    have hmi : m * (N : ℤ) = 2 := by exact_mod_cast hm_eq
    have hdvd : (N : ℤ) ∣ 2 := ⟨m, by rw [mul_comm]; exact hmi.symm⟩
    have hN_le : (N : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) hdvd
    omega
  have hζN : ζ ^ N = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have harg : (N : ℂ) * (↑(4 * Real.pi / N) * Complex.I) =
        ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hN0c]; ring
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hgeom : ∑ j : Fin N, ζ ^ (j : ℕ) = 0 := complex_geom_sum_eq_zero hζ1 hζN
  let c₀ : ℂ := Complex.exp (↑(2 * (Real.pi * ((1 - (N : ℝ)) / N) + q)) * Complex.I)
  have hterm : ∀ j : Fin N,
      Complex.exp (2 * Complex.I * (incoherentEquilibrium N q j : ℂ)) = c₀ * ζ ^ (j : ℕ) := by
    intro j
    dsimp [c₀, ζ]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    change 2 * Complex.I * (Real.pi * ((2 * (j : ℝ) + 1 - N) / N) + q : ℝ) = _
    push_cast
    field_simp [hN0c]
    ring
  simp_rw [hterm, ← Finset.mul_sum, hgeom, mul_zero]

/-- Every incoherent configuration `θ^N_q` is an equilibrium of `(KMH)`. -/
theorem kuramotoField_incoherentEquilibrium (K : ℝ) {N : ℕ} (hN : 2 ≤ N) (q : ℝ) :
    kuramotoField K N (incoherentEquilibrium N q) = 0 := by
  ext i
  simp only [kuramotoField_apply, PiLp.zero_apply]
  have hzero :
      (∑ j : Fin N,
        Real.sin (incoherentEquilibrium N q j - incoherentEquilibrium N q i)) = 0 := by
    rw [sin_sub_eq_im_cexp,
      isGeneralIncoherent_iff.mp (isGeneralIncoherent_incoherentEquilibrium hN q),
      mul_zero, Complex.zero_im]
  rw [hzero, mul_zero]

/-- Any real equilibrium `θstar` projects to a rest point of `kuramotoTorusFlow K N`. -/
theorem kuramotoTorusFlow_eq_self_of_kuramotoField_eq_zero {K : ℝ} {N : ℕ}
    {θstar : EuclideanSpace ℝ (Fin N)} (hθ : kuramotoField K N θstar = 0) (t : ℝ) :
    kuramotoTorusFlow K N t (torusProj θstar) = torusProj θstar := by
  rw [kuramotoTorusFlow_torusProj]
  have hreal : kuramotoRealFlow K N t θstar = θstar :=
    (TauCeti.forall_flowOfLipschitz_eq_self_iff (lipschitzWith_kuramotoField K N) θstar).mpr hθ t
  rw [hreal]

end Equilibria

/-! ### 5. Complementary Trigonometric Identities (Appendix A) -/

section AppendixTrig

private lemma complex_arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = Real.arctan (z.im / z.re) := by
  let θ := Real.arctan (z.im / z.re)
  have hθ_mem : θ ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hb := Real.arctan_mem_Ioo (z.im / z.re)
    exact ⟨by linarith [hb.1, Real.pi_pos], by linarith [hb.2, Real.pi_pos]⟩
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (Real.arctan_mem_Ioo _)
  let r : ℝ := z.re / Real.cos θ
  have hr_pos : 0 < r := div_pos hz hcos_pos
  have htan : Real.tan θ = z.im / z.re := Real.tan_arctan (z.im / z.re)
  have hsin : r * Real.sin θ = z.im := by
    have h1 : Real.sin θ = Real.tan θ * Real.cos θ := by
      rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_pos.ne']
    rw [h1, htan]
    dsimp [r]
    field_simp [hcos_pos.ne', hz.ne']
  have hcos : r * Real.cos θ = z.re := by
    dsimp [r]
    field_simp [hcos_pos.ne']
  have hz_eq : (r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) = z := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul]
      simpa using hcos
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.I_re, Complex.I_im, mul_one, add_zero, zero_add, zero_mul]
      exact hsin
  conv_lhs => rw [← hz_eq]
  change ((r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I)).arg = θ
  exact Complex.arg_mul_cos_add_sin_mul_I hr_pos hθ_mem

/-- Equation `\eqref{trig_1}` (`Appendix A`): for `β ∈ [0, 1)` and `α ∈ ℝ`,
`Arg ((1 - β e^{-iα}) / (1 - β e^{iα})) = 2 arctan (β sin α / (1 - β cos α))`. -/
theorem arg_one_sub_mul_cexp_div {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (α : ℝ) :
    Complex.arg ((1 - (β : ℂ) * Complex.exp (-Complex.I * α)) /
        (1 - (β : ℂ) * Complex.exp (Complex.I * α))) =
      2 * Real.arctan (β * Real.sin α / (1 - β * Real.cos α)) := by
  let z : ℂ := 1 - (β : ℂ) * Complex.exp (Complex.I * α)
  have hz_re : z.re = 1 - β * Real.cos α := by
    dsimp [z]
    rw [mul_comm Complex.I (α : ℂ), Complex.exp_mul_I]
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have hz_im : z.im = -(β * Real.sin α) := by
    dsimp [z]
    rw [mul_comm Complex.I (α : ℂ), Complex.exp_mul_I]
    simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have hz_re_pos : 0 < z.re := by
    rw [hz_re]
    nlinarith [Real.cos_le_one α, Real.neg_one_le_cos α]
  have hz_ne : z ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hz_re_pos; exact lt_irrefl 0 hz_re_pos
  have hz_conj : (starRingEnd ℂ) z = 1 - (β : ℂ) * Complex.exp (-Complex.I * α) := by
    dsimp [z]
    simp only [map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp
  let θ := Real.arctan (β * Real.sin α / (1 - β * Real.cos α))
  have hθ_lt : |θ| < Real.pi / 2 := by
    have hmem := Real.arctan_mem_Ioo (β * Real.sin α / (1 - β * Real.cos α))
    exact abs_lt.mpr ⟨hmem.1, hmem.2⟩
  have h2θ_mem : 2 * θ ∈ Set.Ioc (-Real.pi) Real.pi := by
    have := abs_lt.mp hθ_lt
    exact ⟨by linarith, by linarith⟩
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo (Real.arctan_mem_Ioo _)
  have hz_polar : z = (‖z‖ : ℂ) * (Real.cos (-θ) + Real.sin (-θ) * Complex.I) := by
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have htan : Real.tan θ = β * Real.sin α / (1 - β * Real.cos α) := Real.tan_arctan _
    have hnorm_sq : ‖z‖ ^ 2 = (1 - β * Real.cos α) ^ 2 + (β * Real.sin α) ^ 2 := by
      have : ‖z‖ ^ 2 = Complex.normSq z := (Complex.normSq_eq_norm_sq z).symm
      rw [this, Complex.normSq_apply, hz_re, hz_im]
      ring
    have hcos_eq : Real.cos θ = (1 - β * Real.cos α) / ‖z‖ := by
      have hsec : 1 + (Real.tan θ) ^ 2 = ((Real.cos θ) ^ 2)⁻¹ := by
        rw [Real.tan_eq_sin_div_cos]
        field_simp [hcos_pos.ne']
        rw [Real.cos_sq_add_sin_sq]
      have hlhs : 1 + (Real.tan θ) ^ 2 = (‖z‖ / (1 - β * Real.cos α)) ^ 2 := by
        rw [htan]
        have hpos1 : 0 < 1 - β * Real.cos α := by rwa [← hz_re]
        field_simp [hpos1.ne']
        linarith
      have hcos_sq : (Real.cos θ) ^ 2 = ((1 - β * Real.cos α) / ‖z‖) ^ 2 := by
        rw [hlhs] at hsec
        have := congrArg Inv.inv hsec
        rw [inv_inv] at this
        simpa [div_pow, inv_div] using this.symm
      have hpos1 : 0 < (1 - β * Real.cos α) / ‖z‖ := div_pos (by rwa [← hz_re]) hnorm_pos
      exact (sq_eq_sq₀ hcos_pos.le hpos1.le).mp hcos_sq
    have hsin_eq : Real.sin θ = (β * Real.sin α) / ‖z‖ := by
      have hsin_tan : Real.sin θ = Real.tan θ * Real.cos θ := by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_pos.ne']
      rw [hsin_tan, htan, hcos_eq]
      have hpos1 : 0 < 1 - β * Real.cos α := by rwa [← hz_re]
      field_simp [hpos1.ne', hnorm_pos.ne']
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, Real.cos_neg]
      rw [add_zero, hcos_eq, mul_div_cancel₀ _ hnorm_pos.ne', hz_re]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.I_re, Complex.I_im, mul_one, add_zero, zero_add, zero_mul, Real.sin_neg]
      rw [hsin_eq, mul_neg, mul_div_cancel₀ _ hnorm_pos.ne', hz_im]
  have hratio : (starRingEnd ℂ) z / z =
      Complex.cos ((2 * θ : ℝ) : ℂ) + Complex.sin ((2 * θ : ℝ) : ℂ) * Complex.I := by
    have hz_exp : z = (‖z‖ : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
      conv_lhs => rw [hz_polar]
      rw [show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hconj_exp : (starRingEnd ℂ) z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      conv_lhs => rw [hz_exp]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      congr 2
      simp
    rw [hconj_exp]
    conv_lhs => arg 2; rw [hz_exp]
    have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne)
    rw [mul_div_mul_left _ _ hnorm_ne, ← Complex.exp_sub,
      show (θ : ℂ) * Complex.I - -(θ : ℂ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I]
  rw [← hz_conj, hratio]
  exact Complex.arg_cos_add_sin_mul_I h2θ_mem

/-- Equation `\eqref{trig_2}` (`Appendix A`): for `β ∈ [0, 1)` and `α ∈ (-π, π)`,
`arctan (((1 + β) / (1 - β)) tan (α / 2)) - arctan (β sin α / (1 - β cos α)) = α / 2`. -/
theorem arctan_tan_half_sub_arctan {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {α : ℝ} (hα1 : -Real.pi < α) (hα2 : α < Real.pi) :
    Real.arctan ((1 + β) / (1 - β) * Real.tan (α / 2)) -
        Real.arctan (β * Real.sin α / (1 - β * Real.cos α)) = α / 2 := by
  set a := Real.arctan ((1 + β) / (1 - β) * Real.tan (α / 2))
  set b := Real.arctan (β * Real.sin α / (1 - β * Real.cos α))
  set c := α / 2
  have ha_mem : a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := Real.arctan_mem_Ioo _
  have hb_mem : b ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := Real.arctan_mem_Ioo _
  have hc_mem : c ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    dsimp [c]; constructor <;> linarith
  have hcos_c : 0 < Real.cos c := Real.cos_pos_of_mem_Ioo hc_mem
  have hcos_a : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ha_mem
  have hcos_b : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo hb_mem
  have hden_β : 0 < 1 - β := sub_pos.mpr hβ1
  have hsin_α : Real.sin α = 2 * Real.sin c * Real.cos c := by
    have h := Real.sin_two_mul c
    rwa [show 2 * c = α by dsimp [c]; ring] at h
  have hcos_α : Real.cos α = Real.cos c ^ 2 - Real.sin c ^ 2 := by
    have h1 := Real.cos_two_mul c
    have h2 := Real.cos_sq_add_sin_sq c
    rw [show 2 * c = α by dsimp [c]; ring] at h1
    linarith
  have hsin_sq : Real.sin c ^ 2 = 1 - Real.cos c ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq c]
  have hsin_a : Real.sin a = (1 + β) / (1 - β) * Real.tan c * Real.cos a := by
    have h := Real.tan_eq_sin_div_cos a
    rw [Real.tan_arctan] at h
    exact ((eq_div_iff hcos_a.ne').mp h).symm
  have hsin_b : Real.sin b = (β * Real.sin α / (1 - β * Real.cos α)) * Real.cos b := by
    have h := Real.tan_eq_sin_div_cos b
    rw [Real.tan_arctan] at h
    exact ((eq_div_iff hcos_b.ne').mp h).symm
  have hden_pos : 0 < 1 - β * (Real.cos c ^ 2 - Real.sin c ^ 2) := by
    rw [← hcos_α]
    nlinarith [Real.cos_le_one α, Real.neg_one_le_cos α]
  have htan_c : Real.tan c = Real.sin c / Real.cos c := Real.tan_eq_sin_div_cos c
  have hsin_diff : Real.sin (a - (b + c)) = 0 := by
    rw [Real.sin_sub, Real.sin_add, Real.cos_add, hsin_a, hsin_b, htan_c, hsin_α, hcos_α]
    field_simp [hden_β.ne', hcos_c.ne', hden_pos.ne']
    ring_nf
    rw [show Real.sin c ^ 3 = Real.sin c * Real.sin c ^ 2 by ring, hsin_sq]
    ring
  have hcos_diff_pos : 0 < Real.cos (a - (b + c)) := by
    rw [Real.cos_sub, Real.cos_add, Real.sin_add, hsin_a, hsin_b, htan_c, hsin_α, hcos_α]
    have hnum : 0 < Real.cos a * Real.cos b *
        ((1 - β) ^ 2 * Real.cos c ^ 2 + (1 + β) ^ 2 * Real.sin c ^ 2) := by
      have h1 : 0 < (1 - β) ^ 2 * Real.cos c ^ 2 + (1 + β) ^ 2 * Real.sin c ^ 2 := by
        have : 0 < (1 - β) ^ 2 * Real.cos c ^ 2 :=
          mul_pos (sq_pos_of_pos hden_β) (sq_pos_of_pos hcos_c)
        have : 0 ≤ (1 + β) ^ 2 * Real.sin c ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
        linarith
      exact mul_pos (mul_pos hcos_a hcos_b) h1
    have hden_all : 0 < (1 - β) * (1 - β * (Real.cos c ^ 2 - Real.sin c ^ 2)) * Real.cos c :=
      mul_pos (mul_pos hden_β hden_pos) hcos_c
    have hsimp :
        Real.cos a * (Real.cos b * Real.cos c - (β * (2 * Real.sin c * Real.cos c) /
          (1 - β * (Real.cos c ^ 2 - Real.sin c ^ 2)) * Real.cos b) * Real.sin c) +
          ((1 + β) / (1 - β) * (Real.sin c / Real.cos c) * Real.cos a) *
            (β * (2 * Real.sin c * Real.cos c) /
              (1 - β * (Real.cos c ^ 2 - Real.sin c ^ 2)) * Real.cos b * Real.cos c +
              Real.cos b * Real.sin c) =
          (Real.cos a * Real.cos b *
            ((1 - β) ^ 2 * Real.cos c ^ 2 + (1 + β) ^ 2 * Real.sin c ^ 2)) /
            ((1 - β) * (1 - β * (Real.cos c ^ 2 - Real.sin c ^ 2)) * Real.cos c) := by
      field_simp [hden_β.ne', hcos_c.ne', hden_pos.ne']
      ring_nf
      rw [show Real.sin c ^ 4 = (Real.sin c ^ 2) ^ 2 by ring, hsin_sq]
      ring
    rw [hsimp]
    exact div_pos hnum hden_all
  obtain ⟨k, hk0⟩ := Real.sin_eq_zero_iff.mp hsin_diff
  have hk : a - (b + c) = (k : ℝ) * Real.pi := hk0.symm
  have hbound : |a - (b + c)| < 3 * Real.pi / 2 := by
    rw [abs_lt]
    constructor <;> linarith [ha_mem.1, ha_mem.2, hb_mem.1, hb_mem.2, hc_mem.1, hc_mem.2]
  have hk_abs : |k| ≤ 1 := by
    have hk_real : |(k : ℝ)| < 3 / 2 := by
      have hmul : |(k : ℝ)| * Real.pi < 3 / 2 * Real.pi := by
        calc |(k : ℝ)| * Real.pi = |(k : ℝ) * Real.pi| := by
              rw [abs_mul, abs_of_pos Real.pi_pos]
          _ = |a - (b + c)| := by rw [hk]
          _ < 3 / 2 * Real.pi := by linarith
      exact lt_of_mul_lt_mul_right hmul Real.pi_pos.le
    have : |(k : ℝ)| < 2 := lt_trans hk_real (by norm_num)
    have hki : |k| < 2 := by exact_mod_cast this
    omega
  have hk_zero : k = 0 := by
    have hle := abs_le.mp hk_abs
    have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · exfalso; rw [hk] at hcos_diff_pos; simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        Real.cos_neg, Real.cos_pi] at hcos_diff_pos; linarith
    · rfl
    · exfalso; rw [hk] at hcos_diff_pos; simp only [Int.cast_one, one_mul,
        Real.cos_pi] at hcos_diff_pos; linarith
  have hdiff0 : a - (b + c) = 0 := by rw [hk, hk_zero]; simp
  change a - b = c
  linarith

end AppendixTrig

end Papers.arxiv_2608_24453
