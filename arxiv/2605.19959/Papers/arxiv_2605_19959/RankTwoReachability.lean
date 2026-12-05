module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamidreza Kamkari, Mohammad Sina Nabizadeh,
   Justin Solomon, "Learning Orthonormal Bases for Function Spaces", arXiv:2605.19959 (v1),
   https://arxiv.org/abs/2605.19959. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.CompactOpen
public import Papers.arxiv_2605_19959.GivensFactorization

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Exact Time-Dependent Rank-2 Reachability of $\mathcal{SO}(\mathrm{fin})$

Proves Lemma 3 of Kamkari, Nabizadeh, and Solomon (`arXiv:2605.19959v1`): every `Q ∈ soFin H` is
reached at any `T > 0` by a continuous rank-2 skew-adjoint flow
(`soFin H ⊆ rankTwoReachableSet H T`), with exact continuous spacetime reachability on
$L^2(\Omega, \mu)$ for continuous active subspaces and a Haar step counterexample.

## Main declarations

- `Papers.«arxiv-2605.19959».bumpControl`, `Papers.«arxiv-2605.19959».integral_bumpControl_sq`,
  `Papers.«arxiv-2605.19959».scaledBump`, `Papers.«arxiv-2605.19959».integral_scaledBump_sq`
- `Papers.«arxiv-2605.19959».eq_of_hasDerivAt_skewAdjoint_on_Icc`,
  `Papers.«arxiv-2605.19959».lieOdeFlow_stitched_step`,
  `Papers.«arxiv-2605.19959».soFin_subset_rankTwoReachableSet` (Lemma 3)
- `Papers.«arxiv-2605.19959».exists_continuous_spacetime_flow_eq_of_mem_soFin_continuous_subspace`,
  `Papers.«arxiv-2605.19959».exists_mem_soFin_not_continuous_spacetime_reachable`

## Source correspondence

- `appendix/existence_proof.tex` (`\label{appx:theorem1-proof}`, lines 26–72, Lemma 3).
- Formalization note: `appendix/existence_proof.tex` (lines 26–28) states Lemma 3 with continuous
  spacetime controls $\alpha, \beta : [0, T] \times \Omega \to \mathbb{R}$;
  `exists_mem_soFin_not_continuous_spacetime_reachable` shows this fails for discontinuous Haar
  targets on $[0, 1]$, repaired by `soFin_subset_rankTwoReachableSet` (in $H$) and
  `exists_continuous_spacetime_flow_eq_of_mem_soFin_continuous_subspace` (on continuous subspaces).
-/

public section

open Filter Matrix MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace unitInterval

namespace Papers.arxiv_2605_19959
section BumpControl

/-- Continuous $\mathrm{Beta}(3, 3)$-type bump control function supported on $[0, 1]$ with
`bumpControl 0 = 0`, `bumpControl 1 = 0`, and $\int_0^1 \mathrm{bumpControl}(\tau)^2\,d\tau = 1$. -/
noncomputable def bumpControl (τ : ℝ) : ℝ :=
  if 0 ≤ τ then if τ ≤ 1 then Real.sqrt 30 * τ * (1 - τ) else 0 else 0

/-- Definitional expansion of `bumpControl`. -/
theorem bumpControl_def : bumpControl = fun τ ↦
    if 0 ≤ τ then if τ ≤ 1 then Real.sqrt 30 * τ * (1 - τ) else 0 else 0 := by
  unfold bumpControl; rfl

/-- Pointwise evaluation of `bumpControl` on `[0, 1]`. -/
theorem bumpControl_of_mem_Icc {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    bumpControl τ = Real.sqrt 30 * τ * (1 - τ) := by
  unfold bumpControl
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hτ.1 h, ite_eq_left_iff.mpr fun h ↦ absurd hτ.2 h]

/-- `bumpControl` vanishes at `0`. -/
@[simp] theorem bumpControl_zero : bumpControl 0 = 0 := by
  rw [bumpControl_of_mem_Icc ⟨le_refl 0, zero_le_one⟩]; ring

/-- `bumpControl` vanishes at `1`. -/
@[simp] theorem bumpControl_one : bumpControl 1 = 0 := by
  rw [bumpControl_of_mem_Icc ⟨zero_le_one, le_refl 1⟩]; ring

/-- `bumpControl` vanishes outside the open unit interval `(0, 1)`. -/
theorem bumpControl_eq_zero_of_notMem {τ : ℝ} (hτ : τ ∉ Set.Ioo (0 : ℝ) 1) : bumpControl τ = 0 := by
  unfold bumpControl; by_cases h0 : 0 ≤ τ
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]; by_cases h1 : τ ≤ 1
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
      rcases eq_or_lt_of_le h0 with rfl | h0'; · ring
      rcases eq_or_lt_of_le h1 with rfl | h1'; · ring
      exact absurd ⟨h0', h1'⟩ hτ
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h h1
  · exact ite_eq_right_iff.mpr fun h ↦ absurd h h0

/-- `bumpControl` is continuous on `ℝ`. -/
theorem continuous_bumpControl : Continuous bumpControl := by
  let f₁ : ℝ → ℝ := fun τ ↦ if τ ≤ 1 then Real.sqrt 30 * τ * (1 - τ) else 0
  have hf₁ : Continuous f₁ := Continuous.if_le (by fun_prop) continuous_const continuous_id
    continuous_const fun τ hτ ↦ by subst hτ; ring
  change Continuous fun τ ↦ if 0 ≤ τ then f₁ τ else 0
  exact Continuous.if_le hf₁ continuous_const continuous_const continuous_id
    fun τ hτ ↦ by subst hτ; simp [f₁]

private lemma hasDerivAt_bumpAntideriv (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5)
      (30 * τ ^ 2 * (1 - τ) ^ 2) τ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * τ ^ 2) τ := by simpa using hasDerivAt_pow 3 τ
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * τ ^ 3) τ := by simpa using hasDerivAt_pow 4 τ
  have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 5) (5 * τ ^ 4) τ := by simpa using hasDerivAt_pow 5 τ
  convert ((h1.const_mul 10).sub (h2.const_mul 15)).add (h3.const_mul 6) using 1; ring

/-- Unit $L^2$-energy normalization $\int_0^1 \mathrm{bumpControl}(\tau)^2\,d\tau = 1$. -/
theorem integral_bumpControl_sq : ∫ τ in (0 : ℝ)..1, bumpControl τ ^ 2 = 1 := by
  have hcongr : Set.EqOn (fun τ ↦ bumpControl τ ^ 2)
      (fun τ ↦ 30 * τ ^ 2 * (1 - τ) ^ 2) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]; intro τ hτ; dsimp only; rw [bumpControl_of_mem_Icc hτ]
    calc (Real.sqrt 30 * τ * (1 - τ)) ^ 2 = Real.sqrt 30 ^ 2 * τ ^ 2 * (1 - τ) ^ 2 := by ring
      _ = 30 * τ ^ 2 * (1 - τ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
  have hint : IntervalIntegrable (fun τ : ℝ ↦ 30 * τ ^ 2 * (1 - τ) ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun τ : ℝ ↦ 30 * τ ^ 2 * (1 - τ) ^ 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hasDerivAt_bumpAntideriv τ) hint]
  norm_num

/-- Scaled bump control $\gamma_m(t) = \Delta^{-1/2} \beta((t - m\Delta)/\Delta)$. -/
noncomputable def scaledBump (Δ : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  (1 / Real.sqrt Δ) * bumpControl ((t - (m : ℝ) * Δ) / Δ)

/-- Definitional expansion of `scaledBump`. -/
theorem scaledBump_def (Δ : ℝ) (m : ℕ) :
    scaledBump Δ m = fun t ↦ (1 / Real.sqrt Δ) * bumpControl ((t - (m : ℝ) * Δ) / Δ) := by
  unfold scaledBump; rfl

/-- Pointwise expansion of `scaledBump`. -/
@[simp] theorem scaledBump_apply (Δ : ℝ) (m : ℕ) (t : ℝ) :
    scaledBump Δ m t = (1 / Real.sqrt Δ) * bumpControl ((t - (m : ℝ) * Δ) / Δ) := by
  unfold scaledBump; rfl

/-- Every `scaledBump Δ m` is continuous on `ℝ`. -/
theorem continuous_scaledBump (Δ : ℝ) (m : ℕ) : Continuous (scaledBump Δ m) := by
  unfold scaledBump; exact continuous_const.mul (continuous_bumpControl.comp (by fun_prop))

/-- `scaledBump Δ m` (`Δ > 0`) vanishes outside the open interval `(m * Δ, (m + 1) * Δ)`. -/
theorem scaledBump_eq_zero_of_notMem {Δ : ℝ} (hΔ : 0 < Δ) (m : ℕ) {t : ℝ}
    (ht : t ∉ Set.Ioo ((m : ℝ) * Δ) (((m : ℝ) + 1) * Δ)) : scaledBump Δ m t = 0 := by
  rw [scaledBump_apply, bumpControl_eq_zero_of_notMem, mul_zero]
  rintro ⟨h0, h1⟩; apply ht; refine ⟨?_, ?_⟩
  · have := mul_lt_mul_of_pos_right h0 hΔ
    rwa [zero_mul, div_mul_cancel₀ _ hΔ.ne', sub_pos] at this
  · have := mul_lt_mul_of_pos_right h1 hΔ
    rw [one_mul, div_mul_cancel₀ _ hΔ.ne'] at this; linarith

/-- Disjoint supports: for `m₁ ≠ m₂` and `Δ > 0`, `scaledBump Δ m₁ t * scaledBump Δ m₂ t = 0`. -/
theorem scaledBump_mul_eq_zero_of_ne {Δ : ℝ} (hΔ : 0 < Δ) {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂) (t : ℝ) :
    scaledBump Δ m₁ t * scaledBump Δ m₂ t = 0 := by
  by_cases ht₁ : t ∈ Set.Ioo ((m₁ : ℝ) * Δ) (((m₁ : ℝ) + 1) * Δ)
  · have ht₂ : t ∉ Set.Ioo ((m₂ : ℝ) * Δ) (((m₂ : ℝ) + 1) * Δ) := fun ⟨h2l, h2r⟩ ↦ by
      have hn1 : m₁ < m₂ + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (ht₁.1.trans h2r) hΔ.le
      have hn2 : m₂ < m₁ + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (h2l.trans ht₁.2) hΔ.le
      omega
    rw [scaledBump_eq_zero_of_notMem hΔ m₂ ht₂, mul_zero]
  · rw [scaledBump_eq_zero_of_notMem hΔ m₁ ht₁, zero_mul]

/-- Unit $L^2$-energy $\int_{m\Delta}^{(m+1)\Delta} \gamma_m(t)^2\,dt = 1$ for `Δ > 0`. -/
theorem integral_scaledBump_sq {Δ : ℝ} (hΔ : 0 < Δ) (m : ℕ) :
    ∫ t in ((m : ℝ) * Δ)..(((m : ℝ) + 1) * Δ), scaledBump Δ m t ^ 2 = 1 := by
  let a : ℝ := (m : ℝ) * Δ; let b : ℝ := ((m : ℝ) + 1) * Δ
  have hab : a ≤ b := by dsimp [a, b]; linarith
  let G : ℝ → ℝ := fun s ↦ 10 * s ^ 3 - 15 * s ^ 4 + 6 * s ^ 5; let φ : ℝ → ℝ := fun t ↦ (t - a) / Δ
  have hcongr : Set.EqOn (fun t ↦ scaledBump Δ m t ^ 2)
      (fun t ↦ 30 * φ t ^ 2 * (1 - φ t) ^ 2 * Δ⁻¹) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]; intro t ht; dsimp only
    have hφ_mem : φ t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr ht.1) hΔ.le,
        (div_le_one hΔ).mpr (by dsimp [a, b] at ht ⊢; linarith [ht.2])⟩
    rw [scaledBump_apply, show (t - (m : ℝ) * Δ) / Δ = φ t from rfl, bumpControl_of_mem_Icc hφ_mem]
    calc (1 / Real.sqrt Δ * (Real.sqrt 30 * φ t * (1 - φ t))) ^ 2
        = (1 / Real.sqrt Δ ^ 2) * (Real.sqrt 30 ^ 2 * φ t ^ 2 * (1 - φ t) ^ 2) := by ring
      _ = 30 * φ t ^ 2 * (1 - φ t) ^ 2 * Δ⁻¹ := by
        rw [Real.sq_sqrt hΔ.le, Real.sq_sqrt (by norm_num)]; ring
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s ↦ G (φ s)) (30 * φ t ^ 2 * (1 - φ t) ^ 2 * Δ⁻¹) t := fun t _ ↦
    (hasDerivAt_bumpAntideriv (φ t)).comp t
      (by simpa [φ, div_eq_mul_inv] using ((hasDerivAt_id t).sub_const a).mul_const Δ⁻¹)
  have hint : IntervalIntegrable (fun t ↦ 30 * φ t ^ 2 * (1 - φ t) ^ 2 * Δ⁻¹) volume a b :=
    (by fun_prop : Continuous fun t ↦ 30 * φ t ^ 2 * (1 - φ t) ^ 2 * Δ⁻¹).intervalIntegrable a b
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hφb : φ b = 1 := by
    dsimp [φ, a, b]; rw [show ((m : ℝ) + 1) * Δ - (m : ℝ) * Δ = Δ by ring, div_self hΔ.ne']
  rw [hφb, show φ a = 0 by simp [φ]]; dsimp [G]; norm_num

end BumpControl

section SkewOdeChaining

private lemma continuous_rankTwoSkewOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    Continuous fun p : H × H ↦ rankTwoSkewOp p.1 p.2 := by
  have hbilin : IsBoundedBilinearMap ℝ (fun p : H × H ↦ InnerProductSpace.rankOne ℝ p.1 p.2) :=
    { add_left := fun _ _ _ ↦ by ext; simp
      smul_left := fun c _ _ ↦ by ext; simp [InnerProductSpace.rankOne_apply, smul_comm c]
      add_right := fun _ _ _ ↦ by ext; simp
      smul_right := fun _ _ _ ↦ by ext; simp [InnerProductSpace.rankOne_apply, smul_smul]
      bound := ⟨1, zero_lt_one, fun u v ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        fun z ↦ by
          rw [InnerProductSpace.rankOne_apply, norm_smul]
          calc ‖⟪v, z⟫_ℝ‖ * ‖u‖ ≤ (‖v‖ * ‖z‖) * ‖u‖ :=
              mul_le_mul_of_nonneg_right (norm_inner_le_norm v z) (norm_nonneg u)
            _ = 1 * ‖u‖ * ‖v‖ * ‖z‖ := by ring⟩ }
  have hr1 : Continuous fun p : H × H ↦ InnerProductSpace.rankOne ℝ p.1 p.2 := hbilin.continuous
  simp_rw [rankTwoSkewOp_def]; exact Continuous.sub hr1 (hr1.comp continuous_swap)

private lemma continuous_sum_finset {X E ι : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → X → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma rankTwoSkewOp_smul_both {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (c : ℝ) (u v : H) : rankTwoSkewOp (c • u) (c • v) = (c ^ 2) • rankTwoSkewOp u v := by
  ext z; simp only [rankTwoSkewOp_apply, smul_apply, inner_smul_left, RCLike.conj_to_real, smul_sub,
    smul_smul]; congr 1 <;> congr 1 <;> ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Local uniqueness for skew-adjoint linear operator ODEs**: if two differentiable operator
paths `Y₁, Y₂ : ℝ → H →L[ℝ] H` solve `Yᵢ'(t) = Kᵢ(t) * Yᵢ(t)` where `K₁ = K₂` is pointwise
skew-adjoint on `[a, b]` (`a ≤ b`) and `Y₁ a = Y₂ a`, then `Y₁ b = Y₂ b`. -/
theorem eq_of_hasDerivAt_skewAdjoint_on_Icc {K₁ K₂ Y₁ Y₂ : ℝ → H →L[ℝ] H} {a b : ℝ}
    (hab : a ≤ b) (hskew : ∀ t ∈ Set.Icc a b, IsSkewAdjoint (K₁ t))
    (hK : ∀ t ∈ Set.Icc a b, K₁ t = K₂ t)
    (hY₁ : ∀ t, HasDerivAt Y₁ (K₁ t * Y₁ t) t) (hY₂ : ∀ t, HasDerivAt Y₂ (K₂ t * Y₂ t) t)
    (ha : Y₁ a = Y₂ a) : Y₁ b = Y₂ b := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact ha
  ext x; let Z : ℝ → H := fun t ↦ Y₁ t x - Y₂ t x
  have hZ_deriv : ∀ t, HasDerivAt Z (K₁ t (Y₁ t x) - K₂ t (Y₂ t x)) t := fun t ↦
    ((ContinuousLinearMap.apply ℝ H x).hasFDerivAt.comp_hasDerivAt t (hY₁ t)).sub
      ((ContinuousLinearMap.apply ℝ H x).hasFDerivAt.comp_hasDerivAt t (hY₂ t))
  let E : ℝ → ℝ := fun t ↦ ⟪Z t, Z t⟫_ℝ
  have hE_deriv : ∀ t, HasDerivAt E
      (⟪Z t, K₁ t (Y₁ t x) - K₂ t (Y₂ t x)⟫_ℝ + ⟪K₁ t (Y₁ t x) - K₂ t (Y₂ t x), Z t⟫_ℝ) t :=
    fun t ↦ (hZ_deriv t).inner ℝ (hZ_deriv t)
  have hE_zero : ∀ t ∈ Set.Ioo a b, HasDerivAt E 0 t := fun t ht ↦ by
    have ht' : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht
    have hdiff : K₁ t (Y₁ t x) - K₂ t (Y₂ t x) = K₁ t (Z t) := by rw [← hK t ht', ← map_sub]
    have h0 : ⟪K₁ t (Z t), Z t⟫_ℝ = 0 := (hskew t ht').inner_self_eq_zero (Z t)
    have h0' : ⟪Z t, K₁ t (Z t)⟫_ℝ = 0 := by rw [real_inner_comm, h0]
    convert hE_deriv t using 1; rw [hdiff, h0', h0, add_zero]
  have hE_diff : Differentiable ℝ E := fun t ↦ (hE_deriv t).differentiableAt
  obtain ⟨_, _, hslope⟩ :=
    exists_hasDerivAt_eq_slope E (fun _ ↦ 0) hab_lt hE_diff.continuous.continuousOn hE_zero
  have hEb : E b = E a := by
    have hsub := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hab_lt.ne')
    linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hEb.trans (by simp [E, Z, ha])))

private lemma hasDerivAt_exp_integral_smul_mul {r : ℝ → ℝ} (hr : Continuous r)
    (K₀ Y₀ : H →L[ℝ] H) (a t : ℝ) :
    HasDerivAt (fun s ↦ NormedSpace.exp ((∫ τ in a..s, r τ) • K₀) * Y₀)
      ((r t • K₀) * (NormedSpace.exp ((∫ τ in a..t, r τ) • K₀) * Y₀)) t := by
  have hR : HasDerivAt (fun s ↦ ∫ τ in a..s, r τ) (r t) t :=
    intervalIntegral.integral_hasDerivAt_right (hr.intervalIntegrable a t)
      (hr.stronglyMeasurableAtFilter volume (𝓝 t)) hr.continuousAt
  have hexp_s : ∀ u : ℝ,
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • K₀)) (K₀ * NormedSpace.exp (u • K₀)) u :=
    fun u ↦ by
      have h := hasDerivAt_lieOdeFlow (K := fun _ ↦ K₀) continuous_const u
      rwa [funext (lieOdeFlow_const K₀)] at h
  have hexp : HasDerivAt (fun s ↦ NormedSpace.exp ((∫ τ in a..s, r τ) • K₀))
      (r t • (K₀ * NormedSpace.exp ((∫ τ in a..t, r τ) • K₀))) t := by
    simpa [Function.comp_def] using (hexp_s (∫ τ in a..t, r τ)).scomp t hR
  convert hexp.mul_const Y₀ using 1; rw [← mul_assoc, smul_mul_assoc]

private lemma scaledBump_eq_zero_on_other_Icc {Δ : ℝ} (hΔ : 0 < Δ) {k m : ℕ} (hkm : k ≠ m)
    {t : ℝ} (ht : t ∈ Set.Icc ((m : ℝ) * Δ) (((m : ℝ) + 1) * Δ)) : scaledBump Δ k t = 0 := by
  refine scaledBump_eq_zero_of_notMem hΔ k fun ⟨hkl, hkr⟩ ↦ ?_
  have hn1 : k < m + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (hkl.trans_le ht.2) hΔ.le
  have hn2 : m < k + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (ht.1.trans_lt hkr) hΔ.le
  omega

/-- Chaining step on `[m * Δ, (m + 1) * Δ]`: when `α t = ∑ k : Fin M, scaledBump Δ k t • u k` and
`β t = ∑ k : Fin M, scaledBump Δ k t • v k`, integrating the rank-2 ODE across the `m`-th time
window left-multiplies the flow by `NormedSpace.exp (rankTwoSkewOp (u m) (v m))`. -/
theorem lieOdeFlow_stitched_step {M : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (u v : Fin M → H) (m : Fin M) :
    let α : ℝ → H := fun t ↦ ∑ k : Fin M, scaledBump Δ k t • u k
    let β : ℝ → H := fun t ↦ ∑ k : Fin M, scaledBump Δ k t • v k
    lieOdeFlow (fun t ↦ rankTwoSkewOp (α t) (β t)) (((m : ℕ) + 1 : ℝ) * Δ) =
      NormedSpace.exp (rankTwoSkewOp (u m) (v m)) *
        lieOdeFlow (fun t ↦ rankTwoSkewOp (α t) (β t)) (((m : ℕ) : ℝ) * Δ) := by
  intro α β; let a : ℝ := ((m : ℕ) : ℝ) * Δ; let b : ℝ := (((m : ℕ) : ℝ) + 1) * Δ
  have hab : a ≤ b := by dsimp [a, b]; linarith
  let K : ℝ → H →L[ℝ] H := fun t ↦ rankTwoSkewOp (α t) (β t)
  have hα_cont : Continuous α :=
    continuous_sum_finset Finset.univ fun k _ ↦ (continuous_scaledBump Δ k).smul continuous_const
  have hβ_cont : Continuous β :=
    continuous_sum_finset Finset.univ fun k _ ↦ (continuous_scaledBump Δ k).smul continuous_const
  have hK_cont : Continuous K := continuous_rankTwoSkewOp.comp (hα_cont.prodMk hβ_cont)
  let K₀ : H →L[ℝ] H := rankTwoSkewOp (u m) (v m); let r : ℝ → ℝ := fun t ↦ scaledBump Δ m t ^ 2
  have hr_cont : Continuous r := (continuous_scaledBump Δ m).pow 2
  let Y₂ : ℝ → H →L[ℝ] H := fun s ↦ NormedSpace.exp ((∫ τ in a..s, r τ) • K₀) * lieOdeFlow K a
  have hK_eq : ∀ t ∈ Set.Icc a b, K t = r t • K₀ := fun t ht ↦ by
    have hαt : α t = scaledBump Δ m t • u m := Finset.sum_eq_single m
      (fun k _ hkm ↦ by
        rw [scaledBump_eq_zero_on_other_Icc hΔ (Fin.val_ne_of_ne hkm) ht, zero_smul])
      (fun hm ↦ absurd (Finset.mem_univ m) hm)
    have hβt : β t = scaledBump Δ m t • v m := Finset.sum_eq_single m
      (fun k _ hkm ↦ by
        rw [scaledBump_eq_zero_on_other_Icc hΔ (Fin.val_ne_of_ne hkm) ht, zero_smul])
      (fun hm ↦ absurd (Finset.mem_univ m) hm)
    change rankTwoSkewOp (α t) (β t) = r t • K₀; rw [hαt, hβt, rankTwoSkewOp_smul_both]
  have h_end : lieOdeFlow K b = Y₂ b :=
    eq_of_hasDerivAt_skewAdjoint_on_Icc hab
      (fun t _ ↦ isSkewAdjoint_rankTwoSkewOp (α t) (β t)) hK_eq (hasDerivAt_lieOdeFlow hK_cont)
      (fun t ↦ hasDerivAt_exp_integral_smul_mul hr_cont K₀ (lieOdeFlow K a) a t) (by simp [Y₂])
  rw [h_end]; dsimp only [Y₂, r, a, b, K₀]; rw [integral_scaledBump_sq hΔ m, one_smul]

private lemma exists_stitched_flow_of_list_prod {T : ℝ} (hT : 0 < T) (L : List (H × H)) :
    ∃ (M : ℕ) (Δ : ℝ) (u v : Fin M → H), (∀ m : Fin M, (u m, v m) ∈ L) ∧
      let α : ℝ → H := fun t ↦ ∑ k : Fin M, scaledBump Δ k t • u k
      let β : ℝ → H := fun t ↦ ∑ k : Fin M, scaledBump Δ k t • v k
      Continuous α ∧ Continuous β ∧
      lieOdeFlow (fun t ↦ rankTwoSkewOp (α t) (β t)) T =
        (L.map fun p : H × H ↦ NormedSpace.exp (rankTwoSkewOp p.1 p.2)).prod := by
  by_cases hL : L = []
  · subst hL; refine ⟨0, T, Fin.elim0, Fin.elim0, fun m ↦ Fin.elim0 m, ?_⟩; dsimp only
    have hzero : (fun t : ℝ ↦ rankTwoSkewOp (∑ k : Fin 0, scaledBump T k t • Fin.elim0 k)
        (∑ k : Fin 0, scaledBump T k t • Fin.elim0 k)) = fun _ ↦ (0 : H →L[ℝ] H) := by ext; simp
    exact ⟨continuous_const, continuous_const,
      by rw [hzero, lieOdeFlow_const, smul_zero, NormedSpace.exp_zero]; simp⟩
  · let R := L.reverse; let M := R.length
    have hM_pos : 0 < M := List.length_pos_iff.mpr (by simpa [R] using hL)
    let Δ : ℝ := T / (M : ℝ); have hΔ : 0 < Δ := div_pos hT (Nat.cast_pos.mpr hM_pos)
    let u : Fin M → H := fun m ↦ (R[m.1]).1; let v : Fin M → H := fun m ↦ (R[m.1]).2
    refine ⟨M, Δ, u, v, fun m ↦ List.mem_reverse.mp (List.getElem_mem m.2), ?_⟩
    let α : ℝ → H := fun t ↦ ∑ k : Fin M, scaledBump Δ k t • u k
    let β : ℝ → H := fun t ↦ ∑ k : Fin M, scaledBump Δ k t • v k
    refine ⟨continuous_sum_finset Finset.univ fun k _ ↦
        (continuous_scaledBump Δ k).smul continuous_const,
      continuous_sum_finset Finset.univ fun k _ ↦
        (continuous_scaledBump Δ k).smul continuous_const, ?_⟩
    let f : H × H → H →L[ℝ] H := fun p ↦ NormedSpace.exp (rankTwoSkewOp p.1 p.2)
    have hind : ∀ k : ℕ, k ≤ M →
        lieOdeFlow (fun t ↦ rankTwoSkewOp (α t) (β t)) ((k : ℝ) * Δ) =
          ((R.take k).reverse.map f).prod := by
      intro k; induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk; let m : Fin M := ⟨k, hk⟩
        have hcast : ((k + 1 : ℕ) : ℝ) * Δ = (((m : ℕ) : ℝ) + 1) * Δ := by
          dsimp [m]; push_cast; ring
        rw [hcast, lieOdeFlow_stitched_step hΔ u v m,
          show (((m : ℕ) : ℝ) * Δ) = (k : ℝ) * Δ from rfl, ih (Nat.le_of_succ_le hk)]
        have htake : R.take (k + 1) = R.take k ++ [R[k]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
        rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append,
          List.map_cons, List.prod_cons]
    have hT_eq : T = (M : ℝ) * Δ := by
      dsimp [Δ]; rw [mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hM_pos.ne')]
    rw [hT_eq, hind M (le_refl M), List.take_length, List.reverse_reverse]

/-- **Lemma 3 (`soFin_subset_rankTwoReachableSet`, `appendix/existence_proof.tex`)**: every
finite-like orthogonal operator `Q ∈ soFin H` is reached at any time horizon `T > 0` by a
continuous time-dependent rank-2 skew-adjoint ODE flow. -/
theorem soFin_subset_rankTwoReachableSet {T : ℝ} (hT : 0 < T) :
    soFin H ⊆ rankTwoReachableSet H T := by
  intro Q hQ; obtain ⟨L, rfl⟩ := exists_prod_exp_rankTwoSkewOp_of_mem_soFin hQ
  obtain ⟨_, _, _, _, _, hα, hβ, hflow⟩ := exists_stitched_flow_of_list_prod hT L
  exact mem_rankTwoReachableSet_iff.mpr ⟨_, _, hα, hβ, hflow.symm⟩

end SkewOdeChaining

section SpacetimeReachability

private lemma exp_rankTwoSkewOp_subspace_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {W : Submodule ℝ H} [CompleteSpace W] (u v w : W) :
    (NormedSpace.exp (rankTwoSkewOp u v) w : H) =
      NormedSpace.exp (rankTwoSkewOp (u : H) (v : H)) (w : H) := by
  have hpow : ∀ (k : ℕ) (z : W),
      (((rankTwoSkewOp u v) ^ k) z : H) = ((rankTwoSkewOp (u : H) (v : H)) ^ k) (z : H) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro z; rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ← ih z]; simp [rankTwoSkewOp_apply]
  have h1 : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • (((rankTwoSkewOp u v) ^ k) w : H))
      (NormedSpace.exp (rankTwoSkewOp u v) w : H) := by
    simpa using W.subtypeL.hasSum ((ContinuousLinearMap.apply ℝ W w).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (rankTwoSkewOp u v)))
  have h2 : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) •
      ((rankTwoSkewOp (u : H) (v : H)) ^ k) (w : H))
      (NormedSpace.exp (rankTwoSkewOp (u : H) (v : H)) (w : H)) := by
    simpa using (ContinuousLinearMap.apply ℝ H (w : H)).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (rankTwoSkewOp (u : H) (v : H)))
  simp_rw [hpow] at h1; exact h1.unique h2

private lemma exp_rankTwoSkewOp_eq_self_of_inner_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {u v z : H}
    (hu : ⟪u, z⟫_ℝ = 0) (hv : ⟪v, z⟫_ℝ = 0) : NormedSpace.exp (rankTwoSkewOp u v) z = z := by
  have hz0 : rankTwoSkewOp u v z = 0 := by simp [hu, hv]
  have hexp : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • (rankTwoSkewOp u v ^ k) z)
      (NormedSpace.exp (rankTwoSkewOp u v) z) := by
    simpa using (ContinuousLinearMap.apply ℝ H z).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (rankTwoSkewOp u v))
  exact hexp.unique (by
    simpa using hasSum_single (0 : ℕ)
      (f := fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • (rankTwoSkewOp u v ^ k) z) fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_iff_ne_zero.mpr hk)
      rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hz0,
        map_zero, smul_zero])

private lemma orthogonal_toMatrix_mem {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (T : U →ₗ[ℝ] U) (hT : ∀ x y : U, ⟪T x, T y⟫_ℝ = ⟪x, y⟫_ℝ)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ U)) ℝ U) :
    LinearMap.toMatrix b.toBasis b.toBasis T ∈
      Matrix.orthogonalGroup (Fin (Module.finrank ℝ U)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']; ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  have hentry : ∀ r c, LinearMap.toMatrix b.toBasis b.toBasis T r c = ⟪b r, T (b c)⟫_ℝ :=
    fun r c ↦ by rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      b.coe_toBasis, b.repr_apply_apply]
  simp_rw [transpose_apply, hentry]
  calc ∑ k, ⟪b k, T (b i)⟫_ℝ * ⟪b k, T (b j)⟫_ℝ
      = ⟪∑ k, ⟪b k, T (b i)⟫_ℝ • b k, T (b j)⟫_ℝ := by rw [sum_inner]; simp [inner_smul_left]
    _ = ⟪T (b i), T (b j)⟫_ℝ := by congr 1; simpa [b.repr_apply_apply] using b.sum_repr (T (b i))
    _ = if i = j then 1 else 0 := by rw [hT, orthonormal_iff_ite.mp b.orthonormal i j]

private lemma exp_rankTwoSkewOp_basis_intertwine' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ} {e : Fin n → H} (he : Orthonormal ℝ e)
    {p q : Fin n} (hpq : p ≠ q) (θ : ℝ) (x : Fin n → ℝ) :
    NormedSpace.exp (rankTwoSkewOp (θ • e p) (e q)) (∑ i : Fin n, x i • e i) =
      ∑ i : Fin n, (givensRot n p q θ *ᵥ x) i • e i := by
  let ι : (Fin n → ℝ) →L[ℝ] H := ∑ i : Fin n, (ContinuousLinearMap.proj i).smulRight (e i)
  have hι_apply : ∀ y : Fin n → ℝ, ι y = ∑ i : Fin n, y i • e i := fun y ↦ by
    simp [ι, ContinuousLinearMap.smulRight_apply]
  let A : H →L[ℝ] H := rankTwoSkewOp (θ • e p) (e q); let G := givensGen n p q θ
  have hstep : ∀ y : Fin n → ℝ, A (ι y) = ι (G *ᵥ y) := fun y ↦ by
    rw [hι_apply, hι_apply, map_sum, Fintype.sum_eq_add p q hpq, Fintype.sum_eq_add p q hpq]
    · have hap : A (y p • e p) = -(θ * y p) • e q := by
        rw [map_smul, rankTwoSkewOp_apply, inner_smul_left, RCLike.conj_to_real]
        simp [orthonormal_iff_ite.mp he, he.1 p, hpq.symm, smul_smul, neg_smul, mul_comm]
      have haq : A (y q • e q) = (θ * y q) • e p := by
        rw [map_smul, rankTwoSkewOp_apply, inner_smul_left, RCLike.conj_to_real]
        simp [orthonormal_iff_ite.mp he, he.1 q, hpq, smul_smul, mul_comm]
      have hGp : (G *ᵥ y) p = θ * y q := by
        rw [mulVec, dotProduct, Fintype.sum_eq_add p q hpq]
        · simp [G, hpq, hpq.symm]
        · intro j ⟨hjp, hjq⟩; simp [G, Ne.symm hjp, Ne.symm hjq]
      have hGq : (G *ᵥ y) q = -(θ * y p) := by
        rw [mulVec, dotProduct, Fintype.sum_eq_add p q hpq]
        · simp [G, hpq, hpq.symm]
        · intro j ⟨hjp, hjq⟩; simp [G, Ne.symm hjp, Ne.symm hjq]
      rw [hap, haq, hGp, hGq, add_comm]
    · intro i ⟨hip, hiq⟩; simp [show (G *ᵥ y) i = 0 by
        rw [mulVec, dotProduct]; exact Finset.sum_eq_zero fun _ _ ↦ by
          simp [G, Ne.symm hip, Ne.symm hiq]]
    · intro j ⟨hjp, hjq⟩; rw [map_smul, rankTwoSkewOp_apply, inner_smul_left, RCLike.conj_to_real]
      simp [orthonormal_iff_ite.mp he, Ne.symm hjp, Ne.symm hjq]
  have hpow : ∀ (k : ℕ) (y : Fin n → ℝ), (A ^ k) (ι y) = ι ((G ^ k) *ᵥ y) := fun k ↦ by
    induction k with
    | zero => intro y; simp
    | succ k ih => intro y; rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, ih, hstep, mulVec_mulVec]
  have hexpA : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • (A ^ k) (ι x))
      ((NormedSpace.exp A) (ι x)) := by
    simpa using (ContinuousLinearMap.apply ℝ H (ι x)).hasSum
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
  have hexpG_vec : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • ((G ^ k) *ᵥ x))
      ((NormedSpace.exp G) *ᵥ x) := by
    rw [Pi.hasSum]; intro i; simp only [Pi.smul_apply, mulVec, dotProduct, Finset.smul_sum]
    refine hasSum_sum fun j _ ↦ ?_
    have hij : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) * (G ^ k) i j) ((NormedSpace.exp G) i j) :=
      by simpa [Rat.smul_def] using exp_series_hasSum_exp_apply G i j
    simpa [smul_eq_mul, mul_assoc] using hij.mul_right (x j)
  have hexpG : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • ι ((G ^ k) *ᵥ x))
      (ι ((NormedSpace.exp G) *ᵥ x)) := by simpa using ι.hasSum hexpG_vec
  simp_rw [hpow] at hexpA; simpa [hι_apply, A, G, givensRot_def] using hexpA.unique hexpG

private lemma det_exp_rankTwoSkewOp_nonneg {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] (u v : U) :
    0 ≤ LinearMap.det (NormedSpace.exp (rankTwoSkewOp u v)).toLinearMap := by
  let B : U →L[ℝ] U := (1 / 2 : ℝ) • rankTwoSkewOp u v
  have hrad : B ∈ Metric.eball (0 : U →L[ℝ] U) (NormedSpace.expSeries ℝ (U →L[ℝ] U)).radius :=
    (NormedSpace.expSeries_radius_eq_top ℝ (U →L[ℝ] U)).symm ▸ edist_lt_top _ _
  have hsq : NormedSpace.exp B * NormedSpace.exp B = NormedSpace.exp (rankTwoSkewOp u v) := by
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (Commute.refl _) hrad hrad]
    dsimp [B]; rw [← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
  rw [← hsq]
  change 0 ≤ LinearMap.det ((NormedSpace.exp B).toLinearMap ∘ₗ (NormedSpace.exp B).toLinearMap)
  rw [LinearMap.det_comp]; exact mul_self_nonneg _

private lemma det_restrict_nonneg_of_list_prod {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {W : Submodule ℝ H} [FiniteDimensional ℝ W]
    (L' : List (H × H)) (hmem : ∀ p ∈ L', p.1 ∈ W ∧ p.2 ∈ W) :
    ∃ TW : W →ₗ[ℝ] W, 0 ≤ LinearMap.det TW ∧
      ∀ w : W, (TW w : H) =
        ((L'.map fun p : H × H ↦ NormedSpace.exp (rankTwoSkewOp p.1 p.2)).prod) (w : H) := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  induction L' with
  | nil => exact ⟨LinearMap.id, by simp, fun _ ↦ rfl⟩
  | cons p L' ih =>
    obtain ⟨TW, hdet_TW, hTW⟩ := ih fun q hq ↦ hmem q (List.mem_cons_of_mem _ hq)
    obtain ⟨hu, hv⟩ := hmem p List.mem_cons_self
    let EW := (NormedSpace.exp (rankTwoSkewOp (⟨p.1, hu⟩ : W) (⟨p.2, hv⟩ : W))).toLinearMap
    refine ⟨EW ∘ₗ TW, ?_, fun w ↦ ?_⟩
    · rw [LinearMap.det_comp]; exact mul_nonneg (det_exp_rankTwoSkewOp_nonneg _ _) hdet_TW
    · simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply, LinearMap.comp_apply]
      rw [← hTW w]; exact exp_rankTwoSkewOp_subspace_apply ⟨p.1, hu⟩ ⟨p.2, hv⟩ (TW w)

private lemma det_restrict_eq_of_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {V W : Submodule ℝ H} [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (hVW : V ≤ W)
    {Q : H →L[ℝ] H} (hV_orth : ∀ v ∈ Vᗮ, Q v = v)
    (QV : V →ₗ[ℝ] V) (hQV : ∀ v : V, (QV v : H) = Q (v : H))
    (QW : W →ₗ[ℝ] W) (hQW : ∀ w : W, (QW w : H) = Q (w : H)) :
    LinearMap.det QW = LinearMap.det QV := by
  let E : Submodule ℝ W := V.comap W.subtype
  let φ : E ≃ₗ[ℝ] V :=
    { toFun := fun x ↦ ⟨(x.1 : H), x.2⟩, invFun := fun v ↦ ⟨⟨v.1, hVW v.2⟩, v.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let QE : E →ₗ[ℝ] E := φ.symm.toLinearMap ∘ₗ QV ∘ₗ φ.toLinearMap
  have hQW_E : ∀ e : E, QW e.1 = (QE e : W) := fun e ↦
    Subtype.ext ((hQW e.1).trans (hQV (φ e)).symm)
  have hQW_Eo : ∀ z ∈ Eᗮ, QW z = z := fun z hz ↦ Subtype.ext ((hQW z).trans (hV_orth (z : H)
    ((Submodule.mem_orthogonal V (z : H)).mpr fun u hu ↦
      (Submodule.mem_orthogonal E z).mp hz ⟨u, hVW hu⟩ hu)))
  let QEo : Eᗮ →ₗ[ℝ] Eᗮ := QW.restrict fun z hz ↦ by rw [hQW_Eo z hz]; exact hz
  have hQEo_id : QEo = LinearMap.id := by ext z; exact congrArg Subtype.val (hQW_Eo z.1 z.2)
  let equivEEo : (E × Eᗮ) ≃ₗ[ℝ] W :=
    Submodule.prodEquivOfIsCompl E Eᗮ (Submodule.isCompl_orthogonal E)
  have hconj : equivEEo.symm.toLinearMap ∘ₗ QW ∘ₗ equivEEo.toLinearMap = QE.prodMap QEo := by
    apply LinearMap.ext; rintro ⟨e, z⟩; apply equivEEo.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, equivEEo.apply_symm_apply]
    have happ : ∀ q : E × Eᗮ, equivEEo q = (q.1 : W) + (q.2 : W) := fun _ ↦ rfl
    rw [happ, happ, map_add, hQW_E e]; dsimp only [LinearMap.prodMap_apply]
    rw [hQEo_id, LinearMap.id_apply, hQW_Eo z.1 z.2]
  rw [← LinearMap.det_conj QW equivEEo.symm, LinearEquiv.symm_symm, hconj,
    LinearMap.det_prodMap, hQEo_id, LinearMap.det_id, mul_one]
  exact LinearMap.det_conj QV φ.symm

private lemma exists_prod_exp_rankTwoSkewOp_mem_of_soHS {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {Q : H →L[ℝ] H} (hQ : Q ∈ soHS H)
    {V : Submodule ℝ H} [FiniteDimensional ℝ V] (hV_orth : ∀ v ∈ Vᗮ, Q v = v) :
    ∃ L : List (H × H), (∀ p ∈ L, p.1 ∈ V ∧ p.2 ∈ V) ∧
      Q = (L.map fun p : H × H ↦ NormedSpace.exp (rankTwoSkewOp p.1 p.2)).prod := by
  classical
  have hQ_pres : ∀ x ∈ V, Q x ∈ V := fun x hx ↦ (Submodule.orthogonal_orthogonal V).le fun u hu ↦ by
    rw [← hV_orth u hu, inner_of_mem_soHS hQ u x, real_inner_comm,
      (Submodule.mem_orthogonal V u).mp hu x hx]
  let QV : V →ₗ[ℝ] V :=
    { toFun := fun v ↦ ⟨Q (v : H), hQ_pres v.1 v.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add Q _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul Q _ _) }
  obtain ⟨L₁, hQ_L₁⟩ := exists_prod_exp_rankTwoSkewOp_of_mem_soFin
    (mem_soFin_iff.mpr ⟨hQ, V, inferInstance, hV_orth⟩)
  let S : Finset H := (L₁.flatMap fun p ↦ [p.1, p.2]).toFinset
  let S₀ : Submodule ℝ H := Submodule.span ℝ (S : Set H)
  have : FiniteDimensional ℝ S₀ := FiniteDimensional.span_of_finite ℝ S.finite_toSet
  have : FiniteDimensional ℝ ↥(V ⊔ S₀) := Submodule.finiteDimensional_sup V S₀
  have hL₁_memW : ∀ p ∈ L₁, p.1 ∈ V ⊔ S₀ ∧ p.2 ∈ V ⊔ S₀ := fun p hp ↦
    ⟨Submodule.mem_sup_right (Submodule.subset_span
        (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨p, hp, by simp⟩))),
      Submodule.mem_sup_right (Submodule.subset_span
        (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨p, hp, by simp⟩)))⟩
  obtain ⟨QW, hdet_QW_nonneg, hQW⟩ :=
    det_restrict_nonneg_of_list_prod (W := V ⊔ S₀) L₁ hL₁_memW
  have hdet_QV_eq : LinearMap.det QW = LinearMap.det QV :=
    det_restrict_eq_of_le (le_sup_left : V ≤ V ⊔ S₀) hV_orth QV
      (fun _ ↦ rfl) QW (fun w ↦ by rw [hQW w, ← hQ_L₁])
  let bV := stdOrthonormalBasis ℝ V; let M := LinearMap.toMatrix bV.toBasis bV.toBasis QV
  have hM_orth := orthogonal_toMatrix_mem QV (fun u w ↦ inner_of_mem_soHS hQ (u : H) (w : H)) bV
  have hM_so : M ∈ Matrix.specialOrthogonalGroup (Fin (Module.finrank ℝ V)) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff]; refine ⟨hM_orth, ?_⟩
    have hsq : M.det * M.det = 1 := by
      have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).mp hM_orth)
      rwa [Matrix.det_mul, Matrix.det_transpose, det_one] at h
    have hnonneg : 0 ≤ M.det := by
      rw [LinearMap.det_toMatrix]; linarith [hdet_QW_nonneg, hdet_QV_eq]
    rcases mul_self_eq_one_iff.mp hsq with h1 | hm1; · exact h1
    linarith
  obtain ⟨L₀, hL₀_ne, hM_prod⟩ := exists_prod_givensRot_of_mem_specialOrthogonalGroup hM_so
  let e : Fin (Module.finrank ℝ V) → H := fun i ↦ (bV i : H)
  have he_orth : Orthonormal ℝ e :=
    bV.orthonormal.comp_linearIsometry { V.subtype with norm_map' := fun _ ↦ rfl }
  refine ⟨L₀.map fun g ↦ (g.2.2 • e g.1, e g.2.1), fun p hp ↦ ?_, ?_⟩
  · rcases List.mem_map.mp hp with ⟨g, _, rfl⟩; exact ⟨V.smul_mem g.2.2 (bV g.1).2, (bV g.2.1).2⟩
  · rw [List.map_map]
    let P : H →L[ℝ] H :=
      (L₀.map fun g ↦ NormedSpace.exp (rankTwoSkewOp (g.2.2 • e g.1) (e g.2.1))).prod
    have hL₀_basis : ∀ (L' : List (Fin (Module.finrank ℝ V) × Fin (Module.finrank ℝ V) × ℝ)),
        (∀ g ∈ L', g.1 ≠ g.2.1) → ∀ x : Fin (Module.finrank ℝ V) → ℝ,
          ((L'.map fun g ↦ NormedSpace.exp (rankTwoSkewOp (g.2.2 • e g.1) (e g.2.1))).prod)
            (∑ i, x i • e i) =
            ∑ i, ((L'.map fun g ↦ givensRot _ g.1 g.2.1 g.2.2).prod *ᵥ x) i • e i := by
      intro L'; induction L' with
      | nil => intro _ x; simp
      | cons g L' ih =>
        intro hL' x; simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply]
        rw [ih (fun g' hg' ↦ hL' g' (List.mem_cons_of_mem _ hg')),
          exp_rankTwoSkewOp_basis_intertwine' he_orth (hL' g List.mem_cons_self),
          Matrix.mulVec_mulVec]
    have hL₀_orth : ∀ z ∈ Vᗮ,
        ∀ L' : List (Fin (Module.finrank ℝ V) × Fin (Module.finrank ℝ V) × ℝ),
          ((L'.map fun g ↦ NormedSpace.exp
            (rankTwoSkewOp (g.2.2 • e g.1) (e g.2.1))).prod) z = z := by
      intro z hz L'; induction L' with
      | nil => simp
      | cons g L' ih =>
        simp only [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_apply, ih]
        exact exp_rankTwoSkewOp_eq_self_of_inner_zero
          (by rw [inner_smul_left, RCLike.conj_to_real,
            (Submodule.mem_orthogonal V z).mp hz _ (bV g.1).2, mul_zero])
          ((Submodule.mem_orthogonal V z).mp hz _ (bV g.2.1).2)
    have hP_V : ∀ v : V, P (v : H) = Q (v : H) := fun v ↦ by
      let x := bV.toBasis.equivFun v
      have hv_eq : (v : H) = ∑ i, x i • e i := by
        simpa [x, e] using congrArg (Subtype.val : V → H) (bV.toBasis.sum_equivFun v).symm
      have hm := LinearMap.toMatrix_mulVec_repr bV.toBasis bV.toBasis QV v
      change M *ᵥ x = bV.toBasis.equivFun (QV v) at hm
      have hsum := bV.toBasis.sum_equivFun (QV v); rw [← hm] at hsum
      have hQv_eq : Q (v : H) = ∑ i, (M *ᵥ x) i • e i := by
        simpa [e, QV] using congrArg (Subtype.val : V → H) hsum.symm
      rw [hQv_eq, hv_eq, hL₀_basis L₀ hL₀_ne x, ← hM_prod]
    ext z
    have hsplit : z = (V.starProjection z : H) + (Vᗮ.starProjection z : H) := by
      rw [Submodule.starProjection_add_starProjection_orthogonal]
    calc Q z = Q (V.starProjection z) + Q (Vᗮ.starProjection z) := by
          conv_lhs => rw [hsplit]
          rw [map_add]
      _ = P (V.starProjection z) + P (Vᗮ.starProjection z) := by
          rw [← hP_V ⟨V.starProjection z, Submodule.starProjection_apply_mem V z⟩,
            hV_orth _ (Submodule.starProjection_apply_mem Vᗮ z),
            hL₀_orth _ (Submodule.starProjection_apply_mem Vᗮ z) L₀]
      _ = P z := by rw [← map_add]; conv_rhs => rw [hsplit]

/-- **Continuous-subspace exact spacetime reachability**: if `Ω` is compact and `Q ∈ soHS` acts
as the identity on `Vᗮ` for a finite-dimensional subspace `V` of continuous representatives
(`V ≤ LinearMap.range (ContinuousMap.toLp 2 μ ℝ).toLinearMap`), then for every `T > 0` there exist
jointly continuous spacetime controls `α, β : C(ℝ × Ω, ℝ)` whose rank-2 flow reaches `Q` at `T`. -/
theorem exists_continuous_spacetime_flow_eq_of_mem_soFin_continuous_subspace
    {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Q : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hQ : Q ∈ soHS (Lp ℝ 2 μ))
    {V : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ V] (hV_orth : ∀ v ∈ Vᗮ, Q v = v)
    (hV_cont : V ≤ LinearMap.range (ContinuousMap.toLp 2 μ ℝ).toLinearMap) {T : ℝ} (hT : 0 < T) :
    ∃ α β : C(ℝ × Ω, ℝ), lieOdeFlow (fun t ↦ rankTwoSkewOp
      (ContinuousMap.toLp 2 μ ℝ (α.curry t)) (ContinuousMap.toLp 2 μ ℝ (β.curry t))) T = Q := by
  obtain ⟨L, hL_mem, rfl⟩ := exists_prod_exp_rankTwoSkewOp_mem_of_soHS hQ hV_orth
  obtain ⟨M, Δ, u, v, huv_mem, _, _, hflow⟩ := exists_stitched_flow_of_list_prod hT L
  choose f hf using fun m : Fin M ↦ LinearMap.mem_range.mp (hV_cont (hL_mem _ (huv_mem m)).1)
  choose g hg using fun m : Fin M ↦ LinearMap.mem_range.mp (hV_cont (hL_mem _ (huv_mem m)).2)
  let α : C(ℝ × Ω, ℝ) := ⟨fun p ↦ ∑ k : Fin M, scaledBump Δ k p.1 * f k p.2,
    continuous_sum_finset Finset.univ fun k _ ↦
      ((continuous_scaledBump Δ k).comp continuous_fst).mul ((f k).continuous.comp continuous_snd)⟩
  let β : C(ℝ × Ω, ℝ) := ⟨fun p ↦ ∑ k : Fin M, scaledBump Δ k p.1 * g k p.2,
    continuous_sum_finset Finset.univ fun k _ ↦
      ((continuous_scaledBump Δ k).comp continuous_fst).mul ((g k).continuous.comp continuous_snd)⟩
  refine ⟨α, β, ?_⟩
  have hα_t : ∀ t : ℝ, ContinuousMap.toLp 2 μ ℝ (α.curry t) =
      ∑ k : Fin M, scaledBump Δ k t • u k := fun t ↦ by
    have hcur : α.curry t = ∑ k : Fin M, scaledBump Δ k t • f k := by ext x; simp [α]
    rw [hcur, map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_smul]; exact congrArg (scaledBump Δ k t • ·) (by simpa using hf k)
  have hβ_t : ∀ t : ℝ, ContinuousMap.toLp 2 μ ℝ (β.curry t) =
      ∑ k : Fin M, scaledBump Δ k t • v k := fun t ↦ by
    have hcur : β.curry t = ∑ k : Fin M, scaledBump Δ k t • g k := by ext x; simp [β]
    rw [hcur, map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [map_smul]; exact congrArg (scaledBump Δ k t • ·) (by simpa using hg k)
  simp_rw [hα_t, hβ_t]; exact hflow

/-- **Discontinuous-subspace counterexample**: on the compact unit interval `I = Set.Icc (0 : ℝ) 1`
with Lebesgue probability measure `volume`, there exists `Q ∈ soFin (Lp ℝ 2 volume)` (the $90^\circ$
plane rotation mapping constant `1` to the Haar step function) that cannot be reached at any time
`T : ℝ` by any continuous spacetime controls `α, β : C(ℝ × I, ℝ)`. -/
theorem exists_mem_soFin_not_continuous_spacetime_reachable :
    ∃ Q ∈ soFin (Lp ℝ 2 (volume : Measure I)), ∀ (T : ℝ) (α β : C(ℝ × I, ℝ)),
      lieOdeFlow (fun t ↦ rankTwoSkewOp (ContinuousMap.toLp 2 (volume : Measure I) ℝ (α.curry t))
        (ContinuousMap.toLp 2 (volume : Measure I) ℝ (β.curry t))) T ≠ Q := by
  let μ : Measure I := volume; let ι : C(I, ℝ) →L[ℝ] Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ
  let m₀ : I := ⟨1 / 2, by norm_num⟩
  let h : I → ℝ :=
    (Set.Iic m₀).indicator (fun _ ↦ (1 : ℝ)) - (Set.Ioi m₀).indicator (fun _ ↦ (1 : ℝ))
  have hh_val : ∀ x : I, h x = if x ≤ m₀ then 1 else -1 := fun x ↦ by
    dsimp [h]; by_cases hx : x ≤ m₀
    · simp [Set.mem_Iic.mpr hx, Set.mem_Ioi, not_lt.mpr hx]
    · simp [Set.mem_Iic, hx, Set.mem_Ioi.mpr (lt_of_not_ge hx)]
  have hh_meas : Measurable h := (measurable_const.indicator measurableSet_Iic).sub
    (measurable_const.indicator measurableSet_Ioi)
  have hh_memLp : MemLp h 2 μ := MemLp.of_bound hh_meas.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by rw [hh_val x]; split_ifs <;> norm_num)
  let c₁ : C(I, ℝ) := ContinuousMap.const I (1 : ℝ)
  let e₁ : Lp ℝ 2 μ := hh_memLp.toLp h; let e₂ : Lp ℝ 2 μ := ι c₁
  have he₁_sq : ⟪e₁, e₁⟫_ℝ = 1 := by
    rw [L2.inner_def]; rw [integral_congr_ae (g := fun _ ↦ (1 : ℝ)) ?_, integral_const]; · simp [μ]
    filter_upwards [hh_memLp.coeFn_toLp] with x hx
    simp only [RCLike.inner_apply, conj_trivial]; dsimp only [e₁]; rw [hx, hh_val x]
    split_ifs <;> norm_num
  have he₂_sq : ⟪e₂, e₂⟫_ℝ = 1 := by
    rw [L2.inner_def]; rw [integral_congr_ae (g := fun _ ↦ (1 : ℝ)) ?_, integral_const]; · simp [μ]
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ c₁] with x hx
    simp only [RCLike.inner_apply, conj_trivial]; dsimp only [e₂, ι]; rw [hx]; simp [c₁]
  have he₁₂ : ⟪e₁, e₂⟫_ℝ = 0 := by
    rw [L2.inner_def]; rw [integral_congr_ae (g := h) ?_]
    · change ∫ x, ((Set.Iic m₀).indicator (fun _ ↦ (1 : ℝ)) x -
        (Set.Ioi m₀).indicator (fun _ ↦ (1 : ℝ)) x) ∂μ = 0
      rw [integral_sub ((integrable_const (1 : ℝ)).indicator measurableSet_Iic)
          ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi),
        integral_indicator_const _ measurableSet_Iic, integral_indicator_const _ measurableSet_Ioi]
      simp [μ, m₀, Measure.real]; norm_num
    · filter_upwards [hh_memLp.coeFn_toLp, ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ c₁]
        with x hx1 hx2
      simp only [RCLike.inner_apply, conj_trivial]; dsimp only [e₁, e₂, ι]; rw [hx1, hx2]; simp [c₁]
  let Q : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := NormedSpace.exp (rankTwoSkewOp ((Real.pi / 2) • e₁) e₂)
  have hQ_soHS : Q ∈ soHS (Lp ℝ 2 μ) :=
    mem_soHS_iff.mpr ⟨_, isSkewAdjoint_rankTwoSkewOp _ _, isHilbertSchmidt_rankTwoSkewOp _ _, rfl⟩
  let V : Submodule ℝ (Lp ℝ 2 μ) := Submodule.span ℝ ({e₁, e₂} : Set (Lp ℝ 2 μ))
  have hQ_soFin : Q ∈ soFin (Lp ℝ 2 μ) := mem_soFin_iff.mpr
    ⟨hQ_soHS, V, FiniteDimensional.span_of_finite ℝ (Set.toFinite _), fun z hz ↦
      exp_rankTwoSkewOp_eq_self_of_inner_zero
        (by rw [inner_smul_left, RCLike.conj_to_real,
          (Submodule.mem_orthogonal V z).mp hz e₁ (Submodule.subset_span (by simp)), mul_zero])
        ((Submodule.mem_orthogonal V z).mp hz e₂ (Submodule.subset_span (by simp)))⟩
  have he_orth : Orthonormal ℝ ![e₁, e₂] := by
    rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j
    · simpa using he₁_sq
    · simpa using he₁₂
    · simpa [real_inner_comm] using he₁₂
    · simpa using he₂_sq
  have hQe₂ : Q e₂ = e₁ := by
    let v₀ : Fin 2 → ℝ := Pi.single 1 1
    have hvec : e₂ = ∑ i : Fin 2, v₀ i • (![e₁, e₂] i) := by simp [v₀]
    have h1 := exp_rankTwoSkewOp_basis_intertwine' he_orth
      (by decide : (0 : Fin 2) ≠ 1) (Real.pi / 2) v₀
    rw [← hvec, givensRot_mulVec_single_right (by decide : (0 : Fin 2) ≠ 1) (Real.pi / 2)] at h1
    simpa [Fin.sum_univ_two] using h1
  have he₁_not_range : e₁ ∉ Set.range ι := by
    rintro ⟨f, hf⟩
    have h1 : (ι f : I → ℝ) =ᵐ[μ] f := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f
    rw [hf] at h1; have hae : (f : I → ℝ) =ᵐ[μ] h := h1.symm.trans hh_memLp.coeFn_toLp
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
      Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := m₀)) 1 zero_lt_one
    let δ : ℝ := min δ₀ (1 / 2); have hδ_pos : 0 < δ := lt_min hδ₀_pos (by norm_num)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _; have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
    let a : I := ⟨1 / 2 - δ / 2, by constructor <;> linarith⟩
    let b : I := ⟨1 / 2 + δ / 2, by constructor <;> linarith⟩
    have ha_meas : μ (Set.Ioo a m₀) ≠ 0 := by
      rw [unitInterval.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by dsimp [a, m₀]; linarith)).ne'
    have hb_meas : μ (Set.Ioo m₀ b) ≠ 0 := by
      rw [unitInterval.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by dsimp [b, m₀]; linarith)).ne'
    have hex_left : ∃ x₁ ∈ Set.Ioo a m₀, f x₁ = h x₁ := by
      by_contra hnone; push Not at hnone
      exact ha_meas (measure_mono_null (fun x hx ↦ hnone x hx) (ae_iff.mp hae))
    have hex_right : ∃ x₂ ∈ Set.Ioo m₀ b, f x₂ = h x₂ := by
      by_contra hnone; push Not at hnone
      exact hb_meas (measure_mono_null (fun x hx ↦ hnone x hx) (ae_iff.mp hae))
    obtain ⟨x₁, hx₁, hfx₁⟩ := hex_left; obtain ⟨x₂, hx₂, hfx₂⟩ := hex_right
    have hd₁ : dist x₁ m₀ < δ₀ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      have h1 : (a : ℝ) < (x₁ : ℝ) := hx₁.1; have h2 : (x₁ : ℝ) < (m₀ : ℝ) := hx₁.2
      constructor <;> dsimp [a, m₀] at h1 h2 ⊢ <;> linarith
    have hd₂ : dist x₂ m₀ < δ₀ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      have h1 : (m₀ : ℝ) < (x₂ : ℝ) := hx₂.1; have h2 : (x₂ : ℝ) < (b : ℝ) := hx₂.2
      constructor <;> dsimp [b, m₀] at h1 h2 ⊢ <;> linarith
    have hc₁ : |f x₁ - f m₀| < 1 := by simpa [Real.dist_eq] using hδ₀ hd₁
    have hc₂ : |f x₂ - f m₀| < 1 := by simpa [Real.dist_eq] using hδ₀ hd₂
    rw [hfx₁, hh_val x₁, ite_eq_left_iff.mpr fun h ↦ absurd hx₁.2.le h] at hc₁
    rw [hfx₂, hh_val x₂, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx₂.1)] at hc₂
    linarith [(abs_lt.mp hc₁).1, (abs_lt.mp hc₁).2, (abs_lt.mp hc₂).1, (abs_lt.mp hc₂).2]
  refine ⟨Q, hQ_soFin, fun T α β hflow_eq ↦ he₁_not_range ?_⟩
  let K : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := fun t ↦ rankTwoSkewOp (ι (α.curry t)) (ι (β.curry t))
  have hK_cont : Continuous K := continuous_rankTwoSkewOp.comp
    ((ι.continuous.comp α.curry.continuous).prodMk (ι.continuous.comp β.curry.continuous))
  let Y : ℝ → Lp ℝ 2 μ := fun t ↦ lieOdeFlow K t e₂
  have hY_cont : Continuous Y := Differentiable.continuous fun t ↦
    ((ContinuousLinearMap.apply ℝ (Lp ℝ 2 μ) e₂).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_lieOdeFlow hK_cont t)).differentiableAt
  let φ : ℝ → C(I, ℝ) :=
    fun t ↦ ⟪ι (β.curry t), Y t⟫_ℝ • α.curry t - ⟪ι (α.curry t), Y t⟫_ℝ • β.curry t
  have hφ_cont : Continuous φ := Continuous.sub
    ((Continuous.inner (𝕜 := ℝ) (ι.continuous.comp β.curry.continuous) hY_cont).smul
      α.curry.continuous)
    ((Continuous.inner (𝕜 := ℝ) (ι.continuous.comp α.curry.continuous) hY_cont).smul
      β.curry.continuous)
  have hY_deriv : ∀ t ∈ Set.uIcc 0 T, HasDerivAt Y (ι (φ t)) t := fun t _ ↦ by
    have hd : HasDerivAt Y (K t (Y t)) t :=
      (ContinuousLinearMap.apply ℝ (Lp ℝ 2 μ) e₂).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_lieOdeFlow hK_cont t)
    rwa [show K t (Y t) = ι (φ t) by simp [K, φ, rankTwoSkewOp_apply, map_sub, map_smul]] at hd
  have hint_eq : ∫ t in (0 : ℝ)..T, ι (φ t) = Y T - Y 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hY_deriv
      ((ι.continuous.comp hφ_cont).intervalIntegrable 0 T)
  have hYT : Y T = ι (c₁ + ∫ t in (0 : ℝ)..T, φ t) := by
    rw [map_add, ← ι.intervalIntegral_comp_comm (hφ_cont.intervalIntegrable 0 T), hint_eq]
    have hY0 : Y 0 = ι c₁ := by simp [Y, e₂]
    rw [← hY0]; abel
  exact ⟨c₁ + ∫ t in (0 : ℝ)..T, φ t, by
    rw [← hYT, show Y T = lieOdeFlow K T e₂ from rfl, hflow_eq, hQe₂]⟩

end SpacetimeReachability

end Papers.arxiv_2605_19959
