module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Houshan Fu, Suijie Wang, "Log-Concavity of
   Conic Intrinsic Volumes", arXiv:2607.17278 (v1), https://arxiv.org/abs/2607.17278. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.ConicIntrinsicVolume.Basic
public import Papers.arxiv_2607_17278.SetIdentity
public import Papers.arxiv_2607_17278.GammaDuplication

import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Takemura–Kuriki Representation via the Master Steiner Formula

This module formalizes the Master Steiner derivation of the Takemura–Kuriki volume and
mixed-volume representations from Section 3 of Houshan Fu and Suijie Wang, *Log-Concavity of Conic
Intrinsic Volumes* (`arXiv:2607.17278v1`), together with the direct instantiation of the
Aleksandrov–Fenchel inequality on `coneBallBody C` and `polarBallBody C`:

1. **Tilted box cutoff and Gaussian identity**: defines `tiltedBoxFun s t`, proves measurability
   and uniform boundedness, and establishes `master_left_volumeReal`, identifying the standard
   Gaussian expectation of `tiltedBoxFun s t (‖C.proj z‖², ‖C.polar.proj z‖²)` with
   `(2 * π)^(-n / 2) * volume.real (t • coneBallBody C + s • polarBallBody C)`.
2. **Product chi-squared expectation**: evaluates `integral_tiltedBoxFun_chiSquared_prod` for all
   `k ≤ n` and `s, t > 0`.
3. **Takemura–Kuriki volume and mixed-volume formulas**:
   - `takemura_kuriki_volume`: proves the homogeneous volume expansion for all `n : ℕ` and
     `s, t ≥ 0`, extending from `s, t > 0` by Hausdorff continuity of Lebesgue volume.
   - `takemura_kuriki_mixedVolume`: extracts the binary mixed-volume identity
     `V(A[k], D[n - k]) = (ω_k ω_{n - k} / choose n k) v_k(C)` for `1 ≤ n` and `k ≤ n`.
4. **Aleksandrov–Fenchel instantiation and concrete witness**:
   - `binaryMixedVolume_coneBallBody_polarBallBody_sq_ge_mul`: log-concavity of
     `k ↦ binaryMixedVolume k (coneBallBody C) (polarBallBody C)`.
   - `takemura_kuriki_mixedVolume_nonnegOrthant_fin2` and
     `takemura_kuriki_volume_nonnegOrthant_fin2`: benchmark check on `nonnegOrthant (Fin 2)`.

## Main declarations

- `Papers.arxiv_2607_17278.tiltedBoxFun`,
  `Papers.arxiv_2607_17278.tiltedBoxFun_def`,
  `Papers.arxiv_2607_17278.tiltedBoxFun_apply`,
  `Papers.arxiv_2607_17278.tiltedBoxFun_measurable`,
  `Papers.arxiv_2607_17278.norm_tiltedBoxFun_le`,
  `Papers.arxiv_2607_17278.tiltedBoxFun_bdd`
- `Papers.arxiv_2607_17278.master_left_volumeReal`
- `Papers.arxiv_2607_17278.integral_tiltedBoxFun_chiSquared_prod`
- `Papers.arxiv_2607_17278.takemura_kuriki_volume`,
  `Papers.arxiv_2607_17278.takemura_kuriki_mixedVolume`
- `Papers.arxiv_2607_17278.binaryMixedVolume_coneBallBody_polarBallBody_sq_ge_mul`
- `Papers.arxiv_2607_17278.takemura_kuriki_mixedVolume_nonnegOrthant_fin2`,
  `Papers.arxiv_2607_17278.takemura_kuriki_volume_nonnegOrthant_fin2`

## Source correspondence

Formalizes `Manuscript.tex` Section 3:
- `\label{eq:master-left}`: `master_left_volumeReal`, `integral_tiltedBoxFun_chiSquared_prod`
- `\label{eq:intro-volume}`: `takemura_kuriki_volume`
- `\label{eq:intro-mixed}`: `takemura_kuriki_mixedVolume`
- Section 4: `binaryMixedVolume_coneBallBody_polarBallBody_sq_ge_mul`

Proved in Lean with standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators Pointwise RealInnerProductSpace

namespace Papers.arxiv_2607_17278

/-! ### Tilted box cutoff and Gaussian volume identity -/

section TiltedBoxGaussian

/-- The tilted box cutoff function `p ↦ 1_{p.1 ≤ t², p.2 ≤ s²} exp((p.1 + p.2) / 2)` on
`ℝ × ℝ`. -/
def tiltedBoxFun (s t : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ≤ t ^ 2 ∧ p.2 ≤ s ^ 2 then Real.exp ((p.1 + p.2) / 2) else 0

/-- Definitional unfolding of `tiltedBoxFun`. -/
theorem tiltedBoxFun_def (s t : ℝ) :
    tiltedBoxFun s t = fun p : ℝ × ℝ ↦
      if p.1 ≤ t ^ 2 ∧ p.2 ≤ s ^ 2 then Real.exp ((p.1 + p.2) / 2) else 0 := rfl

/-- Evaluation lemma for `tiltedBoxFun`. -/
@[simp, grind =]
theorem tiltedBoxFun_apply (s t : ℝ) (p : ℝ × ℝ) :
    tiltedBoxFun s t p =
      if p.1 ≤ t ^ 2 ∧ p.2 ≤ s ^ 2 then Real.exp ((p.1 + p.2) / 2) else 0 := rfl

/-- Measurability of `tiltedBoxFun s t` on `ℝ × ℝ`. -/
theorem tiltedBoxFun_measurable (s t : ℝ) : Measurable (tiltedBoxFun s t) := by
  have hset : MeasurableSet {p : ℝ × ℝ | p.1 ≤ t ^ 2 ∧ p.2 ≤ s ^ 2} :=
    (measurableSet_Iic.preimage measurable_fst).inter
      (measurableSet_Iic.preimage measurable_snd)
  rw [tiltedBoxFun_def]
  exact Measurable.ite hset (by fun_prop) measurable_const

/-- Pointwise norm bound `‖tiltedBoxFun s t p‖ ≤ Real.exp ((t ^ 2 + s ^ 2) / 2)` for all
`p : ℝ × ℝ`. -/
theorem norm_tiltedBoxFun_le (s t : ℝ) (p : ℝ × ℝ) :
    ‖tiltedBoxFun s t p‖ ≤ Real.exp ((t ^ 2 + s ^ 2) / 2) := by
  rw [tiltedBoxFun_apply]
  split_ifs with hp
  · rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    linarith [hp.1, hp.2]
  · rw [norm_zero]
    exact (Real.exp_pos _).le

/-- Uniform boundedness of `tiltedBoxFun s t` on `[0, ∞) × [0, ∞)` in the form required by
`ProperCone.conic_master_steiner`. -/
theorem tiltedBoxFun_bdd (s t : ℝ) :
    ∃ M : ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ‖tiltedBoxFun s t (a, b)‖ ≤ M :=
  ⟨Real.exp ((t ^ 2 + s ^ 2) / 2), fun a b _ _ ↦ norm_tiltedBoxFun_le s t (a, b)⟩

private lemma gaussian_density_mul_tiltedBoxFun {n : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (z : EuclideanSpace ℝ (Fin n)) :
    ((2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) •
        tiltedBoxFun s t (‖C.proj z‖ ^ 2, ‖C.polar.proj z‖ ^ 2) =
      ((t • coneBallBody C + s • polarBallBody C :
          ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))).indicator
        (fun _ ↦ (2 * Real.pi) ^ (-(n : ℝ) / 2)) z := by
  have hmem : z ∈ ((t • coneBallBody C + s • polarBallBody C :
        ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) ↔
      ‖C.proj z‖ ^ 2 ≤ t ^ 2 ∧ ‖C.polar.proj z‖ ^ 2 ≤ s ^ 2 := by
    rw [takemura_kuriki_set_identity_proj C hs ht, Set.mem_ofPred_eq,
      sq_le_sq₀ (norm_nonneg _) ht, sq_le_sq₀ (norm_nonneg _) hs]
  rw [smul_eq_mul, Fintype.card_fin, tiltedBoxFun_apply]
  by_cases hz : ‖C.proj z‖ ^ 2 ≤ t ^ 2 ∧ ‖C.polar.proj z‖ ^ 2 ≤ s ^ 2
  · have hzK : z ∈ ((t • coneBallBody C + s • polarBallBody C :
        ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) := hmem.mpr hz
    rw [ite_eq_left hz, Set.indicator_of_mem hzK]
    have hexp : Real.exp (-‖z‖ ^ 2 / 2) *
        Real.exp ((‖C.proj z‖ ^ 2 + ‖C.polar.proj z‖ ^ 2) / 2) = 1 := by
      rw [← Real.exp_add, C.norm_sq_eq_norm_proj_sq_add_norm_polar_proj_sq z]
      have h0 : -(‖C.proj z‖ ^ 2 + ‖C.polar.proj z‖ ^ 2) / 2 +
          (‖C.proj z‖ ^ 2 + ‖C.polar.proj z‖ ^ 2) / 2 = 0 := by ring
      rw [h0, Real.exp_zero]
    rw [mul_assoc, hexp, mul_one]
  · have hzK : z ∉ ((t • coneBallBody C + s • polarBallBody C :
        ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) :=
      fun h ↦ hz (hmem.mp h)
    rw [ite_eq_right hz, mul_zero, Set.indicator_of_notMem hzK]

/-- Gaussian tilted-box identity: for every proper cone `C` in `EuclideanSpace ℝ (Fin n)` and
`s, t ≥ 0`, the standard Gaussian expectation of
`tiltedBoxFun s t (‖C.proj z‖², ‖C.polar.proj z‖²)` equals
`(2 * π) ^ (-(n : ℝ) / 2) * volume.real (t • coneBallBody C + s • polarBallBody C)`. -/
theorem master_left_volumeReal {n : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ z : EuclideanSpace ℝ (Fin n),
        tiltedBoxFun s t (‖C.proj z‖ ^ 2, ‖C.polar.proj z‖ ^ 2)
        ∂(ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        (volume : Measure (EuclideanSpace ℝ (Fin n))).real
          ((t • coneBallBody C + s • polarBallBody C :
              ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) := by
  let ρ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (2 * Real.pi) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)
  have hρ_meas : AEMeasurable ρ (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    (by fun_prop : Measurable ρ).aemeasurable
  have hρ_nonneg : 0 ≤ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin n)))] ρ :=
    ae_of_all _ fun x ↦ by dsimp only [ρ]; positivity
  let K : ConvexBody (EuclideanSpace ℝ (Fin n)) := t • coneBallBody C + s • polarBallBody C
  have hK_meas : MeasurableSet (K : Set (EuclideanSpace ℝ (Fin n))) :=
    K.isCompact.isClosed.measurableSet
  rw [TauCeti.Probability.stdGaussian_eq_withDensity,
    TauCeti.Probability.integral_withDensity_ofReal hρ_meas hρ_nonneg]
  have hcongr : (fun z : EuclideanSpace ℝ (Fin n) ↦
        ρ z • tiltedBoxFun s t (‖C.proj z‖ ^ 2, ‖C.polar.proj z‖ ^ 2)) =
      (K : Set (EuclideanSpace ℝ (Fin n))).indicator
        (fun _ ↦ (2 * Real.pi) ^ (-(n : ℝ) / 2)) :=
    funext (gaussian_density_mul_tiltedBoxFun C hs ht)
  rw [hcongr, integral_indicator hK_meas, setIntegral_const, smul_eq_mul, mul_comm]

end TiltedBoxGaussian

/-! ### Product chi-squared expectation -/

section ProductChiSquared

/-- Factorization of `tiltedBoxFun s t` into a product of one-dimensional tilted cutoffs. -/
private lemma tiltedBoxFun_eq_mul (s t : ℝ) (p : ℝ × ℝ) :
    tiltedBoxFun s t p =
      (if p.1 ≤ t ^ 2 then Real.exp (p.1 / 2) else 0) *
        (if p.2 ≤ s ^ 2 then Real.exp (p.2 / 2) else 0) := by
  rw [tiltedBoxFun_apply]
  by_cases h1 : p.1 ≤ t ^ 2 <;> by_cases h2 : p.2 ≤ s ^ 2
  · simp [h1, h2, add_div, Real.exp_add]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Closed-form expectation of `tiltedBoxFun s t` under the product chi-squared law
`chiSquaredMeasure k ×ˢ chiSquaredMeasure (n - k)` for `k ≤ n` and `s, t > 0`. -/
theorem integral_tiltedBoxFun_chiSquared_prod {n k : ℕ} (hk : k ≤ n)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∫ p : ℝ × ℝ, tiltedBoxFun s t p
        ∂((TauCeti.Probability.chiSquaredMeasure (k : ℝ)).prod
          (TauCeti.Probability.chiSquaredMeasure ((n - k : ℕ) : ℝ))) =
      t ^ k * s ^ (n - k) /
        (2 ^ ((n : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2 + 1) *
          Real.Gamma (((n - k : ℕ) : ℝ) / 2 + 1)) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg k)
  let _ := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg (n - k))
  let f₁ : ℝ → ℝ := fun x ↦ if x ≤ t ^ 2 then Real.exp (x / 2) else 0
  let f₂ : ℝ → ℝ := fun y ↦ if y ≤ s ^ 2 then Real.exp (y / 2) else 0
  have hsplit : (tiltedBoxFun s t) = fun p : ℝ × ℝ ↦ f₁ p.1 * f₂ p.2 :=
    funext (tiltedBoxFun_eq_mul s t)
  rw [hsplit, integral_prod_mul f₁ f₂,
    integral_exp_half_indicator_chiSquaredMeasure k ht,
    integral_exp_half_indicator_chiSquaredMeasure (n - k) hs]
  have h2pow : (2 : ℝ) ^ ((k : ℝ) / 2) * (2 : ℝ) ^ (((n - k : ℕ) : ℝ) / 2) =
      (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [← Real.rpow_add zero_lt_two, Nat.cast_sub hk]
    congr 1
    ring
  have h2k : (2 : ℝ) ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have h2nk : (2 : ℝ) ^ (((n - k : ℕ) : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hGk : Real.Gamma ((k : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGnk : Real.Gamma (((n - k : ℕ) : ℝ) / 2 + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [← h2pow]
  field_simp [h2k, h2nk, hGk, hGnk]

end ProductChiSquared

/-! ### Takemura–Kuriki volume and mixed-volume formulas -/

section TakemuraKurikiFormulas

private lemma takemura_kuriki_volume_pos {n : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        ((t • coneBallBody C + s • polarBallBody C :
            ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) =
      ∑ k ∈ Finset.range (n + 1),
        omega k * omega (n - k) * C.conicIntrinsicVolume k * t ^ k * s ^ (n - k) := by
  have hleft := master_left_volumeReal C hs.le ht.le
  have hms := C.conic_master_steiner (tiltedBoxFun_measurable s t) (tiltedBoxFun_bdd s t)
  rw [finrank_euclideanSpace_fin] at hms
  have hcomb : (2 * Real.pi) ^ (-(n : ℝ) / 2) *
        (volume : Measure (EuclideanSpace ℝ (Fin n))).real
          ((t • coneBallBody C + s • polarBallBody C :
              ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) =
      ∑ k ∈ Finset.range (n + 1),
        C.conicIntrinsicVolume k *
          (t ^ k * s ^ (n - k) /
            (2 ^ ((n : ℝ) / 2) * Real.Gamma ((k : ℝ) / 2 + 1) *
              Real.Gamma (((n - k : ℕ) : ℝ) / 2 + 1))) := by
    rw [← hleft, hms]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [integral_tiltedBoxFun_chiSquared_prod (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hs ht]
  have hmul := congrArg (fun x : ℝ ↦ (2 * Real.pi) ^ ((n : ℝ) / 2) * x) hcomb
  have h2pi_cancel : (2 * Real.pi) ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity), show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring,
      Real.rpow_zero]
  rw [← mul_assoc, h2pi_cancel, one_mul, Finset.mul_sum] at hmul
  rw [hmul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h2pi_split : (2 * Real.pi) ^ ((n : ℝ) / 2) =
      (2 : ℝ) ^ ((n : ℝ) / 2) *
        (Real.pi ^ ((k : ℝ) / 2) * Real.pi ^ (((n - k : ℕ) : ℝ) / 2)) := by
    rw [Real.mul_rpow zero_le_two Real.pi_pos.le, ← Real.rpow_add Real.pi_pos, Nat.cast_sub hk_le]
    congr 2
    ring
  have h2n : (2 : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hGk : Real.Gamma ((k : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGnk : Real.Gamma (((n - k : ℕ) : ℝ) / 2 + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [omega_eq_pi_rpow_div_gamma k, omega_eq_pi_rpow_div_gamma (n - k), h2pi_split]
  field_simp [h2n, hGk, hGnk]

/-- **Takemura–Kuriki volume formula**: for every proper cone `C` in `EuclideanSpace ℝ (Fin n)`
and all `s, t ≥ 0`, the Lebesgue volume of `t • coneBallBody C + s • polarBallBody C` equals
`∑ k ∈ Finset.range (n + 1), omega k * omega (n - k) * C.conicIntrinsicVolume k *`
`t ^ k * s ^ (n - k)`. -/
theorem takemura_kuriki_volume {n : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        ((t • coneBallBody C + s • polarBallBody C :
            ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) =
      ∑ k ∈ Finset.range (n + 1),
        omega k * omega (n - k) * C.conicIntrinsicVolume k * t ^ k * s ^ (n - k) := by
  let eps : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have heps : Tendsto eps atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht_lim : Tendsto (fun m ↦ t + eps m) atTop (nhds t) := by
    simpa only [add_zero] using tendsto_const_nhds.add heps
  have hs_lim : Tendsto (fun m ↦ s + eps m) atTop (nhds s) := by
    simpa only [add_zero] using tendsto_const_nhds.add heps
  have hbody : Tendsto
      (fun m ↦ (t + eps m) • coneBallBody C + (s + eps m) • polarBallBody C)
      atTop (nhds (t • coneBallBody C + s • polarBallBody C)) :=
    (ht_lim.smul_const (coneBallBody C)).add (hs_lim.smul_const (polarBallBody C))
  have hlhs : Tendsto
      (fun m ↦ (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (((t + eps m) • coneBallBody C + (s + eps m) • polarBallBody C :
            ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))
      atTop
      (nhds ((volume : Measure (EuclideanSpace ℝ (Fin n))).real
        ((t • coneBallBody C + s • polarBallBody C :
            ConvexBody (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))))) :=
    (ConvexBody.continuous_volume_real.tendsto _).comp hbody
  have hrhs : Tendsto
      (fun m ↦ ∑ k ∈ Finset.range (n + 1),
        omega k * omega (n - k) * C.conicIntrinsicVolume k *
          (t + eps m) ^ k * (s + eps m) ^ (n - k))
      atTop
      (nhds (∑ k ∈ Finset.range (n + 1),
        omega k * omega (n - k) * C.conicIntrinsicVolume k * t ^ k * s ^ (n - k))) :=
    tendsto_finsetSum _ fun k _ ↦
      ((tendsto_const_nhds.mul (ht_lim.pow k)).mul (hs_lim.pow (n - k)))
  refine tendsto_nhds_unique hlhs (hrhs.congr fun m ↦ ?_)
  have hm_pos : 0 < eps m := inv_pos.mpr (by positivity)
  exact (takemura_kuriki_volume_pos C (by linarith) (by linarith)).symm

/-- **Takemura–Kuriki mixed-volume formula**: for `1 ≤ n`, every proper cone `C` in
`EuclideanSpace ℝ (Fin n)`, and every `k ≤ n`,
`binaryMixedVolume k (coneBallBody C) (polarBallBody C) =`
`omega k * omega (n - k) / (Nat.choose n k : ℝ) * C.conicIntrinsicVolume k`. -/
theorem takemura_kuriki_mixedVolume {n : ℕ} (hn : 1 ≤ n)
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) {k : ℕ} (hk : k ≤ n) :
    binaryMixedVolume k (coneBallBody C) (polarBallBody C) =
      omega k * omega (n - k) / (Nat.choose n k : ℝ) * C.conicIntrinsicVolume k := by
  let a : ℕ → ℝ := fun j ↦
    (Nat.choose n j : ℝ) * binaryMixedVolume j (coneBallBody C) (polarBallBody C)
  let b : ℕ → ℝ := fun j ↦
    omega j * omega (n - j) * C.conicIntrinsicVolume j
  have hpoly : ∀ t s : ℝ, 0 < t → 0 < s →
      ∑ j ∈ Finset.range (n + 1), a j * t ^ j * s ^ (n - j) =
        ∑ j ∈ Finset.range (n + 1), b j * t ^ j * s ^ (n - j) := fun t s ht hs ↦ by
    dsimp only [a, b]
    rw [← volumeReal_t_smul_add_s_smul hn (coneBallBody C) (polarBallBody C) ht.le hs.le,
      takemura_kuriki_volume C hs.le ht.le]
  have hcoeff : a k = b k := eq_of_sum_homog_eq_on_pos a b hpoly hk
  have hch_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  dsimp only [a, b] at hcoeff
  rw [div_mul_eq_mul_div, eq_comm, div_eq_iff hch_pos.ne']
  linarith [hcoeff]

end TakemuraKurikiFormulas

/-! ### Aleksandrov–Fenchel instantiation and concrete witness -/

section AleksandrovFenchelAndWitness

/-- Aleksandrov–Fenchel log-concavity for the mixed-volume sequence of `coneBallBody C` and
`polarBallBody C`: for `1 ≤ k` and `k + 1 ≤ n`, `W_k ^ 2 ≥ W_{k - 1} * W_{k + 1}` where
`W_j = binaryMixedVolume j (coneBallBody C) (polarBallBody C)`. -/
theorem binaryMixedVolume_coneBallBody_polarBallBody_sq_ge_mul {n : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n) :
    binaryMixedVolume k (coneBallBody C) (polarBallBody C) ^ 2 ≥
      binaryMixedVolume (k - 1) (coneBallBody C) (polarBallBody C) *
        binaryMixedVolume (k + 1) (coneBallBody C) (polarBallBody C) :=
  binaryMixedVolume_sq_ge_mul hk1 hkn (coneBallBody C) (polarBallBody C)

/-- Exact planar witness evaluating `binaryMixedVolume k` of `coneBallBody` and `polarBallBody`
for `ProperCone.nonnegOrthant (Fin 2)` at `k = 0, 1, 2` to `π / 4`, `1`, and `π / 4`. -/
theorem takemura_kuriki_mixedVolume_nonnegOrthant_fin2 :
    binaryMixedVolume 0 (coneBallBody (ProperCone.nonnegOrthant (Fin 2)))
        (polarBallBody (ProperCone.nonnegOrthant (Fin 2))) = Real.pi / 4 ∧
      binaryMixedVolume 1 (coneBallBody (ProperCone.nonnegOrthant (Fin 2)))
          (polarBallBody (ProperCone.nonnegOrthant (Fin 2))) = 1 ∧
      binaryMixedVolume 2 (coneBallBody (ProperCone.nonnegOrthant (Fin 2)))
          (polarBallBody (ProperCone.nonnegOrthant (Fin 2))) = Real.pi / 4 := by
  have homega2 : omega 2 = Real.pi := by
    rw [omega_eq_pi_rpow_div_gamma]
    norm_num [Real.Gamma_two]
  have hv := ProperCone.conicIntrinsicVolume_nonnegOrthant_fin2
  have hm0 := takemura_kuriki_mixedVolume (n := 2) (by omega)
    (ProperCone.nonnegOrthant (Fin 2)) (k := 0) (by omega)
  have hm1 := takemura_kuriki_mixedVolume (n := 2) (by omega)
    (ProperCone.nonnegOrthant (Fin 2)) (k := 1) (by omega)
  have hm2 := takemura_kuriki_mixedVolume (n := 2) (by omega)
    (ProperCone.nonnegOrthant (Fin 2)) (k := 2) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [hm0, show 2 - 0 = 2 from rfl, omega_zero, homega2, hv.1]
    norm_num
    ring
  · rw [hm1, show 2 - 1 = 1 from rfl, omega_one, hv.2.1]
    norm_num
  · rw [hm2, Nat.sub_self, omega_zero, homega2, hv.2.2]
    norm_num
    ring

/-- Exact planar volume witness for `t • coneBallBody (nonnegOrthant (Fin 2)) +`
`s • polarBallBody (nonnegOrthant (Fin 2))` (`s, t ≥ 0`):
`π / 4 * t ^ 2 + 2 * t * s + π / 4 * s ^ 2`. -/
theorem takemura_kuriki_volume_nonnegOrthant_fin2 {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
        ((t • coneBallBody (ProperCone.nonnegOrthant (Fin 2)) +
            s • polarBallBody (ProperCone.nonnegOrthant (Fin 2)) :
            ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) =
      Real.pi / 4 * t ^ 2 + 2 * t * s + Real.pi / 4 * s ^ 2 := by
  have hm := takemura_kuriki_mixedVolume_nonnegOrthant_fin2
  rw [volumeReal_t_smul_add_s_smul (by omega)
    (coneBallBody (ProperCone.nonnegOrthant (Fin 2)))
    (polarBallBody (ProperCone.nonnegOrthant (Fin 2))) ht hs,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hm.1, hm.2.1, hm.2.2]
  norm_num
  ring

end AleksandrovFenchelAndWitness

end Papers.arxiv_2607_17278

end
