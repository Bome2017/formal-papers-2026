module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydın and Rafael López,
   "Generalization of the catenary in the Dual plane", arXiv:2603.02107 (v1),
   https://arxiv.org/abs/2603.02107. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02107.EnergyAndVariations

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Admissible-Variation Lifting and the Splitting Principle (Proposition 2.1)

Admissible-variation lifting and the unconditional splitting theorem for dual $\alpha$-catenaries
in $\mathbb{D}^2$ (`arXiv:2603.02107v1`), proved under standard Lean axioms:

1. **Bump-pair non-degeneracy and parametric integral regularity**: for any real regular curve
   $\psi : [a, b] \to \mathbb{R}^2$ whose unit normal $N_\psi$ is non-constant on $(a, b)$,
   there exist smooth nonnegative bump functions $\theta_1, \theta_2$ supported in $(a, b)$ whose
   $N_\psi$-weighted integrals are linearly independent, and smooth parametric interval integrals
   along $(-\delta, \delta) \times [a, b]$ remain $C^\infty$.
2. **Constrained admissible-variation lifting**: smooth fixed-endpoint real variations $\Psi_\rho$
   of $\psi = \mathrm{Re}(\gamma)$ lift to smooth fixed-endpoint admissible variations
   $\Gamma_\rho = \Psi_\rho + \varepsilon \Phi_\rho$
   (`exists_admissible_lift_of_nonconstant_normal`) via $2 \times 2$ Cramer inversion on the
   orthogonality constraint $\langle \Psi_\rho', \Phi_\rho' \rangle = 0$.
3. **Unconditional splitting theorem (Proposition 2.1)**: for $\alpha \neq 0$, an admissible curve
   $\gamma = \psi + \varepsilon \phi : [a, b] \to \mathbb{D}^2$ with $\mathrm{Re}(\gamma([a, b]))
   \subset \mathbb{R}^2_+(\mathrm{Re}(\mathbf{u}))$ is a dual $\alpha$-catenary in direction
   $\mathbf{u}$ if and only if $\psi$ is a real $\alpha$-catenary in direction
   $\mathrm{Re}(\mathbf{u})$ and the dual part of the energy is stationary along all smooth
   admissible variations (`isDualAlphaCatenaryOn_iff_split_of_ne_zero`,
   `IsDualAlphaCatenaryOn.isRealAlphaCatenaryOn`).

## Main declarations

- `exists_admissible_lift_of_nonconstant_normal`
- `isDualAlphaCatenaryOn_iff_split_of_ne_zero`
- `IsDualAlphaCatenaryOn.isRealAlphaCatenaryOn`

## Source correspondence

- `dualstationary.tex`: Section 2 (Proposition 2.1, Eq. (5)).
-/

public section

namespace Papers.arxiv_2603_02107

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval RealInnerProductSpace

private theorem top_add_one_le_infty : (∞ : ℕ∞ω) + 1 ≤ ∞ := le_rfl
private theorem infty_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

/-! ### 1. Constrained Admissible-Variation Lifting -/

section AdmissibleLifting

private noncomputable def realInlCLM2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] DualPlane where
  toFun u := mkDualVec u 0
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  cont := continuous_pi fun i ↦ by
    simp_rw [mkDualVec_apply, dualNum_def]
    exact (TrivSqZeroExt.continuous_inl.comp
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) i).continuous).add continuous_const

private noncomputable def dualInrCLM2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] DualPlane where
  toFun v := mkDualVec 0 v
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp
  cont := continuous_pi fun i ↦ by
    simp_rw [mkDualVec_apply, dualNum_def]
    exact continuous_const.add (TrivSqZeroExt.continuous_inr.comp
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) i).continuous)

@[simp] private theorem realInlCLM2_apply (u : EuclideanSpace ℝ (Fin 2)) :
    realInlCLM2 u = mkDualVec u 0 := by rfl

@[simp] private theorem dualInrCLM2_apply (v : EuclideanSpace ℝ (Fin 2)) :
    dualInrCLM2 v = mkDualVec 0 v := by rfl

private theorem hasDerivAt_integral_Icc_compact_support {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b) {f : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) :
    ∀ t ∈ Icc a b, HasDerivWithinAt (fun s ↦ ∫ r in a..s, f r) (f t) (Icc a b) t := by
  let g : ℝ → E := fun r ↦ f (projIcc a b hab.le r : ℝ)
  have hg_cont : Continuous g :=
    hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun r ↦
      (projIcc a b hab.le r).2
  intro t ht
  have hsub : ∀ s ∈ Icc a b, (∫ r in a..s, f r) = ∫ r in a..s, g r := fun s hs ↦
    intervalIntegral.integral_congr fun r hr ↦ by
      have hr' : r ∈ Icc a b := uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hs hr
      simp [g, projIcc_of_mem hab.le hr']
  have hg_t : g t = f t := by simp [g, projIcc_of_mem hab.le ht]
  rw [← hg_t]
  exact ((intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable a t)
    hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
    hg_cont.continuousAt).hasDerivWithinAt (s := Icc a b)).congr_of_eventuallyEq
    (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ hsub s hs) (hsub t ht)

/-- Purely dual smooth variations $\Gamma_\rho = \gamma + \rho\,\varepsilon\zeta$ with
$\zeta(a) = \zeta(b) = 0$ and $\langle \psi', \zeta' \rangle = 0$ are automatically admissible
for all $\rho \in \mathbb{R}$. -/
private theorem isSmoothAdmissibleVariationOn_pureDual {a b : ℝ} (hab : a < b)
    {γ : ℝ → DualPlane} (hγ : IsAdmissibleCurveOn a b γ) {ζ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hζ : ContDiffOn ℝ ∞ ζ (Icc a b)) (hζa : ζ a = 0) (hζb : ζ b = 0)
    (hort : ∀ t ∈ Icc a b, ⟪derivWithin (fun s ↦ realPart (γ s)) (Icc a b) t,
      derivWithin ζ (Icc a b) t⟫_ℝ = 0) :
    IsSmoothAdmissibleVariationOn a b γ (fun ρ t ↦ γ t + (ρ : ℝ) • mkDualVec 0 (ζ t)) := by
  rw [isSmoothAdmissibleVariationOn_iff]
  refine ⟨fun t _ ↦ by simp, 1, one_pos, ?_, fun ρ _ ↦ ⟨by simp [hζa], by simp [hζb], ?_⟩⟩
  · have hsnd : MapsTo Prod.snd (Ioo (-1 : ℝ) 1 ×ˢ Icc a b) (Icc a b) := fun _ hp ↦ hp.2
    exact (hγ.contDiffOn.comp contDiffOn_snd hsnd).add
      (contDiffOn_fst.smul ((dualInrCLM2.contDiff.comp_contDiffOn hζ).comp contDiffOn_snd hsnd))
  · have hsm : ContDiffOn ℝ ∞ (fun t ↦ γ t + ρ • mkDualVec 0 (ζ t)) (Icc a b) :=
      hγ.contDiffOn.add ((dualInrCLM2.contDiff.comp_contDiffOn hζ).const_smul ρ)
    rw [isAdmissibleCurveOn_iff]
    refine ⟨hsm, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hreal : (fun s ↦ realPart (γ s + ρ • mkDualVec 0 (ζ s))) = fun s ↦ realPart (γ s) := by
        ext s i; simp
      rw [hreal]; exact hγ.derivWithin_realPart_ne_zero ht
    · have hreal : (fun s ↦ realPart (γ s + ρ • mkDualVec 0 (ζ s))) = fun s ↦ realPart (γ s) := by
        ext s i; simp
      have hdual : (fun s ↦ dualPart (γ s + ρ • mkDualVec 0 (ζ s))) =
          fun s ↦ dualPart (γ s) + ρ • ζ s := by ext s i; simp
      rw [hreal, hdual]
      have hd : derivWithin (fun s ↦ dualPart (γ s) + ρ • ζ s) (Icc a b) t =
          derivWithin (fun s ↦ dualPart (γ s)) (Icc a b) t + ρ • derivWithin ζ (Icc a b) t :=
        ((hγ.contDiffOn_dualPart t ht).differentiableWithinAt infty_ne_zero |>.hasDerivWithinAt.add
          (((hζ t ht).differentiableWithinAt infty_ne_zero).hasDerivWithinAt.const_smul
            ρ)).derivWithin (uniqueDiffOn_Icc hab t ht)
      rw [hd, inner_add_right, real_inner_smul_right, hγ.inner_derivWithin_eq_zero ht,
        hort t ht, mul_zero, add_zero]

/-- Smooth fixed-endpoint normal perturbation $\zeta(t) = \int_a^t \beta(s) N_\psi(s)\,ds$
satisfying $\int_a^b \beta(s) N_\psi(s)\,ds = 0$. -/
private theorem isSmoothAdmissibleVariationOn_pureDual_integral {a b : ℝ} (hab : a < b)
    {γ : ℝ → DualPlane} (hγ : IsAdmissibleCurveOn a b γ) {β : ℝ → ℝ}
    (hβ : ContDiffOn ℝ ∞ β (Icc a b))
    (hzero : (∫ t in a..b, β t • realUnitNormal a b (fun s ↦ realPart (γ s)) t) = 0) :
    let ζ : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ ∫ r in a..t, β r • realUnitNormal a b (fun s ↦ realPart (γ s)) r
    IsSmoothAdmissibleVariationOn a b γ (fun ρ t ↦ γ t + (ρ : ℝ) • mkDualVec 0 (ζ t)) ∧
      (∀ t ∈ Icc a b, deriv (fun ρ ↦ γ t + (ρ : ℝ) • mkDualVec 0 (ζ t)) 0 = mkDualVec 0 (ζ t)) ∧
      (∀ t ∈ Icc a b, derivWithin ζ (Icc a b) t =
        β t • realUnitNormal a b (fun s ↦ realPart (γ s)) t) := by
  intro ζ
  let ψ := fun s ↦ realPart (γ s); let N := realUnitNormal a b ψ
  have hN_smooth := hγ.isRealRegularCurveOn_realPart.contDiffOn_realUnitNormal hab
  have hg_smooth : ContDiffOn ℝ ∞ (fun t ↦ β t • N t) (Icc a b) := hβ.smul hN_smooth
  have hζ_hasDeriv : ∀ t ∈ Icc a b, HasDerivWithinAt ζ (β t • N t) (Icc a b) t :=
    hasDerivAt_integral_Icc_compact_support hab hg_smooth.continuousOn
  have hζ_deriv : ∀ t ∈ Icc a b, derivWithin ζ (Icc a b) t = β t • N t :=
    fun t ht ↦ (hζ_hasDeriv t ht).derivWithin (uniqueDiffOn_Icc hab t ht)
  have hζ_smooth : ContDiffOn ℝ ∞ ζ (Icc a b) := by
    rw [contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hab)]
    exact ⟨fun t ht ↦ (hζ_hasDeriv t ht).differentiableWithinAt,
      hg_smooth.congr fun t ht ↦ hζ_deriv t ht⟩
  have hort : ∀ t ∈ Icc a b, ⟪derivWithin ψ (Icc a b) t, derivWithin ζ (Icc a b) t⟫_ℝ = 0 := by
    intro t ht; rw [hζ_deriv t ht]
    have hψ'_eq : derivWithin ψ (Icc a b) t =
        ‖derivWithin ψ (Icc a b) t‖ • realUnitTangent a b ψ t := by
      rw [realUnitTangent_def, smul_smul,
        mul_inv_cancel₀ (hγ.isRealRegularCurveOn_realPart.norm_derivWithin_pos ht).ne', one_smul]
    rw [hψ'_eq, real_inner_smul_left, real_inner_smul_right,
      inner_realUnitTangent_realUnitNormal, mul_zero, mul_zero]
  refine ⟨isSmoothAdmissibleVariationOn_pureDual hab hγ hζ_smooth intervalIntegral.integral_same
    hzero hort, fun t _ ↦ ?_, hζ_deriv⟩
  exact ((((hasDerivAt_id (0 : ℝ)).smul_const (mkDualVec 0 (ζ t))).const_add (γ t)).congr_deriv
    (by simp)).deriv

private theorem bump_pair_neg_det {a b t₁ t₂ r δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (N : ℝ → EuclideanSpace ℝ (Fin 2)) (hN_cont : ContinuousOn N (Icc a b))
    (f₁ f₂ : ℝ → ℝ) (hf₁_cont : ContinuousOn f₁ (Icc a b)) (hf₂_cont : ContinuousOn f₂ (Icc a b))
    (hf₁_nn : ∀ s, 0 ≤ f₁ s) (hf₂_nn : ∀ t, 0 ≤ f₂ t)
    (hf₁_zero : ∀ s ∉ Metric.ball t₁ r, f₁ s = 0)
    (hf₂_zero : ∀ t ∉ Metric.ball t₂ r, f₂ t = 0)
    (hball : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ∈ Metric.ball t₁ r → t ∈ Metric.ball t₂ r →
      |⟪rot90 (N s), N t⟫_ℝ - ⟪rot90 (N t₁), N t₂⟫_ℝ| < δ / 2)
    (habs : δ = |⟪rot90 (N t₁), N t₂⟫_ℝ|) (hneg : ⟪rot90 (N t₁), N t₂⟫_ℝ < 0)
    (hI₁ : 0 < ∫ s in a..b, f₁ s) (hI₂ : 0 < ∫ t in a..b, f₂ t)
    (hinner_eq : ∀ s : ℝ, ⟪f₁ s • rot90 (N s), ∫ t in a..b, f₂ t • N t⟫_ℝ =
      ∫ t in a..b, f₁ s * f₂ t * ⟪rot90 (N s), N t⟫_ℝ)
    (houter_eq : ⟪rot90 (∫ t in a..b, f₁ t • N t), ∫ t in a..b, f₂ t • N t⟫_ℝ =
      ∫ s in a..b, ⟪f₁ s • rot90 (N s), ∫ t in a..b, f₂ t • N t⟫_ℝ) :
    ⟪rot90 (∫ t in a..b, f₁ t • N t), ∫ t in a..b, f₂ t • N t⟫_ℝ ≠ 0 := by
  intro hzero_rot
  let v₂ := ∫ t in a..b, f₂ t • N t
  have hbound : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      f₁ s * f₂ t * ⟪rot90 (N s), N t⟫_ℝ ≤ -(δ / 2) * (f₁ s * f₂ t) := by
    intro s hs t ht
    by_cases hs_m : s ∈ Metric.ball t₁ r
    · by_cases ht_m : t ∈ Metric.ball t₂ r
      · have hb := hball s hs t ht hs_m ht_m; rw [abs_lt] at hb; rw [abs_of_neg hneg] at habs
        have hle : ⟪rot90 (N s), N t⟫_ℝ ≤ -(δ / 2) := by linarith
        nlinarith [mul_nonneg (hf₁_nn s) (hf₂_nn t)]
      · simp [hf₂_zero t ht_m]
    · simp [hf₁_zero s hs_m]
  have hinner_le : ∀ s ∈ Icc a b,
      ⟪f₁ s • rot90 (N s), v₂⟫_ℝ ≤ -(δ / 2) * (f₁ s * ∫ t in a..b, f₂ t) := fun s hs ↦ by
    rw [show ⟪f₁ s • rot90 (N s), v₂⟫_ℝ =
      ∫ t in a..b, f₁ s * f₂ t * ⟪rot90 (N s), N t⟫_ℝ from hinner_eq s]
    have hi1 : IntervalIntegrable (fun t ↦ f₁ s * f₂ t * ⟪rot90 (N s), N t⟫_ℝ) volume a b :=
      ((continuousOn_const.mul hf₂_cont).mul
        (continuousOn_const.inner hN_cont)).intervalIntegrable_of_Icc hab.le
    have hi2 : IntervalIntegrable (fun t ↦ (-(δ / 2) * f₁ s) * f₂ t) volume a b :=
      (continuousOn_const.mul hf₂_cont).intervalIntegrable_of_Icc hab.le
    have hm := intervalIntegral.integral_mono_on hab.le hi1 hi2 fun t ht ↦ by
      simpa [mul_assoc] using hbound s hs t ht
    rw [intervalIntegral.integral_const_mul] at hm; linarith
  have ho1 : IntervalIntegrable (fun s ↦ ⟪f₁ s • rot90 (N s), v₂⟫_ℝ) volume a b :=
    ((hf₁_cont.smul (rot90.continuous.comp_continuousOn hN_cont)).inner
      continuousOn_const).intervalIntegrable_of_Icc hab.le
  have ho2 : IntervalIntegrable (fun s ↦ (-(δ / 2) * ∫ t in a..b, f₂ t) * f₁ s) volume a b :=
    (continuousOn_const.mul hf₁_cont).intervalIntegrable_of_Icc hab.le
  have houter_le := intervalIntegral.integral_mono_on hab.le ho1 ho2 fun s hs ↦ by
    have hle := hinner_le s hs
    rw [show (-(δ / 2) * ∫ t in a..b, f₂ t) * f₁ s = -(δ / 2) * (f₁ s * ∫ t in a..b, f₂ t) by
      ring]
    exact hle
  rw [← houter_eq, hzero_rot, intervalIntegral.integral_const_mul] at houter_le
  nlinarith [mul_pos hI₁ hI₂]

private theorem bump_pair_pos_det_pos {a b t₁ t₂ r δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (N : ℝ → EuclideanSpace ℝ (Fin 2)) (hN_cont : ContinuousOn N (Icc a b))
    (f₁ f₂ : ℝ → ℝ) (hf₁_cont : ContinuousOn f₁ (Icc a b)) (hf₂_cont : ContinuousOn f₂ (Icc a b))
    (hf₁_nn : ∀ s, 0 ≤ f₁ s) (hf₂_nn : ∀ t, 0 ≤ f₂ t)
    (hf₁_zero : ∀ s ∉ Metric.ball t₁ r, f₁ s = 0)
    (hf₂_zero : ∀ t ∉ Metric.ball t₂ r, f₂ t = 0)
    (hball : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ∈ Metric.ball t₁ r → t ∈ Metric.ball t₂ r →
      |⟪rot90 (N s), N t⟫_ℝ - ⟪rot90 (N t₁), N t₂⟫_ℝ| < δ / 2)
    (habs : δ = |⟪rot90 (N t₁), N t₂⟫_ℝ|) (hpos : 0 < ⟪rot90 (N t₁), N t₂⟫_ℝ)
    (hI₁ : 0 < ∫ s in a..b, f₁ s) (hI₂ : 0 < ∫ t in a..b, f₂ t)
    (hinner_eq : ∀ s : ℝ, ⟪f₁ s • rot90 (N s), ∫ t in a..b, f₂ t • N t⟫_ℝ =
      ∫ t in a..b, f₁ s * f₂ t * ⟪rot90 (N s), N t⟫_ℝ)
    (houter_eq : ⟪rot90 (∫ t in a..b, f₁ t • N t), ∫ t in a..b, f₂ t • N t⟫_ℝ =
      ∫ s in a..b, ⟪f₁ s • rot90 (N s), ∫ t in a..b, f₂ t • N t⟫_ℝ) :
    ⟪rot90 (∫ t in a..b, f₁ t • N t), ∫ t in a..b, f₂ t • N t⟫_ℝ ≠ 0 := by
  intro hzero_rot
  let v₂ := ∫ t in a..b, f₂ t • N t
  have hbound : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      (δ / 2) * (f₁ s * f₂ t) ≤ f₁ s * f₂ t * ⟪rot90 (N s), N t⟫_ℝ := by
    intro s hs t ht
    by_cases hs_m : s ∈ Metric.ball t₁ r
    · by_cases ht_m : t ∈ Metric.ball t₂ r
      · have hb := hball s hs t ht hs_m ht_m; rw [abs_lt] at hb; rw [abs_of_pos hpos] at habs
        have hge : δ / 2 ≤ ⟪rot90 (N s), N t⟫_ℝ := by linarith
        nlinarith [mul_nonneg (hf₁_nn s) (hf₂_nn t)]
      · simp [hf₂_zero t ht_m]
    · simp [hf₁_zero s hs_m]
  have hinner_ge : ∀ s ∈ Icc a b,
      (δ / 2) * (f₁ s * ∫ t in a..b, f₂ t) ≤ ⟪f₁ s • rot90 (N s), v₂⟫_ℝ := fun s hs ↦ by
    rw [show ⟪f₁ s • rot90 (N s), v₂⟫_ℝ =
      ∫ t in a..b, f₁ s * f₂ t * ⟪rot90 (N s), N t⟫_ℝ from hinner_eq s]
    have hi1 : IntervalIntegrable (fun t ↦ f₁ s * f₂ t * ⟪rot90 (N s), N t⟫_ℝ) volume a b :=
      ((continuousOn_const.mul hf₂_cont).mul
        (continuousOn_const.inner hN_cont)).intervalIntegrable_of_Icc hab.le
    have hi2 : IntervalIntegrable (fun t ↦ ((δ / 2) * f₁ s) * f₂ t) volume a b :=
      (continuousOn_const.mul hf₂_cont).intervalIntegrable_of_Icc hab.le
    have hm := intervalIntegral.integral_mono_on hab.le hi2 hi1 fun t ht ↦ by
      simpa [mul_assoc] using hbound s hs t ht
    rw [intervalIntegral.integral_const_mul] at hm; linarith
  have ho1 : IntervalIntegrable (fun s ↦ ⟪f₁ s • rot90 (N s), v₂⟫_ℝ) volume a b :=
    ((hf₁_cont.smul (rot90.continuous.comp_continuousOn hN_cont)).inner
      continuousOn_const).intervalIntegrable_of_Icc hab.le
  have ho2 : IntervalIntegrable (fun s ↦ ((δ / 2) * ∫ t in a..b, f₂ t) * f₁ s) volume a b :=
    (continuousOn_const.mul hf₁_cont).intervalIntegrable_of_Icc hab.le
  have houter_ge := intervalIntegral.integral_mono_on hab.le ho2 ho1 fun s hs ↦ by
    have hge := hinner_ge s hs
    rw [show ((δ / 2) * ∫ t in a..b, f₂ t) * f₁ s = (δ / 2) * (f₁ s * ∫ t in a..b, f₂ t) by
      ring]
    exact hge
  rw [← houter_eq, hzero_rot, intervalIntegral.integral_const_mul] at houter_ge
  nlinarith [mul_pos hI₁ hI₂]

private theorem bump_pair_det_eq (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 = ⟪rot90 v₁, v₂⟫_ℝ := by
  rw [rot90_apply, ← vec2_eta v₁, ← vec2_eta v₂]; simp [inner_vec2]; ring

private theorem bump_pair_inner_eq {a b : ℝ} (hab : a < b)
    (N : ℝ → EuclideanSpace ℝ (Fin 2)) (hN_cont : ContinuousOn N (Icc a b))
    (f₁ f₂ : ℝ → ℝ) (hf₂_cont : ContinuousOn f₂ (Icc a b)) (s : ℝ) :
    ⟪f₁ s • rot90 (N s), ∫ t in a..b, f₂ t • N t⟫_ℝ =
      ∫ t in a..b, f₁ s * f₂ t * ⟪rot90 (N s), N t⟫_ℝ := by
  have hint2 : IntervalIntegrable (fun t ↦ f₂ t • N t) volume a b :=
    (hf₂_cont.smul hN_cont).intervalIntegrable_of_Icc hab.le
  have hcomm := (innerSL ℝ (f₁ s • rot90 (N s))).intervalIntegral_comp_comm hint2
  change (innerSL ℝ (f₁ s • rot90 (N s))) (∫ t in a..b, f₂ t • N t) = _
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [innerSL_apply_apply, real_inner_smul_left, real_inner_smul_right]; ring

private theorem bump_pair_outer_eq {a b : ℝ} (hab : a < b)
    (N : ℝ → EuclideanSpace ℝ (Fin 2)) (hN_cont : ContinuousOn N (Icc a b))
    (f₁ f₂ : ℝ → ℝ) (hf₁_cont : ContinuousOn f₁ (Icc a b)) :
    ⟪rot90 (∫ t in a..b, f₁ t • N t), ∫ t in a..b, f₂ t • N t⟫_ℝ =
      ∫ s in a..b, ⟪f₁ s • rot90 (N s), ∫ t in a..b, f₂ t • N t⟫_ℝ := by
  have hint1 : IntervalIntegrable (fun t ↦ f₁ t • N t) volume a b :=
    (hf₁_cont.smul hN_cont).intervalIntegrable_of_Icc hab.le
  have hint1_rot : IntervalIntegrable (fun t ↦ f₁ t • rot90 (N t)) volume a b :=
    (hf₁_cont.smul
      (rot90.continuous.comp_continuousOn hN_cont)).intervalIntegrable_of_Icc hab.le
  have hrot : rot90 (∫ t in a..b, f₁ t • N t) = ∫ s in a..b, (f₁ s • rot90 (N s)) := by
    rw [← rot90.intervalIntegral_comp_comm hint1]
    exact intervalIntegral.integral_congr fun s _ ↦ map_smul rot90 (f₁ s) (N s)
  have hcomm := (innerSL ℝ (∫ t in a..b, f₂ t • N t)).intervalIntegral_comp_comm hint1_rot
  rw [hrot, real_inner_comm]
  change (innerSL ℝ (∫ t in a..b, f₂ t • N t)) (∫ s in a..b, f₁ s • rot90 (N s)) = _
  rw [← hcomm]
  exact intervalIntegral.integral_congr fun s _ ↦
    by simp only [innerSL_apply_apply, real_inner_comm]

private theorem bump_pair_pos_det_gen {a b t₁ t₂ r δ : ℝ} (hab : a < b) (hδ : 0 < δ)
    (N : ℝ → EuclideanSpace ℝ (Fin 2)) (hN_cont : ContinuousOn N (Icc a b))
    (f₁ f₂ : ℝ → ℝ) (hf₁_cont : ContinuousOn f₁ (Icc a b)) (hf₂_cont : ContinuousOn f₂ (Icc a b))
    (hf₁_nn : ∀ s, 0 ≤ f₁ s) (hf₂_nn : ∀ t, 0 ≤ f₂ t)
    (hf₁_zero : ∀ s ∉ Metric.ball t₁ r, f₁ s = 0)
    (hf₂_zero : ∀ t ∉ Metric.ball t₂ r, f₂ t = 0)
    (hball : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ∈ Metric.ball t₁ r → t ∈ Metric.ball t₂ r →
      |⟪rot90 (N s), N t⟫_ℝ - ⟪rot90 (N t₁), N t₂⟫_ℝ| < δ / 2)
    (habs : δ = |⟪rot90 (N t₁), N t₂⟫_ℝ|)
    (hI₁ : 0 < ∫ s in a..b, f₁ s) (hI₂ : 0 < ∫ t in a..b, f₂ t) :
    let v₁ := ∫ t in a..b, f₁ t • N t
    let v₂ := ∫ t in a..b, f₂ t • N t
    v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := by
  intro v₁ v₂ hzero
  dsimp only [v₁, v₂] at hzero
  have hN_det : ⟪rot90 (N t₁), N t₂⟫_ℝ ≠ 0 := by intro h; rw [h, abs_zero] at habs; linarith
  have hzero_rot : ⟪rot90 (∫ t in a..b, f₁ t • N t), ∫ t in a..b, f₂ t • N t⟫_ℝ = 0 := by
    rw [← bump_pair_det_eq (∫ t in a..b, f₁ t • N t) (∫ t in a..b, f₂ t • N t), hzero]
  have h1 := bump_pair_inner_eq hab N hN_cont f₁ f₂ hf₂_cont
  have h2 := bump_pair_outer_eq hab N hN_cont f₁ f₂ hf₁_cont
  rcases lt_or_gt_of_ne hN_det with hneg | hpos
  · exact bump_pair_neg_det hab hδ N hN_cont f₁ f₂ hf₁_cont hf₂_cont hf₁_nn hf₂_nn
      hf₁_zero hf₂_zero hball habs hneg hI₁ hI₂ h1 h2 hzero_rot
  · exact bump_pair_pos_det_pos hab hδ N hN_cont f₁ f₂ hf₁_cont hf₂_cont hf₁_nn hf₂_nn
      hf₁_zero hf₂_zero hball habs hpos hI₁ hI₂ h1 h2 hzero_rot

private theorem exists_bump_pair_of_nonconstant_normal {a b : ℝ} (hab : a < b)
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2)} (hψ : IsRealRegularCurveOn a b ψ)
    (hnonconst : ∃ t₁ ∈ Ioo a b, ∃ t₂ ∈ Ioo a b,
      ⟪realUnitNormal a b ψ t₁, realUnitTangent a b ψ t₂⟫_ℝ ≠ 0) :
    ∃ (θ₁ θ₂ : ℝ → ℝ),
      ContDiffOn ℝ ∞ θ₁ (Icc a b) ∧ ContDiffOn ℝ ∞ θ₂ (Icc a b) ∧
      (∀ t ∈ Icc a b, 0 ≤ θ₁ t ∧ 0 ≤ θ₂ t) ∧
      let v₁ := ∫ t in a..b, θ₁ t • realUnitNormal a b ψ t
      let v₂ := ∫ t in a..b, θ₂ t • realUnitNormal a b ψ t
      v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0 := by
  obtain ⟨t₁, ht₁, t₂, ht₂, hdet0⟩ := hnonconst
  let N := realUnitNormal a b ψ
  have hN_cont : ContinuousOn N (Icc a b) := (hψ.contDiffOn_realUnitNormal hab).continuousOn
  have hN_det : ⟪rot90 (N t₁), N t₂⟫_ℝ ≠ 0 := by
    rw [show N t₁ = rot90 (realUnitTangent a b ψ t₁) from realUnitNormal_def a b ψ t₁,
      rot90_rot90, inner_neg_left]
    refine neg_ne_zero.mpr ?_
    have heq : ⟪realUnitTangent a b ψ t₁, N t₂⟫_ℝ = -⟪N t₁, realUnitTangent a b ψ t₂⟫_ℝ := by
      rw [show N t₁ = rot90 (realUnitTangent a b ψ t₁) from realUnitNormal_def a b ψ t₁,
        show N t₂ = rot90 (realUnitTangent a b ψ t₂) from realUnitNormal_def a b ψ t₂,
        ← inner_rot90_rot90 (realUnitTangent a b ψ t₁) (rot90 (realUnitTangent a b ψ t₂)),
        rot90_rot90, inner_neg_right]
    rw [heq]; exact neg_ne_zero.mpr hdet0
  let δ := |⟪rot90 (N t₁), N t₂⟫_ℝ|
  have hδ : 0 < δ := abs_pos.mpr hN_det
  have hcont_pair : ContinuousOn (fun p : ℝ × ℝ ↦ ⟪rot90 (N p.1), N p.2⟫_ℝ) (Icc a b ×ˢ Icc a b) :=
    (rot90.continuous.comp_continuousOn (hN_cont.comp continuousOn_fst
      (mapsTo_fst_prod : MapsTo Prod.fst (Icc a b ×ˢ Icc a b) (Icc a b)))).inner
      (hN_cont.comp continuousOn_snd
        (mapsTo_snd_prod : MapsTo Prod.snd (Icc a b ×ˢ Icc a b) (Icc a b)))
  have hnhds := hcont_pair.continuousWithinAt
    (x := (t₁, t₂)) ⟨Ioo_subset_Icc_self ht₁, Ioo_subset_Icc_self ht₂⟩
  rw [Metric.continuousWithinAt_iff] at hnhds
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := hnhds (δ / 2) (by positivity)
  let r := min (r₀ / 2) (min (min (t₁ - a) (b - t₁)) (min (t₂ - a) (b - t₂)) / 2)
  have hr : 0 < r := by
    have := ht₁.1; have := ht₁.2; have := ht₂.1; have := ht₂.2; positivity
  let b₁ : ContDiffBump t₁ := ⟨r / 2, r, by positivity, by linarith⟩
  let b₂ : ContDiffBump t₂ := ⟨r / 2, r, by positivity, by linarith⟩
  have hsub₁ : Ioo (t₁ - r) (t₁ + r) ⊆ Icc a b := fun s hs ↦ by
    have hr1 : r ≤ (t₁ - a) / 2 := (min_le_right _ _).trans
      (div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) zero_le_two)
    have hr2 : r ≤ (b - t₁) / 2 := (min_le_right _ _).trans
      (div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) zero_le_two)
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsub₂ : Ioo (t₂ - r) (t₂ + r) ⊆ Icc a b := fun t ht ↦ by
    have hr1 : r ≤ (t₂ - a) / 2 := (min_le_right _ _).trans
      (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) zero_le_two)
    have hr2 : r ≤ (b - t₂) / 2 := (min_le_right _ _).trans
      (div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) zero_le_two)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hpos_int : ∀ (c₀ : ℝ) (bc : ContDiffBump c₀),
      bc.rIn = r / 2 → Ioo (c₀ - r) (c₀ + r) ⊆ Icc a b → 0 < ∫ t in a..b, bc t := by
    intro c₀ bc hbc hsub
    refine intervalIntegral.integral_pos hab bc.continuous.continuousOn (fun _ _ ↦ bc.nonneg)
      ⟨c₀, hsub ⟨by linarith, by linarith⟩, ?_⟩
    rw [bc.one_of_mem_closedBall (by rw [hbc]; exact Metric.mem_closedBall_self (by positivity))]
    exact one_pos
  have hball_N : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ∈ Metric.ball t₁ r → t ∈ Metric.ball t₂ r →
      |⟪rot90 (realUnitNormal a b ψ s), realUnitNormal a b ψ t⟫_ℝ -
        ⟪rot90 (realUnitNormal a b ψ t₁), realUnitNormal a b ψ t₂⟫_ℝ| < δ / 2 := by
    intro s hs t ht hs_b ht_b
    have hball_pt := hr₀_ball (x := (s, t)) ⟨hs, ht⟩ (by
      rw [Metric.mem_ball] at hs_b ht_b
      rw [Prod.dist_eq]
      exact max_lt (lt_of_lt_of_le hs_b ((min_le_left _ _).trans (by linarith)))
        (lt_of_lt_of_le ht_b ((min_le_left _ _).trans (by linarith))))
    rw [Real.dist_eq] at hball_pt
    exact hball_pt
  have hdet_v := bump_pair_pos_det_gen hab hδ (realUnitNormal a b ψ) hN_cont (⇑b₁) (⇑b₂)
    b₁.continuous.continuousOn b₂.continuous.continuousOn (fun _ ↦ b₁.nonneg) (fun _ ↦ b₂.nonneg)
    (fun s hs ↦ b₁.zero_of_le_dist (by rw [Metric.mem_ball, not_lt] at hs; exact hs))
    (fun t ht ↦ b₂.zero_of_le_dist (by rw [Metric.mem_ball, not_lt] at ht; exact ht))
    hball_N rfl (hpos_int t₁ b₁ rfl hsub₁) (hpos_int t₂ b₂ rfl hsub₂)
  exact ⟨(⇑b₁), (⇑b₂), b₁.contDiff.contDiffOn, b₂.contDiff.contDiffOn,
    fun t _ ↦ ⟨b₁.nonneg, b₂.nonneg⟩, hdet_v⟩

private theorem continuousOn_intervalIntegral_Ioo_prod_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b δ : ℝ} (hab : a < b)
    {K : ℝ → ℝ → E} (hK : ContinuousOn (Function.uncurry K) (Ioo (-δ) δ ×ˢ Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ s in a..p.2, K p.1 s) (Ioo (-δ) δ ×ˢ Icc a b) := by
  let S := Ioo (-δ) δ ×ˢ Icc a b
  rw [Metric.continuousOn_iff]
  rintro ⟨ρ₀, t₀⟩ ⟨hρ₀, ht₀⟩ ε hε
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp isOpen_Ioo ρ₀ hρ₀
  let K₀ : Set (ℝ × ℝ) := Icc (ρ₀ - r₁ / 2) (ρ₀ + r₁ / 2) ×ˢ Icc a b
  have hK₀_sub : K₀ ⊆ S := prod_mono
    (fun r hr ↦ hr₁_sub (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]))
    Subset.rfl
  have hK₀_compact : IsCompact K₀ := isCompact_Icc.prod isCompact_Icc
  have hK₀_cont : ContinuousOn (Function.uncurry K) K₀ := hK.mono hK₀_sub
  obtain ⟨M, hM⟩ := hK₀_compact.exists_bound_of_continuousOn hK₀_cont
  have hM' : 0 ≤ M := (norm_nonneg _).trans (hM (ρ₀, a) ⟨⟨by linarith, by linarith⟩,
    left_mem_Icc.mpr hab.le⟩)
  have hK₀_unif := hK₀_compact.uniformContinuousOn_of_continuous hK₀_cont
  rw [Metric.uniformContinuousOn_iff] at hK₀_unif
  let L := max (b - a) 1
  have hL : 0 < L := lt_max_of_lt_right one_pos
  obtain ⟨η₁, hη₁, hη₁_unif⟩ := hK₀_unif (ε / (2 * L)) (by positivity)
  let η := min (min (r₁ / 2) η₁) (ε / (2 * (M + 1)))
  have hη : 0 < η := lt_min (lt_min (by positivity) hη₁) (by positivity)
  refine ⟨η, hη, ?_⟩
  rintro ⟨ρ, t⟩ ⟨hρ, ht⟩ hdist
  rw [Prod.dist_eq] at hdist
  have hdρ : |ρ - ρ₀| < η := by simpa [Real.dist_eq] using lt_of_le_of_lt (le_max_left _ _) hdist
  have hdt : |t - t₀| < η := by simpa [Real.dist_eq] using lt_of_le_of_lt (le_max_right _ _) hdist
  have hρ_K₀ : ρ ∈ Icc (ρ₀ - r₁ / 2) (ρ₀ + r₁ / 2) := by
    have : |ρ - ρ₀| < r₁ / 2 := lt_of_lt_of_le hdρ ((min_le_left _ _).trans (min_le_left _ _))
    rw [abs_lt] at this; exact ⟨by linarith, by linarith⟩
  have hρ₀_K₀ : ρ₀ ∈ Icc (ρ₀ - r₁ / 2) (ρ₀ + r₁ / 2) := ⟨by linarith, by linarith⟩
  have hint_ρ : IntervalIntegrable (K ρ) volume a t₀ :=
    (hK.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs ↦ ⟨hρ,
      uIcc_subset_Icc (left_mem_Icc.mpr hab.le) ht₀ hs⟩)).intervalIntegrable
  have hint_ρ₀ : IntervalIntegrable (K ρ₀) volume a t₀ :=
    (hK.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs ↦ ⟨hρ₀,
      uIcc_subset_Icc (left_mem_Icc.mpr hab.le) ht₀ hs⟩)).intervalIntegrable
  have hint_t : IntervalIntegrable (K ρ) volume t₀ t :=
    (hK.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs ↦ ⟨hρ,
      uIcc_subset_Icc ht₀ ht hs⟩)).intervalIntegrable
  have hsplit : (∫ s in a..t, K ρ s) - ∫ s in a..t₀, K ρ₀ s =
      (∫ s in a..t₀, K ρ s - K ρ₀ s) + ∫ s in t₀..t, K ρ s := by
    rw [intervalIntegral.integral_sub hint_ρ hint_ρ₀,
      ← intervalIntegral.integral_add_adjacent_intervals hint_ρ hint_t]
    abel
  have hn₁ : ‖∫ s in a..t₀, K ρ s - K ρ₀ s‖ ≤ (ε / (2 * L)) * |t₀ - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs_u : s ∈ uIcc a t₀ := Set.uIoc_subset_uIcc hs
    have hs' : s ∈ Icc a b := uIcc_subset_Icc (left_mem_Icc.mpr hab.le) ht₀ hs_u
    simpa [Function.uncurry, dist_eq_norm] using
      (hη₁_unif (ρ, s) ⟨hρ_K₀, hs'⟩ (ρ₀, s) ⟨hρ₀_K₀, hs'⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        exact lt_of_lt_of_le hdρ ((min_le_left _ _).trans (min_le_right _ _)))).le
  have hn₂ : ‖∫ s in t₀..t, K ρ s‖ ≤ M * |t - t₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
    have hs_u : s ∈ uIcc t₀ t := Set.uIoc_subset_uIcc hs
    have hs' : s ∈ Icc a b := uIcc_subset_Icc ht₀ ht hs_u
    exact hM (ρ, s) ⟨hρ_K₀, hs'⟩
  have hta_le : |t₀ - a| ≤ L := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht₀.1)]
    exact (sub_le_sub_right ht₀.2 a).trans (le_max_left _ _)
  have hn₁' : ‖∫ s in a..t₀, K ρ s - K ρ₀ s‖ ≤ ε / 2 := by
    calc ‖∫ s in a..t₀, K ρ s - K ρ₀ s‖
        ≤ (ε / (2 * L)) * |t₀ - a| := hn₁
      _ ≤ (ε / (2 * L)) * L := mul_le_mul_of_nonneg_left hta_le (by positivity)
      _ = ε / 2 := by field_simp [hL.ne']
  have hn₂' : ‖∫ s in t₀..t, K ρ s‖ < ε / 2 := by
    have h1 : |t - t₀| < ε / (2 * (M + 1)) := lt_of_lt_of_le hdt (min_le_right _ _)
    calc ‖∫ s in t₀..t, K ρ s‖
        ≤ M * |t - t₀| := hn₂
      _ < (M + 1) * (ε / (2 * (M + 1))) := by
          nlinarith [h1, abs_nonneg (t - t₀)]
      _ = ε / 2 := by field_simp [(by linarith : (0 : ℝ) < M + 1).ne']
  rw [dist_eq_norm, hsplit]
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

private theorem contDiffOn_intervalIntegral_Ioo_prod_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b δ : ℝ} (hab : a < b) (_hδ : 0 < δ) :
    ∀ (m : ℕ) (K : ℝ → ℝ → E), ContDiffOn ℝ m (Function.uncurry K) (Ioo (-δ) δ ×ˢ Icc a b) →
      ContDiffOn ℝ m (fun p : ℝ × ℝ ↦ ∫ s in a..p.2, K p.1 s) (Ioo (-δ) δ ×ˢ Icc a b) := by
  let S := Ioo (-δ) δ ×ˢ Icc a b
  have hS_uniq : UniqueDiffOn ℝ S := isOpen_Ioo.uniqueDiffOn.prod (uniqueDiffOn_Icc hab)
  intro m
  induction m with
  | zero =>
    intro K hK
    rw [show ((0 : ℕ) : ℕ∞ω) = (0 : ℕ∞ω) from rfl, contDiffOn_zero] at hK ⊢
    exact continuousOn_intervalIntegral_Ioo_prod_Icc hab hK
  | succ m ih =>
    intro K hK
    have hK_sm : ContDiffOn ℝ (m + 1) (Function.uncurry K) S := by simpa using hK
    let K_ρ : ℝ → ℝ → E := fun ρ s ↦ fderivWithin ℝ (Function.uncurry K) S (ρ, s) (1, 0)
    have hK_ρ_sm : ContDiffOn ℝ m (Function.uncurry K_ρ) S :=
      (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : ℝ))).contDiff.comp_contDiffOn
        (hK_sm.fderivWithin hS_uniq (by rfl))
    let H_ρ : ℝ → ℝ → E := fun ρ t ↦ ∫ s in a..t, K_ρ ρ s
    have hH_ρ_sm : ContDiffOn ℝ m (Function.uncurry H_ρ) S := ih K_ρ hK_ρ_sm
    let L : (ℝ × ℝ) → ((ℝ × ℝ) →L[ℝ] E) := fun p ↦
      (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (H_ρ p.1 p.2) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (K p.1 p.2)
    have hL_sm : ContDiffOn ℝ m L S := by
      have h1 : ContDiffOn ℝ m
          (fun p : ℝ × ℝ ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (H_ρ p.1 p.2)) S :=
        (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) E
          (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.comp_contDiffOn hH_ρ_sm
      have h2 : ContDiffOn ℝ m
          (fun p : ℝ × ℝ ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (K p.1 p.2)) S :=
        (ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) E
          (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.comp_contDiffOn
          (hK_sm.of_le (by exact_mod_cast Nat.le_succ m))
      exact h1.add h2
    rw [show (↑(m + 1) : ℕ∞ω) = (m : ℕ∞ω) + 1 by norm_cast,
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hS_uniq]
    refine ⟨fun h_eq ↦ by simp at h_eq, L, hL_sm, fun ⟨ρ₀, t₀⟩ ⟨hρ₀, ht₀⟩ ↦ ?_⟩
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp isOpen_Ioo ρ₀ hρ₀
    let K₀ : Set (ℝ × ℝ) := Icc (ρ₀ - r₁ / 2) (ρ₀ + r₁ / 2) ×ˢ Icc a b
    have hK₀_sub : K₀ ⊆ S := prod_mono
      (fun r hr ↦ hr₁_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]))
      Subset.rfl
    have hK₀_unif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hK_sm.continuousOn.mono hK₀_sub)
    rw [Metric.uniformContinuousOn_iff] at hK₀_unif
    obtain ⟨η₁, hη₁, hη₁_unif⟩ := hK₀_unif (c / 2) (by positivity)
    let L₀ := max (b - a) 1
    have hL₀ : 0 < L₀ := lt_max_of_lt_right one_pos
    have hK_ρ_unif := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hK_ρ_sm.continuousOn.mono hK₀_sub)
    rw [Metric.uniformContinuousOn_iff] at hK_ρ_unif
    obtain ⟨η₂, hη₂, hη₂_unif⟩ := hK_ρ_unif (c / (2 * L₀)) (by positivity)
    let η := min (min (r₁ / 2) η₁) η₂
    have hη : 0 < η := lt_min (lt_min (by positivity) hη₁) hη₂
    rw [eventually_nhdsWithin_iff]
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds (ρ₀, t₀) hη) ?_
    rintro ⟨ρ, t⟩ hball ⟨hρ, ht⟩
    have hdρ : |ρ - ρ₀| < η := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] at hball
      exact lt_of_le_of_lt (le_max_left _ _) hball
    have hdt : |t - t₀| < η := by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] at hball
      exact lt_of_le_of_lt (le_max_right _ _) hball
    have hρ_K₀ : ρ ∈ Icc (ρ₀ - r₁ / 2) (ρ₀ + r₁ / 2) := by
      have : |ρ - ρ₀| < r₁ / 2 := lt_of_lt_of_le hdρ ((min_le_left _ _).trans (min_le_left _ _))
      rw [abs_lt] at this; exact ⟨by linarith, by linarith⟩
    have hρ₀_K₀ : ρ₀ ∈ Icc (ρ₀ - r₁ / 2) (ρ₀ + r₁ / 2) := ⟨by linarith, by linarith⟩
    have hsub_seg : ∀ r ∈ uIcc ρ₀ ρ, r ∈ Icc (ρ₀ - r₁ / 2) (ρ₀ + r₁ / 2) :=
      fun r hr ↦ uIcc_subset_Icc hρ₀_K₀ hρ_K₀ hr
    have hsub_S : ∀ r ∈ uIcc ρ₀ ρ, r ∈ Ioo (-δ) δ := fun r hr ↦
      (hK₀_sub (⟨hsub_seg r hr, left_mem_Icc.mpr hab.le⟩ : (r, a) ∈ K₀)).1
    have hK_ρ_int : IntervalIntegrable (K_ρ ρ₀) volume a t₀ :=
      (hK_ρ_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun s hs ↦ ⟨hρ₀, uIcc_subset_Icc (left_mem_Icc.mpr hab.le) ht₀ hs⟩)).intervalIntegrable
    have hint_ρ : IntervalIntegrable (K ρ) volume a t₀ :=
      (hK_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun s hs ↦ ⟨hρ, uIcc_subset_Icc (left_mem_Icc.mpr hab.le) ht₀ hs⟩)).intervalIntegrable
    have hint_ρ₀ : IntervalIntegrable (K ρ₀) volume a t₀ :=
      (hK_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun s hs ↦ ⟨hρ₀, uIcc_subset_Icc (left_mem_Icc.mpr hab.le) ht₀ hs⟩)).intervalIntegrable
    have hint_t : IntervalIntegrable (K ρ) volume t₀ t :=
      (hK_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun s hs ↦ ⟨hρ, uIcc_subset_Icc ht₀ ht hs⟩)).intervalIntegrable
    have hL_eval : L (ρ₀, t₀) ((ρ, t) - (ρ₀, t₀)) =
        (ρ - ρ₀) • H_ρ ρ₀ t₀ + (t - t₀) • K ρ₀ t₀ := by simp [L]
    have hsplit : (∫ s in a..t, K ρ s) - (∫ s in a..t₀, K ρ₀ s) - L (ρ₀, t₀) ((ρ, t) - (ρ₀, t₀)) =
        (∫ s in a..t₀, K ρ s - K ρ₀ s - (ρ - ρ₀) • K_ρ ρ₀ s) +
          (∫ s in t₀..t, K ρ s - K ρ₀ t₀) := by
      rw [hL_eval]
      have h1 : (∫ s in a..t₀, K ρ s - K ρ₀ s - (ρ - ρ₀) • K_ρ ρ₀ s) =
          (∫ s in a..t₀, K ρ s) - (∫ s in a..t₀, K ρ₀ s) - (ρ - ρ₀) • H_ρ ρ₀ t₀ := by
        have hsm : IntervalIntegrable (fun s ↦ (ρ - ρ₀) • K_ρ ρ₀ s) volume a t₀ :=
          (continuousOn_const.smul (hK_ρ_sm.continuousOn.comp
            (continuousOn_const.prodMk continuousOn_id) fun s hs ↦
              ⟨hρ₀, uIcc_subset_Icc (left_mem_Icc.mpr hab.le) ht₀ hs⟩)).intervalIntegrable
        have hs1 := intervalIntegral.integral_sub (hint_ρ.sub hint_ρ₀) hsm
        have hs2 := intervalIntegral.integral_sub hint_ρ hint_ρ₀
        change (∫ s in a..t₀, (K ρ s - K ρ₀ s) - (ρ - ρ₀) • K_ρ ρ₀ s) = _
        dsimp only [H_ρ]
        rw [hs1, hs2, intervalIntegral.integral_smul]
      have h2 : (∫ s in t₀..t, K ρ s - K ρ₀ t₀) =
          (∫ s in t₀..t, K ρ s) - (t - t₀) • K ρ₀ t₀ := by
        rw [intervalIntegral.integral_sub hint_t (continuous_const.intervalIntegrable t₀ t),
          intervalIntegral.integral_const]
      rw [h1, h2, ← intervalIntegral.integral_add_adjacent_intervals hint_ρ hint_t]; abel
    have hmv : ∀ s ∈ Icc a b,
        ‖K ρ s - K ρ₀ s - (ρ - ρ₀) • K_ρ ρ₀ s‖ ≤ (c / (2 * L₀)) * |ρ - ρ₀| := by
      intro s hs
      have hdiff : ∀ r ∈ uIcc ρ₀ ρ, HasDerivAt (fun x ↦ K x s) (K_ρ r s) r := by
        intro r hr
        have hrS : (r, s) ∈ S := ⟨hsub_S r hr, hs⟩
        have hf := ((hK_sm (r, s) hrS).differentiableWithinAt (by
          simp)).hasFDerivWithinAt.comp_hasDerivWithinAt r
          ((hasDerivWithinAt_id r (Ioo (-δ) δ)).prodMk (hasDerivWithinAt_const r (Ioo (-δ) δ) s))
          (by intro x hx; exact ⟨hx, hs⟩)
        exact hf.hasDerivAt (isOpen_Ioo.mem_nhds (hsub_S r hr))
      have hftc_r : K ρ s - K ρ₀ s = ∫ r in ρ₀..ρ, K_ρ r s := by
        refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr ↦ hdiff r hr) ?_).symm
        exact (hK_ρ_sm.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          (fun r hr ↦ ⟨hsub_S r hr, hs⟩)).intervalIntegrable
      have hsub_r : K ρ s - K ρ₀ s - (ρ - ρ₀) • K_ρ ρ₀ s =
          ∫ r in ρ₀..ρ, (K_ρ r s - K_ρ ρ₀ s) := by
        rw [hftc_r, intervalIntegral.integral_sub ?_ (continuous_const.intervalIntegrable ρ₀ ρ),
          intervalIntegral.integral_const]
        exact (hK_ρ_sm.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
          (fun r hr ↦ ⟨hsub_S r hr, hs⟩)).intervalIntegrable
      rw [hsub_r]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ ?_
      have hr' : r ∈ uIcc ρ₀ ρ := Set.uIoc_subset_uIcc (by simpa using hr)
      have hdist_r : |r - ρ₀| ≤ |ρ - ρ₀| := by
        rcases le_total ρ₀ ρ with hle | hle
        · rw [uIcc_of_le hle] at hr'
          rw [abs_of_nonneg (sub_nonneg.mpr hr'.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          exact sub_le_sub_right hr'.2 ρ₀
        · rw [uIcc_comm, uIcc_of_le hle] at hr'
          rw [abs_of_nonpos (sub_nonpos.mpr hr'.2), abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [hr'.1]
      simpa [Function.uncurry, dist_eq_norm] using
        (hη₂_unif (r, s) ⟨hsub_seg r hr', hs⟩ (ρ₀, s) ⟨hρ₀_K₀, hs⟩ (by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
          exact lt_of_le_of_lt hdist_r (lt_of_lt_of_le hdρ (min_le_right _ _)))).le
    have h1_bound : ‖∫ s in a..t₀, K ρ s - K ρ₀ s - (ρ - ρ₀) • K_ρ ρ₀ s‖ ≤ (c / 2) * |ρ - ρ₀| := by
      have hta_le : |t₀ - a| ≤ L₀ := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht₀.1)]
        exact (sub_le_sub_right ht₀.2 a).trans (le_max_left _ _)
      have h1 : ‖∫ s in a..t₀, K ρ s - K ρ₀ s - (ρ - ρ₀) • K_ρ ρ₀ s‖ ≤
          ((c / (2 * L₀)) * |ρ - ρ₀|) * |t₀ - a| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        have hs_u : s ∈ uIcc a t₀ := Set.uIoc_subset_uIcc hs
        exact hmv s (uIcc_subset_Icc (left_mem_Icc.mpr hab.le) ht₀ hs_u)
      calc ‖∫ s in a..t₀, K ρ s - K ρ₀ s - (ρ - ρ₀) • K_ρ ρ₀ s‖
          ≤ ((c / (2 * L₀)) * |ρ - ρ₀|) * |t₀ - a| := h1
        _ ≤ ((c / (2 * L₀)) * |ρ - ρ₀|) * L₀ := mul_le_mul_of_nonneg_left hta_le (by positivity)
        _ = (c / 2) * |ρ - ρ₀| := by field_simp [hL₀.ne']
    have h2_bound : ‖∫ s in t₀..t, K ρ s - K ρ₀ t₀‖ ≤ (c / 2) * |t - t₀| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      have hs_u : s ∈ uIcc t₀ t := Set.uIoc_subset_uIcc hs
      have hs' : s ∈ Icc a b := uIcc_subset_Icc ht₀ ht hs_u
      have hdist_s : |s - t₀| ≤ |t - t₀| := by
        rcases le_total t₀ t with hle | hle
        · rw [uIcc_of_le hle] at hs_u
          rw [abs_of_nonneg (sub_nonneg.mpr hs_u.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          exact sub_le_sub_right hs_u.2 t₀
        · rw [uIcc_comm, uIcc_of_le hle] at hs_u
          rw [abs_of_nonpos (sub_nonpos.mpr hs_u.2), abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [hs_u.1]
      simpa [Function.uncurry, dist_eq_norm] using
        (hη₁_unif (ρ, s) ⟨hρ_K₀, hs'⟩ (ρ₀, t₀) ⟨hρ₀_K₀, ht₀⟩ (by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact max_lt (lt_of_lt_of_le hdρ ((min_le_left _ _).trans (min_le_right _ _)))
            (lt_of_le_of_lt hdist_s
              (lt_of_lt_of_le hdt ((min_le_left _ _).trans (min_le_right _ _)))))).le
    have hnorm_pair : |ρ - ρ₀| ≤ ‖(ρ, t) - (ρ₀, t₀)‖ ∧ |t - t₀| ≤ ‖(ρ, t) - (ρ₀, t₀)‖ := by
      rw [Prod.norm_def]
      exact ⟨by simp [Real.norm_eq_abs], by simp [Real.norm_eq_abs]⟩
    rw [hsplit]
    calc ‖(∫ s in a..t₀, K ρ s - K ρ₀ s - (ρ - ρ₀) • K_ρ ρ₀ s) + (∫ s in t₀..t, K ρ s - K ρ₀ t₀)‖
        ≤ ‖∫ s in a..t₀, K ρ s - K ρ₀ s - (ρ - ρ₀) • K_ρ ρ₀ s‖ + ‖∫ s in t₀..t, K ρ s - K ρ₀ t₀‖ :=
          norm_add_le _ _
      _ ≤ (c / 2) * |ρ - ρ₀| + (c / 2) * |t - t₀| := add_le_add h1_bound h2_bound
      _ ≤ (c / 2) * ‖(ρ, t) - (ρ₀, t₀)‖ + (c / 2) * ‖(ρ, t) - (ρ₀, t₀)‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hnorm_pair.1 (by positivity))
            (mul_le_mul_of_nonneg_left hnorm_pair.2 (by positivity))
      _ = c * ‖(ρ, t) - (ρ₀, t₀)‖ := by ring

/-- **Cramer admissible variation lift**: if $\gamma = \psi + \varepsilon\phi : [a, b] \to
\mathbb{D}^2$ is admissible and $\psi$ is not a straight line (i.e. $N_\psi$ is nonconstant on
$(a, b)$), then every smooth fixed-endpoint real variation $\Psi$ of $\psi$ lifts to a smooth
fixed-endpoint admissible variation $\Gamma$ of $\gamma$ whose real part is $\Psi$. -/
theorem exists_admissible_lift_of_nonconstant_normal {a b : ℝ} (hab : a < b)
    {γ : ℝ → DualPlane} (hγ : IsAdmissibleCurveOn a b γ)
    (hnonconst : ∃ t₁ ∈ Set.Ioo a b, ∃ t₂ ∈ Set.Ioo a b,
      ⟪realUnitNormal a b (fun s ↦ realPart (γ s)) t₁,
        realUnitTangent a b (fun s ↦ realPart (γ s)) t₂⟫_ℝ ≠ 0)
    {Ψ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΨ : IsSmoothRealVariationOn a b (fun t ↦ realPart (γ t)) Ψ) :
    ∃ Γ : ℝ → ℝ → DualPlane, IsSmoothAdmissibleVariationOn a b γ Γ ∧
      ∀ ρ t, realPart (Γ ρ t) = Ψ ρ t := by
  let ψ := fun s ↦ realPart (γ s); let ϕ := fun s ↦ dualPart (γ s)
  have hreg := hγ.isRealRegularCurveOn_realPart
  obtain ⟨θ₀₁, θ₀₂, hθ₀₁, hθ₀₂, _, hdet⟩ :=
    exists_bump_pair_of_nonconstant_normal hab hreg hnonconst
  let spd0 : ℝ → ℝ := fun t ↦ ‖derivWithin ψ (Icc a b) t‖
  have hspd0_sm := hreg.contDiffOn_norm_derivWithin hab
  have hspd0_pos : ∀ t ∈ Icc a b, 0 < spd0 t := fun t ht ↦ hreg.norm_derivWithin_pos ht
  let θ₁ : ℝ → ℝ := fun t ↦ θ₀₁ t / spd0 t
  let θ₂ : ℝ → ℝ := fun t ↦ θ₀₂ t / spd0 t
  have hθ₁ : ContDiffOn ℝ ∞ θ₁ (Icc a b) := hθ₀₁.div hspd0_sm fun t ht ↦ (hspd0_pos t ht).ne'
  have hθ₂ : ContDiffOn ℝ ∞ θ₂ (Icc a b) := hθ₀₂.div hspd0_sm fun t ht ↦ (hspd0_pos t ht).ne'
  let μ : ℝ → ℝ := normalDualSpeed a b γ
  have hμ_sm : ContDiffOn ℝ ∞ μ (Icc a b) := hγ.contDiffOn_normalDualSpeed hab
  obtain ⟨hΨ0, δ, hδ, hΨsm, hΨprop⟩ := (isSmoothRealVariationOn_iff _ _ _ _).mp hΨ
  let U : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun ρ t ↦ rot90 (derivWithin (Ψ ρ) (Icc a b) t)
  let S := Ioo (-δ) δ ×ˢ Icc a b
  have hΨ'_sm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ derivWithin (Ψ p.1) (Icc a b) p.2) S := by
    have hs : UniqueDiffOn ℝ S := isOpen_Ioo.uniqueDiffOn.prod (uniqueDiffOn_Icc hab)
    refine ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2))
      ((0, 1) : ℝ × ℝ)).contDiff.comp_contDiffOn (hΨsm.fderivWithin hs top_add_one_le_infty)).congr
      fun p hp ↦ ?_
    have hder := ((hΨsm p hp).differentiableWithinAt infty_ne_zero).hasFDerivWithinAt
    have hcomp := hder.comp_hasDerivWithinAt p.2
      ((hasDerivWithinAt_const p.2 (Icc a b) p.1).prodMk (hasDerivWithinAt_id p.2 (Icc a b)))
      (fun x hx ↦ (⟨hp.1, hx⟩ : (p.1, x) ∈ S))
    change derivWithin (Ψ p.1) (Icc a b) p.2 =
      fderivWithin ℝ (Function.uncurry Ψ) S p (0, 1)
    rw [← hcomp.derivWithin (uniqueDiffOn_Icc hab p.2 hp.2)]; rfl
  have hU_sm : ContDiffOn ℝ ∞ (Function.uncurry U) S := rot90.contDiff.comp_contDiffOn hΨ'_sm
  have hU_cont : ContinuousOn (Function.uncurry U) S := hU_sm.continuousOn
  let v₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun ρ ↦ ∫ t in a..b, θ₁ t • U ρ t
  let v₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun ρ ↦ ∫ t in a..b, θ₂ t • U ρ t
  let R : ℝ → EuclideanSpace ℝ (Fin 2) := fun ρ ↦ (ϕ b - ϕ a) - ∫ t in a..b, μ t • U ρ t
  have hU0 : ∀ t ∈ Icc a b, U 0 t = spd0 t • realUnitNormal a b ψ t := fun t ht ↦ by
    have hΨ'_0 : derivWithin (Ψ 0) (Icc a b) t = derivWithin ψ (Icc a b) t :=
      derivWithin_congr (fun s hs ↦ hΨ0 s hs) (hΨ0 t ht)
    dsimp only [U, spd0]; rw [hΨ'_0, realUnitNormal_def, ← map_smul, realUnitTangent_def,
      smul_smul, mul_inv_cancel₀ (hspd0_pos t ht).ne', one_smul]
  have hv₁0 : v₁ 0 = ∫ t in a..b, θ₀₁ t • realUnitNormal a b ψ t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_; rw [uIcc_of_le hab.le] at ht
    rw [hU0 t ht, smul_smul]; congr 1; exact div_mul_cancel₀ _ (hspd0_pos t ht).ne'
  have hv₂0 : v₂ 0 = ∫ t in a..b, θ₀₂ t • realUnitNormal a b ψ t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_; rw [uIcc_of_le hab.le] at ht
    rw [hU0 t ht, smul_smul]; congr 1; exact div_mul_cancel₀ _ (hspd0_pos t ht).ne'
  have hϕ'_eq : ∀ t ∈ Icc a b, derivWithin ϕ (Icc a b) t = μ t • U 0 t := fun t ht ↦ by
    have hμ_exp := hγ.dualUnitTangent_eq hab ht
    have hd_part := congrArg dualPart hμ_exp
    have hdual_T : dualPart (dualUnitTangent a b γ t) =
        ‖derivWithin ψ (Icc a b) t‖⁻¹ • derivWithin ϕ (Icc a b) t := by
      rw [dualUnitTangent_def, dualPart_smul, dualPart_derivWithin hab hγ.contDiffOn ht]
    have hdual_rhs : dualPart (mkDualVec (realUnitTangent a b ψ t) 0 +
        (DualNumber.eps * TrivSqZeroExt.inl (normalDualSpeed a b γ t)) •
          mkDualVec (realUnitNormal a b ψ t) 0) =
        μ t • realUnitNormal a b ψ t := by simp [μ]
    rw [hdual_T, hdual_rhs] at hd_part
    have hsc := congrArg (‖derivWithin ψ (Icc a b) t‖ • ·) hd_part
    rw [smul_smul, mul_inv_cancel₀ (hreg.norm_derivWithin_pos ht).ne', one_smul, smul_smul,
      mul_comm] at hsc
    rw [hsc, hU0 t ht, smul_smul, mul_comm]
  have hR0 : R 0 = 0 := by
    dsimp only [R]
    have hftc : (∫ t in a..b, μ t • U 0 t) = ϕ b - ϕ a := by
      have hcon : (∫ t in a..b, μ t • U 0 t) = ∫ t in a..b, derivWithin ϕ (Icc a b) t :=
        intervalIntegral.integral_congr fun t ht ↦ (hϕ'_eq t (uIcc_of_le hab.le ▸ ht)).symm
      rw [hcon]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
        hγ.contDiffOn_dualPart.continuousOn (fun t ht ↦
          (((hγ.contDiffOn_dualPart t (Ioo_subset_Icc_self ht)).differentiableWithinAt
            infty_ne_zero).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
        ((hγ.contDiffOn_dualPart.derivWithin (uniqueDiffOn_Icc hab)
          top_add_one_le_infty).continuousOn.intervalIntegrable_of_Icc hab.le)
    rw [hftc, sub_self]
  have hint_param : ∀ {w : ℝ → ℝ}, ContDiffOn ℝ ∞ w (Icc a b) →
      ContDiffOn ℝ ∞ (fun ρ ↦ ∫ t in a..b, w t • U ρ t) (Ioo (-δ) δ) := by
    intro w hw
    have hcomp : ContDiffOn ℝ ∞ (Function.uncurry fun ρ t ↦ w t • U ρ t) S :=
      (hw.comp contDiffOn_snd (mapsTo_snd_prod : MapsTo Prod.snd S (Icc a b))).smul hU_sm
    have hpi : ContDiffOn ℝ ∞ (fun ρ ↦ ∫ t in Ioc a b, w t • U ρ t) (Ioo (-δ) δ) :=
      ContDiffOn.parametric_integral isOpen_Ioo isCompact_Icc Ioc_subset_Icc_self hcomp
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    exact hpi.congr fun ρ _ ↦ intervalIntegral.integral_of_le hab.le
  have hv₁_sm : ContDiffOn ℝ ∞ v₁ (Ioo (-δ) δ) := hint_param hθ₁
  have hv₂_sm : ContDiffOn ℝ ∞ v₂ (Ioo (-δ) δ) := hint_param hθ₂
  have hR_sm : ContDiffOn ℝ ∞ R (Ioo (-δ) δ) := contDiffOn_const.sub (hint_param hμ_sm)
  let D : ℝ → ℝ := fun ρ ↦ v₁ ρ 0 * v₂ ρ 1 - v₁ ρ 1 * v₂ ρ 0
  have hD_sm : ContDiffOn ℝ ∞ D (Ioo (-δ) δ) :=
    (((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp_contDiffOn
      hv₁_sm).mul ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ)
      1).contDiff.comp_contDiffOn hv₂_sm)).sub
      (((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp_contDiffOn
        hv₁_sm).mul ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ)
        0).contDiff.comp_contDiffOn hv₂_sm))
  have hD0 : D 0 ≠ 0 := by dsimp only [D]; rw [hv₁0, hv₂0]; exact hdet
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hD_cont : ContinuousAt D 0 := hD_sm.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0)
  rw [Metric.continuousAt_iff] at hD_cont
  obtain ⟨r₁, hr₁, hr₁_ball⟩ := hD_cont (|D 0| / 2) (by positivity)
  let δ' := min δ r₁
  have hδ' : 0 < δ' := lt_min hδ hr₁
  have hsub' : Ioo (-δ') δ' ⊆ Ioo (-δ) δ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  have hD_ne : ∀ ρ ∈ Ioo (-δ') δ', D ρ ≠ 0 := fun ρ hρ hzero ↦ by
    have hdist : dist ρ 0 < r₁ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hρ.1,
        lt_of_lt_of_le hρ.2 (min_le_right _ _)⟩
    have := hr₁_ball hdist
    rw [hzero, Real.dist_eq, zero_sub, abs_neg] at this; linarith [abs_pos.mpr hD0]
  let c₁ : ℝ → ℝ := fun ρ ↦ (R ρ 0 * v₂ ρ 1 - R ρ 1 * v₂ ρ 0) / D ρ
  let c₂ : ℝ → ℝ := fun ρ ↦ (v₁ ρ 0 * R ρ 1 - v₁ ρ 1 * R ρ 0) / D ρ
  have hc₁0 : c₁ 0 = 0 := by simp [c₁, hR0]
  have hc₂0 : c₂ 0 = 0 := by simp [c₂, hR0]
  have hc_lin : ∀ ρ ∈ Ioo (-δ') δ', c₁ ρ • v₁ ρ + c₂ ρ • v₂ ρ = R ρ := by
    intro ρ hρ; have hDρ := hD_ne ρ hρ
    ext i; fin_cases i <;>
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c₁, c₂, Fin.zero_eta, Fin.isValue,
        Fin.mk_one]
      change ((R ρ 0 * v₂ ρ 1 - R ρ 1 * v₂ ρ 0) / D ρ * v₁ ρ _ +
        (v₁ ρ 0 * R ρ 1 - v₁ ρ 1 * R ρ 0) / D ρ * v₂ ρ _) = R ρ _
      field_simp [hDρ]; dsimp only [D]; ring
  have hc₁_sm : ContDiffOn ℝ ∞ c₁ (Ioo (-δ') δ') :=
    ((((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp_contDiffOn
      (hR_sm.mono hsub')).mul ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ)
      1).contDiff.comp_contDiffOn (hv₂_sm.mono hsub'))).sub
      (((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp_contDiffOn
        (hR_sm.mono hsub')).mul ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ)
        0).contDiff.comp_contDiffOn (hv₂_sm.mono hsub')))).div (hD_sm.mono hsub') hD_ne
  have hc₂_sm : ContDiffOn ℝ ∞ c₂ (Ioo (-δ') δ') :=
    ((((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp_contDiffOn
      (hv₁_sm.mono hsub')).mul ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ)
      1).contDiff.comp_contDiffOn (hR_sm.mono hsub'))).sub
      (((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp_contDiffOn
        (hv₁_sm.mono hsub')).mul ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ)
        0).contDiff.comp_contDiffOn (hR_sm.mono hsub')))).div (hD_sm.mono hsub') hD_ne
  let G : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun ρ t ↦ (μ t + c₁ ρ * θ₁ t + c₂ ρ * θ₂ t) • U ρ t
  let Φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun ρ t ↦ ϕ a + ∫ s in a..t, G ρ s
  let S' := Ioo (-δ') δ' ×ˢ Icc a b
  have hS'_sub : S' ⊆ S := prod_mono hsub' Subset.rfl
  have hG_sm : ContDiffOn ℝ ∞ (Function.uncurry G) S' := by
    have hcoeff : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ μ p.2 + c₁ p.1 * θ₁ p.2 + c₂ p.1 * θ₂ p.2) S' :=
      ((hμ_sm.comp contDiffOn_snd (mapsTo_snd_prod : MapsTo Prod.snd S' (Icc a b))).add
        ((hc₁_sm.comp contDiffOn_fst (mapsTo_fst_prod : MapsTo Prod.fst S' (Ioo (-δ') δ'))).mul
          (hθ₁.comp contDiffOn_snd (mapsTo_snd_prod : MapsTo Prod.snd S' (Icc a b))))).add
        ((hc₂_sm.comp contDiffOn_fst (mapsTo_fst_prod : MapsTo Prod.fst S' (Ioo (-δ') δ'))).mul
          (hθ₂.comp contDiffOn_snd (mapsTo_snd_prod : MapsTo Prod.snd S' (Icc a b))))
    exact hcoeff.smul (hU_sm.mono hS'_sub)
  have hΦ_sm : ContDiffOn ℝ ∞ (Function.uncurry Φ) S' := by
    refine contDiffOn_const.add ?_
    rw [contDiffOn_infty]
    intro m
    exact contDiffOn_intervalIntegral_Ioo_prod_Icc hab hδ' m G (hG_sm.of_le (mod_cast le_top))
  let Γ : ℝ → ℝ → DualPlane := fun ρ t ↦ mkDualVec (Ψ ρ t) (Φ ρ t)
  refine ⟨Γ, (isSmoothAdmissibleVariationOn_iff _ _ _ _).mpr
    ⟨fun t ht ↦ ?_, δ', hδ', ?_, fun ρ hρ ↦ ⟨?_, ?_, ?_⟩⟩, fun ρ t ↦ by simp [Γ]⟩
  · apply dualSpace_ext
    · simp [Γ, hΨ0 t ht]
    · simp only [Γ, dualPart_mkDualVec, Φ]
      have hG0 : ∀ s, G 0 s = μ s • U 0 s := fun s ↦ by simp [G, hc₁0, hc₂0]
      have hcon : (∫ s in a..t, G 0 s) = ∫ s in a..t, derivWithin ϕ (Icc a b) s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          have hs' : s ∈ Icc a b := uIcc_subset_Icc (left_mem_Icc.mpr hab.le) ht hs
          rw [hG0 s]; exact (hϕ'_eq s hs').symm
      rw [hcon]
      rcases eq_or_lt_of_le ht.1 with rfl | hat
      · rw [intervalIntegral.integral_same, add_zero]
      · have ht_sub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
        have hdual_diff : ∀ s ∈ Ioo a t, HasDerivAt ϕ (derivWithin ϕ (Icc a b) s) s := fun s hs ↦
          (((hγ.contDiffOn_dualPart s (ht_sub (Ioo_subset_Icc_self hs))).differentiableWithinAt
            infty_ne_zero).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds
              (lt_of_le_of_lt le_rfl hs.1) (lt_of_lt_of_le hs.2 ht.2))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
          (hγ.contDiffOn_dualPart.continuousOn.mono ht_sub) hdual_diff
          ((hγ.contDiffOn_dualPart.derivWithin (uniqueDiffOn_Icc hab)
            top_add_one_le_infty).continuousOn.intervalIntegrable_of_Icc hab.le |>.mono_set
              (uIcc_of_le hab.le ▸ Set.uIcc_subset_Icc (left_mem_Icc.mpr hab.le) ht))]
        change dualPart (γ a) + (dualPart (γ t) - dualPart (γ a)) = dualPart (γ t); abel
  · refine ((realInlCLM2.contDiff.comp_contDiffOn (hΨsm.mono hS'_sub)).add
      (dualInrCLM2.contDiff.comp_contDiffOn hΦ_sm)).congr fun p _ ↦ ?_
    apply dualSpace_ext <;> simp [Γ, Function.uncurry]
  · apply dualSpace_ext
    · simp [Γ, (hΨprop ρ (hsub' hρ)).1]
    · simp [Γ, Φ, ϕ]
  · apply dualSpace_ext
    · simp [Γ, (hΨprop ρ (hsub' hρ)).2.1]
    · simp only [Γ, dualPart_mkDualVec, Φ]
      have hG_int : (∫ t in a..b, G ρ t) =
          (∫ t in a..b, μ t • U ρ t) + c₁ ρ • v₁ ρ + c₂ ρ • v₂ ρ := by
        have hm : IntervalIntegrable (fun t ↦ μ t • U ρ t) volume a b :=
          ((hμ_sm.continuousOn).smul (hU_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun t ht ↦ ⟨hsub' hρ, ht⟩)).intervalIntegrable_of_Icc hab.le
        have ht1 : IntervalIntegrable (fun t ↦ θ₁ t • U ρ t) volume a b :=
          ((hθ₁.continuousOn).smul (hU_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun t ht ↦ ⟨hsub' hρ, ht⟩)).intervalIntegrable_of_Icc hab.le
        have ht2 : IntervalIntegrable (fun t ↦ θ₂ t • U ρ t) volume a b :=
          ((hθ₂.continuousOn).smul (hU_cont.comp (continuousOn_const.prodMk continuousOn_id)
            fun t ht ↦ ⟨hsub' hρ, ht⟩)).intervalIntegrable_of_Icc hab.le
        have hsm1 : IntervalIntegrable (fun t ↦ c₁ ρ • (θ₁ t • U ρ t)) volume a b :=
          ((continuousOn_const (c := c₁ ρ)).smul (hθ₁.continuousOn.smul
            (hU_cont.comp (continuousOn_const.prodMk continuousOn_id)
              fun t ht ↦ ⟨hsub' hρ, ht⟩))).intervalIntegrable_of_Icc hab.le
        have hsm2 : IntervalIntegrable (fun t ↦ c₂ ρ • (θ₂ t • U ρ t)) volume a b :=
          ((continuousOn_const (c := c₂ ρ)).smul (hθ₂.continuousOn.smul
            (hU_cont.comp (continuousOn_const.prodMk continuousOn_id)
              fun t ht ↦ ⟨hsub' hρ, ht⟩))).intervalIntegrable_of_Icc hab.le
        have hcon : (∫ t in a..b, G ρ t) =
            ∫ t in a..b, (μ t • U ρ t + c₁ ρ • (θ₁ t • U ρ t) + c₂ ρ • (θ₂ t • U ρ t)) :=
          intervalIntegral.integral_congr fun t _ ↦ by
            dsimp only [G]; rw [add_smul, add_smul, smul_smul, smul_smul, mul_comm (c₁ ρ),
              mul_comm (c₂ ρ), ← smul_smul, ← smul_smul]
        rw [hcon, intervalIntegral.integral_add (hm.add hsm1) hsm2,
          intervalIntegral.integral_add hm hsm1, intervalIntegral.integral_smul,
          intervalIntegral.integral_smul]
      rw [hG_int, add_assoc, hc_lin ρ hρ]
      simp [R, ϕ]
  · have hΨρ_reg : IsRealRegularCurveOn a b (Ψ ρ) := (hΨprop ρ (hsub' hρ)).2.2
    have hΓρ_sm : ContDiffOn ℝ ∞ (Γ ρ) (Icc a b) := by
      refine ((realInlCLM2.contDiff.comp_contDiffOn hΨρ_reg.contDiffOn).add
        (dualInrCLM2.contDiff.comp_contDiffOn
          (hΦ_sm.comp (contDiffOn_const.prodMk contDiffOn_id) fun t ht ↦ ⟨hρ, ht⟩))).congr
        fun t _ ↦ ?_
      apply dualSpace_ext <;> simp [Γ]
    rw [isAdmissibleCurveOn_iff]
    refine ⟨hΓρ_sm, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hr : (fun s ↦ realPart (Γ ρ s)) = Ψ ρ := funext fun s ↦ by simp [Γ]
      rw [hr]; exact hΨρ_reg.derivWithin_ne_zero ht
    · have hG_cont_ρ : ContinuousOn (fun s ↦ G ρ s) (Icc a b) := by
        have hcomp : ContinuousOn (Function.uncurry G ∘ fun s ↦ (ρ, s)) (Icc a b) :=
          hG_sm.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hρ, hs⟩
        exact hcomp
      have hΦ_deriv : derivWithin (Φ ρ) (Icc a b) t = G ρ t := by
        have hd := ((hasDerivAt_integral_Icc_compact_support hab hG_cont_ρ t ht).const_add (ϕ a))
        exact hd.derivWithin (uniqueDiffOn_Icc hab t ht)
      have hr : (fun s ↦ realPart (Γ ρ s)) = Ψ ρ := funext fun s ↦ by simp [Γ]
      have hd : (fun s ↦ dualPart (Γ ρ s)) = Φ ρ := funext fun s ↦ by simp [Γ]
      rw [hr, hd, hΦ_deriv]
      dsimp only [G, U]
      rw [real_inner_smul_right, inner_self_rot90, mul_zero]

/-! ### 2. Unconditional Splitting Principle -/

/-- For a real regular curve $\psi : [a, b] \to \mathbb{R}^2$, if $N_\psi$ is proportional to a
constant vector everywhere on $[a, b]$ (i.e. $\langle N_\psi(t_1), T_\psi(t_2) \rangle = 0$ for all
$t_1, t_2 \in (a, b)$), then $\kappa_\psi(t) = 0$ everywhere on $[a, b]$ and $N_\psi$ is constant on
$[a, b]$. -/
private theorem realCurvature_eq_zero_and_normal_const_of_ortho {a b : ℝ} (hab : a < b)
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2)} (hψ : IsRealRegularCurveOn a b ψ)
    (hconst : ∀ t₁ ∈ Ioo a b, ∀ t₂ ∈ Ioo a b,
      ⟪realUnitNormal a b ψ t₁, realUnitTangent a b ψ t₂⟫_ℝ = 0) :
    (∀ t ∈ Icc a b, realSignedCurvature a b ψ t = 0) ∧
      ∃ N₀ : EuclideanSpace ℝ (Fin 2), ‖N₀‖ = 1 ∧
        ∀ t ∈ Icc a b, realUnitNormal a b ψ t = N₀ := by
  let t₀ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  let T₀ := realUnitTangent a b ψ t₀; let N₀ := realUnitNormal a b ψ t₀
  have hT₀ : ‖T₀‖ = 1 := hψ.norm_realUnitTangent (Ioo_subset_Icc_self ht₀)
  have hN₀ : ‖N₀‖ = 1 := by simp [N₀, hψ.norm_realUnitNormal (Ioo_subset_Icc_self ht₀)]
  have hT_cont : ContinuousOn (realUnitTangent a b ψ) (Icc a b) :=
    (hψ.contDiffOn_realUnitTangent hab).continuousOn
  have hT_pm : ∀ t ∈ Ioo a b, realUnitTangent a b ψ t = T₀ ∨ realUnitTangent a b ψ t = -T₀ := by
    intro t ht
    have hort : ⟪N₀, realUnitTangent a b ψ t⟫_ℝ = 0 := hconst t₀ ht₀ t ht
    have hexp := orthonormal_pair_rot90 hT₀ (realUnitTangent a b ψ t)
    rw [← realUnitNormal_def a b ψ t₀, hort, zero_smul, add_zero] at hexp
    have hnorm : ‖realUnitTangent a b ψ t‖ = 1 :=
      hψ.norm_realUnitTangent (Ioo_subset_Icc_self ht)
    have hc : |⟪T₀, realUnitTangent a b ψ t⟫_ℝ| = 1 := by
      have hcon := congrArg norm hexp
      rw [norm_smul, hnorm, hT₀, mul_one, Real.norm_eq_abs] at hcon
      exact hcon.symm
    rcases (abs_eq zero_le_one).mp hc with h1 | h1
    · left; rw [hexp, h1, one_smul]
    · right; rw [hexp, h1, neg_one_smul]
  have hT_eq_Ioo : ∀ t ∈ Ioo a b, realUnitTangent a b ψ t = T₀ := by
    let f : ℝ → ℝ := fun t ↦ ⟪T₀, realUnitTangent a b ψ t⟫_ℝ
    have hf_cont : ContinuousOn f (Ioo a b) :=
      (continuousOn_const.inner hT_cont).mono Ioo_subset_Icc_self
    have hconn : IsPreconnected (f '' Ioo a b) :=
      isPreconnected_Ioo.image f hf_cont
    have hsub : f '' Ioo a b ⊆ ({1, -1} : Set ℝ) := by
      rintro _ ⟨t, ht, rfl⟩
      rcases hT_pm t ht with h | h
      · left; dsimp only [f]; rw [h, real_inner_self_eq_norm_sq, hT₀, one_pow]
      · right; refine mem_singleton_iff.mpr ?_
        dsimp only [f]; rw [h, inner_neg_right, real_inner_self_eq_norm_sq, hT₀, one_pow]
    intro t ht
    have hft0 : f t₀ = 1 := by
      dsimp only [f]; change ⟪T₀, T₀⟫_ℝ = 1; rw [real_inner_self_eq_norm_sq, hT₀, one_pow]
    have hmem : f t = f t₀ := by
      by_contra hne
      have hdisj : (f '' Ioo a b ∩ Iio 0).Nonempty ∧ (f '' Ioo a b ∩ Ioi 0).Nonempty := by
        rcases hT_pm t ht with h | h
        · exfalso; apply hne; rw [hft0]
          dsimp only [f]; rw [h, real_inner_self_eq_norm_sq, hT₀, one_pow]
        · have hft : f t = -1 := by
            dsimp only [f]; rw [h, inner_neg_right, real_inner_self_eq_norm_sq, hT₀, one_pow]
          exact ⟨⟨f t, mem_image_of_mem f ht, by rw [hft]; norm_num⟩,
            ⟨f t₀, mem_image_of_mem f ht₀, by rw [hft0]; norm_num⟩⟩
      have hnot := hconn (Iio 0) (Ioi 0) isOpen_Iio isOpen_Ioi (fun y hy ↦ by
        rcases hsub hy with rfl | hms
        · exact Or.inr (by norm_num)
        · rw [mem_singleton_iff] at hms; rw [hms]; exact Or.inl (by norm_num)) hdisj.1 hdisj.2
      obtain ⟨y, _, hy1, hy2⟩ := hnot
      linarith [mem_Iio.mp hy1, mem_Ioi.mp hy2]
    have hft : f t = 1 := hmem.trans hft0
    rcases hT_pm t ht with h | h
    · exact h
    · exfalso
      have hft_neg : f t = -1 := by
        dsimp only [f]; rw [h, inner_neg_right, real_inner_self_eq_norm_sq, hT₀, one_pow]
      linarith
  have hT_eq : ∀ t ∈ Icc a b, realUnitTangent a b ψ t = T₀ := fun t ht ↦ by
    have himg : realUnitTangent a b ψ '' closure (Ioo a b) ⊆
        closure (realUnitTangent a b ψ '' Ioo a b) :=
      (by rw [closure_Ioo hab.ne]; exact hT_cont : ContinuousOn (realUnitTangent a b ψ)
        (closure (Ioo a b))).image_closure
    have hsub_s : realUnitTangent a b ψ '' Ioo a b ⊆ ({T₀} : Set (EuclideanSpace ℝ (Fin 2))) := by
      rintro _ ⟨s, hs, rfl⟩; exact hT_eq_Ioo s hs
    have hmem : realUnitTangent a b ψ t ∈ closure ({T₀} : Set (EuclideanSpace ℝ (Fin 2))) :=
      closure_mono hsub_s (himg (mem_image_of_mem _ (by rw [closure_Ioo hab.ne]; exact ht)))
    rwa [closure_singleton, mem_singleton_iff] at hmem
  have hN_eq : ∀ t ∈ Icc a b, realUnitNormal a b ψ t = N₀ := fun t ht ↦ by
    dsimp only [N₀]
    rw [realUnitNormal_def, realUnitNormal_def, hT_eq t ht]
  refine ⟨fun t ht ↦ ?_, N₀, hN₀, hN_eq⟩
  rw [realSignedCurvature_def]
  have hT_deriv : derivWithin (realUnitTangent a b ψ) (Icc a b) t = 0 := by
    have hcon := derivWithin_congr (fun s hs ↦ hT_eq s hs) (hT_eq t ht)
    change derivWithin (realUnitTangent a b ψ) (Icc a b) t =
      derivWithin (Function.const ℝ T₀) (Icc a b) t at hcon
    rw [derivWithin_const] at hcon
    exact hcon
  rw [hT_deriv, inner_zero_left, zero_div]

private theorem continuousOn_dualInner {P : Type*} [TopologicalSpace P]
    {u w : P → DualPlane} {s : Set P} (hu : ContinuousOn u s) (hw : ContinuousOn w s) :
    ContinuousOn (fun p ↦ dualInner (u p) (w p)) s := by
  rw [show (fun p ↦ dualInner (u p) (w p)) = fun p ↦ u p 0 * w p 0 + u p 1 * w p 1 from
    (funext fun p ↦ by rw [dualInner_def, Fin.sum_univ_two])]
  exact ((continuousOn_pi.mp hu 0).mul (continuousOn_pi.mp hw 0)).add
    ((continuousOn_pi.mp hu 1).mul (continuousOn_pi.mp hw 1))

private theorem continuousOn_dualRpow_curve {g : ℝ → DualNumber ℝ} {s : Set ℝ}
    (hg : ContinuousOn g s) (hpos : ∀ t ∈ s, 0 < (g t).fst) (α : ℝ) :
    ContinuousOn (fun t ↦ dualRpow (g t) α) s := by
  rw [show (fun t ↦ dualRpow (g t) α) = fun t ↦ TrivSqZeroExt.inlCLM ℝ ℝ ((g t).fst ^ α) +
      TrivSqZeroExt.inrCLM ℝ ℝ (α * (g t).snd * (g t).fst ^ (α - 1)) from
    (funext fun t ↦ by rw [dualRpow_def]; ext <;> simp [fst_dualNum, snd_dualNum])]
  have hfst := (TrivSqZeroExt.fstCLM ℝ ℝ).continuous.comp_continuousOn hg
  have hsnd := (TrivSqZeroExt.sndCLM ℝ ℝ).continuous.comp_continuousOn hg
  exact ((TrivSqZeroExt.inlCLM ℝ ℝ).continuous.comp_continuousOn
    (hfst.rpow_const fun t ht ↦ Or.inl (hpos t ht).ne')).add
    ((TrivSqZeroExt.inrCLM ℝ ℝ).continuous.comp_continuousOn
      ((continuousOn_const.mul hsnd).mul (hfst.rpow_const fun t ht ↦ Or.inl (hpos t ht).ne')))

/-- **Unconditional splitting theorem**: for $\alpha \neq 0$, an admissible curve
$\gamma = \psi + \varepsilon \phi : [a, b] \to \mathbb{D}^2$ with $\mathrm{Re}(\gamma([a, b]))
\subset \mathbb{R}^2_+(\mathrm{Re}(\mathbf{u}))$ is a dual $\alpha$-catenary in direction
$\mathbf{u}$ if and only if $\psi$ is a real $\alpha$-catenary in direction
$\mathrm{Re}(\mathbf{u})$ and the dual part $\mathcal{E}_1[\psi, \phi]$ is stationary along all
smooth admissible variations of $\gamma$. -/
theorem isDualAlphaCatenaryOn_iff_split_of_ne_zero {u : DualPlane} {α a b : ℝ} (hab : a < b)
    (hα : α ≠ 0) (hu : IsUnitDualVec u) {γ : ℝ → DualPlane} (hγ : IsAdmissibleCurveOn a b γ)
    (hpos : ∀ t ∈ Set.Icc a b, realPart (γ t) ∈ openHalfPlane (realPart u)) :
    IsDualAlphaCatenaryOn u α a b γ ↔
      IsRealAlphaCatenaryOn (realPart u) α a b (fun t ↦ realPart (γ t)) ∧
        ∀ Γ : ℝ → ℝ → DualPlane, IsSmoothAdmissibleVariationOn a b γ Γ →
          HasDerivAt (fun ρ ↦ (dualAlphaEnergy u α a b (Γ ρ)).snd) 0 0 := by
  let ψ := fun s ↦ realPart (γ s)
  constructor
  · intro hcat
    obtain ⟨_, _, hcat_var⟩ := (isDualAlphaCatenaryOn_iff _ _ _ _ _).mp hcat
    refine ⟨?_, fun Γ hΓ ↦ ?_⟩
    · by_cases hnonconst : ∃ t₁ ∈ Ioo a b, ∃ t₂ ∈ Ioo a b,
          ⟪realUnitNormal a b ψ t₁, realUnitTangent a b ψ t₂⟫_ℝ ≠ 0
      · rw [isRealAlphaCatenaryOn_iff]
        refine ⟨hγ.isRealRegularCurveOn_realPart, hpos, fun Ψ hΨ ↦ ?_⟩
        obtain ⟨Γ, hΓ, hΓ_real⟩ :=
          exists_admissible_lift_of_nonconstant_normal hab hγ hnonconst hΨ
        obtain ⟨δ₀, hδ₀, _, hprop₀, hmem₀⟩ := hΓ.exists_mem_openHalfPlane hab hpos
        have hd := hcat_var Γ hΓ
        have hfst := (TrivSqZeroExt.fstCLM ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
        refine hfst.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds (⟨neg_lt_zero.mpr hδ₀, hδ₀⟩ : (0 : ℝ) ∈ Ioo (-δ₀) δ₀)]
          with ρ hρ
        change realAlphaEnergy (realPart u) α a b (Ψ ρ) = (dualAlphaEnergy u α a b (Γ ρ)).fst
        rw [dualAlphaEnergy_eq_dualNum hab (hprop₀ ρ hρ).2.2 (hmem₀ ρ hρ)]
        simp only [fst_dualNum]
        rw [show Ψ ρ = (fun t ↦ realPart (Γ ρ t)) from funext fun t ↦ (hΓ_real ρ t).symm]
      · push Not at hnonconst
        obtain ⟨hκ0, N₀, hN₀_norm, hN_eq⟩ :=
          realCurvature_eq_zero_and_normal_const_of_ortho hab hγ.isRealRegularCurveOn_realPart
            hnonconst
        by_cases hN₀u : ⟪N₀, realPart u⟫_ℝ = 0
        · rw [isRealAlphaCatenaryOn_iff_curvature hab hu.norm_realPart
            hγ.isRealRegularCurveOn_realPart hpos]
          intro t ht
          rw [hκ0 t ht, hN_eq t ht, hN₀u, zero_div, mul_zero]
        · exfalso
          let B : ℝ → ℝ := fun t ↦ (t - a) * (b - t)
          let β : ℝ → ℝ := fun t ↦ (a + b) - 2 * t
          have hB_deriv : ∀ t, HasDerivAt B (β t) t := fun t ↦ by
            have hd := ((hasDerivAt_id t).sub_const a).mul
              ((hasDerivAt_const t b).sub (hasDerivAt_id t))
            exact hd.congr_deriv (by dsimp [β]; ring)
          have hβ_sm : ContDiffOn ℝ ∞ β (Icc a b) :=
            contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)
          have hzero : (∫ t in a..b, β t • realUnitNormal a b ψ t) = 0 := by
            have hcon : (∫ t in a..b, β t • realUnitNormal a b ψ t) =
                ∫ t in a..b, β t • N₀ := intervalIntegral.integral_congr fun t ht ↦ by
              rw [uIcc_of_le hab.le] at ht; rw [hN_eq t ht]
            rw [hcon, intervalIntegral.integral_smul_const]
            have hftc : (∫ t in a..b, β t) = B b - B a :=
              intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hB_deriv t)
                (hβ_sm.continuousOn.intervalIntegrable_of_Icc hab.le)
            rw [hftc]; simp [B]
          obtain ⟨hΓ_adm, hΓ_deriv, _⟩ :=
            isSmoothAdmissibleVariationOn_pureDual_integral hab hγ hβ_sm hzero
          have hd_0 := hcat_var _ hΓ_adm
          have hd_var := hasDerivAt_dualAlphaEnergy_variation (α := α) hab hu hγ hpos hΓ_adm
          have heq_0 := hd_var.unique hd_0
          have hsnd := congrArg TrivSqZeroExt.snd heq_0
          let ζ : ℝ → EuclideanSpace ℝ (Fin 2) :=
            fun t ↦ ∫ r in a..t, β r • realUnitNormal a b ψ r
          have hζ_eq : ∀ t ∈ Icc a b, ζ t = B t • N₀ := fun t ht ↦ by
            have hcon : (∫ r in a..t, β r • realUnitNormal a b ψ r) = ∫ r in a..t, β r • N₀ :=
              intervalIntegral.integral_congr fun r hr ↦ by
                rw [hN_eq r (uIcc_subset_Icc (left_mem_Icc.mpr hab.le) ht hr)]
            dsimp only [ζ]; rw [hcon, intervalIntegral.integral_smul_const]
            have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hB_deriv r)
              ((hβ_sm.continuousOn.intervalIntegrable_of_Icc hab.le).mono_set
                (uIcc_of_le hab.le ▸ uIcc_subset_Icc (left_mem_Icc.mpr hab.le) ht))
            rw [hftc]; simp [B]
          have hN₀_sq : ⟪N₀, N₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hN₀_norm, one_pow]
          have hκ_fst : ∀ t ∈ Icc a b, (dualCurvature a b γ t).fst = 0 := fun t ht ↦ by
            rw [hγ.dualCurvature_eq hab ht, fst_dualNum, hκ0 t ht]
          have h_integrand : ∀ t ∈ Icc a b,
              (TrivSqZeroExt.inl ‖derivWithin ψ (Icc a b) t‖ * dualRpow (dualInner u (γ t)) α *
                (TrivSqZeroExt.inl α * (dualInner (dualUnitNormal a b γ t) u *
                  (dualInner (γ t) u)⁻¹) - dualCurvature a b γ t) *
                dualInner (dualUnitNormal a b γ t)
                  (deriv (fun ρ : ℝ ↦ γ t + ρ • mkDualVec 0 (ζ t)) 0)).snd =
              (‖derivWithin ψ (Icc a b) t‖ * (⟪realPart u, ψ t⟫_ℝ ^ α) *
                (α * ⟪N₀, realPart u⟫_ℝ * (⟪ψ t, realPart u⟫_ℝ)⁻¹)) * B t := by
            intro t ht
            have hd_t : deriv (fun ρ : ℝ ↦ γ t + ρ • mkDualVec 0 (ζ t)) 0 = mkDualVec 0 (ζ t) :=
              hΓ_deriv t ht
            rw [hd_t]
            have hNγ_real : realPart (dualUnitNormal a b γ t) = realUnitNormal a b ψ t := by
              rw [hγ.dualUnitNormal_eq hab ht]; simp [ψ]
            have hsnd_N : dualInner (dualUnitNormal a b γ t) (mkDualVec 0 (ζ t)) =
                TrivSqZeroExt.inr ⟪realUnitNormal a b ψ t, ζ t⟫_ℝ := by
              ext
              · simp [fst_dualInner]
              · simp [snd_dualInner, hNγ_real]
            rw [hsnd_N, DualNumber.snd_mul, TrivSqZeroExt.fst_inr, mul_zero, add_zero,
              TrivSqZeroExt.snd_inr, hN_eq t ht, hζ_eq t ht, real_inner_smul_right,
              hN₀_sq, mul_one]
            congr 1
            simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl, fst_dualRpow, fst_dualInner,
              TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inv, hκ_fst t ht, sub_zero, hNγ_real,
              real_inner_comm (realPart u) (ψ t)]
            dsimp only [ψ]
            rw [hN_eq t ht, real_inner_comm (realPart (γ t)) (realPart u)]; ring
          have hcont_int : ContinuousOn (fun t ↦ TrivSqZeroExt.inl ‖derivWithin ψ (Icc a b) t‖ *
              dualRpow (dualInner u (γ t)) α * (TrivSqZeroExt.inl α *
                (dualInner (dualUnitNormal a b γ t) u * (dualInner (γ t) u)⁻¹) -
                  dualCurvature a b γ t) *
              dualInner (dualUnitNormal a b γ t)
                (deriv (fun ρ : ℝ ↦ γ t + ρ • mkDualVec 0 (ζ t)) 0)) (Icc a b) := by
            have hT_sm := hγ.contDiffOn_dualUnitTangent hab
            have hN_sm := hγ.contDiffOn_dualUnitNormal hab
            have hκ_sm : ContinuousOn (dualCurvature a b γ) (Icc a b) := by
              rw [show dualCurvature a b γ = fun t ↦
                  TrivSqZeroExt.inl ‖derivWithin ψ (Icc a b) t‖⁻¹ *
                    dualInner (derivWithin (dualUnitTangent a b γ) (Icc a b) t)
                      (dualUnitNormal a b γ t) from funext fun t ↦ dualCurvature_def a b γ t]
              have hinv_spd :=
                (hγ.isRealRegularCurveOn_realPart.contDiffOn_norm_derivWithin hab).inv
                  fun t ht ↦ (hγ.isRealRegularCurveOn_realPart.norm_derivWithin_pos ht).ne'
              exact ((TrivSqZeroExt.inlCLM ℝ ℝ).continuous.comp_continuousOn
                hinv_spd.continuousOn).mul (continuousOn_dualInner
                  (hT_sm.derivWithin (uniqueDiffOn_Icc hab) top_add_one_le_infty).continuousOn
                  hN_sm.continuousOn)
            have hpot_sm := continuousOn_dualRpow_curve
              (continuousOn_dualInner continuousOn_const hγ.contDiffOn.continuousOn)
              (fun t ht ↦ by
                rw [fst_dualInner, real_inner_comm]
                exact (mem_openHalfPlane_iff _ _).mp (hpos t ht)) α
            have hinv_sm : ContinuousOn (fun t ↦ (dualInner (γ t) u)⁻¹) (Icc a b) := by
              refine (continuousOn_dualRpow_curve
                (continuousOn_dualInner hγ.contDiffOn.continuousOn continuousOn_const)
                (fun t ht ↦ by
                  rw [fst_dualInner]; exact (mem_openHalfPlane_iff _ _).mp (hpos t ht))
                (-1)).congr fun t ht ↦ ?_
              exact (dualRpow_neg_one
                (by rw [fst_dualInner]; exact (mem_openHalfPlane_iff _ _).mp (hpos t ht))).symm
            have hζ_cont0 : ContinuousOn ζ (Icc a b) := by
              have hc : ContinuousOn (fun t ↦ B t • N₀) (Icc a b) :=
                ((continuous_id.sub continuous_const).mul
                  (continuous_const.sub continuous_id)).continuousOn.smul continuousOn_const
              exact hc.congr fun t ht ↦ hζ_eq t ht
            have hζ_cont : ContinuousOn (fun t ↦ deriv (fun ρ : ℝ ↦ γ t + ρ • mkDualVec 0 (ζ t)) 0)
                (Icc a b) :=
              (dualInrCLM2.continuous.comp_continuousOn hζ_cont0).congr fun t ht ↦ by
                have hd := hΓ_deriv t ht; dsimp only at hd
                dsimp only [ζ, ψ]; exact hd
            exact ((((TrivSqZeroExt.inlCLM ℝ ℝ).continuous.comp_continuousOn
              (hγ.isRealRegularCurveOn_realPart.contDiffOn_norm_derivWithin hab).continuousOn).mul
                hpot_sm).mul ((continuousOn_const.mul ((continuousOn_dualInner hN_sm.continuousOn
                  continuousOn_const).mul hinv_sm)).sub hκ_sm)).mul
              (continuousOn_dualInner hN_sm.continuousOn hζ_cont)
          have hcont_ii : IntervalIntegrable _ volume a b :=
            hcont_int.intervalIntegrable_of_Icc hab.le
          have hsnd_comm := (TrivSqZeroExt.sndCLM ℝ ℝ).intervalIntegral_comp_comm hcont_ii
          dsimp only [ψ, ζ] at hsnd_comm
          have hsnd_int0 : (∫ t in a..b, (TrivSqZeroExt.sndCLM ℝ ℝ)
              (TrivSqZeroExt.inl ‖derivWithin ψ (Icc a b) t‖ * dualRpow (dualInner u (γ t)) α *
                (TrivSqZeroExt.inl α * (dualInner (dualUnitNormal a b γ t) u *
                  (dualInner (γ t) u)⁻¹) - dualCurvature a b γ t) *
                dualInner (dualUnitNormal a b γ t)
                  (deriv (fun ρ : ℝ ↦ γ t + ρ • mkDualVec 0 (ζ t)) 0))) = 0 := by
            dsimp only [ψ, ζ]; exact hsnd_comm.trans hsnd
          replace hsnd := hsnd_int0
          have hsnd_eq : (∫ t in a..b,
              (‖derivWithin ψ (Icc a b) t‖ * (⟪realPart u, ψ t⟫_ℝ ^ α) *
                (α * ⟪N₀, realPart u⟫_ℝ * (⟪ψ t, realPart u⟫_ℝ)⁻¹)) * B t) = 0 := by
            rw [← hsnd]; exact intervalIntegral.integral_congr fun t ht ↦ by
              rw [uIcc_of_le hab.le] at ht; exact (h_integrand t ht).symm
          let F : ℝ → ℝ := fun t ↦ (‖derivWithin ψ (Icc a b) t‖ * (⟪realPart u, ψ t⟫_ℝ ^ α) *
            (α * ⟪N₀, realPart u⟫_ℝ * (⟪ψ t, realPart u⟫_ℝ)⁻¹)) * B t
          have hF_cont : ContinuousOn F (Icc a b) := by
            have h1 := hγ.isRealRegularCurveOn_realPart.contDiffOn_norm_derivWithin hab
            have h2 : ContinuousOn (fun t ↦ ⟪realPart u, ψ t⟫_ℝ ^ α) (Icc a b) :=
              (continuousOn_const.inner
                hγ.isRealRegularCurveOn_realPart.contDiffOn.continuousOn).rpow_const
                  fun t ht ↦ Or.inl (by
                    rw [real_inner_comm]
                    exact ((mem_openHalfPlane_iff _ _).mp (hpos t ht)).ne')
            have h3 : ContinuousOn (fun t ↦ (⟪ψ t, realPart u⟫_ℝ)⁻¹) (Icc a b) :=
              (hγ.isRealRegularCurveOn_realPart.contDiffOn.continuousOn.inner
                continuousOn_const).inv₀ fun t ht ↦ ((mem_openHalfPlane_iff _ _).mp (hpos t ht)).ne'
            have hB_cont : ContinuousOn B (Icc a b) :=
              ((continuous_id.sub continuous_const).mul
                (continuous_const.sub continuous_id)).continuousOn
            exact ((h1.continuousOn.mul h2).mul
              ((continuousOn_const.mul continuousOn_const).mul h3)).mul hB_cont
          let tm := (a + b) / 2
          have htm : tm ∈ Ioo a b := ⟨by dsimp [tm]; linarith, by dsimp [tm]; linarith⟩
          have hB_pos : ∀ t ∈ Icc a b, 0 ≤ B t := fun t ht ↦
            mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
          have hB_tm : 0 < B tm := mul_pos (by dsimp [tm]; linarith) (by dsimp [tm]; linarith)
          have hspd_pos : ∀ t ∈ Icc a b, 0 < ‖derivWithin ψ (Icc a b) t‖ := fun t ht ↦
            hγ.isRealRegularCurveOn_realPart.norm_derivWithin_pos ht
          have hpow_pos : ∀ t ∈ Icc a b, 0 < ⟪realPart u, ψ t⟫_ℝ ^ α := fun t ht ↦
            Real.rpow_pos_of_pos
              (by rw [real_inner_comm]; exact (mem_openHalfPlane_iff _ _).mp (hpos t ht)) α
          have hinv_pos : ∀ t ∈ Icc a b, 0 < (⟪ψ t, realPart u⟫_ℝ)⁻¹ := fun t ht ↦
            inv_pos.mpr ((mem_openHalfPlane_iff _ _).mp (hpos t ht))
          rcases lt_or_gt_of_ne (mul_ne_zero hα hN₀u) with hneg | hpos_c
          · have hF_neg_int : 0 < ∫ t in a..b, (-F t) :=
              intervalIntegral.integral_pos hab hF_cont.neg (fun t ht ↦ by
                have ht' := Ioc_subset_Icc_self ht
                have h1 := (hspd_pos t ht').le; have h2 := (hpow_pos t ht').le
                have h3 := (hinv_pos t ht').le; have h4 := hB_pos t ht'
                dsimp only [F]
                rw [show -(‖derivWithin ψ (Icc a b) t‖ * ⟪realPart u, ψ t⟫_ℝ ^ α *
                    (α * ⟪N₀, realPart u⟫_ℝ * (⟪ψ t, realPart u⟫_ℝ)⁻¹) * B t) =
                  ‖derivWithin ψ (Icc a b) t‖ * ⟪realPart u, ψ t⟫_ℝ ^ α *
                    (-(α * ⟪N₀, realPart u⟫_ℝ) * (⟪ψ t, realPart u⟫_ℝ)⁻¹) * B t by ring]
                exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2)
                  (mul_nonneg (neg_nonneg.mpr hneg.le) h3)) h4)
                ⟨tm, Ioo_subset_Icc_self htm, by
                  have htm' := Ioo_subset_Icc_self htm
                  have h1 := hspd_pos tm htm'; have h2 := hpow_pos tm htm'
                  have h3 := hinv_pos tm htm'
                  dsimp only [F]
                  rw [show -(‖derivWithin ψ (Icc a b) tm‖ * ⟪realPart u, ψ tm⟫_ℝ ^ α *
                      (α * ⟪N₀, realPart u⟫_ℝ * (⟪ψ tm, realPart u⟫_ℝ)⁻¹) * B tm) =
                    ‖derivWithin ψ (Icc a b) tm‖ * ⟪realPart u, ψ tm⟫_ℝ ^ α *
                      (-(α * ⟪N₀, realPart u⟫_ℝ) * (⟪ψ tm, realPart u⟫_ℝ)⁻¹) * B tm by ring]
                  exact mul_pos (mul_pos (mul_pos h1 h2)
                    (mul_pos (neg_pos.mpr hneg) h3)) hB_tm⟩
            rw [intervalIntegral.integral_neg, hsnd_eq, neg_zero] at hF_neg_int
            exact lt_irrefl 0 hF_neg_int
          · have hF_pos_int : 0 < ∫ t in a..b, F t :=
              intervalIntegral.integral_pos hab hF_cont (fun t ht ↦ by
                have ht' := Ioc_subset_Icc_self ht
                have h1 := (hspd_pos t ht').le; have h2 := (hpow_pos t ht').le
                have h3 := (hinv_pos t ht').le; have h4 := hB_pos t ht'
                dsimp only [F]
                exact mul_nonneg (mul_nonneg (mul_nonneg h1 h2) (mul_nonneg hpos_c.le h3)) h4)
                ⟨tm, Ioo_subset_Icc_self htm, by
                  have htm' := Ioo_subset_Icc_self htm
                  have h1 := hspd_pos tm htm'; have h2 := hpow_pos tm htm'
                  have h3 := hinv_pos tm htm'
                  dsimp only [F]
                  exact mul_pos (mul_pos (mul_pos h1 h2) (mul_pos hpos_c h3)) hB_tm⟩
            rw [hsnd_eq] at hF_pos_int; exact lt_irrefl 0 hF_pos_int
    · exact ((TrivSqZeroExt.sndCLM ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (hcat_var Γ hΓ)).congr_deriv
        (by simp)
  · rintro ⟨hreal, hdual⟩
    rw [isDualAlphaCatenaryOn_iff]
    refine ⟨hγ, hpos, fun Γ hΓ ↦ ?_⟩
    obtain ⟨δ₀, hδ₀, _, hprop₀, hmem₀⟩ := hΓ.exists_mem_openHalfPlane hab hpos
    have hfst : HasDerivAt (fun ρ ↦ (dualAlphaEnergy u α a b (Γ ρ)).fst) 0 0 := by
      have hdr := ((isRealAlphaCatenaryOn_iff _ _ _ _ _).mp hreal).2.2
        (fun ρ t ↦ realPart (Γ ρ t)) hΓ.isSmoothRealVariationOn_realPart
      refine hdr.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds (⟨neg_lt_zero.mpr hδ₀, hδ₀⟩ : (0 : ℝ) ∈ Ioo (-δ₀) δ₀)]
        with ρ hρ
      rw [dualAlphaEnergy_eq_dualNum hab (hprop₀ ρ hρ).2.2 (hmem₀ ρ hρ)]
      simp only [fst_dualNum]
    have hsnd := hdual Γ hΓ
    have hcomb := ((TrivSqZeroExt.inlCLM ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hfst).add
      ((TrivSqZeroExt.inrCLM ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hsnd)
    simpa using hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ρ ↦ by
      ext <;> simp)

/-- **Dual $\alpha$-catenary implies real $\alpha$-catenary ($\alpha \neq 0$)**: for
$\alpha \neq 0$, the Euclidean real part of any dual $\alpha$-catenary on $[a, b]$ in direction
$\mathbf{u}$ is a real $\alpha$-catenary on $[a, b]$ in direction $\mathrm{Re}(\mathbf{u})$. -/
theorem IsDualAlphaCatenaryOn.isRealAlphaCatenaryOn {u : DualPlane} {α a b : ℝ} (hab : a < b)
    (hα : α ≠ 0) (hu : IsUnitDualVec u) {γ : ℝ → DualPlane}
    (hcat : IsDualAlphaCatenaryOn u α a b γ) :
    IsRealAlphaCatenaryOn (realPart u) α a b (fun t ↦ realPart (γ t)) := by
  obtain ⟨hγ, hpos, _⟩ := (isDualAlphaCatenaryOn_iff _ _ _ _ _).mp hcat
  exact ((isDualAlphaCatenaryOn_iff_split_of_ne_zero hab hα hu hγ hpos).mp hcat).1

end AdmissibleLifting

end Papers.arxiv_2603_02107
