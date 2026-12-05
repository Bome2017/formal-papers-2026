module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomvelo Karabo Sibisi, Sibusiso Sibisi,
   "Representation-free Densities of Ratios and Powers of Stable Variables", arXiv:2609.22952,
   https://arxiv.org/abs/2609.22952. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22952.MittagLefflerMoments
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Pollard Series, General Product Densities, and the Self-Ratio Law

Formalizes Proposition 3 (`prop:infseries`), Theorem 1 (`thm:gen_rvproduct`), and Corollary 1
(`cor:stableMLproduct`), plus the Feller inner Mittag-Leffler integral and Stieltjes transform of
$h_{\alpha,\alpha}$, from Sections 2-3 of Sibisi and Sibisi (`arXiv:2609.22952`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2609_22952.summable_rpow_mul_gamma_add_one_div_factorial`,
  `Papers.arxiv_2609_22952.fα_eq_tsum_pollard`,
  `Papers.arxiv_2609_22952.fα_eq_im_tsum_pollard`,
  `Papers.arxiv_2609_22952.fα_eq_im_integral_pollard` (`prop:infseries`).
* `Papers.arxiv_2609_22952.productDensity`, `Papers.arxiv_2609_22952.productLaw`,
  `Papers.arxiv_2609_22952.productLaw_eq_withDensity`,
  `Papers.arxiv_2609_22952.laplace_productLaw`,
  `Papers.arxiv_2609_22952.productPowerLaw_eq_withDensity`,
  `Papers.arxiv_2609_22952.indepFun_mul_rpow_eq_productLaw` (`thm:gen_rvproduct`).
* `Papers.arxiv_2609_22952.hασ`, `Papers.arxiv_2609_22952.stableMLProductLaw`,
  `Papers.arxiv_2609_22952.stableMLProductLaw_self_eq_ratio`,
  `Papers.arxiv_2609_22952.hαα_inversion`, `Papers.arxiv_2609_22952.hαα_eq_simple`,
  `Papers.arxiv_2609_22952.hαα_eq_im` (`cor:stableMLproduct`).
* `Papers.arxiv_2609_22952.integral_mlLaw_laplace_inner`,
  `Papers.arxiv_2609_22952.stieltjes_hαα` (Feller inner & Stieltjes transforms).

## Source correspondence

* `Stable_rv_Products_2026.tex`: `prop:infseries` (L428-450),
  `thm:gen_rvproduct` (L458-477), `cor:stableMLproduct` (L486-539),
  `proof:stablePowerDensity` (L398-403), `eq:stableRatio2` (L614-619).
-/

public section
namespace Papers.arxiv_2609_22952
noncomputable section
open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

/-! ### Shared Analytic & Measure Helpers -/

private lemma ae_Ioi_of_Iic_zero {F : Measure ℝ} (hF0 : F (Iic 0) = 0) : ∀ᵐ u ∂F, u ∈ Ioi 0 :=
  ae_iff.mpr <| (show {u : ℝ | ¬ u ∈ Ioi 0} = Iic 0 by ext u; simp) ▸ hF0

private lemma prod_ae_pos {μ ν : Measure ℝ} [SFinite ν] (hμ : μ (Iic 0) = 0)
    (hν : ν (Iic 0) = 0) : ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), 0 < p.1 ∧ 0 < p.2 := by
  have hsub : (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))ᶜ ⊆ Iic 0 ×ˢ univ ∪ univ ×ˢ Iic 0 := fun p hp ↦ by
    simp only [mem_compl_iff, mem_prod, mem_Ioi, not_and, not_lt] at hp
    exact (le_or_gt p.1 0).elim (fun h ↦ Or.inl ⟨h, mem_univ _⟩) fun h ↦ Or.inr ⟨mem_univ _, hp h⟩
  filter_upwards [ae_iff.mpr (measure_mono_null hsub (measure_union_null
    (by rw [Measure.prod_prod, hμ, zero_mul]) (by rw [Measure.prod_prod, hν, mul_zero])))]
    with p hp using by simpa [mem_Ioi] using hp

private lemma integral_eq_setIntegral_Ioi {F : Measure ℝ} (hF0 : F (Iic 0) = 0) (g : ℝ → ℝ) :
    ∫ u, g u ∂F = ∫ u in Ioi 0, g u ∂F :=
  (integral_congr_ae (by filter_upwards [ae_Ioi_of_Iic_zero hF0] with u hu using
    (Set.indicator_of_mem hu g).symm)).trans (integral_indicator measurableSet_Ioi)

private lemma lintegral_Ioi_of_null {F : Measure ℝ} (hF0 : F (Iic 0) = 0) (g : ℝ → ℝ≥0∞) :
    ∫⁻ u, g u ∂F = ∫⁻ u in Ioi 0, g u ∂F := by
  have h := lintegral_add_compl (μ := F) g (measurableSet_Ioi (a := (0 : ℝ)))
  rw [show (Ioi (0 : ℝ))ᶜ = Iic 0 by ext x; simp] at h
  rw [setLIntegral_measure_zero _ _ hF0, add_zero] at h; exact h.symm

private lemma integrableOn_exp_neg_mul_rpow_Ioi {t r : ℝ} (ht : 0 < t) (hr : -1 < r) :
    IntegrableOn (fun v : ℝ ↦ Real.exp (-(t * v)) * v ^ r) (Ioi 0) := by
  have h0 : IntegrableOn (fun w : ℝ ↦ w ^ r * Real.exp (-w)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := r) (by linarith) one_pos
  have h1 : IntegrableOn (fun v : ℝ ↦ (v * t) ^ r * Real.exp (-(v * t))) (Ioi 0) :=
    (integrable_indicator_iff measurableSet_Ioi).mp <| (((integrable_indicator_iff
      measurableSet_Ioi).mpr h0).comp_mul_right' ht.ne').congr (ae_of_all _ fun v ↦ by
        by_cases hv : 0 < v <;> simp [hv, mul_pos_iff_of_pos_right ht])
  refine IntegrableOn.congr_fun (h1.const_mul (t ^ r)⁻¹) (fun v hv ↦ ?_) measurableSet_Ioi
  rw [Real.mul_rpow hv.le ht.le, show -(t * v) = -(v * t) by ring]
  field_simp [(Real.rpow_pos_of_pos ht r).ne']

private lemma withDensity_map_Ioi_eq {f g φ ψ ψ' : ℝ → ℝ} (hf0 : ∀ u ≤ 0, f u = 0)
    (hg0 : ∀ t ≤ 0, g t = 0) (hφ_m : Measurable φ) (hφ_pos : ∀ u > 0, 0 < φ u)
    (hψ_pos : ∀ t > 0, 0 < ψ t) (hψ_l : ∀ t > 0, φ (ψ t) = t) (hψ_r : ∀ u > 0, ψ (φ u) = u)
    (hψ_d : ∀ t > 0, HasDerivAt ψ (ψ' t) t) (heq : ∀ t > 0, |ψ' t| * f (ψ t) = g t) :
    (volume.withDensity (fun u ↦ ENNReal.ofReal (f u))).map φ =
      volume.withDensity (fun t ↦ ENNReal.ofReal (g t)) := by
  have hI : MeasurableSet (Ioi (0 : ℝ)) := measurableSet_Ioi
  have hres : ∀ {h : ℝ → ℝ} {S : Set ℝ}, MeasurableSet S → (∀ u ≤ 0, h u = 0) →
      ∫⁻ u in S, ENNReal.ofReal (h u) = ∫⁻ u in Ioi 0 ∩ S, ENNReal.ofReal (h u) :=
    fun {h S} hS hh0 ↦ by
      have ha := lintegral_add_compl (μ := volume.restrict S) (fun u ↦ ENNReal.ofReal (h u)) hI
      rw [Measure.restrict_restrict hI.compl, (setLIntegral_congr_fun (hI.compl.inter hS)
        (g := fun _ ↦ 0) fun u hu ↦ by rw [hh0 u (not_lt.mp hu.1), ENNReal.ofReal_zero]).trans
        lintegral_zero, add_zero, Measure.restrict_restrict hI] at ha; exact ha.symm
  ext A hA; rw [Measure.map_apply hφ_m hA, withDensity_apply _ (hφ_m hA),
    withDensity_apply _ hA, hres (hφ_m hA) hf0, hres hA hg0]
  have him : ψ '' (Ioi (0 : ℝ) ∩ A) = Ioi 0 ∩ φ ⁻¹' A := Subset.antisymm
    (by rintro _ ⟨t, ⟨ht, htA⟩, rfl⟩
        exact ⟨hψ_pos t ht, by change φ (ψ t) ∈ A; rwa [hψ_l t ht]⟩)
    (fun u hu ↦ ⟨φ u, ⟨hφ_pos u hu.1, hu.2⟩, hψ_r u hu.1⟩)
  rw [← him, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul (hI.inter hA)
    (fun t ht ↦ (hψ_d t ht.1).hasDerivWithinAt) fun a ha b hb hab ↦ by
      rw [← hψ_l a ha.1, hab, hψ_l b hb.1]]
  exact setLIntegral_congr_fun (hI.inter hA) fun t ht ↦ by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), heq t ht.1]

private lemma continuousOn_Ioi_eq_of_ae {f g : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (hg : ContinuousOn g (Ioi 0)) (hae : f =ᵐ[volume] g) {t : ℝ} (ht : 0 < t) : f t = g t := by
  by_contra hne
  have hU : IsOpen {s ∈ Ioi (0 : ℝ) | f s ≠ g s} := isOpen_iff_mem_nhds.mpr fun s hs ↦ by
    filter_upwards [isOpen_Ioi.mem_nhds hs.1, ((hf.continuousAt (isOpen_Ioi.mem_nhds hs.1)).sub
      (hg.continuousAt (isOpen_Ioi.mem_nhds hs.1))).eventually_ne (sub_ne_zero.mpr hs.2)]
      with x h1 h2 using ⟨h1, mt sub_eq_zero.mpr h2⟩
  exact (hU.measure_pos volume ⟨t, ht, hne⟩).ne' (measure_mono_null (fun _ h ↦ h.2) (ae_iff.mp hae))

private lemma cexp_neg_ofReal_mul_I (θ : ℝ) : Complex.exp (-((θ : ℝ) : ℂ) * Complex.I) =
    ((Real.cos θ : ℝ) : ℂ) - ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
  rw [show -((θ : ℝ) : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma cexp_neg_I_pow (θ : ℝ) (k : ℕ) : Complex.exp (-((θ : ℝ) : ℂ) * Complex.I) ^ k =
    Complex.exp (-((θ * (k : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma rpow_neg_mul_nat {t α : ℝ} (ht : 0 < t) (k : ℕ) :
    (t ^ (-α)) ^ k = (t ^ (α * (k : ℝ)))⁻¹ := by
  rw [← Real.rpow_mul_natCast ht.le, ← Real.rpow_neg ht.le]; congr 1; ring

private lemma rpow_two_mul {t α : ℝ} (ht : 0 < t) : t ^ (2 * α) = (t ^ α) ^ 2 := by
  rw [← Real.rpow_mul_natCast ht.le]; congr 1; ring

/-! ### Proposition 3: Pollard Series and Integral Representations -/

/-- Coefficient growth bound for the Pollard series: `∑' k, R ^ k * Γ(α k + 1) / k!` converges
for `0 < α < 1` and `0 ≤ R`. -/
theorem summable_rpow_mul_gamma_add_one_div_factorial {α R : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hR : 0 ≤ R) :
    Summable fun k : ℕ ↦ R ^ k * Real.Gamma (α * (k : ℝ) + 1) / (k.factorial : ℝ) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (Complex.summable_pow_div_norm_Gamma (by simpa using sub_pos.mpr hα1) 1 (by positivity) :
      Summable fun k : ℕ ↦ (2 * R) ^ k / ‖Complex.Gamma (((1 - α : ℝ) : ℂ) * k + 1)‖)
  set u : ℂ := ((α * (k : ℝ) + 1 : ℝ) : ℂ); set v : ℂ := (((1 - α) * (k : ℝ) + 1 : ℝ) : ℂ)
  have hnr : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ y → ‖((x : ℝ) : ℂ) ^ (y : ℂ)‖ ≤ 1 :=
    fun hx0 hx1 hy ↦ by rw [← Complex.ofReal_cpow hx0, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hx0 _)]; exact Real.rpow_le_one hx0 hx1 hy
  have hnorm_le : ‖Complex.betaIntegral u v‖ ≤ 1 := by
    have hs := Complex.betaIntegral_scaled u v (a := 1) one_pos
    simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at hs; rw [← hs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun x hx ↦ ?_).trans
      (by norm_num)
    rw [Set.uIoc_of_le zero_le_one] at hx; rw [norm_mul]
    simpa using mul_le_mul (by rw [show u - 1 = ((α * (k : ℝ) : ℝ) : ℂ) by
        dsimp [u]; push_cast; ring]; exact hnr hx.1.le hx.2 (by positivity))
      (by rw [show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; rfl, show v - 1 =
          (((1 - α) * (k : ℝ) : ℝ) : ℂ) by dsimp [v]; push_cast; ring]
          exact hnr (sub_nonneg.mpr hx.2) (by linarith [hx.1]) (by positivity))
      (norm_nonneg _) zero_le_one
  have hgam_eq : Complex.betaIntegral u v = ((Real.Gamma (α * k + 1) *
      Real.Gamma ((1 - α) * k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div u v (by dsimp [u]; positivity)
        (by dsimp [v]; positivity),
      show u + v = ((k + 1 : ℕ) : ℂ) + 1 by dsimp [u, v]; push_cast; ring,
      Complex.Gamma_nat_eq_factorial]; simp only [u, v, Complex.Gamma_ofReal]; push_cast; ring
  rw [hgam_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    div_le_one (Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))), Nat.factorial_succ] at hnorm_le
  have hG2 : 0 < Real.Gamma ((1 - α) * (k : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hG1 : Real.Gamma (α * (k : ℝ) + 1) / (k.factorial : ℝ) ≤
      ((k : ℝ) + 1) / Real.Gamma ((1 - α) * (k : ℝ) + 1) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)) hG2]
    push_cast at hnorm_le; nlinarith
  rw [show ‖Complex.Gamma (((1 - α : ℝ) : ℂ) * k + 1)‖ = Real.Gamma ((1 - α) * (k : ℝ) + 1) by
      rw [show (((1 - α : ℝ) : ℂ) * k + 1) = (((1 - α) * (k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hG2.le],
    mul_pow, mul_comm ((2 : ℝ) ^ k), mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hG1.trans (div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.succ_le_of_lt k.lt_two_pow_self) hG2.le)) (pow_nonneg hR k)

/-- Pollard's infinite series representation for $f_\alpha(t \mid z)$ (`0 < α < 1`, `0 < z`,
`0 < t`). -/
theorem fα_eq_tsum_pollard {α z t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (ht : 0 < t) :
    fα α z t = -(1 / Real.pi) * ∑' k : ℕ, (-z) ^ (k + 1) / ((k + 1).factorial : ℝ) *
      Real.sin (Real.pi * α * ((k : ℝ) + 1)) * Real.Gamma (α * ((k : ℝ) + 1) + 1) /
        t ^ (α * ((k : ℝ) + 1) + 1) := by
  rw [fα_eq_rpow_mul_mWright hα0 hα1 hz ht, Real.mWright_def, mul_left_comm,
    show -(1 / Real.pi) = Real.pi⁻¹ * (-1 : ℝ) by ring, mul_assoc Real.pi⁻¹ (-1 : ℝ)]
  congr 1; rw [← tsum_mul_left, ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
  have htp : t ^ (α * ((k : ℝ) + 1) + 1) = t ^ (α * (k : ℝ)) * t ^ α * t := by
    rw [show α * ((k : ℝ) + 1) + 1 = α * (k : ℝ) + α + 1 by ring,
      Real.rpow_add ht, Real.rpow_add ht, Real.rpow_one]
  rw [Real.Gamma_add_one (by positivity : α * ((k : ℝ) + 1) ≠ 0), Nat.factorial_succ]; push_cast
  rw [show -(z * t ^ (-α)) = (-z) * t ^ (-α) by ring, mul_pow, Real.rpow_neg ht.le,
    rpow_neg_mul_nat ht k, htp, Real.rpow_add ht, Real.rpow_one, pow_succ']
  field_simp [(by positivity : ((k : ℝ) + 1) ≠ 0), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k),
    (Real.rpow_pos_of_pos ht _).ne']

private lemma cexp_neg_mul_cpow_eq_ofReal {t α : ℝ} {k : ℕ} {v : ℝ} (hv : 0 < v) :
    Complex.exp (-((t : ℂ) * (v : ℂ))) * ((v : ℝ) : ℂ) ^ ((α : ℂ) * (k : ℂ)) =
      ((Real.exp (-(t * v)) * v ^ (α * (k : ℝ)) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, show ((α : ℂ) * k) =
    ((α * k : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hv.le, ← Complex.ofReal_mul]

private lemma integral_exp_neg_mul_rpow_nat {t α : ℝ} (ht : 0 < t) (hα : 0 < α) (k : ℕ) :
    ∫ v in Ioi (0 : ℝ), Real.exp (-(t * v)) * v ^ (α * (k : ℝ)) =
      Real.Gamma (α * (k : ℝ) + 1) / t ^ (α * (k : ℝ) + 1) := by
  have hint := Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity : 0 < α * (k : ℝ) + 1) ht
  simp only [add_sub_cancel_right] at hint
  rw [setIntegral_congr_fun measurableSet_Ioi (fun v _ ↦ mul_comm (Real.exp _) _), hint,
    one_div, Real.inv_rpow ht.le]; ring

private lemma norm_pollard_coeff {α z : ℝ} (hz : 0 < z) (k : ℕ) :
    ‖(-z : ℂ) ^ k / (k.factorial : ℂ) * Complex.exp (-((Real.pi * α * (k : ℝ) : ℝ) : ℂ) *
      Complex.I)‖ = z ^ k / (k.factorial : ℝ) := by
  rw [norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_real, Real.norm_of_nonneg hz.le,
    Complex.norm_natCast, show -((Real.pi * α * (k : ℝ) : ℝ) : ℂ) * Complex.I =
      ((-(Real.pi * α * (k : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma rpow_term_eq {α z t : ℝ} (ht : 0 < t) (k : ℕ) :
    (z ^ k / (k.factorial : ℝ)) * (Real.Gamma (α * (k : ℝ) + 1) / t ^ (α * (k : ℝ) + 1)) =
      t⁻¹ * ((z * t ^ (-α)) ^ k * Real.Gamma (α * (k : ℝ) + 1) / (k.factorial : ℝ)) := by
  rw [Real.rpow_add ht, Real.rpow_one, mul_pow, rpow_neg_mul_nat ht k]
  field_simp [ht.ne', (Real.rpow_pos_of_pos ht _).ne']

/-- Complex series form of Pollard's representation. -/
theorem fα_eq_im_tsum_pollard {α z t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (ht : 0 < t) :
    fα α z t = (1 / Real.pi) * (∑' k : ℕ, ((-z : ℂ) ^ k / (k.factorial : ℂ) *
      Complex.exp (-((Real.pi * α * (k : ℝ) : ℝ) : ℂ) * Complex.I) *
      ∫ v in Ioi (0 : ℝ), Complex.exp (-((t : ℂ) * (v : ℂ))) *
        ((v : ℝ) : ℂ) ^ ((α : ℂ) * (k : ℂ)))).im := by
  let term : ℕ → ℂ := fun k ↦ (-z : ℂ) ^ k / (k.factorial : ℂ) *
    Complex.exp (-((Real.pi * α * (k : ℝ) : ℝ) : ℂ) * Complex.I) *
    ∫ v in Ioi (0 : ℝ), Complex.exp (-((t : ℂ) * (v : ℂ))) * ((v : ℝ) : ℂ) ^ ((α : ℂ) * (k : ℂ))
  have hint_c : ∀ k : ℕ, ∫ v in Ioi (0 : ℝ), Complex.exp (-((t : ℂ) * (v : ℂ))) *
      ((v : ℝ) : ℂ) ^ ((α : ℂ) * (k : ℂ)) =
      ((Real.Gamma (α * (k : ℝ) + 1) / t ^ (α * (k : ℝ) + 1) : ℝ) : ℂ) := fun k ↦ by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun v hv ↦ cexp_neg_mul_cpow_eq_ofReal hv),
      integral_complex_ofReal, integral_exp_neg_mul_rpow_nat ht hα0 k]
  have hsum : Summable term := Summable.of_norm_bounded
    ((summable_rpow_mul_gamma_add_one_div_factorial hα0 hα1
      (show 0 ≤ z * t ^ (-α) by positivity)).mul_left t⁻¹) fun k ↦ le_of_eq <| by
        dsimp [term]; rw [hint_c k, norm_mul, norm_pollard_coeff hz k, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), rpow_term_eq ht k]
  have him_eval : ∀ k : ℕ, (term k).im = -((-z) ^ k / (k.factorial : ℝ) *
      Real.sin (Real.pi * α * (k : ℝ)) * Real.Gamma (α * (k : ℝ) + 1) /
      t ^ (α * (k : ℝ) + 1)) := fun k ↦ by
    dsimp [term]; rw [hint_c k, cexp_neg_ofReal_mul_I, show (-z : ℂ) ^ k / (k.factorial : ℂ) =
      (((-z) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) by push_cast; rfl]
    simp only [Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, Complex.I_re, mul_zero, add_zero, zero_mul, mul_one]; ring
  have hreal_sum := (Complex.imCLM.summable hsum).neg.congr fun k ↦ by
    simp only [Complex.imCLM_apply]; rw [him_eval k, neg_neg]
  change fα α z t = (1 / Real.pi) * (∑' k : ℕ, term k).im
  rw [Complex.im_tsum hsum]; simp_rw [him_eval]
  rw [tsum_neg, hreal_sum.tsum_eq_zero_add,
    show (-z) ^ 0 / (Nat.factorial 0 : ℝ) * Real.sin (Real.pi * α * (0 : ℕ)) *
      Real.Gamma (α * (0 : ℕ) + 1) / t ^ (α * (0 : ℕ) + 1) = 0 by simp,
    zero_add, fα_eq_tsum_pollard hα0 hα1 hz ht]; push_cast; ring

/-- Stieltjes-inverse contour integral representation of $f_\alpha(t \mid z)$. -/
theorem fα_eq_im_integral_pollard {α z t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    (ht : 0 < t) :
    fα α z t = (1 / Real.pi) * (∫ v in Ioi (0 : ℝ), Complex.exp (-((t : ℂ) * (v : ℂ))) *
      Complex.exp (-((z : ℂ) * (Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) *
        ((v : ℝ) : ℂ) ^ (α : ℂ))))).im := by
  let c : ℕ → ℂ := fun k ↦ (-z : ℂ) ^ k / (k.factorial : ℂ) *
    Complex.exp (-((Real.pi * α * (k : ℝ) : ℝ) : ℂ) * Complex.I)
  let F : ℕ → ℝ → ℂ := fun k v ↦
    c k * (Complex.exp (-((t : ℂ) * (v : ℂ))) * ((v : ℝ) : ℂ) ^ ((α : ℂ) * (k : ℂ)))
  have h_eq : EqOn (fun v : ℝ ↦ Complex.exp (-((t : ℂ) * (v : ℂ))) *
      Complex.exp (-((z : ℂ) * (Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) *
        ((v : ℝ) : ℂ) ^ (α : ℂ))))) (fun v : ℝ ↦ ∑' k : ℕ, F k v) (Ioi 0) := fun v hv ↦ by
    dsimp only; set ζ : ℂ := Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) *
      ((v : ℝ) : ℂ) ^ (α : ℂ)
    rw [show Complex.exp (-((z : ℂ) * ζ)) = ∑' k : ℕ, (k.factorial : ℂ)⁻¹ * (-((z : ℂ) * ζ)) ^ k
      by rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
         simp only [smul_eq_mul], ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_; dsimp [F, c]
    have hcpow : (((v : ℝ) : ℂ) ^ (α : ℂ)) ^ k = ((v : ℝ) : ℂ) ^ ((α : ℂ) * (k : ℂ)) := by
      rw [← Complex.ofReal_cpow hv.out.le, ← Complex.ofReal_pow, ← Real.rpow_mul_natCast hv.out.le,
        show ((α : ℂ) * k) = ((α * k : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cpow hv.out.le]
    rw [show -((z : ℂ) * ζ) = (-z : ℂ) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) *
        ((v : ℝ) : ℂ) ^ (α : ℂ) by dsimp [ζ]; ring,
      mul_pow, mul_pow, cexp_neg_I_pow, hcpow, inv_eq_one_div]; ring
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioi 0) := fun k ↦
    ((integrableOn_exp_neg_mul_rpow_Ioi ht
      (by linarith [mul_nonneg hα0.le (Nat.cast_nonneg (α := ℝ) k)] :
        (-1 : ℝ) < α * (k : ℝ))).ofReal.const_mul (c k)).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ by
        dsimp [F]; rw [cexp_neg_mul_cpow_eq_ofReal hv])
  have hF_norm_sum : Summable fun k : ℕ ↦ ∫ v in Ioi (0 : ℝ), ‖F k v‖ :=
    ((summable_rpow_mul_gamma_add_one_div_factorial hα0 hα1
      (show 0 ≤ z * t ^ (-α) by positivity)).mul_left t⁻¹).congr fun k ↦ by
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun v : ℝ ↦
          (z ^ k / (k.factorial : ℝ)) * (Real.exp (-(t * v)) * v ^ (α * (k : ℝ))))
          (fun v hv ↦ by dsimp only [F, c]; rw [norm_mul, norm_pollard_coeff hz k,
            cexp_neg_mul_cpow_eq_ofReal hv, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg
              (Real.exp_pos _).le (Real.rpow_nonneg hv.out.le _))]),
        integral_const_mul, integral_exp_neg_mul_rpow_nat ht hα0 k, rpow_term_eq ht k]
  rw [setIntegral_congr_fun measurableSet_Ioi h_eq,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum,
    fα_eq_im_tsum_pollard hα0 hα1 hz ht]
  congr 2; exact tsum_congr fun k ↦ by dsimp [F, c]; rw [integral_const_mul]

/-! ### Theorem 1: General Stable Product Law and Density -/

/-- Representation-free density $h_\alpha(t \mid z, F) =
\int_0^\infty f_\alpha(t \mid z u)\, dF(u)$ of $S_{\alpha;z} U^{1/\alpha}$. -/
def productDensity (α z : ℝ) (F : Measure ℝ) (t : ℝ) : ℝ := ∫ u in Ioi 0, fα α (z * u) t ∂F
/-- Definitional unfolding of `productDensity`. -/
lemma productDensity_def (α z : ℝ) (F : Measure ℝ) (t : ℝ) :
    productDensity α z F t = ∫ u in Ioi 0, fα α (z * u) t ∂F := by rfl
/-- Evaluation lemma for `productDensity`. -/
@[simp] lemma productDensity_apply (α z : ℝ) (F : Measure ℝ) (t : ℝ) :
    productDensity α z F t = ∫ u in Ioi 0, fα α (z * u) t ∂F := by rfl

/-- Law of $S_{\alpha;z} U^{1/\alpha}$ for $S_{\alpha;z} \sim$ `stableLaw α z` and
independent $U \sim F$. -/
def productLaw (α z : ℝ) (F : Measure ℝ) : Measure ℝ :=
  ((stableLaw α z).prod F).map (fun p : ℝ × ℝ ↦ p.1 * p.2 ^ (1 / α))
/-- Definitional unfolding of `productLaw`. -/
lemma productLaw_def (α z : ℝ) (F : Measure ℝ) :
    productLaw α z F = ((stableLaw α z).prod F).map (fun p ↦ p.1 * p.2 ^ (1 / α)) := by rfl
/-- Evaluation lemma for `productLaw`. -/
@[simp] lemma productLaw_apply (α z : ℝ) (F : Measure ℝ) :
    productLaw α z F = ((stableLaw α z).prod F).map (fun p ↦ p.1 * p.2 ^ (1 / α)) := by rfl

/-- Uniform upper bound for `(u, t) ↦ fα α (z * u) t` on `(0, ∞) × [a, b]` for `0 < a`. -/
lemma exists_bound_fα_Icc {α z a b : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (ha : 0 < a) :
    ∃ C : ℝ, ∀ u > 0, ∀ t ∈ Icc a b, fα α (z * u) t ≤ C := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (Real.continuous_mWright hα0 hα1).continuousOn
  have hcos : 0 < Real.cos (Real.pi * α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  set C1 := α * a⁻¹ * max M 0
  set C2 := Real.Gamma α⁻¹ / (Real.pi * α * (a ^ α * Real.cos (Real.pi * α / 2)) ^ (1 / α))
  refine ⟨max C1 C2, fun u hu t ht ↦ ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le ha ht.1; have hzu : 0 < z * u := mul_pos hz hu
  set w : ℝ := z * u * t ^ (-α); have hw : 0 < w := mul_pos hzu (Real.rpow_pos_of_pos ht0 _)
  by_cases hle : w ≤ 1
  · refine le_trans ?_ (le_max_left C1 C2); rw [fα_eq_rpow_mul_mWright hα0 hα1 hzu ht0]
    exact mul_le_mul (by
        rw [show -(α + 1) = -α + (-1) by ring, Real.rpow_add ht0, Real.rpow_neg_one,
          show α * (z * u) * (t ^ (-α) * t⁻¹) = α * (w * t⁻¹) by dsimp [w]; ring]
        exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (inv_nonneg.mpr ht0.le) hle).trans
          (inv_anti₀ ha ht.1)) hα0.le)
      ((by simpa [Real.norm_of_nonneg (Real.mWright_nonneg hα0 hα1 hw.le)]
          using hM w ⟨hw.le, hle⟩ : Real.mWright α w ≤ M).trans (le_max_left M 0))
      (Real.mWright_nonneg hα0 hα1 hw.le) (by positivity)
  · have hle_a : a ^ α ≤ z * u := (Real.rpow_le_rpow ha.le ht.1 hα0.le).trans <| by
      have h1w : 1 ≤ z * u * t ^ (-α) := le_of_not_ge hle; rw [Real.rpow_neg ht0.le] at h1w
      simpa using (le_mul_inv_iff₀ (Real.rpow_pos_of_pos ht0 α)).mp h1w
    have hscale : (a ^ α * Real.cos (Real.pi * α / 2)) ^ (1 / α) ≤
        (ProbabilityTheory.stableSubScale (2 * α) (z * u) : ℝ) := by
      rw [ProbabilityTheory.stableSubScale_of_pos (by linarith) (by linarith) hzu,
        show (2 * α) / 2 = α by ring, show 2 / (2 * α) = 1 / α by field_simp [hα0.ne']]
      exact Real.rpow_le_rpow (by positivity) (by gcongr) (by positivity)
    have hsub := ProbabilityTheory.stableSubDensity_le (α := 2 * α) (t := z * u)
      (by linarith) (by linarith) hzu t
    rw [← fα_apply, show (2 * α) / 2 = α by ring] at hsub
    have hden_pos : 0 < Real.pi * α * (a ^ α * Real.cos (Real.pi * α / 2)) ^ (1 / α) := by
      positivity
    have hΓ_nn : 0 ≤ Real.Gamma α⁻¹ := (Real.Gamma_pos_of_pos (inv_pos.mpr hα0)).le
    exact hsub.trans (le_trans (by dsimp [C2]; gcongr) (le_max_right C1 C2))

/-- Nonnegativity of `productDensity`. -/
lemma productDensity_nonneg (α z : ℝ) (F : Measure ℝ) (t : ℝ) :
    0 ≤ productDensity α z F t := integral_nonneg fun _ ↦ fα_nonneg α _ t

private lemma productDensity_of_nonpos {α z t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : t ≤ 0)
    (F : Measure ℝ) : productDensity α z F t = 0 := by
  rw [productDensity_apply]; exact (setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0)
    fun _ _ ↦ fα_of_nonpos hα0 hα1 ht).trans (by simp)

/-- Measurability of `t ↦ productDensity α z F t`. -/
@[fun_prop] lemma measurable_productDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z : ℝ)
    (F : Measure ℝ) [SFinite F] : Measurable (productDensity α z F) :=
  ((show StronglyMeasurable (Function.uncurry fun t u : ℝ ↦ fα α (z * u) t) by
    rw [show (Function.uncurry fun t u : ℝ ↦ fα α (z * u) t) = Function.uncurry (fα α) ∘
      fun p : ℝ × ℝ ↦ (z * p.2, p.1) by ext ⟨t, u⟩; rfl]
    exact ((measurable_uncurry_fα hα0 hα1).comp ((measurable_const.mul measurable_snd).prodMk
      measurable_fst)).stronglyMeasurable).integral_prod_right
    (ν := F.restrict (Ioi 0))).measurable

/-- Continuity of `t ↦ productDensity α z F t` on `(0, ∞)` when `F` is a finite measure. -/
lemma continuousOn_productDensity {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    (F : Measure ℝ) [IsFiniteMeasure F] : ContinuousOn (productDensity α z F) (Ioi 0) := by
  intro t0 ht0; have ht0_pos : 0 < t0 := ht0
  obtain ⟨C, hC⟩ := exists_bound_fα_Icc hα0 hα1 hz (half_pos ht0_pos) (b := t0 + 1)
  have hIcc : ContinuousOn (productDensity α z F) (Icc (t0 / 2) (t0 + 1)) :=
    MeasureTheory.continuousOn_of_dominated (μ := F.restrict (Ioi 0)) (bound := fun _ ↦ C)
      (fun t _ ↦ ((measurable_uncurry_fα hα0 hα1).comp
        ((measurable_const.mul measurable_id).prodMk measurable_const)).aestronglyMeasurable)
      (fun t ht ↦ ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
        rw [Real.norm_of_nonneg (fα_nonneg α (z * u) t)]; exact hC u hu t ht)
      (integrable_const C) (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦
        (continuous_fα α (z * u)).continuousOn)
  exact (hIcc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))).continuousWithinAt

private lemma stableLaw_map_mul {α z c : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    (hc : 0 < c) : (stableLaw α z).map (fun s ↦ s * c) = stableLaw α (z * c ^ α) := by
  have hz1 := ProbabilityTheory.stableSubMeasure_map_scale (α := 2 * α) (t := z)
    (by linarith) (by linarith) hz
  have hz2 := ProbabilityTheory.stableSubMeasure_map_scale (α := 2 * α) (t := z * c ^ α)
    (by linarith) (by linarith) (mul_pos hz (Real.rpow_pos_of_pos hc α))
  rw [show (2 : ℝ) / (2 * α) = 1 / α by field_simp [hα0.ne']] at hz1 hz2
  simp_rw [stableLaw_apply]; rw [← hz1, ← hz2, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1; ext s; dsimp only [Function.comp_apply]
  rw [Real.mul_rpow hz.le (Real.rpow_nonneg hc.le α), ← Real.rpow_mul hc.le,
    mul_one_div_cancel hα0.ne', Real.rpow_one]; ring

private lemma lintegral_fα_eq_ofReal_productDensity {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (F : Measure ℝ) [IsFiniteMeasure F] (t : ℝ) :
    ∫⁻ u in Ioi 0, ENNReal.ofReal (fα α (z * u) t) ∂F =
      ENNReal.ofReal (productDensity α z F t) := by
  rw [productDensity_apply]; by_cases ht : 0 < t
  · obtain ⟨C, hC⟩ := exists_bound_fα_Icc hα0 hα1 hz ht (b := t)
    have hint : IntegrableOn (fun u : ℝ ↦ fα α (z * u) t) (Ioi 0) F :=
      (integrable_const C).mono' ((measurable_uncurry_fα hα0 hα1).comp
        ((measurable_const.mul measurable_id).prodMk measurable_const)).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
          rw [Real.norm_of_nonneg (fα_nonneg α (z * u) t)]; exact hC u hu t ⟨le_rfl, le_rfl⟩)
    exact (ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioi
      fun u _ ↦ fα_nonneg α (z * u) t)).symm
  · simp_rw [fα_of_nonpos hα0 hα1 (not_lt.mp ht), ENNReal.ofReal_zero, lintegral_zero,
      integral_zero]; simp

/-- Density representation of `productLaw α z F`. -/
theorem productLaw_eq_withDensity {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    (F : Measure ℝ) [IsFiniteMeasure F] (hF0 : F (Iic 0) = 0) :
    productLaw α z F = volume.withDensity (fun t ↦ ENNReal.ofReal (productDensity α z F t)) := by
  let _ := isProbabilityMeasure_stableLaw hα0 hα1 z; ext A hA
  have hφ : Measurable (fun p : ℝ × ℝ ↦ p.1 * p.2 ^ (1 / α)) := by fun_prop
  rw [productLaw_apply, Measure.map_apply hφ hA, withDensity_apply _ hA]
  have hprod : ((stableLaw α z).prod F) ((fun p : ℝ × ℝ ↦ p.1 * p.2 ^ (1 / α)) ⁻¹' A) =
      ∫⁻ u in Ioi 0, (stableLaw α z) ((fun s : ℝ ↦ s * u ^ (1 / α)) ⁻¹' A) ∂F := by
    rw [Measure.prod_apply_symm (hφ hA), lintegral_Ioi_of_null hF0]; rfl
  have hcongr : ∫⁻ u in Ioi 0, (stableLaw α z) ((fun s : ℝ ↦ s * u ^ (1 / α)) ⁻¹' A) ∂F =
      ∫⁻ u in Ioi 0, (∫⁻ t in A, ENNReal.ofReal (fα α (z * u) t)) ∂F := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hmap := stableLaw_map_mul hα0 hα1 hz (Real.rpow_pos_of_pos hu (1 / α))
    rw [← Real.rpow_mul hu.out.le, one_div_mul_cancel hα0.ne', Real.rpow_one] at hmap
    rw [← Measure.map_apply (by fun_prop : Measurable fun s : ℝ ↦ s * u ^ (1 / α)) hA, hmap,
      stableLaw_eq_withDensity hα0 hα1 (mul_pos hz hu), withDensity_apply _ hA]
  have hmeas : AEMeasurable (Function.uncurry fun u t : ℝ ↦ ENNReal.ofReal (fα α (z * u) t))
      ((F.restrict (Ioi 0)).prod (volume.restrict A)) := ((measurable_uncurry_fα hα0 hα1).comp
    ((measurable_const.mul measurable_fst).prodMk measurable_snd)).ennreal_ofReal.aemeasurable
  rw [hprod, hcongr, lintegral_lintegral_swap hmeas]
  exact setLIntegral_congr_fun hA fun t _ ↦ lintegral_fα_eq_ofReal_productDensity hα0 hα1 hz F t

/-- `productLaw α z F` is a probability measure when `F` is a probability measure. -/
lemma isProbabilityMeasure_productLaw (α z : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (F : Measure ℝ) [IsProbabilityMeasure F] : IsProbabilityMeasure (productLaw α z F) := by
  let _ := isProbabilityMeasure_stableLaw hα0 hα1 z; rw [productLaw_apply]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- `productLaw α z F` assigns zero mass to `(-∞, 0]`. -/
lemma productLaw_Iic_zero {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    (F : Measure ℝ) [IsFiniteMeasure F] (hF0 : F (Iic 0) = 0) : productLaw α z F (Iic 0) = 0 := by
  rw [productLaw_eq_withDensity hα0 hα1 hz F hF0, withDensity_apply _ measurableSet_Iic]
  exact (setLIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ 0) fun t ht ↦ by
    rw [productDensity_of_nonpos hα0 hα1 ht F, ENNReal.ofReal_zero]).trans lintegral_zero

/-- Expectation against `productLaw α z F` as an integral on `(0, ∞)` against
`productDensity α z F`. -/
lemma integral_productLaw_eq {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    (F : Measure ℝ) [IsFiniteMeasure F] (hF0 : F (Iic 0) = 0) (g : ℝ → ℝ) :
    ∫ t, g t ∂(productLaw α z F) = ∫ t in Ioi 0, g t * productDensity α z F t := by
  rw [productLaw_eq_withDensity hα0 hα1 hz F hF0, integral_withDensity_eq_integral_toReal_smul
      (measurable_productDensity hα0 hα1 z F).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_indicator measurableSet_Ioi]
  congr 1; ext t; by_cases ht : 0 < t
  · rw [Set.indicator_of_mem ht, ENNReal.toReal_ofReal (productDensity_nonneg α z F t),
      smul_eq_mul, mul_comm]
  · rw [Set.indicator_of_notMem ht, productDensity_of_nonpos hα0 hα1 (not_lt.mp ht) F,
      ENNReal.ofReal_zero, ENNReal.toReal_zero, zero_smul]

/-- Total integral of `productDensity α z F` on `(0, ∞)` equals `1`. -/
lemma setIntegral_productDensity_Ioi {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    (F : Measure ℝ) [IsProbabilityMeasure F] (hF0 : F (Iic 0) = 0) :
    ∫ t in Ioi 0, productDensity α z F t = 1 := by
  have h1 := integral_productLaw_eq hα0 hα1 hz F hF0 (fun _ ↦ 1)
  simp only [one_mul, integral_const, smul_eq_mul, mul_one] at h1
  rw [← h1, Measure.real, (isProbabilityMeasure_productLaw α z hα0 hα1 F).measure_univ,
    ENNReal.toReal_one]

/-- Laplace transform of `productLaw α z F`:
$\mathbb{E}[e^{-x S_{\alpha;z} U^{1/\alpha}}] = \mathbb{E}[e^{-z x^\alpha U}]$ for $x \ge 0$. -/
theorem laplace_productLaw {α z x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hx : 0 ≤ x)
    (F : Measure ℝ) [IsProbabilityMeasure F] (hF0 : F (Iic 0) = 0) :
    ∫ t, Real.exp (-(x * t)) ∂(productLaw α z F) = ∫ u, Real.exp (-(z * x ^ α * u)) ∂F := by
  let _ := isProbabilityMeasure_stableLaw hα0 hα1 z
  have hφ : Measurable (fun p : ℝ × ℝ ↦ p.1 * p.2 ^ (1 / α)) := by fun_prop
  rw [productLaw_apply, integral_map hφ.aemeasurable (by fun_prop),
    MeasureTheory.integral_prod_symm _ ((integrable_const (1 : ℝ)).mono' (by fun_prop) (by
      filter_upwards [prod_ae_pos (stableLaw_Iic_zero hα0 hα1 hz) hF0] with p hp
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith [mul_nonneg hp.1.le (Real.rpow_nonneg hp.2.le (1 / α))]))]
  refine integral_congr_ae ?_; filter_upwards [ae_Ioi_of_Iic_zero hF0] with u hu
  rw [show (∫ s, Real.exp (-(x * (s * u ^ (1 / α)))) ∂(stableLaw α z)) =
      ∫ s, Real.exp (-((x * u ^ (1 / α)) * s)) ∂(stableLaw α z) by congr 1; ext s; ring_nf,
    laplace_stableLaw hα0 hα1 hz (mul_nonneg hx (Real.rpow_nonneg hu.out.le _)),
    Real.mul_rpow hx (Real.rpow_nonneg hu.out.le _), ← Real.rpow_mul hu.out.le,
    one_div_mul_cancel hα0.ne', Real.rpow_one, mul_assoc]

/-- Laplace transform of `productDensity α z F` on `(0, ∞)` for `x ≥ 0`. -/
theorem laplace_productDensity {α z x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hx : 0 ≤ x)
    (F : Measure ℝ) [IsProbabilityMeasure F] (hF0 : F (Iic 0) = 0) :
    ∫ t in Ioi 0, Real.exp (-(x * t)) * productDensity α z F t =
      ∫ u in Ioi 0, Real.exp (-(z * x ^ α * u)) ∂F := by
  rw [← integral_productLaw_eq hα0 hα1 hz F hF0, laplace_productLaw hα0 hα1 hz hx F hF0,
    integral_eq_setIntegral_Ioi hF0]

/-- Scaling identity $t \, h_\alpha(t \mid z, F) = h_\alpha(1 \mid z t^{-\alpha}, F)$ for
`t > 0`. -/
theorem mul_productDensity_eq_one {α z t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    (ht : 0 < t) (F : Measure ℝ) :
    t * productDensity α z F t = productDensity α (z * t ^ (-α)) F 1 := by
  rw [productDensity_apply, productDensity_apply, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
    rw [mul_fα_eq_fα_one hα0 hα1 (mul_pos hz hu) ht]; congr 1; ring

/-- Power density of $(S_{\alpha;z} U^{1/\alpha})^{-\beta}$ for `β > 0`. -/
theorem productPowerLaw_eq_withDensity {α z β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (hβ : 0 < β) (F : Measure ℝ) [IsFiniteMeasure F] (hF0 : F (Iic 0) = 0) :
    (productLaw α z F).map (fun t ↦ t ^ (-β)) =
      volume.withDensity (fun t ↦ ENNReal.ofReal
        (if 0 < t then (β * t)⁻¹ * productDensity α (z * t ^ (α / β)) F 1 else 0)) := by
  rw [productLaw_eq_withDensity hα0 hα1 hz F hF0]
  refine withDensity_map_Ioi_eq (fun _ h ↦ productDensity_of_nonpos hα0 hα1 h F)
    (fun t ht ↦ by simp [not_lt.mpr ht]) (measurable_id.pow_const (-β))
    (fun _ hu ↦ Real.rpow_pos_of_pos hu _) (fun _ ht ↦ Real.rpow_pos_of_pos ht _)
    (fun t ht ↦ by rw [← Real.rpow_mul ht.le, show -(1 / β) * -β = 1 by field_simp [hβ.ne'],
      Real.rpow_one])
    (fun u hu ↦ by rw [← Real.rpow_mul hu.le, show -β * -(1 / β) = 1 by field_simp [hβ.ne'],
      Real.rpow_one])
    (fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl ht.ne')) (fun t ht ↦ ?_)
  have hmul := mul_productDensity_eq_one hα0 hα1 hz (Real.rpow_pos_of_pos ht (-(1 / β))) F
  rw [← Real.rpow_mul ht.le, show -(1 / β) * -α = α / β by ring] at hmul
  rw [show |-(1 / β) * t ^ (-(1 / β) - 1)| = (β * t)⁻¹ * t ^ (-(1 / β)) by
      rw [abs_mul, abs_neg, abs_one_div, abs_of_pos hβ, abs_of_pos (Real.rpow_pos_of_pos ht _),
        Real.rpow_sub ht, Real.rpow_one]; field_simp [hβ.ne', ht.ne'],
    mul_assoc, hmul, ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)]

/-- Integral expansion of the power density of $(S_{\alpha;z} U^{1/\alpha})^{-\beta}$
for `β > 0`. -/
lemma productPowerLaw_eq_withDensity_integral {α z β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (hβ : 0 < β) (F : Measure ℝ) [IsFiniteMeasure F] (hF0 : F (Iic 0) = 0) :
    (productLaw α z F).map (fun t ↦ t ^ (-β)) =
      volume.withDensity (fun t ↦ ENNReal.ofReal
        (if 0 < t then (β * t)⁻¹ * ∫ u in Ioi 0, fα α (z * t ^ (α / β) * u) 1 ∂F else 0)) := by
  simpa [productDensity_apply] using productPowerLaw_eq_withDensity hα0 hα1 hz hβ F hF0

/-- Distributional identity for independent $S_{\alpha;z}$ and $U \sim F$: the law of
$S_{\alpha;z} U^{1/\alpha}$ equals `productLaw α z F`. -/
theorem indepFun_mul_rpow_eq_productLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α z : ℝ} {F : Measure ℝ} {S U : Ω → ℝ} (hS : AEMeasurable S P) (hU : AEMeasurable U P)
    (hind : IndepFun S U P) (hS_law : P.map S = stableLaw α z) (hU_law : P.map U = F)
    (hα0 : 0 < α) (hα1 : α < 1) :
    P.map (fun ω ↦ S ω * U ω ^ (1 / α)) = productLaw α z F := by
  have _ := isProbabilityMeasure_stableLaw hα0 hα1 z
  let _ : IsProbabilityMeasure P := ⟨by rw [← Set.preimage_univ (f := S),
    ← Measure.map_apply_of_aemeasurable hS MeasurableSet.univ, hS_law]; exact measure_univ⟩
  have hpair := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hS hU).mp hind
  rw [hS_law, hU_law] at hpair; rw [productLaw_apply, ← hpair,
    AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hS.prodMk hU)]; rfl

/-! ### Corollary 1: Mittag-Leffler Product Law, Self-Ratio, and $h_{\alpha,\alpha}$ -/

/-- Representation-free density $h_{\alpha,\sigma}(t \mid z) =
h_\alpha(t \mid z, \mathrm{ML}(\sigma))$ of $S_{\alpha;z} M_\sigma^{1/\alpha}$. -/
def hασ (α σ z t : ℝ) : ℝ := productDensity α z (mlLaw σ 1) t
/-- Definitional unfolding of `hασ`. -/
lemma hασ_def (α σ z t : ℝ) : hασ α σ z t = productDensity α z (mlLaw σ 1) t := by rfl
/-- Evaluation lemma for `hασ`. -/
@[simp] lemma hασ_apply (α σ z t : ℝ) : hασ α σ z t = productDensity α z (mlLaw σ 1) t := by rfl

/-- Law of $S_{\alpha;z} M_\sigma^{1/\alpha}$ for $0 < \alpha, \sigma < 1$ and $z > 0$. -/
def stableMLProductLaw (α σ z : ℝ) : Measure ℝ := productLaw α z (mlLaw σ 1)
/-- Definitional unfolding of `stableMLProductLaw`. -/
lemma stableMLProductLaw_def (α σ z : ℝ) :
    stableMLProductLaw α σ z = productLaw α z (mlLaw σ 1) := by rfl
/-- Evaluation lemma for `stableMLProductLaw`. -/
@[simp] lemma stableMLProductLaw_apply (α σ z : ℝ) :
    stableMLProductLaw α σ z = productLaw α z (mlLaw σ 1) := by rfl

/-- Nonnegativity of `hασ`. -/
lemma hασ_nonneg (α σ z t : ℝ) : 0 ≤ hασ α σ z t := productDensity_nonneg α z (mlLaw σ 1) t

/-- Measurability of `t ↦ hασ α σ z t`. -/
@[fun_prop] lemma measurable_hασ {α σ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hσ0 : 0 < σ)
    (hσ1 : σ < 1) (z : ℝ) : Measurable (hασ α σ z) := by
  let _ := isProbabilityMeasure_mlLaw hσ0 hσ1 one_pos
  rw [show hασ α σ z = _ from funext (hασ_apply α σ z)]
  exact measurable_productDensity hα0 hα1 z _

/-- Continuity of `t ↦ hασ α σ z t` on `(0, ∞)`. -/
lemma continuousOn_hασ {α σ z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hz : 0 < z) : ContinuousOn (hασ α σ z) (Ioi 0) := by
  let _ := isProbabilityMeasure_mlLaw hσ0 hσ1 one_pos
  rw [show hασ α σ z = _ from funext (hασ_apply α σ z)]
  exact continuousOn_productDensity hα0 hα1 hz _

/-- `stableMLProductLaw α σ z` is a probability measure. -/
lemma isProbabilityMeasure_stableMLProductLaw {α σ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (z : ℝ) : IsProbabilityMeasure (stableMLProductLaw α σ z) :=
  let _ := isProbabilityMeasure_mlLaw hσ0 hσ1 one_pos
  isProbabilityMeasure_productLaw α z hα0 hα1 _

/-- `stableMLProductLaw α σ z` gives zero mass to `(-∞, 0]`. -/
lemma stableMLProductLaw_Iic_zero {α σ z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hz : 0 < z) : stableMLProductLaw α σ z (Iic 0) = 0 :=
  let _ := isProbabilityMeasure_mlLaw hσ0 hσ1 one_pos
  productLaw_Iic_zero hα0 hα1 hz _ (mlLaw_Iic_zero hσ0 hσ1 one_pos)

/-- Lebesgue density representation of `stableMLProductLaw α σ z`. -/
theorem stableMLProductLaw_eq_withDensity {α σ z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hz : 0 < z) :
    stableMLProductLaw α σ z = volume.withDensity (fun t ↦ ENNReal.ofReal (hασ α σ z t)) :=
  let _ := isProbabilityMeasure_mlLaw hσ0 hσ1 one_pos
  productLaw_eq_withDensity hα0 hα1 hz _ (mlLaw_Iic_zero hσ0 hσ1 one_pos)

/-- Expectation against `stableMLProductLaw α σ z` as an integral on `(0, ∞)`. -/
lemma integral_stableMLProductLaw_eq {α σ z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hz : 0 < z) (g : ℝ → ℝ) :
    ∫ t, g t ∂(stableMLProductLaw α σ z) = ∫ t in Ioi 0, g t * hασ α σ z t :=
  let _ := isProbabilityMeasure_mlLaw hσ0 hσ1 one_pos
  integral_productLaw_eq hα0 hα1 hz _ (mlLaw_Iic_zero hσ0 hσ1 one_pos) g

/-- Total integral of `hασ α σ z` on `(0, ∞)` equals `1`. -/
lemma setIntegral_hασ_Ioi {α σ z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hz : 0 < z) : ∫ t in Ioi 0, hασ α σ z t = 1 :=
  let _ := isProbabilityMeasure_mlLaw hσ0 hσ1 one_pos
  setIntegral_productDensity_Ioi hα0 hα1 hz _ (mlLaw_Iic_zero hσ0 hσ1 one_pos)

private lemma hασ_eq_integral_mlDensity {α σ z t : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    hασ α σ z t = ∫ u in Ioi 0, fα α (z * u) t * mlDensity σ 1 u := by
  rw [hασ_apply, productDensity_apply, ← integral_eq_setIntegral_Ioi
    (mlLaw_Iic_zero hσ0 hσ1 one_pos), integral_mlLaw_eq hσ0 hσ1 one_pos]

/-- Laplace transform of `hασ α σ z`: $\int_0^\infty e^{-x t} h_{\alpha,\sigma}(t \mid z)\,dt =
E_\sigma(-z x^\alpha)$ for $x \ge 0$. -/
theorem laplace_hασ {α σ z x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hz : 0 < z) (hx : 0 ≤ x) :
    ∫ t in Ioi 0, Real.exp (-(x * t)) * hασ α σ z t = Real.mittagLefflerOne σ (-z * x ^ α) := by
  let _ := isProbabilityMeasure_mlLaw hσ0 hσ1 one_pos
  rw [← integral_stableMLProductLaw_eq hα0 hα1 hσ0 hσ1 hz, stableMLProductLaw_apply,
    laplace_productLaw hα0 hα1 hz hx _ (mlLaw_Iic_zero hσ0 hσ1 one_pos),
    laplace_mlLaw hσ0 hσ1 one_pos (by positivity)]; congr 1; ring

/-- Laplace transform of `stableMLProductLaw α σ z`. -/
theorem laplace_stableMLProductLaw {α σ z x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hz : 0 < z) (hx : 0 ≤ x) :
    ∫ t, Real.exp (-(x * t)) ∂(stableMLProductLaw α σ z) =
      Real.mittagLefflerOne σ (-z * x ^ α) := by
  rw [integral_stableMLProductLaw_eq hα0 hα1 hσ0 hσ1 hz]; exact laplace_hασ hα0 hα1 hσ0 hσ1 hz hx

/-- Power density of $(S_{\alpha;z} M_\sigma^{1/\alpha})^{-\beta}$ for `β > 0`. -/
theorem stableMLProductPowerLaw_eq_withDensity {α σ z β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hz : 0 < z) (hβ : 0 < β) :
    (stableMLProductLaw α σ z).map (fun t ↦ t ^ (-β)) =
      volume.withDensity (fun t ↦ ENNReal.ofReal
        (if 0 < t then (β * t)⁻¹ * hασ α σ (z * t ^ (α / β)) 1 else 0)) :=
  let _ := isProbabilityMeasure_mlLaw hσ0 hσ1 one_pos
  productPowerLaw_eq_withDensity hα0 hα1 hz hβ _ (mlLaw_Iic_zero hσ0 hσ1 one_pos)

/-- Ratio equivalence for $\sigma = \alpha$: $S_{\alpha;z}/S_\alpha \stackrel{d}{=}
S_{\alpha;z} M_\alpha^{1/\alpha}$. -/
theorem stableMLProductLaw_self_eq_ratio {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    ((stableLaw α z).prod (stableLaw α 1)).map (fun p : ℝ × ℝ ↦ p.1 / p.2) =
      stableMLProductLaw α α z := by
  let _ := isProbabilityMeasure_stableLaw hα0 hα1 z
  let _ := isProbabilityMeasure_stableLaw hα0 hα1 1
  have hm : Measurable (fun u : ℝ ↦ u ^ (-α)) := measurable_id.pow_const (-α)
  rw [stableMLProductLaw_apply, productLaw_apply, mlLaw_apply,
    ← Measure.map_id (μ := stableLaw α z), Measure.map_prod_map _ _ measurable_id hm,
    Measure.map_id, Measure.map_map (by fun_prop) (measurable_id.prodMap hm)]
  refine Measure.map_congr ?_; filter_upwards [prod_ae_pos (stableLaw_Iic_zero hα0 hα1 hz)
    (stableLaw_Iic_zero hα0 hα1 one_pos)] with p hp
  dsimp only [Function.comp_apply, Prod.map, id_eq]
  rw [← Real.rpow_mul hp.2.le, show (-α) * (1 / α) = -1 by field_simp [hα0.ne'],
    Real.rpow_neg_one, div_eq_mul_inv]

/-- Inversion symmetry of `hασ α α z`:
$h_{\alpha,\alpha}(t \mid z) = (z^{2/\alpha}/t^2)\, h_{\alpha,\alpha}(z^{2/\alpha}/t \mid z)$
for $t > 0$. -/
theorem hαα_inversion {α z t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (ht : 0 < t) :
    hασ α α z t = (z ^ (2 / α) / t ^ 2) * hασ α α z (z ^ (2 / α) / t) := by
  let _ := isProbabilityMeasure_stableLaw hα0 hα1 1
  let _ := isProbabilityMeasure_stableLaw hα0 hα1 z
  set c : ℝ := z ^ (1 / α); have hc : 0 < c := Real.rpow_pos_of_pos hz _
  have hc2 : c ^ 2 = z ^ (2 / α) := by
    dsimp [c]; rw [← Real.rpow_mul_natCast hz.le]; congr 1; ring
  have hscale : stableLaw α z = (stableLaw α 1).map (fun s ↦ c * s) := by
    simpa [stableLaw_apply, c, show (2 : ℝ) / (2 * α) = 1 / α by field_simp [hα0.ne']] using
      (ProbabilityTheory.stableSubMeasure_map_scale (α := 2 * α) (t := z)
        (by linarith) (by linarith) hz).symm
  have hinv_law : (stableMLProductLaw α α z).map (fun y ↦ z ^ (2 / α) / y) =
      stableMLProductLaw α α z := by
    rw [← stableMLProductLaw_self_eq_ratio hα0 hα1 hz, hscale,
      ← Measure.map_id (μ := stableLaw α 1),
      Measure.map_prod_map _ _ (by fun_prop : Measurable fun s : ℝ ↦ c * s) measurable_id,
      Measure.map_id, Measure.map_map (by fun_prop)
        ((by fun_prop : Measurable fun s : ℝ ↦ c * s).prodMap measurable_id),
      Measure.map_map (by fun_prop) (by fun_prop)]
    conv_rhs => rw [← Measure.prod_swap (μ := stableLaw α 1) (ν := stableLaw α 1),
      Measure.map_map (by fun_prop) measurable_swap]
    refine Measure.map_congr ?_; filter_upwards [prod_ae_pos
      (stableLaw_Iic_zero hα0 hα1 one_pos) (stableLaw_Iic_zero hα0 hα1 one_pos)] with p hp
    dsimp only [Function.comp_apply, Prod.map, Prod.swap, id_eq]
    rw [← hc2]; field_simp [hc.ne', hp.1.ne', hp.2.ne']
  have hz2 : 0 < z ^ (2 / α) := Real.rpow_pos_of_pos hz _
  let rhs : ℝ → ℝ := fun s ↦ if 0 < s then (z ^ (2 / α) / s ^ 2) * hασ α α z (z ^ (2 / α) / s)
    else 0
  have hwd_inv : (stableMLProductLaw α α z).map (fun y ↦ z ^ (2 / α) / y) =
      volume.withDensity (fun s ↦ ENNReal.ofReal (rhs s)) := by
    rw [stableMLProductLaw_eq_withDensity hα0 hα1 hα0 hα1 hz]
    refine withDensity_map_Ioi_eq
      (fun u hu ↦ by rw [hασ_apply, productDensity_of_nonpos hα0 hα1 hu (mlLaw α 1)])
      (fun s hs ↦ by simp [rhs, not_lt.mpr hs]) (measurable_const.div measurable_id)
      (fun _ hu ↦ div_pos hz2 hu) (fun _ hs ↦ div_pos hz2 hs)
      (fun _ _ ↦ by rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hz2.ne'])
      (fun _ _ ↦ by rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hz2.ne'])
      (ψ' := fun s ↦ z ^ (2 / α) * -(s ^ 2)⁻¹)
      (fun s hs ↦ ((hasDerivAt_inv hs.ne').const_mul (z ^ (2 / α))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ div_eq_mul_inv _ _))
      (fun s hs ↦ by rw [abs_mul, abs_neg, abs_inv, abs_of_pos hz2, abs_of_pos (sq_pos_of_pos hs),
        ← div_eq_mul_inv]; dsimp [rhs]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hs)])
  rw [hinv_law, stableMLProductLaw_eq_withDensity hα0 hα1 hα0 hα1 hz] at hwd_inv
  have hae_real : hασ α α z =ᵐ[volume] rhs := by
    have hm_rhs : Measurable rhs := Measurable.ite measurableSet_Ioi ((measurable_const.div
      (measurable_id.pow_const 2)).mul ((measurable_hασ hα0 hα1 hα0 hα1 z).comp
        (measurable_const.div measurable_id))) measurable_const
    filter_upwards [(withDensity_eq_iff_of_sigmaFinite (measurable_hασ hα0 hα1 hα0 hα1
      z).ennreal_ofReal.aemeasurable hm_rhs.ennreal_ofReal.aemeasurable).mp hwd_inv] with s hs
    refine (ENNReal.ofReal_eq_ofReal_iff (hασ_nonneg α α z s) ?_).mp hs
    dsimp [rhs]; split_ifs with hs0
    · exact mul_nonneg (div_nonneg hz2.le (sq_nonneg s)) (hασ_nonneg α α z _)
    · exact le_rfl
  have hcont_lhs := continuousOn_hασ hα0 hα1 hα0 hα1 hz
  have hcont_rhs : ContinuousOn rhs (Ioi 0) := (ContinuousOn.mul
    (continuousOn_const.div (continuous_pow 2).continuousOn fun _ hs ↦ (sq_pos_of_pos hs).ne')
    (hcont_lhs.comp (continuousOn_const.div continuousOn_id fun _ hs ↦ (mem_Ioi.mp hs).ne')
      fun _ hs ↦ div_pos hz2 hs)).congr fun s hs ↦ by
        have hs0 : 0 < s := hs; dsimp [rhs]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hs0)]
  have heq := continuousOn_Ioi_eq_of_ae hcont_lhs hcont_rhs hae_real ht
  dsimp [rhs] at heq; rwa [ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)] at heq

private lemma integrableOn_pow_mul_mlDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ m * mlDensity α 1 u) (Ioi 0) :=
  (Real.integrableOn_rpow_mul_mWright_Ioi hα0 hα1 (by linarith [Nat.cast_nonneg (α := ℝ) m] :
    (-1 : ℝ) < m)).congr_fun (fun u hu ↦ by dsimp only; rw [mlDensity_eq_mul_mWright hα0 hα1
      one_pos hu, one_mul, one_mul, Real.rpow_natCast]) measurableSet_Ioi

private lemma quad_cos_pos {α z t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    0 < z ^ 2 + 2 * z * t ^ α * Real.cos (Real.pi * α) + t ^ (2 * α) := by
  have hsin : 0 < Real.sin (Real.pi * α) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos hα0) (mul_lt_of_lt_one_right Real.pi_pos hα1)
  have hsq : (z + t ^ α * Real.cos (Real.pi * α)) ^ 2 + (t ^ α * Real.sin (Real.pi * α)) ^ 2 =
      z ^ 2 + 2 * z * t ^ α * Real.cos (Real.pi * α) + t ^ (2 * α) := by
    have := Real.sin_sq_add_cos_sq (Real.pi * α); rw [rpow_two_mul ht]
    nlinarith [sq_nonneg (t ^ α)]
  rw [← hsq]; exact add_pos_of_nonneg_of_pos (sq_nonneg _)
    (sq_pos_of_pos (mul_pos (Real.rpow_pos_of_pos ht α) hsin))

private lemma complex_im_one_div_eq_simple {α z t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (ht : 0 < t) :
    (Real.pi * t)⁻¹ * (1 / (1 + (z : ℂ) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) *
      ((t ^ (-α) : ℝ) : ℂ))).im = (Real.sin (Real.pi * α) / Real.pi) * (z * t ^ (α - 1)) /
        (z ^ 2 + 2 * z * t ^ α * Real.cos (Real.pi * α) + t ^ (2 * α)) := by
  set r : ℝ := z * t ^ (-α); set θ : ℝ := Real.pi * α
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0)
    (mul_lt_of_lt_one_right Real.pi_pos hα1)
  have hsq : (1 + r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 =
      1 + 2 * r * Real.cos θ + r ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ; nlinarith [sq_nonneg r]
  have hnorm_pos : 0 < 1 + 2 * r * Real.cos θ + r ^ 2 := by
    rw [← hsq]; exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_pos (mul_pos (mul_pos hz (Real.rpow_pos_of_pos ht _)) hsin))
  have him_div : (1 / (1 + (z : ℂ) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) *
      ((t ^ (-α) : ℝ) : ℂ))).im = (r * Real.sin θ) / (1 + 2 * r * Real.cos θ + r ^ 2) := by
    rw [show 1 + (z : ℂ) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) *
        ((t ^ (-α) : ℝ) : ℂ) = ((1 + r * Real.cos θ : ℝ) : ℂ) +
        ((-r * Real.sin θ : ℝ) : ℂ) * Complex.I by
      rw [cexp_neg_ofReal_mul_I]; apply Complex.ext <;> simp [r, θ] <;> ring,
      one_div, Complex.inv_im]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]
    rw [show (1 + r * Real.cos θ) * (1 + r * Real.cos θ) + (-r * Real.sin θ) * (-r * Real.sin θ) =
      (1 + r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 by ring, hsq]; ring
  have hr_eq : r = z * (t ^ α)⁻¹ := by dsimp [r]; rw [Real.rpow_neg ht.le]
  have hden1 : z ^ 2 + 2 * z * t ^ α * Real.cos θ + (t ^ α) ^ 2 ≠ 0 := by
    simpa [rpow_two_mul ht, θ] using (quad_cos_pos hα0 hα1 ht (z := z)).ne'
  have hden2 : 1 + 2 * (z * (t ^ α)⁻¹) * Real.cos θ + (z * (t ^ α)⁻¹) ^ 2 ≠ 0 := by
    rw [hr_eq] at hnorm_pos; exact hnorm_pos.ne'
  rw [him_div, hr_eq, rpow_two_mul ht, show t ^ (α - 1) = t ^ α * t⁻¹ by
    rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_neg_one]]
  field_simp [Real.pi_pos.ne', ht.ne', (Real.rpow_pos_of_pos ht α).ne', hden1, hden2]; ring

private lemma hαα_eq_im_of_gt {α z t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (ht_gt : z ^ (1 / α) < t) :
    hασ α α z t = (Real.pi * t)⁻¹ * (1 / (1 + (z : ℂ) *
      Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) * ((t ^ (-α) : ℝ) : ℂ))).im := by
  have ht : 0 < t := lt_trans (Real.rpow_pos_of_pos hz _) ht_gt
  have hlt1 : z * t ^ (-α) < 1 := by
    have h1 := Real.rpow_lt_rpow (Real.rpow_pos_of_pos hz _).le ht_gt hα0
    rw [← Real.rpow_mul hz.le, one_div_mul_cancel hα0.ne', Real.rpow_one] at h1
    rwa [Real.rpow_neg ht.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos ht α)]
  rw [hασ_eq_integral_mlDensity hα0 hα1]
  let coeff : ℕ → ℝ := fun k ↦ -(1 / Real.pi) * (-z) ^ (k + 1) / ((k + 1).factorial : ℝ) *
    Real.sin (Real.pi * α * ((k : ℝ) + 1)) * Real.Gamma (α * ((k : ℝ) + 1) + 1) /
    t ^ (α * ((k : ℝ) + 1) + 1)
  let G : ℕ → ℝ → ℝ := fun k u ↦ coeff k * (u ^ (k + 1) * mlDensity α 1 u)
  have h_eq : EqOn (fun u : ℝ ↦ fα α (z * u) t * mlDensity α 1 u)
      (fun u : ℝ ↦ ∑' k : ℕ, G k u) (Ioi 0) := fun u hu ↦ by
    dsimp only; rw [fα_eq_tsum_pollard hα0 hα1 (mul_pos hz hu) ht, mul_assoc, ← tsum_mul_right,
      ← tsum_mul_left]; refine tsum_congr fun k ↦ ?_; dsimp [G, coeff]
    rw [show -(z * u) = (-z) * u by ring, mul_pow]; ring
  have hG_int : ∀ k : ℕ, IntegrableOn (G k) (Ioi 0) := fun k ↦
    (integrableOn_pow_mul_mlDensity hα0 hα1 (k + 1)).const_mul (coeff k)
  have hmom_eq : ∀ k : ℕ, ∫ u in Ioi 0, u ^ (k + 1) * mlDensity α 1 u =
      ((k + 1).factorial : ℝ) / Real.Gamma (α * ((k : ℝ) + 1) + 1) := fun k ↦ by
    have h := moment_mlLaw hα0 hα1 one_pos (k + 1)
    rw [integral_mlLaw_eq hα0 hα1 one_pos, Real.one_rpow, one_mul] at h; exact_mod_cast h
  have hG_int_eq : ∀ k : ℕ, ∫ u in Ioi 0, G k u = -(1 / Real.pi) * (-z) ^ (k + 1) *
      Real.sin (Real.pi * α * ((k : ℝ) + 1)) / t ^ (α * ((k : ℝ) + 1) + 1) := fun k ↦ by
    dsimp [G, coeff]; rw [integral_const_mul, hmom_eq k]
    field_simp [(Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))).ne',
      (Real.Gamma_pos_of_pos (by positivity : 0 < α * ((k : ℝ) + 1) + 1)).ne',
      Real.pi_pos.ne', (Real.rpow_pos_of_pos ht _).ne']
  have hG_norm_sum : Summable fun k : ℕ ↦ ∫ u in Ioi (0 : ℝ), ‖G k u‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (((summable_geometric_of_lt_one (by positivity) hlt1).comp_injective Nat.succ_injective)
        |>.mul_left (Real.pi * t)⁻¹)
    rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ show ‖G k u‖ = |coeff k| *
      (u ^ (k + 1) * mlDensity α 1 u) by dsimp only [G]; rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (pow_nonneg hu.out.le _) (mlDensity_nonneg hα0 1 u))]),
      integral_const_mul, hmom_eq k]
    have hfac : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
    have hgam : 0 < Real.Gamma (α * ((k : ℝ) + 1) + 1) := Real.Gamma_pos_of_pos (by positivity)
    have htp : 0 < t ^ (α * ((k : ℝ) + 1) + 1) := Real.rpow_pos_of_pos ht _
    rw [show |coeff k| * (((k + 1).factorial : ℝ) / Real.Gamma (α * ((k : ℝ) + 1) + 1)) =
        |Real.sin (Real.pi * α * ((k : ℝ) + 1))| * ((Real.pi * t)⁻¹ * (z * t ^ (-α)) ^ (k + 1))
        by dsimp [coeff]; rw [abs_div, abs_mul, abs_mul, abs_div, abs_mul, abs_neg, abs_one_div,
          abs_of_pos Real.pi_pos, abs_pow, abs_neg, abs_of_pos hz, abs_of_pos hfac,
          abs_of_pos hgam, abs_of_pos htp, Real.rpow_add ht, Real.rpow_one, mul_pow,
          rpow_neg_mul_nat ht (k + 1)]; push_cast; field_simp [hfac.ne', hgam.ne',
          Real.pi_pos.ne', htp.ne', ht.ne', (Real.rpow_pos_of_pos ht _).ne']]
    exact mul_le_of_le_one_left (by positivity) (Real.abs_sin_le_one _)
  rw [setIntegral_congr_fun measurableSet_Ioi h_eq,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_norm_sum]
  simp_rw [hG_int_eq]
  set w : ℂ := -(z : ℂ) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) *
    ((t ^ (-α) : ℝ) : ℂ)
  have hw_norm : ‖w‖ = z * t ^ (-α) := by
    dsimp [w]; rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hz.le,
      show -((Real.pi * α : ℝ) : ℂ) * Complex.I = ((-(Real.pi * α) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_pos_of_pos ht _).le]
  have hw_sum := hasSum_geometric_of_norm_lt_one (by rw [hw_norm]; exact hlt1)
  have him_sum : ∑' k : ℕ, (w ^ (k + 1)).im = (1 / (1 - w)).im := by
    have hsum_all := Complex.im_tsum hw_sum.summable; rw [hw_sum.tsum_eq, ← one_div] at hsum_all
    have him_shift := (Complex.imCLM.summable hw_sum.summable).tsum_eq_zero_add
    simp only [Complex.imCLM_apply, pow_zero, Complex.one_im, zero_add] at him_shift
    exact him_shift.symm.trans hsum_all.symm
  rw [show 1 + (z : ℂ) * Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) *
      ((t ^ (-α) : ℝ) : ℂ) = 1 - w by dsimp [w]; ring, ← him_sum, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hw_eval : (w ^ (k + 1)).im = (-z) ^ (k + 1) * (-Real.sin (Real.pi * α * ((k : ℝ) + 1))) /
      t ^ (α * ((k : ℝ) + 1)) := by
    rw [show w ^ (k + 1) = (((-z) ^ (k + 1) / t ^ (α * ((k : ℝ) + 1)) : ℝ) : ℂ) *
        Complex.exp (-((Real.pi * α * ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I) by
      dsimp [w]; rw [mul_pow, mul_pow, cexp_neg_I_pow, ← Complex.ofReal_pow, rpow_neg_mul_nat ht]
      push_cast; ring, cexp_neg_ofReal_mul_I]
    simp only [Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im, Complex.I_re, mul_zero, add_zero, zero_mul, mul_one]; ring
  rw [hw_eval, Real.rpow_add ht, Real.rpow_one]
  field_simp [Real.pi_pos.ne', ht.ne', (Real.rpow_pos_of_pos ht _).ne']

/-- Closed-form geometric-series evaluation of `hασ α α z t` for all `0 < α < 1`, `0 < z`,
`0 < t`. -/
theorem hαα_eq_simple {α z t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (ht : 0 < t) :
    hασ α α z t = (Real.sin (Real.pi * α) / Real.pi) * (z * t ^ (α - 1)) /
      (z ^ 2 + 2 * z * t ^ α * Real.cos (Real.pi * α) + t ^ (2 * α)) := by
  let g : ℝ → ℝ := fun x ↦ (Real.sin (Real.pi * α) / Real.pi) * (z * x ^ (α - 1)) /
    (z ^ 2 + 2 * z * x ^ α * Real.cos (Real.pi * α) + x ^ (2 * α))
  change hασ α α z t = g t
  have hg_gt : ∀ x : ℝ, z ^ (1 / α) < x → hασ α α z x = g x := fun x hx ↦ by
    rw [hαα_eq_im_of_gt hα0 hα1 hz hx,
      complex_im_one_div_eq_simple hα0 hα1 hz (lt_trans (Real.rpow_pos_of_pos hz _) hx)]
  rcases lt_trichotomy (z ^ (1 / α)) t with hgt | heq | hlt
  · exact hg_gt t hgt
  · have hrp : ∀ p : ℝ, ContinuousOn (fun x : ℝ ↦ x ^ p) (Ioi 0) := fun _ ↦
      ContinuousOn.rpow_const continuousOn_id fun _ hx ↦ Or.inl (ne_of_gt hx)
    have hcont_g : ContinuousOn g (Ioi 0) := ContinuousOn.div
      (continuousOn_const.mul (continuousOn_const.mul (hrp _)))
      ((continuousOn_const.add ((continuousOn_const.mul (hrp _)).mul continuousOn_const)).add
        (hrp _)) fun _ hx ↦ (quad_cos_pos hα0 hα1 hx (z := z)).ne'
    have hcont_r : ContinuousWithinAt g (Ioi (z ^ (1 / α))) t :=
      (hcont_g.continuousAt (isOpen_Ioi.mem_nhds ht)).continuousWithinAt
    let _ : (𝓝[Ioi (z ^ (1 / α))] t).NeBot := by rw [← heq]; exact nhdsWithin_Ioi_neBot le_rfl
    exact tendsto_nhds_unique (((continuousOn_hασ hα0 hα1 hα0 hα1 hz).continuousAt
      (isOpen_Ioi.mem_nhds ht)).continuousWithinAt.tendsto.congr'
      (eventually_nhdsWithin_of_forall fun x hx ↦ hg_gt x hx)) hcont_r
  · set s : ℝ := z ^ (2 / α) / t
    have hz2 : 0 < z ^ (2 / α) := Real.rpow_pos_of_pos hz _
    have hs0 : 0 < s := div_pos hz2 ht
    have hs_gt : z ^ (1 / α) < s := by
      dsimp [s]; rw [show z ^ (2 / α) = z ^ (1 / α) * z ^ (1 / α) by
        rw [← Real.rpow_add hz]; congr 1; ring, lt_div_iff₀ ht, mul_comm]
      exact mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hz _)
    have hden : z ^ 2 + 2 * z * t ^ α * Real.cos (Real.pi * α) + t ^ (2 * α) ≠ 0 :=
      (quad_cos_pos hα0 hα1 ht).ne'
    have hden_s : z ^ 2 + 2 * z * s ^ α * Real.cos (Real.pi * α) + s ^ (2 * α) ≠ 0 :=
      (quad_cos_pos hα0 hα1 hs0).ne'
    rw [hαα_inversion hα0 hα1 hz ht, hg_gt s hs_gt]; dsimp [g]
    have hsa : s ^ α = z ^ 2 / t ^ α := by
      rw [Real.div_rpow hz2.le ht.le, ← Real.rpow_mul hz.le,
        show (2 / α) * α = 2 by field_simp [hα0.ne'], Real.rpow_two]
    rw [rpow_two_mul hs0, hsa] at hden_s; rw [rpow_two_mul ht] at hden
    rw [Real.rpow_sub hs0, Real.rpow_one, Real.rpow_sub ht, Real.rpow_one,
      rpow_two_mul hs0, rpow_two_mul ht, hsa]
    dsimp [s]; have htα : t ^ α ≠ 0 := (Real.rpow_pos_of_pos ht α).ne'
    field_simp [Real.pi_pos.ne', ht.ne', htα, hz2.ne', hz.ne', hden, hden_s]; ring

/-- Complex imaginary-part formula for `hασ α α z t` (`0 < α < 1`, `0 < z`, `0 < t`). -/
theorem hαα_eq_im {α z t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (ht : 0 < t) :
    hασ α α z t = (Real.pi * t)⁻¹ * (1 / (1 + (z : ℂ) *
      Complex.exp (-((Real.pi * α : ℝ) : ℂ) * Complex.I) * ((t ^ (-α) : ℝ) : ℂ))).im := by
  rw [hαα_eq_simple hα0 hα1 hz ht, complex_im_one_div_eq_simple hα0 hα1 hz ht]

/-! ### Feller Inner Transform and Stieltjes Transform of $h_{\alpha,\alpha}$ -/

/-- Feller's inner Mittag-Leffler transform: for `0 < α < 1`, `0 < z`, `0 < s`, `0 ≤ x`,
$\int_0^\infty e^{-s u} E_\alpha(-x u^\alpha / z)\, du = z s^{\alpha - 1} / (x + z s^\alpha)$. -/
theorem integral_mlLaw_laplace_inner {α z s x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (hs : 0 < s) (hx : 0 ≤ x) :
    ∫ u in Ioi 0, Real.exp (-(s * u)) * Real.mittagLefflerOne α (-x * u ^ α / z) =
      z * s ^ (α - 1) / (x + z * s ^ α) := by
  rw [← (feller_double_laplace_eq hα0 hα1 hz hs hx).2]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
    rw [laplace_fα_scale_div_time hα0 hα1 hz hu hx]

/-- Stieltjes transform of `hασ α α z`:
$\int_0^\infty (s + t)^{-1} h_{\alpha,\alpha}(t \mid z)\, dt = s^{\alpha - 1} / (z + s^\alpha)$
for `0 < α < 1`, `0 < z`, `0 < s`. -/
theorem stieltjes_hαα {α z s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hs : 0 < s) :
    ∫ t in Ioi 0, (s + t)⁻¹ * hασ α α z t = s ^ (α - 1) / (z + s ^ α) := by
  let g : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-(x * s)) * Real.exp (-(x * t)) * hασ α α z t
  have hg_meas : Measurable (Function.uncurry g) := by dsimp [Function.uncurry, g]; fun_prop
  have hint_t : IntegrableOn (hασ α α z) (Ioi 0) :=
    ⟨(measurable_hασ hα0 hα1 hα0 hα1 z).aestronglyMeasurable, by
      let _ := isProbabilityMeasure_stableMLProductLaw hα0 hα1 hα0 hα1 z
      rw [HasFiniteIntegral, show (∫⁻ t in Ioi 0, ‖hασ α α z t‖ₑ) =
          (stableMLProductLaw α α z) (Ioi 0) by
        rw [stableMLProductLaw_eq_withDensity hα0 hα1 hα0 hα1 hz, withDensity_apply _
          measurableSet_Ioi]
        exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦
          Real.eNorm_eq_ofReal (hασ_nonneg α α z t)]
      exact measure_lt_top _ _⟩
  have hint_x : ∀ x ∈ Ioi (0 : ℝ),
      IntegrableOn (fun t : ℝ ↦ Real.exp (-(x * t)) * hασ α α z t) (Ioi 0) := fun x hx ↦
    hint_t.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hασ_nonneg α α z t))]
      exact mul_le_of_le_one_left (hασ_nonneg α α z t)
        (Real.exp_le_one_iff.mpr (by nlinarith [hx.out.le, ht.out.le])))
  have hinner : ∀ x ∈ Ioi (0 : ℝ), ∫ t in Ioi 0, g t x =
      Real.exp (-(s * x)) * Real.mittagLefflerOne α (-z * x ^ α) := fun x hx ↦ by
    rw [← laplace_hασ hα0 hα1 hα0 hα1 hz hx.out.le, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [g]; rw [mul_comm x s]; ring
  have hml_bound : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ Real.mittagLefflerOne α (-z * x ^ α) ∧
      Real.mittagLefflerOne α (-z * x ^ α) ≤ 1 := fun x hx ↦ by
    rw [← laplace_hασ hα0 hα1 hα0 hα1 hz hx.out.le]
    exact ⟨integral_nonneg fun t ↦ mul_nonneg (Real.exp_pos _).le (hασ_nonneg α α z t),
      (setIntegral_mono_on (hint_x x hx) hint_t measurableSet_Ioi fun t ht ↦
        mul_le_of_le_one_left (hασ_nonneg α α z t) (Real.exp_le_one_iff.mpr
          (by nlinarith [hx.out.le, ht.out.le]))).trans_eq
        (setIntegral_hασ_Ioi hα0 hα1 hα0 hα1 hz)⟩
  have hint_outer : IntegrableOn
      (fun x : ℝ ↦ Real.exp (-(s * x)) * Real.mittagLefflerOne α (-z * x ^ α)) (Ioi 0) := by
    have hcont : Continuous
        (fun x : ℝ ↦ Real.exp (-(s * x)) * Real.mittagLefflerOne α (-z * x ^ α)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
        ((Real.contDiff_mittagLefflerOne hα0).continuous.comp (continuous_const.mul
          (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le)))
    refine (by simpa using integrableOn_exp_neg_mul_rpow_Ioi hs (by norm_num : (-1 : ℝ) < 0) :
        IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x))) (Ioi 0)).mono' hcont.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hml_bound x hx).1)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (hml_bound x hx).2)
  have hint_prod : Integrable (Function.uncurry g)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
    (MeasureTheory.integrable_prod_iff' hg_meas.aestronglyMeasurable).mpr
      ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact ((hint_x x hx).const_mul (Real.exp (-(x * s)))).congr (ae_of_all _ fun t ↦ by
            dsimp only [Function.uncurry_apply_pair, g]; ring),
       hint_outer.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
         dsimp only; rw [← hinner x hx]
         exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ (Real.norm_of_nonneg (mul_nonneg
           (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (hασ_nonneg α α z t))).symm)⟩
  have hlhs : (∫ t in Ioi 0, ∫ x in Ioi 0, g t x) = ∫ t in Ioi 0, (s + t)⁻¹ * hασ α α z t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      have h0 := Real.integral_rpow_mul_exp_neg_mul_Ioi one_pos (add_pos hs ht)
      simp only [sub_self, Real.rpow_zero, one_mul, one_div, Real.rpow_one, Real.Gamma_one,
        mul_one] at h0
      rw [integral_mul_const, show (∫ x in Ioi 0, Real.exp (-(x * s)) * Real.exp (-(x * t))) =
          (s + t)⁻¹ by
        rw [← h0]; exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
          rw [← Real.exp_add]; congr 1; ring]
  rw [← hlhs, MeasureTheory.integral_integral_swap hint_prod,
    setIntegral_congr_fun measurableSet_Ioi hinner]
  simpa using integral_mlLaw_laplace_inner hα0 hα1 one_pos hs hz.le

end
end Papers.arxiv_2609_22952
