module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pratyay Datta, Aniruddha Deshmukh, Ashisha
   Kumar, "On certain mapping properties of a weighted totally geodesic $k$-plane transform on
   the real hyperbolic space", arXiv:2610.39502, https://arxiv.org/abs/2610.39502v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39502.EndpointLemmas

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Papers.arxiv_2610_39502.BochnerDuality
import Papers.arxiv_2610_39502.Existence
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Endpoint Question 4 Weighted Lorentz–`L^∞` Estimates for Radial Functions (`§6`)

This module formalizes Question 4 (Theorems 6.5–6.6), Example 6.7, the Question 5 predicate
`Endpoint2Bound`, shared endpoint annulus/zone comparison lemmas, and Question 4 Erratum 3
witnesses from Section 6 of Datta, Deshmukh, and Kumar
(`arXiv:2610.39502v1`), under standard Lean axioms (Question 5 Theorems 6.8–6.9 live in
`RadialEndpointLorentz`):

1. **Predicates**: `Endpoint1Bound`, `Endpoint2Bound`.
2. **Question 4 (Theorems 6.5–6.6)**: `endpoint1Necessary`, `one_le_p_of_endpoint1Bound`,
   `one_sub_mu2_le_p_of_endpoint1Bound`, `endpoint1Sufficient_banach`, and `endpoint1Sufficient`.
3. **Example 6.7 & Erratum 3**: `example6_7_fail_of_mul_lt_two`,
   `example6_7_concavity_counterexample`, `erratum3_thm6_6_witness`, and
   `line1091_p_gt_one_sub_mu2_counterexample`.

## Source correspondence & errata

* Section 6 (`\label{EndPointEstimateSection}`, lines 949–1167): Question 4, Theorem 6.5,
  Theorem 6.6, Example 6.7.
* **Erratum 3**: Example 6.7 (line 1160) reverses concavity by claiming
  `(b - a)^{α - 1} ≤ b^{α - 1} - a^{α - 1}` for `0 ≤ α - 1 < 1`, leading Theorem 6.6 to print
  `p(α - 1) ≥ 1` instead of `2 ≤ p * α`; line 1091 also falsely asserts `1 ≤ p` and
  `μ₁ + μ₂ > α - n` force `p > 1 - μ₂`, so we retain `1 - μ₂ ≤ p`.
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open scoped ENNReal Manifold Real

namespace Papers.arxiv_2610_39502

/-! ### 1. Endpoint Boundedness Predicates and Shared Necessity Infrastructure -/

/-- Endpoint `L^{p,1}_{μ₁, μ₂}(ℍ^{m+1}; E) → L^∞_{0, ν}(Ξ_k(ℍ^{m+1}); E)` boundedness on radial
functions. -/
def Endpoint1Bound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ m) (α μ₁ μ₂ p ν : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ {f : HypSpace m → E}, IsRadialHyp f →
      MemWeightedLorentzHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f →
      eLpNorm (fun ξ ↦ xiKWeight 0 ν ξ • weightedKPlaneTransform hk1 α f ξ) ∞
        (xiKMeasure m k hk) ≤
        ENNReal.ofReal C * weightedELorentzNormHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f

theorem endpoint1Bound_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ m) (α μ₁ μ₂ p ν : ℝ) :
    Endpoint1Bound E m k hk1 hk α μ₁ μ₂ p ν ↔
      ∃ C : ℝ, 0 < C ∧ ∀ {f : HypSpace m → E}, IsRadialHyp f →
        MemWeightedLorentzHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f →
        eLpNorm (fun ξ ↦ xiKWeight 0 ν ξ • weightedKPlaneTransform hk1 α f ξ) ∞
          (xiKMeasure m k hk) ≤
          ENNReal.ofReal C * weightedELorentzNormHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f :=
  Iff.rfl

/-- Endpoint `L^{p,1}_{μ₁, μ₂}(ℍ^{m+1}; E) → L^∞_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}); E)` boundedness on radial
functions. -/
def Endpoint2Bound (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ m) (α μ₁ μ₂ p ν₁ ν₂ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ {f : HypSpace m → E}, IsRadialHyp f →
      MemWeightedLorentzHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f →
      eLpNorm (fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α f ξ) ∞
        (xiKMeasure m k hk) ≤
        ENNReal.ofReal C * weightedELorentzNormHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f

theorem endpoint2Bound_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ m) (α μ₁ μ₂ p ν₁ ν₂ : ℝ) :
    Endpoint2Bound E m k hk1 hk α μ₁ μ₂ p ν₁ ν₂ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ {f : HypSpace m → E}, IsRadialHyp f →
        MemWeightedLorentzHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f →
        eLpNorm (fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α f ξ) ∞
          (xiKMeasure m k hk) ≤
          ENNReal.ofReal C * weightedELorentzNormHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f :=
  Iff.rfl

/-- Any radial `L^{p,1} → L^∞` endpoint estimate into a nontrivial real Banach space `E` implies
the same estimate (with the same constant `C`) for real-valued radial functions. -/
theorem endpointBound_real_of_banach {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {m k : ℕ} {hk1 : 1 ≤ k} {hk : k ≤ m}
    {α μ₁ μ₂ p ν₁ ν₂ C : ℝ}
    (hbd : ∀ {f : HypSpace m → E}, IsRadialHyp f →
      MemWeightedLorentzHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f →
      eLpNorm (fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α f ξ) ∞
        (xiKMeasure m k hk) ≤
        ENNReal.ofReal C * weightedELorentzNormHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f) :
    ∀ {f : HypSpace m → ℝ}, IsRadialHyp f →
      MemWeightedLorentzHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f →
      eLpNorm (fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α f ξ) ∞
        (xiKMeasure m k hk) ≤
        ENNReal.ofReal C * weightedELorentzNormHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  let e₀ : E := ‖e‖⁻¹ • e
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr he)]
  have he₀_en : ‖e₀‖ₑ = 1 := by rw [← ofReal_norm, he₀, ENNReal.ofReal_one]
  intro f hf_rad hf_lor
  let fE : HypSpace m → E := fun x ↦ f x • e₀
  have hfE_rad : IsRadialHyp fE := by
    obtain ⟨f₀, hf₀⟩ := (isRadialHyp_def f).mp hf_rad
    exact (isRadialHyp_def fE).mpr ⟨fun t ↦ f₀ t • e₀, by ext x; simp [fE, hf₀, radialHypOf_apply]⟩
  have heqm : EquimeasurableENorm fE (hypWeightMeasure m μ₁ μ₂) f (hypWeightMeasure m μ₁ μ₂) :=
    EquimeasurableENorm.of_ae_eq_enorm (Filter.Eventually.of_forall fun x ↦ by
      simp [fE, eNorm_smul, he₀_en])
  have hfE_lor : MemWeightedLorentzHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ fE :=
    memLorentz_iff.mpr ⟨(memLorentz_iff.mp hf_lor).1.smul_const e₀, by
      rw [heqm.eLorentzNorm_eq]; exact (memLorentz_iff.mp hf_lor).2⟩
  have hRfE : ∀ ξ, weightedKPlaneTransform hk1 α fE ξ = weightedKPlaneTransform hk1 α f ξ • e₀ := by
    intro ξ; rw [weightedKPlaneTransform_def, weightedKPlaneTransform_def, ← integral_smul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp [fE, smul_smul])
  have hf_rv : AEStronglyMeasurable f (riemannianVolume (𝓡 (m + 1)) (HypSpace m)) :=
    (memLorentz_iff.mp hf_lor).1.mono_ac
      (riemannianVolume_absolutelyContinuous_hypWeightMeasure m μ₁ μ₂)
  have hsm_f : AEStronglyMeasurable
      (fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α f ξ) (xiKMeasure m k hk) :=
    (measurable_xiKWeight m k ν₁ ν₂).aestronglyMeasurable.smul
      (aestronglyMeasurable_weightedKPlaneTransform hk1 hk α hf_rv)
  have hsm_fE : AEStronglyMeasurable
      (fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α fE ξ) (xiKMeasure m k hk) :=
    (measurable_xiKWeight m k ν₁ ν₂).aestronglyMeasurable.smul
      (aestronglyMeasurable_weightedKPlaneTransform hk1 hk α (hf_rv.smul_const e₀))
  have hL_eq : eLpNorm (fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α fE ξ) ∞
      (xiKMeasure m k hk) =
      eLpNorm (fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α f ξ) ∞
        (xiKMeasure m k hk) :=
    eLpNorm_congr_eNorm_ae hsm_fE hsm_f (Filter.Eventually.of_forall fun ξ ↦ by
      simp [hRfE ξ, smul_smul, eNorm_smul, he₀_en])
  have hR_eq : weightedELorentzNormHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ fE =
      weightedELorentzNormHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f :=
    heqm.eLorentzNorm_eq (ENNReal.ofReal p) 1
  simpa only [hL_eq, hR_eq] using hbd hfE_rad hfE_lor

private lemma min_rpow_mul_le {a b x y s : ℝ} (ha : 0 < a) (hy : 0 < y)
    (hlo : a * y ≤ x) (hhi : x ≤ b * y) : min (a ^ s) (b ^ s) * y ^ s ≤ x ^ s := by
  have hx : 0 < x := lt_of_lt_of_le (mul_pos ha hy) hlo
  by_cases hs : 0 ≤ s
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hy.le _)).trans_eq
      (Real.mul_rpow ha.le hy.le).symm |>.trans (Real.rpow_le_rpow (mul_pos ha hy).le hlo hs)
  · have hb : 0 < b := by nlinarith [hx]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hy.le _)).trans_eq
      (Real.mul_rpow hb.le hy.le).symm |>.trans
      (Real.rpow_le_rpow_of_nonpos hx hhi (le_of_not_ge hs))

/-- Power upper-bound comparison under two-sided scaling bounds. -/
theorem rpow_le_max_rpow_mul {a b x y s : ℝ} (ha : 0 < a) (hy : 0 < y)
    (hlo : a * y ≤ x) (hhi : x ≤ b * y) : x ^ s ≤ max (a ^ s) (b ^ s) * y ^ s := by
  have hx : 0 < x := lt_of_lt_of_le (mul_pos ha hy) hlo
  by_cases hs : 0 ≤ s
  · have hb : 0 < b := by nlinarith [hx]
    exact (Real.rpow_le_rpow hx.le hhi hs).trans_eq (Real.mul_rpow hb.le hy.le) |>.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hy.le _))
  · exact (Real.rpow_le_rpow_of_nonpos (mul_pos ha hy) hlo (le_of_not_ge hs)).trans_eq
      (Real.mul_rpow ha.le hy.le) |>.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hy.le _))

/-- Scaling lower bound for `min ((a * y) ^ s) ((b * y) ^ s)`. -/
theorem mul_min_rpow_le_min {a b y s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : 0 ≤ y) :
    min (a ^ s) (b ^ s) * y ^ s ≤ min ((a * y) ^ s) ((b * y) ^ s) := by
  rw [Real.mul_rpow ha hy, Real.mul_rpow hb hy]
  exact le_min (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hy _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hy _))

private lemma min_rpow_le_rpow {a b x s : ℝ} (ha : 0 < a) (hlo : a ≤ x) (hhi : x ≤ b) :
    min (a ^ s) (b ^ s) ≤ x ^ s := by
  simpa only [Real.one_rpow, mul_one] using min_rpow_mul_le ha one_pos (by linarith) (by linarith)

/-- Power upper bound on a positive closed interval. -/
theorem rpow_le_max_rpow {a b x s : ℝ} (ha : 0 < a) (hlo : a ≤ x) (hhi : x ≤ b) :
    x ^ s ≤ max (a ^ s) (b ^ s) := by
  simpa only [Real.one_rpow, mul_one] using
    rpow_le_max_rpow_mul ha one_pos (by linarith) (by linarith)

/-- Radial hyperbolic weight upper bound from bounds on `t ^ 2 - 1` and `t`. -/
theorem rpow_sq_sub_one_mul_le {e μ₂ a b c d t : ℝ} (ha : 0 < a) (hc : 0 < c)
    (ht2 : a ≤ t ^ 2 - 1 ∧ t ^ 2 - 1 ≤ b) (ht : c ≤ t ∧ t ≤ d) :
    (t ^ 2 - 1) ^ e * t ^ μ₂ ≤ max (a ^ e) (b ^ e) * max (c ^ μ₂) (d ^ μ₂) :=
  mul_le_mul (rpow_le_max_rpow ha ht2.1 ht2.2) (rpow_le_max_rpow hc ht.1 ht.2)
    (Real.rpow_nonneg (hc.le.trans ht.1) _) (by positivity)

/-- Lower bound for the weighted radial `R_α` kernel under coordinate interval bounds. -/
theorem kernel_lower_of_bounds {k : ℕ} (hk1 : 1 ≤ k) {α ν₁ ν₂ : ℝ} (θ t : ℝ) (hα : 1 ≤ α)
    (sh_lo sh_hi ch_lo ch_hi sq_lo sq_hi : ℝ)
    (hsh_p : 0 < sh_lo) (hch_p : 0 < ch_lo) (hsq_p : 0 < sq_lo)
    (hsh : sh_lo ≤ Real.sinh θ ∧ Real.sinh θ ≤ sh_hi)
    (hch : ch_lo ≤ Real.cosh θ ∧ Real.cosh θ ≤ ch_hi)
    (hsq : sq_lo ≤ t ^ 2 - Real.cosh θ ^ 2 ∧ t ^ 2 - Real.cosh θ ^ 2 ≤ sq_hi) :
    min (sh_lo ^ ν₁) (sh_hi ^ ν₁) * min (ch_lo ^ ν₂) (ch_hi ^ ν₂) *
        (sphereArea k * ch_hi ^ (1 - α) * min (sq_lo ^ (α / 2 - 1)) (sq_hi ^ (α / 2 - 1))) ≤
      Real.sinh θ ^ ν₁ * Real.cosh θ ^ ν₂ *
        (sphereArea k / Real.cosh θ ^ (α - 1) * (t ^ 2 - Real.cosh θ ^ 2) ^ (α / 2 - 1)) := by
  have hsk := sphereArea_pos hk1
  have hsp := hsh_p.trans_le hsh.1; have hcp := hch_p.trans_le hch.1
  have hsh_hi := hsh_p.trans_le (hsh.1.trans hsh.2)
  have hch_hi := hch_p.trans_le (hch.1.trans hch.2)
  have hsq_hi := hsq_p.trans_le (hsq.1.trans hsq.2)
  have hinv : ch_hi ^ (1 - α) ≤ (Real.cosh θ ^ (α - 1))⁻¹ := by
    rw [← Real.rpow_neg hcp.le, neg_sub]
    exact Real.rpow_le_rpow_of_nonpos hcp hch.2 (by linarith)
  rw [div_eq_mul_inv]
  exact mul_le_mul (mul_le_mul (min_rpow_le_rpow (s := ν₁) hsh_p hsh.1 hsh.2)
      (min_rpow_le_rpow (s := ν₂) hch_p hch.1 hch.2) (by positivity) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left hinv hsk.le)
      (min_rpow_le_rpow (s := α / 2 - 1) hsq_p hsq.1 hsq.2) (by positivity) (by positivity))
    (by positivity) (by positivity)

private lemma radialCoshWeightMeasure_Ioo_le {m : ℕ} (μ₁ μ₂ : ℝ) {A B C_wt : ℝ}
    (hA : 1 < A) (hC_wt : 0 ≤ C_wt)
    (hwt : ∀ t ∈ Ioo A B, (t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂ ≤ C_wt) :
    radialCoshWeightMeasure m μ₁ μ₂ (Ioo A B) ≤
      ENNReal.ofReal (sphereArea (m + 1) * C_wt * (B - A)) := by
  rw [← lintegral_indicator_one measurableSet_Ioo,
    lintegral_radialCoshWeightMeasure μ₁ μ₂ (measurable_one.indicator measurableSet_Ioo),
    ENNReal.ofReal_mul (mul_nonneg (sphereArea_nonneg _) hC_wt),
    ENNReal.ofReal_mul (sphereArea_nonneg _), mul_assoc (ENNReal.ofReal (sphereArea (m + 1)))]
  refine mul_le_mul_right ?_ _
  rw [show (∫⁻ t in Ioi (1 : ℝ), (Ioo A B).indicator (1 : ℝ → ℝ≥0∞) t *
      ENNReal.ofReal ((t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂)) =
      ∫⁻ t in Ioo A B,
        ENNReal.ofReal ((t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂) by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    exact lintegral_congr fun t ↦ by
      by_cases ht : t ∈ Ioo A B <;> simp [ht, (fun h : t ∈ Ioo A B ↦ hA.trans h.1)]]
  exact (setLIntegral_mono' measurableSet_Ioo fun t ht ↦
    ENNReal.ofReal_le_ofReal (hwt t ht)).trans_eq (by rw [setLIntegral_const, Real.volume_Ioo])

private lemma memWeightedLorentzHyp_radialIndicator {m : ℕ} {μ₁ μ₂ p : ℝ} (hp : 0 < p)
    {S : Set ℝ} (hS : MeasurableSet S) (hS_fin : radialCoshWeightMeasure m μ₁ μ₂ S < ∞) :
    let f := radialHypOf m (S.indicator fun _ ↦ (1 : ℝ))
    MemWeightedLorentzHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f ∧
      weightedELorentzNormHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f =
        ENNReal.ofReal p * (radialCoshWeightMeasure m μ₁ μ₂ S) ^ (1 / p) := by
  intro f
  let A : Set (HypSpace m) := (fun x ↦ Real.cosh (hypDist (hypOrigin m) x)) ⁻¹' S
  have hf_eq : f = A.indicator fun _ ↦ (1 : ℝ) := by
    ext x; dsimp only [A, mem_preimage]
    by_cases hx : Real.cosh (hypDist (hypOrigin m) x) ∈ S <;> simp [f, radialHypOf_apply, hx]
  have hlor : weightedELorentzNormHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f =
      ENNReal.ofReal p * (radialCoshWeightMeasure m μ₁ μ₂ S) ^ (1 / p) := by
    change eLorentzNorm f (ENNReal.ofReal p) 1 (hypWeightMeasure m μ₁ μ₂) = _
    rw [hf_eq, eLorentzNorm_indicator A (1 : ℝ) (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top one_ne_zero ENNReal.one_ne_top (hypWeightMeasure m μ₁ μ₂),
      ENNReal.toReal_ofReal hp.le, ENNReal.toReal_one, div_one, inv_one, ENNReal.toReal_one,
      ENNReal.rpow_one, eNorm_one, mul_one,
      (measurePreserving_cosh_hypDist_hypWeightMeasure m μ₁ μ₂).measure_preimage
        hS.nullMeasurableSet, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le, one_div]
  refine ⟨memLorentz_iff.mpr ⟨(measurable_radialHypOf m
    ((measurable_const : Measurable fun _ : ℝ ↦ (1 : ℝ)).indicator hS)).aestronglyMeasurable,
    ?_⟩, hlor⟩
  change weightedELorentzNormHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f < ∞
  rw [hlor]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) hS_fin.ne)

private lemma xiKMeasure_distOriginXiK_Ioo_pos {m k : ℕ} (hk : k ≤ m) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) :
    0 < xiKMeasure m k hk {ξ : XiK m k | distOriginXiK ξ ∈ Ioo a b} := by
  let U : Set (XiK m k) := {ξ : XiK m k | distOriginXiK ξ ∈ Ioo a b}
  have hU : MeasurableSet U := measurableSet_Ioo.preimage (measurable_distOriginXiK m k)
  rw [← lintegral_indicator_one hU, lintegral_xiKMeasure m k hk (measurable_one.indicator hU)]
  have hsh_pos : 0 < Real.sinh ((a + b) / 2) := Real.sinh_pos_iff.mpr (by linarith)
  let c₀ : ℝ := Real.sinh ((a + b) / 2) ^ (m - k)
  have hc₀ : 0 < c₀ := pow_pos hsh_pos _
  have hsub : ∀ Q : Matrix.orthogonalGroup (Fin (m + 1)) ℝ,
      ENNReal.ofReal c₀ * ENNReal.ofReal (b - (a + b) / 2) ≤
        ∫⁻ θ in Ioi (0 : ℝ), U.indicator (1 : XiK m k → ℝ≥0∞)
          (orthActXiK Q (stdXiKAt m k hk θ)) *
          ENNReal.ofReal (Real.sinh θ ^ (m - k) * Real.cosh θ ^ k) := fun Q ↦ by
    rw [← Real.volume_Ioo, ← setLIntegral_const (Ioo ((a + b) / 2) b)]
    refine (setLIntegral_mono' measurableSet_Ioo fun θ hθ ↦ ?_).trans
      (lintegral_mono_set fun θ hθ ↦ show (0 : ℝ) < θ by linarith [hθ.1, ha, hab])
    have hθU : orthActXiK Q (stdXiKAt m k hk θ) ∈ U := by
      simp only [U, mem_ofPred_eq, distOriginXiK_orthActXiK,
        distOriginXiK_stdXiKAt m k hk (show 0 ≤ θ by linarith [hθ.1, ha])]
      exact ⟨by linarith [hθ.1], hθ.2⟩
    rw [indicator_of_mem hθU, Pi.one_apply, one_mul]
    have h1 := pow_le_pow_left₀ hsh_pos.le (Real.sinh_le_sinh.mpr hθ.1.le) (m - k)
    have h2 : (1 : ℝ) ≤ Real.cosh θ ^ k := one_le_pow₀ (Real.one_le_cosh θ)
    exact ENNReal.ofReal_le_ofReal (by nlinarith [hc₀])
  have hC : (0 : ℝ≥0∞) < ENNReal.ofReal c₀ * ENNReal.ofReal (b - (a + b) / 2) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₀).ne' (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hlin := lintegral_mono (μ := orthogonalHaarProbMeasure (m + 1)) hsub
  rw [lintegral_const, measure_univ, mul_one] at hlin
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr
    (sphereArea_pos (Nat.le_add_left 1 (m - k)))).ne' (hC.trans_le hlin).ne'

private lemma le_eLpNorm_top_of_pos_measure {m k : ℕ} (hk : k ≤ m)
    {φ : XiK m k → ℝ} {U : Set (XiK m k)} (hU_meas : MeasurableSet U)
    (hU_pos : 0 < xiKMeasure m k hk U) {L : ℝ} (hpt : ∀ ξ ∈ U, L ≤ |φ ξ|) :
    ENNReal.ofReal L ≤ eLpNorm φ ∞ (xiKMeasure m k hk) := by
  by_cases hsm : AEStronglyMeasurable φ (xiKMeasure m k hk)
  · rw [eLpNorm_exponent_top hsm, eLpNormEssSup_eq_essSup_eNorm]
    by_contra! hlt
    have hae := ae_le_essSup (μ := xiKMeasure m k hk) (f := fun ξ ↦ ‖φ ξ‖ₑ)
      ⟨⊤, Filter.Eventually.of_forall fun _ ↦ le_top⟩
    have hae_false : ∀ᵐ ξ ∂(xiKMeasure m k hk).restrict U, False := by
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hU_meas] with ξ hle hξU
      have hL : ENNReal.ofReal L ≤ ‖φ ξ‖ₑ := by
        rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hpt ξ hξU)
      exact not_lt_of_ge (hL.trans hle) hlt
    exact hU_pos.ne' (by simpa [Measure.restrict_apply_univ] using ae_iff.mp hae_false)
  · rw [eLpNorm_of_not_aestronglyMeasurable hsm]; exact le_top

/-- Helper combining four nonnegative `ENNReal.ofReal` scalar factors. -/
theorem ofReal_mul_rpow_combine {a b c d M : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a * b * c * d ≤ M) (X : ℝ≥0∞) :
    ENNReal.ofReal a * (ENNReal.ofReal b * (ENNReal.ofReal c * (ENNReal.ofReal d * X))) ≤
      ENNReal.ofReal M * X := by
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul ha,
    ← ENNReal.ofReal_mul (mul_nonneg ha hb),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg ha hb) hc)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _

/-- Annulus testing reduction for radial `L^{p,1} → L^∞` endpoint necessity. -/
theorem endpoint_annulus_scaled {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ p ν₁ ν₂ A B a b c_ker C_wt K_wt V L C : ℝ}
    (hp : 0 < p) (hA : 1 < A) (hAB : A < B) (ha : 0 ≤ a) (hab : a < b) (hbA : Real.cosh b ≤ A)
    (hC_wt : 0 < C_wt) (hK_wt : 0 < K_wt) (hV : 0 ≤ V) (hC : 0 < C)
    (hL : L ≤ c_ker * (B - A)) (hCW : C_wt * (B - A) ≤ K_wt * V)
    (hker : ∀ θ ∈ Ioo a b, ∀ t ∈ Ioo A B,
      c_ker ≤ Real.sinh θ ^ ν₁ * Real.cosh θ ^ ν₂ *
        (sphereArea k / Real.cosh θ ^ (α - 1) * (t ^ 2 - Real.cosh θ ^ 2) ^ (α / 2 - 1)))
    (hwt : ∀ t ∈ Ioo A B, (t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂ ≤ C_wt)
    (hbd : ∀ {f : HypSpace m → ℝ}, IsRadialHyp f →
      MemWeightedLorentzHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f →
      eLpNorm (fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α f ξ) ∞
        (xiKMeasure m k hk) ≤
        ENNReal.ofReal C * weightedELorentzNormHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f) :
    L ≤ C * p * (sphereArea (m + 1) * K_wt) ^ (1 / p) * V ^ (1 / p) := by
  let S : Set ℝ := Ioo A B; let f₀ : ℝ → ℝ := S.indicator fun _ ↦ 1
  have hS_le := radialCoshWeightMeasure_Ioo_le μ₁ μ₂ hA hC_wt.le hwt
  obtain ⟨hf_lor, hf_norm⟩ := memWeightedLorentzHyp_radialIndicator hp measurableSet_Ioo
    (hS_le.trans_lt ENNReal.ofReal_lt_top)
  have hbd_f := hbd (f := radialHypOf m f₀) (isRadialHyp_radialHypOf m f₀) hf_lor
  rw [hf_norm] at hbd_f
  have hpt : ∀ ξ ∈ {ξ : XiK m k | distOriginXiK ξ ∈ Ioo a b}, c_ker * (B - A) ≤
      |xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α (radialHypOf m f₀) ξ| := fun ξ hξ ↦ by
    set θ := distOriginXiK ξ; have hθ_pos : 0 < θ := ha.trans_lt hξ.1
    have hcosh_lt_A : Real.cosh θ < A := (Real.cosh_strictMonoOn (Set.mem_Ici.mpr
      (ha.trans hξ.1.le)) (Set.mem_Ici.mpr (ha.trans hab.le)) hξ.2).trans_le hbA
    have hker_int : IntegrableOn (fun t : ℝ ↦ (t ^ 2 - Real.cosh θ ^ 2) ^ (α / 2 - 1)) S :=
      (((continuousOn_id.pow 2).sub continuousOn_const).rpow continuousOn_const fun t ht ↦
        Or.inl (show t ^ 2 - Real.cosh θ ^ 2 ≠ 0 by
          nlinarith [ht.1, Real.cosh_pos θ])).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hR_eq : weightedKPlaneTransform hk1 α (radialHypOf m f₀) ξ =
        (sphereArea k / Real.cosh θ ^ (α - 1)) *
          ∫ t in S, (t ^ 2 - Real.cosh θ ^ 2) ^ (α / 2 - 1) := by
      rw [weightedKPlaneTransform_radialHypOf hk1 α
        (measurable_const.indicator measurableSet_Ioo).stronglyMeasurable ξ, smul_eq_mul]; congr 1
      rw [show (fun t : ℝ ↦ ((t ^ 2 - Real.cosh θ ^ 2) ^ (α / 2 - 1)) • f₀ t) =
            S.indicator fun t ↦ (t ^ 2 - Real.cosh θ ^ 2) ^ (α / 2 - 1) by
          ext t; by_cases ht : t ∈ S <;> simp [f₀, ht],
        setIntegral_indicator measurableSet_Ioo,
        inter_eq_right.mpr fun t (ht : t ∈ S) ↦ hcosh_lt_A.trans ht.1]
    have h_val_nn : 0 ≤ Real.sinh θ ^ ν₁ * Real.cosh θ ^ ν₂ *
        ((sphereArea k / Real.cosh θ ^ (α - 1)) *
          ∫ t in S, (t ^ 2 - Real.cosh θ ^ 2) ^ (α / 2 - 1)) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (Real.sinh_pos_iff.mpr hθ_pos).le _)
          (Real.rpow_nonneg (Real.cosh_pos θ).le _))
        (mul_nonneg (div_nonneg (sphereArea_nonneg k) (Real.rpow_nonneg (Real.cosh_pos θ).le _))
          (setIntegral_nonneg measurableSet_Ioo fun t ht ↦
            Real.rpow_nonneg (by nlinarith [ht.1, Real.cosh_pos θ, hcosh_lt_A]) _))
    rw [smul_eq_mul, xiKWeight_def, hR_eq, abs_of_nonneg h_val_nn,
      show c_ker * (B - A) = ∫ _ in S, c_ker by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
          ENNReal.toReal_ofReal (by linarith), mul_comm],
      ← integral_const_mul, ← integral_const_mul]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      ((hker_int.const_mul _).const_mul _) measurableSet_Ioo fun t ht ↦ hker θ hξ t ht
  have hS_nn : 0 ≤ sphereArea (m + 1) * C_wt * (B - A) :=
    mul_nonneg (mul_nonneg (sphereArea_nonneg _) hC_wt.le) (sub_nonneg.mpr hAB.le)
  have hpow := (ENNReal.rpow_le_rpow hS_le (one_div_nonneg.mpr hp.le)).trans_eq
    (ENNReal.ofReal_rpow_of_nonneg hS_nn (one_div_nonneg.mpr hp.le))
  have hbase := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC.le hp.le)
    (Real.rpow_nonneg hS_nn _))).mp (((le_eLpNorm_top_of_pos_measure hk
      (measurableSet_Ioo.preimage (measurable_distOriginXiK m k))
      (xiKMeasure_distOriginXiK_Ioo_pos hk ha hab) hpt).trans hbd_f).trans
    ((mul_le_mul_right (mul_le_mul_right hpow _) _).trans_eq (by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hC.le,
        ← ENNReal.ofReal_mul (mul_nonneg hC.le hp.le)])))
  have h2 : (sphereArea (m + 1) * C_wt * (B - A)) ^ (1 / p) ≤
      (sphereArea (m + 1) * K_wt) ^ (1 / p) * V ^ (1 / p) := by
    rw [← Real.mul_rpow (mul_nonneg (sphereArea_nonneg _) hK_wt.le) hV]
    refine Real.rpow_le_rpow hS_nn ?_ (one_div_nonneg.mpr hp.le)
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hCW (sphereArea_nonneg _)
  exact hL.trans (hbase.trans ((mul_le_mul_of_nonneg_left h2 (mul_nonneg hC.le hp.le)).trans_eq
    (by ring)))

private lemma cosh_mem_Ioo_of_mem_arcosh {x₁ x₂ θ : ℝ} (hx₁ : 1 ≤ x₁) (hx₁₂ : x₁ < x₂)
    (hθ : θ ∈ Ioo (Real.arcosh x₁) (Real.arcosh x₂)) :
    x₁ < Real.cosh θ ∧ Real.cosh θ < x₂ := by
  have hθ0 : 0 ≤ θ := (Real.arcosh_nonneg hx₁).trans hθ.1.le
  refine ⟨?_, ?_⟩
  · rw [← Real.cosh_arcosh hx₁]
    exact Real.cosh_strictMonoOn (Set.mem_Ici.mpr (Real.arcosh_nonneg hx₁))
      (Set.mem_Ici.mpr hθ0) hθ.1
  · rw [← Real.cosh_arcosh (hx₁.trans hx₁₂.le)]
    exact Real.cosh_strictMonoOn (Set.mem_Ici.mpr hθ0)
      (Set.mem_Ici.mpr (Real.arcosh_nonneg (hx₁.trans hx₁₂.le))) hθ.2

/-- Exponent comparison from asymptotic inequality on `(0, 1/4)`. -/
theorem exponent_le_of_forall_Ioo_small {c C e₁ e₂ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h : ∀ δ ∈ Ioo (0 : ℝ) (1 / 4), c * δ ^ e₁ ≤ C * δ ^ e₂) : e₂ ≤ e₁ := by
  by_contra! hlt
  have hdiff : 0 < e₂ - e₁ := sub_pos.mpr hlt
  let δ : ℝ := min (1 / 8) ((c / (2 * C)) ^ (1 / (e₂ - e₁)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have h1 : 0 < δ ^ e₁ := Real.rpow_pos_of_pos hδ0 _
  have hbd := h δ ⟨hδ0, (min_le_left _ _).trans_lt (by norm_num)⟩
  have hdiv : c / C ≤ δ ^ (e₂ - e₁) := calc
    c / C = (c * δ ^ e₁) / (C * δ ^ e₁) := by field_simp [hC.ne', h1.ne']
    _ ≤ (C * δ ^ e₂) / (C * δ ^ e₁) := div_le_div_of_nonneg_right hbd (by positivity)
    _ = δ ^ (e₂ - e₁) := by rw [Real.rpow_sub hδ0]; field_simp [hC.ne']
  have hpow : δ ^ (e₂ - e₁) ≤ c / (2 * C) :=
    (Real.rpow_le_rpow hδ0.le (min_le_right _ _) hdiff.le).trans_eq (by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdiff.ne', Real.rpow_one])
  linarith [hdiv.trans hpow, show c / C = 2 * (c / (2 * C)) by ring,
    show (0 : ℝ) < c / (2 * C) by positivity]

private lemma exponent_le_of_forall_Ici_large {c C e₁ e₂ : ℝ} (hc : 0 < c) (hC : 0 < C)
    (h : ∀ R : ℝ, 4 ≤ R → c * R ^ e₁ ≤ C * R ^ e₂) : e₁ ≤ e₂ := by
  by_contra! hlt
  have hdiff : 0 < e₁ - e₂ := sub_pos.mpr hlt
  let R : ℝ := max 4 ((2 * C / c) ^ (1 / (e₁ - e₂)))
  have hR0 : 0 < R := by linarith [le_max_left 4 ((2 * C / c) ^ (1 / (e₁ - e₂)))]
  have hdiv : R ^ (e₁ - e₂) ≤ C / c := by
    have hbd := h R (le_max_left _ _)
    rw [le_div_iff₀ hc, Real.rpow_sub hR0, div_mul_eq_mul_div,
      div_le_iff₀ (Real.rpow_pos_of_pos hR0 e₂)]; linarith
  have hpow : 2 * C / c ≤ R ^ (e₁ - e₂) :=
    (le_of_eq (by rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hdiff.ne',
      Real.rpow_one])).trans (Real.rpow_le_rpow (by positivity) (le_max_right _ _) hdiff.le)
  have hbad := hpow.trans hdiv
  rw [mul_div_assoc] at hbad; linarith [show (0 : ℝ) < C / c by positivity]

private lemma annulus_weight_upper_Ioo_two_mul {m : ℕ} {μ₁ μ₂ R t : ℝ} (hR : 4 ≤ R)
    (ht : t ∈ Ioo R (2 * R)) :
    (t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂ ≤
      (max ((3 / 4 : ℝ) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2))
        ((4 : ℝ) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2)) * max 1 ((2 : ℝ) ^ μ₂)) *
        R ^ (μ₁ + μ₂ + (m : ℝ) - 1) := by
  have hR_pos : 0 < R := by linarith
  let e : ℝ := (μ₁ + (m : ℝ)) / 2 - 1 / 2
  have h1 : (t ^ 2 - 1) ^ e ≤ max ((3 / 4 : ℝ) ^ e) ((4 : ℝ) ^ e) * R ^ (2 * e) := by
    rw [← show (R ^ 2) ^ e = R ^ (2 * e) by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le]; norm_cast]
    exact rpow_le_max_rpow_mul (by norm_num) (sq_pos_of_pos hR_pos) (by nlinarith [ht.1])
      (by nlinarith [ht.1, ht.2, hR_pos])
  have h2 : t ^ μ₂ ≤ max 1 ((2 : ℝ) ^ μ₂) * R ^ μ₂ := by
    simpa only [Real.one_rpow] using
      rpow_le_max_rpow_mul one_pos hR_pos (by linarith [ht.1]) ht.2.le
  exact (mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith [ht.1]) _) (by positivity)).trans_eq (by
    rw [← show R ^ (2 * e) * R ^ μ₂ = R ^ (μ₁ + μ₂ + (m : ℝ) - 1) by
      rw [← Real.rpow_add hR_pos]; congr 1; dsimp [e]; ring]; ring)

/-- Necessity of `2 ≤ p * α` when `1 ≤ α < 2` for radial `L^{p,1} → L^∞` bounds. -/
theorem mul_two_le_of_endpoint_annulus {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ p ν₁ ν₂ C : ℝ} (hα : 1 ≤ α) (hα2 : α < 2) (hp : 0 < p) (hC : 0 < C)
    (hbd : ∀ {f : HypSpace m → ℝ}, IsRadialHyp f →
      MemWeightedLorentzHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f →
      eLpNorm (fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α f ξ) ∞
        (xiKMeasure m k hk) ≤
        ENNReal.ofReal C * weightedELorentzNormHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f) :
    2 ≤ p * α := by
  let e : ℝ := (μ₁ + (m : ℝ)) / 2 - 1 / 2
  let C_wt : ℝ := max ((3 : ℝ) ^ e) ((6 : ℝ) ^ e) * max ((2 : ℝ) ^ μ₂) ((5 / 2 : ℝ) ^ μ₂)
  have hC_wt : 0 < C_wt := by positivity
  have hsk := sphereArea_pos hk1; have hsm := sphereArea_pos (Nat.le_add_left 1 m)
  let c₀ : ℝ := min 1 ((5 / 2 : ℝ) ^ ν₁) * min ((2 : ℝ) ^ ν₂) ((5 / 2 : ℝ) ^ ν₂) *
    (sphereArea k * (5 / 2 : ℝ) ^ (1 - α) * (10 : ℝ) ^ (α / 2 - 1))
  have hc₀ : 0 < c₀ := by positivity
  have h_small : ∀ δ ∈ Ioo (0 : ℝ) (1 / 4),
      c₀ * δ ^ (α / 2) ≤ (C * p * (sphereArea (m + 1) * C_wt) ^ (1 / p)) * δ ^ (1 / p) := by
    intro δ hδ
    have ha0 : 0 ≤ Real.arcosh 2 := Real.arcosh_nonneg (by norm_num)
    have hab : Real.arcosh 2 < Real.arcosh (2 + δ / 2) :=
      (Real.arcosh_lt_arcosh (by norm_num) (by linarith [hδ.1])).mpr (by linarith [hδ.1])
    have hker : ∀ θ ∈ Ioo (Real.arcosh 2) (Real.arcosh (2 + δ / 2)),
        ∀ t ∈ Ioo (2 + δ) (2 + 2 * δ),
          c₀ * δ ^ (α / 2 - 1) ≤ Real.sinh θ ^ ν₁ * Real.cosh θ ^ ν₂ *
            (sphereArea k / Real.cosh θ ^ (α - 1) * (t ^ 2 - Real.cosh θ ^ 2) ^ (α / 2 - 1)) := by
      intro θ hθ t ht
      obtain ⟨hcosh_lo, hcosh_hi⟩ :=
        cosh_mem_Ioo_of_mem_arcosh (by norm_num) (by linarith [hδ.1]) hθ
      have hcosh_hi5 : Real.cosh θ < 5 / 2 := by linarith [hδ.2]
      have hsp : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr (ha0.trans_lt hθ.1)
      have hmin : (10 : ℝ) ^ (α / 2 - 1) * δ ^ (α / 2 - 1) =
          min ((2 * δ) ^ (α / 2 - 1)) ((10 * δ) ^ (α / 2 - 1)) := by
        rw [← Real.mul_rpow (by norm_num) hδ.1.le, min_eq_right
          (Real.rpow_le_rpow_of_nonpos (by linarith [hδ.1]) (by linarith [hδ.1]) (by linarith))]
      have hkl := kernel_lower_of_bounds hk1 θ t hα (ν₁ := ν₁) (ν₂ := ν₂)
        1 (5 / 2) 2 (5 / 2) (2 * δ) (10 * δ) one_pos two_pos (by linarith [hδ.1])
        ⟨by nlinarith [Real.cosh_sq_sub_sinh_sq θ, hsp],
          by nlinarith [Real.cosh_sq_sub_sinh_sq θ, hsp, hcosh_hi5]⟩
        ⟨hcosh_lo.le, hcosh_hi5.le⟩
        ⟨by nlinarith [ht.1, hcosh_hi, hcosh_lo],
          by nlinarith [ht.1, ht.2, hδ.2, hcosh_lo, hcosh_hi5]⟩
      rw [Real.one_rpow, ← hmin] at hkl
      exact (le_of_eq (by dsimp [c₀]; ring)).trans hkl
    have hwt : ∀ t ∈ Ioo (2 + δ) (2 + 2 * δ), (t ^ 2 - 1) ^ e * t ^ μ₂ ≤ C_wt := fun t ht ↦
      rpow_sq_sub_one_mul_le (by norm_num) (by norm_num)
        ⟨by nlinarith [ht.1, hδ.1], by nlinarith [ht.1, ht.2, hδ.2]⟩
        ⟨by linarith [ht.1, hδ.1], by linarith [ht.2, hδ.2]⟩
    have hlhs : c₀ * δ ^ (α / 2) ≤ (c₀ * δ ^ (α / 2 - 1)) * (2 + 2 * δ - (2 + δ)) := le_of_eq (by
      rw [show (2 + 2 * δ - (2 + δ) : ℝ) = δ by ring,
        show α / 2 = (α / 2 - 1) + 1 by ring, Real.rpow_add_one hδ.1.ne']; ring)
    exact endpoint_annulus_scaled hk1 hk hp (by linarith [hδ.1]) (by linarith [hδ.1]) ha0 hab
      (by rw [Real.cosh_arcosh (by linarith [hδ.1])]; linarith [hδ.1]) hC_wt hC_wt hδ.1.le hC
      hlhs (by rw [show (2 + 2 * δ - (2 + δ) : ℝ) = δ by ring]) hker hwt hbd
  have h1p := exponent_le_of_forall_Ioo_small hc₀ (by positivity) h_small
  calc (2 : ℝ) = 2 * p * (1 / p) := by field_simp [hp.ne']
    _ ≤ 2 * p * (α / 2) := mul_le_mul_of_nonneg_left h1p (by positivity)
    _ = p * α := by ring

/-! ### 2. Shared Near-Zone, Far-Zone, and Measure Comparison Helpers -/

/-- Dyadic split of an `Ioi c` indicator `lintegral` at `2 * c`. -/
theorem setLIntegral_Ioi_split_two_mul {c : ℝ} (hc : 0 < c) {S : Set ℝ}
    (hS : MeasurableSet S) {g : ℝ → ℝ≥0∞} :
    ∫⁻ t in Ioi c, S.indicator (1 : ℝ → ℝ≥0∞) t * g t =
      (∫⁻ t in S ∩ Ioo c (2 * c), g t) + (∫⁻ t in S ∩ Ici (2 * c), g t) := by
  have hsplit : S ∩ Ioi c = (S ∩ Ioo c (2 * c)) ∪ (S ∩ Ici (2 * c)) := by
    ext t; simp only [mem_inter_iff, mem_union, mem_Ioi, mem_Ioo, mem_Ici]
    exact ⟨fun ⟨htS, htc⟩ ↦ (lt_or_ge t (2 * c)).elim (fun h ↦ Or.inl ⟨htS, htc, h⟩)
      (fun h ↦ Or.inr ⟨htS, h⟩),
      by rintro (⟨htS, htc, _⟩ | ⟨htS, h2c⟩) <;> exact ⟨htS, by linarith⟩⟩
  have hdisj : Disjoint (S ∩ Ioo c (2 * c)) (S ∩ Ici (2 * c)) :=
    Set.disjoint_left.mpr fun _ ha hb ↦ ha.2.2.not_ge hb.2
  rw [show (fun t ↦ S.indicator (1 : ℝ → ℝ≥0∞) t * g t) = S.indicator g by
      ext t; by_cases ht : t ∈ S <;> simp [ht],
    setLIntegral_indicator hS, hsplit, lintegral_union (hS.inter measurableSet_Ici) hdisj]

/-- Near-zone (`c < t < 2 * c`) `L^{p,1}` indicator bound via `lintegral_indicator_rpow_le`. -/
theorem endpoint_near_zone_bound {k : ℕ} {α p h : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    {S : Set ℝ} (hS : MeasurableSet S) :
    ENNReal.ofReal (sphereArea k / Real.cosh h ^ (α - 1)) *
        ∫⁻ t in S ∩ Ioo (Real.cosh h) (2 * Real.cosh h),
          ENNReal.ofReal ((t ^ 2 - Real.cosh h ^ 2) ^ (α / 2 - 1)) ≤
      ENNReal.ofReal (sphereArea k * max ((2 : ℝ) ^ (α / 2 - 1)) ((3 : ℝ) ^ (α / 2 - 1)) *
          (2 / α + 1)) *
        (ENNReal.ofReal (Real.cosh h)⁻¹ *
          ∫⁻ t in S ∩ Ioo (Real.cosh h) (2 * Real.cosh h),
            ENNReal.ofReal ((t / Real.cosh h - 1) ^ (p * α / 2 - 1))) ^ (1 / p) := by
  set c : ℝ := Real.cosh h; have hc_pos : 0 < c := Real.cosh_pos h
  let A : Set ℝ := S ∩ Ioo c (2 * c)
  let φ : ℝ → ℝ := fun u ↦ (u + 1) * c; let E : Set ℝ := φ ⁻¹' A ∩ Ioo 0 1
  have hE : MeasurableSet E :=
    ((hS.inter measurableSet_Ioo).preimage (by fun_prop)).inter measurableSet_Ioo
  have hφ_im : φ '' E = A := by
    ext t; simp only [E, A, φ, mem_image, mem_inter_iff, mem_preimage, mem_Ioo]
    refine ⟨by rintro ⟨u, ⟨ht, _⟩, rfl⟩; exact ht, fun ⟨htS, htc, ht2c⟩ ↦ ?_⟩
    have hteq : (t / c - 1 + 1) * c = t := by rw [sub_add_cancel, div_mul_cancel₀ _ hc_pos.ne']
    exact ⟨t / c - 1, ⟨⟨by rwa [hteq], by linarith, by linarith⟩,
      by rw [lt_sub_iff_add_lt, zero_add, one_lt_div hc_pos]; exact htc,
      by rw [sub_lt_iff_lt_add, one_add_one_eq_two, div_lt_iff₀ hc_pos]; exact ht2c⟩, hteq⟩
  have hφ_deriv : ∀ u ∈ E, HasDerivWithinAt φ c E u := fun u _ ↦ by
    have hd : HasDerivAt φ (1 * c) u := ((hasDerivAt_id u).add_const 1).mul_const c
    rw [one_mul] at hd; exact hd.hasDerivWithinAt
  have hφ_mono : MonotoneOn φ E := fun _ _ _ _ hle ↦ by dsimp [φ]; gcongr
  have hchg1 : ∫⁻ t in A, ENNReal.ofReal ((t ^ 2 - c ^ 2) ^ (α / 2 - 1)) =
      ENNReal.ofReal (c ^ (α - 1)) *
        ∫⁻ u in E, ENNReal.ofReal ((u * (u + 2)) ^ (α / 2 - 1)) := by
    rw [← hφ_im, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hE hφ_deriv hφ_mono,
      ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun hE fun u hu ↦ ?_
    have hc1 : c * (c ^ 2) ^ (α / 2 - 1) = c ^ (α - 1) := by
      nth_rw 1 [← Real.rpow_one c]
      rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc_pos.le, ← Real.rpow_add hc_pos]
      congr 1; ring
    rw [← ENNReal.ofReal_mul hc_pos.le, ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hc_pos _).le,
      show φ u ^ 2 - c ^ 2 = c ^ 2 * (u * (u + 2)) by dsimp [φ]; ring,
      Real.mul_rpow (sq_nonneg c) (by have := hu.2.1; positivity), ← mul_assoc, hc1]
  let K : ℝ := max ((2 : ℝ) ^ (α / 2 - 1)) ((3 : ℝ) ^ (α / 2 - 1))
  have hker_u : ∫⁻ u in E, ENNReal.ofReal ((u * (u + 2)) ^ (α / 2 - 1)) ≤
      ENNReal.ofReal K * ∫⁻ u in E, ENNReal.ofReal (u ^ (α / 2 - 1)) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono' hE fun u hu ↦ ?_
    have hu0 : 0 < u := hu.2.1
    rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hu0.le (by positivity), mul_comm K _]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (rpow_le_max_rpow (a := 2) (b := 3)
      (by norm_num) (by linarith [hu.2.1]) (by linarith [hu.2.2])) (Real.rpow_nonneg hu0.le _))
  have hchg2 : ∫⁻ u in E, ENNReal.ofReal (u ^ (p * (α / 2) - 1)) =
      ENNReal.ofReal c⁻¹ * ∫⁻ t in A, ENNReal.ofReal ((t / c - 1) ^ (p * α / 2 - 1)) := by
    have hinv : ∫⁻ t in A, ENNReal.ofReal ((t / c - 1) ^ (p * α / 2 - 1)) =
        ENNReal.ofReal c * ∫⁻ u in E, ENNReal.ofReal (u ^ (p * (α / 2) - 1)) := by
      rw [← hφ_im, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hE hφ_deriv hφ_mono,
        ← lintegral_const_mul _ (by fun_prop)]
      exact setLIntegral_congr_fun hE fun u _ ↦ by
        rw [show φ u / c - 1 = u by dsimp [φ]; field_simp [hc_pos.ne']; ring, mul_div_assoc]
    rw [hinv, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le),
      inv_mul_cancel₀ hc_pos.ne', ENNReal.ofReal_one, one_mul]
  rw [hchg1, ← mul_assoc, show ENNReal.ofReal (sphereArea k / c ^ (α - 1)) *
      ENNReal.ofReal (c ^ (α - 1)) = ENNReal.ofReal (sphereArea k) by
    have hcp := Real.rpow_pos_of_pos hc_pos (α - 1)
    rw [← ENNReal.ofReal_mul (div_nonneg (sphereArea_nonneg k) hcp.le),
      div_mul_cancel₀ _ hcp.ne']]
  have hlem := lintegral_indicator_rpow_le (γ := α / 2) (p := p) (by positivity) hp hE
    fun _ hu ↦ hu.2.1
  refine (mul_le_mul_right (hker_u.trans (mul_le_mul_right hlem _)) _).trans_eq ?_
  rw [hchg2, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (sphereArea_nonneg k),
    ← ENNReal.ofReal_mul (mul_nonneg (sphereArea_nonneg k) (by positivity)),
    show 1 / (α / 2) + 1 = 2 / α + 1 by ring]

/-- Far-zone (`2 * c ≤ t`) `L^{p,1}` indicator bound when `1 < α`. -/
theorem endpoint_far_zone_rpow_bound {k : ℕ} {α p h : ℝ} (hα : 1 < α) (hp : 1 ≤ p)
    {S : Set ℝ} (hS : MeasurableSet S) :
    ENNReal.ofReal (sphereArea k / Real.cosh h ^ (α - 1)) *
        ∫⁻ t in S ∩ Ici (2 * Real.cosh h),
          ENNReal.ofReal ((t ^ 2 - Real.cosh h ^ 2) ^ (α / 2 - 1)) ≤
      ENNReal.ofReal (sphereArea k * max 1 ((3 / 4 : ℝ) ^ (α / 2 - 1)) * (1 / (α - 1) + 1)) *
        ENNReal.ofReal (Real.cosh h ^ (1 - α)) *
        (∫⁻ t in S ∩ Ici (2 * Real.cosh h),
          ENNReal.ofReal (t ^ (p * (α - 1) - 1))) ^ (1 / p) := by
  set c : ℝ := Real.cosh h
  have hc1 : 1 ≤ c := Real.one_le_cosh h; have hc_pos : 0 < c := by linarith
  let B : Set ℝ := S ∩ Ici (2 * c); have hB : MeasurableSet B := hS.inter measurableSet_Ici
  have hpt : ∫⁻ t in B, ENNReal.ofReal ((t ^ 2 - c ^ 2) ^ (α / 2 - 1)) ≤
      ENNReal.ofReal (max 1 ((3 / 4 : ℝ) ^ (α / 2 - 1))) *
        ∫⁻ t in B, ENNReal.ofReal (t ^ ((α - 1) - 1)) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_mono' hB fun t ⟨_, (ht : 2 * c ≤ t)⟩ ↦ ?_
    have ht_pos : 0 < t := by linarith
    have hsq_eq : (t ^ 2) ^ (α / 2 - 1) = t ^ ((α - 1) - 1) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le]; congr 1; ring
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hsq_eq, max_comm]
    simpa only [Real.one_rpow] using rpow_le_max_rpow_mul (a := (3 / 4 : ℝ)) (b := (1 : ℝ))
      (by norm_num) (sq_pos_of_pos ht_pos) (by nlinarith) (by nlinarith)
  have hlem := lintegral_indicator_rpow_le (γ := α - 1) (p := p) (sub_pos.mpr hα) hp hB
    fun _ ⟨_, ht⟩ ↦ lt_of_lt_of_le (by linarith) ht
  rw [show ENNReal.ofReal (sphereArea k / c ^ (α - 1)) =
      ENNReal.ofReal (sphereArea k) * ENNReal.ofReal (c ^ (1 - α)) by
    rw [← ENNReal.ofReal_mul (sphereArea_nonneg k), div_eq_mul_inv, ← Real.rpow_neg hc_pos.le]
    congr 2; ring]
  have := sub_pos.mpr hα
  refine (mul_le_mul_right (hpt.trans (mul_le_mul_right hlem _)) _).trans_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg (sphereArea_nonneg k) (by positivity)),
    ENNReal.ofReal_mul (sphereArea_nonneg k)]; ring

/-- Lower comparison of radial hyperbolic weight from `η * t ^ 2 ≤ t ^ 2 - 1`. -/
theorem radial_weight_lower_of_eta {m : ℕ} {μ₁ μ₂ η t : ℝ} (hη : 0 < η) (ht : 1 < t)
    (hlo : η * t ^ 2 ≤ t ^ 2 - 1) :
    t ^ (μ₁ + μ₂ + (m : ℝ) - 1) ≤
      max 1 (η ^ (-((μ₁ + (m : ℝ)) / 2 - 1 / 2))) *
        ((t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂) := by
  have ht_pos : 0 < t := zero_lt_one.trans ht
  let e : ℝ := (μ₁ + (m : ℝ)) / 2 - 1 / 2
  have hsq : t ^ (2 * e) = (t ^ 2) ^ e := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht_pos.le]; norm_cast
  have hpow : t ^ (2 * e) ≤ max 1 (η ^ (-e)) * (t ^ 2 - 1) ^ e := by
    have h1 := rpow_le_max_rpow_mul one_pos (by nlinarith : 0 < t ^ 2 - 1) (by linarith)
      (by rw [inv_mul_eq_div, le_div_iff₀ hη]; linarith : t ^ 2 ≤ η⁻¹ * (t ^ 2 - 1)) (s := e)
    rwa [Real.one_rpow, Real.inv_rpow hη.le, ← Real.rpow_neg hη.le, ← hsq] at h1
  rw [show t ^ (μ₁ + μ₂ + (m : ℝ) - 1) = t ^ (2 * e) * t ^ μ₂ by
      rw [← Real.rpow_add ht_pos]; congr 1; dsimp [e]; ring]
  exact (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg ht_pos.le _)).trans_eq (by ring)

/-- Lower comparison of radial hyperbolic weight when `2 ≤ t`. -/
theorem radial_weight_lower_of_two_le {m : ℕ} {μ₁ μ₂ t : ℝ} (ht : 2 ≤ t) :
    t ^ (μ₁ + μ₂ + (m : ℝ) - 1) ≤
      max 1 ((3 / 4 : ℝ) ^ (-((μ₁ + (m : ℝ)) / 2 - 1 / 2))) *
        ((t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂) :=
  radial_weight_lower_of_eta (by norm_num) (by linarith) (by nlinarith)

/-- Pulls `a ^ s` inside the `(1 / p)`-th power in `ℝ≥0∞`. -/
theorem ofReal_rpow_mul_rpow_inv {a s p : ℝ} (ha : 0 ≤ a) (hp : 0 < p) (X : ℝ≥0∞) :
    ENNReal.ofReal (a ^ s) * X ^ (1 / p) = (ENNReal.ofReal (a ^ (p * s)) * X) ^ (1 / p) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le),
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ha _) (one_div_nonneg.mpr hp.le),
    ← Real.rpow_mul ha, mul_one_div, mul_div_cancel_left₀ _ hp.ne']

/-- Bounds a `1 / p`-th power integral over `U ⊆ S ∩ Ioi 1` by `radialCoshWeightMeasure`. -/
theorem lintegral_ofReal_rpow_le_radialCoshWeight {m : ℕ} {μ₁ μ₂ p K : ℝ}
    (hp : 0 < p) (hK : 0 ≤ K) {S U : Set ℝ} (hS : MeasurableSet S) (hU : MeasurableSet U)
    (hUS : U ⊆ S) (hU1 : U ⊆ Ioi 1) {g : ℝ → ℝ}
    (hpt : ∀ t ∈ U, g t ≤ K * ((t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂)) :
    (∫⁻ t in U, ENNReal.ofReal (g t)) ^ (1 / p) ≤
      ENNReal.ofReal ((K * (sphereArea (m + 1))⁻¹) ^ (1 / p)) *
        (radialCoshWeightMeasure m μ₁ μ₂ S) ^ (1 / p) := by
  have hs_pos : 0 < sphereArea (m + 1) := sphereArea_pos (Nat.le_add_left 1 m)
  have h1 : ∫⁻ t in U, ENNReal.ofReal (g t) ≤ ENNReal.ofReal K *
      ∫⁻ t in U, ENNReal.ofReal ((t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    exact setLIntegral_mono' hU fun t ht ↦ by
      rw [← ENNReal.ofReal_mul hK]; exact ENNReal.ofReal_le_ofReal (hpt t ht)
  have h_le : ENNReal.ofReal (sphereArea (m + 1)) *
      ∫⁻ t in U, ENNReal.ofReal ((t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂) ≤
      radialCoshWeightMeasure m μ₁ μ₂ S := by
    rw [← lintegral_indicator_one hS,
      lintegral_radialCoshWeightMeasure μ₁ μ₂ (measurable_one.indicator hS)]
    refine mul_le_mul_right ?_ _
    rw [← inter_eq_left.mpr hU1, ← setLIntegral_indicator hU]
    exact setLIntegral_mono' measurableSet_Ioi fun t _ ↦ by
      by_cases ht : t ∈ U <;> simp [ht, (fun h : t ∈ U ↦ hUS h)]
  have hdiv : ∫⁻ t in U, ENNReal.ofReal (g t) ≤
      ENNReal.ofReal (K * (sphereArea (m + 1))⁻¹) * radialCoshWeightMeasure m μ₁ μ₂ S :=
    (h1.trans (mul_le_mul_right ((mul_le_mul_right h_le _).trans_eq' (by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hs_pos.le),
        inv_mul_cancel₀ hs_pos.ne', ENNReal.ofReal_one, one_mul])) _)).trans_eq
      (by rw [← mul_assoc, ← ENNReal.ofReal_mul hK])
  have h2 := ENNReal.rpow_le_rpow hdiv (one_div_nonneg.mpr hp.le)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le),
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK (inv_nonneg.mpr hs_pos.le))
      (one_div_nonneg.mpr hp.le)] at h2

/-! ### 3. Question 4: Theorems 6.5–6.6, Example 6.7, and Erratum 3 -/

private lemma endpoint_two_mul_annulus_le {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ p ν₁ ν₂ c_lhs e_lhs C : ℝ} (hp : 0 < p) (hC : 0 < C) (hc_lhs : 0 < c_lhs)
    (h_rad : ∀ R : ℝ, 4 ≤ R → ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ Real.cosh b ≤ R ∧
      ∀ θ ∈ Ioo a b, ∀ t ∈ Ioo R (2 * R),
        c_lhs * R ^ (e_lhs - 1) ≤ Real.sinh θ ^ ν₁ * Real.cosh θ ^ ν₂ *
          (sphereArea k / Real.cosh θ ^ (α - 1) * (t ^ 2 - Real.cosh θ ^ 2) ^ (α / 2 - 1)))
    (hbd : ∀ {f : HypSpace m → ℝ}, IsRadialHyp f →
      MemWeightedLorentzHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f →
      eLpNorm (fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α f ξ) ∞
        (xiKMeasure m k hk) ≤
        ENNReal.ofReal C * weightedELorentzNormHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f) :
    e_lhs ≤ (μ₁ + μ₂ + (m : ℝ)) / p := by
  let K_wt : ℝ := max ((3 / 4 : ℝ) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2))
    ((4 : ℝ) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2)) * max 1 ((2 : ℝ) ^ μ₂)
  have hK_wt : 0 < K_wt := by positivity
  have hC_rhs : 0 < C * p * (sphereArea (m + 1) * K_wt) ^ (1 / p) :=
    mul_pos (mul_pos hC hp)
      (Real.rpow_pos_of_pos (mul_pos (sphereArea_pos (Nat.le_add_left 1 m)) hK_wt) _)
  refine exponent_le_of_forall_Ici_large hc_lhs hC_rhs fun R hR ↦ ?_
  have hR_pos : 0 < R := by linarith
  obtain ⟨a, b, ha0, hab, hbA, hker⟩ := h_rad R hR
  have hlhs : c_lhs * R ^ e_lhs ≤ (c_lhs * R ^ (e_lhs - 1)) * (2 * R - R) := le_of_eq (by
    rw [show (2 * R - R : ℝ) = R by ring, show e_lhs = (e_lhs - 1) + 1 by ring,
      Real.rpow_add_one hR_pos.ne']; ring)
  have hCW : K_wt * R ^ (μ₁ + μ₂ + (m : ℝ) - 1) * (2 * R - R) ≤
      K_wt * R ^ (μ₁ + μ₂ + (m : ℝ)) := le_of_eq (by
    rw [show (2 * R - R : ℝ) = R by ring, mul_assoc, ← Real.rpow_add_one hR_pos.ne']; ring)
  exact endpoint_annulus_scaled hk1 hk hp (by linarith) (by linarith : R < 2 * R) ha0 hab hbA
    (by positivity) hK_wt (Real.rpow_nonneg hR_pos.le _) hC hlhs hCW hker
    (fun t ht ↦ annulus_weight_upper_Ioo_two_mul hR ht) hbd |>.trans_eq (by
      congr 1; rw [← Real.rpow_mul hR_pos.le, mul_one_div])

/-- Large-annulus necessity bound `ν₁ + ν₂ ≤ (μ₁ + μ₂ + m) / p`. -/
theorem sum_nu_le_of_endpoint_large_annulus {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ p ν₁ ν₂ C : ℝ} (hα : 1 ≤ α) (hp : 0 < p) (hC : 0 < C)
    (hbd : ∀ {f : HypSpace m → ℝ}, IsRadialHyp f →
      MemWeightedLorentzHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f →
      eLpNorm (fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α f ξ) ∞
        (xiKMeasure m k hk) ≤
        ENNReal.ofReal C * weightedELorentzNormHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f) :
    ν₁ + ν₂ ≤ (μ₁ + μ₂ + (m : ℝ)) / p := by
  have hsk := sphereArea_pos hk1
  let c_lhs : ℝ := min ((Real.sqrt 3 / 4) ^ ν₁) ((3 / 4 : ℝ) ^ ν₁) *
    min ((1 / 2 : ℝ) ^ ν₂) ((3 / 4 : ℝ) ^ ν₂) * sphereArea k *
    min ((7 / 16 : ℝ) ^ (α / 2 - 1)) ((4 : ℝ) ^ (α / 2 - 1))
  refine endpoint_two_mul_annulus_le hk1 hk hp hC (c_lhs := c_lhs) (e_lhs := ν₁ + ν₂)
    (by positivity) (fun R hR ↦ ?_) hbd
  have hR_pos : 0 < R := by linarith
  refine ⟨Real.arcosh (1 / 2 * R), Real.arcosh (3 / 4 * R), Real.arcosh_nonneg (by linarith),
    (Real.arcosh_lt_arcosh (by linarith) (by linarith)).mpr (by linarith),
    by rw [Real.cosh_arcosh (by linarith)]; linarith, fun θ hθ t ht ↦ ?_⟩
  obtain ⟨hcosh_lo, hcosh_hi⟩ := cosh_mem_Ioo_of_mem_arcosh (by linarith) (by linarith) hθ
  have hcp := Real.cosh_pos θ
  have hsp : 0 < Real.sinh θ :=
    Real.sinh_pos_iff.mpr (lt_of_le_of_lt (Real.arcosh_nonneg (by linarith)) hθ.1)
  have hsinh_lo : (Real.sqrt 3 / 4) * R ≤ Real.sinh θ := by
    have hsq : ((Real.sqrt 3 / 4) * R) ^ 2 ≤ Real.sinh θ ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
      nlinarith [Real.cosh_sq_sub_sinh_sq θ, hcosh_lo]
    nlinarith [Real.sqrt_nonneg 3, hsp.le]
  have hkl := kernel_lower_of_bounds hk1 θ t hα (ν₁ := ν₁) (ν₂ := ν₂)
    (Real.sqrt 3 / 4 * R) (3 / 4 * R) (1 / 2 * R) (3 / 4 * R) (7 / 16 * R ^ 2) (4 * R ^ 2)
    (by positivity) (by positivity) (by positivity)
    ⟨hsinh_lo, by nlinarith [Real.cosh_sq_sub_sinh_sq θ, hcosh_hi, hsp]⟩
    ⟨hcosh_lo.le, hcosh_hi.le⟩
    ⟨by nlinarith [ht.1, hcosh_hi, hcp, hR_pos], by nlinarith [ht.1, ht.2, hR_pos, hcp]⟩
  have hm1 := mul_min_rpow_le_min (a := Real.sqrt 3 / 4) (b := (3 / 4 : ℝ)) (s := ν₁)
    (by positivity) (by norm_num) hR_pos.le
  have hm2 := mul_min_rpow_le_min (a := (1 / 2 : ℝ)) (b := (3 / 4 : ℝ)) (s := ν₂)
    (by norm_num) (by norm_num) hR_pos.le
  have hm3 := mul_min_rpow_le_min (a := (7 / 16 : ℝ)) (b := (4 : ℝ)) (s := α / 2 - 1)
    (by norm_num) (by norm_num) (sq_nonneg R)
  have hinv : R ^ (1 - α) ≤ ((3 / 4 : ℝ) * R) ^ (1 - α) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hcomb : R ^ (ν₁ + ν₂ - 1) = R ^ ν₁ * R ^ ν₂ * R ^ (1 - α) * (R ^ 2) ^ (α / 2 - 1) := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le, ← Real.rpow_add hR_pos,
      ← Real.rpow_add hR_pos, ← Real.rpow_add hR_pos]; congr 1; ring
  calc c_lhs * R ^ (ν₁ + ν₂ - 1)
      = (min ((Real.sqrt 3 / 4) ^ ν₁) ((3 / 4 : ℝ) ^ ν₁) * R ^ ν₁) *
          (min ((1 / 2 : ℝ) ^ ν₂) ((3 / 4 : ℝ) ^ ν₂) * R ^ ν₂) *
          (sphereArea k * R ^ (1 - α) *
            (min ((7 / 16 : ℝ) ^ (α / 2 - 1)) ((4 : ℝ) ^ (α / 2 - 1)) *
              (R ^ 2) ^ (α / 2 - 1))) := by dsimp [c_lhs]; rw [hcomb]; ring
    _ ≤ _ := (mul_le_mul (mul_le_mul hm1 hm2 (by positivity) (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_left hinv hsk.le) hm3 (by positivity) (by positivity))
          (by positivity) (by positivity)).trans hkl

/-- Necessary upper bound `ν ≤ (μ₁ + μ₂ + m) / p` for weighted Lorentz-to-`L^∞` radial endpoint
boundedness with `ν₁ = 0` into any nontrivial real Banach space `E`. -/
theorem endpoint1Necessary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ p ν : ℝ} (hα : 1 ≤ α) (hp : 0 < p)
    (hbd : Endpoint1Bound E m k hk1 hk α μ₁ μ₂ p ν) :
    ν ≤ (μ₁ + μ₂ + (m : ℝ)) / p := by
  obtain ⟨C, hC, hbdE⟩ := (endpoint1Bound_def ..).mp hbd
  simpa using sum_nu_le_of_endpoint_large_annulus hk1 hk hα hp hC
    (fun hf_rad hf_lor ↦ endpointBound_real_of_banach hbdE hf_rad hf_lor)

/-- Necessity of `1 ≤ p` for weighted Lorentz-to-`L^∞` radial endpoint boundedness with `ν₁ = 0`,
proved by testing short annuli `Ioo 2 (2 + δ)` (`δ → 0⁺`) against
`distOriginXiK ξ ∈ Ioo (arcosh (3/2)) (arcosh (7/4))`. -/
theorem one_le_p_of_endpoint1Bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ p ν : ℝ} (hα : 1 ≤ α) (hp : 0 < p)
    (hbd : Endpoint1Bound E m k hk1 hk α μ₁ μ₂ p ν) : 1 ≤ p := by
  obtain ⟨C, hC, hbdE⟩ := (endpoint1Bound_def ..).mp hbd
  have hbd : ∀ {f : HypSpace m → ℝ}, IsRadialHyp f →
      MemWeightedLorentzHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f →
      eLpNorm (fun ξ ↦ xiKWeight 0 ν ξ • weightedKPlaneTransform hk1 α f ξ) ∞
        (xiKMeasure m k hk) ≤
        ENNReal.ofReal C * weightedELorentzNormHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f :=
    fun hf_rad hf_lor ↦ endpointBound_real_of_banach hbdE hf_rad hf_lor
  let e : ℝ := (μ₁ + (m : ℝ)) / 2 - 1 / 2
  let C_wt : ℝ := max ((3 : ℝ) ^ e) ((5 : ℝ) ^ e) * max ((2 : ℝ) ^ μ₂) ((9 / 4 : ℝ) ^ μ₂)
  have hC_wt : 0 < C_wt := by positivity
  have hsk := sphereArea_pos hk1; have hsm := sphereArea_pos (Nat.le_add_left 1 m)
  let c_lhs : ℝ := min ((3 / 2 : ℝ) ^ ν) ((7 / 4 : ℝ) ^ ν) * sphereArea k *
    (7 / 4 : ℝ) ^ (1 - α) * min ((15 / 16 : ℝ) ^ (α / 2 - 1)) ((45 / 16 : ℝ) ^ (α / 2 - 1))
  have hc_lhs : 0 < c_lhs := by positivity
  have h1p : (1 / p : ℝ) ≤ 1 :=
    exponent_le_of_forall_Ioo_small hc_lhs
      (mul_pos (mul_pos hC hp) (Real.rpow_pos_of_pos (mul_pos hsm hC_wt) (1 / p)))
      fun δ hδ ↦ by
    have ha0 : 0 ≤ Real.arcosh (3 / 2) := Real.arcosh_nonneg (by norm_num)
    have hab : Real.arcosh (3 / 2) < Real.arcosh (7 / 4) :=
      (Real.arcosh_lt_arcosh (by norm_num) (by norm_num)).mpr (by norm_num)
    have hker : ∀ θ ∈ Ioo (Real.arcosh (3 / 2)) (Real.arcosh (7 / 4)), ∀ t ∈ Ioo 2 (2 + δ),
        c_lhs ≤ Real.sinh θ ^ (0 : ℝ) * Real.cosh θ ^ ν *
          (sphereArea k / Real.cosh θ ^ (α - 1) * (t ^ 2 - Real.cosh θ ^ 2) ^ (α / 2 - 1)) := by
      intro θ hθ t ht
      obtain ⟨hc_lo, hc_hi⟩ := cosh_mem_Ioo_of_mem_arcosh (by norm_num) (by norm_num) hθ
      have hsp : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr (ha0.trans_lt hθ.1)
      have hcp := Real.cosh_pos θ
      have hkl := kernel_lower_of_bounds hk1 θ t hα (ν₁ := (0 : ℝ)) (ν₂ := ν)
        1 (3 / 2) (3 / 2) (7 / 4) (15 / 16) (45 / 16) one_pos (by norm_num) (by norm_num)
        ⟨by nlinarith [Real.cosh_sq_sub_sinh_sq θ, hsp, hc_lo],
          by nlinarith [Real.cosh_sq_sub_sinh_sq θ, hsp, hc_hi]⟩
        ⟨hc_lo.le, hc_hi.le⟩
        ⟨by nlinarith [ht.1, hc_hi, hcp], by nlinarith [ht.1, ht.2, hδ.1, hδ.2, hc_lo, hcp]⟩
      rw [Real.one_rpow, Real.rpow_zero, min_self, one_mul] at hkl
      exact (le_of_eq (by dsimp [c_lhs]; ring)).trans hkl
    have hwt : ∀ t ∈ Ioo 2 (2 + δ), (t ^ 2 - 1) ^ e * t ^ μ₂ ≤ C_wt := fun t ht ↦
      rpow_sq_sub_one_mul_le (by norm_num) (by norm_num)
        ⟨by nlinarith [ht.1], by nlinarith [ht.1, ht.2, hδ.2]⟩
        ⟨by linarith [ht.1], by linarith [ht.2, hδ.2]⟩
    exact endpoint_annulus_scaled hk1 hk hp (by norm_num) (by linarith [hδ.1]) ha0 hab
      (by rw [Real.cosh_arcosh (by norm_num)]; norm_num) hC_wt hC_wt hδ.1.le hC
      (V := δ) (L := c_lhs * δ ^ (1 : ℝ))
      (by rw [Real.rpow_one, add_sub_cancel_left]) (by rw [add_sub_cancel_left]) hker hwt hbd
  rwa [one_div_le hp one_pos, div_one] at h1p

/-- Necessity of `1 - μ₂ ≤ p` for weighted Lorentz-to-`L^∞` radial endpoint boundedness with
`ν₁ = 0`, proved by testing large annuli `Ioo R (2 * R)` (`R → ∞`) against fixed
`distOriginXiK ξ ∈ Ioo (arcosh (3/2)) (arcosh 2)`. -/
theorem one_sub_mu2_le_p_of_endpoint1Bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ p ν : ℝ} (hα : 1 ≤ α) (hp : 0 < p) (hp_eq : p = (μ₁ + ((m + 1 : ℕ) : ℝ)) / α)
    (hbd : Endpoint1Bound E m k hk1 hk α μ₁ μ₂ p ν) : 1 - μ₂ ≤ p := by
  obtain ⟨C, hC, hbdE⟩ := (endpoint1Bound_def ..).mp hbd
  have hbd : ∀ {f : HypSpace m → ℝ}, IsRadialHyp f →
      MemWeightedLorentzHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f →
      eLpNorm (fun ξ ↦ xiKWeight 0 ν ξ • weightedKPlaneTransform hk1 α f ξ) ∞
        (xiKMeasure m k hk) ≤
        ENNReal.ofReal C * weightedELorentzNormHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f :=
    fun hf_rad hf_lor ↦ endpointBound_real_of_banach hbdE hf_rad hf_lor
  have hsk := sphereArea_pos hk1
  let c_lhs : ℝ := min ((3 / 2 : ℝ) ^ ν) ((2 : ℝ) ^ ν) * sphereArea k * (2 : ℝ) ^ (1 - α) *
    min ((3 / 4 : ℝ) ^ (α / 2 - 1)) ((4 : ℝ) ^ (α / 2 - 1))
  have hα_le : α - 1 ≤ (μ₁ + μ₂ + (m : ℝ)) / p := by
    refine endpoint_two_mul_annulus_le hk1 hk hp hC (c_lhs := c_lhs) (e_lhs := α - 1)
      (by positivity) (fun R hR ↦ ?_) hbd
    have hR_pos : 0 < R := by linarith
    refine ⟨Real.arcosh (3 / 2), Real.arcosh 2, Real.arcosh_nonneg (by norm_num),
      (Real.arcosh_lt_arcosh (by norm_num) (by norm_num)).mpr (by norm_num),
      by rw [Real.cosh_arcosh (by norm_num)]; linarith, fun θ hθ t ht ↦ ?_⟩
    obtain ⟨hc_lo, hc_hi⟩ := cosh_mem_Ioo_of_mem_arcosh (by norm_num) (by norm_num) hθ
    have hcp := Real.cosh_pos θ
    have hsp : 0 < Real.sinh θ :=
      Real.sinh_pos_iff.mpr (lt_of_le_of_lt (Real.arcosh_nonneg (by norm_num)) hθ.1)
    have hkl := kernel_lower_of_bounds hk1 θ t hα (ν₁ := (0 : ℝ)) (ν₂ := ν)
      1 2 (3 / 2) 2 (3 / 4 * R ^ 2) (4 * R ^ 2) one_pos (by norm_num) (by positivity)
      ⟨by nlinarith [Real.cosh_sq_sub_sinh_sq θ, hsp, hc_lo],
        by nlinarith [Real.cosh_sq_sub_sinh_sq θ, hsp, hc_hi]⟩
      ⟨hc_lo.le, hc_hi.le⟩
      ⟨by nlinarith [ht.1, hc_hi, hcp, hR, hR_pos], by nlinarith [ht.1, ht.2, hR_pos, hcp]⟩
    have hm3 := mul_min_rpow_le_min (a := (3 / 4 : ℝ)) (b := (4 : ℝ)) (s := α / 2 - 1)
      (by norm_num) (by norm_num) (sq_nonneg R)
    rw [Real.one_rpow, Real.rpow_zero, min_self, one_mul] at hkl
    refine ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm3 (by positivity))
      (by positivity)).trans hkl).trans_eq' (by
      dsimp [c_lhs]; rw [show R ^ (α - 1 - 1) = (R ^ 2) ^ (α / 2 - 1) by
        rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR_pos.le]; congr 1; ring]; ring)
  have hmul : (α - 1) * p ≤ μ₁ + μ₂ + (m : ℝ) := (le_div_iff₀ hp).mp hα_le
  have hpa : p * α = μ₁ + (m : ℝ) + 1 := by
    have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    rw [hp_eq, hm1, div_mul_cancel₀ _ (by linarith)]; ring
  linarith

private lemma endpoint1_far_zone_bound {m k : ℕ} (hk1 : 1 ≤ k)
    {α μ₁ μ₂ p ν : ℝ} (hα : 1 ≤ α) (hμ : α - ((m + 1 : ℕ) : ℝ) < μ₁ + μ₂)
    (hp_eq : p = (μ₁ + ((m + 1 : ℕ) : ℝ)) / α) (hp1 : 1 ≤ p) (hpa : 2 ≤ p * α)
    (hpmu : 1 - μ₂ ≤ p) (hν : ν ≤ (μ₁ + μ₂ + (m : ℝ)) / p) :
    ∃ C_far : ℝ, 0 < C_far ∧ ∀ (S : Set ℝ), MeasurableSet S → S ⊆ Ioi 1 →
      ∀ h : ℝ, 0 < h →
        ENNReal.ofReal (Real.sinh h ^ (0 : ℝ) * Real.cosh h ^ ν) *
          (ENNReal.ofReal (sphereArea k / Real.cosh h ^ (α - 1)) *
            ∫⁻ t in S ∩ Ici (2 * Real.cosh h),
              ENNReal.ofReal ((t ^ 2 - Real.cosh h ^ 2) ^ (α / 2 - 1))) ≤
          ENNReal.ofReal C_far * (radialCoshWeightMeasure m μ₁ μ₂ S) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hpa_eq : p * α = μ₁ + (m : ℝ) + 1 := by
    rw [hp_eq, hm1, div_mul_cancel₀ _ (by linarith)]; ring
  let K_wt : ℝ := max 1 ((3 / 4 : ℝ) ^ (-((μ₁ + (m : ℝ)) / 2 - 1 / 2)))
  have hK_wt : 0 < K_wt := by positivity
  have hsk := sphereArea_pos hk1; have hsm := sphereArea_pos (Nat.le_add_left 1 m)
  rcases eq_or_lt_of_le hα with rfl | hα1
  · have hδ : 0 < μ₁ + μ₂ + (m : ℝ) := by linarith [hm1]
    have hp_gt1 : 1 < p := by linarith
    have hp1_ne : p - 1 ≠ 0 := (sub_pos.mpr hp_gt1).ne'
    let δ : ℝ := μ₁ + μ₂ + (m : ℝ); let q : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate q := Real.holderConjugate_iff.mpr
      ⟨hp_gt1, by dsimp [q]; field_simp [hp1_ne]; ring⟩
    let C_q : ℝ := ((p - 1) / δ) ^ ((p - 1) / p)
    let C_far : ℝ := sphereArea k * (3 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) *
      (K_wt * (sphereArea (m + 1))⁻¹) ^ (1 / p) * C_q
    refine ⟨C_far, by positivity, fun S hS _ h _ ↦ ?_⟩
    set c := Real.cosh h
    have hc1 : 1 ≤ c := Real.one_le_cosh h; have hc_pos : 0 < c := by linarith
    let B : Set ℝ := S ∩ Ici (2 * c); have hB : MeasurableSet B := hS.inter measurableSet_Ici
    have hB1 : B ⊆ Ioi 1 := fun _ ⟨_, ht⟩ ↦ lt_of_lt_of_le (by linarith) ht
    let f : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ ((δ - 1) / p))
    let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (t ^ (-1 - (δ - 1) / p))
    have hf_m : Measurable f := (measurable_id.pow_const _).ennreal_ofReal
    have hg_m : Measurable g := (measurable_id.pow_const _).ennreal_ofReal
    have hker : ∫⁻ t in B, ENNReal.ofReal ((t ^ 2 - c ^ 2) ^ (-(1 / 2 : ℝ))) ≤
        ENNReal.ofReal ((3 / 4 : ℝ) ^ (-(1 / 2 : ℝ))) * ∫⁻ t in B, (f * g) t := by
      rw [← lintegral_const_mul _ (hf_m.mul hg_m)]
      refine setLIntegral_mono' hB fun t ⟨_, (ht : 2 * c ≤ t)⟩ ↦ ?_
      have ht_pos : 0 < t := by linarith
      have hsq : (t ^ 2 - c ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (3 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) * t⁻¹ :=
        (Real.rpow_le_rpow_of_nonpos (x := (3 / 4 : ℝ) * t ^ 2) (y := t ^ 2 - c ^ 2)
          (by positivity) (by nlinarith) (by norm_num)).trans_eq (by
            rw [Real.mul_rpow (by norm_num) (sq_nonneg t), ← Real.rpow_natCast t 2,
              ← Real.rpow_mul ht_pos.le, show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num,
              Real.rpow_neg_one])
      rw [← show ENNReal.ofReal t⁻¹ = (f * g) t by
          simp only [Pi.mul_apply, f, g]
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_add ht_pos,
            show (δ - 1) / p + (-1 - (δ - 1) / p) = -1 by ring, Real.rpow_neg_one],
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hsq
    have hLp : (∫⁻ t in B, f t ^ p) ^ (1 / p) ≤
        ENNReal.ofReal ((K_wt * (sphereArea (m + 1))⁻¹) ^ (1 / p)) *
          (radialCoshWeightMeasure m μ₁ μ₂ S) ^ (1 / p) := by
      rw [setLIntegral_congr_fun hB fun t ⟨_, (ht : 2 * c ≤ t)⟩ ↦ show f t ^ p =
          ENNReal.ofReal (t ^ (δ - 1)) by
        have ht_pos : 0 < t := by linarith
        dsimp [f]; rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ht_pos.le _) hp_pos.le,
          ← Real.rpow_mul ht_pos.le, div_mul_cancel₀ _ hp_pos.ne']]
      exact lintegral_ofReal_rpow_le_radialCoshWeight hp_pos hK_wt.le hS hB inter_subset_left hB1
        fun t ⟨_, (ht : 2 * c ≤ t)⟩ ↦ radial_weight_lower_of_two_le (by linarith)
    have hLq : (∫⁻ t in B, g t ^ q) ^ (1 / q) ≤ ENNReal.ofReal (C_q * c ^ (-δ / p)) := by
      have h1q : 1 / q = (p - 1) / p := by dsimp [q]; field_simp [hp_pos.ne', hp1_ne]
      have hgq : ∫⁻ t in B, g t ^ q ≤
          ∫⁻ t in Ioi c, ENNReal.ofReal (t ^ (-1 - δ / (p - 1))) := by
        refine (setLIntegral_mono' hB fun t ⟨_, (ht : 2 * c ≤ t)⟩ ↦ ?_).trans
          (lintegral_mono_set fun _ ⟨_, ht⟩ ↦ lt_of_lt_of_le (by linarith) ht)
        have ht_pos : 0 < t := by linarith
        dsimp [g]
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ht_pos.le _) (by positivity),
          ← Real.rpow_mul ht_pos.le, show (-1 - (δ - 1) / p) * q = -1 - δ / (p - 1) by
            dsimp [q]; field_simp [hp_pos.ne', hp1_ne]; ring]
      rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by
        have := div_pos hδ (sub_pos.mpr hp_gt1); linarith) hc_pos] at hgq
      have hpow := ENNReal.rpow_le_rpow hgq (one_div_nonneg.mpr hpq.symm.pos.le)
      rw [show -c ^ (-1 - δ / (p - 1) + 1) / (-1 - δ / (p - 1) + 1) =
          ((p - 1) / δ) * c ^ (-δ / (p - 1)) by
        rw [show -1 - δ / (p - 1) + 1 = -(δ / (p - 1)) by ring]; field_simp [hδ.ne', hp1_ne],
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hpq.symm.pos.le),
        h1q, Real.mul_rpow (by positivity) (Real.rpow_nonneg hc_pos.le _),
        ← Real.rpow_mul hc_pos.le,
        show (-δ / (p - 1)) * ((p - 1) / p) = -δ / p by field_simp [hp_pos.ne', hp1_ne]] at hpow
      rwa [h1q]
    have hker_int : ∫⁻ t in B, (f * g) t ≤
        ENNReal.ofReal ((K_wt * (sphereArea (m + 1))⁻¹) ^ (1 / p) * (C_q * c ^ (-δ / p))) *
          (radialCoshWeightMeasure m μ₁ μ₂ S) ^ (1 / p) :=
      ((ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B) hpq hf_m.aemeasurable
        hg_m.aemeasurable).trans (mul_le_mul hLp hLq zero_le zero_le)).trans_eq (by
        rw [mul_assoc, mul_comm ((radialCoshWeightMeasure m μ₁ μ₂ S) ^ (1 / p)), ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)])
    have hcomb : c ^ ν * sphereArea k * (3 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((K_wt * (sphereArea (m + 1))⁻¹) ^ (1 / p) * (C_q * c ^ (-δ / p))) ≤ C_far := by
      have hc_pow : c ^ ν * c ^ (-δ / p) ≤ 1 := by
        rw [← Real.rpow_add hc_pos]
        exact Real.rpow_le_one_of_one_le_of_nonpos hc1 (by rw [neg_div]; dsimp [δ]; linarith)
      exact (mul_le_mul_of_nonneg_left hc_pow (by positivity : 0 ≤ C_far)).trans_eq'
        (by dsimp [C_far]; ring) |>.trans_eq (mul_one _)
    rw [Real.rpow_zero, one_mul, sub_self, Real.rpow_zero, div_one,
      show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num]
    exact (mul_le_mul_right (mul_le_mul_right (hker.trans
      (mul_le_mul_right hker_int _)) _) _).trans (ofReal_mul_rpow_combine
      (Real.rpow_nonneg hc_pos.le _) (sphereArea_nonneg k) (by positivity) hcomb _)
  · have := sub_pos.mpr hα1
    let C_far : ℝ := sphereArea k * max 1 ((3 / 4 : ℝ) ^ (α / 2 - 1)) * (1 / (α - 1) + 1) *
      (K_wt * (sphereArea (m + 1))⁻¹) ^ (1 / p)
    refine ⟨C_far, by positivity, fun S hS _ h _ ↦ ?_⟩
    set c := Real.cosh h
    have hc1 : 1 ≤ c := Real.one_le_cosh h; have hc_pos : 0 < c := by linarith
    let B : Set ℝ := S ∩ Ici (2 * c); have hB : MeasurableSet B := hS.inter measurableSet_Ici
    have hB1 : B ⊆ Ioi 1 := fun _ ⟨_, ht⟩ ↦ lt_of_lt_of_le (by linarith) ht
    have hpt : (∫⁻ t in B, ENNReal.ofReal (t ^ (p * (α - 1) - 1))) ^ (1 / p) ≤
        ENNReal.ofReal (c ^ ((1 - p - μ₂) / p) * (K_wt * (sphereArea (m + 1))⁻¹) ^ (1 / p)) *
          (radialCoshWeightMeasure m μ₁ μ₂ S) ^ (1 / p) := by
      rw [← show (c ^ (1 - p - μ₂) * K_wt * (sphereArea (m + 1))⁻¹) ^ (1 / p) =
          c ^ ((1 - p - μ₂) / p) * (K_wt * (sphereArea (m + 1))⁻¹) ^ (1 / p) by
        rw [mul_assoc, Real.mul_rpow (Real.rpow_nonneg hc_pos.le _) (by positivity),
          ← Real.rpow_mul hc_pos.le, mul_one_div]]
      refine lintegral_ofReal_rpow_le_radialCoshWeight hp_pos (by positivity) hS hB
        inter_subset_left hB1 fun t ⟨_, (ht : 2 * c ≤ t)⟩ ↦ ?_
      have ht_pos : 0 < t := by linarith
      have hcz : t ^ (1 - p - μ₂) ≤ c ^ (1 - p - μ₂) :=
        Real.rpow_le_rpow_of_nonpos hc_pos (by linarith) (by linarith)
      exact ((mul_le_mul hcz (radial_weight_lower_of_two_le (by linarith))
          (Real.rpow_nonneg ht_pos.le _) (Real.rpow_nonneg hc_pos.le _)).trans_eq
        (by ring)).trans_eq' (by rw [← Real.rpow_add ht_pos]; congr 1; linarith)
    have hcomb : c ^ ν * (sphereArea k * max 1 ((3 / 4 : ℝ) ^ (α / 2 - 1)) *
          (1 / (α - 1) + 1)) * c ^ (1 - α) *
        (c ^ ((1 - p - μ₂) / p) * (K_wt * (sphereArea (m + 1))⁻¹) ^ (1 / p)) ≤ C_far := by
      have hc_pow : c ^ ν * c ^ (1 - α) * c ^ ((1 - p - μ₂) / p) ≤ 1 := by
        have hmul : p * (ν + (1 - α) + (1 - p - μ₂) / p) ≤ 0 := by
          rw [mul_add, mul_div_cancel₀ _ hp_pos.ne']; linarith [(le_div_iff₀ hp_pos).mp hν]
        rw [← Real.rpow_add hc_pos, ← Real.rpow_add hc_pos]
        exact Real.rpow_le_one_of_one_le_of_nonpos hc1 (by nlinarith)
      exact (mul_le_mul_of_nonneg_left hc_pow (by positivity : 0 ≤ C_far)).trans_eq'
        (by dsimp [C_far]; ring) |>.trans_eq (mul_one _)
    rw [Real.rpow_zero, one_mul]
    have hfar_pt := (endpoint_far_zone_rpow_bound (k := k) hα1 hp1 hS).trans
      (mul_le_mul_right hpt _)
    rw [mul_assoc _ (ENNReal.ofReal (c ^ (1 - α)))] at hfar_pt
    exact (mul_le_mul_right hfar_pt _).trans (ofReal_mul_rpow_combine
      (Real.rpow_nonneg hc_pos.le _) (by positivity) (Real.rpow_nonneg hc_pos.le _) hcomb _)

/-- Banach-space sufficiency for weighted Lorentz-to-`L^∞` radial endpoint boundedness with
`ν₁ = 0`: under `α ≥ 1`, `μ₁ + μ₂ > α - (m + 1)`, `p = (μ₁ + (m + 1)) / α`, and sharp conditions
`1 ≤ p`, `2 ≤ p * α`, `1 - μ₂ ≤ p`, `ν ≤ (μ₁ + μ₂ + m) / p`, `R_α` maps radial
`L^{p,1}_{μ₁, μ₂}(ℍ^{m+1}; E)` boundedly into `L^∞_{0, ν}(Ξ_k(ℍ^{m+1}); E)`. -/
theorem endpoint1Sufficient_banach {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ p ν : ℝ} (hα : 1 ≤ α) (hμ : α - ((m + 1 : ℕ) : ℝ) < μ₁ + μ₂)
    (hp_eq : p = (μ₁ + ((m + 1 : ℕ) : ℝ)) / α)
    (hp1 : 1 ≤ p) (hpa : 2 ≤ p * α) (hpmu : 1 - μ₂ ≤ p) (hν : ν ≤ (μ₁ + μ₂ + (m : ℝ)) / p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : HypSpace m → E}, IsRadialHyp f →
        MemWeightedLorentzHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f →
        eLpNorm (fun ξ ↦ xiKWeight 0 ν ξ • weightedKPlaneTransform hk1 α f ξ) ∞
          (xiKMeasure m k hk) ≤
          ENNReal.ofReal C * weightedELorentzNormHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have hpa_eq : p * α = μ₁ + (m : ℝ) + 1 := by
    rw [hp_eq, hm1, div_mul_cancel₀ _ (by linarith)]; ring
  obtain ⟨C_far, hC_far, hfar⟩ := endpoint1_far_zone_bound hk1 hα hμ hp_eq hp1 hpa hpmu hν
  have hsk := sphereArea_pos hk1; have hsm := sphereArea_pos (Nat.le_add_left 1 m)
  let C_near : ℝ := sphereArea k * max ((2 : ℝ) ^ (α / 2 - 1)) ((3 : ℝ) ^ (α / 2 - 1)) *
    (2 / α + 1) * (max 1 ((2 : ℝ) ^ (-μ₂)) * (sphereArea (m + 1))⁻¹) ^ (1 / p)
  have hC_near : 0 < C_near := by positivity
  refine ⟨(4 / p) * (C_near + C_far), by positivity, fun hf_rad hf_lor ↦ ?_⟩
  refine eLpNorm_top_weightedKPlaneTransform_le_of_radial_indicator_bound hk1 hk hp_pos
    (fun S hS hS1 _ h hh ↦ ?_) hf_rad hf_lor
  set c := Real.cosh h
  have hc1 : 1 ≤ c := Real.one_le_cosh h; have hc_pos : 0 < c := by linarith
  rw [setLIntegral_Ioi_split_two_mul hc_pos hS, mul_add, mul_add]
  have hnear : ENNReal.ofReal (Real.sinh h ^ (0 : ℝ) * c ^ ν) *
      (ENNReal.ofReal (sphereArea k / c ^ (α - 1)) *
        ∫⁻ t in S ∩ Ioo c (2 * c), ENNReal.ofReal ((t ^ 2 - c ^ 2) ^ (α / 2 - 1))) ≤
      ENNReal.ofReal C_near * (radialCoshWeightMeasure m μ₁ μ₂ S) ^ (1 / p) := by
    let A := S ∩ Ioo c (2 * c); have hA : MeasurableSet A := hS.inter measurableSet_Ioo
    have hnb := endpoint_near_zone_bound (k := k) (h := h) (by linarith : 0 < α) hp1 hS
    have h_in : ENNReal.ofReal (c ^ ν) *
        (ENNReal.ofReal c⁻¹ * ∫⁻ t in A, ENNReal.ofReal ((t / c - 1) ^ (p * α / 2 - 1))) ^
          (1 / p) ≤
        ENNReal.ofReal ((max 1 ((2 : ℝ) ^ (-μ₂)) * (sphereArea (m + 1))⁻¹) ^ (1 / p)) *
          (radialCoshWeightMeasure m μ₁ μ₂ S) ^ (1 / p) := by
      rw [ofReal_rpow_mul_rpow_inv hc_pos.le hp_pos, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hc_pos.le _),
        ← lintegral_const_mul _ (by fun_prop : Measurable fun t : ℝ ↦
          ENNReal.ofReal ((t / c - 1) ^ (p * α / 2 - 1))),
        setLIntegral_congr_fun hA fun _ _ ↦ by rw [← ENNReal.ofReal_mul (by positivity)]]
      refine lintegral_ofReal_rpow_le_radialCoshWeight hp_pos (by positivity) hS hA
        inter_subset_left (fun _ ⟨_, ht⟩ ↦ hc1.trans_lt ht.1)
        fun t ⟨_, (htc : c < t), (ht2c : t < 2 * c)⟩ ↦ ?_
      have ht_pos : 0 < t := hc_pos.trans htc
      have ht2_nn : 0 ≤ t ^ 2 - 1 := by nlinarith
      have hsub_le : t / c - 1 ≤ (t ^ 2 - 1) / c ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hc_pos),
          show (t / c - 1) * c ^ 2 = c * t - c ^ 2 by field_simp [hc_pos.ne']]; nlinarith
      have hpow_sub : (t / c - 1) ^ (p * α / 2 - 1) ≤
          c ^ (2 - p * α) * (t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) := by
        refine (Real.rpow_le_rpow (by rw [sub_nonneg, one_le_div hc_pos]; exact htc.le)
          hsub_le (by linarith)).trans_eq ?_
        rw [Real.div_rpow ht2_nn (sq_nonneg c), ← Real.rpow_natCast c 2,
          ← Real.rpow_mul hc_pos.le, div_eq_mul_inv, ← Real.rpow_neg hc_pos.le, mul_comm]
        congr 1; · (congr 1; ring)
        · congr 1; linarith
      have htmu : 1 ≤ max 1 ((2 : ℝ) ^ (-μ₂)) * c ^ (-μ₂) * t ^ μ₂ :=
        (le_of_eq (by rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero])).trans
          ((mul_le_mul_of_nonneg_right (rpow_le_max_rpow_mul one_pos hc_pos (by linarith) ht2c.le
            (s := -μ₂) |>.trans_eq (by rw [Real.one_rpow]))
            (Real.rpow_nonneg ht_pos.le _)).trans_eq (by ring))
      have hc_comb : c ^ (p * ν) * c⁻¹ * c ^ (2 - p * α) * c ^ (-μ₂) ≤ 1 := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hc_pos, ← Real.rpow_add hc_pos,
          ← Real.rpow_add hc_pos]
        exact Real.rpow_le_one_of_one_le_of_nonpos hc1 (by linarith [(le_div_iff₀ hp_pos).mp hν])
      have hB' := mul_le_mul (mul_le_mul_of_nonneg_left hpow_sub
        (by positivity : 0 ≤ c ^ (p * ν) * c⁻¹)) htmu (by positivity)
        (mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg hc_pos.le _)
          (Real.rpow_nonneg ht2_nn _)))
      have hnn : 0 ≤ max 1 ((2 : ℝ) ^ (-μ₂)) *
          ((t ^ 2 - 1) ^ ((μ₁ + (m : ℝ)) / 2 - 1 / 2) * t ^ μ₂) :=
        mul_nonneg (by positivity) (mul_nonneg (Real.rpow_nonneg ht2_nn _)
          (Real.rpow_nonneg ht_pos.le _))
      nlinarith [hB', hc_comb, hnn]
    rw [Real.rpow_zero, one_mul]
    dsimp only [C_near]
    exact ((mul_le_mul_right hnb _).trans_eq (mul_left_comm _ _ _)).trans
      ((mul_le_mul_right h_in _).trans_eq
        (by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]))
  exact (add_le_add hnear (hfar S hS hS1 h hh)).trans_eq (by
    rw [← add_mul, ← ENNReal.ofReal_add hC_near.le hC_far.le])

/-- Sharp equivalence for weighted Lorentz-to-`L^∞` radial endpoint boundedness with `ν₁ = 0`:
for any nontrivial real Banach space `E`, `α ≥ 1`, `μ₁ + μ₂ > α - (m + 1)`, and
`p = (μ₁ + (m + 1)) / α > 0`, `Endpoint1Bound E` holds if and only if
`1 ≤ p ∧ 2 ≤ p * α ∧ 1 - μ₂ ≤ p ∧ ν ≤ (μ₁ + μ₂ + m) / p`. -/
theorem endpoint1Sufficient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ p ν : ℝ} (hα : 1 ≤ α) (hμ : α - ((m + 1 : ℕ) : ℝ) < μ₁ + μ₂)
    (hp : 0 < p) (hp_eq : p = (μ₁ + ((m + 1 : ℕ) : ℝ)) / α) :
    Endpoint1Bound E m k hk1 hk α μ₁ μ₂ p ν ↔
      1 ≤ p ∧ 2 ≤ p * α ∧ 1 - μ₂ ≤ p ∧ ν ≤ (μ₁ + μ₂ + (m : ℝ)) / p := by
  constructor
  · intro hbd
    have hpa : 2 ≤ p * α := by
      by_cases hα2 : α < 2
      · obtain ⟨C, hC, hbdE⟩ := (endpoint1Bound_def ..).mp hbd
        exact mul_two_le_of_endpoint_annulus hk1 hk hα hα2 hp hC
          (fun hf_rad hf_lor ↦ endpointBound_real_of_banach hbdE hf_rad hf_lor)
      · exact (by nlinarith [one_le_p_of_endpoint1Bound hk1 hk hα hp hbd] : 2 ≤ p * α)
    exact ⟨one_le_p_of_endpoint1Bound hk1 hk hα hp hbd, hpa,
      one_sub_mu2_le_p_of_endpoint1Bound hk1 hk hα hp hp_eq hbd,
      endpoint1Necessary hk1 hk hα hp hbd⟩
  · rintro ⟨hp1, hpa, hpmu, hν⟩
    exact (endpoint1Bound_def ..).mpr
      (endpoint1Sufficient_banach hk1 hk hα hμ hp_eq hp1 hpa hpmu hν)

/-- For `1 ≤ α < 2` and `0 < p` with `p * α < 2`, both radial endpoint bounds `Endpoint1Bound E`
and `Endpoint2Bound E` fail for every nontrivial real Banach space `E`. -/
theorem example6_7_fail_of_mul_lt_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ p ν ν₁ ν₂ : ℝ} (hα : 1 ≤ α) (hα2 : α < 2) (hp : 0 < p) (hpa : p * α < 2) :
    ¬ Endpoint1Bound E m k hk1 hk α μ₁ μ₂ p ν ∧
      ¬ Endpoint2Bound E m k hk1 hk α μ₁ μ₂ p ν₁ ν₂ :=
  ⟨fun hbd ↦ by
      obtain ⟨_, hC, hbdE⟩ := (endpoint1Bound_def ..).mp hbd
      exact hpa.not_ge (mul_two_le_of_endpoint_annulus hk1 hk hα hα2 hp hC
        (fun hf_rad hf_lor ↦ endpointBound_real_of_banach hbdE hf_rad hf_lor)),
    fun hbd ↦ by
      obtain ⟨_, hC, hbdE⟩ := (endpoint2Bound_def ..).mp hbd
      exact hpa.not_ge (mul_two_le_of_endpoint_annulus hk1 hk hα hα2 hp hC
        (fun hf_rad hf_lor ↦ endpointBound_real_of_banach hbdE hf_rad hf_lor))⟩

/-- Counterexample showing that for `1 < α < 2` and `1 < a < b < 2 * a`, the reversed concavity
inequality `(b - a) ^ (α - 1) ≤ b ^ (α - 1) - a ^ (α - 1)` is false (`α = 3/2, a = 2, b = 3`). -/
theorem example6_7_concavity_counterexample :
    ∃ α a b : ℝ, 1 < α ∧ α < 2 ∧ 1 < a ∧ a < b ∧ b < 2 * a ∧
      ¬ ((b - a) ^ (α - 1) ≤ b ^ (α - 1) - a ^ (α - 1)) := by
  refine ⟨3 / 2, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun hle ↦ ?_⟩
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, show (3 - 2 : ℝ) ^ (1 / 2 : ℝ) = 1 by norm_num,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hle
  have hsq : (1 + Real.sqrt 2) ^ 2 ≤ Real.sqrt 3 ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
  rw [Real.sq_sqrt (by norm_num)] at hsq
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]

/-- Counterexample witness showing `p * (α - 1) ≥ 1` is not necessary for `Endpoint1Bound E`:
at `m = 2, k = 1, α = 3/2, μ₁ = -3/5, μ₂ = 0, p = 8/5, ν = 3/4`, `p * (α - 1) = 4/5 < 1` yet
`Endpoint1Bound E` holds for every real normed space `E` (in particular `ℂ` and `ℝ`). -/
theorem erratum3_thm6_6_witness {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ (m k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ m) (α μ₁ μ₂ p ν : ℝ),
      1 ≤ α ∧ α < 2 ∧ α - ((m + 1 : ℕ) : ℝ) < μ₁ + μ₂ ∧ 0 < p ∧
        p = (μ₁ + ((m + 1 : ℕ) : ℝ)) / α ∧ p * (α - 1) < 1 ∧
        Endpoint1Bound E m k hk1 hk α μ₁ μ₂ p ν := by
  refine ⟨2, 1, by norm_num, by norm_num, 3 / 2, -3 / 5, 0, 8 / 5, 3 / 4,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact (endpoint1Bound_def ..).mpr
    (endpoint1Sufficient_banach (m := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- Counterexample witness showing that `α ≥ 1`, `μ₁ + μ₂ > α - (m + 1)`, and
`p = (μ₁ + (m + 1)) / α ≥ 1` do not imply `p > 1 - μ₂`, and when `p < 1 - μ₂` the bound
`Endpoint1Bound E` fails for every `ν` and every nontrivial real Banach space `E`. -/
theorem line1091_p_gt_one_sub_mu2_counterexample {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    ∃ (m k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ m) (α μ₁ μ₂ p : ℝ),
      1 ≤ α ∧ α - ((m + 1 : ℕ) : ℝ) < μ₁ + μ₂ ∧ 1 ≤ p ∧
        p = (μ₁ + ((m + 1 : ℕ) : ℝ)) / α ∧ p < 1 - μ₂ ∧
        ∀ ν : ℝ, ¬ Endpoint1Bound E m k hk1 hk α μ₁ μ₂ p ν := by
  refine ⟨2, 1, by norm_num, by norm_num, 2, 2, -2, 5 / 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun ν hbd ↦ ?_⟩
  have h1 := ((endpoint1Sufficient (E := E) (m := 2) (k := 1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mp hbd).2.2.1
  norm_num at h1

end Papers.arxiv_2610_39502

end
