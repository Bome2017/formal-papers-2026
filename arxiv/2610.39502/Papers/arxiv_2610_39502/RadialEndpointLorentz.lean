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

public import Papers.arxiv_2610_39502.RadialEndpoint1

/-!
# Endpoint Question 5 Weighted Lorentz–`L^∞` Estimates for Radial Functions (`§6`)

This module formalizes Question 5 (Theorems 6.8–6.9) and Question 5 Erratum 3 from
Section 6 (`\label{EndPointEstimateSection}`, lines 1169–1353) of Datta, Deshmukh, and Kumar
(`arXiv:2610.39502v1`), under standard Lean axioms (Question 4 and Example 6.7 live in
`RadialEndpoint1`):

1. **Theorem 6.8**: `endpoint2Necessary`.
2. **Theorem 6.9**: `endpoint2Sufficient_banach` and
   `endpoint2Sufficient`.
3. **Erratum 3 witness**: `erratum3_thm6_9_witness`.

## Source correspondence & errata

* Section 6 (`\label{EndPointEstimateSection}`, lines 1169–1353): Theorem 6.8, Theorem 6.9.
* **Erratum 3**: Theorem 6.9 prints `p(α - 1) ≥ 1` instead of the sharp `2 ≤ p * α` due to the
  concavity reversal in Example 6.7 (`erratum3_thm6_9_witness`).
-/

public section

noncomputable section

open Bundle Manifold MeasureTheory Metric Set Filter Topology
open TauCeti TauCeti.Manifold TauCeti.Mostow
open scoped ENNReal Manifold Real

namespace Papers.arxiv_2610_39502

/-! ### 4. Question 5: Theorems 6.8–6.9 and Erratum 3 -/

private lemma cosh_one_lt_two : Real.cosh 1 < 2 := by
  have hm1 : Real.exp (-1) < 1 / 2 := by
    have : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.add_one_lt_exp one_ne_zero, Real.exp_pos (-1)]
  have hq : Real.exp (1 / 4) ≤ 4 / 3 := by
    have : Real.exp (1 / 4) * Real.exp (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith [Real.add_one_le_exp (-(1 / 4 : ℝ)), Real.exp_pos (1 / 4)]
  have h4 : Real.exp 1 ≤ (4 / 3 : ℝ) ^ 4 := by
    rw [show (1 : ℝ) = (4 : ℕ) * (1 / 4 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hq 4
  rw [Real.cosh_eq]; linarith [show (4 / 3 : ℝ) ^ 4 = 256 / 81 by norm_num]

private lemma cosh_le_two_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : Real.cosh x ≤ 2 :=
  ((Real.cosh_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hx0)
    (Set.mem_Ici.mpr zero_le_one) hx1).trans_lt cosh_one_lt_two).le

private lemma sinh_Ioo_zero_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ≤ Real.sinh x ∧ Real.sinh x ≤ 2 * x := by
  refine ⟨Real.self_le_sinh_iff.mpr hx0, ?_⟩
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  · obtain ⟨c, hc, hdc⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hx_pos
      Real.continuous_sinh.continuousOn fun t _ ↦ Real.hasDerivAt_sinh t
    rw [Real.sinh_zero, sub_zero, sub_zero, eq_div_iff hx_pos.ne'] at hdc
    nlinarith [cosh_le_two_of_mem_Icc hc.1.le (hc.2.le.trans hx1), hx_pos]

private lemma cosh_sub_cosh_bounds {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x < y) (hy1 : y ≤ 1) :
    x * (y - x) ≤ Real.cosh y - Real.cosh x ∧
      Real.cosh y - Real.cosh x ≤ 2 * y * (y - x) := by
  obtain ⟨c, hc, hdc⟩ := exists_hasDerivAt_eq_slope Real.cosh Real.sinh hxy
    Real.continuous_cosh.continuousOn fun t _ ↦ Real.hasDerivAt_cosh t
  have hsub : Real.cosh y - Real.cosh x = Real.sinh c * (y - x) := by
    rw [eq_div_iff (sub_pos.mpr hxy).ne'] at hdc; linarith
  have hsc := sinh_Ioo_zero_one (hx0.trans hc.1.le) (hc.2.le.trans hy1)
  rw [hsub]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith [hc.1, hsc.1]) (sub_nonneg.mpr hxy.le),
    mul_le_mul_of_nonneg_right (by linarith [hc.2, hsc.2]) (sub_nonneg.mpr hxy.le)⟩

private lemma one_lt_p_of_endpoint2 {m : ℕ} {α μ₁ μ₂ p : ℝ} (hα : 1 < α)
    (hμ : α - ((m + 1 : ℕ) : ℝ) < μ₁ + μ₂) (hp_eq : p = (μ₁ + μ₂ + (m : ℝ)) / (α - 1)) :
    1 < p := by
  have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hp_eq, lt_div_iff₀ (sub_pos.mpr hα)]; linarith

/-- Necessary conditions for weighted Lorentz-to-`L^∞` radial endpoint boundedness at the
upper exponent `p = (μ₁ + μ₂ + m) / (α - 1)`: `2 ≤ p * α`, `0 ≤ ν₁`,
`(μ₁ + (m + 1)) / p - α ≤ ν₁`, and `ν₁ + ν₂ ≤ α - 1`. -/
theorem endpoint2Necessary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ p ν₁ ν₂ : ℝ} (hα : 1 < α) (hμ : α - ((m + 1 : ℕ) : ℝ) < μ₁ + μ₂)
    (hp_eq : p = (μ₁ + μ₂ + (m : ℝ)) / (α - 1))
    (hbd : Endpoint2Bound E m k hk1 hk α μ₁ μ₂ p ν₁ ν₂) :
    2 ≤ p * α ∧ 0 ≤ ν₁ ∧ (μ₁ + ((m + 1 : ℕ) : ℝ)) / p - α ≤ ν₁ ∧ ν₁ + ν₂ ≤ α - 1 := by
  have hp1 : 1 < p := one_lt_p_of_endpoint2 hα hμ hp_eq
  have hp : 0 < p := zero_lt_one.trans hp1
  obtain ⟨C, hC, hbdE⟩ := (endpoint2Bound_def ..).mp hbd
  have hbd' : ∀ {f : HypSpace m → ℝ}, IsRadialHyp f →
      MemWeightedLorentzHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f →
      eLpNorm (fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α f ξ) ∞
        (xiKMeasure m k hk) ≤
        ENNReal.ofReal C * weightedELorentzNormHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f :=
    fun hf_rad hf_lor ↦ endpointBound_real_of_banach hbdE hf_rad hf_lor
  have hsk := sphereArea_pos hk1; have hsm := sphereArea_pos (Nat.le_add_left 1 m)
  let e : ℝ := (μ₁ + (m : ℝ)) / 2 - 1 / 2
  have hpa : 2 ≤ p * α := by
    by_cases hα2 : α < 2
    · exact mul_two_le_of_endpoint_annulus hk1 hk hα.le hα2 hp hC hbd'
    · nlinarith
  have hν₁0 : 0 ≤ ν₁ := by
    let C_wt := max ((8 : ℝ) ^ e) ((15 : ℝ) ^ e) * max ((3 : ℝ) ^ μ₂) ((4 : ℝ) ^ μ₂)
    let c₀ := min ((1 / 2 : ℝ) ^ ν₁) ((2 : ℝ) ^ ν₁) * min 1 ((2 : ℝ) ^ ν₂) *
      (sphereArea k * (2 : ℝ) ^ (1 - α) * min ((5 : ℝ) ^ (α / 2 - 1)) ((15 : ℝ) ^ (α / 2 - 1)))
    have hC_wt : 0 < C_wt := by positivity
    refine exponent_le_of_forall_Ioo_small (e₂ := 0) (by positivity : 0 < c₀)
      (mul_pos (mul_pos hC hp) (Real.rpow_pos_of_pos (mul_pos hsm hC_wt) (1 / p))) fun δ hδ ↦ ?_
    have hker : ∀ θ ∈ Ioo (δ / 2) δ, ∀ t ∈ Ioo 3 4,
        c₀ * δ ^ ν₁ ≤ Real.sinh θ ^ ν₁ * Real.cosh θ ^ ν₂ *
          (sphereArea k / Real.cosh θ ^ (α - 1) * (t ^ 2 - Real.cosh θ ^ 2) ^ (α / 2 - 1)) := by
      intro θ hθ t ht
      have hsh := sinh_Ioo_zero_one (x := θ) (by linarith [hθ.1, hδ.1]) (by linarith [hθ.2, hδ.2])
      have hch_hi := cosh_le_two_of_mem_Icc (x := θ) (by linarith [hθ.1, hδ.1])
        (by linarith [hθ.2, hδ.2])
      have hkl := kernel_lower_of_bounds hk1 θ t hα.le (ν₁ := ν₁) (ν₂ := ν₂)
        (1 / 2 * δ) (2 * δ) 1 2 5 15 (by linarith [hδ.1]) one_pos (by norm_num)
        ⟨by linarith [hsh.1, hθ.1], by linarith [hsh.2, hθ.2]⟩ ⟨Real.one_le_cosh θ, hch_hi⟩
        ⟨by nlinarith [ht.1, hch_hi, Real.one_le_cosh θ],
          by nlinarith [ht.1, ht.2, Real.one_le_cosh θ]⟩
      have hm1 := mul_min_rpow_le_min (a := (1 / 2 : ℝ)) (b := (2 : ℝ)) (s := ν₁)
        (by norm_num) (by norm_num) hδ.1.le
      rw [Real.one_rpow] at hkl
      exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm1 (by positivity))
        (by positivity)).trans hkl).trans_eq' (by dsimp [c₀]; ring)
    have hwt : ∀ t ∈ Ioo 3 4, (t ^ 2 - 1) ^ e * t ^ μ₂ ≤ C_wt := fun t ht ↦
      rpow_sq_sub_one_mul_le (by norm_num) (by norm_num)
        ⟨by nlinarith [ht.1], by nlinarith [ht.1, ht.2]⟩ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simpa only [Real.rpow_zero, Real.one_rpow, mul_one] using
      endpoint_annulus_scaled hk1 hk hp (A := 3) (B := 4) (a := δ / 2) (b := δ)
        (c_ker := c₀ * δ ^ ν₁) (V := 1) (L := c₀ * δ ^ ν₁) (by norm_num) (by norm_num)
        (by linarith [hδ.1]) (by linarith [hδ.1])
        ((cosh_le_two_of_mem_Icc hδ.1.le (by linarith [hδ.2])).trans (by norm_num))
        hC_wt hC_wt zero_le_one hC
        (by norm_num) (by norm_num) hker hwt hbd'
  have hν₁ : (μ₁ + ((m + 1 : ℕ) : ℝ)) / p - α ≤ ν₁ := by
    let K_wt := max ((9 / 16 : ℝ) ^ e) ((4 : ℝ) ^ e) * max 1 ((2 : ℝ) ^ μ₂) * (1 / 2 : ℝ)
    let c₀ := min ((1 / 8 : ℝ) ^ ν₁) ((1 / 2 : ℝ) ^ ν₁) * min 1 ((2 : ℝ) ^ ν₂) *
      (sphereArea k * (2 : ℝ) ^ (1 - α) *
        min ((5 / 16 : ℝ) ^ (α / 2 - 1)) ((4 : ℝ) ^ (α / 2 - 1))) * (3 / 16 : ℝ)
    have hK_wt : 0 < K_wt := by positivity
    have hle : (μ₁ + ((m + 1 : ℕ) : ℝ)) / p ≤ ν₁ + α :=
      exponent_le_of_forall_Ioo_small (by positivity : 0 < c₀) (mul_pos (mul_pos hC hp)
        (Real.rpow_pos_of_pos (mul_pos hsm hK_wt) (1 / p))) fun δ hδ ↦ ?_
    · linarith
    · have hδ0 : 0 < δ := hδ.1
      have hA : 1 < Real.cosh (3 * δ / 4) := Real.one_lt_cosh.mpr (by linarith)
      have hAB : Real.cosh (3 * δ / 4) < Real.cosh δ := Real.cosh_strictMonoOn
        (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr hδ0.le) (by linarith)
      have hbA : Real.cosh (δ / 4) ≤ Real.cosh (3 * δ / 4) :=
        Real.cosh_strictMonoOn.monotoneOn (Set.mem_Ici.mpr (by linarith))
          (Set.mem_Ici.mpr (by linarith)) (by linarith)
      have hBA := cosh_sub_cosh_bounds (x := 3 * δ / 4) (y := δ) (by linarith) (by linarith)
        (by linarith [hδ.2])
      have hsh34 := sinh_Ioo_zero_one (x := 3 * δ / 4) (by linarith) (by linarith [hδ.2])
      have hshδ := sinh_Ioo_zero_one (x := δ) hδ0.le (by linarith [hδ.2])
      have hker : ∀ θ ∈ Ioo (δ / 8) (δ / 4), ∀ t ∈ Ioo (Real.cosh (3 * δ / 4)) (Real.cosh δ),
          (c₀ / (3 / 16 : ℝ)) * δ ^ (ν₁ + α - 2) ≤ Real.sinh θ ^ ν₁ * Real.cosh θ ^ ν₂ *
            (sphereArea k / Real.cosh θ ^ (α - 1) * (t ^ 2 - Real.cosh θ ^ 2) ^ (α / 2 - 1)) := by
        intro θ hθ t ht
        have hsh := sinh_Ioo_zero_one (x := θ) (by linarith [hθ.1]) (by linarith [hθ.2, hδ.2])
        have hch_hi := cosh_le_two_of_mem_Icc (x := θ) (by linarith [hθ.1])
          (by linarith [hθ.2, hδ.2])
        have hkl := kernel_lower_of_bounds hk1 θ t hα.le (ν₁ := ν₁) (ν₂ := ν₂)
          (1 / 8 * δ) (1 / 2 * δ) 1 2 (5 / 16 * δ ^ 2) (4 * δ ^ 2) (by linarith) one_pos
          (by positivity) ⟨by linarith [hsh.1, hθ.1], by linarith [hsh.2, hθ.2]⟩
          ⟨Real.one_le_cosh θ, hch_hi⟩
          ⟨by nlinarith [ht.1, Real.cosh_sq_sub_sinh_sq (3 * δ / 4), Real.cosh_sq_sub_sinh_sq θ,
            Real.cosh_pos (3 * δ / 4), hsh34.1, hsh.1, hsh.2, hθ.1, hθ.2],
           by nlinarith [ht.1, ht.2, hA, Real.one_le_cosh θ, Real.cosh_pos δ,
            Real.cosh_sq_sub_sinh_sq δ, hshδ.1, hshδ.2]⟩
        have hm1 := mul_min_rpow_le_min (a := (1 / 8 : ℝ)) (b := (1 / 2 : ℝ)) (s := ν₁)
          (by norm_num) (by norm_num) hδ0.le
        have hm3 := mul_min_rpow_le_min (a := (5 / 16 : ℝ)) (b := (4 : ℝ)) (s := α / 2 - 1)
          (by norm_num) (by norm_num) (sq_nonneg δ)
        rw [Real.one_rpow] at hkl
        rw [show (δ ^ 2) ^ (α / 2 - 1) = δ ^ (α - 2) by
          rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ0.le]; congr 1; ring] at hm3
        exact ((mul_le_mul (mul_le_mul_of_nonneg_right hm1 (by positivity))
          (mul_le_mul_of_nonneg_left hm3 (by positivity))
          (by positivity) (by positivity)).trans hkl).trans_eq' (by
          dsimp [c₀]; rw [show δ ^ (ν₁ + α - 2) = δ ^ ν₁ * δ ^ (α - 2) by
            rw [← Real.rpow_add hδ0]; congr 1; ring]; ring)
      let C_wt := max ((9 / 16 : ℝ) ^ e) ((4 : ℝ) ^ e) * max 1 ((2 : ℝ) ^ μ₂) * δ ^ (2 * e)
      have hwt : ∀ t ∈ Ioo (Real.cosh (3 * δ / 4)) (Real.cosh δ),
          (t ^ 2 - 1) ^ e * t ^ μ₂ ≤ C_wt := fun t ht ↦ by
        have h1 : (t ^ 2 - 1) ^ e ≤ max ((9 / 16 : ℝ) ^ e) ((4 : ℝ) ^ e) * δ ^ (2 * e) := by
          rw [← show (δ ^ 2) ^ e = δ ^ (2 * e) by
            rw [← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ0.le]; norm_cast]
          exact rpow_le_max_rpow_mul (a := (9 / 16 : ℝ)) (b := 4) (by norm_num)
            (sq_pos_of_pos hδ0) (by nlinarith [ht.1, Real.cosh_pos (3 * δ / 4),
              Real.cosh_sq_sub_sinh_sq (3 * δ / 4), hsh34.1])
            (by nlinarith [ht.1, ht.2, hA, Real.cosh_pos δ, Real.cosh_sq_sub_sinh_sq δ,
              hshδ.1, hshδ.2])
        have h2 := rpow_le_max_rpow (a := 1) (b := 2) (s := μ₂) one_pos (hA.le.trans ht.1.le)
          (ht.2.le.trans (cosh_le_two_of_mem_Icc hδ0.le (by linarith [hδ.2])))
        rw [Real.one_rpow] at h2
        exact (mul_le_mul h1 h2 (Real.rpow_nonneg (zero_le_one.trans (hA.le.trans ht.1.le)) _)
          (by positivity)).trans_eq (by dsimp [C_wt]; ring)
      have hlhs : c₀ * δ ^ (ν₁ + α) ≤
          ((c₀ / (3 / 16 : ℝ)) * δ ^ (ν₁ + α - 2)) * (Real.cosh δ - Real.cosh (3 * δ / 4)) :=
        (mul_le_mul_of_nonneg_left (show 3 / 16 * δ ^ 2 ≤ Real.cosh δ - Real.cosh (3 * δ / 4) by
          linarith [hBA.1]) (by positivity)).trans_eq' (by
          rw [show δ ^ (ν₁ + α) = δ ^ (ν₁ + α - 2) * δ ^ (2 : ℕ) by
            rw [← Real.rpow_natCast δ 2, ← Real.rpow_add hδ0]; congr 1; ring]; ring)
      have hpow_eq : δ ^ (2 * e) * δ ^ (2 : ℕ) = δ ^ (μ₁ + ((m + 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast δ 2, ← Real.rpow_add hδ0]; congr 1; push_cast; dsimp [e]; ring
      have hCW : C_wt * (Real.cosh δ - Real.cosh (3 * δ / 4)) ≤
          K_wt * δ ^ (μ₁ + ((m + 1 : ℕ) : ℝ)) :=
        (mul_le_mul_of_nonneg_left hBA.2 (by positivity)).trans_eq
          (by dsimp [C_wt, K_wt]; rw [← hpow_eq]; ring)
      have hbd_s := endpoint_annulus_scaled hk1 hk hp hA hAB (by linarith) (by linarith) hbA
        (by positivity) hK_wt (Real.rpow_nonneg hδ0.le _) hC hlhs hCW hker hwt hbd'
      rwa [← Real.rpow_mul hδ0.le, mul_one_div] at hbd_s
  have hsum := sum_nu_le_of_endpoint_large_annulus hk1 hk hα.le hp hC hbd'
  have hquot : (μ₁ + μ₂ + (m : ℝ)) / p = α - 1 := by
    have hpos : 0 < μ₁ + μ₂ + (m : ℝ) := by
      have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      linarith
    rw [hp_eq, div_div_eq_mul_div, mul_div_cancel_left₀ _ hpos.ne']
  exact ⟨hpa, hν₁0, hν₁, hsum.trans_eq hquot⟩

private lemma endpoint2_near_small_kernel {p ν₁ d e s c t : ℝ} (hp : 0 < p) (hν₁ : 0 ≤ ν₁)
    (hd : 0 ≤ d) (hde : 2 * (e - d) ≤ p * ν₁) (hs0 : 0 < s) (hs2 : s ^ 2 = c ^ 2 - 1)
    (hc1 : 1 < c) (hc2 : c < 2) (htc : c < t) (ht2c : t < 2 * c) :
    s ^ (p * ν₁) * (t / c - 1) ^ d ≤
      2 ^ (p * ν₁) * max 1 ((15 : ℝ) ^ (-e)) * (t ^ 2 - 1) ^ e := by
  have hc0 : 0 < c := zero_lt_one.trans hc1
  have hs_lt2 : s < 2 := by nlinarith
  have hsq_lt : s ^ 2 < t ^ 2 - 1 := by nlinarith
  have ht2_pos : 0 < t ^ 2 - 1 := by nlinarith
  have ht2_lt15 : t ^ 2 - 1 < 15 := by nlinarith
  have hquo_pos : 0 < t / c - 1 := by rw [sub_pos, one_lt_div hc0]; exact htc
  have hquo_le1 : t / c - 1 ≤ 1 := by
    rw [sub_le_iff_le_add, one_add_one_eq_two, div_le_iff₀ hc0]; exact ht2c.le
  have hquo_le_sq : t / c - 1 ≤ t ^ 2 - 1 := by
    have h1 : t / c - 1 ≤ t - c := by
      rw [show t / c - 1 = (t - c) / c by field_simp [hc0.ne']]
      exact div_le_self (by linarith) hc1.le
    nlinarith
  have hs_pow : s ^ (p * ν₁) ≤ 2 ^ (p * ν₁) :=
    Real.rpow_le_rpow hs0.le hs_lt2.le (mul_nonneg hp.le hν₁)
  by_cases he : e ≤ 0
  · have htd1 : (t / c - 1) ^ d ≤ 1 := Real.rpow_le_one hquo_pos.le hquo_le1 hd
    have h15 : 1 ≤ max 1 ((15 : ℝ) ^ (-e)) * (t ^ 2 - 1) ^ e :=
      (le_of_eq (by rw [← Real.rpow_add ht2_pos, neg_add_cancel, Real.rpow_zero])).trans
        (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow ht2_pos.le ht2_lt15.le
          (neg_nonneg.mpr he)).trans (le_max_right _ _)) (Real.rpow_nonneg ht2_pos.le _))
    exact ((mul_le_mul hs_pow htd1 (Real.rpow_nonneg hquo_pos.le _) (by positivity)).trans_eq
      (mul_one _)).trans ((le_mul_of_one_le_right (by positivity : 0 ≤ (2 : ℝ) ^ (p * ν₁))
        h15).trans_eq (mul_assoc _ _ _).symm)
  · have he_pos : 0 < e := lt_of_not_ge he
    have hmain : s ^ (p * ν₁) * (t / c - 1) ^ d ≤ 2 ^ (p * ν₁) * (t ^ 2 - 1) ^ e := by
      by_cases hed : e ≤ d
      · exact mul_le_mul hs_pow ((Real.rpow_le_rpow_of_exponent_ge hquo_pos hquo_le1 hed).trans
          (Real.rpow_le_rpow hquo_pos.le hquo_le_sq he_pos.le))
          (Real.rpow_nonneg hquo_pos.le _) (by positivity)
      · have hs1 : s ^ (p * ν₁ - 2 * (e - d)) ≤ 2 ^ (p * ν₁) :=
          (Real.rpow_le_rpow hs0.le hs_lt2.le (by linarith)).trans
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
        have hs2' : s ^ (2 * (e - d)) ≤ (t ^ 2 - 1) ^ (e - d) := by
          rw [show (2 : ℝ) * (e - d) = ((2 : ℕ) : ℝ) * (e - d) by norm_cast,
            Real.rpow_mul hs0.le, Real.rpow_natCast]
          exact Real.rpow_le_rpow (sq_nonneg s) hsq_lt.le (by linarith)
        rw [show s ^ (p * ν₁) = s ^ (p * ν₁ - 2 * (e - d)) * s ^ (2 * (e - d)) by
          rw [← Real.rpow_add hs0]; congr 1; ring, mul_assoc]
        exact (mul_le_mul hs1 (mul_le_mul hs2' (Real.rpow_le_rpow hquo_pos.le hquo_le_sq hd)
          (Real.rpow_nonneg hquo_pos.le _) (Real.rpow_nonneg ht2_pos.le _))
          (by positivity) (by positivity)).trans_eq
          (by rw [← Real.rpow_add ht2_pos]; congr 1; ring_nf)
    exact (hmain.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
      (Real.rpow_nonneg ht2_pos.le _) (le_max_left _ _)) (by positivity))).trans_eq (by ring)

/-- Banach-space sufficiency for radial `L^{p,1} → L^∞` endpoint boundedness at
`p = (μ₁ + μ₂ + m) / (α - 1)`: under `1 < α`, `μ₁ + μ₂ > α - (m + 1)`, and sharp conditions
`2 ≤ p * α`, `0 ≤ ν₁`, `(μ₁ + (m + 1)) / p - α ≤ ν₁`, `ν₁ + ν₂ ≤ α - 1`, `R_α` maps radial
`L^{p,1}_{μ₁, μ₂}(ℍ^{m+1}; E)` boundedly into `L^∞_{ν₁, ν₂}(Ξ_k(ℍ^{m+1}); E)`. -/
theorem endpoint2Sufficient_banach {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ p ν₁ ν₂ : ℝ} (hα : 1 < α) (hμ : α - ((m + 1 : ℕ) : ℝ) < μ₁ + μ₂)
    (hp_eq : p = (μ₁ + μ₂ + (m : ℝ)) / (α - 1)) (hpa : 2 ≤ p * α) (hν₁0 : 0 ≤ ν₁)
    (hν₁ : (μ₁ + ((m + 1 : ℕ) : ℝ)) / p - α ≤ ν₁) (hν₁₂ : ν₁ + ν₂ ≤ α - 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {f : HypSpace m → E}, IsRadialHyp f →
        MemWeightedLorentzHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f →
        eLpNorm (fun ξ ↦ xiKWeight ν₁ ν₂ ξ • weightedKPlaneTransform hk1 α f ξ) ∞
          (xiKMeasure m k hk) ≤
          ENNReal.ofReal C * weightedELorentzNormHyp m (ENNReal.ofReal p) 1 μ₁ μ₂ f := by
  have hp1_lt : 1 < p := one_lt_p_of_endpoint2 hα hμ hp_eq
  have hp1 : 1 ≤ p := hp1_lt.le; have hp_pos : 0 < p := zero_lt_one.trans hp1_lt
  have hp_mul : p * (α - 1) = μ₁ + μ₂ + (m : ℝ) := by
    rw [hp_eq, div_mul_cancel₀ _ (sub_pos.mpr hα).ne']
  have hsk := sphereArea_pos hk1; have hsm := sphereArea_pos (Nat.le_add_left 1 m)
  let e : ℝ := (μ₁ + (m : ℝ)) / 2 - 1 / 2
  let K_far : ℝ := max 1 ((3 / 4 : ℝ) ^ (-e))
  let C_far : ℝ := sphereArea k * max 1 ((3 / 4 : ℝ) ^ (α / 2 - 1)) * (1 / (α - 1) + 1) *
    (K_far * (sphereArea (m + 1))⁻¹) ^ (1 / p)
  let η : ℝ := 1 - (Real.cosh 1)⁻¹ ^ 2
  have hη : 0 < η := by
    nlinarith only [inv_lt_one_of_one_lt₀ (Real.one_lt_cosh.mpr one_ne_zero),
      inv_pos.mpr (Real.cosh_pos 1)]
  let w : ℝ := μ₁ + μ₂ + (m : ℝ) - 1
  let K_hi : ℝ := max ((1 / 2 : ℝ) ^ w) 1 * max 1 (η ^ (-e))
  let K_lo : ℝ := max 1 ((2 : ℝ) ^ (p * ν₂ - 1)) * 2 ^ (p * ν₁) * max 1 ((15 : ℝ) ^ (-e)) *
    max 1 ((4 : ℝ) ^ (-μ₂))
  let K_near : ℝ := max K_hi K_lo
  let C_near : ℝ := sphereArea k * max ((2 : ℝ) ^ (α / 2 - 1)) ((3 : ℝ) ^ (α / 2 - 1)) *
    (2 / α + 1) * (K_near * (sphereArea (m + 1))⁻¹) ^ (1 / p)
  have hC_far : 0 < C_far := by have := sub_pos.mpr hα; positivity
  have hC_near : 0 < C_near := by positivity
  refine ⟨(4 / p) * (C_near + C_far), by positivity, fun hf_rad hf_lor ↦ ?_⟩
  refine eLpNorm_top_weightedKPlaneTransform_le_of_radial_indicator_bound hk1 hk hp_pos
    (fun S hS _ _ h hh ↦ ?_) hf_rad hf_lor
  set c := Real.cosh h; set s := Real.sinh h
  have hc1 : 1 ≤ c := Real.one_le_cosh h; have hc_pos : 0 < c := by linarith
  have hs_pos : 0 < s := Real.sinh_pos_iff.mpr hh
  have hs_lt_c : s < c := by nlinarith only [Real.cosh_sq_sub_sinh_sq h, hc_pos, hs_pos]
  rw [setLIntegral_Ioi_split_two_mul hc_pos hS, mul_add, mul_add]
  have hfar : ENNReal.ofReal (s ^ ν₁ * c ^ ν₂) *
      (ENNReal.ofReal (sphereArea k / c ^ (α - 1)) *
        ∫⁻ t in S ∩ Ici (2 * c), ENNReal.ofReal ((t ^ 2 - c ^ 2) ^ (α / 2 - 1))) ≤
      ENNReal.ofReal C_far * (radialCoshWeightMeasure m μ₁ μ₂ S) ^ (1 / p) := by
    let B := S ∩ Ici (2 * c); have hB : MeasurableSet B := hS.inter measurableSet_Ici
    have hpt := lintegral_ofReal_rpow_le_radialCoshWeight (m := m) (μ₁ := μ₁) (μ₂ := μ₂)
      (K := K_far) hp_pos (by positivity) hS hB inter_subset_left
      (fun _ ⟨_, ht⟩ ↦ lt_of_lt_of_le (by linarith) ht)
      (g := fun t ↦ t ^ (p * (α - 1) - 1)) fun t ⟨_, (ht : 2 * c ≤ t)⟩ ↦ by
        rw [show p * (α - 1) - 1 = μ₁ + μ₂ + (m : ℝ) - 1 by linarith]
        exact radial_weight_lower_of_two_le (by linarith)
    have hcomb : s ^ ν₁ * c ^ ν₂ * (sphereArea k * max 1 ((3 / 4 : ℝ) ^ (α / 2 - 1)) *
          (1 / (α - 1) + 1)) * c ^ (1 - α) * (K_far * (sphereArea (m + 1))⁻¹) ^ (1 / p) ≤
        C_far := by
      have h2 : c ^ ν₁ * c ^ ν₂ * c ^ (1 - α) ≤ 1 := by
        rw [← Real.rpow_add hc_pos, ← Real.rpow_add hc_pos]
        exact Real.rpow_le_one_of_one_le_of_nonpos hc1 (by linarith)
      have hsc : s ^ ν₁ * c ^ ν₂ * c ^ (1 - α) ≤ 1 := (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs_pos.le hs_lt_c.le hν₁0)
          (Real.rpow_nonneg hc_pos.le _)) (Real.rpow_nonneg hc_pos.le _)).trans h2
      exact (mul_le_mul_of_nonneg_left hsc hC_far.le).trans_eq' (by dsimp only [C_far]; ring)
        |>.trans_eq (mul_one _)
    have hfb := (endpoint_far_zone_rpow_bound (k := k) hα hp1 hS).trans
      (mul_le_mul_right hpt _)
    rw [mul_assoc _ (ENNReal.ofReal (c ^ (1 - α)))] at hfb
    exact (mul_le_mul_right hfb _).trans (ofReal_mul_rpow_combine (by positivity) (by positivity)
      (Real.rpow_nonneg hc_pos.le _) hcomb _)
  have hnear : ENNReal.ofReal (s ^ ν₁ * c ^ ν₂) *
      (ENNReal.ofReal (sphereArea k / c ^ (α - 1)) *
        ∫⁻ t in S ∩ Ioo c (2 * c), ENNReal.ofReal ((t ^ 2 - c ^ 2) ^ (α / 2 - 1))) ≤
      ENNReal.ofReal C_near * (radialCoshWeightMeasure m μ₁ μ₂ S) ^ (1 / p) := by
    let A := S ∩ Ioo c (2 * c); have hA : MeasurableSet A := hS.inter measurableSet_Ioo
    have hnb := endpoint_near_zone_bound (k := k) (h := h) (by linarith : 0 < α) hp1 hS
    have h_in : ENNReal.ofReal (s ^ ν₁ * c ^ ν₂) *
        (ENNReal.ofReal c⁻¹ * ∫⁻ t in A, ENNReal.ofReal ((t / c - 1) ^ (p * α / 2 - 1))) ^
          (1 / p) ≤
        ENNReal.ofReal ((K_near * (sphereArea (m + 1))⁻¹) ^ (1 / p)) *
          (radialCoshWeightMeasure m μ₁ μ₂ S) ^ (1 / p) := by
      rw [← Real.rpow_one (s ^ ν₁ * c ^ ν₂),
        ofReal_rpow_mul_rpow_inv (a := s ^ ν₁ * c ^ ν₂) (s := 1) (by positivity) hp_pos,
        mul_one, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← lintegral_const_mul _ (by fun_prop),
        setLIntegral_congr_fun hA fun _ _ ↦ by rw [← ENNReal.ofReal_mul (by positivity)]]
      refine lintegral_ofReal_rpow_le_radialCoshWeight hp_pos (by positivity) hS hA
        inter_subset_left (fun _ ⟨_, ht⟩ ↦ hc1.trans_lt ht.1)
        fun t ⟨_, (htc : c < t), (ht2c : t < 2 * c)⟩ ↦ ?_
      have ht_pos : 0 < t := hc_pos.trans htc
      have hquo_nn : 0 ≤ t / c - 1 := by rw [sub_nonneg, one_le_div hc_pos]; exact htc.le
      rw [show (s ^ ν₁ * c ^ ν₂) ^ p * c⁻¹ = s ^ (p * ν₁) * c ^ (p * ν₂ - 1) by
        rw [Real.mul_rpow (Real.rpow_nonneg hs_pos.le _) (Real.rpow_nonneg hc_pos.le _),
          ← Real.rpow_mul hs_pos.le, ← Real.rpow_mul hc_pos.le, mul_comm ν₁ p, mul_comm ν₂ p,
          mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hc_pos, sub_eq_add_neg]]
      by_cases hh1 : 1 ≤ h
      · have hch1 : Real.cosh 1 ≤ c := Real.cosh_strictMonoOn.monotoneOn
          (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr hh.le) hh1
        have h1 : (1 : ℝ) ≤ (Real.cosh 1)⁻¹ * t := by
          rw [← div_eq_inv_mul, one_le_div (Real.cosh_pos 1)]; exact hch1.trans htc.le
        have hlo : η * t ^ 2 ≤ t ^ 2 - 1 := by
          have h1sq : (1 : ℝ) ≤ ((Real.cosh 1)⁻¹ * t) ^ 2 := one_le_pow₀ h1
          rw [mul_pow] at h1sq; dsimp [η]; nlinarith only [h1sq]
        have hquo1 : (t / c - 1) ^ (p * α / 2 - 1) ≤ 1 := Real.rpow_le_one hquo_nn
          (by rw [sub_le_iff_le_add, one_add_one_eq_two, div_le_iff₀ hc_pos]; exact ht2c.le)
          (by linarith)
        have hsc : s ^ (p * ν₁) * c ^ (p * ν₂ - 1) ≤ c ^ w :=
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs_pos.le hs_lt_c.le
            (mul_nonneg hp_pos.le hν₁0)) (Real.rpow_nonneg hc_pos.le _)).trans (by
              rw [← Real.rpow_add hc_pos]
              exact Real.rpow_le_rpow_of_exponent_le hc1
                (by dsimp [w]; nlinarith only [hν₁₂, hp_mul, hp_pos]))
        have hcw_t := rpow_le_max_rpow_mul (a := (1 / 2 : ℝ)) (b := 1) (s := w) (by norm_num)
          ht_pos (by linarith) (by linarith : c ≤ 1 * t)
        rw [Real.one_rpow] at hcw_t
        have hrad := radial_weight_lower_of_eta hη (hc1.trans_lt htc) hlo (m := m) (μ₁ := μ₁)
          (μ₂ := μ₂)
        exact (((((mul_le_mul hsc hquo1 (Real.rpow_nonneg hquo_nn _)
            (Real.rpow_nonneg hc_pos.le _)).trans_eq (mul_one _)).trans
            (hcw_t.trans (mul_le_mul_of_nonneg_left hrad (by positivity)))).trans_eq
            (by dsimp [K_hi, w, e]; ring)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (mul_nonneg (Real.rpow_nonneg (by nlinarith only [hc1, htc]) _)
              (Real.rpow_nonneg ht_pos.le _))))
      · have hc1' : 1 < c := Real.one_lt_cosh.mpr hh.ne'
        have hc2 : c < 2 := (Real.cosh_strictMonoOn (Set.mem_Ici.mpr hh.le)
          (Set.mem_Ici.mpr zero_le_one) (lt_of_not_ge hh1)).trans cosh_one_lt_two
        have ht2_nn : 0 ≤ t ^ 2 - 1 := by nlinarith only [hc1, htc]
        have hde : 2 * (e - (p * α / 2 - 1)) ≤ p * ν₁ := by
          have hle : (μ₁ + ((m : ℝ) + 1)) / p ≤ ν₁ + α := by push_cast at hν₁; linarith
          have := (div_le_iff₀ hp_pos).mp hle; dsimp [e]; linarith
        have hker_s := endpoint2_near_small_kernel hp_pos hν₁0 (by linarith) hde hs_pos
          (by nlinarith only [Real.cosh_sq_sub_sinh_sq h]) hc1' hc2 htc ht2c
        have hc_nu2 := rpow_le_max_rpow (x := c) (a := 1) (b := 2) (s := p * ν₂ - 1) one_pos
          (by linarith) (by linarith)
        rw [Real.one_rpow] at hc_nu2
        have ht_mu : 1 ≤ max 1 ((4 : ℝ) ^ (-μ₂)) * t ^ μ₂ := by
          have htm := rpow_le_max_rpow (x := t) (a := 1) (b := 4) (s := -μ₂) one_pos
            (by linarith) (by linarith)
          rw [Real.one_rpow] at htm
          exact (le_of_eq (by rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero])).trans
            (mul_le_mul_of_nonneg_right htm (Real.rpow_nonneg ht_pos.le _))
        refine (((mul_le_mul (mul_le_mul hker_s hc_nu2 (Real.rpow_nonneg hc_pos.le _)
          (mul_nonneg (by positivity) (Real.rpow_nonneg ht2_nn _))) ht_mu zero_le_one
          (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg ht2_nn _))
            (by positivity))).trans_eq (by dsimp [K_lo]; ring)).trans_eq' (by ring)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (mul_nonneg (Real.rpow_nonneg ht2_nn _) (Real.rpow_nonneg ht_pos.le _)))
    dsimp only [C_near]
    exact ((mul_le_mul_right hnb _).trans_eq (mul_left_comm _ _ _)).trans
      ((mul_le_mul_right h_in _).trans_eq
        (by rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]))
  exact (add_le_add hnear hfar).trans_eq (by
    rw [← add_mul, ← ENNReal.ofReal_add hC_near.le hC_far.le])

/-- Sharp equivalence for weighted Lorentz-to-`L^∞` radial endpoint boundedness at
`p = (μ₁ + μ₂ + m) / (α - 1)`: for any nontrivial real Banach space `E`, `Endpoint2Bound E` holds
if and only if `2 ≤ p * α ∧ 0 ≤ ν₁ ∧ (μ₁ + (m + 1)) / p - α ≤ ν₁ ∧ ν₁ + ν₂ ≤ α - 1`. -/
theorem endpoint2Sufficient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {m k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ m)
    {α μ₁ μ₂ p ν₁ ν₂ : ℝ} (hα : 1 < α) (hμ : α - ((m + 1 : ℕ) : ℝ) < μ₁ + μ₂)
    (hp_eq : p = (μ₁ + μ₂ + (m : ℝ)) / (α - 1)) :
    Endpoint2Bound E m k hk1 hk α μ₁ μ₂ p ν₁ ν₂ ↔
      2 ≤ p * α ∧ 0 ≤ ν₁ ∧ (μ₁ + ((m + 1 : ℕ) : ℝ)) / p - α ≤ ν₁ ∧ ν₁ + ν₂ ≤ α - 1 :=
  ⟨endpoint2Necessary hk1 hk hα hμ hp_eq,
    fun ⟨hpa, hν₁0, hν₁, hν₁₂⟩ ↦
      (endpoint2Bound_def ..).mpr
        (endpoint2Sufficient_banach hk1 hk hα hμ hp_eq hpa hν₁0 hν₁ hν₁₂)⟩

/-- Counterexample witness showing `p * (α - 1) ≥ 1` is not necessary for `Endpoint2Bound E`:
at `m = 2, k = 1, α = 3/2, μ₁ = -6/5, μ₂ = 0, p = 8/5, ν₁ = 0, ν₂ = 1/2`, `p * (α - 1) = 4/5 < 1`
yet `Endpoint2Bound E` holds for every real normed space `E` (in particular `ℂ` and `ℝ`). -/
theorem erratum3_thm6_9_witness {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ (m k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ m) (α μ₁ μ₂ p ν₁ ν₂ : ℝ),
      1 < α ∧ α < 2 ∧ α - ((m + 1 : ℕ) : ℝ) < μ₁ + μ₂ ∧
        p = (μ₁ + μ₂ + (m : ℝ)) / (α - 1) ∧ p * (α - 1) < 1 ∧
        Endpoint2Bound E m k hk1 hk α μ₁ μ₂ p ν₁ ν₂ := by
  refine ⟨2, 1, by norm_num, by norm_num, 3 / 2, -6 / 5, 0, 8 / 5, 0, 1 / 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact (endpoint2Bound_def ..).mpr
    (endpoint2Sufficient_banach (m := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

end Papers.arxiv_2610_39502

end
