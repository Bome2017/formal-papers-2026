module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sivaraman Balakrishnan, "The Fundamental
   Limits of Valid Transport Map Estimation", arXiv:2606.30574 (v1),
   https://arxiv.org/abs/2606.30574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30574.Defs
public import Papers.arxiv_2606_30574.CubeBesovModel
public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic

import Papers.arxiv_2606_30574.Structural
import Papers.arxiv_2606_30574.CubeSchwartz
import Papers.arxiv_2606_30574.BesovPerturbation
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds

/-!
# Smooth-Density Besov Minimax Lower Bound (Repaired Corollary 1)

Formalization of Corollary 1 (`\label{cor:smooth-density-valid map-lower-bound}`) from Section 3.2
of Balakrishnan (`arXiv:2606.30574v1`):
- For `d = 1`, `cor_smooth_density_lower_bound_one_dim` establishes the `n⁻¹` valid-map minimax
  lower bound for `m < 1` under the strict interior constant-`1` Besov assumption `‖g₀‖ < L`.
- For `d ≥ 2`, `cor_smooth_density_lower_bound_ge_two` establishes the Weed–Berthet Besov/Assouad
  minimax lower bound `n ^ (-(2 * (1 + s)) / (d + 2 * s))` for all `1 ≤ p' < ∞`, `1 ≤ q ≤ ∞`,
  `0 ≤ s`, `m < 1`, and `‖g₀‖ < L`.
- `cor_smooth_density_valid_map_lower_bound` combines both regimes for all `d ≥ 1`.

## Main declarations
* `Papers.«arxiv-2606.30574».cor_smooth_density_lower_bound_one_dim`
* `Papers.«arxiv-2606.30574».cor_smooth_density_lower_bound_ge_two`
* `Papers.«arxiv-2606.30574».cor_smooth_density_valid_map_lower_bound`
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal InnerProductSpace Laplacian LineDeriv NNReal RealInnerProductSpace
open scoped SchwartzMap Topology

namespace Papers.arxiv_2606_30574

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev SR (d : ℕ) := 𝓢(Euc d, ℝ)

section OneDimLowerBound

/-- **Repaired Corollary 1 (`d = 1` case)**: for `m < 1` and strict interior constant-`1`
Besov witness `‖g₀‖ < L`, the valid minimax risk for `besovDensityClass 1 φ s p' q L m` is at
least `c * n⁻¹` for all `n`. -/
theorem cor_smooth_density_lower_bound_one_dim
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1))) (s : ℝ) (p' q : ℝ≥0∞)
    [Fact (1 ≤ p')] [Fact (1 ≤ q)] {L m : ℝ} (hm : m < 1)
    (hg₀ : ∃ g₀ : TauCeti.BesovSpace ℂ φ s p' q, ‖g₀‖ < L ∧
      ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ), tsupport ψ ⊆ interior (unitCube 1) →
        g₀.toDistr ψ = ∫ x, ψ x)
    (μ : Measure (EuclideanSpace ℝ (Fin 1))) [IsProbabilityMeasure μ] :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      ENNReal.ofReal (c * (n : ℝ)⁻¹) ≤
        validminimaxrisk n μ (besovDensityClass 1 φ s p' q L m) := by
  obtain ⟨g₀, hg₀_norm, hg₀_eq⟩ := hg₀
  obtain ⟨-, ψ₀, Φ₀, M_ψ, _, c_pair, -, -, -, hψ₀_supp, -, -, -, hψ₀_int0,
    hM_ψ_pos, hψ₀_bdd, -, hΦ₀_lip, hΦ₀_bdd, hc_pair_pos, hpair_eq⟩ :=
    exists_witness_pair 1 le_rfl 1 le_rfl
  let B_ψ := ‖SchwartzMap.toBesovSpaceCLM ℂ φ s p' q (toComplex ψ₀)‖
  let I_ψ := ∫ x in unitCube 1, ψ₀ x ^ 2
  let ε_max := min ((1 - m) / (2 * M_ψ)) (min (1 / (2 * M_ψ)) ((L - ‖g₀‖) / (2 * (B_ψ + 1))))
  have hε_max_pos : 0 < ε_max := lt_min (div_pos (sub_pos.mpr hm) (by positivity))
    (lt_min (div_pos one_pos (by positivity)) (div_pos (sub_pos.mpr hg₀_norm) (by positivity)))
  let K₀ := 2 * ε_max ^ 2 * I_ψ
  have hK₀_nn : 0 ≤ K₀ :=
    mul_nonneg (by positivity) (setIntegral_nonneg (measurableSet_unitCube 1) fun _ _ ↦ sq_nonneg _)
  let c := (ε_max * c_pair / 4 * Real.exp (-K₀)) ^ 2 / 4
  refine ⟨c, by positivity, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsqn_ge : 1 ≤ √(n : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
    let ε := ε_max / √(n : ℝ); have hε_pos : 0 < ε := div_pos hε_max_pos (Real.sqrt_pos.mpr hn_pos)
    have hε_le : ε ≤ ε_max := div_le_self hε_max_pos.le hsqn_ge
    let h : SR 1 := ε • ψ₀
    have hh_supp : tsupport (h : Euc 1 → ℝ) ⊆ interior (unitCube 1) :=
      (closure_mono (Function.support_const_smul_subset ε (ψ₀ : _ → ℝ))).trans hψ₀_supp
    have hh_bd : ∀ x, |h x| ≤ min ((1 - m) / 2) (1 / 2) := fun x ↦
      abs_mul_le_min_half (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)))
        hM_ψ_pos hε_pos.le hε_le (hψ₀_bdd x)
    have hh_half : ∀ x ∈ unitCube 1, 1 / 2 ≤ 1 + h x := fun x _ ↦ by
      linarith [(abs_le.mp ((hh_bd x).trans (min_le_right _ _))).1]
    have hh_bes : ‖SchwartzMap.toBesovSpaceCLM ℂ φ s p' q (toComplex h)‖ ≤ L - ‖g₀‖ := by
      rw [show toComplex h = (ε : ℂ) • toComplex ψ₀ from toComplex_smul ε ψ₀, map_smul, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
      exact mul_le_sub_of_le_div hε_pos.le hε_le ((min_le_right _ _).trans (min_le_right _ _))
        (norm_nonneg _) hg₀_norm
    obtain ⟨hP₁_prob, hP₁_mem⟩ := mem_besovDensityClass_one_add hg₀_eq h hh_supp
      (by simp only [h, smul_apply, smul_eq_mul, integral_const_mul, hψ₀_int0, mul_zero])
      hh_bd hh_bes
    let P₀ : Measure (Euc 1) := unifUnitCube 1
    let P₁ : Measure (Euc 1) := volume.withDensity fun x ↦
      ENNReal.ofReal ((unitCube 1).indicator (fun y ↦ 1 + h y) x)
    have hP₀_mem : P₀ ∈ besovDensityClass 1 φ s p' q L m :=
      unifUnitCube_mem_besovDensityClass hm.le ⟨g₀, hg₀_norm.le, hg₀_eq⟩
    have hP₀_eq : P₀ = volume.withDensity fun x ↦
        ENNReal.ofReal ((unitCube 1).indicator (fun y ↦ 1 + (0 : SR 1) y) x) := by
      dsimp [P₀]; rw [unifUnitCube_def, ← withDensity_indicator_one (measurableSet_unitCube 1)]
      congr 1; ext x; by_cases hx : x ∈ unitCube 1 <;> simp [hx]
    have hkl : klDiv (iidSampleMeasure n P₁) (iidSampleMeasure n P₀) ≤ ENNReal.ofReal K₀ := by
      refine (klDiv_iid_one_add_pair_le n h 0 (fun x hx ↦ by linarith [hh_half x hx])
        (fun _ _ ↦ by simp; norm_num) P₁ P₀ rfl hP₀_eq).trans_eq (congr_arg ENNReal.ofReal ?_)
      have hcongr : ∫ x in unitCube 1, (h x - (0 : SR 1) x) ^ 2 = ε ^ 2 * I_ψ := by
        rw [← integral_const_mul]; exact setIntegral_congr_fun (measurableSet_unitCube 1) fun x _ ↦
          by simp only [h, zero_apply, sub_zero, smul_apply, smul_eq_mul]; ring
      have hε_sq : (n : ℝ) * ε ^ 2 = ε_max ^ 2 := by
        dsimp [ε]; rw [div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
      rw [hcongr]; calc 2 * (n : ℝ) * (ε ^ 2 * I_ψ) = 2 * ((n : ℝ) * ε ^ 2) * I_ψ := by ring
        _ = K₀ := by rw [hε_sq]
    refine (le_trans ?_ (wtwominimaxrisk_le_validminimaxrisk n μ _)).trans_eq rfl
    refine le_wtwominimaxrisk fun ν_hat hν_hat ↦ ?_
    let I_hat : (Fin n → Euc 1) → ℝ := fun y ↦ ∫ x, Φ₀ x ∂(ν_hat y : Measure (Euc 1))
    have hI_m : Measurable I_hat :=
      (measurable_integral_of_bounded hΦ₀_lip.continuous.measurable hΦ₀_bdd).comp hν_hat
    have hsep : ε * c_pair ≤ |∫ x, Φ₀ x ∂P₀ - ∫ x, Φ₀ x ∂P₁| := by
      have hv_diff : ∫ x, Φ₀ x ∂P₁ - ∫ x, Φ₀ x ∂P₀ = ε * c_pair := by
        calc ∫ x, Φ₀ x ∂P₁ - ∫ x, Φ₀ x ∂P₀ = ∫ x, Φ₀ x * h x :=
              integral_withDensity_one_add_mul hΦ₀_lip.continuous hΦ₀_bdd h hh_supp
                fun x hx ↦ by linarith [hh_half x hx]
          _ = ε * ∫ x, Φ₀ x * ψ₀ x := by
              rw [← integral_const_mul]; congr 1; ext x
              simp only [h, smul_apply, smul_eq_mul]; ring
          _ = ε * c_pair := by rw [hpair_eq]
      rw [abs_sub_comm, hv_diff, abs_of_nonneg (mul_nonneg hε_pos.le hc_pair_pos.le)]
    have hlecam := twoPoint_integral_abs_sub_ge hI_m (fun y ↦ by
        have := (ν_hat y).prop
        exact abs_integral_le_of_bounded _ hΦ₀_lip.continuous.measurable hΦ₀_bdd)
      (mul_nonneg hε_pos.le hc_pair_pos.le) hsep hK₀_nn hkl
    let δ_half := (ε * c_pair / 4 * Real.exp (-K₀)) / 2
    have hdisj : δ_half ≤ ∫ y, |I_hat y - ∫ x, Φ₀ x ∂P₀| ∂iidSampleMeasure n P₀ ∨
        δ_half ≤ ∫ y, |I_hat y - ∫ x, Φ₀ x ∂P₁| ∂iidSampleMeasure n P₁ := by
      by_contra hnot; push Not at hnot; dsimp only [δ_half] at hnot; linarith [hnot.1, hnot.2]
    have hsq_eq : δ_half ^ 2 = c * (n : ℝ)⁻¹ := by
      have h1 : (ε_max / √(n : ℝ)) ^ 2 = ε_max ^ 2 * (n : ℝ)⁻¹ := by
        rw [div_pow, Real.sq_sqrt hn_pos.le, div_eq_mul_inv]
      dsimp [δ_half, ε, c]; rw [show ((ε_max / √↑n * c_pair / 4 * Real.exp (-K₀)) / 2) ^ 2 =
        (ε_max / √↑n) ^ 2 * ((c_pair / 4 * Real.exp (-K₀)) / 2) ^ 2 by ring, h1]; ring
    have hbound : ∀ (P : Measure (Euc 1)) [IsProbabilityMeasure P],
        δ_half ≤ ∫ y, |I_hat y - ∫ x, Φ₀ x ∂P| ∂iidSampleMeasure n P →
        ENNReal.ofReal (c * (n : ℝ)⁻¹) ≤
          ∫⁻ y, wassersteinEDist 2 (ν_hat y : Measure _) P ^ (2 : ℝ) ∂iidSampleMeasure n P :=
      fun P _ hge ↦ hsq_eq ▸ ofReal_sq_integral_le_lintegral_wasserstein_sq P ν_hat
        (hI_m.sub_const _)
        (fun y ↦ by have := (ν_hat y).prop; exact (abs_sub _ _).trans (add_le_add
          (abs_integral_le_of_bounded _ hΦ₀_lip.continuous.measurable hΦ₀_bdd) le_rfl))
        (fun y ↦ by
          have := (ν_hat y).prop
          exact ofReal_abs_integral_sub_le_wassersteinEDist_one _ P hΦ₀_lip hΦ₀_bdd)
        (by positivity) hge
    rcases hdisj with h0 | h1
    · exact le_iSup_of_le P₀ (le_iSup_of_le hP₀_mem (hbound P₀ h0))
    · exact le_iSup_of_le P₁ (le_iSup_of_le hP₁_mem (hbound P₁ h1))

end OneDimLowerBound

section HighDimLowerBound

/-- **Repaired Corollary 1 (`2 ≤ d` case)**: for `2 ≤ d`, `0 ≤ s`, `1 ≤ p' < ∞`, `1 ≤ q ≤ ∞`,
`m < 1`, and a strict interior constant-`1` Besov witness `‖g₀‖ < L`, the valid minimax risk for
`besovDensityClass d φ s p' q L m` is at least `c * n ^ (-(2 * (1 + s)) / (d + 2 * s))`. -/
theorem cor_smooth_density_lower_bound_ge_two {d : ℕ} (hd : 2 ≤ d)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {s : ℝ} (hs : 0 ≤ s)
    (p' q : ℝ≥0∞) [Fact (1 ≤ p')] [Fact (1 ≤ q)] (hp' : p' ≠ ⊤) {L m : ℝ} (hm : m < 1)
    (hg₀ : ∃ g₀ : TauCeti.BesovSpace ℂ φ s p' q, ‖g₀‖ < L ∧
      ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), tsupport ψ ⊆ interior (unitCube d) →
        g₀.toDistr ψ = ∫ x, ψ x)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      ENNReal.ofReal (c * (n : ℝ) ^ (-(2 * (1 + s)) / ((d : ℝ) + 2 * s))) ≤
        validminimaxrisk n μ (besovDensityClass d φ s p' q L m) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨g₀, hg₀_norm, hg₀_eq⟩ := hg₀
  let k₀ : ℕ := Nat.ceil s + 1
  obtain ⟨η, ψ₀, Φ₀, M_ψ, c_lip, c_pair, hη_cpt, hη_supp, hψ₀_cpt, hψ₀_supp, -, hΦ₀_supp,
    hψ₀_eq, hψ₀_int0, hM_ψ_pos, hψ₀_bdd, hc_lip_pos, hΦ₀_lip, hΦ₀_bdd, hc_pair_pos, hpair_eq⟩ :=
    exists_witness_pair d hd1 k₀ (by omega)
  obtain ⟨C_bes, hC_bes, hbes_dyadic⟩ :=
    norm_toBesovSpaceCLM_dyadic_le hd1 φ hs p' q hp' η hη_cpt hη_supp
  let c₀ := min ((1 - m) / (2 * M_ψ)) (min (1 / (2 * M_ψ)) ((L - ‖g₀‖) / (2 * (C_bes + 1))))
  have hc₀_pos : 0 < c₀ := lt_min (div_pos (sub_pos.mpr hm) (by positivity))
    (lt_min (div_pos one_pos (by positivity)) (div_pos (sub_pos.mpr hg₀_norm) (by positivity)))
  let I_ψ := ∫ x in unitCube d, ψ₀ x ^ 2
  have hI_ψ_eq : I_ψ = ∫ x, ψ₀ x ^ 2 := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
    by simp [image_eq_zero_of_notMem_tsupport fun hx' ↦ hx (interior_subset (hψ₀_supp hx'))]
  let K₀ := 8 * c₀ ^ 2 * I_ψ
  have hK₀_nn : 0 ≤ K₀ :=
    mul_nonneg (by positivity) (setIntegral_nonneg (measurableSet_unitCube d) fun _ _ ↦ sq_nonneg _)
  let α_exp : ℝ := (d : ℝ) + 2 * s; have hα_pos : 0 < α_exp := by positivity
  let c : ℝ := (c₀ * c_pair * 4⁻¹ * Real.exp (-K₀)) ^ 2 * (2 : ℝ) ^ (-(2 * (1 + s)))
  refine ⟨c, by positivity, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hexp : -(2 * (1 + s)) / ((d : ℝ) + 2 * s) ≠ 0 := div_ne_zero (by linarith) hα_pos.ne'
    simp [Real.zero_rpow hexp]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hd2_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hex_k : ∃ k : ℕ, (n : ℝ) ≤ (2 : ℝ) ^ (α_exp * (k : ℝ)) := ⟨n, by
      refine (show (n : ℝ) ≤ (2 : ℝ) ^ (n : ℕ) by exact_mod_cast Nat.lt_two_pow_self.le).trans ?_
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (le_mul_of_one_le_left (Nat.cast_nonneg n) (by dsimp [α_exp]; linarith))⟩
    classical
    let k := Nat.find hex_k
    have hk_spec : (n : ℝ) ≤ (2 : ℝ) ^ (α_exp * (k : ℝ)) := Nat.find_spec hex_k
    let r_k : ℝ := (2 : ℝ) ^ k; have hr_k : 0 < r_k := by positivity
    have hk_pow_lb : (2 : ℝ) ^ (-(2 * (1 + s))) * (n : ℝ) ^ (-(2 * (1 + s)) / α_exp) ≤
        ((2 : ℝ) ^ (-(1 + s) * (k : ℝ))) ^ 2 := by
      rw [show ((2 : ℝ) ^ (-(1 + s) * (k : ℝ))) ^ 2 = (2 : ℝ) ^ (-(2 * (1 + s)) * (k : ℝ)) by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; push_cast; ring]
      rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
      · rw [hk0] at hk_spec ⊢
        have hn1 : (n : ℝ) = 1 := le_antisymm (by simpa using hk_spec) (by exact_mod_cast hn)
        simp only [hn1, Real.one_rpow, mul_one, CharP.cast_eq_zero, mul_zero, Real.rpow_zero]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith [hs])
      · have hk_lt : (2 : ℝ) ^ (α_exp * ((k - 1 : ℕ) : ℝ)) < (n : ℝ) :=
          not_le.mp (Nat.find_min hex_k (Nat.sub_lt hk_pos one_pos))
        have hk_ub : (2 : ℝ) ^ (α_exp * (k : ℝ)) < (2 : ℝ) ^ α_exp * (n : ℝ) := by
          rw [show (2 : ℝ) ^ (α_exp * (k : ℝ)) =
              (2 : ℝ) ^ α_exp * (2 : ℝ) ^ (α_exp * ((k - 1 : ℕ) : ℝ)) by
            rw [← Real.rpow_add zero_lt_two]; congr 1; rw [Nat.cast_sub hk_pos, Nat.cast_one]; ring]
          exact mul_lt_mul_of_pos_left hk_lt (by positivity)
        have hz_np : -(2 * (1 + s)) / α_exp ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hα_pos.le
        have hrp := Real.rpow_le_rpow_of_nonpos (by positivity) hk_ub.le hz_np
        rwa [Real.mul_rpow (by positivity) hn_pos.le, ← Real.rpow_mul zero_le_two,
          mul_div_cancel₀ _ hα_pos.ne', ← Real.rpow_mul zero_le_two,
          show α_exp * (k : ℝ) * (-(2 * (1 + s)) / α_exp) = -(2 * (1 + s)) * (k : ℝ) by
            field_simp [hα_pos.ne']] at hrp
    let ε : ℝ := c₀ * (2 : ℝ) ^ (-s * (k : ℝ)); have hε_pos : 0 < ε := by positivity
    have hε_le : ε ≤ c₀ := mul_le_of_le_one_right hc₀_pos.le
      (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by nlinarith))
    let I := Fin d → Fin (2 ^ k); let Ω := I → Bool
    let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
    have hsgn_abs : ∀ b, |sgn b| ≤ 1 := fun b ↦ by cases b <;> norm_num [sgn]
    let hσ_fn : Ω → SR d := fun σ ↦ ε • dyadicPerturb ψ₀ hψ₀_cpt k fun a ↦ sgn (σ a)
    have hh_supp : ∀ σ, tsupport (hσ_fn σ : _ → ℝ) ⊆ interior (unitCube d) := fun σ ↦
      (closure_mono (Function.support_const_smul_subset ε _)).trans
        (tsupport_dyadicPerturb_subset ψ₀ hψ₀_cpt hψ₀_supp k _)
    have hh_bd : ∀ σ x, |hσ_fn σ x| ≤ min ((1 - m) / 2) (1 / 2) := fun σ x ↦ by
      have hpert : |dyadicPerturb ψ₀ hψ₀_cpt k (fun a ↦ sgn (σ a)) x| ≤ M_ψ := by
        rw [dyadicPerturb_apply]
        exact dyadic_sum_abs_le hψ₀_supp hM_ψ_pos.le hψ₀_bdd _ (fun a ↦ hsgn_abs (σ a)) x
      exact abs_mul_le_min_half
        (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)))
        hM_ψ_pos hε_pos.le hε_le hpert
    have hh_half : ∀ σ x, 1 / 2 ≤ 1 + hσ_fn σ x := fun σ x ↦ by
      have := (abs_le.mp ((hh_bd σ x).trans (min_le_right _ _))).1
      change 1 / 2 ≤ 1 + hσ_fn σ x; linarith
    have hh_int0 : ∀ σ, ∫ x, hσ_fn σ x = 0 := fun σ ↦ by
      simp only [hσ_fn, smul_apply, smul_eq_mul, dyadicPerturb_def, sum_apply, integral_const_mul]
      rw [integral_finsetSum Finset.univ fun a _ ↦
        (schwartzRescale ψ₀ hψ₀_cpt hr_k.ne' (gridCorner d k a)).integrable.const_mul _]
      simp [integral_const_mul, integral_comp_affine _ hr_k, hψ₀_int0]
    have hh_bes : ∀ σ, ‖SchwartzMap.toBesovSpaceCLM ℂ φ s p' q (toComplex (hσ_fn σ))‖ ≤ L - ‖g₀‖ :=
      fun σ ↦ by
      rw [show toComplex (hσ_fn σ) = (ε : ℂ) • toComplex (dyadicPerturb ψ₀ hψ₀_cpt k fun a ↦
          sgn (σ a)) from toComplex_smul ε _, map_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hε_pos.le]
      have h_eq : dyadicPerturb ψ₀ hψ₀_cpt k (fun a ↦ sgn (σ a)) =
          dyadicPerturb ((∂_{(PiLp.single 2 ⟨0, hd1⟩ 1 : Euc d)})^[2 * k₀] η)
            (hasCompactSupport_iterate_lineDerivOp _ η hη_cpt (2 * k₀)) k fun a ↦ sgn (σ a) := by
        ext x; simp only [dyadicPerturb_apply, hψ₀_eq]
      have hb := hbes_dyadic k (fun a ↦ sgn (σ a)) (fun a ↦ hsgn_abs (σ a)); rw [← h_eq] at hb
      calc ε * ‖SchwartzMap.toBesovSpaceCLM ℂ φ s p' q
            (toComplex (dyadicPerturb ψ₀ hψ₀_cpt k fun a ↦ sgn (σ a)))‖
          ≤ (c₀ * (2 : ℝ) ^ (-s * (k : ℝ))) * (C_bes * (2 : ℝ) ^ (s * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hb hε_pos.le
        _ = c₀ * C_bes := by
            rw [mul_mul_mul_comm, ← Real.rpow_add zero_lt_two, neg_mul, neg_add_cancel,
              Real.rpow_zero, mul_one]
        _ ≤ L - ‖g₀‖ := mul_le_sub_of_le_div hc₀_pos.le le_rfl
            ((min_le_right _ _).trans (min_le_right _ _)) hC_bes hg₀_norm
    let P_σ : Ω → Measure (Euc d) := fun σ ↦
      volume.withDensity fun x ↦ ENNReal.ofReal ((unitCube d).indicator (fun y ↦ 1 + hσ_fn σ y) x)
    have hP_prob : ∀ σ, IsProbabilityMeasure (P_σ σ) ∧ P_σ σ ∈ besovDensityClass d φ s p' q L m :=
      fun σ ↦ mem_besovDensityClass_one_add hg₀_eq (hσ_fn σ) (hh_supp σ) (hh_int0 σ) (hh_bd σ)
        (hh_bes σ)
    let μσ : Ω → Measure (Fin n → Euc d) := fun σ ↦ iidSampleMeasure n (P_σ σ)
    have hkl_flip : ∀ (σ : Ω) (a : I),
        klDiv (μσ (Function.update σ a (!σ a))) (μσ σ) ≤ ENNReal.ofReal K₀ := fun σ a ↦ by
      have := (hP_prob (Function.update σ a (!σ a))).1; have := (hP_prob σ).1
      refine (klDiv_iid_one_add_pair_le n (hσ_fn (Function.update σ a (!σ a))) (hσ_fn σ)
        (fun x _ ↦ by linarith [hh_half (Function.update σ a (!σ a)) x]) (fun x _ ↦ hh_half σ x)
        _ _ rfl rfl).trans (ENNReal.ofReal_le_ofReal ?_)
      let σ' := Function.update σ a (!σ a)
      have hdiff_eq : ∀ x, (hσ_fn σ' x - hσ_fn σ x) ^ 2 =
          (4 * ε ^ 2) * ψ₀ (r_k • (x - gridCorner d k a)) ^ 2 := fun x ↦ by
        have hsub : hσ_fn σ' x - hσ_fn σ x =
            ε * ∑ b : I, (sgn (σ' b) - sgn (σ b)) * ψ₀ (r_k • (x - gridCorner d k b)) := by
          simp only [hσ_fn, dyadicPerturb_apply, smul_apply, smul_eq_mul,
            r_k, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
        rw [hsub, Finset.sum_eq_single a (fun b _ hba ↦ by simp [σ', hba])
          (fun h ↦ absurd (Finset.mem_univ a) h)]
        have hsq4 : (sgn (σ' a) - sgn (σ a)) ^ 2 = 4 := by
          dsimp [σ']; rw [Function.update_self]; cases σ a <;> norm_num [sgn]
        rw [mul_pow, mul_pow (sgn (σ' a) - sgn (σ a)), hsq4]; ring
      have hsq_int : Integrable (fun x ↦ ψ₀ (r_k • (x - gridCorner d k a)) ^ 2) volume := by
        simpa [schwartzRescale_apply, Real.norm_eq_abs, sq_abs] using
          ((schwartzRescale ψ₀ hψ₀_cpt hr_k.ne' (gridCorner d k a)).memLp 2
            volume).integrable_norm_rpow (by norm_num) (by norm_num)
      have hint_le :
          ∫ x in unitCube d, (hσ_fn σ' x - hσ_fn σ x) ^ 2 ≤ (4 * ε ^ 2) * ((r_k ^ d)⁻¹ * I_ψ) := by
        rw [setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ hdiff_eq x,
          integral_const_mul]
        refine mul_le_mul_of_nonneg_left
          ((setIntegral_le_integral hsq_int (ae_of_all _ fun _ ↦ sq_nonneg _)).trans_eq ?_)
          (by positivity)
        rw [integral_comp_affine (fun u ↦ ψ₀ u ^ 2) hr_k _, ← hI_ψ_eq]
      have hpow_eq : ε ^ 2 * (r_k ^ d)⁻¹ = c₀ ^ 2 * ((2 : ℝ) ^ (α_exp * (k : ℝ)))⁻¹ := by
        have h1 : ((2 : ℝ) ^ (-s * (k : ℝ))) ^ 2 = (2 : ℝ) ^ (-(2 * s * (k : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; congr 1; push_cast; ring
        have h2 : (r_k ^ d)⁻¹ = (2 : ℝ) ^ (-((d : ℝ) * (k : ℝ))) := by
          dsimp [r_k]; rw [← Real.rpow_natCast ((2 : ℝ) ^ k), ← Real.rpow_natCast,
            ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two, mul_comm (k : ℝ)]
        rw [show ε = c₀ * (2 : ℝ) ^ (-s * (k : ℝ)) from rfl, mul_pow, h1, h2, mul_assoc,
          ← Real.rpow_add zero_lt_two,
          show -(2 * s * (k : ℝ)) + -((d : ℝ) * (k : ℝ)) = -(α_exp * (k : ℝ)) by
            dsimp [α_exp]; ring, Real.rpow_neg zero_le_two]
      calc 2 * (n : ℝ) * ∫ x in unitCube d, (hσ_fn σ' x - hσ_fn σ x) ^ 2
          ≤ 2 * (n : ℝ) * ((4 * ε ^ 2) * ((r_k ^ d)⁻¹ * I_ψ)) :=
            mul_le_mul_of_nonneg_left hint_le (by positivity)
        _ = K₀ * ((n : ℝ) / (2 : ℝ) ^ (α_exp * (k : ℝ))) := by
            rw [show 2 * (n : ℝ) * (4 * ε ^ 2 * ((r_k ^ d)⁻¹ * I_ψ)) =
                (8 * (ε ^ 2 * (r_k ^ d)⁻¹) * I_ψ) * (n : ℝ) by ring, hpow_eq]
            dsimp [K₀]; ring
        _ ≤ K₀ * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hk_spec) hK₀_nn
        _ = K₀ := mul_one K₀
    let α_sep : ℝ := ε * r_k⁻¹ * (r_k ^ d)⁻¹ * c_pair; have hα_sep_pos : 0 < α_sep := by positivity
    let r_target : ℝ := (Fintype.card I : ℝ) * α_sep * 4⁻¹ * Real.exp (-K₀)
    have hr_target_sq : c * (n : ℝ) ^ (-(2 * (1 + s)) / α_exp) ≤ r_target ^ 2 := by
      have hcard_I : (Fintype.card I : ℝ) * (r_k ^ d)⁻¹ = 1 := by
        dsimp [I, r_k]; rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast
        rw [← pow_mul, mul_inv_cancel₀ (by positivity)]
      have hpow_m1s : (2 : ℝ) ^ (-s * (k : ℝ)) * r_k⁻¹ = (2 : ℝ) ^ (-(1 + s) * (k : ℝ)) := by
        dsimp [r_k]; rw [← Real.rpow_natCast, ← Real.rpow_neg zero_le_two,
          ← Real.rpow_add zero_lt_two]; congr 1; ring
      have hprod_eq : (Fintype.card I : ℝ) * α_sep = c₀ * c_pair * (2 : ℝ) ^ (-(1 + s) * (k : ℝ)) :=
        calc (Fintype.card I : ℝ) * (ε * r_k⁻¹ * (r_k ^ d)⁻¹ * c_pair)
            = ((Fintype.card I : ℝ) * (r_k ^ d)⁻¹) *
                (c₀ * ((2 : ℝ) ^ (-s * (k : ℝ)) * r_k⁻¹) * c_pair) := by dsimp [α_sep, ε]; ring
          _ = c₀ * c_pair * (2 : ℝ) ^ (-(1 + s) * (k : ℝ)) := by
              rw [hcard_I, one_mul, hpow_m1s]; ring
      dsimp [r_target, c]; rw [hprod_eq,
        show (c₀ * c_pair * (2 : ℝ) ^ (-(1 + s) * (k : ℝ)) * 4⁻¹ * Real.exp (-K₀)) ^ 2 =
          (c₀ * c_pair * 4⁻¹ * Real.exp (-K₀)) ^ 2 * ((2 : ℝ) ^ (-(1 + s) * (k : ℝ))) ^ 2 by ring,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left hk_pow_lb (by positivity)
    let φ_fn : I → Euc d → ℝ := fun a x ↦ r_k⁻¹ * Φ₀ (r_k • (x - gridCorner d k a))
    have hφ_cont : ∀ a, Continuous (φ_fn a) := fun a ↦ continuous_const.mul
      (hΦ₀_lip.continuous.comp ((continuous_id.sub continuous_const).const_smul r_k))
    have hφ_bdd : ∀ a x, |φ_fn a x| ≤ c_lip := fun a x ↦ by
      dsimp only [φ_fn]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hr_k.le)]
      exact (mul_le_mul (inv_le_one_of_one_le₀ (by dsimp [r_k]; exact_mod_cast Nat.one_le_two_pow))
        (hΦ₀_bdd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul c_lip)
    have hφ_mean : ∀ σ a,
        ∫ x, φ_fn a x ∂(P_σ σ) - ∫ x, φ_fn a x ∂(unifUnitCube d) = sgn (σ a) * α_sep := by
      intro σ a
      rw [integral_withDensity_one_add_mul (hφ_cont a) (hφ_bdd a) (hσ_fn σ) (hh_supp σ)
        (fun x _ ↦ by linarith [hh_half σ x])]
      have hterm_int : ∀ b : I, Integrable (fun x ↦ sgn (σ b) * (Φ₀ (r_k • (x - gridCorner d k a)) *
          schwartzRescale ψ₀ hψ₀_cpt hr_k.ne' (gridCorner d k b) x)) volume := fun b ↦
        ((schwartzRescale ψ₀ hψ₀_cpt hr_k.ne' (gridCorner d k b)).integrable.bdd_mul
          (hΦ₀_lip.continuous.comp ((continuous_id.sub continuous_const).const_smul
            r_k)).aestronglyMeasurable
          (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hΦ₀_bdd _)).const_mul _
      have hexp_int : (fun x ↦ φ_fn a x * hσ_fn σ x) = fun x ↦ (r_k⁻¹ * ε) * ∑ b : I,
          sgn (σ b) * (Φ₀ (r_k • (x - gridCorner d k a)) *
            schwartzRescale ψ₀ hψ₀_cpt hr_k.ne' (gridCorner d k b) x) := by
        ext x; simp only [φ_fn, hσ_fn, dyadicPerturb_apply, smul_apply, smul_eq_mul,
          schwartzRescale_apply, Finset.mul_sum, r_k]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
      rw [hexp_int, integral_const_mul, integral_finsetSum Finset.univ fun b _ ↦ hterm_int b,
        Finset.sum_eq_single a (fun b _ hba ↦ by
            have hz : ∀ x, Φ₀ (r_k • (x - gridCorner d k a)) *
                ψ₀ (r_k • (x - gridCorner d k b)) = 0 := fun x ↦ by
              by_cases ha : r_k • (x - gridCorner d k a) ∈ interior (unitCube d)
              · have hnb : r_k • (x - gridCorner d k b) ∉ interior (unitCube d) := fun hb ↦
                  hba (eq_of_smul_sub_mem_interior hb ha)
                simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hnb (hψ₀_supp hm)]
              · simp [image_eq_zero_of_notMem_tsupport fun hm ↦ ha (hΦ₀_supp hm)]
            simp [hz]) (fun h ↦ absurd (Finset.mem_univ a) h),
        integral_const_mul, show (fun x ↦ Φ₀ (r_k • (x - gridCorner d k a)) *
          schwartzRescale ψ₀ hψ₀_cpt hr_k.ne' (gridCorner d k a) x) =
            fun x ↦ (fun u ↦ Φ₀ u * ψ₀ u) (r_k • (x - gridCorner d k a)) from funext fun _ ↦
              by rw [schwartzRescale_apply],
        integral_comp_affine (fun u ↦ Φ₀ u * ψ₀ u) hr_k, hpair_eq]
      dsimp [α_sep]; ring
    refine (le_trans ?_ (wtwominimaxrisk_le_validminimaxrisk n μ _)).trans_eq rfl
    refine le_wtwominimaxrisk fun ν_hat hν_hat ↦ ?_
    let d_diff : I → (Fin n → Euc d) → ℝ := fun a y ↦
      ∫ x, φ_fn a x ∂(ν_hat y : Measure (Euc d)) - ∫ x, φ_fn a x ∂(unifUnitCube d)
    have hd_meas : ∀ a, Measurable (d_diff a) := fun a ↦
      ((measurable_integral_of_bounded (hφ_cont a).measurable (hφ_bdd a)).comp hν_hat).sub_const _
    have hd_bdd : ∀ a y, |d_diff a y| ≤ 2 * c_lip := fun a y ↦ by
      have := (ν_hat y).prop
      exact (abs_sub _ _).trans <| (add_le_add
        (abs_integral_le_of_bounded _ (hφ_cont a).measurable (hφ_bdd a))
        (abs_integral_le_of_bounded _ (hφ_cont a).measurable (hφ_bdd a))).trans_eq (by ring)
    let τ_hat : (Fin n → Euc d) → Ω := fun y a ↦ decide (0 ≤ d_diff a y)
    let Z : Ω → (Fin n → Euc d) → ℝ := fun σ y ↦ ∑ a : I, |d_diff a y - sgn (σ a) * α_sep|
    have hZ_meas : ∀ σ : Ω, Measurable (Z σ) := fun σ ↦
      Finset.measurable_sum Finset.univ fun a _ ↦
        continuous_abs.measurable.comp ((hd_meas a).sub_const _)
    have hbdd_a : ∀ (σ : Ω) (a : I) (y : Fin n → Euc d),
        |d_diff a y - sgn (σ a) * α_sep| ≤ 2 * c_lip + α_sep := fun σ a y ↦
      (abs_sub _ _).trans <| add_le_add (hd_bdd a y) <| by
        rw [abs_mul, abs_of_nonneg hα_sep_pos.le]
        exact mul_le_of_le_one_left hα_sep_pos.le (hsgn_abs _)
    have hZ_bdd : ∀ (σ : Ω) (y : Fin n → Euc d),
        |Z σ y| ≤ (Fintype.card I : ℝ) * (2 * c_lip + α_sep) := fun σ y ↦ by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
      exact (Finset.sum_le_sum fun a _ ↦ hbdd_a σ a y).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
    have hZ_w1 : ∀ (σ : Ω) (y : Fin n → Euc d),
        ENNReal.ofReal |Z σ y| ≤ wassersteinEDist 1 (ν_hat y : Measure _) (P_σ σ) :=
      fun σ y ↦ by
      have := (hP_prob σ).1; have := (ν_hat y).prop
      let τ : I → ℝ := fun a ↦ if sgn (σ a) * α_sep ≤ d_diff a y then 1 else -1
      have hτ_abs : ∀ a, |τ a| ≤ 1 := fun a ↦ by dsimp [τ]; split_ifs <;> norm_num
      let Φ_τ : Euc d → ℝ := fun x ↦ r_k⁻¹ * ∑ a, τ a * Φ₀ (r_k • (x - gridCorner d k a))
      have hΦ_τ_lip : LipschitzWith 1 Φ_τ := lipschitzWith_dyadic_sum Φ₀ hΦ₀_supp hΦ₀_lip k τ hτ_abs
      have hΦ_τ_bdd : ∀ x, |Φ_τ x| ≤ c_lip := fun x ↦ by
        dsimp only [Φ_τ]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hr_k.le)]
        exact (mul_le_mul (inv_le_one_of_one_le₀
            (by dsimp [r_k]; exact_mod_cast Nat.one_le_two_pow))
          (dyadic_sum_abs_le hΦ₀_supp hc_lip_pos.le hΦ₀_bdd τ hτ_abs x) (abs_nonneg _)
          zero_le_one).trans_eq (one_mul c_lip)
      have hΦ_τ_int : ∀ (P : Measure (Euc d)) [IsProbabilityMeasure P],
          ∫ x, Φ_τ x ∂P = ∑ a : I, τ a * ∫ x, φ_fn a x ∂P := fun P _ ↦ by
        have hsum_eq : Φ_τ = fun x ↦ ∑ a : I, τ a * φ_fn a x := by
          ext x; simp only [Φ_τ, φ_fn, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦ by ring
        have hint_a : ∀ a : I, Integrable (fun x ↦ τ a * φ_fn a x) P := fun a ↦
          integrable_of_abs_le P ((hφ_cont a).measurable.const_mul (τ a)) fun x ↦ by
            rw [abs_mul]; exact (mul_le_mul (hτ_abs a) (hφ_bdd a x)
              (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        rw [hsum_eq]; dsimp only; rw [integral_finsetSum Finset.univ fun a _ ↦ hint_a a]
        exact Finset.sum_congr rfl fun a _ ↦ integral_const_mul _ _
      have hdiff_eq : ∫ x, Φ_τ x ∂(ν_hat y : Measure _) - ∫ x, Φ_τ x ∂(P_σ σ) = Z σ y := by
        rw [hΦ_τ_int _, hΦ_τ_int _, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← mul_sub, show ∫ x, φ_fn a x ∂(ν_hat y : Measure _) - ∫ x, φ_fn a x ∂(P_σ σ) =
            d_diff a y - sgn (σ a) * α_sep by dsimp [d_diff]; linarith [hφ_mean σ a]]
        dsimp [τ]; split_ifs with h
        · rw [one_mul, abs_of_nonneg (sub_nonneg.mpr h)]
        · rw [neg_one_mul, abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]
      rw [← hdiff_eq]
      exact ofReal_abs_integral_sub_le_wassersteinEDist_one _ (P_σ σ) hΦ_τ_lip hΦ_τ_bdd
    let S : Ω → I → Set (Fin n → Euc d) := fun σ a ↦ {y | τ_hat y a ≠ σ a}
    have hS_meas : ∀ σ a, MeasurableSet (S σ a) := fun σ a ↦ by
      dsimp [S, τ_hat]; cases hσa : σ a
      · simpa [hσa] using measurableSet_le measurable_const (hd_meas a)
      · simpa [hσa] using measurableSet_lt (hd_meas a) measurable_const
    have hS_flip : ∀ σ a, S (Function.update σ a (!σ a)) a = (S σ a)ᶜ := fun σ a ↦ by
      ext y; simp only [S, mem_compl_iff]
      change (τ_hat y a ≠ Function.update σ a (!σ a) a) ↔ ¬(τ_hat y a ≠ σ a)
      rw [Function.update_self]; cases τ_hat y a <;> cases σ a <;> decide
    obtain ⟨σ₀, hσ₀_avg⟩ := assouad_hypercube_average μσ
      (fun σ ↦ by have := (hP_prob σ).1; dsimp [μσ]; infer_instance) S hS_meas hS_flip hK₀_nn
      hkl_flip
    have hσ₀ : r_target ≤ α_sep * ∑ a : I, (μσ σ₀).real (S σ₀ a) :=
      (show r_target = α_sep * ((Fintype.card I : ℝ) * (4⁻¹ * Real.exp (-K₀))) by
        dsimp [r_target]; ring) ▸ mul_le_mul_of_nonneg_left hσ₀_avg hα_sep_pos.le
    have := (hP_prob σ₀).1
    have hZ_int : r_target ≤ ∫ y, |Z σ₀ y| ∂(μσ σ₀) := by
      have hint_a : ∀ a : I, Integrable (fun y ↦ |d_diff a y - sgn (σ₀ a) * α_sep|) (μσ σ₀) :=
        fun a ↦ integrable_of_abs_le (μσ σ₀)
          (continuous_abs.measurable.comp ((hd_meas a).sub_const _))
          fun y ↦ by simpa [abs_abs] using hbdd_a σ₀ a y
      have hterm_le : ∀ a : I, α_sep * (μσ σ₀).real (S σ₀ a) ≤
          ∫ y, |d_diff a y - sgn (σ₀ a) * α_sep| ∂(μσ σ₀) := fun a ↦
        mul_measureReal_le_integral_abs (μσ σ₀) ((hd_meas a).sub_const _) (hbdd_a σ₀ a)
          (hS_meas σ₀ a) fun y hy ↦ by
            dsimp [S, τ_hat] at hy; cases hσa : σ₀ a
            · have h0 : 0 ≤ d_diff a y := by simpa [hσa] using hy
              rw [show sgn false = -1 from rfl, neg_one_mul, sub_neg_eq_add,
                abs_of_nonneg (by linarith)]; linarith
            · have h0 : d_diff a y < 0 := by simpa [hσa] using hy
              rw [show sgn true = 1 from rfl, one_mul, abs_of_neg (by linarith)]; linarith
      calc r_target ≤ α_sep * ∑ a : I, (μσ σ₀).real (S σ₀ a) := hσ₀
        _ = ∑ a : I, α_sep * (μσ σ₀).real (S σ₀ a) := Finset.mul_sum _ _ _
        _ ≤ ∑ a : I, ∫ y, |d_diff a y - sgn (σ₀ a) * α_sep| ∂(μσ σ₀) :=
            Finset.sum_le_sum fun a _ ↦ hterm_le a
        _ = ∫ y, Z σ₀ y ∂(μσ σ₀) := (integral_finsetSum Finset.univ fun a _ ↦ hint_a a).symm
        _ = ∫ y, |Z σ₀ y| ∂(μσ σ₀) := integral_congr_ae (ae_of_all _ fun y ↦
            (abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).symm)
    refine le_iSup_of_le (P_σ σ₀) (le_iSup_of_le (hP_prob σ₀).2 ?_)
    exact (ENNReal.ofReal_le_ofReal hr_target_sq).trans
      (ofReal_sq_integral_le_lintegral_wasserstein_sq
        (P_σ σ₀) ν_hat (hZ_meas σ₀) (hZ_bdd σ₀) (hZ_w1 σ₀) (by positivity) hZ_int)

end HighDimLowerBound

section UnifiedCorollary1

/-- **Repaired Corollary 1 (`cor:smooth-density-valid map-lower-bound`)**: for `d ≥ 1`, `0 ≤ s`,
`1 ≤ p' < ∞`, `1 ≤ q ≤ ∞`, `m < 1`, and strict interior constant-`1` Besov witness `‖g₀‖ < L`,
the valid minimax risk for `besovDensityClass d φ s p' q L m` is at least `c * n⁻¹` when `d = 1`
and `c * n ^ (-(2 * (1 + s)) / (d + 2 * s))` when `d ≥ 2`. -/
theorem cor_smooth_density_valid_map_lower_bound {d : ℕ} (hd : 1 ≤ d)
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))) {s : ℝ} (hs : 0 ≤ s)
    (p' q : ℝ≥0∞) [Fact (1 ≤ p')] [Fact (1 ≤ q)] (hp' : p' ≠ ⊤) {L m : ℝ} (hm : m < 1)
    (hg₀ : ∃ g₀ : TauCeti.BesovSpace ℂ φ s p' q, ‖g₀‖ < L ∧
      ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ), tsupport ψ ⊆ interior (unitCube d) →
        g₀.toDistr ψ = ∫ x, ψ x)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
      ENNReal.ofReal (c * (if d = 1 then (n : ℝ)⁻¹
        else (n : ℝ) ^ (-(2 * (1 + s)) / ((d : ℝ) + 2 * s)))) ≤
        validminimaxrisk n μ (besovDensityClass d φ s p' q L m) := by
  by_cases hd1 : d = 1
  · subst hd1
    simpa only [↓reduceIte] using cor_smooth_density_lower_bound_one_dim φ s p' q hm hg₀ μ
  · have hd2 : 2 ≤ d := by omega
    simpa [hd1] using cor_smooth_density_lower_bound_ge_two hd2 φ hs p' q hp' hm hg₀ μ

end UnifiedCorollary1

end Papers.arxiv_2606_30574

end
