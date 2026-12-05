module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana Čolović, Xinyu Gao, "Boundedness of
   Bilinear Bessel Potentials", arXiv:2603.15962, https://arxiv.org/abs/2603.15962. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15962.CriticalLineFailure

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Sharpness of Fractional Lorentz Exponents for Bilinear Bessel Potentials

Sharpness counterexamples on the fractional scaling hyperplane `1 / r = 1 / p + 1 / q - s / dim E`
from Ana Čolović and Xinyu Gao, *Notes on Bilinear Bessel Potentials* (`arXiv:2603.15962v1`,
Section 7.2):
1. **Interior fractional sharpness**: for `1 < p, q < ∞` and
   `1 / p + 1 / q < 1 / α`, `𝒥_s` fails to map `L^p(E) × L^q(E)` into `L^{r, α}(E)`.
2. **Single-endpoint fractional sharpness**: for
   `1 < p < dim E / s`, `q ∈ {1, ∞}`, and `0 < α < p`, `𝒥_s` fails to map `L^p(E) × L^q(E)` into
   `L^{r, α}(E)`.
3. **Bi-endpoint fractional sharpness**: for `p = 1`, `q = ∞`,
   and `0 < α < ∞`, `𝒥_s` fails to map `L^1(E) × L^∞(E)` into `L^{dim E / (dim E - s), α}(E)`.

## Main declarations

* `Papers.arxiv_2603_15962.exists_not_memLorentz_bilinearBesselPotential_inside`,
  `Papers.arxiv_2603_15962.not_exists_bilinearBesselPotential_lorentz_bound_inside`.
* `Papers.arxiv_2603_15962.exists_not_memLorentz_bilinearBesselPotential_endpoint`,
  `Papers.arxiv_2603_15962.not_exists_bilinearBesselPotential_lorentz_bound_endpoint`.
* `Papers.arxiv_2603_15962.not_exists_bilinearBesselPotential_lorentz_bound_one_top`,
  `Papers.arxiv_2603_15962.exists_not_memLorentz_bilinearBesselPotential_one_top`.

## Source correspondence

* `arxiv-version_1_.tex` (`arXiv:2603.15962v1`, Section 7.2):
  * `\label{item:bessel-inside}`: `exists_not_memLorentz_bilinearBesselPotential_inside`,
    `not_exists_bilinearBesselPotential_lorentz_bound_inside`.
  * `\label{item:bessel-endpoints}`: `exists_not_memLorentz_bilinearBesselPotential_endpoint`,
    `not_exists_bilinearBesselPotential_lorentz_bound_endpoint`.
  * `\label{item:bessel-enpoint-bi}`: `not_exists_bilinearBesselPotential_lorentz_bound_one_top`,
    `exists_not_memLorentz_bilinearBesselPotential_one_top`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2603_15962

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Real

section FractionalSharpness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma eBilinearBesselPotential_eq_subLeft (s : ℝ) (f g : E → ℝ≥0∞) (x : E) :
    eBilinearBesselPotential s f g x =
      ∫⁻ u : E, ENNReal.ofReal (besselKernel s (x - u)) * f u * g ((2 : ℝ) • x - u) := by
  have hmp : MeasurePreserving (fun u : E ↦ x - u) volume volume := by
    simpa [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  rw [eBilinearBesselPotential_def,
    ← hmp.lintegral_comp_emb (Homeomorph.subLeft x).measurableEmbedding]
  refine lintegral_congr fun u ↦ ?_
  have h2 : x + (x - u) = (2 : ℝ) • x - u := by rw [two_smul]; abel
  simp only [sub_sub_cancel, h2]

private lemma bilinearBesselPotential_radialLogProfile_annulus_ge {s : ℝ} (a₁ b₁ a₂ b₂ : ℝ)
    (hs : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ)) (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁)
    (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (hf_int : Integrable (radialLogProfile a₁ b₁ 1 : E → ℝ) volume)
    (hg_int : Integrable (radialLogProfile a₂ b₂ 1 : E → ℝ) volume) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, 0 < ‖x‖ → ‖x‖ < 1 / 8 →
      c * radialLogProfile (a₁ + a₂ - s) (b₁ + b₂) (1 / 8) x ≤
        bilinearBesselPotential s (radialLogProfile a₁ b₁ 1) (radialLogProfile a₂ b₂ 1) x := by
  set n := Module.finrank ℝ E; set d : ℝ := (n : ℝ)
  set f : E → ℝ := radialLogProfile a₁ b₁ 1; set g : E → ℝ := radialLogProfile a₂ b₂ 1
  have hf0 : ∀ z, 0 ≤ f z := radialLogProfile_nonneg (Real.one_le_exp zero_le_one)
  have hg0 : ∀ z, 0 ≤ g z := radialLogProfile_nonneg (Real.one_le_exp zero_le_one)
  set V₁ := volume (ball (0 : E) 1)
  have hV₁ : 0 < V₁.toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨cK, hcK, hriesz_lb⟩ := exists_besselKernel_ge_riesz (E := E) hs hsd
  set c₀ : ℝ := cK * (5 / 2 : ℝ) ^ (s - d) * ((3 / 2 : ℝ) ^ (-a₁) * (2 : ℝ) ^ (-b₁)) *
    ((7 / 2 : ℝ) ^ (-a₂) * (2 : ℝ) ^ (-b₂))
  have hc₀ : 0 < c₀ := by positivity
  set c : ℝ := c₀ * ((1 / 8 : ℝ) ^ n * V₁.toReal)
  refine ⟨c, by positivity, fun x hx0 hx8 ↦ ?_⟩
  have hx1 : ‖x‖ ≤ 1 := hx8.le.trans (by norm_num)
  have hlog_x : 0 < Real.log (Real.exp 1 / ‖x‖) :=
    zero_lt_one.trans_le (one_le_log_exp_one_div hx0 hx1)
  have hint_x := integrable_besselKernel_mul_radialLogProfile hs hsd ha₁ hb₁ le_rfl ha₂ hb₂ le_rfl
    hf_int hg_int (norm_pos_iff.mp hx0)
  rw [← ENNReal.ofReal_le_ofReal_iff (bilinearBesselPotential_nonneg hs hf0 hg0 x),
    ofReal_bilinearBesselPotential_eq_eBilinearBesselPotential hs hf0 hg0 x hint_x,
    eBilinearBesselPotential_eq_subLeft]
  let Ex : Set E := {u : E | ‖x‖ < ‖u‖ ∧ ‖u‖ < (3 / 2 : ℝ) * ‖x‖}
  have hEx_meas : MeasurableSet Ex := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)
  have hvol_Ex : ENNReal.ofReal ((1 / 8 : ℝ) ^ n * ‖x‖ ^ d * V₁.toReal) ≤ volume Ex := by
    have hsub : ball ((5 / 4 : ℝ) • x) ((1 / 8 : ℝ) * ‖x‖) ⊆ Ex := fun u hu ↦ by
      rw [mem_ball, dist_eq_norm] at hu
      have h54 : ‖(5 / 4 : ℝ) • x‖ = (5 / 4 : ℝ) * ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hlb : ‖(5 / 4 : ℝ) • x‖ - ‖(5 / 4 : ℝ) • x - u‖ ≤ ‖u‖ := by
        simpa using norm_sub_norm_le ((5 / 4 : ℝ) • x) ((5 / 4 : ℝ) • x - u)
      have hub : ‖u‖ ≤ ‖(5 / 4 : ℝ) • x‖ + ‖u - (5 / 4 : ℝ) • x‖ := by
        simpa [add_comm] using norm_add_le ((5 / 4 : ℝ) • x) (u - (5 / 4 : ℝ) • x)
      rw [norm_sub_rev] at hlb; rw [h54] at hlb hub; exact ⟨by linarith, by linarith⟩
    refine (le_of_eq ?_).trans (measure_mono hsub)
    rw [Measure.addHaar_ball_of_pos volume _ (by positivity), mul_pow, ← Real.rpow_natCast ‖x‖ n,
      ← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ← ENNReal.ofReal_mul (by positivity)]
  set M_x : ℝ := c₀ * ‖x‖ ^ (s - d - a₁ - a₂) * (Real.log (Real.exp 1 / ‖x‖)) ^ (-(b₁ + b₂))
  have hpt : ∀ u ∈ Ex, ENNReal.ofReal M_x ≤ ENNReal.ofReal (besselKernel s (x - u)) *
      ENNReal.ofReal (f u) * ENNReal.ofReal (g ((2 : ℝ) • x - u)) := fun u ⟨hu1, hu2⟩ ↦ by
    rw [← ENNReal.ofReal_mul (besselKernel_nonneg hs _),
      ← ENNReal.ofReal_mul (mul_nonneg (besselKernel_nonneg hs _) (hf0 _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hxmu_pos : 0 < ‖x - u‖ := by
      have := norm_sub_norm_le u x; rw [norm_sub_rev] at this; linarith
    have hxmu_ub : ‖x - u‖ ≤ (5 / 2 : ℝ) * ‖x‖ := (norm_sub_le x u).trans (by linarith)
    have hk : cK * (5 / 2 : ℝ) ^ (s - d) * ‖x‖ ^ (s - d) ≤ besselKernel s (x - u) := by
      have h1 := hriesz_lb (x - u) (norm_pos_iff.mp hxmu_pos) (hxmu_ub.trans (by linarith))
      have h2 := Real.rpow_le_rpow_of_nonpos hxmu_pos hxmu_ub (sub_nonpos.mpr hsd.le)
      rw [Real.mul_rpow (by norm_num) hx0.le] at h2
      exact (by ring : _ = cK * ((5 / 2 : ℝ) ^ (s - d) * ‖x‖ ^ (s - d))).trans_le
        ((mul_le_mul_of_nonneg_left h2 hcK.le).trans h1)
    have hf_lb := radialLogProfile_ge_of_norm_bounds (c := 3 / 2) ha₁ hb₁ hx0 hx1 (by norm_num)
      (by linarith) hu2.le (by linarith)
    have h2x_lb : ‖x‖ / 2 ≤ ‖(2 : ℝ) • x - u‖ := by
      have h1 := norm_sub_norm_le ((2 : ℝ) • x) u
      rw [norm_smul, Real.norm_of_nonneg zero_le_two] at h1; linarith
    have h2x_ub : ‖(2 : ℝ) • x - u‖ ≤ (7 / 2 : ℝ) * ‖x‖ := by
      refine (norm_sub_le ((2 : ℝ) • x) u).trans ?_
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]; linarith
    have hg_lb := radialLogProfile_ge_of_norm_bounds (c := 7 / 2) ha₂ hb₂ hx0 hx1 (by norm_num)
      h2x_lb h2x_ub (by linarith)
    have hx_pow : ‖x‖ ^ (s - d) * ‖x‖ ^ (-a₁) * ‖x‖ ^ (-a₂) = ‖x‖ ^ (s - d - a₁ - a₂) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; rfl
    have hl_pow : (Real.log (Real.exp 1 / ‖x‖)) ^ (-b₁) * (Real.log (Real.exp 1 / ‖x‖)) ^ (-b₂) =
        (Real.log (Real.exp 1 / ‖x‖)) ^ (-(b₁ + b₂)) := by
      rw [← Real.rpow_add hlog_x]; congr 1; ring
    rw [show M_x = (cK * (5 / 2 : ℝ) ^ (s - d) * ‖x‖ ^ (s - d)) * ((3 / 2 : ℝ) ^ (-a₁) *
        (2 : ℝ) ^ (-b₁) * (‖x‖ ^ (-a₁) * (Real.log (Real.exp 1 / ‖x‖)) ^ (-b₁))) *
        ((7 / 2 : ℝ) ^ (-a₂) * (2 : ℝ) ^ (-b₂) *
          (‖x‖ ^ (-a₂) * (Real.log (Real.exp 1 / ‖x‖)) ^ (-b₂))) by
      dsimp only [M_x, c₀]; rw [← hx_pow, ← hl_pow]; ring]
    exact mul_le_mul (mul_le_mul hk hf_lb (by positivity) (besselKernel_nonneg hs _)) hg_lb
      (by positivity) (mul_nonneg (besselKernel_nonneg hs _) (hf0 _))
  have hprod_eq : M_x * ((1 / 8 : ℝ) ^ n * ‖x‖ ^ d * V₁.toReal) =
      c * radialLogProfile (a₁ + a₂ - s) (b₁ + b₂) (1 / 8) x := by
    rw [radialLogProfile_of_mem hx0 hx8]
    have hx_pow : ‖x‖ ^ (s - d - a₁ - a₂) * ‖x‖ ^ d = ‖x‖ ^ (-(a₁ + a₂ - s)) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    dsimp only [M_x, c, f, g]; rw [← hx_pow]; ring
  calc ENNReal.ofReal (c * radialLogProfile (a₁ + a₂ - s) (b₁ + b₂) (1 / 8) x)
      = ENNReal.ofReal M_x * ENNReal.ofReal ((1 / 8 : ℝ) ^ n * ‖x‖ ^ d * V₁.toReal) := by
          rw [← hprod_eq, ENNReal.ofReal_mul (by dsimp only [M_x]; positivity)]
    _ ≤ ∫⁻ _ in Ex, ENNReal.ofReal M_x := by
          rw [setLIntegral_const]; exact mul_le_mul' le_rfl hvol_Ex
    _ ≤ _ := (setLIntegral_mono' hEx_meas hpt).trans (setLIntegral_le_lintegral _ _)

private lemma lintegral_radialLogProfile_ball_ge [Nontrivial E] {η : ℝ} (hη : 0 ≤ η) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ r₀ : ℝ, 0 < r₀ → r₀ < 1 / 16 →
      ENNReal.ofReal (c₀ * (Real.log (Real.exp 1 / (2 * r₀))) ^ (-η)) ≤
        ∫⁻ z in ball (0 : E) r₀,
          ENNReal.ofReal (radialLogProfile (Module.finrank ℝ E : ℝ) (1 + η) (1 / 8) z) := by
  set n := Module.finrank ℝ E; set d : ℝ := (n : ℝ); set V₁ := volume (ball (0 : E) 1)
  have hV₁ : 0 < V₁.toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  set c₀ : ℝ := (V₁.toReal / 4) * (3 : ℝ) ^ (-(1 + η)); have hc₀ : 0 < c₀ := by positivity
  refine ⟨c₀, hc₀, fun r₀ hr₀ hr16 ↦ ?_⟩
  set L₀ : ℝ := Real.log (Real.exp 1 / (2 * r₀))
  have hL₀_ge1 : 1 ≤ L₀ := one_le_log_exp_one_div (by positivity) (by linarith)
  have hL₀_pos : 0 < L₀ := zero_lt_one.trans_le hL₀_ge1
  set K : ℕ := ⌊L₀⌋₊
  have hL₀_half : L₀ / 2 ≤ (K : ℝ) := by
    have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hL₀_ge1
    linarith [Nat.lt_floor_add_one L₀]
  let A : ℕ → Set E := fun k ↦
    ball (0 : E) (r₀ / (2 : ℝ) ^ k) \ ball (0 : E) (r₀ / (2 : ℝ) ^ (k + 1))
  have hA_meas : ∀ k, MeasurableSet (A k) := fun _ ↦ measurableSet_ball.diff measurableSet_ball
  have hA_disj : Pairwise (Function.onFun Disjoint A) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro z hzi hzj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hzi.2 (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hzj.1).trans_le
        (div_le_div_of_nonneg_left hr₀.le (by positivity) (pow_le_pow_right₀ one_le_two hlt))))
    · exact hij rfl
    · exact hzj.2 (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hzi.1).trans_le
        (div_le_div_of_nonneg_left hr₀.le (by positivity) (pow_le_pow_right₀ one_le_two hgt))))
  have hA_sub : (⋃ k ∈ Finset.range K, A k) ⊆ ball (0 : E) r₀ := fun z hz ↦ by
    rcases mem_iUnion₂.mp hz with ⟨k, _, hzk⟩
    exact mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hzk.1).trans_le
      (div_le_self hr₀.le (one_le_pow₀ one_le_two)))
  set f₁ : E → ℝ := radialLogProfile d (1 + η) (1 / 8)
  have hshell : ∀ k ∈ Finset.range K,
      ENNReal.ofReal ((V₁.toReal / 2) * (3 : ℝ) ^ (-(1 + η)) * L₀ ^ (-(1 + η))) ≤
        ∫⁻ z in A k, ENNReal.ofReal (f₁ z) := fun k hk ↦ by
    have hk_lt : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
    set ρk : ℝ := r₀ / (2 : ℝ) ^ k; have hρk : 0 < ρk := by positivity
    have hρk_half : r₀ / (2 : ℝ) ^ (k + 1) = ρk / 2 := by dsimp only [ρk]; rw [pow_succ]; ring
    have hpt : ∀ z ∈ A k,
        ENNReal.ofReal ((ρk ^ n)⁻¹ * (3 : ℝ) ^ (-(1 + η)) * L₀ ^ (-(1 + η))) ≤
          ENNReal.ofReal (f₁ z) := fun z ⟨hz_in, hz_out⟩ ↦ by
      rw [mem_ball_zero_iff] at hz_in; rw [mem_ball_zero_iff, not_lt, hρk_half] at hz_out
      have hz0 : 0 < ‖z‖ := (half_pos hρk).trans_le hz_out
      have hz8 : ‖z‖ < 1 / 8 :=
        (hz_in.trans_le (div_le_self hr₀.le (one_le_pow₀ one_le_two))).trans (by linarith)
      refine ENNReal.ofReal_le_ofReal ?_
      change _ ≤ radialLogProfile d (1 + η) (1 / 8) z; rw [radialLogProfile_of_mem hz0 hz8]
      have hpow_z : (ρk ^ n)⁻¹ ≤ ‖z‖ ^ (-d) := by
        rw [← Real.rpow_natCast ρk n, ← Real.rpow_neg hρk.le]
        exact Real.rpow_le_rpow_of_nonpos hz0 hz_in.le (neg_nonpos.mpr (Nat.cast_nonneg n))
      have hdiv_ub : Real.exp 1 / ‖z‖ ≤ (Real.exp 1 / (2 * r₀)) * (2 : ℝ) ^ (k + 2) := by
        have hz_ge : (2 * r₀) / (2 : ℝ) ^ (k + 2) ≤ ‖z‖ := by
          refine le_trans ?_ hz_out; dsimp only [ρk]; rw [pow_succ, pow_succ]; ring_nf; exact le_rfl
        exact (div_le_div_of_nonneg_left (Real.exp_pos 1).le (by positivity) hz_ge).trans_eq
          (by field_simp [hr₀.ne'])
      have hlog_ub : Real.log (Real.exp 1 / ‖z‖) ≤ 3 * L₀ := by
        calc Real.log (Real.exp 1 / ‖z‖)
            ≤ Real.log ((Real.exp 1 / (2 * r₀)) * (2 : ℝ) ^ (k + 2)) :=
              Real.log_le_log (by positivity) hdiv_ub
          _ = L₀ + ((k : ℝ) + 2) * Real.log 2 := by
              rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
          _ ≤ 3 * L₀ := by
              nlinarith [Nat.floor_le hL₀_pos.le, log_two_le_one, Real.log_nonneg one_le_two]
      have hlog_z := zero_lt_one.trans_le (one_le_log_exp_one_div hz0 (hz8.le.trans (by norm_num)))
      have hlog_lb : (3 : ℝ) ^ (-(1 + η)) * L₀ ^ (-(1 + η)) ≤
          (Real.log (Real.exp 1 / ‖z‖)) ^ (-(1 + η)) := by
        rw [← Real.mul_rpow (by norm_num) hL₀_pos.le]
        exact Real.rpow_le_rpow_of_nonpos hlog_z hlog_ub (by linarith)
      exact (mul_assoc _ _ _).trans_le (mul_le_mul hpow_z hlog_lb (by positivity) (by positivity))
    have hvol_Ak : ENNReal.ofReal (ρk ^ n * (V₁.toReal / 2)) ≤ volume (A k) := by
      have h1 := volume_dyadic_annulus_ge (E := E) hρk
      change _ ≤ volume (ball (0 : E) ρk \ ball (0 : E) (r₀ / (2 : ℝ) ^ (k + 1)))
      rwa [hρk_half, show ρk ^ n * (V₁.toReal / 2) = ρk ^ n / 2 * V₁.toReal by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    calc ENNReal.ofReal ((V₁.toReal / 2) * (3 : ℝ) ^ (-(1 + η)) * L₀ ^ (-(1 + η)))
        = ENNReal.ofReal ((ρk ^ n)⁻¹ * (3 : ℝ) ^ (-(1 + η)) * L₀ ^ (-(1 + η))) *
            ENNReal.ofReal (ρk ^ n * (V₁.toReal / 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hρk.ne']
      _ ≤ ∫⁻ z in A k, ENNReal.ofReal (f₁ z) := (mul_le_mul' le_rfl hvol_Ak).trans
          ((setLIntegral_const _ _).symm.trans_le (setLIntegral_mono' (hA_meas k) hpt))
  have hreal_lb : c₀ * L₀ ^ (-η) ≤
      (K : ℝ) * ((V₁.toReal / 2) * (3 : ℝ) ^ (-(1 + η)) * L₀ ^ (-(1 + η))) := by
    have hpow : L₀ * L₀ ^ (-(1 + η)) = L₀ ^ (-η) :=
      (by rw [Real.rpow_one] : L₀ * L₀ ^ (-(1 + η)) = L₀ ^ (1 : ℝ) * L₀ ^ (-(1 + η))).trans
        (by rw [← Real.rpow_add hL₀_pos]; congr 1; ring)
    exact (by dsimp only [c₀]; rw [← hpow]; ring : c₀ * L₀ ^ (-η) =
      (L₀ / 2) * ((V₁.toReal / 2) * (3 : ℝ) ^ (-(1 + η)) * L₀ ^ (-(1 + η)))).trans_le
      (mul_le_mul_of_nonneg_right hL₀_half (by positivity))
  calc ENNReal.ofReal (c₀ * L₀ ^ (-η))
      ≤ ∑ k ∈ Finset.range K,
          ENNReal.ofReal ((V₁.toReal / 2) * (3 : ℝ) ^ (-(1 + η)) * L₀ ^ (-(1 + η))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
        exact ENNReal.ofReal_le_ofReal hreal_lb
    _ ≤ ∫⁻ z in ⋃ k ∈ Finset.range K, A k, ENNReal.ofReal (f₁ z) :=
        (Finset.sum_le_sum hshell).trans_eq
          (lintegral_biUnion_finset (hA_disj.set_pairwise _) (fun k _ ↦ hA_meas k) _).symm
    _ ≤ ∫⁻ z in ball (0 : E) r₀, ENNReal.ofReal (f₁ z) := lintegral_mono_set hA_sub

private lemma bilinearBesselPotential_radialLogProfile_inner_ge [Nontrivial E] {s : ℝ}
    (η a₂ b₂ : ℝ) (hs : 0 < s) (hsd : s < (Module.finrank ℝ E : ℝ))
    (hη : 0 < η) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (hg_int : Integrable (radialLogProfile a₂ b₂ 1 : E → ℝ) volume) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, 0 < ‖x‖ → ‖x‖ < 1 / 16 →
      c * radialLogProfile ((Module.finrank ℝ E : ℝ) + a₂ - s) (b₂ + η) (1 / 16) x ≤
        bilinearBesselPotential s
          (radialLogProfile (Module.finrank ℝ E : ℝ) (1 + η) (1 / 8))
          (radialLogProfile a₂ b₂ 1) x := by
  set d : ℝ := (Module.finrank ℝ E : ℝ); have hd : 0 < d := hs.trans hsd
  set f₁ : E → ℝ := radialLogProfile d (1 + η) (1 / 8); set g : E → ℝ := radialLogProfile a₂ b₂ 1
  have hf₁0 : ∀ z, 0 ≤ f₁ z :=
    radialLogProfile_nonneg ((by norm_num : (1 / 8 : ℝ) ≤ 1).trans (Real.one_le_exp zero_le_one))
  have hg0 : ∀ z, 0 ≤ g z := radialLogProfile_nonneg (Real.one_le_exp zero_le_one)
  have hf₁_int : Integrable f₁ volume := by
    simpa [f₁, d] using integrable_radialLogProfile (E := E) (b := 1 + η) (R := 1 / 8) (p := 1)
      (by norm_num) (by norm_num) le_rfl ENNReal.coe_ne_top
      (by simp only [ENNReal.toReal_one, mul_one]; linarith)
  obtain ⟨cK, hcK, hriesz_lb⟩ := exists_besselKernel_ge_riesz (E := E) hs hsd
  obtain ⟨c₀, hc₀, hball_ge⟩ := lintegral_radialLogProfile_ball_ge (E := E) hη.le
  set c₁ : ℝ := cK * (3 / 2 : ℝ) ^ (s - d) * ((5 / 2 : ℝ) ^ (-a₂) * (2 : ℝ) ^ (-b₂))
  have hc₁ : 0 < c₁ := by positivity
  refine ⟨c₁ * c₀, mul_pos hc₁ hc₀, fun x hx0 hx16 ↦ ?_⟩
  have hx1 : ‖x‖ ≤ 1 := hx16.le.trans (by norm_num)
  have hlog_x : 0 < Real.log (Real.exp 1 / ‖x‖) :=
    zero_lt_one.trans_le (one_le_log_exp_one_div hx0 hx1)
  have hint_x := integrable_besselKernel_mul_radialLogProfile hs hsd hd.le (by positivity)
    (by norm_num) ha₂ hb₂ le_rfl hf₁_int hg_int (norm_pos_iff.mp hx0)
  rw [← ENNReal.ofReal_le_ofReal_iff (bilinearBesselPotential_nonneg hs hf₁0 hg0 x),
    ofReal_bilinearBesselPotential_eq_eBilinearBesselPotential hs hf₁0 hg0 x hint_x,
    eBilinearBesselPotential_eq_subLeft]
  set W_x : ℝ := c₁ * ‖x‖ ^ (s - d - a₂) * (Real.log (Real.exp 1 / ‖x‖)) ^ (-b₂)
  have hpt : ∀ z ∈ ball (0 : E) (‖x‖ / 2), ENNReal.ofReal W_x * ENNReal.ofReal (f₁ z) ≤
      ENNReal.ofReal (besselKernel s (x - z)) * ENNReal.ofReal (f₁ z) *
        ENNReal.ofReal (g ((2 : ℝ) • x - z)) := fun z hz ↦ by
    rw [mem_ball_zero_iff] at hz
    have hxz_pos : 0 < ‖x - z‖ := by have := norm_sub_norm_le x z; linarith
    have hxz_ub : ‖x - z‖ ≤ (3 / 2 : ℝ) * ‖x‖ := (norm_sub_le x z).trans (by linarith)
    have hk : cK * (3 / 2 : ℝ) ^ (s - d) * ‖x‖ ^ (s - d) ≤ besselKernel s (x - z) := by
      have h1 := hriesz_lb (x - z) (norm_pos_iff.mp hxz_pos) (hxz_ub.trans (by linarith))
      have h2 := Real.rpow_le_rpow_of_nonpos hxz_pos hxz_ub (sub_nonpos.mpr hsd.le)
      rw [Real.mul_rpow (by norm_num) hx0.le] at h2
      exact (by ring : _ = cK * ((3 / 2 : ℝ) ^ (s - d) * ‖x‖ ^ (s - d))).trans_le
        ((mul_le_mul_of_nonneg_left h2 hcK.le).trans h1)
    have h2x_lb : ‖x‖ / 2 ≤ ‖(2 : ℝ) • x - z‖ := by
      have h1 := norm_sub_norm_le ((2 : ℝ) • x) z
      rw [norm_smul, Real.norm_of_nonneg zero_le_two] at h1; linarith
    have h2x_ub : ‖(2 : ℝ) • x - z‖ ≤ (5 / 2 : ℝ) * ‖x‖ := by
      refine (norm_sub_le ((2 : ℝ) • x) z).trans ?_
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]; linarith
    have hg_lb := radialLogProfile_ge_of_norm_bounds (c := 5 / 2) ha₂ hb₂ hx0 hx1 (by norm_num)
      h2x_lb h2x_ub (by linarith)
    have hW_le : W_x ≤ besselKernel s (x - z) * g ((2 : ℝ) • x - z) := by
      have hx_pow : ‖x‖ ^ (s - d) * ‖x‖ ^ (-a₂) = ‖x‖ ^ (s - d - a₂) := by
        rw [← Real.rpow_add hx0]; rfl
      rw [show W_x = (cK * (3 / 2 : ℝ) ^ (s - d) * ‖x‖ ^ (s - d)) * ((5 / 2 : ℝ) ^ (-a₂) *
          (2 : ℝ) ^ (-b₂) * (‖x‖ ^ (-a₂) * (Real.log (Real.exp 1 / ‖x‖)) ^ (-b₂))) by
        dsimp only [W_x, c₁]; rw [← hx_pow]; ring]
      exact mul_le_mul hk hg_lb (by positivity) (besselKernel_nonneg hs _)
    exact (mul_le_mul' (ENNReal.ofReal_le_ofReal hW_le) le_rfl).trans_eq
      (by rw [ENNReal.ofReal_mul (besselKernel_nonneg hs _)]; ring)
  have halg_end : W_x * (c₀ * (Real.log (Real.exp 1 / (2 * (‖x‖ / 2)))) ^ (-η)) =
      (c₁ * c₀) * radialLogProfile (d + a₂ - s) (b₂ + η) (1 / 16) x := by
    rw [radialLogProfile_of_mem hx0 hx16, show 2 * (‖x‖ / 2) = ‖x‖ by ring]
    have hl_pow : (Real.log (Real.exp 1 / ‖x‖)) ^ (-b₂) * (Real.log (Real.exp 1 / ‖x‖)) ^ (-η) =
        (Real.log (Real.exp 1 / ‖x‖)) ^ (-(b₂ + η)) := by
      rw [← Real.rpow_add hlog_x]; congr 1; ring
    dsimp only [W_x]; rw [show s - d - a₂ = -(d + a₂ - s) by ring, ← hl_pow]; ring
  calc ENNReal.ofReal ((c₁ * c₀) * radialLogProfile (d + a₂ - s) (b₂ + η) (1 / 16) x)
      = ENNReal.ofReal W_x *
          ENNReal.ofReal (c₀ * (Real.log (Real.exp 1 / (2 * (‖x‖ / 2)))) ^ (-η)) := by
          rw [← halg_end, ENNReal.ofReal_mul (by dsimp only [W_x]; positivity)]
    _ ≤ ENNReal.ofReal W_x * ∫⁻ z in ball (0 : E) (‖x‖ / 2), ENNReal.ofReal (f₁ z) :=
          mul_le_mul' le_rfl (hball_ge (‖x‖ / 2) (half_pos hx0) (by linarith))
    _ ≤ _ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact (setLIntegral_mono' measurableSet_ball hpt).trans (setLIntegral_le_lintegral _ _)

/-- **Interior fractional sharpness — witness pair:** for
`0 < s < dim E`, `1 < p, q < ∞`, `0 < r < ∞` satisfying `IsFractionalExponent (dim E) s p q r`, and
`1 / p + 1 / q < 1 / α` (`α ≠ 0`), there exist `f ∈ L^p(E)` and `g ∈ L^q(E)` such that
`¬ MemLorentz (bilinearBesselPotential s f g) r α volume`. -/
theorem exists_not_memLorentz_bilinearBesselPotential_inside {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r α : ℝ≥0∞}
    (hp : 1 < p) (hptop : p ≠ ∞) (hq : 1 < q) (hqtop : q ≠ ∞)
    (hr0 : r ≠ 0) (hrtop : r ≠ ∞)
    (hfrac : IsFractionalExponent (Module.finrank ℝ E : ℝ) s p q r)
    (hα0 : α ≠ 0) (hα : (p⁻¹).toReal + (q⁻¹).toReal < (α⁻¹).toReal) :
    ∃ f g : E → ℝ, MemLp f p volume ∧ MemLp g q volume ∧
      ¬ MemLorentz (bilinearBesselPotential s f g) r α volume := by
  set d : ℝ := (Module.finrank ℝ E : ℝ); have hd : 0 < d := hs.trans hsd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp hd)
  rw [isFractionalExponent_iff] at hfrac
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'; have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hαtop : α ≠ ∞ := fun ht ↦ by
    rw [ht, ENNReal.inv_top, ENNReal.toReal_zero] at hα
    have : 0 < (p⁻¹).toReal := ENNReal.toReal_inv p ▸ inv_pos.mpr hp_pos
    linarith [ENNReal.toReal_nonneg (a := q⁻¹)]
  have hα_pos : 0 < α.toReal := ENNReal.toReal_pos hα0 hαtop
  set η : ℝ := ((α⁻¹).toReal - (p⁻¹).toReal - (q⁻¹).toReal) / 2
  have hη : 0 < η := by dsimp only [η]; linarith
  set b₁ : ℝ := (p⁻¹).toReal + η; set b₂ : ℝ := (q⁻¹).toReal + η
  have hb₁p : 1 < b₁ * p.toReal := by
    dsimp only [b₁]; rw [add_mul, ENNReal.toReal_inv, inv_mul_cancel₀ hp_pos.ne']
    linarith [mul_pos hη hp_pos]
  have hb₂q : 1 < b₂ * q.toReal := by
    dsimp only [b₂]; rw [add_mul, ENNReal.toReal_inv, inv_mul_cancel₀ hq_pos.ne']
    linarith [mul_pos hη hq_pos]
  set f : E → ℝ := radialLogProfile (d / p.toReal) b₁ 1
  set g : E → ℝ := radialLogProfile (d / q.toReal) b₂ 1
  obtain ⟨c, hc, hge⟩ := bilinearBesselPotential_radialLogProfile_annulus_ge (E := E)
    (d / p.toReal) b₁ (d / q.toReal) b₂ hs hsd (by positivity) (by positivity) (by positivity)
    (by positivity) (integrable_radialLogProfile one_pos le_rfl hp.le hptop hb₁p)
    (integrable_radialLogProfile one_pos le_rfl hq.le hqtop hb₂q)
  have hdr_eq : d / p.toReal + d / q.toReal - s = d / r.toReal := by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← ENNReal.toReal_inv, ← ENNReal.toReal_inv,
      ← ENNReal.toReal_inv, hfrac]
    linarith [(mul_div_cancel₀ s hd.ne').symm]
  have hb_eq : (b₁ + b₂) * α.toReal ≤ 1 := by
    rw [show b₁ + b₂ = (α⁻¹).toReal by dsimp only [b₁, b₂, η]; ring,
      ENNReal.toReal_inv, inv_mul_cancel₀ hα_pos.ne']
  have htop : eLorentzNorm (bilinearBesselPotential s f g) r α volume = ∞ :=
    eLorentzNorm_eq_top_of_const_mul_radialLogProfile_le (b := b₁ + b₂) (R := 1 / 8)
      (by norm_num) (by norm_num) hr0 hrtop hα0 hαtop (by positivity) hb_eq hc fun x hx0 hx8 ↦ by
        rw [← hdr_eq]; exact (hge x hx0 hx8).trans (le_abs_self _)
  exact ⟨f, g, memLp_radialLogProfile one_pos le_rfl hp0 hptop hb₁p,
    memLp_radialLogProfile one_pos le_rfl hq0 hqtop hb₂q,
    fun hm ↦ by rw [memLorentz_iff, htop] at hm; exact lt_irrefl _ hm.2⟩

/-- **Interior fractional sharpness — failure of operator norm bound:** for `0 < s < dim E`, `1
< p, q < ∞`, `0 < r < ∞` satisfying
`IsFractionalExponent (dim E) s p q r`, and `1 / p + 1 / q < 1 / α` (`α ≠ 0`), no constant `C > 0`
bounds `‖𝒥_s(f, g)‖_{L^{r, α}} ≤ C ‖f‖_{L^p} ‖g‖_{L^q}`. -/
theorem not_exists_bilinearBesselPotential_lorentz_bound_inside {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r α : ℝ≥0∞}
    (hp : 1 < p) (hptop : p ≠ ∞) (hq : 1 < q) (hqtop : q ≠ ∞)
    (hr0 : r ≠ 0) (hrtop : r ≠ ∞)
    (hfrac : IsFractionalExponent (Module.finrank ℝ E : ℝ) s p q r)
    (hα0 : α ≠ 0) (hα : (p⁻¹).toReal + (q⁻¹).toReal < (α⁻¹).toReal) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ, MemLp f p volume → MemLp g q volume →
      eLorentzNorm (bilinearBesselPotential s f g) r α volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume := by
  rintro ⟨C, _, hbound⟩
  obtain ⟨f, g, hf, hg, hnot⟩ := exists_not_memLorentz_bilinearBesselPotential_inside hs hsd hp
    hptop hq hqtop hr0 hrtop hfrac hα0 hα
  exact hnot (memLorentz_iff.mpr
    ⟨aestronglyMeasurable_bilinearBesselPotential hs hf.aestronglyMeasurable
      hg.aestronglyMeasurable, (hbound f g hf hg).trans_lt (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top) hg.eLpNorm_lt_top)⟩)

/-- **Single-endpoint fractional sharpness — witness pair:** for
`0 < s < dim E`, `1 < p < dim E / s` (`p ≠ ∞`), `q ∈ {1, ∞}`, `0 < r < ∞` satisfying
`IsFractionalExponent (dim E) s p q r`, and `0 < α < p`, there exist `f ∈ L^p(E)` and `g ∈ L^q(E)`
such that `¬ MemLorentz (bilinearBesselPotential s f g) r α volume`. -/
theorem exists_not_memLorentz_bilinearBesselPotential_endpoint {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r α : ℝ≥0∞}
    (hp : 1 < p) (hptop : p ≠ ∞) (hps : p.toReal < (Module.finrank ℝ E : ℝ) / s)
    (hq : q = 1 ∨ q = ∞) (hr0 : r ≠ 0) (hrtop : r ≠ ∞)
    (hfrac : IsFractionalExponent (Module.finrank ℝ E : ℝ) s p q r)
    (hα0 : α ≠ 0) (hαp : α < p) :
    ∃ f g : E → ℝ, MemLp f p volume ∧ MemLp g q volume ∧
      ¬ MemLorentz (bilinearBesselPotential s f g) r α volume := by
  set d : ℝ := (Module.finrank ℝ E : ℝ); have hd : 0 < d := hs.trans hsd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp hd)
  rw [isFractionalExponent_iff] at hfrac
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hαtop : α ≠ ∞ := (hαp.trans (lt_top_iff_ne_top.mpr hptop)).ne
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hα_pos : 0 < α.toReal := ENNReal.toReal_pos hα0 hαtop
  have hinv_lt : 1 / p.toReal < 1 / α.toReal :=
    one_div_lt_one_div_of_lt hα_pos ((ENNReal.toReal_lt_toReal hαtop hptop).mpr hαp)
  have hs_lt_dp : s < d / p.toReal :=
    (lt_div_iff₀ hp_pos).mpr ((mul_comm s p.toReal) ▸ (lt_div_iff₀ hs).mp hps)
  rcases hq with rfl | rfl
  · simp only [inv_one, ENNReal.toReal_one] at hfrac
    set η : ℝ := (1 / α.toReal - 1 / p.toReal) / 3
    have hη : 0 < η := by dsimp only [η]; linarith
    set bf : ℝ := 1 / p.toReal + η
    have hbf_p : 1 < bf * p.toReal := by
      dsimp only [bf]; rw [add_mul, one_div_mul_cancel hp_pos.ne']; linarith [mul_pos hη hp_pos]
    set f : E → ℝ := radialLogProfile (d / p.toReal) bf 1
    set g : E → ℝ := radialLogProfile d (1 + η) (1 / 8)
    obtain ⟨c, hc, hge⟩ := bilinearBesselPotential_radialLogProfile_inner_ge (E := E) η
      (d / p.toReal) bf hs hsd hη (by positivity) (by positivity)
      (integrable_radialLogProfile one_pos le_rfl hp.le hptop hbf_p)
    have hdr_eq : d + d / p.toReal - s = d / r.toReal := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← ENNReal.toReal_inv, ← ENNReal.toReal_inv, hfrac]
      linarith [(mul_div_cancel₀ s hd.ne').symm]
    have hb_le : (bf + η) * α.toReal ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by dsimp only [bf, η]; linarith : bf + η ≤ 1 / α.toReal)
        hα_pos.le).trans_eq (one_div_mul_cancel hα_pos.ne')
    have htop : eLorentzNorm (bilinearBesselPotential s f g) r α volume = ∞ :=
      eLorentzNorm_eq_top_of_const_mul_radialLogProfile_le (b := bf + η) (R := 1 / 16)
        (by norm_num) (by norm_num) hr0 hrtop hα0 hαtop (by positivity) hb_le hc fun x hx0 hx16 ↦ by
          rw [← hdr_eq, bilinearBesselPotential_swap]; exact (hge x hx0 hx16).trans (le_abs_self _)
    have hg_mem : MemLp g 1 volume := by
      simpa [g, d] using memLp_radialLogProfile (E := E) (b := 1 + η) (R := 1 / 8) (p := 1)
        (by norm_num) (by norm_num) one_ne_zero ENNReal.coe_ne_top
        (by simp only [ENNReal.toReal_one, mul_one]; linarith)
    exact ⟨f, g, memLp_radialLogProfile one_pos le_rfl hp0 hptop hbf_p, hg_mem,
      fun hm ↦ by rw [memLorentz_iff, htop] at hm; exact lt_irrefl _ hm.2⟩
  · simp only [ENNReal.inv_top, ENNReal.toReal_zero, add_zero] at hfrac
    have hbp : 1 < (1 / α.toReal) * p.toReal :=
      (one_div_mul_cancel hp_pos.ne').symm.trans_lt (mul_lt_mul_of_pos_right hinv_lt hp_pos)
    set f : E → ℝ := radialLogProfile (d / p.toReal) (1 / α.toReal) 1
    set g : E → ℝ := radialLogProfile 0 0 1
    have hg0 := memLp_top_and_integrable_radialLogProfile_zero (E := E) le_rfl
    obtain ⟨c, hc, hge⟩ := bilinearBesselPotential_radialLogProfile_annulus_ge (E := E)
      (d / p.toReal) (1 / α.toReal) 0 0 hs hsd (le_of_lt (hs.trans hs_lt_dp)) (by positivity)
      le_rfl le_rfl (integrable_radialLogProfile one_pos le_rfl hp.le hptop hbp) hg0.2
    have hdr_eq : d / p.toReal + 0 - s = d / r.toReal := by
      rw [add_zero, div_eq_mul_inv, div_eq_mul_inv, ← ENNReal.toReal_inv, ← ENNReal.toReal_inv,
        hfrac]
      linarith [(mul_div_cancel₀ s hd.ne').symm]
    have hb_le : (1 / α.toReal + 0) * α.toReal ≤ 1 := by
      rw [add_zero, one_div_mul_cancel hα_pos.ne']
    have htop : eLorentzNorm (bilinearBesselPotential s f g) r α volume = ∞ :=
      eLorentzNorm_eq_top_of_const_mul_radialLogProfile_le (b := 1 / α.toReal + 0) (R := 1 / 8)
        (by norm_num) (by norm_num) hr0 hrtop hα0 hαtop (by positivity) hb_le hc fun x hx0 hx8 ↦ by
          rw [← hdr_eq]; exact (hge x hx0 hx8).trans (le_abs_self _)
    exact ⟨f, g, memLp_radialLogProfile one_pos le_rfl hp0 hptop hbp, hg0.1,
      fun hm ↦ by rw [memLorentz_iff, htop] at hm; exact lt_irrefl _ hm.2⟩

/-- **Single-endpoint fractional sharpness — failure of operator norm bound:** for `0 < s < dim
E`, `1 < p < dim E / s` (`p ≠ ∞`),
`q ∈ {1, ∞}`, `0 < r < ∞` satisfying `IsFractionalExponent (dim E) s p q r`, and `0 < α < p`, no
constant `C > 0` bounds `‖𝒥_s(f, g)‖_{L^{r, α}} ≤ C ‖f‖_{L^p} ‖g‖_{L^q}`. -/
theorem not_exists_bilinearBesselPotential_lorentz_bound_endpoint {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p q r α : ℝ≥0∞}
    (hp : 1 < p) (hptop : p ≠ ∞) (hps : p.toReal < (Module.finrank ℝ E : ℝ) / s)
    (hq : q = 1 ∨ q = ∞) (hr0 : r ≠ 0) (hrtop : r ≠ ∞)
    (hfrac : IsFractionalExponent (Module.finrank ℝ E : ℝ) s p q r)
    (hα0 : α ≠ 0) (hαp : α < p) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ, MemLp f p volume → MemLp g q volume →
      eLorentzNorm (bilinearBesselPotential s f g) r α volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g q volume := by
  rintro ⟨C, _, hbound⟩
  obtain ⟨f, g, hf, hg, hnot⟩ := exists_not_memLorentz_bilinearBesselPotential_endpoint hs hsd hp
    hptop hps hq hr0 hrtop hfrac hα0 hαp
  exact hnot (memLorentz_iff.mpr
    ⟨aestronglyMeasurable_bilinearBesselPotential hs hf.aestronglyMeasurable
      hg.aestronglyMeasurable, (hbound f g hf hg).trans_lt (ENNReal.mul_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top) hg.eLpNorm_lt_top)⟩)

private lemma exists_memLp_avgBall_bilinearBesselPotential_ge {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ {ε : ℝ}, 0 < ε → ∃ f g : E → ℝ,
      MemLp f 1 volume ∧ eLpNorm f 1 volume = 1 ∧ MemLp g ∞ volume ∧ eLpNorm g ∞ volume ≤ 1 ∧
      ∀ x : E, 4 * ε ≤ ‖x‖ → ‖x‖ ≤ 1 / 2 →
        ENNReal.ofReal (c₁ * ‖x‖ ^ (s - (Module.finrank ℝ E : ℝ))) ≤
          ‖bilinearBesselPotential s f g x‖ₑ := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  obtain ⟨cK, hcK, hriesz_lb⟩ := exists_besselKernel_ge_riesz (E := E) hs hsd
  set c₁ : ℝ := cK * (5 / 4 : ℝ) ^ (s - d)
  refine ⟨c₁, by positivity, fun {ε} hε0 ↦ ?_⟩
  set Vε : ℝ := (volume (ball (0 : E) ε)).toReal
  have hVε : 0 < Vε :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) hε0).ne' measure_ball_lt_top.ne
  let fε : E → ℝ := (ball (0 : E) ε).indicator (fun _ ↦ Vε⁻¹)
  let g : E → ℝ := fun _ ↦ 1
  have hfε0 : ∀ z, 0 ≤ fε z := fun z ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) z
  have hg0 : ∀ z, 0 ≤ g z := fun _ ↦ zero_le_one
  have hfε_meas : Measurable fε := measurable_const.indicator measurableSet_ball
  have heLp_fε : eLpNorm fε 1 volume = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hfε_meas.aestronglyMeasurable]
    have hcongr : (fun z : E ↦ ‖fε z‖ₑ) =
        (ball (0 : E) ε).indicator (fun _ ↦ ENNReal.ofReal Vε⁻¹) := funext fun z ↦ by
      by_cases hz : z ∈ ball (0 : E) ε
      · simp [fε, hz, Real.eNorm_eq_ofReal (inv_nonneg.mpr hVε.le)]
      · simp [fε, hz]
    rw [hcongr, lintegral_indicator measurableSet_ball, setLIntegral_const,
      ← ENNReal.ofReal_toReal (a := volume (ball (0 : E) ε)) measure_ball_lt_top.ne,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hVε.ne', ENNReal.ofReal_one]
  have heLp_g : eLpNorm g ∞ volume ≤ 1 := by
    rw [eLpNorm_exponent_top aestronglyMeasurable_const]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun _ ↦ by simp)
  refine ⟨fε, g, by rw [memLp_iff, heLp_fε]; exact ENNReal.one_lt_top, heLp_fε,
    memLp_iff.mpr (heLp_g.trans_lt ENNReal.one_lt_top), heLp_g, fun x hx4 hx2 ↦ ?_⟩
  have hx0 : 0 < ‖x‖ := (by positivity : 0 < 4 * ε).trans_le hx4
  have hint_x : Integrable (fun y : E ↦ besselKernel s y * fε (x - y) * g (x + y)) volume := by
    refine ((integrable_besselKernel (E := E) hs).mul_const Vε⁻¹).mono'
      ((((integrable_besselKernel (E := E) hs).aestronglyMeasurable).mul
        ((hfε_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)).mul
        aestronglyMeasurable_const) (ae_of_all _ fun y ↦ ?_)
    have hfε_le : fε (x - y) ≤ Vε⁻¹ := by
      by_cases h : x - y ∈ ball (0 : E) ε <;> simp [fε, h, inv_nonneg.mpr hVε.le]
    rw [Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg (besselKernel_nonneg hs y) (hfε0 _)) (hg0 (x + y)))]
    dsimp only [g]; rw [mul_one]; exact mul_le_mul_of_nonneg_left hfε_le (besselKernel_nonneg hs y)
  rw [Real.eNorm_eq_ofReal (bilinearBesselPotential_nonneg hs hfε0 hg0 x),
    ofReal_bilinearBesselPotential_eq_eBilinearBesselPotential hs hfε0 hg0 x hint_x,
    eBilinearBesselPotential_eq_subLeft]
  have hpt_u : ∀ u ∈ ball (0 : E) ε, ENNReal.ofReal (c₁ * ‖x‖ ^ (s - d) * Vε⁻¹) ≤
      ENNReal.ofReal (besselKernel s (x - u)) * ENNReal.ofReal (fε u) *
        ENNReal.ofReal (g ((2 : ℝ) • x - u)) := fun u hu ↦ by
    dsimp only [g]; rw [ENNReal.ofReal_one, mul_one, show fε u = Vε⁻¹ from indicator_of_mem hu _,
      ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    rw [mem_ball_zero_iff] at hu
    have hxmu_pos : 0 < ‖x - u‖ := by have := norm_sub_norm_le x u; linarith
    have hxmu_ub : ‖x - u‖ ≤ (5 / 4 : ℝ) * ‖x‖ := (norm_sub_le x u).trans (by linarith)
    have h1 := hriesz_lb (x - u) (norm_pos_iff.mp hxmu_pos) (hxmu_ub.trans (by linarith))
    have h2 := Real.rpow_le_rpow_of_nonpos hxmu_pos hxmu_ub (sub_nonpos.mpr hsd.le)
    rw [Real.mul_rpow (by norm_num) hx0.le] at h2
    exact (by dsimp only [c₁]; ring : _ = cK * ((5 / 4 : ℝ) ^ (s - d) * ‖x‖ ^ (s - d))).trans_le
      ((mul_le_mul_of_nonneg_left h2 hcK.le).trans h1)
  calc ENNReal.ofReal (c₁ * ‖x‖ ^ (s - d))
      = ENNReal.ofReal (c₁ * ‖x‖ ^ (s - d) * Vε⁻¹) * ENNReal.ofReal Vε := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hVε.ne']
    _ = ∫⁻ _ in ball (0 : E) ε, ENNReal.ofReal (c₁ * ‖x‖ ^ (s - d) * Vε⁻¹) := by
        rw [setLIntegral_const, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    _ ≤ _ := (setLIntegral_mono' measurableSet_ball hpt_u).trans (setLIntegral_le_lintegral _ _)

/-- **Bi-endpoint fractional sharpness — failure of `L^1 × L^∞ → L^{d/(d-s), α}` bound:** for `0
< s < dim E` and `0 < α < ∞`, no constant `C > 0`
bounds `‖𝒥_s(f, g)‖_{L^{d / (d - s), α}} ≤ C ‖f‖_{L^1} ‖g‖_{L^∞}` over `L^1(E) × L^∞(E)`. -/
theorem not_exists_bilinearBesselPotential_lorentz_bound_one_top {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {α : ℝ≥0∞} (hα0 : α ≠ 0) (hαtop : α ≠ ∞) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ, MemLp f 1 volume → MemLp g ∞ volume →
      eLorentzNorm (bilinearBesselPotential s f g)
        (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s))) α volume ≤
        ENNReal.ofReal C * eLpNorm f 1 volume * eLpNorm g ∞ volume := by
  rintro ⟨C, hC, hbound⟩
  set n := Module.finrank ℝ E; set d : ℝ := (n : ℝ)
  have hd : 0 < d := hs.trans hsd; have hds : 0 < d - s := sub_pos.mpr hsd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp hd)
  set r : ℝ≥0∞ := ENNReal.ofReal (d / (d - s)); have hr_pos : 0 < d / (d - s) := div_pos hd hds
  have hr0 : r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hrtop : r ≠ ∞ := ENNReal.ofReal_ne_top
  have hr_toReal : r.toReal = d / (d - s) := ENNReal.toReal_ofReal hr_pos.le
  have hr_inv : (r⁻¹).toReal = (d - s) / d := by rw [ENNReal.toReal_inv, hr_toReal, inv_div]
  have hqα : 0 < α.toReal := ENNReal.toReal_pos hα0 hαtop
  set V₁ := volume (ball (0 : E) 1)
  have hV₁ : 0 < V₁.toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨c₁, hc₁, havg⟩ := exists_memLp_avgBall_bilinearBesselPotential_ge (E := E) hs hsd
  set L₀ : ℝ := c₁ * (1 / 2 : ℝ) ^ (s - d); have hL₀ : 0 < L₀ := by positivity
  set B : ℝ := (2 : ℝ) ^ (d - s); have hB1 : 1 < B := Real.one_lt_rpow one_lt_two hds
  have hB0 : 0 < B := zero_lt_one.trans hB1
  set c₂ : ℝ := ((V₁.toReal / 2) ^ ((d - s) / d) * c₁) ^ α.toReal
  have hc₂ : 0 < c₂ := by positivity
  set step : ℝ := r.toReal * (c₂ * ((B - 1) / B))
  have hstep : 0 < step := by
    have : 0 < r.toReal := hr_toReal ▸ hr_pos
    have : 0 < (B - 1) / B := div_pos (sub_pos.mpr hB1) hB0
    positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (C ^ α.toReal / step)
  set ε : ℝ := (1 / 16 : ℝ) / (2 : ℝ) ^ N
  obtain ⟨fε, g, hfε_mem, heLp_fε, hg_mem, heLp_g, hF_pt⟩ := havg (ε := ε) (by positivity)
  set F : E → ℝ := bilinearBesselPotential s fε g
  let J : ℕ → Set ℝ := fun k ↦ Ioo (L₀ * B ^ k) (L₀ * B ^ (k + 1))
  have hJ_disj : Pairwise (Function.onFun Disjoint J) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro lam hli hlj; rw [mem_Ioo] at hli hlj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · linarith [hli.2, hlj.1, mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hB1.le (by omega : i + 1 ≤ j)) hL₀.le]
    · exact hij rfl
    · linarith [hlj.2, hli.1, mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hB1.le (by omega : j + 1 ≤ i)) hL₀.le]
  have hJ_sub : (⋃ k ∈ Finset.range N, J k) ⊆ Ioi (0 : ℝ) := fun lam hlam ↦ by
    rcases mem_iUnion₂.mp hlam with ⟨k, _, hlk⟩
    exact (by positivity : 0 < L₀ * B ^ k).trans hlk.1
  have hJ_term : ∀ k ∈ Finset.range N, ENNReal.ofReal (c₂ * ((B - 1) / B)) ≤
      ∫⁻ lam in J k, (volume {x : E | ENNReal.ofReal lam < ‖F x‖ₑ} ^ (r⁻¹).toReal *
        ENNReal.ofReal lam) ^ α.toReal * (ENNReal.ofReal lam)⁻¹ := fun k hk ↦ by
    have hk_le : k + 1 ≤ N := Finset.mem_range.mp hk
    have hpt_lam : ∀ lam ∈ J k, ENNReal.ofReal c₂ * (ENNReal.ofReal (L₀ * B ^ (k + 1)))⁻¹ ≤
        (volume {x : E | ENNReal.ofReal lam < ‖F x‖ₑ} ^ (r⁻¹).toReal *
          ENNReal.ofReal lam) ^ α.toReal * (ENNReal.ofReal lam)⁻¹ := fun lam ⟨hl1, hl2⟩ ↦ by
      have hlam_gt_L₀ : L₀ < lam :=
        (le_mul_of_one_le_right hL₀.le (one_le_pow₀ hB1.le)).trans_lt hl1
      have hlam0 : 0 < lam := hL₀.trans hlam_gt_L₀
      have hBN_eq : L₀ * B ^ N = c₁ * (8 * ε) ^ (s - d) := by
        have h8ε : 8 * ε = (1 / 2 : ℝ) * ((2 : ℝ) ^ N)⁻¹ := by dsimp only [ε]; ring
        have h2N : (((2 : ℝ) ^ N)⁻¹) ^ (s - d) = B ^ N := by
          rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_sub,
            ← Real.rpow_natCast 2 N, ← Real.rpow_mul zero_le_two, mul_comm (N : ℝ),
            Real.rpow_mul zero_le_two, Real.rpow_natCast]
        rw [h8ε, Real.mul_rpow (by norm_num) (by positivity), h2N]; dsimp only [L₀]; ring
      have hlam_lt_hi : lam < c₁ * (8 * ε) ^ (s - d) :=
        (hl2.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1.le hk_le) hL₀.le)).trans_eq
          hBN_eq
      set ρl : ℝ := (lam / c₁) ^ (-(1 / (d - s)))
      have hρl0 : 0 < ρl := Real.rpow_pos_of_pos (div_pos hlam0 hc₁) _
      have hexp1 : (s - d) * -(1 / (d - s)) = 1 := by field_simp [hds.ne']; ring
      have hρl_ub : ρl < 1 / 2 := by
        have hdiv : (1 / 2 : ℝ) ^ (s - d) < lam / c₁ := (lt_div_iff₀ hc₁).mpr (by linarith)
        exact (Real.rpow_lt_rpow_of_neg (by positivity) hdiv
          (neg_lt_zero.mpr (one_div_pos.mpr hds))).trans_eq
          (by rw [← Real.rpow_mul (by norm_num), hexp1, Real.rpow_one])
      have hρl_lb : 8 * ε < ρl := by
        have hdiv : lam / c₁ < (8 * ε) ^ (s - d) := (div_lt_iff₀ hc₁).mpr (by linarith)
        exact (by rw [← Real.rpow_mul (by positivity), hexp1, Real.rpow_one] :
          8 * ε = ((8 * ε) ^ (s - d)) ^ (-(1 / (d - s)))).trans_lt
          (Real.rpow_lt_rpow_of_neg (div_pos hlam0 hc₁) hdiv
            (neg_lt_zero.mpr (one_div_pos.mpr hds)))
      have hann_sub : ball (0 : E) ρl \ ball (0 : E) (ρl / 2) ⊆
          {x : E | ENNReal.ofReal lam < ‖F x‖ₑ} := fun x ⟨hxin, hxout⟩ ↦ by
        rw [mem_ball_zero_iff] at hxin; rw [mem_ball_zero_iff, not_lt] at hxout
        have hx0 : 0 < ‖x‖ := (half_pos hρl0).trans_le hxout
        have hrho_pow : c₁ * ρl ^ (s - d) = lam := by
          dsimp only [ρl]; rw [← Real.rpow_mul (by positivity), mul_comm _ (s - d), hexp1,
            Real.rpow_one, mul_div_cancel₀ _ hc₁.ne']
        have hlt_x : lam < c₁ * ‖x‖ ^ (s - d) := hrho_pow ▸
          mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hx0 hxin (sub_lt_zero.mpr hsd)) hc₁
        exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt_x).trans_le
          (hF_pt x (by linarith) (hxin.le.trans hρl_ub.le))
      have hvol_ge : ENNReal.ofReal (ρl ^ d * (V₁.toReal / 2)) ≤
          volume {x : E | ENNReal.ofReal lam < ‖F x‖ₑ} := by
        have h1 := (volume_dyadic_annulus_ge (E := E) hρl0).trans (measure_mono hann_sub)
        rwa [Real.rpow_natCast, show ρl ^ n * (V₁.toReal / 2) = ρl ^ n / 2 * V₁.toReal by ring,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal measure_ball_lt_top.ne]
      have hprod_eq : (ρl ^ d * (V₁.toReal / 2)) ^ ((d - s) / d) * lam =
          (V₁.toReal / 2) ^ ((d - s) / d) * c₁ := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hρl0.le,
          mul_div_cancel₀ _ hd.ne']
        have hrho_ds : ρl ^ (d - s) = (lam / c₁)⁻¹ := by
          dsimp only [ρl]; rw [← Real.rpow_mul (by positivity),
            show -(1 / (d - s)) * (d - s) = -1 by field_simp [hds.ne'], Real.rpow_neg_one]
        rw [hrho_ds, inv_div]; field_simp [hlam0.ne']
      have hbase_le : ENNReal.ofReal ((V₁.toReal / 2) ^ ((d - s) / d) * c₁) ≤
          volume {x : E | ENNReal.ofReal lam < ‖F x‖ₑ} ^ (r⁻¹).toReal * ENNReal.ofReal lam := by
        rw [← hprod_eq, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos
          (by positivity), hr_inv]
        exact mul_le_mul' (ENNReal.rpow_le_rpow hvol_ge (div_nonneg hds.le hd.le)) le_rfl
      have hrpow_le : ENNReal.ofReal c₂ ≤
          (volume {x : E | ENNReal.ofReal lam < ‖F x‖ₑ} ^ (r⁻¹).toReal * ENNReal.ofReal lam) ^
            α.toReal := by
        dsimp only [c₂]; rw [← ENNReal.ofReal_rpow_of_pos (by positivity)]
        exact ENNReal.rpow_le_rpow hbase_le hqα.le
      exact mul_le_mul' hrpow_le (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hl2.le))
    calc ENNReal.ofReal (c₂ * ((B - 1) / B))
        = (ENNReal.ofReal c₂ * (ENNReal.ofReal (L₀ * B ^ (k + 1)))⁻¹) *
            ENNReal.ofReal (L₀ * B ^ (k + 1) - L₀ * B ^ k) := by
          have hsub_pos : 0 ≤ L₀ * B ^ (k + 1) - L₀ * B ^ k := sub_nonneg.mpr
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1.le (Nat.le_succ k)) hL₀.le)
          rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul hc₂.le,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [pow_succ]; field_simp [hL₀.ne', hB0.ne']
      _ = ∫⁻ _ in J k, ENNReal.ofReal c₂ * (ENNReal.ofReal (L₀ * B ^ (k + 1)))⁻¹ := by
          rw [setLIntegral_const, Real.volume_Ioo]
      _ ≤ _ := setLIntegral_mono' measurableSet_Ioo hpt_lam
  have hlor_lb : ENNReal.ofReal ((N : ℝ) * step) ≤ eLorentzNorm F r α volume ^ α.toReal := by
    rw [eLorentzNorm_eq_distr_lintegral F hr0 hrtop hα0 hαtop volume, ← ENNReal.rpow_mul,
      ENNReal.toReal_inv α, inv_mul_cancel₀ hqα.ne', ENNReal.rpow_one]
    calc ENNReal.ofReal ((N : ℝ) * step)
        = ENNReal.ofReal r.toReal *
            ∑ _k ∈ Finset.range N, ENNReal.ofReal (c₂ * ((B - 1) / B)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
            ← ENNReal.ofReal_mul (hr_toReal ▸ hr_pos.le)]
          congr 1; dsimp only [step]; ring
      _ ≤ ENNReal.ofReal r.toReal * ∫⁻ lam in ⋃ k ∈ Finset.range N, J k,
            (volume {x : E | ENNReal.ofReal lam < ‖F x‖ₑ} ^ (r⁻¹).toReal * ENNReal.ofReal lam) ^
              α.toReal * (ENNReal.ofReal lam)⁻¹ :=
          mul_le_mul' le_rfl ((Finset.sum_le_sum hJ_term).trans_eq
            (lintegral_biUnion_finset (hJ_disj.set_pairwise _) (fun _ _ ↦ measurableSet_Ioo)
              _).symm)
      _ ≤ _ := mul_le_mul' le_rfl (lintegral_mono_set hJ_sub)
  have hlor_ub : eLorentzNorm F r α volume ^ α.toReal ≤ ENNReal.ofReal (C ^ α.toReal) := by
    have h1 : eLorentzNorm F r α volume ≤ ENNReal.ofReal C := (hbound fε g hfε_mem hg_mem).trans
      (by rw [heLp_fε, mul_one]; exact (mul_le_mul' le_rfl heLp_g).trans_eq (mul_one _))
    rw [← ENNReal.ofReal_rpow_of_pos hC]; exact ENNReal.rpow_le_rpow h1 hqα.le
  linarith [(ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hC.le _)).mp (hlor_lb.trans hlor_ub),
    (div_lt_iff₀ hstep).mp hN]

/-- **Bi-endpoint fractional sharpness — witness pair:** for
`0 < s < dim E` and `0 < α < ∞`, there exist `f ∈ L^1(E)` and `g ∈ L^∞(E)` such that
`¬ MemLorentz (bilinearBesselPotential s f g) (ENNReal.ofReal (dim E / (dim E - s))) α volume`. -/
theorem exists_not_memLorentz_bilinearBesselPotential_one_top {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {α : ℝ≥0∞} (hα0 : α ≠ 0) (hαtop : α ≠ ∞) :
    ∃ f g : E → ℝ, MemLp f 1 volume ∧ MemLp g ∞ volume ∧
      ¬ MemLorentz (bilinearBesselPotential s f g)
        (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - s))) α volume := by
  set d : ℝ := (Module.finrank ℝ E : ℝ); have hd : 0 < d := hs.trans hsd
  have hds : 0 < d - s := sub_pos.mpr hsd
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp hd)
  set r : ℝ≥0∞ := ENNReal.ofReal (d / (d - s)); have hr_pos : 0 < d / (d - s) := div_pos hd hds
  have hr0 : r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  have hrtop : r ≠ ∞ := ENNReal.ofReal_ne_top
  have hα_pos : 0 < α.toReal := ENNReal.toReal_pos hα0 hαtop
  set η : ℝ := 1 / α.toReal; have hη : 0 < η := one_div_pos.mpr hα_pos
  set f : E → ℝ := radialLogProfile d (1 + η) (1 / 8); set g : E → ℝ := radialLogProfile 0 0 1
  have hg0 := memLp_top_and_integrable_radialLogProfile_zero (E := E) le_rfl
  obtain ⟨c, hc, hge⟩ := bilinearBesselPotential_radialLogProfile_inner_ge (E := E) η 0 0 hs hsd
    hη le_rfl le_rfl hg0.2
  have hdr_eq : d + 0 - s = d / r.toReal := by
    rw [add_zero, ENNReal.toReal_ofReal hr_pos.le, div_div_cancel₀ hd.ne']
  have hb_le : (0 + η) * α.toReal ≤ 1 := by rw [zero_add, one_div_mul_cancel hα_pos.ne']
  have htop : eLorentzNorm (bilinearBesselPotential s f g) r α volume = ∞ :=
    eLorentzNorm_eq_top_of_const_mul_radialLogProfile_le (b := 0 + η) (R := 1 / 16)
      (by norm_num) (by norm_num) hr0 hrtop hα0 hαtop (by positivity) hb_le hc fun x hx0 hx16 ↦ by
        rw [← hdr_eq]; exact (hge x hx0 hx16).trans (le_abs_self _)
  have hf_mem : MemLp f 1 volume := by
    simpa [f, d] using memLp_radialLogProfile (E := E) (b := 1 + η) (R := 1 / 8) (p := 1)
      (by norm_num) (by norm_num) one_ne_zero ENNReal.coe_ne_top
      (by simp only [ENNReal.toReal_one, mul_one]; linarith)
  exact ⟨f, g, hf_mem, hg0.1, fun hm ↦ by rw [memLorentz_iff, htop] at hm; exact lt_irrefl _ hm.2⟩

end FractionalSharpness

end Papers.arxiv_2603_15962
