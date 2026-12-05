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

public import PaperLib.MeasureTheory.Function.LorentzSpace
public import Papers.arxiv_2603_15962.DyadicBallAvg

import PaperLib.Analysis.Interpolation.RestrictedWeakType
import PaperLib.MeasureTheory.Function.Basic
import PaperLib.MeasureTheory.Function.LorentzConvolution
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Analysis.Convolution.Young
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Bilinear Riesz and Bessel Potential Endpoint Estimates on `L^p × L^1`

Section 5.1 ("`L^1 × L^q → L^{r_1, α}` for `1 < q < ∞`") of Ana Čolović and Xinyu Gao,
*Notes on Bilinear Bessel Potentials* (`arXiv:2603.15962v1`):

1. **Uniform `L^p × L^1 → L^p` ball-average bound and unified weak-type Riesz estimate**:
   pointwise domination of `eBilinearBallAvg R` by `(f ⋆ₗ g)(2 • ·)` yields a scale-independent
   `L^p × L^1 → L^p` estimate (`1 ≤ p ≤ ∞`), and dyadic shell splitting balances this `L^p` bound
   against the localized sub-`L^1` cube-grid estimate (`DyadicBallAvg`) to give
   `ℐ_s^+ : L^p(E) × L^1(E) → L^{r_1, ∞}(E)` for all `1 ≤ p < ∞` with
   `1 / p + 1 = 1 / r_1 + s / dim E`, specializing at `p = 1` to Kenig–Stein Lemma 5.1(2)
   (`\label{item:l1-l1}`, `r_{**} = dim E / (2 * dim E - s)`).
2. **Kenig–Stein strong Lorentz upgrade**:
   applying Stein–Weiss / Hunt off-diagonal restricted weak-type interpolation
   (`exists_eLorentzNorm_le_of_hasRestrictedWeakType`) to a measurable-envelope operator against a
   bundled `L^1` extremizer establishes uniform `L^p × L^1 → L^{r_1, α_1}` and
   `L^1 × L^q → L^{r_1, α_1}` boundedness of `ℐ_s` for `1 < p, q < ∞` and `α_1 ≥ p` (`α_1 ≥ q`).
3. **Transfer to bilinear Bessel potentials (Remark 5.2)**:
   pointwise domination `𝒥_s^+ ≤ C ℐ_s^+` transfers both parts of Lemma 5.1 to
   `eBilinearBesselPotential` and `bilinearBesselPotential`.

## Main declarations

* `Papers.arxiv_2603_15962.eLpNorm_eBilinearBallAvg_one_right_le`,
  `Papers.arxiv_2603_15962.exists_eLorentzNorm_eBilinearRieszPotential_one_right_top_le`.
* `Papers.arxiv_2603_15962.exists_eLorentzNorm_eBilinearRieszPotential_one_one_top_le`,
  `Papers.arxiv_2603_15962.exists_eLorentzNorm_bilinearRieszPotential_one_one_top_le`,
  `Papers.arxiv_2603_15962.memLorentz_bilinearRieszPotential_one_one_top`.
* `Papers.arxiv_2603_15962.exists_eLorentzNorm_eBilinearRieszPotential_one_right_le`,
  `Papers.arxiv_2603_15962.exists_eLorentzNorm_eBilinearRieszPotential_one_left_le`,
  `Papers.arxiv_2603_15962.exists_eLorentzNorm_bilinearRieszPotential_one_right_le`,
  `Papers.arxiv_2603_15962.exists_eLorentzNorm_bilinearRieszPotential_one_left_le`,
  `Papers.arxiv_2603_15962.memLorentz_bilinearRieszPotential_one_right`,
  `Papers.arxiv_2603_15962.memLorentz_bilinearRieszPotential_one_left`.
* `Papers.arxiv_2603_15962.exists_eLorentzNorm_eBilinearBesselPotential_one_one_top_le`,
  `Papers.arxiv_2603_15962.exists_eLorentzNorm_bilinearBesselPotential_one_one_top_le`,
  `Papers.arxiv_2603_15962.memLorentz_bilinearBesselPotential_one_one_top`,
  `Papers.arxiv_2603_15962.exists_eLorentzNorm_eBilinearBesselPotential_one_right_le`,
  `Papers.arxiv_2603_15962.exists_eLorentzNorm_eBilinearBesselPotential_one_left_le`,
  `Papers.arxiv_2603_15962.exists_eLorentzNorm_bilinearBesselPotential_one_right_le`,
  `Papers.arxiv_2603_15962.exists_eLorentzNorm_bilinearBesselPotential_one_left_le`,
  `Papers.arxiv_2603_15962.memLorentz_bilinearBesselPotential_one_right`,
  `Papers.arxiv_2603_15962.memLorentz_bilinearBesselPotential_one_left`.

## Source correspondence

* `arxiv-version_1_.tex` (`arXiv:2603.15962v1`):
  * Section 5.1, `\label{lem:L1LQ}` (`\label{item:lp-l1}`, lines 486–529):
    `exists_eLorentzNorm_bilinearRieszPotential_one_right_le`,
    `exists_eLorentzNorm_bilinearRieszPotential_one_left_le`,
    `exists_eLorentzNorm_bilinearRieszPotential_one_one_top_le`.
  * Section 5.1, Remark 5.2 (`\label{eq:riesz-dominates}`, lines 531–545):
    `exists_eLorentzNorm_bilinearBesselPotential_one_right_le`,
    `exists_eLorentzNorm_bilinearBesselPotential_one_left_le`,
    `exists_eLorentzNorm_bilinearBesselPotential_one_one_top_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_15962

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped Convolution ENNReal NNReal Real

/-! ### Private Lorentz and Dyadic Series Helpers -/

private lemma eLorentzNorm_enorm_self {α F : Type*} [MeasurableSpace α] [ENorm F]
    (f : α → F) (p q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm (fun x ↦ ‖f x‖ₑ) p q μ = eLorentzNorm f p q μ :=
  (equimeasurableENorm_iff.2 fun _ ↦ by simp only [eNorm_eq_self]).eLorentzNorm_eq p q

private lemma eLorentzNorm_const_mul_ennreal {α : Type*} [MeasurableSpace α]
    (c : ℝ≥0∞) (g : α → ℝ≥0∞) (p q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm (fun x ↦ c * g x) p q μ = c * eLorentzNorm g p q μ := by
  rw [eLorentzNorm_def, eLorentzNorm_def, ← lorentzRearrFunctional_def,
    ← lorentzRearrFunctional_def]
  simp only [eNorm_eq_self]
  rw [show μ.decreasingRearrangement (fun x ↦ c * g x) =
      fun s ↦ c * μ.decreasingRearrangement g s from
      funext fun s ↦ μ.decreasingRearrangement_const_mul _ _ s,
    lorentzRearrFunctional_const_mul (μ.measurable_decreasingRearrangement _)]

private lemma eLorentzNorm_le_const_mul_of_enorm_le {α F : Type*} [MeasurableSpace α] [ENorm F]
    {f : α → F} {g : α → ℝ≥0∞} {c : ℝ≥0∞} (hpt : ∀ x, ‖f x‖ₑ ≤ c * g x) (p q : ℝ≥0∞)
    (μ : Measure α) :
    eLorentzNorm f p q μ ≤ c * eLorentzNorm g p q μ := by
  rw [← eLorentzNorm_const_mul_ennreal c g p q μ, eLorentzNorm_def, eLorentzNorm_def,
    ← lorentzRearrFunctional_def, ← lorentzRearrFunctional_def]
  exact lorentzRearrFunctional_mono
    (fun s ↦ μ.decreasingRearrangement_mono (fun x ↦ by simpa using hpt x) s) p q

private lemma eLorentzNorm_le_of_enorm_le {α F : Type*} [MeasurableSpace α] [ENorm F]
    {f : α → F} {g : α → ℝ≥0∞} (hpt : ∀ x, ‖f x‖ₑ ≤ g x) (p q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm f p q μ ≤ eLorentzNorm g p q μ := by
  simpa using eLorentzNorm_le_const_mul_of_enorm_le (c := 1) (by simpa using hpt) p q μ

private lemma exists_dyadic_floor {t : ℝ} (ht : 0 < t) :
    ∃ K : ℤ, (2 : ℝ) ^ (K : ℝ) ≤ t ∧ t < (2 : ℝ) ^ ((K : ℝ) + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℤ := ⌊Real.log t / Real.log 2⌋
  refine ⟨K, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos zero_lt_two, mul_comm, ← Real.exp_log ht]
    exact Real.exp_le_exp.mpr ((le_div_iff₀ hlog2).mp (Int.floor_le _))
  · rw [Real.rpow_def_of_pos zero_lt_two, mul_comm, ← Real.exp_log ht]
    exact Real.exp_lt_exp.mpr ((div_lt_iff₀ hlog2).mp (Int.lt_floor_add_one _))

private lemma exists_dyadic_shell {t : ℝ} (ht : 0 < t) :
    ∃ k : ℤ, (2 : ℝ) ^ (-k - 1 : ℝ) ≤ t ∧ t < (2 : ℝ) ^ (-(k : ℝ)) := by
  obtain ⟨m, hm1, hm2⟩ := exists_dyadic_floor ht
  refine ⟨-(m + 1), ?_, ?_⟩
  · simpa [show (-(-(m + 1) : ℤ) - 1 : ℝ) = (m : ℝ) by push_cast; ring] using hm1
  · simpa [show (-((-(m + 1) : ℤ) : ℝ)) = (m : ℝ) + 1 by push_cast; ring] using hm2

private lemma tsum_int_split (K : ℤ) (a : ℤ → ℝ≥0∞) :
    ∑' k : ℤ, a k =
      (∑' n : ℕ, a (K - 1 - (n : ℤ))) + ∑' n : ℕ, a (K + (n : ℤ)) := by
  let f₁ : ℤ → ℝ≥0∞ := fun k ↦ if k < K then a k else 0
  let f₂ : ℤ → ℝ≥0∞ := fun k ↦ if ¬ k < K then a k else 0
  have hsum : a = fun k ↦ f₁ k + f₂ k := by
    ext k; dsimp only [f₁, f₂]; split_ifs <;> simp
  conv_lhs => rw [hsum, tsum_add]
  congr 1
  · symm
    refine (tsum_congr fun n : ℕ ↦ ?_).trans (Function.Injective.tsum_eq (f := f₁)
      (g := fun n : ℕ ↦ K - 1 - (n : ℤ)) (fun m n h ↦ by dsimp only at h; omega) fun k hk ↦ ?_)
    · have hlt : K - 1 - (n : ℤ) < K := by omega
      exact (ite_eq_left_iff.mpr fun hc ↦ (hc hlt).elim).symm
    · simp only [Function.mem_support, f₁] at hk
      have hlt : k < K := by by_contra h; exact hk (ite_eq_right_iff.mpr fun hc ↦ (h hc).elim)
      exact ⟨(K - 1 - k).toNat, by dsimp only; omega⟩
  · symm
    refine (tsum_congr fun n : ℕ ↦ ?_).trans (Function.Injective.tsum_eq (f := f₂)
      (g := fun n : ℕ ↦ K + (n : ℤ)) (fun m n h ↦ by dsimp only at h; omega) fun k hk ↦ ?_)
    · have hge : ¬ K + (n : ℤ) < K := by omega
      exact (ite_eq_left_iff.mpr fun hc ↦ (hc hge).elim).symm
    · simp only [Function.mem_support, f₂] at hk
      have hge : ¬ k < K := fun h ↦ hk (ite_eq_right_iff.mpr fun hc ↦ (hc h).elim)
      exact ⟨(k - K).toNat, by dsimp only; omega⟩

private lemma ennreal_tsum_rpow_le {ι : Type*} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (c : ι → ℝ≥0∞) :
    (∑' k : ι, c k) ^ θ ≤ ∑' k : ι, c k ^ θ := by
  have hfin : ∀ F : Finset ι, (∑ k ∈ F, c k) ^ θ ≤ ∑ k ∈ F, c k ^ θ := fun F ↦ by
    classical
    induction F using Finset.induction_on with
    | empty => simp [hθ0]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hθ0.le hθ1).trans (add_le_add_right ih _)
  rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_pos hθ0]
  exact iSup_le fun F ↦ (hfin F).trans (sum_le_tsum F)

private lemma lintegral_tsum_rpow_le_of_one_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ψ : ℕ → α → ℝ≥0∞} (hψ : ∀ k, AEMeasurable (ψ k) μ) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, (∑' k : ℕ, ψ k x) ^ p ∂μ) ^ (1 / p) ≤
      ∑' k : ℕ, (∫⁻ x, ψ k x ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfin : ∀ N : ℕ, (∫⁻ x, (∑ k ∈ Finset.range N, ψ k x) ^ p ∂μ) ^ (1 / p) ≤
      ∑ k ∈ Finset.range N, (∫⁻ x, ψ k x ^ p ∂μ) ^ (1 / p) := fun N ↦ by
    induction N with
    | zero => simp [hp0]
    | succ n ih =>
      have heq : ∀ x, ∑ k ∈ Finset.range (n + 1), ψ k x =
          (∑ k ∈ Finset.range n, ψ k x) + ψ n x := fun x ↦ Finset.sum_range_succ _ n
      simp_rw [heq, Finset.sum_range_succ]
      have hadd := ENNReal.lintegral_Lp_add_le (f := fun x ↦ ∑ k ∈ Finset.range n, ψ k x)
        (g := ψ n) (Finset.aemeasurable_fun_sum _ fun k _ ↦ hψ k) (hψ n) hp
      exact hadd.trans (add_le_add ih le_rfl)
  have hle_pow : ∀ N : ℕ, ∫⁻ x, (∑ k ∈ Finset.range N, ψ k x) ^ p ∂μ ≤
      (∑' k : ℕ, (∫⁻ x, ψ k x ^ p ∂μ) ^ (1 / p)) ^ p := fun N ↦ by
    have hN := (hfin N).trans (sum_le_tsum (Finset.range N))
    rw [one_div, ENNReal.rpow_inv_le_iff hp0] at hN
    simpa [one_div] using hN
  have hsup : (fun x ↦ (∑' k : ℕ, ψ k x) ^ p) =
      fun x ↦ ⨆ N : ℕ, (∑ k ∈ Finset.range N, ψ k x) ^ p := by
    ext x
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_rpow_of_pos hp0]
  rw [one_div, ENNReal.rpow_inv_le_iff hp0, hsup,
    lintegral_iSup' (f := fun N x ↦ (∑ k ∈ Finset.range N, ψ k x) ^ p)
      (fun N ↦ (Finset.aemeasurable_fun_sum _ fun k _ ↦ hψ k).pow_const p)
      (ae_of_all _ fun x m n hmn ↦
        ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) hp0.le)]
  simpa [one_div] using iSup_le hle_pow

/-! ### Section 5.1: Uniform Ball-Average Bound and Kenig–Stein Weak-Type Estimate -/

section RieszEndpoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma eBilinearBallAvg_le_lconvolution_two_smul (R : ℝ) (f g : E → ℝ≥0∞) (x : E) :
    eBilinearBallAvg R f g x ≤ (f ⋆ₗ[volume] g) ((2 : ℝ) • x) := by
  rw [eBilinearBallAvg_def, lconvolution_def]
  refine (setLIntegral_le_lintegral _ _).trans_eq ?_
  have hmp : MeasurePreserving (fun u : E ↦ x - u) volume volume := by
    simpa [sub_eq_add_neg, Function.comp_def] using
      (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  rw [← hmp.lintegral_comp_emb (Homeomorph.subLeft x).measurableEmbedding]
  refine lintegral_congr fun u ↦ ?_
  rw [sub_sub_cancel, show x + (x - u) = -u + (2 : ℝ) • x by rw [two_smul]; abel]

/-- **Uniform `L^p × L^1 → L^p` bound for `eBilinearBallAvg R` (`1 ≤ p ≤ ∞`):**
`eLpNorm (eBilinearBallAvg R f g) p volume ≤ 2^{-(dim E) / p} * ‖f‖_{L^p} * ‖g‖_{L^1}`
uniformly in `R : ℝ`. -/
theorem eLpNorm_eBilinearBallAvg_one_right_le (R : ℝ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f g : E → ℝ≥0∞} (hf : AEMeasurable f volume) (hg : AEMeasurable g volume) :
    eLpNorm (eBilinearBallAvg R f g) p volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ (-((Module.finrank ℝ E : ℝ) / p.toReal))) *
        eLpNorm f p volume * eLpNorm g 1 volume := by
  have hmono : eLpNorm (eBilinearBallAvg R f g) p volume ≤
      eLpNorm (fun x : E ↦ (f ⋆ₗ[volume] g) ((2 : ℝ) • x)) p volume :=
    eLpNorm_mono_eNorm (aemeasurable_eBilinearBallAvg R hf hg).aestronglyMeasurable fun x ↦ by
      simpa using eBilinearBallAvg_le_lconvolution_two_smul R f g x
  have hdil := Measure.eLpNorm_comp_inv_smul (μ := (volume : Measure E))
    (f ⋆ₗ[volume] g) (r := (2 : ℝ)⁻¹) (by norm_num) p
  simp only [inv_inv, abs_inv, abs_of_pos (zero_lt_two' ℝ), Real.inv_rpow zero_le_two,
    ← Real.rpow_neg zero_le_two] at hdil
  have hconv : eLpNorm (f ⋆ₗ[volume] g) p volume ≤ eLpNorm f p volume * eLpNorm g 1 volume :=
    eLpNorm_lconvolution_le hp le_rfl (by rw [inv_one, add_comm]) hf hg
  exact (hmono.trans_eq hdil).trans ((mul_le_mul_right hconv _).trans_eq (mul_assoc _ _ _).symm)

private lemma eBilinearRieszPotential_le_tsum_eBilinearBallAvg {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) (f g : E → ℝ≥0∞) (x : E) :
    eBilinearRieszPotential s f g x ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) - s)) *
        ∑' k : ℤ,
          ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * ((Module.finrank ℝ E : ℝ) - s))) *
            eBilinearBallAvg ((2 : ℝ) ^ (-(k : ℝ))) f g x := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp (hs.trans hsd))
  let A : ℤ → Set E := fun k ↦ {y : E | (2 : ℝ) ^ (-k - 1 : ℝ) ≤ ‖y‖ ∧ ‖y‖ < (2 : ℝ) ^ (-(k : ℝ))}
  have hcover : ({0} : Set E)ᶜ ⊆ ⋃ k : ℤ, A k := fun y hy ↦
    let ⟨k, hk1, hk2⟩ := exists_dyadic_shell (norm_pos_iff.mpr hy); mem_iUnion.mpr ⟨k, hk1, hk2⟩
  have hae0 : ∀ᵐ y : E ∂volume, y ∈ ({0} : Set E)ᶜ :=
    compl_mem_ae_iff.mpr (measure_singleton (0 : E))
  rw [eBilinearRieszPotential_def, ← Measure.restrict_eq_self_of_ae_mem hae0,
    ← ENNReal.tsum_mul_left]
  refine (lintegral_mono_set hcover).trans ((lintegral_iUnion_le _ _).trans ?_)
  refine Summable.tsum_le_tsum (fun k ↦ ?_) CompleteLattice.summable CompleteLattice.summable
  have hmeas_A : MeasurableSet (A k) :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hker : ∀ y ∈ A k, ‖y‖ₑ ^ (s - d) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (d - s)) * ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (d - s))) :=
    fun y ⟨hy1, _⟩ ↦ by
      have hy_pos : 0 < ‖y‖ := (Real.rpow_pos_of_pos zero_lt_two _).trans_le hy1
      have hrp : ‖y‖ ^ (s - d) ≤ ((2 : ℝ) ^ (-k - 1 : ℝ)) ^ (s - d) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos zero_lt_two _) hy1 (sub_neg.mpr hsd).le
      rw [← Real.rpow_mul zero_le_two,
        show (-k - 1 : ℝ) * (s - d) = (d - s) + (k : ℝ) * (d - s) by ring,
        Real.rpow_add zero_lt_two] at hrp
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hy_pos,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hrp
  have hsub_ball : A k ⊆ ball (0 : E) ((2 : ℝ) ^ (-(k : ℝ))) := fun y hy ↦ by simpa using hy.2
  calc ∫⁻ y in A k, ‖y‖ₑ ^ (s - d) * f (x - y) * g (x + y)
      ≤ ∫⁻ y in A k, (ENNReal.ofReal ((2 : ℝ) ^ (d - s)) *
            ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (d - s)))) * (f (x - y) * g (x + y)) :=
        setLIntegral_mono' hmeas_A fun y hy ↦ by
          rw [mul_assoc]; exact mul_le_mul' (hker y hy) le_rfl
    _ ≤ ∫⁻ y in ball (0 : E) ((2 : ℝ) ^ (-(k : ℝ))),
          (ENNReal.ofReal ((2 : ℝ) ^ (d - s)) *
            ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (d - s)))) * (f (x - y) * g (x + y)) :=
        lintegral_mono_set hsub_ball
    _ = ENNReal.ofReal ((2 : ℝ) ^ (d - s)) *
          (ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (d - s))) *
            eBilinearBallAvg ((2 : ℝ) ^ (-(k : ℝ))) f g x) := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          ENNReal.ofReal_ne_top), eBilinearBallAvg_def, mul_assoc]

/-- **Unified weak-type `L^p × L^1 → L^{r_1, ∞}` bound for `eBilinearRieszPotential`
(`1 ≤ p < ∞`):** for `0 < s < dim E`, `1 ≤ p < ∞`, and `1 / p + 1 = 1 / r_1 + s / dim E`, there
exists `C > 0` such that `‖ℐ_s^+(f, g)‖_{L^{r_1, ∞}} ≤ ofReal C * ‖f‖_{L^p} * ‖g‖_{L^1}`. -/
theorem exists_eLorentzNorm_eBilinearRieszPotential_one_right_top_le {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r₁ : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞)
    (hpr : (p⁻¹).toReal + 1 = (r₁⁻¹).toReal + s / (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ≥0∞,
      AEMeasurable f volume → AEMeasurable g volume →
      eLorentzNorm (eBilinearRieszPotential s f g) r₁ ∞ volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g 1 volume := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd : 0 < d := hs.trans hsd
  have hds : 0 < d - s := sub_pos.mpr hsd
  have hsd_lt1 : s / d < 1 := (div_lt_one hd).mpr hsd
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set P : ℝ := p.toReal
  have hP1 : 1 ≤ P := ENNReal.toReal_one ▸ ENNReal.toReal_mono hptop hp1
  have hP0 : 0 < P := zero_lt_one.trans_le hP1
  have hpinv : (p⁻¹).toReal = 1 / P := by rw [ENNReal.toReal_inv, one_div]
  have hrinv_pos : 0 < (r₁⁻¹).toReal := by linarith [one_div_pos.mpr hP0]
  have hr₁0 : r₁ ≠ 0 := fun h ↦ by simp [h] at hrinv_pos
  have hr₁top : r₁ ≠ ∞ := fun h ↦ by simp [h] at hrinv_pos
  set R₁ : ℝ := r₁.toReal
  have hR₁0 : 0 < R₁ := ENNReal.toReal_pos hr₁0 hr₁top
  have hrinv : (r₁⁻¹).toReal = 1 / R₁ := by rw [ENNReal.toReal_inv, one_div]
  set u : ℝ≥0∞ := (p⁻¹ + 1)⁻¹
  have hu_inv : p⁻¹ + 1⁻¹ = u⁻¹ := by rw [inv_one, inv_inv]
  have hu_le1 : u ≤ 1 := ENNReal.inv_le_one.mpr le_add_self
  have hu0 : u ≠ 0 := ENNReal.inv_ne_zero.mpr
    (ENNReal.add_ne_top.mpr ⟨ENNReal.inv_ne_top.mpr hp0, ENNReal.one_ne_top⟩)
  have hutop : u ≠ ∞ := ENNReal.inv_ne_top.mpr (by simp)
  set U : ℝ := u.toReal
  have hU0 : 0 < U := ENNReal.toReal_pos hu0 hutop
  have hU1 : U ≤ 1 := by simpa [U] using ENNReal.toReal_mono ENNReal.one_ne_top hu_le1
  have huinv_real : 1 / U = 1 / P + 1 := by
    have h := congr_arg ENNReal.toReal hu_inv
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr hp0) (by simp), hpinv, inv_one,
      ENNReal.toReal_one, ENNReal.toReal_inv] at h
    simpa [one_div, U] using h.symm
  obtain ⟨C₁, hC₁, hball_u⟩ := exists_eLpNorm_eBilinearBallAvg_le (E := E)
    hp1 hptop le_rfl ENNReal.one_ne_top hu_inv hu_le1
  set q_lo : ℝ := (2 : ℝ) ^ (-(d - s))
  have hq_lo0 : 0 < q_lo := Real.rpow_pos_of_pos zero_lt_two _
  have hq_lo1 : q_lo < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hds)
  set q_hi : ℝ := (2 : ℝ) ^ (-s * U)
  have hq_hi0 : 0 < q_hi := Real.rpow_pos_of_pos zero_lt_two _
  have hq_hi1 : q_hi < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hs) hU0)
  set M_lo : ℝ := (2 * q_lo / (1 - q_lo)) ^ P
  set M_hi : ℝ := (2 * C₁) ^ U * (2 : ℝ) ^ (s * U) / (1 - q_hi)
  have hM_lo : 0 < M_lo := Real.rpow_pos_of_pos (div_pos (by positivity) (sub_pos.mpr hq_lo1)) _
  have hM_hi : 0 < M_hi := div_pos (by positivity) (sub_pos.mpr hq_hi1)
  set C_S : ℝ := (M_lo + M_hi) ^ (1 / R₁)
  have hC_S : 0 < C_S := Real.rpow_pos_of_pos (add_pos hM_lo hM_hi) _
  refine ⟨(2 : ℝ) ^ (d - s) * C_S, by positivity, fun f g hf hg ↦ ?_⟩
  let S : E → ℝ≥0∞ := fun x ↦ ∑' k : ℤ,
    ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (d - s))) *
      eBilinearBallAvg ((2 : ℝ) ^ (-(k : ℝ))) f g x
  have hdom : eLorentzNorm (eBilinearRieszPotential s f g) r₁ ∞ volume ≤
      ENNReal.ofReal ((2 : ℝ) ^ (d - s)) * eLorentzNorm S r₁ ∞ volume :=
    eLorentzNorm_le_const_mul_of_enorm_le
      (fun x ↦ by simpa [S] using eBilinearRieszPotential_le_tsum_eBilinearBallAvg hs hsd f g x)
      r₁ ∞ volume
  suffices hS_bound : eLorentzNorm S r₁ ∞ volume ≤
      ENNReal.ofReal C_S * eLpNorm f p volume * eLpNorm g 1 volume by
    refine (hdom.trans (mul_le_mul_right hS_bound _)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity)]; ring
  rcases eq_or_ne (eLpNorm f p volume) 0 with hf0 | hf0
  · have hf_ae : f =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff hp0).mp hf0
    have hS_ae : S =ᵐ[volume] 0 := by
      have hall : ∀ᵐ x ∂volume, ∀ k : ℤ,
          eBilinearBallAvg ((2 : ℝ) ^ (-(k : ℝ))) f g x = 0 :=
        ae_all_iff.mpr fun k ↦
          (eBilinearBallAvg_congr_ae _ hf_ae Filter.EventuallyEq.rfl).trans
            (ae_of_all _ fun x ↦ by simp [eBilinearBallAvg_def])
      exact hall.mono fun x hx ↦ by simp [S, hx]
    rw [eLorentzNorm_congr_ae hS_ae, eLorentzNorm_zero, hf0, mul_zero, zero_mul]
  rcases eq_or_ne (eLpNorm g 1 volume) 0 with hg0 | hg0
  · have hg_ae : g =ᵐ[volume] 0 := (eLpNorm_eq_zero_iff one_ne_zero).mp hg0
    have hS_ae : S =ᵐ[volume] 0 := by
      have hall : ∀ᵐ x ∂volume, ∀ k : ℤ,
          eBilinearBallAvg ((2 : ℝ) ^ (-(k : ℝ))) f g x = 0 :=
        ae_all_iff.mpr fun k ↦
          (eBilinearBallAvg_congr_ae _ Filter.EventuallyEq.rfl hg_ae).trans
            (ae_of_all _ fun x ↦ by simp [eBilinearBallAvg_def])
      exact hall.mono fun x hx ↦ by simp [S, hx]
    rw [eLorentzNorm_congr_ae hS_ae, eLorentzNorm_zero, hg0, mul_zero]
  rcases eq_or_ne (eLpNorm f p volume) ∞ with hftop | hftop
  · rw [hftop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_S).ne', ENNReal.top_mul hg0]
    exact le_top
  rcases eq_or_ne (eLpNorm g 1 volume) ∞ with hgtop | hgtop
  · rw [hgtop, ENNReal.mul_top (mul_ne_zero (ENNReal.ofReal_pos.mpr hC_S).ne' hf0)]
    exact le_top
  set A : ℝ := (eLpNorm f p volume).toReal * (eLpNorm g 1 volume).toReal
  have hA0 : 0 < A :=
    mul_pos (ENNReal.toReal_pos hf0 hftop) (ENNReal.toReal_pos hg0 hgtop)
  have hFG_eq : eLpNorm f p volume * eLpNorm g 1 volume = ENNReal.ofReal A := by
    rw [ENNReal.ofReal_mul (ENNReal.toReal_nonneg), ENNReal.ofReal_toReal hftop,
      ENNReal.ofReal_toReal hgtop]
  rw [mul_assoc, hFG_eq, ← ENNReal.ofReal_mul hC_S.le,
    eLorentzNorm_top_right_eq_iSup_meas_lt S hr₁0 hr₁top volume]
  refine iSup₂_le fun lam (hlam : 0 < lam) ↦ ?_
  set t : ℝ := (A / lam) ^ (-R₁ / d)
  have ht0 : 0 < t := Real.rpow_pos_of_pos (div_pos hA0 hlam) _
  obtain ⟨K, hK_le, hK_gt⟩ := exists_dyadic_floor ht0
  have hK_gt' : t / 2 ≤ (2 : ℝ) ^ (K : ℝ) := by
    rw [Real.rpow_add zero_lt_two, Real.rpow_one] at hK_gt; linarith
  let term : ℤ → E → ℝ≥0∞ := fun k x ↦
    ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (d - s))) *
      eBilinearBallAvg ((2 : ℝ) ^ (-(k : ℝ))) f g x
  have hterm_ae : ∀ k : ℤ, AEMeasurable (term k) volume := fun k ↦
    aemeasurable_const.mul (aemeasurable_eBilinearBallAvg _ hf hg)
  let S_lo : E → ℝ≥0∞ := fun x ↦ ∑' n : ℕ, term (K - 1 - (n : ℤ)) x
  let S_hi : E → ℝ≥0∞ := fun x ↦ ∑' n : ℕ, term (K + (n : ℤ)) x
  have hS_split : ∀ x : E, S x = S_lo x + S_hi x := fun x ↦ tsum_int_split K (fun k ↦ term k x)
  have hS_lo_ae : AEMeasurable S_lo volume := AEMeasurable.tsum fun n ↦ hterm_ae _
  have hS_hi_ae : AEMeasurable S_hi volume := AEMeasurable.tsum fun n ↦ hterm_ae _
  have hlo_meas : volume {x : E | ENNReal.ofReal (lam / 2) < S_lo x} ≤
      ENNReal.ofReal (M_lo * (A / lam) ^ R₁) := by
    have hnorm_n : ∀ n : ℕ, (∫⁻ x : E, term (K - 1 - (n : ℤ)) x ^ P) ^ (1 / P) ≤
        ENNReal.ofReal (q_lo * (2 : ℝ) ^ ((K : ℝ) * (d - s)) * A) *
          ENNReal.ofReal q_lo ^ n := fun n ↦ by
      have hk_eq : ((K - 1 - (n : ℤ) : ℤ) : ℝ) * (d - s) =
          -(d - s) + (K : ℝ) * (d - s) + (n : ℝ) * (-(d - s)) := by push_cast; ring
      have hw_eq : (2 : ℝ) ^ (((K - 1 - (n : ℤ) : ℤ) : ℝ) * (d - s)) =
          q_lo * (2 : ℝ) ^ ((K : ℝ) * (d - s)) * q_lo ^ n := by
        rw [hk_eq, Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two, mul_comm (n : ℝ),
          Real.rpow_mul zero_le_two (-(d - s)) (n : ℝ), Real.rpow_natCast]
      have hlhs : (∫⁻ x : E, term (K - 1 - (n : ℤ)) x ^ P) ^ (1 / P) =
          eLpNorm (term (K - 1 - (n : ℤ))) p volume := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (hterm_ae _).aestronglyMeasurable]
        simp [P]
      rw [hlhs]
      have h1 : eLpNorm (term (K - 1 - (n : ℤ))) p volume =
          ENNReal.ofReal ((2 : ℝ) ^ (((K - 1 - (n : ℤ) : ℤ) : ℝ) * (d - s))) *
            eLpNorm (eBilinearBallAvg ((2 : ℝ) ^ (-((K - 1 - (n : ℤ) : ℤ) : ℝ))) f g) p volume :=
        eLpNorm_const_mul_ennreal
          (aemeasurable_eBilinearBallAvg _ hf hg).aestronglyMeasurable
      have h2 : eLpNorm (eBilinearBallAvg ((2 : ℝ) ^ (-((K - 1 - (n : ℤ) : ℤ) : ℝ))) f g) p
          volume ≤ ENNReal.ofReal A := by
        refine (eLpNorm_eBilinearBallAvg_one_right_le _ hp1 hf hg).trans ?_
        rw [mul_assoc, hFG_eq]
        have hle1 : ENNReal.ofReal ((2 : ℝ) ^ (-(d / P))) ≤ 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal
            (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (by positivity)))
        exact (mul_le_mul_left hle1 _).trans_eq (one_mul _)
      refine (h1.trans_le (mul_le_mul_right h2 _)).trans_eq ?_
      rw [hw_eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hq_lo0.le,
        mul_right_comm, ← ENNReal.ofReal_mul (by positivity)]
    have hmink : (∫⁻ x : E, S_lo x ^ P) ^ (1 / P) ≤
        ENNReal.ofReal (q_lo / (1 - q_lo) * (2 : ℝ) ^ ((K : ℝ) * (d - s)) * A) := by
      refine (lintegral_tsum_rpow_le_of_one_le (fun n ↦ hterm_ae _) hP1).trans ?_
      refine (Summable.tsum_le_tsum hnorm_n
        CompleteLattice.summable CompleteLattice.summable).trans_eq ?_
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ hq_lo0.le, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq_lo1),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hint_lo : ∫⁻ x : E, S_lo x ^ P ≤
        ENNReal.ofReal ((q_lo / (1 - q_lo) * (2 : ℝ) ^ ((K : ℝ) * (d - s)) * A) ^ P) := by
      have h := ENNReal.rpow_le_rpow hmink hP0.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hP0.ne', ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_pos (by positivity)] at h
    have hmarkov : ENNReal.ofReal ((lam / 2) ^ P) *
        volume {x : E | ENNReal.ofReal (lam / 2) < S_lo x} ≤ ∫⁻ x : E, S_lo x ^ P := by
      have hsub : {x : E | ENNReal.ofReal (lam / 2) < S_lo x} ⊆
          {x : E | ENNReal.ofReal ((lam / 2) ^ P) ≤ S_lo x ^ P} := fun x hx ↦ by
        rw [mem_ofPred_eq, ← ENNReal.ofReal_rpow_of_pos (half_pos hlam)]
        exact ENNReal.rpow_le_rpow hx.le hP0.le
      exact (mul_le_mul_right (measure_mono hsub) _).trans
        (mul_meas_ge_le_lintegral₀ (hS_lo_ae.pow_const P) _)
    have hK_pow : ((2 : ℝ) ^ ((K : ℝ) * (d - s))) ^ P ≤ (A / lam) ^ (R₁ - P) := by
      rw [← Real.rpow_mul zero_le_two, mul_assoc (K : ℝ), Real.rpow_mul zero_le_two]
      refine (Real.rpow_le_rpow (by positivity) hK_le (by positivity)).trans_eq ?_
      dsimp only [t]
      rw [← Real.rpow_mul (by positivity)]
      congr 1
      have hrel : 1 / R₁ - (1 - s / d) = 1 / P := by linarith [hpr, hpinv, hrinv]
      calc -R₁ / d * ((d - s) * P) = -R₁ * P * (1 - s / d) := by field_simp [hd.ne']
        _ = -R₁ * P * (1 / R₁ - 1 / P) := by rw [← hrel]; ring
        _ = R₁ - P := by field_simp [hR₁0.ne', hP0.ne']; ring
    have hprod_le : ENNReal.ofReal ((lam / 2) ^ P) *
        volume {x : E | ENNReal.ofReal (lam / 2) < S_lo x} ≤
        ENNReal.ofReal ((lam / 2) ^ P) * ENNReal.ofReal (M_lo * (A / lam) ^ R₁) := by
      refine hmarkov.trans (hint_lo.trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.mul_rpow (by positivity) hA0.le, Real.mul_rpow (by positivity) (by positivity)]
      calc (q_lo / (1 - q_lo)) ^ P * ((2 : ℝ) ^ ((K : ℝ) * (d - s))) ^ P * A ^ P
          ≤ (q_lo / (1 - q_lo)) ^ P * (A / lam) ^ (R₁ - P) * A ^ P := by gcongr
        _ = (lam / 2) ^ P * (M_lo * (A / lam) ^ R₁) := by
            dsimp only [M_lo]
            rw [show 2 * q_lo / (1 - q_lo) = 2 * (q_lo / (1 - q_lo)) by ring,
              Real.mul_rpow zero_le_two (by positivity),
              Real.div_rpow hlam.le zero_le_two,
              Real.rpow_sub (div_pos hA0 hlam),
              Real.div_rpow hA0.le hlam.le P, Real.div_rpow hA0.le hlam.le R₁]
            have h2P : (2 : ℝ) ^ P ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two P).ne'
            have hAP : A ^ P ≠ 0 := (Real.rpow_pos_of_pos hA0 P).ne'
            have hlP : lam ^ P ≠ 0 := (Real.rpow_pos_of_pos hlam P).ne'
            field_simp [h2P, hAP, hlP]
    exact (ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (half_pos hlam) P)).ne'
      ENNReal.ofReal_ne_top).mp hprod_le
  have hhi_meas : volume {x : E | ENNReal.ofReal (lam / 2) < S_hi x} ≤
      ENNReal.ofReal (M_hi * (A / lam) ^ R₁) := by
    have hterm_u : ∀ n : ℕ, ∫⁻ x : E, term (K + (n : ℤ)) x ^ U ≤
        ENNReal.ofReal ((C₁ * A) ^ U * (2 : ℝ) ^ (-(K : ℝ) * s * U)) *
          ENNReal.ofReal q_hi ^ n := fun n ↦ by
      set k : ℤ := K + (n : ℤ)
      have hR_pos : 0 < (2 : ℝ) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
      have hb := hball_u ((2 : ℝ) ^ (-(k : ℝ))) hR_pos f g hf hg
      rw [mul_assoc, hFG_eq, ← ENNReal.ofReal_mul (by positivity)] at hb
      have hlhs : ∫⁻ x : E, term k x ^ U = (eLpNorm (term k) u volume) ^ U := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hu0 hutop (hterm_ae k).aestronglyMeasurable,
          ← ENNReal.rpow_mul, one_div_mul_cancel hU0.ne', ENNReal.rpow_one]
        simp [U]
      rw [hlhs, show eLpNorm (term k) u volume =
          ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) * (d - s))) *
            eLpNorm (eBilinearBallAvg ((2 : ℝ) ^ (-(k : ℝ))) f g) u volume from
        eLpNorm_const_mul_ennreal (aemeasurable_eBilinearBallAvg _ hf hg).aestronglyMeasurable,
        ENNReal.mul_rpow_of_nonneg _ _ hU0.le]
      refine (mul_le_mul_right (ENNReal.rpow_le_rpow hb hU0.le) _).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow hq_hi0.le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [← Real.rpow_mul zero_le_two (-(k : ℝ)) d, ← Real.mul_rpow (by positivity) (by positivity)]
      have hbase : (2 : ℝ) ^ ((k : ℝ) * (d - s)) * (C₁ * (2 : ℝ) ^ (-(k : ℝ) * d) * A) =
          C₁ * A * (2 : ℝ) ^ (-(k : ℝ) * s) := by
        calc (2 : ℝ) ^ ((k : ℝ) * (d - s)) * (C₁ * (2 : ℝ) ^ (-(k : ℝ) * d) * A)
            = C₁ * A * ((2 : ℝ) ^ ((k : ℝ) * (d - s)) * (2 : ℝ) ^ (-(k : ℝ) * d)) := by ring
          _ = C₁ * A * (2 : ℝ) ^ (-(k : ℝ) * s) := by
              rw [← Real.rpow_add zero_lt_two]; congr 2; ring
      rw [hbase, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul zero_le_two (-(k : ℝ) * s) U]
      have hexp : -(k : ℝ) * s * U = -(K : ℝ) * s * U + (n : ℝ) * (-s * U) := by
        dsimp only [k]; push_cast; ring
      rw [hexp, Real.rpow_add zero_lt_two, mul_comm (n : ℝ),
        Real.rpow_mul zero_le_two (-s * U) (n : ℝ), Real.rpow_natCast]
      ring
    have hint_hi : ∫⁻ x : E, S_hi x ^ U ≤
        ENNReal.ofReal ((C₁ * A) ^ U / (1 - q_hi) * (2 : ℝ) ^ (-(K : ℝ) * s * U)) := by
      have hpt : ∀ x : E, S_hi x ^ U ≤ ∑' n : ℕ, term (K + (n : ℤ)) x ^ U := fun x ↦
        ennreal_tsum_rpow_le hU0 hU1 _
      refine ((lintegral_mono hpt).trans_eq
        (lintegral_tsum fun n ↦ (hterm_ae _).pow_const U)).trans ?_
      refine (Summable.tsum_le_tsum hterm_u
        CompleteLattice.summable CompleteLattice.summable).trans_eq ?_
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ hq_hi0.le, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq_hi1),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hmarkov : ENNReal.ofReal ((lam / 2) ^ U) *
        volume {x : E | ENNReal.ofReal (lam / 2) < S_hi x} ≤ ∫⁻ x : E, S_hi x ^ U := by
      have hsub : {x : E | ENNReal.ofReal (lam / 2) < S_hi x} ⊆
          {x : E | ENNReal.ofReal ((lam / 2) ^ U) ≤ S_hi x ^ U} := fun x hx ↦ by
        rw [mem_ofPred_eq, ← ENNReal.ofReal_rpow_of_pos (half_pos hlam)]
        exact ENNReal.rpow_le_rpow hx.le hU0.le
      exact (mul_le_mul_right (measure_mono hsub) _).trans
        (mul_meas_ge_le_lintegral₀ (hS_hi_ae.pow_const U) _)
    have hK_pow : (2 : ℝ) ^ (-(K : ℝ) * s * U) ≤
        (2 : ℝ) ^ (s * U) * (A / lam) ^ (R₁ - U) := by
      have h1 : ((2 : ℝ) ^ (K : ℝ)) ^ (-(s * U)) ≤ (t / 2) ^ (-(s * U)) :=
        Real.rpow_le_rpow_of_nonpos (half_pos ht0) hK_gt' (neg_nonpos.mpr (by positivity))
      rw [← Real.rpow_mul zero_le_two, show (K : ℝ) * -(s * U) = -(K : ℝ) * s * U by ring] at h1
      refine h1.trans_eq ?_
      rw [div_eq_mul_inv, Real.mul_rpow ht0.le (by norm_num),
        Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv, mul_comm]
      congr 1; dsimp only [t]
      rw [← Real.rpow_mul (by positivity)]
      congr 1
      have hrel : s / d + 1 / R₁ = 1 / U := by linarith [hpr, hpinv, hrinv, huinv_real]
      calc -R₁ / d * -(s * U) = R₁ * U * (s / d) := by field_simp [hd.ne']
        _ = R₁ * U * (1 / U - 1 / R₁) := by rw [← hrel]; ring
        _ = R₁ - U := by field_simp [hR₁0.ne', hU0.ne']
    have hprod_le : ENNReal.ofReal ((lam / 2) ^ U) *
        volume {x : E | ENNReal.ofReal (lam / 2) < S_hi x} ≤
        ENNReal.ofReal ((lam / 2) ^ U) * ENNReal.ofReal (M_hi * (A / lam) ^ R₁) := by
      refine hmarkov.trans (hint_hi.trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (C₁ * A) ^ U / (1 - q_hi) * (2 : ℝ) ^ (-(K : ℝ) * s * U)
          ≤ (C₁ * A) ^ U / (1 - q_hi) * ((2 : ℝ) ^ (s * U) * (A / lam) ^ (R₁ - U)) := by gcongr
        _ = (lam / 2) ^ U * (M_hi * (A / lam) ^ R₁) := by
            dsimp only [M_hi]
            rw [Real.mul_rpow hC₁.le hA0.le, Real.mul_rpow zero_le_two hC₁.le,
              Real.div_rpow hlam.le zero_le_two,
              Real.rpow_sub (div_pos hA0 hlam),
              Real.div_rpow hA0.le hlam.le U, Real.div_rpow hA0.le hlam.le R₁]
            have h2U : (2 : ℝ) ^ U ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two U).ne'
            have hAU : A ^ U ≠ 0 := (Real.rpow_pos_of_pos hA0 U).ne'
            have hlU : lam ^ U ≠ 0 := (Real.rpow_pos_of_pos hlam U).ne'
            field_simp [h2U, hAU, hlU]
    exact (ENNReal.mul_le_mul_iff_right
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (half_pos hlam) U)).ne'
      ENNReal.ofReal_ne_top).mp hprod_le
  have hmeas_tot : volume {x : E | ENNReal.ofReal lam < ‖S x‖ₑ} ≤
      ENNReal.ofReal ((M_lo + M_hi) * (A / lam) ^ R₁) := by
    have hsub : {x : E | ENNReal.ofReal lam < ‖S x‖ₑ} ⊆
        {x : E | ENNReal.ofReal (lam / 2) < S_lo x} ∪
          {x : E | ENNReal.ofReal (lam / 2) < S_hi x} := fun x hx ↦ by
      simp only [mem_ofPred_eq, eNorm_eq_self, hS_split x] at hx
      rw [mem_union, mem_ofPred_eq, mem_ofPred_eq]
      by_contra! hnot
      have hadd := add_le_add hnot.1 hnot.2
      rw [← ENNReal.ofReal_add (half_pos hlam).le (half_pos hlam).le, add_halves] at hadd
      exact hx.not_ge hadd
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    refine (add_le_add hlo_meas hhi_meas).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  rw [hrinv]
  refine (mul_le_mul_right (ENNReal.rpow_le_rpow hmeas_tot (one_div_pos.mpr hR₁0).le) _).trans_eq
    ?_
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul hlam.le,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hR₁0.ne', Real.rpow_one]
  congr 1; dsimp only [C_S]; field_simp [hlam.ne']

/-- **Kenig–Stein Lemma 5.1(2), extended version:** for `0 < s < dim E` and
`r_{**} = ofReal (dim E / (2 * dim E - s))`, `ℐ_s^+` maps `L^1(E) × L^1(E) → L^{r_{**}, ∞}(E)`. -/
theorem exists_eLorentzNorm_eBilinearRieszPotential_one_one_top_le {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ≥0∞,
      AEMeasurable f volume → AEMeasurable g volume →
      eLorentzNorm (eBilinearRieszPotential s f g)
          (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / (2 * (Module.finrank ℝ E : ℝ) - s)))
          ∞ volume ≤
        ENNReal.ofReal C * eLpNorm f 1 volume * eLpNorm g 1 volume := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd : 0 < d := hs.trans hsd
  have h2ds : 0 < 2 * d - s := by linarith
  have hpr : ((1 : ℝ≥0∞)⁻¹).toReal + 1 =
      ((ENNReal.ofReal (d / (2 * d - s)))⁻¹).toReal + s / d := by
    rw [inv_one, ENNReal.toReal_one, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (div_pos hd h2ds).le, inv_div]
    field_simp [hd.ne']; ring
  exact exists_eLorentzNorm_eBilinearRieszPotential_one_right_top_le hs hsd le_rfl
    ENNReal.one_ne_top hpr

/-- **Kenig–Stein Lemma 5.1(2):** for `0 < s < dim E` and
`r_{**} = ofReal (dim E / (2 * dim E - s))`, there exists `C > 0` such that
`‖ℐ_s(f, g)‖_{L^{r_{**}, ∞}} ≤ ofReal C * ‖f‖_{L^1} * ‖g‖_{L^1}`. -/
theorem exists_eLorentzNorm_bilinearRieszPotential_one_one_top_le {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLorentzNorm (bilinearRieszPotential s f g)
          (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / (2 * (Module.finrank ℝ E : ℝ) - s)))
          ∞ volume ≤
        ENNReal.ofReal C * eLpNorm f 1 volume * eLpNorm g 1 volume := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp (hs.trans hsd))
  obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_eBilinearRieszPotential_one_one_top_le (E := E) hs
    hsd
  refine ⟨C, hC, fun f g hf hg ↦ ?_⟩
  refine (eLorentzNorm_le_of_enorm_le
    (enorm_bilinearRieszPotential_le_eBilinearRieszPotential s f g) _ ∞ volume).trans ?_
  exact (hbound _ _ hf.eNorm hg.eNorm).trans_eq (by rw [eLpNorm_eNorm f hf, eLpNorm_eNorm g hg])

/-- **Lorentz membership for Kenig–Stein Lemma 5.1(2):** `f, g ∈ L^1(E)`
implies `ℐ_s(f, g) ∈ L^{dim E / (2 * dim E - s), ∞}(E)`. -/
theorem memLorentz_bilinearRieszPotential_one_one_top {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {f g : E → ℝ}
    (hf : MemLp f 1 volume) (hg : MemLp g 1 volume) :
    MemLorentz (bilinearRieszPotential s f g)
      (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / (2 * (Module.finrank ℝ E : ℝ) - s)))
      ∞ volume := by
  obtain ⟨C, _, hbound⟩ := exists_eLorentzNorm_bilinearRieszPotential_one_one_top_le (E := E) hs
    hsd
  refine memLorentz_iff.mpr ⟨aestronglyMeasurable_bilinearRieszPotential s
    hf.aestronglyMeasurable hg.aestronglyMeasurable,
    (hbound f g hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt ?_⟩
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_iff.mp hf))
    (memLp_iff.mp hg)

/-! ### Section 5.1: Kenig–Stein Strong Lorentz Upgrade (`1 < p < ∞`, `α_1 ≥ p`) -/

private lemma exists_eLorentzNorm_eBilinearRieszPotential_same_le {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r₁ : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞)
    (hpr : (p⁻¹).toReal + 1 = (r₁⁻¹).toReal + s / (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ≥0∞,
      AEMeasurable f volume → AEMeasurable g volume →
      eLorentzNorm (eBilinearRieszPotential s f g) r₁ p volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g 1 volume := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd : 0 < d := hs.trans hsd
  have hsd_lt1 : s / d < 1 := (div_lt_one hd).mpr hsd
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  set P : ℝ := p.toReal
  have hP1 : 1 < P :=
    ENNReal.toReal_one ▸ (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp1
  have hP0 : 0 < P := zero_lt_one.trans hP1
  have hpinv : (p⁻¹).toReal = 1 / P := by rw [ENNReal.toReal_inv, one_div]
  have hrinv_pos : 0 < (r₁⁻¹).toReal := by linarith [one_div_pos.mpr hP0]
  have hr₁0 : r₁ ≠ 0 := fun h ↦ by simp [h] at hrinv_pos
  have hr₁top : r₁ ≠ ∞ := fun h ↦ by simp [h] at hrinv_pos
  by_contra! hbad
  choose fn gn hfn_ae hgn_ae hlt_ae using fun n : ℕ ↦ hbad ((4 : ℝ) ^ n) (by positivity)
  let fn0 : ℕ → E → ℝ≥0∞ := fun n ↦ (hfn_ae n).mk (fn n)
  let gn0 : ℕ → E → ℝ≥0∞ := fun n ↦ (hgn_ae n).mk (gn n)
  have hfn0 : ∀ n, Measurable (fn0 n) := fun n ↦ (hfn_ae n).measurable_mk
  have hgn0 : ∀ n, Measurable (gn0 n) := fun n ↦ (hgn_ae n).measurable_mk
  have hlt0 : ∀ n : ℕ,
      ENNReal.ofReal ((4 : ℝ) ^ n) * eLpNorm (fn0 n) p volume * eLpNorm (gn0 n) 1 volume <
        eLorentzNorm (eBilinearRieszPotential s (fn0 n) (gn0 n)) r₁ p volume := fun n ↦ by
    simpa only [eLpNorm_congr_ae (hfn_ae n).ae_eq_mk, eLpNorm_congr_ae (hgn_ae n).ae_eq_mk,
      eLorentzNorm_congr_ae
        (eBilinearRieszPotential_congr_ae s (hfn_ae n).ae_eq_mk (hgn_ae n).ae_eq_mk)] using
      hlt_ae n
  have hfn_ne0 : ∀ n, eLpNorm (fn0 n) p volume ≠ 0 := fun n h0 ↦ by
    have hae0 : eBilinearRieszPotential s (fn0 n) (gn0 n) =ᵐ[volume] (0 : E → ℝ≥0∞) :=
      (eBilinearRieszPotential_congr_ae s ((eLpNorm_eq_zero_iff hp0).mp h0)
        Filter.EventuallyEq.rfl).trans (ae_of_all _ fun x ↦ by simp [eBilinearRieszPotential_def])
    have h := hlt0 n
    rw [eLorentzNorm_congr_ae hae0, eLorentzNorm_zero] at h
    exact not_lt_zero h
  have hgn_ne0 : ∀ n, eLpNorm (gn0 n) 1 volume ≠ 0 := fun n h0 ↦ by
    have hae0 : eBilinearRieszPotential s (fn0 n) (gn0 n) =ᵐ[volume] (0 : E → ℝ≥0∞) :=
      (eBilinearRieszPotential_congr_ae s Filter.EventuallyEq.rfl
        ((eLpNorm_eq_zero_iff one_ne_zero).mp h0)).trans
        (ae_of_all _ fun x ↦ by simp [eBilinearRieszPotential_def])
    have h := hlt0 n
    rw [eLorentzNorm_congr_ae hae0, eLorentzNorm_zero] at h
    exact not_lt_zero h
  have hfn_top : ∀ n, eLpNorm (fn0 n) p volume ≠ ∞ := fun n htop ↦ by
    have hc : ENNReal.ofReal ((4 : ℝ) ^ n) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have h := hlt0 n
    rw [htop, ENNReal.mul_top hc, ENNReal.top_mul (hgn_ne0 n)] at h
    exact not_top_lt h
  have hgn_top : ∀ n, eLpNorm (gn0 n) 1 volume ≠ ∞ := fun n htop ↦ by
    have hc : ENNReal.ofReal ((4 : ℝ) ^ n) * eLpNorm (fn0 n) p volume ≠ 0 :=
      mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' (hfn_ne0 n)
    have h := hlt0 n
    rw [htop, ENNReal.mul_top hc] at h
    exact not_top_lt h
  let gn' : ℕ → E → ℝ≥0∞ := fun n y ↦ (eLpNorm (gn0 n) 1 volume)⁻¹ * gn0 n y
  have hgn'_meas : ∀ n, Measurable (gn' n) := fun n ↦ measurable_const.mul (hgn0 n)
  have hgn'_int : ∀ n, ∫⁻ y : E, gn' n y = 1 := fun n ↦ by
    rw [lintegral_const_mul _ (hgn0 n)]
    have hl1 : eLpNorm (gn0 n) 1 volume = ∫⁻ y : E, gn0 n y := by
      simpa using eLpNorm_one_eq_lintegral_eNorm (hgn0 n).aestronglyMeasurable
    rw [← hl1, ENNReal.inv_mul_cancel (hgn_ne0 n) (hgn_top n)]
  let G : E → ℝ≥0∞ := fun y ↦ ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) * gn' n y
  have hG_meas : Measurable G := Measurable.tsum fun n ↦ measurable_const.mul (hgn'_meas n)
  have hG_l1 : eLpNorm G 1 volume ≤ 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hG_meas.aestronglyMeasurable]
    simp only [eNorm_eq_self, G]
    have htsum_eq : (∫⁻ x : E, ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) * gn' n x) =
        ∑' n : ℕ, ∫⁻ x : E, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) * gn' n x :=
      lintegral_tsum fun n ↦ (measurable_const.mul (hgn'_meas n)).aemeasurable
    rw [htsum_eq]
    simp_rw [lintegral_const_mul _ (hgn'_meas _), hgn'_int, mul_one,
      ENNReal.tsum_geometric_add_one]
    have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
      ENNReal.sub_eq_of_eq_add (by norm_num) ENNReal.inv_two_add_inv_two.symm
    rw [hsub, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  let T₀ : (E → ℝ≥0∞) → E → ℝ≥0∞ := fun h x ↦ eBilinearRieszPotential s h G x
  let T : (E → ℝ≥0∞) → E → ℝ≥0∞ :=
    fun f x ↦ ⨅ (h : E → ℝ≥0∞) (_ : Measurable h) (_ : f ≤ h), T₀ h x
  have hT₀_mono : ∀ {h₁ h₂ : E → ℝ≥0∞}, h₁ ≤ h₂ → ∀ x : E, T₀ h₁ x ≤ T₀ h₂ x :=
    fun hle x ↦ by
      simp only [T₀, eBilinearRieszPotential_def]
      exact lintegral_mono fun y ↦ mul_le_mul_left (mul_le_mul_right (hle (x - y)) _) _
  have hT_eq : ∀ {h : E → ℝ≥0∞}, Measurable h → T h = T₀ h := fun {h} hh ↦ by
    ext x
    exact le_antisymm (iInf_le_of_le h (iInf_le_of_le hh (iInf_le _ le_rfl)))
      (le_iInf fun h' ↦ le_iInf fun _ ↦ le_iInf fun hle ↦ hT₀_mono hle x)
  have hPhi_meas : ∀ {h : E → ℝ≥0∞}, Measurable h → ∀ x : E,
      Measurable (fun y : E ↦ ‖y‖ₑ ^ (s - d) * h (x - y) * G (x + y)) := fun hh x ↦
    ((measurable_id.eNorm.pow_const _).mul (hh.comp (measurable_const.sub measurable_id))).mul
      (hG_meas.comp (measurable_const.add measurable_id))
  have hmono : Monotone T := fun f₁ f₂ hf x ↦
    le_iInf fun h ↦ le_iInf fun hh ↦ le_iInf fun hle ↦
      iInf_le_of_le h (iInf_le_of_le hh (iInf_le _ (hf.trans hle)))
  have hsum : ∀ (f : ℕ → E → ℝ≥0∞) (x : E), T (fun z ↦ ∑' n, f n z) x ≤ ∑' n, T (f n) x :=
    fun f x ↦ by
      rcases eq_or_ne (∑' n, T (f n) x) ∞ with htop | htop
      · rw [htop]; exact le_top
      have hfn_lt : ∀ n : ℕ, T (f n) x < ∞ := fun n ↦
        (Summable.le_tsum CompleteLattice.summable n (fun _ _ ↦ bot_le)).trans_lt htop.lt_top
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hex : ∀ n : ℕ, ∃ h : E → ℝ≥0∞, Measurable h ∧ f n ≤ h ∧
          T₀ h x < T (f n) x + (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) := fun n ↦ by
        have hδ0 : (ε : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) ≠ 0 :=
          mul_ne_zero (ENNReal.coe_pos.mpr hε).ne' (pow_ne_zero _ (by norm_num))
        have hlt := ENNReal.lt_add_right (hfn_lt n).ne hδ0
        simp only [T, iInf_lt_iff] at hlt
        rcases hlt with ⟨h, hh, hle, hhlt⟩
        exact ⟨h, hh, hle, hhlt⟩
      choose hn hhn_meas hfn_le hhn_lt using hex
      let H : E → ℝ≥0∞ := fun z ↦ ∑' n : ℕ, hn n z
      have hH_meas : Measurable H := Measurable.tsum hhn_meas
      have hH_le : (fun z ↦ ∑' n, f n z) ≤ H := fun z ↦
        Summable.tsum_le_tsum (fun n ↦ hfn_le n z)
          CompleteLattice.summable CompleteLattice.summable
      have hT_le : T (fun z ↦ ∑' n, f n z) x ≤ T₀ H x :=
        iInf_le_of_le H (iInf_le_of_le hH_meas (iInf_le _ hH_le))
      have hT₀_sum : T₀ H x = ∑' n : ℕ, T₀ (hn n) x := by
        dsimp only [T₀]
        simp_rw [eBilinearRieszPotential_def]
        have hcongr : ∀ y : E,
            ‖y‖ₑ ^ (s - d) * H (x - y) * G (x + y) =
              ∑' n : ℕ, ‖y‖ₑ ^ (s - d) * hn n (x - y) * G (x + y) := fun y ↦ by
          dsimp only [H]
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
        exact (lintegral_congr hcongr).trans
          (lintegral_tsum fun n ↦ (hPhi_meas (hhn_meas n) x).aemeasurable)
      refine hT_le.trans (hT₀_sum.trans_le ?_)
      refine (Summable.tsum_le_tsum (fun n ↦ (hhn_lt n).le)
        CompleteLattice.summable CompleteLattice.summable).trans_eq ?_
      rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one]
      have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
        ENNReal.sub_eq_of_eq_add (by norm_num) ENNReal.inv_two_add_inv_two.symm
      rw [hsub, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  have hsmul : ∀ (c : ℝ≥0∞) (f : E → ℝ≥0∞), T (fun z ↦ c * f z) ≤ fun x ↦ c * T f x :=
    fun c f x ↦ by
      dsimp only
      rcases eq_or_ne c 0 with rfl | hc0
      · have hm0 : Measurable (fun _ : E ↦ (0 : ℝ≥0∞)) := measurable_const
        have heq0 : (fun z : E ↦ (0 : ℝ≥0∞) * f z) = fun _ ↦ 0 := funext fun _ ↦ zero_mul _
        rw [heq0, congr_fun (hT_eq hm0) x]
        simp [T₀, eBilinearRieszPotential_def]
      rcases eq_or_ne c ∞ with rfl | hctop
      · rcases eq_or_ne (T f x) 0 with hTf0 | hTf0
        · have hex : ∀ k : ℕ, ∃ h : E → ℝ≥0∞, Measurable h ∧ f ≤ h ∧
              T₀ h x < ((2 : ℝ≥0∞)⁻¹) ^ k := fun k ↦ by
            have hk0 : (0 : ℝ≥0∞) < ((2 : ℝ≥0∞)⁻¹) ^ k :=
              pos_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
            have hlt : T f x < ((2 : ℝ≥0∞)⁻¹) ^ k := hTf0.symm ▸ hk0
            simp only [T, iInf_lt_iff] at hlt
            rcases hlt with ⟨h, hh, hle, hhlt⟩
            exact ⟨h, hh, hle, hhlt⟩
          choose hk hhk_meas hfk_le hhk_lt using hex
          let h_inf : E → ℝ≥0∞ := fun z ↦ ⨅ k : ℕ, hk k z
          have hh_inf : Measurable h_inf := Measurable.iInf hhk_meas
          have hf_inf : f ≤ h_inf := fun z ↦ le_iInf fun k ↦ hfk_le k z
          have hT₀_inf : T₀ h_inf x = 0 := by
            by_contra ha0
            have hle_k : ∀ k : ℕ, T₀ h_inf x ≤ ((2 : ℝ≥0∞)⁻¹) ^ k := fun k ↦
              (hT₀_mono (fun z ↦ iInf_le (fun j ↦ hk j z) k) x).trans (hhk_lt k).le
            have htop_sum : (∑' _ : ℕ, T₀ h_inf x) = ∞ := ENNReal.tsum_const_eq_top_of_ne_zero ha0
            have hle_sum : (∑' _ : ℕ, T₀ h_inf x) ≤ ∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ k :=
              Summable.tsum_le_tsum hle_k CompleteLattice.summable CompleteLattice.summable
            rw [htop_sum, ENNReal.tsum_geometric] at hle_sum
            have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ :=
              ENNReal.sub_eq_of_eq_add (by norm_num) ENNReal.inv_two_add_inv_two.symm
            rw [hsub, inv_inv] at hle_sum
            exact not_top_lt (hle_sum.trans_lt ENNReal.ofNat_lt_top)
          have hT₀_inf' : ∫⁻ y : E, ‖y‖ₑ ^ (s - d) * h_inf (x - y) * G (x + y) = 0 := by
            simpa only [T₀, eBilinearRieszPotential_def] using hT₀_inf
          have hae0 : ∀ᵐ y ∂volume, ‖y‖ₑ ^ (s - d) * h_inf (x - y) * G (x + y) = 0 :=
            (lintegral_eq_zero_iff (hPhi_meas hh_inf x)).mp hT₀_inf'
          let h_top : E → ℝ≥0∞ := fun z ↦ ∞ * h_inf z
          have hh_top : Measurable h_top := measurable_const.mul hh_inf
          have hf_top : (fun z ↦ ∞ * f z) ≤ h_top := fun z ↦ mul_le_mul_right (hf_inf z) ∞
          have hT₀_top : T₀ h_top x = 0 := by
            simp only [T₀, h_top, eBilinearRieszPotential_def]
            refine (lintegral_congr_ae (hae0.mono fun y hy ↦ ?_)).trans lintegral_zero
            rcases mul_eq_zero.mp hy with hab | hg0
            · rcases mul_eq_zero.mp hab with ha0 | hb0
              · rw [ha0, zero_mul, zero_mul]
              · rw [hb0, mul_zero, mul_zero, zero_mul]
            · rw [hg0, mul_zero]
          have hT_le : T (fun z ↦ ∞ * f z) x ≤ T₀ h_top x :=
            iInf_le_of_le h_top (iInf_le_of_le hh_top (iInf_le _ hf_top))
          exact hT_le.trans (hT₀_top.trans_le bot_le)
        · rw [ENNReal.top_mul hTf0]; exact le_top
      · rcases eq_or_ne (T f x) ∞ with hTtop | hTtop
        · rw [hTtop, ENNReal.mul_top hc0]; exact le_top
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        have hη0 : c⁻¹ * (ε : ℝ≥0∞) ≠ 0 :=
          mul_ne_zero (ENNReal.inv_ne_zero.mpr hctop) (ENNReal.coe_pos.mpr hε).ne'
        have hlt := ENNReal.lt_add_right hTtop hη0
        simp only [T, iInf_lt_iff] at hlt
        rcases hlt with ⟨h, hh, hle, hhlt⟩
        have hch_meas : Measurable (fun z ↦ c * h z) := measurable_const.mul hh
        have hch_le : (fun z ↦ c * f z) ≤ fun z ↦ c * h z := fun z ↦ mul_le_mul_right (hle z) c
        have hT₀_smul : T₀ (fun z ↦ c * h z) x = c * T₀ h x := by
          dsimp only [T₀]
          rw [eBilinearRieszPotential_def, eBilinearRieszPotential_def,
            ← lintegral_const_mul c (hPhi_meas hh x)]
          exact lintegral_congr fun y ↦ by ring
        calc T (fun z ↦ c * f z) x ≤ T₀ (fun z ↦ c * h z) x :=
              iInf_le_of_le _ (iInf_le_of_le hch_meas (iInf_le _ hch_le))
          _ = c * T₀ h x := hT₀_smul
          _ ≤ c * (T f x + c⁻¹ * ε) := mul_le_mul_right hhlt.le c
          _ = c * T f x + ε := by
              rw [mul_add, ← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul]
  have hmeas : ∀ A : Set E, MeasurableSet A → volume A < ∞ →
      AEMeasurable (T (A.indicator 1)) volume := fun A hA _ ↦ by
    rw [hT_eq (measurable_one.indicator hA)]
    exact aemeasurable_eBilinearRieszPotential s
      (measurable_one.indicator hA).aemeasurable hG_meas.aemeasurable
  set p₀ : ℝ≥0∞ := 1
  set q₀ : ℝ≥0∞ := ENNReal.ofReal ((2 - s / d)⁻¹)
  set p₁ : ℝ≥0∞ := 2 * p
  have hp₁1 : 1 ≤ p₁ := le_trans hp1.le (by
    calc p = 1 * p := (one_mul p).symm
      _ ≤ 2 * p := mul_le_mul_left (by norm_num) p)
  have hp₁top : p₁ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hptop
  have hp₁0 : p₁ ≠ 0 := (zero_lt_one.trans_le hp₁1).ne'
  have hp₁inv : (p₁⁻¹).toReal = 1 / (2 * P) := by
    rw [ENNReal.toReal_inv, show p₁.toReal = 2 * P by simp [p₁, P], one_div]
  set q₁ : ℝ≥0∞ := ENNReal.ofReal (((p₁⁻¹).toReal + 1 - s / d)⁻¹)
  have hq₀_pos : 0 < (2 - s / d)⁻¹ := inv_pos.mpr (by linarith)
  have hq₀0 : q₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hq₀_pos).ne'
  have hq₀top : q₀ ≠ ∞ := ENNReal.ofReal_ne_top
  have hq₀inv : (q₀⁻¹).toReal = 2 - s / d := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hq₀_pos.le, inv_inv]
  have hq₁_pos : 0 < ((p₁⁻¹).toReal + 1 - s / d)⁻¹ :=
    inv_pos.mpr (by linarith [ENNReal.toReal_nonneg (a := p₁⁻¹)])
  have hq₁0 : q₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hq₁_pos).ne'
  have hq₁top : q₁ ≠ ∞ := ENNReal.ofReal_ne_top
  have hq₁inv : (q₁⁻¹).toReal = (p₁⁻¹).toReal + 1 - s / d := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hq₁_pos.le, inv_inv]
  have hpneq : p₀ ≠ p₁ := by
    refine ne_of_lt (hp1.trans_le ?_)
    calc p = 1 * p := (one_mul p).symm
      _ ≤ 2 * p := mul_le_mul_left (by norm_num) p
  have hqneq : q₀ ≠ q₁ := fun h ↦ by
    have heq := congr_arg (fun z : ℝ≥0∞ ↦ (z⁻¹).toReal) h
    rw [hq₀inv, hq₁inv, hp₁inv] at heq
    have hlt2P : 1 / (2 * P) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  obtain ⟨C₀, hC₀, hweak₀⟩ := exists_eLorentzNorm_eBilinearRieszPotential_one_right_top_le
    (E := E) hs hsd (p := p₀) (r₁ := q₀) le_rfl ENNReal.one_ne_top
    (by rw [inv_one, ENNReal.toReal_one, hq₀inv]; ring)
  obtain ⟨C₁, hC₁, hweak₁⟩ := exists_eLorentzNorm_eBilinearRieszPotential_one_right_top_le
    (E := E) hs hsd (p := p₁) (r₁ := q₁) hp₁1 hp₁top (by rw [hq₁inv]; ring)
  have hT₀_rwt : HasRestrictedWeakType T volume volume p₀ q₀ (ENNReal.ofReal C₀) := by
    rw [hasRestrictedWeakType_iff_eLorentzNorm_le hq₀0 hq₀top]
    intro A hA _
    rw [hT_eq (measurable_one.indicator hA)]
    refine (hweak₀ _ _ (measurable_one.indicator hA).aemeasurable hG_meas.aemeasurable).trans ?_
    have hind : eLpNorm (A.indicator (1 : E → ℝ≥0∞)) p₀ volume ≤ volume A ^ (1 / p₀.toReal) := by
      simpa [Pi.one_def] using eLpNorm_indicator_const_le (c := (1 : ℝ≥0∞)) p₀ hA.nullMeasurableSet
    exact (mul_le_mul' (mul_le_mul_right hind _) hG_l1).trans_eq (mul_one _)
  have hT₁_rwt : HasRestrictedWeakType T volume volume p₁ q₁ (ENNReal.ofReal C₁) := by
    rw [hasRestrictedWeakType_iff_eLorentzNorm_le hq₁0 hq₁top]
    intro A hA _
    rw [hT_eq (measurable_one.indicator hA)]
    refine (hweak₁ _ _ (measurable_one.indicator hA).aemeasurable hG_meas.aemeasurable).trans ?_
    have hind : eLpNorm (A.indicator (1 : E → ℝ≥0∞)) p₁ volume ≤ volume A ^ (1 / p₁.toReal) := by
      simpa [Pi.one_def] using eLpNorm_indicator_const_le (c := (1 : ℝ≥0∞)) p₁ hA.nullMeasurableSet
    exact (mul_le_mul' (mul_le_mul_right hind _) hG_l1).trans_eq (mul_one _)
  set θ : ℝ := 2 * (P - 1) / (2 * P - 1)
  have hθ : θ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hp_real : (p⁻¹).toReal = (1 - θ) * (p₀⁻¹).toReal + θ * (p₁⁻¹).toReal := by
    rw [hpinv, show (p₀⁻¹).toReal = 1 by simp [p₀], hp₁inv]
    have h2P1 : 2 * P - 1 ≠ 0 := by linarith
    have h2P : 2 * P ≠ 0 := by positivity
    apply mul_left_cancel₀ (mul_ne_zero h2P h2P1)
    dsimp only [θ]
    field_simp [hP0.ne', h2P1]
    ring
  have hq_real : (r₁⁻¹).toReal = (1 - θ) * (q₀⁻¹).toReal + θ * (q₁⁻¹).toReal := by
    have hr_eq : (r₁⁻¹).toReal = (p⁻¹).toReal + (1 - s / d) := by linarith [hpr]
    rw [hr_eq, hp_real, hq₀inv, hq₁inv, show (p₀⁻¹).toReal = 1 by simp [p₀]]; ring
  have hp_eq : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹ := by
    have hsub0 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2.le
    have h10 : 0 ≤ (1 - θ) * (p₀⁻¹).toReal := mul_nonneg hsub0 ENNReal.toReal_nonneg
    have h20 : 0 ≤ θ * (p₁⁻¹).toReal := mul_nonneg hθ.1.le ENNReal.toReal_nonneg
    conv_rhs =>
      rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr one_ne_zero),
        ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hp₁0),
        ← ENNReal.ofReal_mul hsub0, ← ENNReal.ofReal_mul hθ.1.le, ← ENNReal.ofReal_add h10 h20,
        ← hp_real, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hp0)]
  have hq_eq : r₁⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹ := by
    have hsub0 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2.le
    have h10 : 0 ≤ (1 - θ) * (q₀⁻¹).toReal := mul_nonneg hsub0 ENNReal.toReal_nonneg
    have h20 : 0 ≤ θ * (q₁⁻¹).toReal := mul_nonneg hθ.1.le ENNReal.toReal_nonneg
    conv_rhs =>
      rw [← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hq₀0),
        ← ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hq₁0),
        ← ENNReal.ofReal_mul hsub0, ← ENNReal.ofReal_mul hθ.1.le, ← ENNReal.ofReal_add h10 h20,
        ← hq_real, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hr₁0)]
  obtain ⟨C_T, hCT_top, hCT_bound⟩ := exists_eLorentzNorm_le_of_hasRestrictedWeakType
    one_ne_zero hp₁0 hpneq hq₀0 hq₁0 hqneq ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    hθ hp0 hp_eq hq_eq hmono hsmul hsum hmeas hT₀_rwt hT₁_rwt
  have hpow_le : ∀ n : ℕ, (2 : ℝ) ^ n ≤ 2 * C_T.toReal := fun n ↦ by
    set c_n : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) * (eLpNorm (gn0 n) 1 volume)⁻¹
    have hcn0 : c_n ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num))
      (ENNReal.inv_ne_zero.mpr (hgn_top n))
    have hcntop : c_n ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num))
      (ENNReal.inv_ne_top.mpr (hgn_ne0 n))
    have hpt_G : ∀ x : E,
        c_n * eBilinearRieszPotential s (fn0 n) (gn0 n) x ≤
          eBilinearRieszPotential s (fn0 n) G x := fun x ↦ by
      rw [eBilinearRieszPotential_def, eBilinearRieszPotential_def,
        ← lintegral_const_mul' _ _ hcntop]
      refine lintegral_mono fun y ↦ ?_
      have hyG : c_n * gn0 n (x + y) ≤ G (x + y) := by
        dsimp only [c_n, G, gn']
        rw [mul_assoc]
        exact Summable.le_tsum
          (f := fun k ↦ ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) * ((eLpNorm (gn0 k) 1 volume)⁻¹ * gn0 k (x + y)))
          CompleteLattice.summable n (fun _ _ ↦ zero_le)
      calc c_n * (‖y‖ₑ ^ (s - d) * fn0 n (x - y) * gn0 n (x + y))
          = ‖y‖ₑ ^ (s - d) * fn0 n (x - y) * (c_n * gn0 n (x + y)) := by ring
        _ ≤ ‖y‖ₑ ^ (s - d) * fn0 n (x - y) * G (x + y) := mul_le_mul_right hyG _
    have hlor_G : c_n * eLorentzNorm (eBilinearRieszPotential s (fn0 n) (gn0 n)) r₁ p volume ≤
        C_T * eLpNorm (fn0 n) p volume := by
      refine (eLorentzNorm_const_mul_ennreal c_n _ r₁ p volume).symm.trans_le ?_
      refine (eLorentzNorm_le_of_enorm_le (fun x ↦ by simpa using hpt_G x) r₁ p volume).trans ?_
      change eLorentzNorm (T₀ (fn0 n)) r₁ p volume ≤ C_T * eLpNorm (fn0 n) p volume
      rw [← hT_eq (hfn0 n), ← eLorentzNorm_same_eq_eLpNorm (hfn0 n).aestronglyMeasurable p]
      exact hCT_bound (fn0 n) (hfn0 n).aemeasurable
    have hmul_lt : c_n * (ENNReal.ofReal ((4 : ℝ) ^ n) * eLpNorm (fn0 n) p volume *
        eLpNorm (gn0 n) 1 volume) <
        c_n * eLorentzNorm (eBilinearRieszPotential s (fn0 n) (gn0 n)) r₁ p volume := by
      rw [mul_comm c_n, mul_comm c_n (eLorentzNorm _ _ _ _)]
      exact ENNReal.mul_lt_mul_left hcn0 hcntop (hlt0 n)
    have hlhs_eq : c_n * (ENNReal.ofReal ((4 : ℝ) ^ n) * eLpNorm (fn0 n) p volume *
        eLpNorm (gn0 n) 1 volume) =
        ENNReal.ofReal (2⁻¹ * (2 : ℝ) ^ n) * eLpNorm (fn0 n) p volume := by
      dsimp only [c_n]
      have hcancel : (eLpNorm (gn0 n) 1 volume)⁻¹ * eLpNorm (gn0 n) 1 volume = 1 :=
        ENNReal.inv_mul_cancel (hgn_ne0 n) (hgn_top n)
      have h1 : ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) * (eLpNorm (gn0 n) 1 volume)⁻¹ *
          (ENNReal.ofReal ((4 : ℝ) ^ n) * eLpNorm (fn0 n) p volume * eLpNorm (gn0 n) 1 volume) =
          (((2 : ℝ≥0∞)⁻¹) ^ (n + 1) * ENNReal.ofReal ((4 : ℝ) ^ n)) *
            ((eLpNorm (gn0 n) 1 volume)⁻¹ * eLpNorm (gn0 n) 1 volume) *
            eLpNorm (fn0 n) p volume := by ring
      rw [h1, hcancel, mul_one]
      congr 1
      have h2inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹ : ℝ) := by
        rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      rw [h2inv, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hcancel2 : (2⁻¹ : ℝ) ^ n * (2 : ℝ) ^ n = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
      rw [pow_succ', show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
      calc 2⁻¹ * (2⁻¹ : ℝ) ^ n * ((2 : ℝ) ^ n * (2 : ℝ) ^ n)
          = 2⁻¹ * ((2⁻¹ : ℝ) ^ n * (2 : ℝ) ^ n) * (2 : ℝ) ^ n := by ring
        _ = 2⁻¹ * (2 : ℝ) ^ n := by rw [hcancel2, mul_one]
    rw [hlhs_eq] at hmul_lt
    have hlt_CT : ENNReal.ofReal (2⁻¹ * (2 : ℝ) ^ n) < C_T := by
      by_contra! hge
      exact (hmul_lt.trans_le hlor_G).not_ge (mul_le_mul_left hge _)
    have hle_real : 2⁻¹ * (2 : ℝ) ^ n ≤ C_T.toReal := by
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hCT_top]
      exact hlt_CT.le
    linarith
  set N : ℕ := ⌊2 * C_T.toReal⌋₊ + 1
  have hgt1 : 2 * C_T.toReal < (N : ℝ) := by dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
  have hgt2 : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
  linarith [hpow_le N]

/-- **Kenig–Stein Lemma 5.1(1), extended `L^p × L^1` version:**
for `0 < s < dim E`, `1 < p < ∞`, `1 / p + 1 = 1 / r_1 + s / dim E`, and `p ≤ α_1`, there exists
`C > 0` such that `‖ℐ_s^+(f, g)‖_{L^{r_1, α_1}} ≤ ofReal C * ‖f‖_{L^p} * ‖g‖_{L^1}`. -/
theorem exists_eLorentzNorm_eBilinearRieszPotential_one_right_le {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r₁ α₁ : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞)
    (hpr : (p⁻¹).toReal + 1 = (r₁⁻¹).toReal + s / (Module.finrank ℝ E : ℝ))
    (hpα₁ : p ≤ α₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ≥0∞,
      AEMeasurable f volume → AEMeasurable g volume →
      eLorentzNorm (eBilinearRieszPotential s f g) r₁ α₁ volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g 1 volume := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd : 0 < d := hs.trans hsd
  have hsd_lt1 : s / d < 1 := (div_lt_one hd).mpr hsd
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hrinv_pos : 0 < (r₁⁻¹).toReal := by
    have : 0 ≤ (p⁻¹).toReal := ENNReal.toReal_nonneg
    linarith
  have hr₁0 : r₁ ≠ 0 := fun h ↦ by simp [h] at hrinv_pos
  have hr₁top : r₁ ≠ ∞ := fun h ↦ by simp [h] at hrinv_pos
  have hr₁_pos : 0 < r₁.toReal := ENNReal.toReal_pos hr₁0 hr₁top
  obtain ⟨C, hC, hsame⟩ := exists_eLorentzNorm_eBilinearRieszPotential_same_le (E := E) hs hsd
    hp1 hptop hpr
  set K : ℝ := (p.toReal / r₁.toReal) ^ ((p⁻¹).toReal - (α₁⁻¹).toReal)
  have hK : 0 < K := Real.rpow_pos_of_pos (div_pos hp_pos hr₁_pos) _
  refine ⟨K * C, mul_pos hK hC, fun f g hf hg ↦ ?_⟩
  refine ((eLorentzNorm_le_of_exponent_le _ hr₁0 hr₁top hp0 hpα₁ volume).trans
    (mul_le_mul_right (hsame f g hf hg) _)).trans_eq ?_
  rw [ENNReal.ofReal_mul hK.le]; ring

/-- **Kenig–Stein Lemma 5.1(1), extended `L^1 × L^q` version:**
for `0 < s < dim E`, `1 < q < ∞`, `1 + 1 / q = 1 / r_1 + s / dim E`, and `q ≤ α_1`, there exists
`C > 0` such that `‖ℐ_s^+(f, g)‖_{L^{r_1, α_1}} ≤ ofReal C * ‖f‖_{L^1} * ‖g‖_{L^q}`. -/
theorem exists_eLorentzNorm_eBilinearRieszPotential_one_left_le {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {q r₁ α₁ : ℝ≥0∞} (hq1 : 1 < q) (hqtop : q ≠ ∞)
    (hqr : 1 + (q⁻¹).toReal = (r₁⁻¹).toReal + s / (Module.finrank ℝ E : ℝ))
    (hqα₁ : q ≤ α₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ≥0∞,
      AEMeasurable f volume → AEMeasurable g volume →
      eLorentzNorm (eBilinearRieszPotential s f g) r₁ α₁ volume ≤
        ENNReal.ofReal C * eLpNorm f 1 volume * eLpNorm g q volume := by
  obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_eBilinearRieszPotential_one_right_le (E := E)
    hs hsd hq1 hqtop (by linarith) hqα₁
  refine ⟨C, hC, fun f g hf hg ↦ ?_⟩
  rw [show eBilinearRieszPotential s f g = eBilinearRieszPotential s g f from
    funext (eBilinearRieszPotential_swap s f g)]
  exact (hbound g f hg hf).trans_eq (mul_right_comm _ _ _)

/-- **Kenig–Stein Lemma 5.1(1), `L^p × L^1 → L^{r_1, α_1}`:**
for `0 < s < dim E`, `1 < p < ∞`, `1 / p + 1 = 1 / r_1 + s / dim E`, and `p ≤ α_1`, there exists
`C > 0` such that `‖ℐ_s(f, g)‖_{L^{r_1, α_1}} ≤ ofReal C * ‖f‖_{L^p} * ‖g‖_{L^1}`. -/
theorem exists_eLorentzNorm_bilinearRieszPotential_one_right_le {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r₁ α₁ : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞)
    (hpr : (p⁻¹).toReal + 1 = (r₁⁻¹).toReal + s / (Module.finrank ℝ E : ℝ))
    (hpα₁ : p ≤ α₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLorentzNorm (bilinearRieszPotential s f g) r₁ α₁ volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g 1 volume := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.cast_pos.mp (hs.trans hsd))
  obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_eBilinearRieszPotential_one_right_le (E := E)
    hs hsd hp1 hptop hpr hpα₁
  refine ⟨C, hC, fun f g hf hg ↦ ?_⟩
  refine (eLorentzNorm_le_of_enorm_le
    (enorm_bilinearRieszPotential_le_eBilinearRieszPotential s f g) r₁ α₁ volume).trans ?_
  exact (hbound _ _ hf.eNorm hg.eNorm).trans_eq (by rw [eLpNorm_eNorm f hf, eLpNorm_eNorm g hg])

/-- **Kenig–Stein Lemma 5.1(1), `L^1 × L^q → L^{r_1, α_1}`:**
for `0 < s < dim E`, `1 < q < ∞`, `1 + 1 / q = 1 / r_1 + s / dim E`, and `q ≤ α_1`, there exists
`C > 0` such that `‖ℐ_s(f, g)‖_{L^{r_1, α_1}} ≤ ofReal C * ‖f‖_{L^1} * ‖g‖_{L^q}`. -/
theorem exists_eLorentzNorm_bilinearRieszPotential_one_left_le {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {q r₁ α₁ : ℝ≥0∞} (hq1 : 1 < q) (hqtop : q ≠ ∞)
    (hqr : 1 + (q⁻¹).toReal = (r₁⁻¹).toReal + s / (Module.finrank ℝ E : ℝ))
    (hqα₁ : q ≤ α₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLorentzNorm (bilinearRieszPotential s f g) r₁ α₁ volume ≤
        ENNReal.ofReal C * eLpNorm f 1 volume * eLpNorm g q volume := by
  obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_bilinearRieszPotential_one_right_le (E := E)
    hs hsd hq1 hqtop (by linarith) hqα₁
  refine ⟨C, hC, fun f g hf hg ↦ ?_⟩
  rw [show bilinearRieszPotential s f g = bilinearRieszPotential s g f from
    funext (bilinearRieszPotential_swap s f g)]
  exact (hbound g f hg hf).trans_eq (mul_right_comm _ _ _)

/-- **Lorentz membership for Kenig–Stein Lemma 5.1(1), `L^p × L^1`:**
`f ∈ L^p(E)` and `g ∈ L^1(E)` imply `ℐ_s(f, g) ∈ L^{r_1, α_1}(E)`. -/
theorem memLorentz_bilinearRieszPotential_one_right {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r₁ α₁ : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞)
    (hpr : (p⁻¹).toReal + 1 = (r₁⁻¹).toReal + s / (Module.finrank ℝ E : ℝ))
    (hpα₁ : p ≤ α₁) {f g : E → ℝ} (hf : MemLp f p volume) (hg : MemLp g 1 volume) :
    MemLorentz (bilinearRieszPotential s f g) r₁ α₁ volume := by
  obtain ⟨C, _, hbound⟩ := exists_eLorentzNorm_bilinearRieszPotential_one_right_le (E := E)
    hs hsd hp1 hptop hpr hpα₁
  refine memLorentz_iff.mpr ⟨aestronglyMeasurable_bilinearRieszPotential s
    hf.aestronglyMeasurable hg.aestronglyMeasurable,
    (hbound f g hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt ?_⟩
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_iff.mp hf))
    (memLp_iff.mp hg)

/-- **Lorentz membership for Kenig–Stein Lemma 5.1(1), `L^1 × L^q`:**
`f ∈ L^1(E)` and `g ∈ L^q(E)` imply `ℐ_s(f, g) ∈ L^{r_1, α_1}(E)`. -/
theorem memLorentz_bilinearRieszPotential_one_left {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {q r₁ α₁ : ℝ≥0∞} (hq1 : 1 < q) (hqtop : q ≠ ∞)
    (hqr : 1 + (q⁻¹).toReal = (r₁⁻¹).toReal + s / (Module.finrank ℝ E : ℝ))
    (hqα₁ : q ≤ α₁) {f g : E → ℝ} (hf : MemLp f 1 volume) (hg : MemLp g q volume) :
    MemLorentz (bilinearRieszPotential s f g) r₁ α₁ volume := by
  rw [show bilinearRieszPotential s f g = bilinearRieszPotential s g f from
    funext (bilinearRieszPotential_swap s f g)]
  exact memLorentz_bilinearRieszPotential_one_right hs hsd hq1 hqtop (by linarith) hqα₁ hg hf

/-! ### Section 5.1, Remark 5.2: Transfer to Bilinear Bessel Potentials -/

/-- **Remark 5.2 (`L^1 × L^1 → L^{r_{**}, ∞}`, extended version):** for `0 < s < dim E` and
`r_{**} = ofReal (dim E / (2 * dim E - s))`, `𝒥_s^+` maps `L^1(E) × L^1(E) → L^{r_{**}, ∞}(E)`. -/
theorem exists_eLorentzNorm_eBilinearBesselPotential_one_one_top_le {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ≥0∞,
      AEMeasurable f volume → AEMeasurable g volume →
      eLorentzNorm (eBilinearBesselPotential s f g)
          (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / (2 * (Module.finrank ℝ E : ℝ) - s)))
          ∞ volume ≤
        ENNReal.ofReal C * eLpNorm f 1 volume * eLpNorm g 1 volume := by
  obtain ⟨C₀, hC₀, hdom⟩ :=
    exists_eBilinearBesselPotential_le_const_mul_eBilinearRieszPotential (E := E) hs hsd
  obtain ⟨C₁, hC₁, hriesz⟩ :=
    exists_eLorentzNorm_eBilinearRieszPotential_one_one_top_le (E := E) hs hsd
  have hC₀_real : 0 < (C₀ : ℝ) := by exact_mod_cast hC₀
  refine ⟨(C₀ : ℝ) * C₁, mul_pos hC₀_real hC₁, fun f g hf hg ↦ ?_⟩
  refine ((eLorentzNorm_le_const_mul_of_enorm_le (fun x ↦ by simpa using hdom f g x) _ ∞
    volume).trans (mul_le_mul_right (hriesz f g hf hg) _)).trans_eq ?_
  rw [ENNReal.ofReal_mul hC₀_real.le, ENNReal.ofReal_coe_nnreal]; ring

/-- **Remark 5.2 (`L^1 × L^1 → L^{r_{**}, ∞}`):** for
`0 < s < dim E` and `r_{**} = ofReal (dim E / (2 * dim E - s))`, there exists `C > 0` such that
`‖𝒥_s(f, g)‖_{L^{r_{**}, ∞}} ≤ ofReal C * ‖f‖_{L^1} * ‖g‖_{L^1}`. -/
theorem exists_eLorentzNorm_bilinearBesselPotential_one_one_top_le {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLorentzNorm (bilinearBesselPotential s f g)
          (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / (2 * (Module.finrank ℝ E : ℝ) - s)))
          ∞ volume ≤
        ENNReal.ofReal C * eLpNorm f 1 volume * eLpNorm g 1 volume := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_eLorentzNorm_eBilinearBesselPotential_one_one_top_le (E := E) hs hsd
  refine ⟨C, hC, fun f g hf hg ↦ ?_⟩
  refine (eLorentzNorm_le_of_enorm_le
    (enorm_bilinearBesselPotential_le_eBilinearBesselPotential hs f g) _ ∞ volume).trans ?_
  exact (hbound _ _ hf.eNorm hg.eNorm).trans_eq (by rw [eLpNorm_eNorm f hf, eLpNorm_eNorm g hg])

/-- **Lorentz membership for Remark 5.2 (`L^1 × L^1 → L^{r_{**}, ∞}`):** `f, g ∈ L^1(E)` implies
`𝒥_s(f, g) ∈ L^{dim E / (2 * dim E - s), ∞}(E)`. -/
theorem memLorentz_bilinearBesselPotential_one_one_top {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {f g : E → ℝ}
    (hf : MemLp f 1 volume) (hg : MemLp g 1 volume) :
    MemLorentz (bilinearBesselPotential s f g)
      (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) / (2 * (Module.finrank ℝ E : ℝ) - s)))
      ∞ volume := by
  obtain ⟨C, _, hbound⟩ :=
    exists_eLorentzNorm_bilinearBesselPotential_one_one_top_le (E := E) hs hsd
  refine memLorentz_iff.mpr ⟨aestronglyMeasurable_bilinearBesselPotential hs
    hf.aestronglyMeasurable hg.aestronglyMeasurable,
    (hbound f g hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt ?_⟩
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_iff.mp hf))
    (memLp_iff.mp hg)

/-- **Remark 5.2 (`L^p × L^1 → L^{r_1, α_1}`, extended version):** for `0 < s < dim E`,
`1 < p < ∞`, `1 / p + 1 = 1 / r_1 + s / dim E`, and `p ≤ α_1`, there exists `C > 0` such that
`‖𝒥_s^+(f, g)‖_{L^{r_1, α_1}} ≤ ofReal C * ‖f‖_{L^p} * ‖g‖_{L^1}`. -/
theorem exists_eLorentzNorm_eBilinearBesselPotential_one_right_le {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r₁ α₁ : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞)
    (hpr : (p⁻¹).toReal + 1 = (r₁⁻¹).toReal + s / (Module.finrank ℝ E : ℝ))
    (hpα₁ : p ≤ α₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ≥0∞,
      AEMeasurable f volume → AEMeasurable g volume →
      eLorentzNorm (eBilinearBesselPotential s f g) r₁ α₁ volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g 1 volume := by
  obtain ⟨C₀, hC₀, hdom⟩ :=
    exists_eBilinearBesselPotential_le_const_mul_eBilinearRieszPotential (E := E) hs hsd
  obtain ⟨C₁, hC₁, hriesz⟩ :=
    exists_eLorentzNorm_eBilinearRieszPotential_one_right_le (E := E) hs hsd hp1 hptop hpr hpα₁
  have hC₀_real : 0 < (C₀ : ℝ) := by exact_mod_cast hC₀
  refine ⟨(C₀ : ℝ) * C₁, mul_pos hC₀_real hC₁, fun f g hf hg ↦ ?_⟩
  refine ((eLorentzNorm_le_const_mul_of_enorm_le (fun x ↦ by simpa using hdom f g x) r₁ α₁
    volume).trans (mul_le_mul_right (hriesz f g hf hg) _)).trans_eq ?_
  rw [ENNReal.ofReal_mul hC₀_real.le, ENNReal.ofReal_coe_nnreal]; ring

/-- **Remark 5.2 (`L^1 × L^q → L^{r_1, α_1}`, extended version):** for `0 < s < dim E`,
`1 < q < ∞`, `1 + 1 / q = 1 / r_1 + s / dim E`, and `q ≤ α_1`, there exists `C > 0` such that
`‖𝒥_s^+(f, g)‖_{L^{r_1, α_1}} ≤ ofReal C * ‖f‖_{L^1} * ‖g‖_{L^q}`. -/
theorem exists_eLorentzNorm_eBilinearBesselPotential_one_left_le {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {q r₁ α₁ : ℝ≥0∞} (hq1 : 1 < q) (hqtop : q ≠ ∞)
    (hqr : 1 + (q⁻¹).toReal = (r₁⁻¹).toReal + s / (Module.finrank ℝ E : ℝ))
    (hqα₁ : q ≤ α₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ≥0∞,
      AEMeasurable f volume → AEMeasurable g volume →
      eLorentzNorm (eBilinearBesselPotential s f g) r₁ α₁ volume ≤
        ENNReal.ofReal C * eLpNorm f 1 volume * eLpNorm g q volume := by
  obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_eBilinearBesselPotential_one_right_le (E := E)
    hs hsd hq1 hqtop (by linarith) hqα₁
  refine ⟨C, hC, fun f g hf hg ↦ ?_⟩
  rw [show eBilinearBesselPotential s f g = eBilinearBesselPotential s g f from
    funext (eBilinearBesselPotential_swap s f g)]
  exact (hbound g f hg hf).trans_eq (mul_right_comm _ _ _)

/-- **Remark 5.2 (`L^p × L^1 → L^{r_1, α_1}`):** for
`0 < s < dim E`, `1 < p < ∞`, `1 / p + 1 = 1 / r_1 + s / dim E`, and `p ≤ α_1`, there exists
`C > 0` such that `‖𝒥_s(f, g)‖_{L^{r_1, α_1}} ≤ ofReal C * ‖f‖_{L^p} * ‖g‖_{L^1}`. -/
theorem exists_eLorentzNorm_bilinearBesselPotential_one_right_le {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r₁ α₁ : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞)
    (hpr : (p⁻¹).toReal + 1 = (r₁⁻¹).toReal + s / (Module.finrank ℝ E : ℝ))
    (hpα₁ : p ≤ α₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLorentzNorm (bilinearBesselPotential s f g) r₁ α₁ volume ≤
        ENNReal.ofReal C * eLpNorm f p volume * eLpNorm g 1 volume := by
  obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_eBilinearBesselPotential_one_right_le (E := E)
    hs hsd hp1 hptop hpr hpα₁
  refine ⟨C, hC, fun f g hf hg ↦ ?_⟩
  refine (eLorentzNorm_le_of_enorm_le
    (enorm_bilinearBesselPotential_le_eBilinearBesselPotential hs f g) r₁ α₁ volume).trans ?_
  exact (hbound _ _ hf.eNorm hg.eNorm).trans_eq (by rw [eLpNorm_eNorm f hf, eLpNorm_eNorm g hg])

/-- **Remark 5.2 (`L^1 × L^q → L^{r_1, α_1}`):** for
`0 < s < dim E`, `1 < q < ∞`, `1 + 1 / q = 1 / r_1 + s / dim E`, and `q ≤ α_1`, there exists
`C > 0` such that `‖𝒥_s(f, g)‖_{L^{r_1, α_1}} ≤ ofReal C * ‖f‖_{L^1} * ‖g‖_{L^q}`. -/
theorem exists_eLorentzNorm_bilinearBesselPotential_one_left_le {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {q r₁ α₁ : ℝ≥0∞} (hq1 : 1 < q) (hqtop : q ≠ ∞)
    (hqr : 1 + (q⁻¹).toReal = (r₁⁻¹).toReal + s / (Module.finrank ℝ E : ℝ))
    (hqα₁ : q ≤ α₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ f g : E → ℝ,
      AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      eLorentzNorm (bilinearBesselPotential s f g) r₁ α₁ volume ≤
        ENNReal.ofReal C * eLpNorm f 1 volume * eLpNorm g q volume := by
  obtain ⟨C, hC, hbound⟩ := exists_eLorentzNorm_bilinearBesselPotential_one_right_le (E := E)
    hs hsd hq1 hqtop (by linarith) hqα₁
  refine ⟨C, hC, fun f g hf hg ↦ ?_⟩
  rw [show bilinearBesselPotential s f g = bilinearBesselPotential s g f from
    funext (bilinearBesselPotential_swap s f g)]
  exact (hbound g f hg hf).trans_eq (mul_right_comm _ _ _)

/-- **Lorentz membership for Remark 5.2 (`L^p × L^1 → L^{r_1, α_1}`):** `f ∈ L^p(E)` and
`g ∈ L^1(E)` imply `𝒥_s(f, g) ∈ L^{r_1, α_1}(E)`. -/
theorem memLorentz_bilinearBesselPotential_one_right {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {p r₁ α₁ : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞)
    (hpr : (p⁻¹).toReal + 1 = (r₁⁻¹).toReal + s / (Module.finrank ℝ E : ℝ))
    (hpα₁ : p ≤ α₁) {f g : E → ℝ} (hf : MemLp f p volume) (hg : MemLp g 1 volume) :
    MemLorentz (bilinearBesselPotential s f g) r₁ α₁ volume := by
  obtain ⟨C, _, hbound⟩ := exists_eLorentzNorm_bilinearBesselPotential_one_right_le (E := E)
    hs hsd hp1 hptop hpr hpα₁
  refine memLorentz_iff.mpr ⟨aestronglyMeasurable_bilinearBesselPotential hs
    hf.aestronglyMeasurable hg.aestronglyMeasurable,
    (hbound f g hf.aestronglyMeasurable hg.aestronglyMeasurable).trans_lt ?_⟩
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (memLp_iff.mp hf))
    (memLp_iff.mp hg)

/-- **Lorentz membership for Remark 5.2 (`L^1 × L^q → L^{r_1, α_1}`):** `f ∈ L^1(E)` and
`g ∈ L^q(E)` imply `𝒥_s(f, g) ∈ L^{r_1, α_1}(E)`. -/
theorem memLorentz_bilinearBesselPotential_one_left {s : ℝ} (hs : 0 < s)
    (hsd : s < (Module.finrank ℝ E : ℝ)) {q r₁ α₁ : ℝ≥0∞} (hq1 : 1 < q) (hqtop : q ≠ ∞)
    (hqr : 1 + (q⁻¹).toReal = (r₁⁻¹).toReal + s / (Module.finrank ℝ E : ℝ))
    (hqα₁ : q ≤ α₁) {f g : E → ℝ} (hf : MemLp f 1 volume) (hg : MemLp g q volume) :
    MemLorentz (bilinearBesselPotential s f g) r₁ α₁ volume := by
  rw [show bilinearBesselPotential s f g = bilinearBesselPotential s g f from
    funext (bilinearBesselPotential_swap s f g)]
  exact memLorentz_bilinearBesselPotential_one_right hs hsd hq1 hqtop (by linarith) hqα₁ hg hf

end RieszEndpoint

end Papers.arxiv_2603_15962
