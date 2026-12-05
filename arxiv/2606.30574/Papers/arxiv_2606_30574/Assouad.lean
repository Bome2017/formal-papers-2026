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

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Assouad Lower Bound and Tensorization of Hellinger Affinity

Formalization of Lemma 6 (`\label{lem:assouad-map-hellinger}`) from Balakrishnan
(`arXiv:2606.30574v1`), together with Le Cam's two-point testing inequality and tensorization
of Hellinger affinity under `iidSampleMeasure`.

## Main declarations
* `Papers.«arxiv-2606.30574».leCam_compl_add_le`:
  `ENNReal.ofReal (1 - √(1 - ρ₀ ^ 2)) ≤ P sᶜ + Q s` from `ρ₀ ≤ hellingerAffinity P Q`.
* `Papers.«arxiv-2606.30574».assouad_map_hellinger`: Assouad minimax lower bound for transport map
  estimation over a hypercube family (`\label{lem:assouad-map-hellinger}`).
* `Papers.«arxiv-2606.30574».hellingerAffinity_iidSampleMeasure`: tensorization of Hellinger
  affinity under `iidSampleMeasure`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_30574

section AssouadLowerBound

private lemma ennreal_add_rpow_two_le (a b : ℝ≥0∞) :
    (a + b) ^ (2 : ℝ) ≤ 2 * a ^ (2 : ℝ) + 2 * b ^ (2 : ℝ) := by
  by_cases ha : a = ⊤; · subst ha; simp
  by_cases hb : b = ⊤; · subst hb; simp
  lift a to ℝ≥0 using ha; lift b to ℝ≥0 using hb; simp only [ENNReal.rpow_two]
  norm_cast; rw [← NNReal.coe_le_coe]; push_cast; nlinarith [sq_nonneg ((a : ℝ) - b)]

/-- Le Cam two-point lower bound `1 - √(1 - ρ₀ ^ 2) ≤ P sᶜ + Q s` from a Hellinger affinity
lower bound `ρ₀ ≤ hellingerAffinity P Q`. -/
theorem leCam_compl_add_le {α : Type*} [MeasurableSpace α] (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {s : Set α} (hs : MeasurableSet s)
    {ρ₀ : ℝ} (hρ₀_nonneg : 0 ≤ ρ₀) (hρ : ρ₀ ≤ hellingerAffinity P Q) :
    ENNReal.ofReal (1 - √(1 - ρ₀ ^ 2)) ≤ P sᶜ + Q s := by
  have htv : P s ≤ Q s + etvDist P Q / 2 := (etvDist_le_two_mul_iff (μ := P) (ν := Q)
    (by simp)).mp (by rw [ENNReal.mul_div_cancel (by norm_num) (by simp)]) s hs
  have hdiv : etvDist P Q / 2 ≠ ∞ := ENNReal.div_ne_top (etvDist_ne_top P Q) (by norm_num)
  have htv_real : P.real s ≤ Q.real s + tvStat P Q := by
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top Q s, hdiv⟩) htv
    rw [ENNReal.toReal_add (measure_ne_top Q s) hdiv, ENNReal.toReal_div, ENNReal.toReal_ofNat]
      at hr
    simpa [tvStat_def, tvDist, measureReal_def] using hr
  have htv_le : tvStat P Q ≤ √(1 - ρ₀ ^ 2) :=
    (tvStat_le_sqrt_one_sub_sq_hellingerAffinity P Q).trans
      (Real.sqrt_le_sqrt (by linarith [pow_le_pow_left₀ hρ₀_nonneg hρ 2]))
  have hcompl : 1 - P.real s = P.real sᶜ := (probReal_compl_eq_one_sub (μ := P) hs).symm
  calc ENNReal.ofReal (1 - √(1 - ρ₀ ^ 2)) ≤ ENNReal.ofReal (P.real sᶜ + Q.real s) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = P sᶜ + Q s := by
        rw [ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]; simp [measureReal_def]

private lemma update_flip_sum {M : ℕ} (j : Fin M) (g : (Fin M → Bool) → ℝ≥0∞) :
    ∑ σ : Fin M → Bool, (g (Function.update σ j true) + g (Function.update σ j false)) =
      2 * ∑ σ : Fin M → Bool, g σ := by
  let e : (Fin M → Bool) ≃ (Fin M → Bool) :=
    ⟨fun σ ↦ Function.update σ j (!σ j), fun σ ↦ Function.update σ j (!σ j),
      fun σ ↦ by ext i; by_cases hi : i = j <;> simp [hi],
      fun σ ↦ by ext i; by_cases hi : i = j <;> simp [hi]⟩
  have hpt (σ : Fin M → Bool) :
      g (Function.update σ j true) + g (Function.update σ j false) = g σ + g (e σ) := by
    have hu (b : Bool) : Function.update σ j b = if b = σ j then σ else e σ := by
      ext i; by_cases hi : i = j <;> cases b <;> cases h : σ j <;> simp [e, hi, h]
    cases h : σ j <;> simp [hu, h, add_comm]
  simp_rw [hpt, Finset.sum_add_distrib, Equiv.sum_comp e g, ← two_mul]

private lemma assouad_branch_bound {α : Type*} [MeasurableSpace α] (P : Measure α) (Δ : ℝ≥0∞)
    {s : Set α} (hs : MeasurableSet s) (f : α → ℝ≥0∞) (hf : ∀ y ∈ s, Δ ≤ 4 * f y) :
    (Δ / 4) * P s ≤ ∫⁻ y, f y ∂P := by
  rw [← setLIntegral_const, ← lintegral_indicator hs]; refine lintegral_mono fun y ↦ ?_
  by_cases hy : y ∈ s
  · rw [Set.indicator_of_mem hy]; exact ENNReal.div_le_of_le_mul' (hf y hy)
  · rw [Set.indicator_of_notMem hy]; exact zero_le

/-- **Assouad's lower bound for transport map estimation** (`\label{lem:assouad-map-hellinger}`):
for `P σ` (`σ : Fin M → Bool`) and `T σ : E → E` with `L^2(G_j, μ)` flip-separation `Δ j` and
i.i.d. Hellinger affinity ≥ `ρ₀ > 0`, any jointly measurable `T_hat` has worst-case risk ≥
`((1 - √(1 - ρ₀ ^ 2)) / 8) * ∑ j, Δ j`. -/
theorem assouad_map_hellinger {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [SecondCountableTopology E]
    (M n : ℕ) (P : (Fin M → Bool) → Measure α) [∀ σ, IsProbabilityMeasure (P σ)]
    (T : (Fin M → Bool) → E → E) (hTm : ∀ σ, Measurable (T σ))
    (μ : Measure E) [IsProbabilityMeasure μ] (G : Fin M → Set E) (hGm : ∀ j, MeasurableSet (G j))
    (hGdisj : Pairwise fun i j ↦ Disjoint (G i) (G j)) (Δ : Fin M → ℝ≥0∞) (ρ₀ : ℝ)
    (hρ₀_pos : 0 < ρ₀) (hΔ : ∀ (σ : Fin M → Bool) (j : Fin M),
      Δ j ≤ ∫⁻ x in G j, edist (T σ x) (T (Function.update σ j (!σ j)) x) ^ (2 : ℝ) ∂μ)
    (hρ : ∀ (σ : Fin M → Bool) (j : Fin M), ρ₀ ≤ hellingerAffinity (iidSampleMeasure n (P σ))
      (iidSampleMeasure n (P (Function.update σ j (!σ j))))) :
    ENNReal.ofReal ((1 - √(1 - ρ₀ ^ 2)) / 8) * (∑ j : Fin M, Δ j) ≤
      ⨅ (T_hat : (Fin n → α) → E → E) (_ : Measurable (Function.uncurry T_hat)),
        ⨆ σ : Fin M → Bool, ∫⁻ y, lot μ (T σ) (T_hat y) ∂(iidSampleMeasure n (P σ)) := by
  refine le_iInf₂ fun T_hat hT_hat ↦ ?_
  let L : (Fin M → Bool) → Fin M → (Fin n → α) → ℝ≥0∞ :=
    fun σ j y ↦ ∫⁻ x in G j, edist (T_hat y x) (T σ x) ^ (2 : ℝ) ∂μ
  have hLm : ∀ σ j, Measurable (L σ j) := fun σ j ↦ ((measurable_edist.comp
    (hT_hat.prodMk ((hTm σ).comp measurable_snd))).pow_const 2).lintegral_prod_right
  have h4 {u v : ℝ≥0∞} (h : u ≤ v) : 2 * u + 2 * v ≤ 4 * v :=
    calc 2 * u + 2 * v ≤ 2 * v + 2 * v := by gcongr
      _ = 4 * v := by ring
  have hpair (j : Fin M) (σ : Fin M → Bool) :
      ENNReal.ofReal ((1 - √(1 - ρ₀ ^ 2)) / 4) * Δ j ≤
        (∫⁻ y, L (Function.update σ j true) j y
            ∂(iidSampleMeasure n (P (Function.update σ j true))))
        + ∫⁻ y, L (Function.update σ j false) j y
            ∂(iidSampleMeasure n (P (Function.update σ j false))) := by
    let σT := Function.update σ j true; let σF := Function.update σ j false
    let s : Set (Fin n → α) := {y | L σT j y ≤ L σF j y}
    have hs : MeasurableSet s := measurableSet_le (hLm σT j) (hLm σF j)
    have hupd : Function.update σT j (!σT j) = σF := by
      ext i; by_cases hi : i = j <;> simp [σT, σF, hi]
    have htri (y : Fin n → α) : Δ j ≤ 2 * L σT j y + 2 * L σF j y := by
      refine (hupd ▸ hΔ σT j).trans ?_
      have hpt (x : E) : edist (T σT x) (T σF x) ^ (2 : ℝ) ≤
          2 * edist (T_hat y x) (T σT x) ^ (2 : ℝ) +
            2 * edist (T_hat y x) (T σF x) ^ (2 : ℝ) :=
        (ENNReal.rpow_le_rpow
          (by rw [edist_comm (T_hat y x) (T σT x)]; exact edist_triangle _ _ _)
          (by norm_num)).trans (ennreal_add_rpow_two_le _ _)
      have hm (τ : Fin M → Bool) : Measurable fun x ↦ edist (T_hat y x) (T τ x) ^ (2 : ℝ) :=
        (measurable_edist.comp ((hT_hat.comp (measurable_const.prodMk measurable_id)).prodMk
          (hTm τ))).pow_const 2
      refine (lintegral_mono hpt).trans_eq ?_
      rw [lintegral_add_left ((hm σT).const_mul 2), lintegral_const_mul _ (hm σT),
        lintegral_const_mul _ (hm σF)]
    have hT_b := assouad_branch_bound (iidSampleMeasure n (P σT)) (Δ j) hs.compl (L σT j)
      fun y hy ↦ (htri y).trans (by rw [add_comm]; exact h4 (not_le.mp hy).le)
    have hF_b := assouad_branch_bound (iidSampleMeasure n (P σF)) (Δ j) hs (L σF j)
      fun y hy ↦ (htri y).trans (h4 hy)
    have hlecam := leCam_compl_add_le (iidSampleMeasure n (P σT)) (iidSampleMeasure n (P σF))
      hs hρ₀_pos.le (hupd ▸ hρ σT j)
    have h0 : 0 ≤ 1 - √(1 - ρ₀ ^ 2) := sub_nonneg.mpr (Real.sqrt_le_one.mpr (by nlinarith))
    calc ENNReal.ofReal ((1 - √(1 - ρ₀ ^ 2)) / 4) * Δ j
        = (Δ j / 4) * ENNReal.ofReal (1 - √(1 - ρ₀ ^ 2)) := by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul h0, ENNReal.ofReal_inv_of_pos (by norm_num),
            ENNReal.ofReal_ofNat, div_eq_mul_inv]; ring
      _ ≤ (Δ j / 4) * ((iidSampleMeasure n (P σT)) sᶜ + (iidSampleMeasure n (P σF)) s) := by
          gcongr
      _ = (Δ j / 4) * (iidSampleMeasure n (P σT)) sᶜ +
            (Δ j / 4) * (iidSampleMeasure n (P σF)) s := mul_add _ _ _
      _ ≤ _ := add_le_add hT_b hF_b
  have hsum_all : (2 ^ M : ℝ≥0∞) *
      (ENNReal.ofReal ((1 - √(1 - ρ₀ ^ 2)) / 4) * ∑ j : Fin M, Δ j) ≤
      2 * ∑ σ : Fin M → Bool, ∫⁻ y, lot μ (T σ) (T_hat y) ∂(iidSampleMeasure n (P σ)) := by
    have h0 := Finset.sum_le_sum (s := Finset.univ) fun (j : Fin M) _ ↦ by
      have h1 := Finset.sum_le_sum (s := Finset.univ) fun (σ : Fin M → Bool) _ ↦ hpair j σ
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
      exact h1.trans_eq
        (update_flip_sum j (fun σ ↦ ∫⁻ y, L σ j y ∂(iidSampleMeasure n (P σ))))
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm] at h0
    refine h0.trans ?_; gcongr with σ
    rw [← lintegral_finsetSum _ fun j _ ↦ hLm σ j]; refine lintegral_mono fun y ↦ ?_
    rw [show ∑ j : Fin M, L σ j y =
          ∫⁻ x in ⋃ j, G j, edist (T_hat y x) (T σ x) ^ (2 : ℝ) ∂μ by
        rw [Measure.restrict_iUnion hGdisj hGm, lintegral_sum_measure, tsum_fintype], lot_def]
    exact lintegral_mono' Measure.restrict_le_self le_rfl
  have hsup : ∑ σ : Fin M → Bool, ∫⁻ y, lot μ (T σ) (T_hat y) ∂(iidSampleMeasure n (P σ)) ≤
      (2 ^ M : ℝ≥0∞) * ⨆ σ : Fin M → Bool,
        ∫⁻ y, lot μ (T σ) (T_hat y) ∂(iidSampleMeasure n (P σ)) := by
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.univ) fun σ _ ↦
        le_iSup (fun σ' ↦ ∫⁻ y, lot μ (T σ') (T_hat y) ∂(iidSampleMeasure n (P σ'))) σ
  have hsplit : ENNReal.ofReal ((1 - √(1 - ρ₀ ^ 2)) / 4) =
      2 * ENNReal.ofReal ((1 - √(1 - ρ₀ ^ 2)) / 8) := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  have hcomb : (2 * (2 ^ M : ℝ≥0∞)) *
      (ENNReal.ofReal ((1 - √(1 - ρ₀ ^ 2)) / 8) * ∑ j : Fin M, Δ j) ≤
      (2 * (2 ^ M : ℝ≥0∞)) *
        ⨆ σ : Fin M → Bool, ∫⁻ y, lot μ (T σ) (T_hat y) ∂(iidSampleMeasure n (P σ)) :=
    (show (2 * (2 ^ M : ℝ≥0∞)) *
        (ENNReal.ofReal ((1 - √(1 - ρ₀ ^ 2)) / 8) * ∑ j, Δ j) =
      (2 ^ M : ℝ≥0∞) * (ENNReal.ofReal ((1 - √(1 - ρ₀ ^ 2)) / 4) * ∑ j, Δ j) by
        rw [hsplit]; ring).trans_le (hsum_all.trans (by rw [mul_assoc]; gcongr))
  exact (ENNReal.mul_le_mul_iff_right (by positivity)
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))).mp hcomb

/-- **Tensorization of Hellinger affinity** under `iidSampleMeasure`. -/
theorem hellingerAffinity_iidSampleMeasure {α : Type*} [MeasurableSpace α]
    (n : ℕ) (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hellingerAffinity (iidSampleMeasure n μ) (iidSampleMeasure n ν) =
      hellingerAffinity μ ν ^ n := by
  let ξ : Measure α := (2⁻¹ : ℝ≥0∞) • (μ + ν)
  have hξ_prob : IsProbabilityMeasure ξ := ⟨by
    simp only [ξ, smul_apply, smul_eq_mul, add_apply, measure_univ]
    rw [← two_mul, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  have hm_sub {s : Set α} (hs : ξ s = 0) : μ s = 0 ∧ ν s = 0 := by
    have hm : (2⁻¹ : ℝ≥0∞) * (μ s + ν s) = 0 := by simpa [ξ, smul_apply, add_apply] using hs
    exact add_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (by simp))
  have hμξ : μ ≪ ξ := Measure.AbsolutelyContinuous.mk fun _ _ hs ↦ (hm_sub hs).1
  have hνξ : ν ≪ ξ := Measure.AbsolutelyContinuous.mk fun _ _ hs ↦ (hm_sub hs).2
  let Ξ : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ ξ
  have hpi (P : Measure α) [IsProbabilityMeasure P] (hP : P ≪ ξ) :
      iidSampleMeasure n P = Ξ.withDensity (fun x ↦ ∏ i : Fin n, P.rnDeriv ξ (x i)) := by
    have hP_wd : P = ξ.withDensity (P.rnDeriv ξ) := (Measure.withDensity_rnDeriv_eq P ξ hP).symm
    have : ∀ _ : Fin n, SigmaFinite (ξ.withDensity (P.rnDeriv ξ)) :=
      fun _ ↦ hP_wd ▸ inferInstance
    rw [iidSampleMeasure_def,
      show (fun _ : Fin n ↦ P) = fun _ ↦ ξ.withDensity (P.rnDeriv ξ) from funext fun _ ↦ hP_wd]
    exact TauCeti.pi_withDensity (fun _ : Fin n ↦ ξ) (fun _ ↦ Measure.measurable_rnDeriv P ξ)
  have hrn (P : Measure α) [IsProbabilityMeasure P] (hP : P ≪ ξ) :
      (iidSampleMeasure n P).rnDeriv Ξ =ᵐ[Ξ] fun x ↦ ∏ i : Fin n, P.rnDeriv ξ (x i) :=
    hpi P hP ▸ Measure.rnDeriv_withDensity Ξ (Finset.measurable_prod _ fun i _ ↦
      (Measure.measurable_rnDeriv P ξ).comp (measurable_pi_apply i))
  have hae : (fun x : Fin n → α ↦ √(((iidSampleMeasure n μ).rnDeriv Ξ x).toReal *
        ((iidSampleMeasure n ν).rnDeriv Ξ x).toReal)) =ᵐ[Ξ] fun x : Fin n → α ↦
        ∏ i : Fin n, √((μ.rnDeriv ξ (x i)).toReal * (ν.rnDeriv ξ (x i)).toReal) := by
    filter_upwards [hrn μ hμξ, hrn ν hνξ] with x hxμ hxν
    rw [hxμ, hxν, ENNReal.toReal_prod, ENNReal.toReal_prod, ← Finset.prod_mul_distrib,
      Real.sqrt_prod _ fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  rw [hellingerAffinity_eq_integral_of_ac (hpi μ hμξ ▸ withDensity_absolutelyContinuous _ _)
      (hpi ν hνξ ▸ withDensity_absolutelyContinuous _ _), integral_congr_ae hae,
    integral_fintype_prod_eq_pow (fun y ↦ √((μ.rnDeriv ξ y).toReal * (ν.rnDeriv ξ y).toReal)),
    Fintype.card_fin, hellingerAffinity_eq_integral_of_ac hμξ hνξ]

end AssouadLowerBound

end Papers.arxiv_2606_30574

end
