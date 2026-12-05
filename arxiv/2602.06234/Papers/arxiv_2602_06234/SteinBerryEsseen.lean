module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Vershynin, "Two friendly proofs of
   the Berry-Esseen theorem", arXiv:2602.06234 (v2), https://arxiv.org/abs/2602.06234. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06234.SteinDelta
public import Papers.arxiv_2602_06234.SteinSmoothing
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.PDF

/-!
# Stein's Method Proof of the Berry--Esseen Theorem (Part II, Section 10 Lemma 10.2 & Section 11)

This module formalizes Part II, Section 10 (Lemma 10.2) and Section 11 of Roman Vershynin's
*Two Friendly Proofs of the Berry--Esseen Theorem* (`arXiv:2602.06234v2`). It is logically
independent of Part I and completes the Stein's-method proof of Theorem 1 (`thm: berry-esseen`)
via Bolthausen's inductive recurrence for `δ_n(ρ)`.

## Main definitions

* `Papers.«arxiv-2602.06234».steinBerryEsseenConst`: explicit absolute constant `28920` arising
  from Bolthausen's recurrence.

## Main results

* `Papers.«arxiv-2602.06234».stein_averaged_increment_bound_leave_one_out`,
  `stein_averaged_increment_bound_explicit`, and `stein_averaged_increment_bound`: averaged
  increment bound for `f'` on leave-one-out sums (Lemma 10.2, `stein: lem: f' varies slowly`),
  with non-vacuity witness `stein_averaged_increment_witness`.
* `Papers.«arxiv-2602.06234».stein_diff_bound`: leave-one-out Stein expansion bound for
  `|𝔼[S_n f(S_n)] - 𝔼[f'(S_n)]|` (Section 11).
* `Papers.«arxiv-2602.06234».berryEsseenDelta_recurrence` and `berryEsseenDelta_le`:
  Bolthausen's inductive recurrence and closed-form bound `δ_n(ρ) ≤ 28920 ρ^3`.
* `Papers.«arxiv-2602.06234».stein_berryEsseen_fin`, `stein_berryEsseen_explicit`, and
  `stein_berryEsseen`: independent Stein's-method proof of the Berry--Esseen theorem
  (Theorem 1, `thm: berry-esseen`), with non-vacuity witness
  `stein_berryEsseen_rademacher_witness`.

## Implementation notes

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_06234

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Private auxiliary lemmas -/

private lemma integrable_steinSmoothing_gauss {a ε : ℝ} (hε : 0 < ε) :
    Integrable (steinSmoothing a ε) (gaussianReal 0 1) := by
  refine (integrable_const (1 : ℝ)).mono' (continuous_steinSmoothing hε).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_nonneg (steinSmoothing_nonneg hε u)]
  exact steinSmoothing_le_one hε u

private lemma abs_deriv_steinSol_sub_le_four {a ε : ℝ} (hε : 0 < ε) (u v : ℝ) :
    |deriv (normalSteinSol (steinSmoothing a ε)) u -
      deriv (normalSteinSol (steinSmoothing a ε)) v| ≤ 4 := by
  have h01 : ∀ x, 0 ≤ steinSmoothing a ε x ∧ steinSmoothing a ε x ≤ 1 := fun x ↦
    ⟨steinSmoothing_nonneg hε x, steinSmoothing_le_one hε x⟩
  have hb1 := (stein_ode_solution_bounds (continuous_steinSmoothing hε) h01 u).2.2
  have hb2 := (stein_ode_solution_bounds (continuous_steinSmoothing hε) h01 v).2.2
  calc
    |deriv (normalSteinSol (steinSmoothing a ε)) u -
        deriv (normalSteinSol (steinSmoothing a ε)) v|
      ≤ |deriv (normalSteinSol (steinSmoothing a ε)) u| +
          |deriv (normalSteinSol (steinSmoothing a ε)) v| := abs_sub _ _
    _ ≤ 2 + 2 := add_le_add hb1 hb2
    _ = 4 := by norm_num

private lemma isProbabilityMeasure_map_of_aemeasurable {Ω β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → β} (hf : AEMeasurable f P) : IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ i ∈ insert a s, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma ksDist_pointwise_le_one' {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Ω → ℝ) (a : ℝ) :
    |P.real {ω | S ω ≤ a} - (gaussianReal 0 1).real (Set.Iic a)| ≤ 1 := by
  have h1 : 0 ≤ P.real {ω | S ω ≤ a} := measureReal_nonneg
  have h2 : P.real {ω | S ω ≤ a} ≤ 1 := by simp
  have h3 : 0 ≤ (gaussianReal 0 1).real (Set.Iic a) := measureReal_nonneg
  have h4 : (gaussianReal 0 1).real (Set.Iic a) ≤ 1 := by simp
  rw [abs_le]
  constructor <;> linarith

private lemma gaussianReal_Ioc_le {u v : ℝ} (huv : u ≤ v) :
    (gaussianReal 0 1).real (Set.Ioc u v) ≤ (√(2 * Real.pi))⁻¹ * (v - u) := by
  have hpdf_le : ∀ x : ℝ, gaussianPDFReal 0 1 x ≤ (√(2 * Real.pi))⁻¹ := fun x ↦ by
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    calc
      (√(2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
        ≤ (√(2 * Real.pi))⁻¹ * 1 := by
          gcongr
          exact Real.exp_le_one_iff.mpr (by nlinarith)
      _ = (√(2 * Real.pi))⁻¹ := mul_one _
  have hle_enn : gaussianReal 0 1 (Set.Ioc u v) ≤
      ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * (v - u)) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Ioc]
    calc
      ∫⁻ x in Set.Ioc u v, ENNReal.ofReal (gaussianPDFReal 0 1 x) ∂volume
        ≤ ∫⁻ _ in Set.Ioc u v, ENNReal.ofReal (√(2 * Real.pi))⁻¹ ∂volume :=
          lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hpdf_le x)
      _ = ENNReal.ofReal (√(2 * Real.pi))⁻¹ * volume (Set.Ioc u v) := setLIntegral_const _ _
      _ = ENNReal.ofReal (√(2 * Real.pi))⁻¹ * ENNReal.ofReal (v - u) := by rw [Real.volume_Ioc]
      _ = ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * (v - u)) :=
          (ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))).symm
  calc
    (gaussianReal 0 1).real (Set.Ioc u v) = (gaussianReal 0 1 (Set.Ioc u v)).toReal := rfl
    _ ≤ (ENNReal.ofReal ((√(2 * Real.pi))⁻¹ * (v - u))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
    _ = (√(2 * Real.pi))⁻¹ * (v - u) :=
        ENNReal.toReal_ofReal
          (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (sub_nonneg.mpr huv))

private lemma integral_abs_le_one_of_integral_sq_le_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ_int : Integrable Z P) (hZ2 : Integrable (fun ω ↦ Z ω ^ 2) P)
    (hsq : ∫ ω, Z ω ^ 2 ∂P ≤ 1) :
    ∫ ω, |Z ω| ∂P ≤ 1 := by
  set c := ∫ ω, |Z ω| ∂P
  have hc_nn : 0 ≤ c := integral_nonneg fun ω ↦ abs_nonneg (Z ω)
  have hnn : 0 ≤ ∫ ω, (|Z ω| - c) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have hexp : (fun ω ↦ (|Z ω| - c) ^ 2) = fun ω ↦ Z ω ^ 2 - 2 * c * |Z ω| + c ^ 2 := by
    ext ω; rw [← sq_abs (Z ω)]; ring
  have hsub_int : Integrable (fun ω ↦ Z ω ^ 2 - 2 * c * |Z ω|) P :=
    hZ2.sub (hZ_int.abs.const_mul (2 * c))
  rw [hexp, integral_add hsub_int (integrable_const (c ^ 2)),
    integral_sub hZ2 (hZ_int.abs.const_mul (2 * c)), integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at hnn
  nlinarith

private lemma leave_one_out_sq_stats {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_meas : ∀ j, AEMeasurable (X j) P) (hX_indep : iIndepFun X P)
    (hX_mean : ∀ j, ∫ ω, X j ω ∂P = 0)
    (hX3 : ∀ j, Integrable (fun ω ↦ |X j ω| ^ (3 : ℕ)) P) (k : Fin n) :
    Integrable (fun ω ↦ (∑ j ∈ Finset.univ.erase k, X j ω) ^ 2) P ∧
      ∫ ω, (∑ j ∈ Finset.univ.erase k, X j ω) ^ 2 ∂P =
        ∑ j ∈ Finset.univ.erase k, ∫ ω, X j ω ^ 2 ∂P := by
  let S_minus : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.univ.erase k, X j ω
  have hmem : ∀ j, MemLp (X j) 2 P := fun j ↦
    (memLp_two_iff_integrable_sq (hX_meas j).aestronglyMeasurable).mpr
      (integrable_sq_of_integrable_abs_cube (hX_meas j) (hX3 j))
  have hS_eq : S_minus = ∑ j ∈ Finset.univ.erase k, X j := by ext ω; simp [S_minus]
  have hS_mem : MemLp S_minus 2 P := by
    rw [hS_eq]
    exact Finset.sum_induction _ (fun g ↦ MemLp g 2 P) (fun _ _ ha hb ↦ ha.add hb)
      MemLp.zero fun j _ ↦ hmem j
  have hS_meas : AEMeasurable S_minus P :=
    Finset.aemeasurable_fun_sum _ fun j _ ↦ hX_meas j
  have hS_sq : Integrable (fun ω ↦ S_minus ω ^ 2) P :=
    (memLp_two_iff_integrable_sq hS_meas.aestronglyMeasurable).mp hS_mem
  have hS_mean : ∫ ω, S_minus ω ∂P = 0 := by
    change ∫ ω, ∑ j ∈ Finset.univ.erase k, X j ω ∂P = 0
    rw [integral_finset_sum_fun _ fun j _ ↦ integrable_of_integrable_abs_cube (hX_meas j) (hX3 j)]
    simp [hX_mean]
  have hvar_eq : Var[S_minus; P] = ∑ j ∈ Finset.univ.erase k, Var[X j; P] := by
    rw [hS_eq]
    exact IndepFun.variance_sum (fun j _ ↦ hmem j) (fun i _ j _ hij ↦ hX_indep.indepFun hij)
  rw [variance_of_integral_eq_zero hS_meas hS_mean,
    Finset.sum_congr rfl fun j _ ↦ variance_of_integral_eq_zero (hX_meas j) (hX_mean j)] at hvar_eq
  exact ⟨hS_sq, hvar_eq⟩

private lemma leave_one_out_interval_prob_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n) {X : Fin n → Ω → ℝ}
    {ρ a ε : ℝ} (hρ_nn : 0 ≤ ρ) (hε : 0 < ε)
    (hX_meas : ∀ j, AEMeasurable (X j) P) (hX_indep : iIndepFun X P)
    (hX_mean : ∀ j, ∫ ω, X j ω ∂P = 0)
    (hX3 : ∀ j, Integrable (fun ω ↦ |X j ω| ^ (3 : ℕ)) P)
    (hvar : ∑ j, ∫ ω, X j ω ^ 2 ∂P = 1)
    (hρ : ∑ j, ∫ ω, |X j ω| ^ (3 : ℕ) ∂P ≤ ρ ^ 3)
    (hsq_half : ∀ j, ∫ ω, X j ω ^ 2 ∂P ≤ 1 / 2) (k : Fin n) (y s : ℝ) :
    P.real {ω | (∑ j ∈ Finset.univ.erase k, X j ω) + s * y ∈ Set.Icc a (a + ε)} ≤
      ε + 2 * berryEsseenDelta (n - 1) (2 * ρ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  let S_minus : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.univ.erase k, X j ω
  have hS_meas : AEMeasurable S_minus P := Finset.aemeasurable_fun_sum _ fun j _ ↦ hX_meas j
  let S_mk : Ω → ℝ := hS_meas.mk S_minus
  have hS_mk_meas : Measurable S_mk := hS_meas.measurable_mk
  have hS_ae : S_minus =ᵐ[P] S_mk := hS_meas.ae_eq_mk
  set σsq : ℝ := ∑ j ∈ Finset.univ.erase k, ∫ ω, X j ω ^ 2 ∂P
  have hσsq_eq : σsq = 1 - ∫ ω, X k ω ^ 2 ∂P := by
    have hadd := Finset.add_sum_erase Finset.univ (fun j ↦ ∫ ω, X j ω ^ 2 ∂P) (Finset.mem_univ k)
    linarith [hvar, hadd]
  have hσsq_ge : (1 / 2 : ℝ) ≤ σsq := by linarith [hsq_half k]
  set σ : ℝ := Real.sqrt σsq
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by linarith)
  have hσ_sq : σ ^ 2 = σsq := Real.sq_sqrt (by linarith)
  have hσ_ge_half : (1 / 2 : ℝ) ≤ σ := by nlinarith
  have hρ_div_le : ρ / σ ≤ 2 * ρ := by rw [div_le_iff₀ hσ_pos]; nlinarith
  let e : Fin (m + 1) ≃ ↑(Finset.univ.erase k) :=
    ((Finset.univ.erase k).equivFinOfCardEq (by simp)).symm
  let ι : Fin (m + 1) → Fin (m + 2) := fun i ↦ (e i).1
  have hι_inj : Function.Injective ι := Subtype.val_injective.comp e.injective
  have hsum_reindex : ∀ F : Fin (m + 2) → ℝ,
      ∑ i : Fin (m + 1), F (ι i) = ∑ j ∈ Finset.univ.erase k, F j := fun F ↦ by
    rw [← Finset.sum_attach (Finset.univ.erase k) F]
    exact Fintype.sum_equiv e (fun i ↦ F (ι i)) (fun j ↦ F j.1) (fun _ ↦ rfl)
  let Y : Fin (m + 1) → Ω → ℝ := fun i ω ↦ X (ι i) ω / σ
  have hY_meas : ∀ i, AEMeasurable (Y i) P := fun i ↦ (hX_meas (ι i)).div_const σ
  have hY_indep : iIndepFun Y P :=
    (hX_indep.precomp hι_inj).comp (fun _ x ↦ x / σ) (fun _ ↦ measurable_id.div_const σ)
  have hY_mean : ∀ i, ∫ ω, Y i ω ∂P = 0 := fun i ↦ by
    simp only [Y, integral_div, hX_mean (ι i), zero_div]
  have hY3 : ∀ i, Integrable (fun ω ↦ |Y i ω| ^ (3 : ℕ)) P := fun i ↦ by
    have hfun : (fun ω ↦ |Y i ω| ^ (3 : ℕ)) = fun ω ↦ |X (ι i) ω| ^ (3 : ℕ) / σ ^ 3 := by
      ext ω; simp only [Y, abs_div, abs_of_pos hσ_pos, div_pow]
    rw [hfun]; exact (hX3 (ι i)).div_const (σ ^ 3)
  have hY_var : ∑ i, ∫ ω, Y i ω ^ 2 ∂P = 1 := by
    have hterm : ∀ i, ∫ ω, Y i ω ^ 2 ∂P = (∫ ω, X (ι i) ω ^ 2 ∂P) / σ ^ 2 := fun i ↦ by
      simp only [Y, div_pow]; exact integral_div _ _
    simp_rw [hterm, ← Finset.sum_div]
    rw [hsum_reindex (fun j ↦ ∫ ω, X j ω ^ 2 ∂P), hσ_sq]
    exact div_self (by linarith)
  have hY_ρ : ∑ i, ∫ ω, |Y i ω| ^ (3 : ℕ) ∂P ≤ (ρ / σ) ^ 3 := by
    have hterm : ∀ i, ∫ ω, |Y i ω| ^ (3 : ℕ) ∂P =
        (∫ ω, |X (ι i) ω| ^ (3 : ℕ) ∂P) / σ ^ 3 := fun i ↦ by
      have hfun : (fun ω ↦ |Y i ω| ^ (3 : ℕ)) = fun ω ↦ |X (ι i) ω| ^ (3 : ℕ) / σ ^ 3 := by
        ext ω; simp only [Y, abs_div, abs_of_pos hσ_pos, div_pow]
      rw [hfun, integral_div]
    simp_rw [hterm, ← Finset.sum_div]
    rw [hsum_reindex (fun j ↦ ∫ ω, |X j ω| ^ (3 : ℕ) ∂P), div_pow]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hσ_pos.le 3)
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k Finset.univ)
      fun j _ _ ↦ integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) 3).trans hρ
  have hks := ksDist_le_berryEsseenDelta hY_meas hY_indep hY_mean hY3 hY_var hY_ρ
  have hbdd : BddAbove (Set.range fun t : ℝ ↦
      |P.real {ω | (∑ i, Y i ω) ≤ t} - (gaussianReal 0 1).real (Set.Iic t)|) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; exact ksDist_pointwise_le_one' P (fun ω ↦ ∑ i, Y i ω) t⟩
  have hY_sum : ∀ ω, ∑ i, Y i ω = S_minus ω / σ := fun ω ↦ by
    simp only [Y, ← Finset.sum_div, S_minus]
    rw [hsum_reindex (fun j ↦ X j ω)]
  have hpt : ∀ t : ℝ, |P.real {ω | S_mk ω / σ ≤ t} - (gaussianReal 0 1).real (Set.Iic t)| ≤
      berryEsseenDelta (m + 1) (2 * ρ) := fun t ↦ by
    have hset_ae : ({ω | S_mk ω / σ ≤ t} : Set Ω) =ᵐ[P] {ω | (∑ i, Y i ω) ≤ t} := by
      filter_upwards [hS_ae] with ω hω
      simp only [hY_sum ω, hω]
    have heq : P.real {ω | S_mk ω / σ ≤ t} = P.real {ω | (∑ i, Y i ω) ≤ t} := by
      simp only [Measure.real, measure_congr hset_ae]
    rw [heq]
    exact ((le_csSup hbdd ⟨t, rfl⟩).trans hks).trans (berryEsseenDelta_mono hρ_div_le)
  set b : ℝ := (a - s * y) / σ
  set c : ℝ := (a + ε - s * y) / σ
  have hbc : b ≤ c := div_le_div_of_nonneg_right (by linarith) hσ_pos.le
  have hset_eq : P.real {ω | S_minus ω + s * y ∈ Set.Icc a (a + ε)} =
      P.real {ω | S_mk ω / σ ∈ Set.Icc b c} := by
    have hae : ({ω | S_minus ω + s * y ∈ Set.Icc a (a + ε)} : Set Ω) =ᵐ[P]
        {ω | S_mk ω / σ ∈ Set.Icc b c} := by
      filter_upwards [hS_ae] with ω hω
      simp only [Set.mem_Icc, hω, b, c, div_le_div_iff_of_pos_right hσ_pos]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    simp only [Measure.real, measure_congr hae]
  rw [hset_eq]
  have hmain : P.real {ω | S_mk ω / σ ∈ Set.Icc b c} ≤
      (√(2 * Real.pi))⁻¹ * (ε / σ) + 2 * berryEsseenDelta (m + 1) (2 * ρ) := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hsqrt_pos : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    set η : ℝ := δ * √(2 * Real.pi)
    have hη_pos : 0 < η := mul_pos hδ hsqrt_pos
    have hdisj : Disjoint {ω | S_mk ω / σ ≤ b - η} {ω | S_mk ω / σ ∈ Set.Icc b c} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      change S_mk ω / σ ≤ b - η at h1
      change S_mk ω / σ ∈ Set.Icc b c at h2
      linarith [h2.1]
    have hsub : {ω | S_mk ω / σ ≤ b - η} ∪ {ω | S_mk ω / σ ∈ Set.Icc b c} ⊆
        {ω | S_mk ω / σ ≤ c} := by
      rintro ω (h1 | h2)
      · change S_mk ω / σ ≤ b - η at h1; change S_mk ω / σ ≤ c; linarith
      · exact h2.2
    have hm_Icc : MeasurableSet {ω | S_mk ω / σ ∈ Set.Icc b c} :=
      (hS_mk_meas.div_const σ) measurableSet_Icc
    have hmono : P.real {ω | S_mk ω / σ ≤ b - η} + P.real {ω | S_mk ω / σ ∈ Set.Icc b c} ≤
        P.real {ω | S_mk ω / σ ≤ c} := by
      rw [← measureReal_union hdisj hm_Icc]; exact measureReal_mono hsub
    have hc_bd := abs_le.mp (hpt c)
    have hb_bd := abs_le.mp (hpt (b - η))
    have hIic_split : (gaussianReal 0 1).real (Set.Iic c) -
        (gaussianReal 0 1).real (Set.Iic (b - η)) =
        (gaussianReal 0 1).real (Set.Ioc (b - η) c) := by
      have hunion : Set.Iic c = Set.Iic (b - η) ∪ Set.Ioc (b - η) c := by
        ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun hx ↦ if h : x ≤ b - η then Or.inl h else Or.inr ⟨lt_of_not_ge h, hx⟩,
          fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h2 ↦ h2.2)⟩
      have hd : Disjoint (Set.Iic (b - η)) (Set.Ioc (b - η) c) := by
        rw [Set.disjoint_left]; intro x h1 h2; exact not_lt_of_ge h1 h2.1
      rw [hunion, measureReal_union hd measurableSet_Ioc, add_sub_cancel_left]
    have hgauss := gaussianReal_Ioc_le (u := b - η) (v := c) (by linarith)
    have hlen : c - (b - η) = ε / σ + η := by simp only [b, c]; ring
    have hinv_η : (√(2 * Real.pi))⁻¹ * η = δ := by simp only [η]; field_simp [hsqrt_pos.ne']
    rw [hlen] at hgauss
    linarith
  have hsqrt_σ : (1 : ℝ) ≤ √(2 * Real.pi) * σ := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hsq1 : (√(2 * Real.pi) * σ) ^ 2 = 2 * Real.pi * σsq := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hσ_sq]
    have hnn : 0 ≤ √(2 * Real.pi) * σ := mul_nonneg (Real.sqrt_nonneg _) hσ_pos.le
    nlinarith
  have hfirst : (√(2 * Real.pi))⁻¹ * (ε / σ) ≤ ε := by
    have hprod_pos : 0 < √(2 * Real.pi) * σ := by linarith
    have heq : (√(2 * Real.pi))⁻¹ * (ε / σ) = ε / (√(2 * Real.pi) * σ) := by ring
    rw [heq, div_le_iff₀ hprod_pos]; nlinarith
  have hsub1 : m + 2 - 1 = m + 1 := rfl
  rw [hsub1]
  linarith

/-! ### Section 10.2: Averaged increment bound (`stein: lem: f' varies slowly`) -/

/-- **Leave-one-out averaged increment bound (`stein: lem: f' varies slowly`, explicit constant)**:
for independent zero-mean random variables `X_0, …, X_{n-1}` (`n ≥ 2`) with unit total variance,
third-moment sum `≤ ρ^3`, and individual variances `≤ 1/2`, the leave-one-out sum
`S^{(-k)} = ∑_{j ≠ k} X_j` satisfies
`𝔼|f'(S^{(-k)} + y) - f'(S^{(-k)})| ≤ 12 |y| (1 + δ_{n-1}(2ρ) / ε)` for every `y ∈ ℝ`,
where `f = normalSteinSol (steinSmoothing a ε)`. -/
theorem stein_averaged_increment_bound_leave_one_out {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n)
    {X : Fin n → Ω → ℝ} {ρ a ε : ℝ} (hρ_nn : 0 ≤ ρ) (hε : 0 < ε)
    (hX_meas : ∀ j, AEMeasurable (X j) P) (hX_indep : iIndepFun X P)
    (hX_mean : ∀ j, ∫ ω, X j ω ∂P = 0)
    (hX3 : ∀ j, Integrable (fun ω ↦ |X j ω| ^ (3 : ℕ)) P)
    (hvar : ∑ j, ∫ ω, X j ω ^ 2 ∂P = 1)
    (hρ : ∑ j, ∫ ω, |X j ω| ^ (3 : ℕ) ∂P ≤ ρ ^ 3)
    (hsq_half : ∀ j, ∫ ω, X j ω ^ 2 ∂P ≤ 1 / 2) (k : Fin n) (y : ℝ) :
    ∫ ω, |deriv (normalSteinSol (steinSmoothing a ε))
        ((∑ j ∈ Finset.univ.erase k, X j ω) + y) -
        deriv (normalSteinSol (steinSmoothing a ε))
          (∑ j ∈ Finset.univ.erase k, X j ω)| ∂P ≤
      12 * |y| * (1 + berryEsseenDelta (n - 1) (2 * ρ) / ε) := by
  let f : ℝ → ℝ := normalSteinSol (steinSmoothing a ε)
  let S_minus : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.univ.erase k, X j ω
  have hS_meas : AEMeasurable S_minus P := Finset.aemeasurable_fun_sum _ fun j _ ↦ hX_meas j
  let S_mk : Ω → ℝ := hS_meas.mk S_minus
  have hS_mk_meas : Measurable S_mk := hS_meas.measurable_mk
  have hS_ae : S_minus =ᵐ[P] S_mk := hS_meas.ae_eq_mk
  have hf'_cont : Continuous (deriv f) :=
    (contDiff_one_normalSteinSol (continuous_steinSmoothing hε)
      (integrable_steinSmoothing_gauss hε)).continuous_deriv le_rfl
  have hlhs_int : Integrable (fun ω ↦ |deriv f (S_minus ω + y) - deriv f (S_minus ω)|) P := by
    refine (integrable_const (4 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun ω ↦ ?_)
    · have hcm : Continuous (fun x : ℝ ↦ |deriv f (x + y) - deriv f x|) :=
        ((hf'_cont.comp (continuous_id.add continuous_const)).sub hf'_cont).abs
      exact (hcm.measurable.comp_aemeasurable hS_meas).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_abs]
      exact abs_deriv_steinSol_sub_le_four hε (S_minus ω + y) (S_minus ω)
  have hS_int : Integrable S_minus P :=
    integrable_finset_sum_fun _ fun j _ ↦ integrable_of_integrable_abs_cube (hX_meas j) (hX3 j)
  obtain ⟨hS_sq_int, hS_sq_eq⟩ := leave_one_out_sq_stats hX_meas hX_indep hX_mean hX3 k
  have hS_sq_le : ∫ ω, S_minus ω ^ 2 ∂P ≤ 1 := by
    rw [hS_sq_eq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k Finset.univ)
      fun j _ _ ↦ integral_nonneg fun ω ↦ sq_nonneg _).trans_eq hvar
  have hS_abs_le : ∫ ω, |S_minus ω| ∂P ≤ 1 :=
    integral_abs_le_one_of_integral_sq_le_one hS_int hS_sq_int hS_sq_le
  let g : ℝ → ℝ := Set.indicator (Set.Icc a (a + ε)) (fun _ ↦ (1 : ℝ))
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hprod_meas : Measurable (fun p : Ω × ℝ ↦ g (S_mk p.1 + p.2 * y)) :=
    (measurable_const.indicator measurableSet_Icc).comp
      ((hS_mk_meas.comp measurable_fst).add (measurable_snd.mul measurable_const))
  have hprod_int : Integrable (fun p : Ω × ℝ ↦ g (S_mk p.1 + p.2 * y)) (P.prod ν) := by
    refine (integrable_const (1 : ℝ)).mono' hprod_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
    exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
  have hI_ae : (fun ω ↦ ∫ s in (0 : ℝ)..1, g (S_minus ω + s * y)) =ᵐ[P]
      fun ω ↦ ∫ s, g (S_mk ω + s * y) ∂ν := by
    filter_upwards [hS_ae] with ω hω
    rw [hω, intervalIntegral.integral_of_le zero_le_one]
  have hI_int : Integrable (fun ω ↦ ∫ s in (0 : ℝ)..1, g (S_minus ω + s * y)) P :=
    hprod_int.integral_prod_left.congr hI_ae.symm
  have hI_bound : ∫ ω, (∫ s in (0 : ℝ)..1, g (S_minus ω + s * y)) ∂P ≤
      ε + 2 * berryEsseenDelta (n - 1) (2 * ρ) := by
    rw [integral_congr_ae hI_ae, integral_integral_swap hprod_int]
    have hinner : ∀ s : ℝ, ∫ ω, g (S_mk ω + s * y) ∂P ≤
        ε + 2 * berryEsseenDelta (n - 1) (2 * ρ) := fun s ↦ by
      have hm_set : MeasurableSet {ω | S_mk ω + s * y ∈ Set.Icc a (a + ε)} :=
        (hS_mk_meas.add measurable_const) measurableSet_Icc
      have hfun_eq : (fun ω ↦ g (S_mk ω + s * y)) =
          Set.indicator {ω | S_mk ω + s * y ∈ Set.Icc a (a + ε)} (1 : Ω → ℝ) := by
        ext ω; simp [g, Set.indicator_apply]
      rw [hfun_eq, integral_indicator_one hm_set]
      have hset_ae : ({ω | S_mk ω + s * y ∈ Set.Icc a (a + ε)} : Set Ω) =ᵐ[P]
          {ω | S_minus ω + s * y ∈ Set.Icc a (a + ε)} := by
        filter_upwards [hS_ae] with ω hω
        simp only [hω]
      have heq : P.real {ω | S_mk ω + s * y ∈ Set.Icc a (a + ε)} =
          P.real {ω | S_minus ω + s * y ∈ Set.Icc a (a + ε)} := by
        simp only [Measure.real, measure_congr hset_ae]
      rw [heq]
      exact leave_one_out_interval_prob_le hn hρ_nn hε hX_meas hX_indep hX_mean hX3
        hvar hρ hsq_half k y s
    calc
      ∫ s, (∫ ω, g (S_mk ω + s * y) ∂P) ∂ν
        ≤ ∫ _, (ε + 2 * berryEsseenDelta (n - 1) (2 * ρ)) ∂ν :=
          integral_mono hprod_int.integral_prod_right (integrable_const _) hinner
      _ = ε + 2 * berryEsseenDelta (n - 1) (2 * ρ) := by
          rw [integral_const, smul_eq_mul]
          have hvol : ν.real Set.univ = 1 := by simp [ν, Measure.real, Real.volume_Ioc]
          rw [hvol, one_mul]
  have h1S_int : Integrable (fun ω ↦ 1 + |S_minus ω|) P := (integrable_const (1 : ℝ)).add hS_int.abs
  have hrhs_int : Integrable (fun ω ↦ 4 * |y| *
      (1 + |S_minus ω| + ε⁻¹ * ∫ s in (0 : ℝ)..1, g (S_minus ω + s * y))) P :=
    (h1S_int.add (hI_int.const_mul ε⁻¹)).const_mul (4 * |y|)
  have hmono := integral_mono hlhs_int hrhs_int
    fun ω ↦ stein_deriv_increment_bound hε (S_minus ω) y
  have hrhs_eval :
      ∫ ω, 4 * |y| * (1 + |S_minus ω| + ε⁻¹ * ∫ s in (0 : ℝ)..1, g (S_minus ω + s * y)) ∂P =
      4 * |y| * (1 + (∫ ω, |S_minus ω| ∂P) +
        ε⁻¹ * ∫ ω, (∫ s in (0 : ℝ)..1, g (S_minus ω + s * y)) ∂P) := by
    rw [integral_const_mul, integral_add h1S_int (hI_int.const_mul ε⁻¹),
      integral_add (integrable_const (1 : ℝ)) hS_int.abs,
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hδ_nn : 0 ≤ berryEsseenDelta (n - 1) (2 * ρ) / ε :=
    div_nonneg (berryEsseenDelta_nonneg _ _) hε.le
  calc
    ∫ ω, |deriv f (S_minus ω + y) - deriv f (S_minus ω)| ∂P
      ≤ 4 * |y| * (1 + (∫ ω, |S_minus ω| ∂P) +
          ε⁻¹ * ∫ ω, (∫ s in (0 : ℝ)..1, g (S_minus ω + s * y)) ∂P) := by rwa [hrhs_eval] at hmono
    _ ≤ 4 * |y| * (1 + 1 + ε⁻¹ * (ε + 2 * berryEsseenDelta (n - 1) (2 * ρ))) := by gcongr
    _ = 4 * |y| * (3 + 2 * (berryEsseenDelta (n - 1) (2 * ρ) / ε)) := by
        have hεne : ε ≠ 0 := hε.ne'; field_simp; ring
    _ ≤ 4 * |y| * (3 + 3 * (berryEsseenDelta (n - 1) (2 * ρ) / ε)) := by gcongr; linarith
    _ = 12 * |y| * (1 + berryEsseenDelta (n - 1) (2 * ρ) / ε) := by ring

/-- **Averaged increment bound (`stein: lem: f' varies slowly`, explicit constant for `S_{m+1}`)**:
specialization of `stein_averaged_increment_bound_leave_one_out` to the prefix sum
`S_{m+1} = ∑ j : Fin (m + 1), X j.castSucc` of `m + 2` independent random variables. -/
theorem stein_averaged_increment_bound_explicit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ}
    {X : Fin (m + 2) → Ω → ℝ} {ρ a ε : ℝ} (hρ_nn : 0 ≤ ρ) (hε : 0 < ε)
    (hX_meas : ∀ j, AEMeasurable (X j) P) (hX_indep : iIndepFun X P)
    (hX_mean : ∀ j, ∫ ω, X j ω ∂P = 0)
    (hX3 : ∀ j, Integrable (fun ω ↦ |X j ω| ^ (3 : ℕ)) P)
    (hvar : ∑ j, ∫ ω, X j ω ^ 2 ∂P = 1)
    (hρ : ∑ j, ∫ ω, |X j ω| ^ (3 : ℕ) ∂P ≤ ρ ^ 3)
    (hsq_half : ∀ j, ∫ ω, X j ω ^ 2 ∂P ≤ 1 / 2) (y : ℝ) :
    ∫ ω, |deriv (normalSteinSol (steinSmoothing a ε))
        ((∑ j : Fin (m + 1), X j.castSucc ω) + y) -
        deriv (normalSteinSol (steinSmoothing a ε))
          (∑ j : Fin (m + 1), X j.castSucc ω)| ∂P ≤
      12 * |y| * (1 + berryEsseenDelta (m + 1) (2 * ρ) / ε) := by
  have hsum : ∀ ω, ∑ j ∈ Finset.univ.erase (Fin.last (m + 1)), X j ω =
      ∑ j : Fin (m + 1), X j.castSucc ω := fun ω ↦ by
    have h1 := Finset.add_sum_erase Finset.univ (fun j : Fin (m + 2) ↦ X j ω)
      (Finset.mem_univ (Fin.last (m + 1)))
    have h2 := Fin.sum_univ_castSucc (fun j : Fin (m + 2) ↦ X j ω)
    linarith
  have hbd := stein_averaged_increment_bound_leave_one_out (a := a) (hn := by omega)
    hρ_nn hε hX_meas hX_indep hX_mean hX3 hvar hρ hsq_half (Fin.last (m + 1)) y
  simpa [hsum] using hbd

/-- **Averaged increment bound (`stein: lem: f' varies slowly`, existential constant)**:
there exists an absolute constant `C > 0` such that the averaged increment bound holds for every
`m`, every sequence `X : Fin (m + 2) → Ω → ℝ` satisfying the variance-reduction hypotheses,
and every `a, ε > 0, y ∈ ℝ`. -/
theorem stein_averaged_increment_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {m : ℕ} {X : Fin (m + 2) → Ω → ℝ} {ρ a ε : ℝ},
        0 ≤ ρ → 0 < ε →
        (∀ j, AEMeasurable (X j) P) →
        iIndepFun X P →
        (∀ j, ∫ ω, X j ω ∂P = 0) →
        (∀ j, Integrable (fun ω ↦ |X j ω| ^ (3 : ℕ)) P) →
        (∑ j, ∫ ω, X j ω ^ 2 ∂P = 1) →
        (∑ j, ∫ ω, |X j ω| ^ (3 : ℕ) ∂P ≤ ρ ^ 3) →
        (∀ j, ∫ ω, X j ω ^ 2 ∂P ≤ 1 / 2) →
        ∀ y : ℝ,
          ∫ ω, |deriv (normalSteinSol (steinSmoothing a ε))
              ((∑ j : Fin (m + 1), X j.castSucc ω) + y) -
              deriv (normalSteinSol (steinSmoothing a ε))
                (∑ j : Fin (m + 1), X j.castSucc ω)| ∂P ≤
            C * |y| * (1 + berryEsseenDelta (m + 1) (2 * ρ) / ε) :=
  ⟨12, by norm_num, fun {_} [_] {_} [_] {_} {_} {_} {_} {_} hρ_nn hε hXm hXi hX0 hX3 hvar hρ
    hsq y ↦ stein_averaged_increment_bound_explicit hρ_nn hε hXm hXi hX0 hX3 hvar hρ hsq y⟩

/-! ### Section 11: Leave-one-out Stein expansion and Bolthausen's recurrence -/

private lemma stein_single_term_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n)
    {X : Fin n → Ω → ℝ} {ρ a ε : ℝ} (hρ_nn : 0 ≤ ρ) (hε : 0 < ε)
    (hX_meas : ∀ j, AEMeasurable (X j) P) (hX_indep : iIndepFun X P)
    (hX_mean : ∀ j, ∫ ω, X j ω ∂P = 0)
    (hX3 : ∀ j, Integrable (fun ω ↦ |X j ω| ^ (3 : ℕ)) P)
    (hvar : ∑ j, ∫ ω, X j ω ^ 2 ∂P = 1)
    (hρ : ∑ j, ∫ ω, |X j ω| ^ (3 : ℕ) ∂P ≤ ρ ^ 3)
    (hsq_half : ∀ j, ∫ ω, X j ω ^ 2 ∂P ≤ 1 / 2) (k : Fin n) :
    |∫ ω, X k ω * normalSteinSol (steinSmoothing a ε) (∑ j, X j ω) ∂P -
      (∫ ω, X k ω ^ 2 ∂P) *
        ∫ ω, deriv (normalSteinSol (steinSmoothing a ε)) (∑ j, X j ω) ∂P| ≤
      24 * (1 + berryEsseenDelta (n - 1) (2 * ρ) / ε) * ∫ ω, |X k ω| ^ (3 : ℕ) ∂P := by
  let h : ℝ → ℝ := steinSmoothing a ε
  let f : ℝ → ℝ := normalSteinSol h
  let S : Ω → ℝ := fun ω ↦ ∑ j, X j ω
  let S_minus : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.univ.erase k, X j ω
  set σsq : ℝ := ∫ ω, X k ω ^ 2 ∂P
  set L : ℝ := 12 * (1 + berryEsseenDelta (n - 1) (2 * ρ) / ε)
  have hL_nn : 0 ≤ L := by
    have : 0 ≤ berryEsseenDelta (n - 1) (2 * ρ) / ε :=
      div_nonneg (berryEsseenDelta_nonneg _ _) hε.le
    linarith
  have hσsq_nn : 0 ≤ σsq := integral_nonneg fun ω ↦ sq_nonneg _
  have hS_split : ∀ ω, S ω = S_minus ω + X k ω := fun ω ↦ by
    linarith [Finset.add_sum_erase Finset.univ (fun j ↦ X j ω) (Finset.mem_univ k)]
  have hS_meas : AEMeasurable S P := Finset.aemeasurable_fun_sum _ fun j _ ↦ hX_meas j
  have hS_minus_meas : AEMeasurable S_minus P := Finset.aemeasurable_fun_sum _ fun j _ ↦ hX_meas j
  have hcont : Continuous h := continuous_steinSmoothing hε
  have h01 : ∀ u, 0 ≤ h u ∧ h u ≤ 1 :=
    fun u ↦ ⟨steinSmoothing_nonneg hε u, steinSmoothing_le_one hε u⟩
  have hint_h : Integrable h (gaussianReal 0 1) := integrable_steinSmoothing_gauss hε
  have hC1 : ContDiff ℝ 1 f := contDiff_one_normalSteinSol hcont hint_h
  have hf_diff : Differentiable ℝ f := differentiable_normalSteinSol hcont hint_h
  have hf_cont : Continuous f := hC1.continuous
  have hf'_cont : Continuous (deriv f) := hC1.continuous_deriv le_rfl
  have hind_Sm_Xk : IndepFun S_minus (X k) P := by
    have h1 := hX_indep.indepFun_finsetSum_of_notMem₀ hX_meas (Finset.notMem_erase k Finset.univ)
    have hfun : (∑ j ∈ Finset.univ.erase k, X j) = S_minus := by ext ω; simp [S_minus]
    rwa [hfun] at h1
  have hind_Xk_Sm : IndepFun (X k) S_minus P := hind_Sm_Xk.symm
  have hXk_int : Integrable (X k) P := integrable_of_integrable_abs_cube (hX_meas k) (hX3 k)
  have hXk_sq_int : Integrable (fun ω ↦ X k ω ^ 2) P :=
    integrable_sq_of_integrable_abs_cube (hX_meas k) (hX3 k)
  have hint_Xk_fS : Integrable (fun ω ↦ X k ω * f (S ω)) P := by
    refine (hXk_int.abs.const_mul 2).mono'
      ((hX_meas k).aestronglyMeasurable.mul
        (hf_cont.measurable.comp_aemeasurable hS_meas).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [(stein_ode_solution_bounds hcont h01 (S ω)).1, abs_nonneg (X k ω)]
  have hint_Xk_fSm : Integrable (fun ω ↦ X k ω * f (S_minus ω)) P := by
    refine (hXk_int.abs.const_mul 2).mono'
      ((hX_meas k).aestronglyMeasurable.mul
        (hf_cont.measurable.comp_aemeasurable hS_minus_meas).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [(stein_ode_solution_bounds hcont h01 (S_minus ω)).1, abs_nonneg (X k ω)]
  have hint_Xk2_f'Sm : Integrable (fun ω ↦ X k ω ^ 2 * deriv f (S_minus ω)) P := by
    refine (hXk_sq_int.const_mul 2).mono'
      (((hX_meas k).pow_const 2).aestronglyMeasurable.mul
        (hf'_cont.measurable.comp_aemeasurable hS_minus_meas).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (X k ω))]
    nlinarith [(stein_ode_solution_bounds hcont h01 (S_minus ω)).2.2, sq_nonneg (X k ω)]
  have hint_f'S : Integrable (fun ω ↦ deriv f (S ω)) P :=
    (integrable_const (2 : ℝ)).mono'
      (hf'_cont.measurable.comp_aemeasurable hS_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (stein_ode_solution_bounds hcont h01 (S ω)).2.2)
  have hint_f'Sm : Integrable (fun ω ↦ deriv f (S_minus ω)) P :=
    (integrable_const (2 : ℝ)).mono'
      (hf'_cont.measurable.comp_aemeasurable hS_minus_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact (stein_ode_solution_bounds hcont h01 (S_minus ω)).2.2)
  have hzero_term : ∫ ω, X k ω * f (S_minus ω) ∂P = 0 := by
    have hmul := (hind_Xk_Sm.comp measurable_id hf_cont.measurable).integral_mul_eq_mul_integral
      (hX_meas k).aestronglyMeasurable
      (hf_cont.measurable.comp_aemeasurable hS_minus_meas).aestronglyMeasurable
    simpa [Pi.mul_apply, hX_mean k] using hmul
  have hdecouple : ∫ ω, X k ω ^ 2 * deriv f (S_minus ω) ∂P =
      σsq * ∫ ω, deriv f (S_minus ω) ∂P := by
    have hmul := (hind_Xk_Sm.comp (measurable_id.pow_const 2)
      hf'_cont.measurable).integral_mul_eq_mul_integral
      ((hX_meas k).pow_const 2).aestronglyMeasurable
      (hf'_cont.measurable.comp_aemeasurable hS_minus_meas).aestronglyMeasurable
    simpa [Pi.mul_apply, σsq] using hmul
  have hftc_pt : ∀ ω,
      X k ω * f (S ω) - X k ω * f (S_minus ω) - X k ω ^ 2 * deriv f (S_minus ω) =
        X k ω ^ 2 * ∫ t in (0 : ℝ)..1,
          (deriv f (S_minus ω + t * X k ω) - deriv f (S_minus ω)) := fun ω ↦ by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ f (S_minus ω + s * X k ω))
          (deriv f (S_minus ω + t * X k ω) * X k ω) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ S_minus ω + s * X k ω) (X k ω) t := by
        simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (X k ω)).const_add (S_minus ω)
      exact (hf_diff (S_minus ω + t * X k ω)).hasDerivAt.comp t hlin
    have hint_t : IntervalIntegrable (fun t : ℝ ↦ deriv f (S_minus ω + t * X k ω) * X k ω)
        volume 0 1 :=
      ((hf'_cont.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
        continuous_const).intervalIntegrable 0 1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_t
    simp only [one_mul, zero_mul, add_zero] at hftc
    rw [← hS_split ω, intervalIntegral.integral_mul_const] at hftc
    have hint_d : IntervalIntegrable (fun t : ℝ ↦ deriv f (S_minus ω + t * X k ω)) volume 0 1 :=
      (hf'_cont.comp (continuous_const.add (continuous_id.mul continuous_const))).intervalIntegrable
        0 1
    rw [intervalIntegral.integral_sub hint_d intervalIntegrable_const,
      intervalIntegral.integral_const]
    simp only [sub_zero, one_smul]
    have hmul : X k ω ^ 2 * ∫ t in (0 : ℝ)..1, deriv f (S_minus ω + t * X k ω) =
        X k ω * (f (S ω) - f (S_minus ω)) := by
      calc
        X k ω ^ 2 * ∫ t in (0 : ℝ)..1, deriv f (S_minus ω + t * X k ω)
          = X k ω * ((∫ t in (0 : ℝ)..1, deriv f (S_minus ω + t * X k ω)) * X k ω) := by ring
        _ = X k ω * (f (S ω) - f (S_minus ω)) := by rw [hftc]
    linarith
  have h12_int : Integrable (fun ω ↦ X k ω * f (S ω) - X k ω * f (S_minus ω)) P :=
    hint_Xk_fS.sub hint_Xk_fSm
  have hdecomp :
      ∫ ω, X k ω * f (S ω) ∂P - σsq * ∫ ω, deriv f (S ω) ∂P =
        (∫ ω, (X k ω * f (S ω) - X k ω * f (S_minus ω) - X k ω ^ 2 * deriv f (S_minus ω)) ∂P) +
        σsq * ∫ ω, (deriv f (S_minus ω) - deriv f (S ω)) ∂P := by
    rw [integral_sub h12_int hint_Xk2_f'Sm, integral_sub hint_Xk_fS hint_Xk_fSm,
      integral_sub hint_f'Sm hint_f'S, hzero_term, hdecouple]
    ring
  let μS : Measure ℝ := P.map S_minus
  let μk : Measure ℝ := P.map (X k)
  have hμS_prob : IsProbabilityMeasure μS := isProbabilityMeasure_map_of_aemeasurable hS_minus_meas
  have hμk_prob : IsProbabilityMeasure μk := isProbabilityMeasure_map_of_aemeasurable (hX_meas k)
  have hprod_map : P.map (fun ω ↦ (S_minus ω, X k ω)) = μS.prod μk :=
    (indepFun_iff_map_prod_eq_prod_map_map hS_minus_meas (hX_meas k)).mp hind_Sm_Xk
  have hpair_meas : AEMeasurable (fun ω ↦ (S_minus ω, X k ω)) P :=
    hS_minus_meas.prodMk (hX_meas k)
  have hinc_μS : ∀ y : ℝ, ∫ x, |deriv f (x + y) - deriv f x| ∂μS ≤ L * |y| := fun y ↦ by
    have hm : AEStronglyMeasurable (fun x : ℝ ↦ |deriv f (x + y) - deriv f x|) μS :=
      (((hf'_cont.comp (continuous_id.add continuous_const)).sub hf'_cont).abs).aestronglyMeasurable
    rw [integral_map hS_minus_meas hm]
    have hbd := stein_averaged_increment_bound_leave_one_out (a := a) hn hρ_nn hε hX_meas hX_indep
      hX_mean hX3 hvar hρ hsq_half k y
    exact hbd.trans_eq (by simp only [L]; ring)
  have hB_bound : σsq * ∫ ω, |deriv f (S_minus ω) - deriv f (S ω)| ∂P ≤
      L * ∫ ω, |X k ω| ^ (3 : ℕ) ∂P := by
    have hswap_abs : (fun ω ↦ |deriv f (S_minus ω) - deriv f (S ω)|) =
        fun ω ↦ |deriv f (S_minus ω + X k ω) - deriv f (S_minus ω)| := by
      ext ω; rw [hS_split ω, abs_sub_comm]
    rw [hswap_abs]
    let FB : ℝ × ℝ → ℝ := fun p ↦ |deriv f (p.1 + p.2) - deriv f p.1|
    have hFB_cont : Continuous FB :=
      ((hf'_cont.comp (continuous_fst.add continuous_snd)).sub (hf'_cont.comp continuous_fst)).abs
    have hFB_int : Integrable FB (μS.prod μk) :=
      (integrable_const (4 : ℝ)).mono' hFB_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs, abs_abs]; exact abs_deriv_steinSol_sub_le_four hε _ _)
    have hB_eq : ∫ ω, |deriv f (S_minus ω + X k ω) - deriv f (S_minus ω)| ∂P =
        ∫ y, (∫ x, |deriv f (x + y) - deriv f x| ∂μS) ∂μk := by
      rw [← integral_map hpair_meas hFB_cont.aestronglyMeasurable, hprod_map,
        integral_prod_symm FB hFB_int]
    have hμk_abs_int : Integrable (fun y : ℝ ↦ |y|) μk :=
      (integrable_map_measure continuous_abs.aestronglyMeasurable (hX_meas k)).mpr hXk_int.abs
    have hB_le1 : ∫ y, (∫ x, |deriv f (x + y) - deriv f x| ∂μS) ∂μk ≤ L * ∫ ω, |X k ω| ∂P := by
      calc
        ∫ y, (∫ x, |deriv f (x + y) - deriv f x| ∂μS) ∂μk
          ≤ ∫ y, L * |y| ∂μk :=
            integral_mono hFB_int.integral_prod_right (hμk_abs_int.const_mul L) hinc_μS
        _ = L * ∫ y, |y| ∂μk := integral_const_mul _ _
        _ = L * ∫ ω, |X k ω| ∂P := by
            rw [integral_map (hX_meas k) continuous_abs.aestronglyMeasurable]
    calc
      σsq * ∫ ω, |deriv f (S_minus ω + X k ω) - deriv f (S_minus ω)| ∂P
        = σsq * ∫ y, (∫ x, |deriv f (x + y) - deriv f x| ∂μS) ∂μk := by rw [hB_eq]
      _ ≤ σsq * (L * ∫ ω, |X k ω| ∂P) := mul_le_mul_of_nonneg_left hB_le1 hσsq_nn
      _ = L * (σsq * ∫ ω, |X k ω| ∂P) := by ring
      _ ≤ L * ∫ ω, |X k ω| ^ (3 : ℕ) ∂P :=
          mul_le_mul_of_nonneg_left
            (integral_sq_mul_integral_abs_le_integral_abs_cube (hX_meas k) (hX3 k)) hL_nn
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  let gA : ℝ × ℝ → ℝ := fun p ↦ ∫ t, |deriv f (p.1 + t * p.2) - deriv f p.1| ∂ν
  let FA : ℝ × ℝ → ℝ := fun p ↦ p.2 ^ 2 * gA p
  have hgA_meas : StronglyMeasurable gA := by
    have hcont3 : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
        |deriv f (q.1.1 + q.2 * q.1.2) - deriv f q.1.1|) :=
      ((hf'_cont.comp ((continuous_fst.comp continuous_fst).add
        (continuous_snd.mul (continuous_snd.comp continuous_fst)))).sub
        (hf'_cont.comp (continuous_fst.comp continuous_fst))).abs
    exact hcont3.stronglyMeasurable.integral_prod_right'
  have hFA_meas : StronglyMeasurable FA := (continuous_snd.pow 2).stronglyMeasurable.mul hgA_meas
  have hμk_sq_int : Integrable (fun y : ℝ ↦ y ^ 2) μk :=
    (integrable_map_measure (continuous_pow 2).aestronglyMeasurable (hX_meas k)).mpr hXk_sq_int
  have hcube_cont : Continuous (fun y : ℝ ↦ |y| ^ (3 : ℕ)) := continuous_abs.pow 3
  have hμk_cube_int : Integrable (fun y : ℝ ↦ |y| ^ (3 : ℕ)) μk :=
    (integrable_map_measure hcube_cont.aestronglyMeasurable (hX_meas k)).mpr (hX3 k)
  have hFA_int : Integrable FA (μS.prod μk) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ 4 * p.2 ^ 2) (μS.prod μk) :=
      (integrable_const (4 : ℝ) (μ := μS)).mul_prod hμk_sq_int
    refine hdom.mono' hFA_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    have hgA_nn : 0 ≤ gA p := integral_nonneg fun _ ↦ abs_nonneg _
    have hgA_le : gA p ≤ 4 := by
      have hint_t : Integrable (fun t : ℝ ↦ |deriv f (p.1 + t * p.2) - deriv f p.1|) ν :=
        (integrable_const (4 : ℝ)).mono'
          ((hf'_cont.comp (continuous_const.add (continuous_id.mul continuous_const))).sub
            continuous_const).abs.aestronglyMeasurable
          (Filter.Eventually.of_forall fun t ↦ by
            rw [Real.norm_eq_abs, abs_abs]; exact abs_deriv_steinSol_sub_le_four hε _ _)
      calc
        gA p ≤ ∫ _, (4 : ℝ) ∂ν :=
            integral_mono hint_t (integrable_const 4) fun t ↦ abs_deriv_steinSol_sub_le_four hε _ _
        _ = 4 := by
            rw [integral_const, smul_eq_mul]
            have hvol : ν.real Set.univ = 1 := by simp [ν, Measure.real, Real.volume_Ioc]
            rw [hvol, one_mul]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg p.2) hgA_nn)]
    nlinarith [sq_nonneg p.2]
  have hA_bound :
      |∫ ω, (X k ω * f (S ω) - X k ω * f (S_minus ω) - X k ω ^ 2 * deriv f (S_minus ω)) ∂P| ≤
        L * ∫ ω, |X k ω| ^ (3 : ℕ) ∂P := by
    have hFA_comp_int : Integrable (fun ω ↦ FA (S_minus ω, X k ω)) P :=
      (integrable_map_measure hFA_meas.aestronglyMeasurable hpair_meas).mp (by rwa [hprod_map])
    have hpt_le : ∀ ω,
        |X k ω * f (S ω) - X k ω * f (S_minus ω) - X k ω ^ 2 * deriv f (S_minus ω)| ≤
          FA (S_minus ω, X k ω) := fun ω ↦ by
      rw [hftc_pt ω, abs_mul, abs_of_nonneg (sq_nonneg (X k ω))]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      calc
        |∫ t in (0 : ℝ)..1, (deriv f (S_minus ω + t * X k ω) - deriv f (S_minus ω))|
          ≤ ∫ t in (0 : ℝ)..1, |deriv f (S_minus ω + t * X k ω) - deriv f (S_minus ω)| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ = gA (S_minus ω, X k ω) := intervalIntegral.integral_of_le zero_le_one
    have hA_eq : ∫ ω, FA (S_minus ω, X k ω) ∂P = ∫ y, (∫ x, FA (x, y) ∂μS) ∂μk := by
      rw [← integral_map hpair_meas hFA_meas.aestronglyMeasurable, hprod_map,
        integral_prod_symm FA hFA_int]
    have hinner_y : ∀ y : ℝ, ∫ x, FA (x, y) ∂μS ≤ L * |y| ^ (3 : ℕ) := fun y ↦ by
      rw [integral_const_mul (y ^ 2) (fun x ↦ gA (x, y))]
      have hprod_y_int : Integrable (fun q : ℝ × ℝ ↦ |deriv f (q.1 + q.2 * y) - deriv f q.1|)
          (μS.prod ν) :=
        (integrable_const (4 : ℝ)).mono'
          ((hf'_cont.comp (continuous_fst.add (continuous_snd.mul continuous_const))).sub
            (hf'_cont.comp continuous_fst)).abs.aestronglyMeasurable
          (Filter.Eventually.of_forall fun q ↦ by
            rw [Real.norm_eq_abs, abs_abs]; exact abs_deriv_steinSol_sub_le_four hε _ _)
      have hswap : ∫ x, gA (x, y) ∂μS =
          ∫ t, (∫ x, |deriv f (x + t * y) - deriv f x| ∂μS) ∂ν :=
        integral_integral_swap hprod_y_int
      have ht_le : ∫ t, (∫ x, |deriv f (x + t * y) - deriv f x| ∂μS) ∂ν ≤ L * |y| := by
        have hae_t : ∀ᵐ t ∂ν, ∫ x, |deriv f (x + t * y) - deriv f x| ∂μS ≤ L * |y| := by
          rw [ae_restrict_iff' measurableSet_Ioc]
          refine Filter.Eventually.of_forall fun t ht ↦ ?_
          have h2 : |t * y| ≤ |y| := by
            rw [abs_mul, abs_of_pos ht.1]; nlinarith [ht.2, abs_nonneg y]
          exact (hinc_μS (t * y)).trans (mul_le_mul_of_nonneg_left h2 hL_nn)
        calc
          ∫ t, (∫ x, |deriv f (x + t * y) - deriv f x| ∂μS) ∂ν
            ≤ ∫ _, (L * |y|) ∂ν :=
              integral_mono_ae hprod_y_int.integral_prod_right (integrable_const _) hae_t
          _ = L * |y| := by
              rw [integral_const, smul_eq_mul]
              have hvol : ν.real Set.univ = 1 := by simp [ν, Measure.real, Real.volume_Ioc]
              rw [hvol, one_mul]
      calc
        y ^ 2 * ∫ x, gA (x, y) ∂μS ≤ y ^ 2 * (L * |y|) :=
          mul_le_mul_of_nonneg_left (hswap ▸ ht_le) (sq_nonneg y)
        _ = L * (|y| ^ 2 * |y|) := by rw [sq_abs]; ring
        _ = L * |y| ^ (3 : ℕ) := by ring
    calc
      |∫ ω, (X k ω * f (S ω) - X k ω * f (S_minus ω) - X k ω ^ 2 * deriv f (S_minus ω)) ∂P|
        ≤ ∫ ω, |X k ω * f (S ω) - X k ω * f (S_minus ω) -
            X k ω ^ 2 * deriv f (S_minus ω)| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, FA (S_minus ω, X k ω) ∂P :=
          integral_mono (h12_int.sub hint_Xk2_f'Sm).abs hFA_comp_int hpt_le
      _ = ∫ y, (∫ x, FA (x, y) ∂μS) ∂μk := hA_eq
      _ ≤ ∫ y, L * |y| ^ (3 : ℕ) ∂μk :=
          integral_mono hFA_int.integral_prod_right (hμk_cube_int.const_mul L) hinner_y
      _ = L * ∫ y, |y| ^ (3 : ℕ) ∂μk := integral_const_mul _ _
      _ = L * ∫ ω, |X k ω| ^ (3 : ℕ) ∂P := by
          rw [integral_map (hX_meas k) hcube_cont.aestronglyMeasurable]
  calc
    |∫ ω, X k ω * f (S ω) ∂P - σsq * ∫ ω, deriv f (S ω) ∂P|
      = |(∫ ω, (X k ω * f (S ω) - X k ω * f (S_minus ω) - X k ω ^ 2 * deriv f (S_minus ω)) ∂P) +
          σsq * ∫ ω, (deriv f (S_minus ω) - deriv f (S ω)) ∂P| := by rw [hdecomp]
    _ ≤ |∫ ω, (X k ω * f (S ω) - X k ω * f (S_minus ω) - X k ω ^ 2 * deriv f (S_minus ω)) ∂P| +
          |σsq * ∫ ω, (deriv f (S_minus ω) - deriv f (S ω)) ∂P| := abs_add_le _ _
    _ = |∫ ω, (X k ω * f (S ω) - X k ω * f (S_minus ω) - X k ω ^ 2 * deriv f (S_minus ω)) ∂P| +
          σsq * |∫ ω, (deriv f (S_minus ω) - deriv f (S ω)) ∂P| := by
        rw [abs_mul, abs_of_nonneg hσsq_nn]
    _ ≤ |∫ ω, (X k ω * f (S ω) - X k ω * f (S_minus ω) - X k ω ^ 2 * deriv f (S_minus ω)) ∂P| +
          σsq * ∫ ω, |deriv f (S_minus ω) - deriv f (S ω)| ∂P := by
        gcongr; exact abs_integral_le_integral_abs
    _ ≤ L * ∫ ω, |X k ω| ^ (3 : ℕ) ∂P + L * ∫ ω, |X k ω| ^ (3 : ℕ) ∂P :=
        add_le_add hA_bound hB_bound
    _ = 24 * (1 + berryEsseenDelta (n - 1) (2 * ρ) / ε) * ∫ ω, |X k ω| ^ (3 : ℕ) ∂P := by
        simp only [L]; ring

/-- **Key Stein expansion bound (Section 11)**:
for independent zero-mean random variables `X_0, …, X_{n-1}` (`n ≥ 2`) with unit total variance,
third-moment sum `≤ ρ^3`, and individual variances `≤ 1/2`, the canonical solution
`f = normalSteinSol (steinSmoothing a ε)` satisfies
`|𝔼[S_n f(S_n)] - 𝔼[f'(S_n)]| ≤ 24 ρ^3 (1 + δ_{n-1}(2ρ) / ε)`. -/
theorem stein_diff_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} (hn : 2 ≤ n)
    {X : Fin n → Ω → ℝ} {ρ a ε : ℝ} (hρ_nn : 0 ≤ ρ) (hε : 0 < ε)
    (hX_meas : ∀ j, AEMeasurable (X j) P) (hX_indep : iIndepFun X P)
    (hX_mean : ∀ j, ∫ ω, X j ω ∂P = 0)
    (hX3 : ∀ j, Integrable (fun ω ↦ |X j ω| ^ (3 : ℕ)) P)
    (hvar : ∑ j, ∫ ω, X j ω ^ 2 ∂P = 1)
    (hρ : ∑ j, ∫ ω, |X j ω| ^ (3 : ℕ) ∂P ≤ ρ ^ 3)
    (hsq_half : ∀ j, ∫ ω, X j ω ^ 2 ∂P ≤ 1 / 2) :
    |∫ ω, (∑ k, X k ω) * normalSteinSol (steinSmoothing a ε) (∑ k, X k ω) ∂P -
      ∫ ω, deriv (normalSteinSol (steinSmoothing a ε)) (∑ k, X k ω) ∂P| ≤
      24 * ρ ^ 3 * (1 + berryEsseenDelta (n - 1) (2 * ρ) / ε) := by
  let h : ℝ → ℝ := steinSmoothing a ε
  let f : ℝ → ℝ := normalSteinSol h
  let S : Ω → ℝ := fun ω ↦ ∑ k, X k ω
  have hS_meas : AEMeasurable S P := Finset.aemeasurable_fun_sum _ fun j _ ↦ hX_meas j
  have hcont : Continuous h := continuous_steinSmoothing hε
  have h01 : ∀ u, 0 ≤ h u ∧ h u ≤ 1 :=
    fun u ↦ ⟨steinSmoothing_nonneg hε u, steinSmoothing_le_one hε u⟩
  have hf_cont : Continuous f :=
    (contDiff_one_normalSteinSol hcont (integrable_steinSmoothing_gauss hε)).continuous
  have hint_term : ∀ k : Fin n, Integrable (fun ω ↦ X k ω * f (S ω)) P := fun k ↦ by
    refine ((integrable_of_integrable_abs_cube (hX_meas k) (hX3 k)).abs.const_mul 2).mono'
      ((hX_meas k).aestronglyMeasurable.mul
        (hf_cont.measurable.comp_aemeasurable hS_meas).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [(stein_ode_solution_bounds hcont h01 (S ω)).1, abs_nonneg (X k ω)]
  have hsum_int : ∫ ω, S ω * f (S ω) ∂P = ∑ k, ∫ ω, X k ω * f (S ω) ∂P := by
    have hfun : (fun ω ↦ S ω * f (S ω)) = fun ω ↦ ∑ k, X k ω * f (S ω) := by
      ext ω; simp [S, Finset.sum_mul]
    rw [hfun, integral_finset_sum_fun _ fun k _ ↦ hint_term k]
  have hdiff_eq : ∫ ω, S ω * f (S ω) ∂P - ∫ ω, deriv f (S ω) ∂P =
      ∑ k, (∫ ω, X k ω * f (S ω) ∂P - (∫ ω, X k ω ^ 2 ∂P) * ∫ ω, deriv f (S ω) ∂P) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hvar, one_mul, hsum_int]
  have hfac_nn : 0 ≤ 24 * (1 + berryEsseenDelta (n - 1) (2 * ρ) / ε) := by
    have : 0 ≤ berryEsseenDelta (n - 1) (2 * ρ) / ε :=
      div_nonneg (berryEsseenDelta_nonneg _ _) hε.le
    linarith
  calc
    |∫ ω, S ω * f (S ω) ∂P - ∫ ω, deriv f (S ω) ∂P|
      = |∑ k, (∫ ω, X k ω * f (S ω) ∂P - (∫ ω, X k ω ^ 2 ∂P) * ∫ ω, deriv f (S ω) ∂P)| := by
        rw [hdiff_eq]
    _ ≤ ∑ k, |∫ ω, X k ω * f (S ω) ∂P - (∫ ω, X k ω ^ 2 ∂P) * ∫ ω, deriv f (S ω) ∂P| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, 24 * (1 + berryEsseenDelta (n - 1) (2 * ρ) / ε) * ∫ ω, |X k ω| ^ (3 : ℕ) ∂P :=
        Finset.sum_le_sum fun k _ ↦
          stein_single_term_bound hn hρ_nn hε hX_meas hX_indep hX_mean hX3 hvar hρ hsq_half k
    _ = 24 * (1 + berryEsseenDelta (n - 1) (2 * ρ) / ε) * ∑ k, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P := by
        rw [← Finset.mul_sum]
    _ ≤ 24 * (1 + berryEsseenDelta (n - 1) (2 * ρ) / ε) * ρ ^ 3 :=
        mul_le_mul_of_nonneg_left hρ hfac_nn
    _ = 24 * ρ ^ 3 * (1 + berryEsseenDelta (n - 1) (2 * ρ) / ε) := by ring

/-- **Bolthausen's inductive recurrence for `δ_n(ρ)` (Section 11)**:
for all `n ≥ 2`, `ρ > 0`, and `ε > 0`,
`δ_n(ρ) ≤ 24 ρ^3 (1 + δ_{n-1}(2ρ) / ε) + 24 ε`. -/
theorem berryEsseenDelta_recurrence {n : ℕ} (hn : 2 ≤ n) {ρ ε : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε) :
    berryEsseenDelta n ρ ≤
      24 * ρ ^ 3 * (1 + berryEsseenDelta (n - 1) (2 * ρ) / ε) + 24 * ε := by
  have hδ_nn : 0 ≤ berryEsseenDelta (n - 1) (2 * ρ) / ε :=
    div_nonneg (berryEsseenDelta_nonneg _ _) hε.le
  have hB_nn : 0 ≤ 24 * ρ ^ 3 * (1 + berryEsseenDelta (n - 1) (2 * ρ) / ε) + 24 * ε := by
    positivity
  refine berryEsseenDelta_le_of_forall hB_nn ?_
  intro Ω _ P _ X hX_meas hX_indep hX_mean hX3 hvar hρ_le
  by_cases hhalf : ∀ j, ∫ ω, X j ω ^ 2 ∂P ≤ 1 / 2
  · let S : Ω → ℝ := fun ω ↦ ∑ k, X k ω
    have hS_meas : AEMeasurable S P := Finset.aemeasurable_fun_sum _ fun j _ ↦ hX_meas j
    have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
      ⟨aemeasurable_id, Measure.map_id⟩
    have _instPDF : HasPDF (id : ℝ → ℝ) (gaussianReal 0 1) volume :=
      TauCeti.Probability.hasPDF_of_hasLaw_gaussianReal one_ne_zero hlaw
    have hM_nn : 0 ≤ (√(2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hM : ∀ᵐ y ∂volume,
        pdf (id : ℝ → ℝ) (gaussianReal 0 1) volume y ≤ ENNReal.ofReal (√(2 * Real.pi))⁻¹ := by
      filter_upwards [TauCeti.Probability.pdf_eq_gaussianPDF_of_hasLaw_gaussianReal hlaw] with y hy
      rw [hy, gaussianPDF]
      apply ENNReal.ofReal_le_ofReal
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      calc
        (√(2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2)
          ≤ (√(2 * Real.pi))⁻¹ * 1 := by
            gcongr; exact Real.exp_le_one_iff.mpr (by nlinarith)
        _ = (√(2 * Real.pi))⁻¹ := mul_one _
    have hsmooth := stein_smoothing_lemma (X := S) (Y := id) hS_meas hM_nn hM hε
    have hsup_le :
        sSup (Set.range fun a : ℝ ↦
          |∫ ω, steinSmoothing a ε (S ω) ∂P - ∫ x, steinSmoothing a ε x ∂(gaussianReal 0 1)|) ≤
        24 * ρ ^ 3 * (1 + berryEsseenDelta (n - 1) (2 * ρ) / ε) := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨a, rfl⟩
      dsimp only
      let h : ℝ → ℝ := steinSmoothing a ε
      let f : ℝ → ℝ := normalSteinSol h
      have hcont : Continuous h := continuous_steinSmoothing hε
      have h01 : ∀ u, 0 ≤ h u ∧ h u ≤ 1 := fun u ↦
        ⟨steinSmoothing_nonneg hε u, steinSmoothing_le_one hε u⟩
      have hint_h : Integrable h (gaussianReal 0 1) := integrable_steinSmoothing_gauss hε
      have hC1 : ContDiff ℝ 1 f := contDiff_one_normalSteinSol hcont hint_h
      have hint_hS : Integrable (fun ω ↦ h (S ω)) P :=
        (integrable_const (1 : ℝ)).mono'
          (hcont.measurable.comp_aemeasurable hS_meas).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (h01 (S ω)).1]; exact (h01 (S ω)).2)
      have hint_f'S : Integrable (fun ω ↦ deriv f (S ω)) P :=
        (integrable_const (2 : ℝ)).mono'
          ((hC1.continuous_deriv le_rfl).measurable.comp_aemeasurable hS_meas).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; exact (stein_ode_solution_bounds hcont h01 (S ω)).2.2)
      have hint_SfS : Integrable (fun ω ↦ S ω * f (S ω)) P :=
        (integrable_const (1 : ℝ)).mono'
          ((continuous_id.mul hC1.continuous).measurable.comp_aemeasurable
            hS_meas).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs]; exact (stein_ode_solution_bounds hcont h01 (S ω)).2.1)
      have hode_int : ∫ ω, h (S ω) ∂P - ∫ z, h z ∂(gaussianReal 0 1) =
          ∫ ω, deriv f (S ω) ∂P - ∫ ω, S ω * f (S ω) ∂P := by
        have hpt : (fun ω ↦ deriv f (S ω) - S ω * f (S ω)) =
            fun ω ↦ h (S ω) - ∫ z, h z ∂(gaussianReal 0 1) := by
          ext ω; exact stein_ode_solution_solves hcont hint_h (S ω)
        have hint_eq := congrArg (fun g : Ω → ℝ ↦ ∫ ω, g ω ∂P) hpt
        rw [integral_sub hint_f'S hint_SfS, integral_sub hint_hS (integrable_const _),
          integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_eq
        exact hint_eq.symm
      rw [hode_int, abs_sub_comm]
      exact stein_diff_bound hn hρ.le hε hX_meas hX_indep hX_mean hX3 hvar hρ_le hhalf
    have hM_le : (√(2 * Real.pi))⁻¹ ≤ 24 := by
      have hinv : (√(2 * Real.pi))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three]))
      linarith
    calc
      sSup (Set.range fun a : ℝ ↦
          |P.real {ω | S ω ≤ a} - (gaussianReal 0 1).real (Set.Iic a)|)
        ≤ sSup (Set.range fun a : ℝ ↦
            |∫ ω, steinSmoothing a ε (S ω) ∂P - ∫ x, steinSmoothing a ε x ∂(gaussianReal 0 1)|) +
          (√(2 * Real.pi))⁻¹ * ε := hsmooth
      _ ≤ 24 * ρ ^ 3 * (1 + berryEsseenDelta (n - 1) (2 * ρ) / ε) + 24 * ε :=
          add_le_add hsup_le (mul_le_mul_of_nonneg_right hM_le hε.le)
  · push Not at hhalf
    obtain ⟨k, hk⟩ := hhalf
    have hcube_gt := sum_abs_cube_gt_one_third_of_sq_gt_half hX_meas hX3 hk
    have hks_le_one : sSup (Set.range fun a : ℝ ↦
        |P.real {ω | (∑ k, X k ω) ≤ a} - (gaussianReal 0 1).real (Set.Iic a)|) ≤ 1 :=
      csSup_le (Set.range_nonempty _) (by
        rintro _ ⟨a, rfl⟩; exact ksDist_pointwise_le_one' P (fun ω ↦ ∑ k, X k ω) a)
    have h24_ge : (1 : ℝ) ≤ 24 * ρ ^ 3 := by linarith
    have hprod_ge : 24 * ρ ^ 3 ≤ 24 * ρ ^ 3 * (1 + berryEsseenDelta (n - 1) (2 * ρ) / ε) := by
      nlinarith [pow_nonneg hρ.le 3]
    linarith

/-- Explicit absolute constant `28920` in the Stein's-method Berry--Esseen bound. -/
def steinBerryEsseenConst : ℝ := 28920

/-- Definitional unfolding of `steinBerryEsseenConst`. -/
lemma steinBerryEsseenConst_def : steinBerryEsseenConst = 28920 := by
  rw [steinBerryEsseenConst]

/-- Positivity of `steinBerryEsseenConst`. -/
lemma steinBerryEsseenConst_pos : 0 < steinBerryEsseenConst := by
  rw [steinBerryEsseenConst_def]; norm_num

private lemma berryEsseenDelta_zero_rho (n : ℕ) : berryEsseenDelta n 0 = 0 := by
  refine le_antisymm ?_ (berryEsseenDelta_nonneg n 0)
  refine berryEsseenDelta_le_of_forall le_rfl ?_
  intro Ω _ P _ X hX_meas _ _ hX3 hvar hρ
  rw [zero_pow (by norm_num : 3 ≠ 0)] at hρ
  have hsum_nn : 0 ≤ ∑ k, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P :=
    Finset.sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) 3
  have hsum0 : ∑ k, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P = 0 := le_antisymm hρ hsum_nn
  have heach3 : ∀ k, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P = 0 := fun k ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) 3).mp hsum0 k (Finset.mem_univ k)
  have heach2 : ∀ k, ∫ ω, X k ω ^ 2 ∂P = 0 := fun k ↦ by
    have hlyap := integral_sq_cube_le_integral_abs_cube_sq (hX_meas k) (hX3 k)
    rw [heach3 k, zero_pow two_ne_zero] at hlyap
    have hnn : 0 ≤ ∫ ω, X k ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    have hpow0 : (∫ ω, X k ω ^ 2 ∂P) ^ 3 = 0 := le_antisymm hlyap (pow_nonneg hnn 3)
    exact ((pow_eq_zero_iff' (n := 3) (a := ∫ ω, X k ω ^ 2 ∂P)).mp hpow0).1
  have hvar0 : ∑ k, ∫ ω, X k ω ^ 2 ∂P = 0 := Finset.sum_eq_zero fun k _ ↦ heach2 k
  linarith

/-- **Closed-form Berry--Esseen bound on `δ_n(ρ)` (Section 11)**:
for all `n : ℕ` and `ρ ≥ 0`, `δ_n(ρ) ≤ steinBerryEsseenConst * ρ^3`. -/
theorem berryEsseenDelta_le (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    berryEsseenDelta n ρ ≤ steinBerryEsseenConst * ρ ^ 3 := by
  induction n generalizing ρ with
  | zero =>
    rw [berryEsseenDelta_zero]
    exact mul_nonneg steinBerryEsseenConst_pos.le (pow_nonneg hρ 3)
  | succ m ih =>
    cases m with
    | zero =>
      calc
        berryEsseenDelta 1 ρ ≤ ρ ^ 3 := berryEsseenDelta_one_le hρ
        _ ≤ steinBerryEsseenConst * ρ ^ 3 := by
            rw [steinBerryEsseenConst_def]; nlinarith [pow_nonneg hρ 3]
    | succ k =>
      rcases eq_or_lt_of_le hρ with rfl | hρ_pos
      · rw [berryEsseenDelta_zero_rho, zero_pow (by norm_num : 3 ≠ 0), mul_zero]
      · set ε : ℝ := 240 * ρ ^ 3
        have hε_pos : 0 < ε := by positivity
        have hrec := berryEsseenDelta_recurrence (n := k + 2) (by omega) hρ_pos hε_pos
        have hih : berryEsseenDelta (k + 1) (2 * ρ) ≤ steinBerryEsseenConst * (2 * ρ) ^ 3 :=
          ih (by linarith)
        have hstep : 24 * ρ ^ 3 * (1 + berryEsseenDelta (k + 1) (2 * ρ) / ε) + 24 * ε ≤
            24 * ρ ^ 3 * (1 + (steinBerryEsseenConst * (2 * ρ) ^ 3) / ε) + 24 * ε := by gcongr
        have halg : 24 * ρ ^ 3 * (1 + (steinBerryEsseenConst * (2 * ρ) ^ 3) / ε) + 24 * ε =
            steinBerryEsseenConst * ρ ^ 3 := by
          have hρ3_ne : ρ ^ 3 ≠ 0 := pow_ne_zero 3 hρ_pos.ne'
          simp only [ε, steinBerryEsseenConst_def]; field_simp; ring
        exact (hrec.trans hstep).trans_eq halg

/-! ### Theorem 1 (`thm: berry-esseen`): Independent Stein's-method proof -/

/-- **Berry--Esseen theorem on `Fin n` (Part II, Stein's method)**:
for independent mean-zero random variables `X_0, …, X_{n-1}` whose sum has variance `1` and finite
third moments, and any standard normal random variable `G`,
`sup_{a ∈ ℝ} |P(∑_k X_k ≤ a) - P'(G ≤ a)| ≤ steinBerryEsseenConst * ∑_k 𝔼[|X_k|^3]`. -/
theorem stein_berryEsseen_fin {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → ℝ} {G : Ω' → ℝ}
    (hX_meas : ∀ k, AEMeasurable (X k) P) (hX_indep : iIndepFun X P)
    (hX_mean : ∀ k, ∫ ω, X k ω ∂P = 0)
    (hX3 : ∀ k, Integrable (fun ω ↦ |X k ω| ^ (3 : ℕ)) P)
    (hvar : Var[fun ω ↦ ∑ k, X k ω; P] = 1) (hG : HasLaw G (gaussianReal 0 1) P') :
    sSup (Set.range fun a : ℝ ↦
        |P.real {ω | (∑ k, X k ω) ≤ a} - P'.real {ω' | G ω' ≤ a}|) ≤
      steinBerryEsseenConst * ∑ k, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P := by
  have hvar_sum : ∑ k, ∫ ω, X k ω ^ 2 ∂P = 1 :=
    sum_integral_sq_eq_one_of_variance_sum_fin hX_meas hX_indep hX_mean hX3 hvar
  set L : ℝ := ∑ k, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P
  have hL_nn : 0 ≤ L :=
    Finset.sum_nonneg fun k _ ↦ integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) 3
  set ρ : ℝ := L ^ ((1 : ℝ) / 3)
  have hρ_nn : 0 ≤ ρ := Real.rpow_nonneg hL_nn _
  have hρ_cube : ρ ^ 3 = L := by
    rw [← Real.rpow_natCast ρ 3, ← Real.rpow_mul hL_nn]; norm_num
  have hG_cdf : ∀ a : ℝ, P'.real {ω' | G ω' ≤ a} = (gaussianReal 0 1).real (Set.Iic a) := fun a ↦ by
    change (P' (G ⁻¹' Set.Iic a)).toReal = ((gaussianReal 0 1) (Set.Iic a)).toReal
    rw [← hG.map_eq, Measure.map_apply_of_aemeasurable hG.aemeasurable measurableSet_Iic]
  simp_rw [hG_cdf]
  calc
    sSup (Set.range fun a : ℝ ↦
        |P.real {ω | (∑ k, X k ω) ≤ a} - (gaussianReal 0 1).real (Set.Iic a)|)
      ≤ berryEsseenDelta n ρ :=
        ksDist_le_berryEsseenDelta hX_meas hX_indep hX_mean hX3 hvar_sum hρ_cube.ge
    _ ≤ steinBerryEsseenConst * ρ ^ 3 := berryEsseenDelta_le n hρ_nn
    _ = steinBerryEsseenConst * L := by rw [hρ_cube]

/-- **Berry--Esseen theorem (`thm: berry-esseen`, explicit constant via Stein's method)**:
for independent mean-zero random variables `X_0, …, X_{n-1}` on `(Ω, P)` whose sum
`S_n = ∑_{k < n} X_k` has variance `1` and finite third moments `𝔼[|X_k|^3] < ∞`, and any
standard normal random variable `G` on `(Ω', P')`,
`sup_{a ∈ ℝ} |P(S_n ≤ a) - P'(G ≤ a)| ≤ steinBerryEsseenConst * ∑_{k < n} 𝔼[|X_k|^3]`. -/
theorem stein_berryEsseen_explicit {Ω : Type*} {Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P]
    {n : ℕ} {X : ℕ → Ω → ℝ} {G : Ω' → ℝ}
    (hX_meas : ∀ k ∈ Finset.range n, AEMeasurable (X k) P)
    (hX_indep : iIndepFun ((Finset.range n).restrict X) P)
    (hX_mean : ∀ k ∈ Finset.range n, ∫ ω, X k ω ∂P = 0)
    (hX3 : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ |X k ω| ^ (3 : ℕ)) P)
    (hvar : Var[fun ω ↦ ∑ k ∈ Finset.range n, X k ω; P] = 1)
    (hG : HasLaw G (gaussianReal 0 1) P') :
    sSup (Set.range fun a : ℝ ↦
        |P.real {ω | (∑ k ∈ Finset.range n, X k ω) ≤ a} - P'.real {ω' | G ω' ≤ a}|) ≤
      steinBerryEsseenConst * ∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P := by
  let ι : Fin n → {k : ℕ // k ∈ Finset.range n} := fun k ↦ ⟨k.1, Finset.mem_range.mpr k.2⟩
  have hι_inj : Function.Injective ι := fun i j hij ↦ Fin.ext (congrArg Subtype.val hij)
  have hsum_eq : ∀ ω, ∑ k : Fin n, X k.1 ω = ∑ k ∈ Finset.range n, X k ω :=
    fun ω ↦ Fin.sum_univ_eq_sum_range (fun k ↦ X k ω) n
  have hvar' : Var[fun ω ↦ ∑ k : Fin n, X k.1 ω; P] = 1 := by
    have hfun : (fun ω ↦ ∑ k : Fin n, X k.1 ω) = fun ω ↦ ∑ k ∈ Finset.range n, X k ω :=
      funext hsum_eq
    rw [hfun]; exact hvar
  have hcube_eq : ∑ k : Fin n, ∫ ω, |X k.1 ω| ^ (3 : ℕ) ∂P =
      ∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P :=
    Fin.sum_univ_eq_sum_range (fun k ↦ ∫ ω, |X k ω| ^ (3 : ℕ) ∂P) n
  have hfin := stein_berryEsseen_fin (X := fun k : Fin n ↦ X k.1)
    (fun k ↦ hX_meas k.1 (Finset.mem_range.mpr k.2)) (hX_indep.precomp hι_inj)
    (fun k ↦ hX_mean k.1 (Finset.mem_range.mpr k.2))
    (fun k ↦ hX3 k.1 (Finset.mem_range.mpr k.2)) hvar' hG
  simpa only [hsum_eq, hcube_eq] using hfin

/-- **Berry--Esseen theorem (`thm: berry-esseen`, existential form via Stein's method)**:
there exists an absolute constant `C > 0` such that for any independent zero-mean random
variables `X_0, …, X_{n-1}` whose sum has variance `1` and finite third moments, and any
standard normal random variable `G`,
`sup_{a ∈ ℝ} |P(S_n ≤ a) - P'(G ≤ a)| ≤ C * ∑_{k < n} 𝔼[|X_k|^3]`. -/
theorem stein_berryEsseen :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} {Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
        {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
        {n : ℕ} {X : ℕ → Ω → ℝ} {G : Ω' → ℝ},
        (∀ k ∈ Finset.range n, AEMeasurable (X k) P) →
        iIndepFun ((Finset.range n).restrict X) P →
        (∀ k ∈ Finset.range n, ∫ ω, X k ω ∂P = 0) →
        (∀ k ∈ Finset.range n, Integrable (fun ω ↦ |X k ω| ^ (3 : ℕ)) P) →
        Var[fun ω ↦ ∑ k ∈ Finset.range n, X k ω; P] = 1 →
        HasLaw G (gaussianReal 0 1) P' →
        sSup (Set.range fun a : ℝ ↦
            |P.real {ω | (∑ k ∈ Finset.range n, X k ω) ≤ a} - P'.real {ω' | G ω' ≤ a}|) ≤
          C * ∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P :=
  ⟨steinBerryEsseenConst, steinBerryEsseenConst_pos,
    fun {_} {_} [_] [_] {_} {_} [_] [_] {_} {_} {_} hXm hXi hX0 hX3 hvar hG ↦
      stein_berryEsseen_explicit hXm hXi hX0 hX3 hvar hG⟩

/-! ### Non-vacuity witnesses on scaled Rademacher sums -/

private def rademacherBoolMeasure : Measure Bool :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac true) + ((1 / 2 : ℝ≥0∞) • Measure.dirac false)

private lemma isProbabilityMeasure_rademacherBool : IsProbabilityMeasure rademacherBoolMeasure := by
  refine ⟨?_⟩
  have hsum : rademacherBoolMeasure Set.univ = 2 * (2 : ℝ≥0∞)⁻¹ := by
    simp [rademacherBoolMeasure, two_mul]
  rw [hsum, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private lemma integral_rademacherBool (f : Bool → ℝ) :
    ∫ b, f b ∂rademacherBoolMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    ⟨by rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ]; simp⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    ⟨by rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ]; simp⟩
  rw [rademacherBoolMeasure, integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

private lemma integral_eval_pi_rademacher {n : ℕ} (j : Fin n) (g : Bool → ℝ) :
    let _ : IsProbabilityMeasure rademacherBoolMeasure := isProbabilityMeasure_rademacherBool
    ∫ ω : Fin n → Bool, g (ω j) ∂(Measure.pi fun _ : Fin n ↦ rademacherBoolMeasure) =
      ∫ b, g b ∂rademacherBoolMeasure := by
  have : IsProbabilityMeasure rademacherBoolMeasure := isProbabilityMeasure_rademacherBool
  have hmp := measurePreserving_eval (fun _ : Fin n ↦ rademacherBoolMeasure) j
  calc
    ∫ ω : Fin n → Bool, g (ω j) ∂(Measure.pi fun _ : Fin n ↦ rademacherBoolMeasure)
      = ∫ b, g b ∂((Measure.pi fun _ : Fin n ↦ rademacherBoolMeasure).map (Function.eval j)) :=
        (integral_map (measurable_pi_apply j).aemeasurable
          (measurable_of_countable g).aestronglyMeasurable).symm
    _ = ∫ b, g b ∂rademacherBoolMeasure := by rw [hmp.map_eq]

/-- Non-vacuity witness for `stein_averaged_increment_bound_explicit` on `2` independent
Rademacher random variables scaled by `1 / √2` (`E[X_k^2] = 1/2`, `ρ = 1`, `a = 0`, `ε = 1`,
`y = 1`). -/
theorem stein_averaged_increment_witness :
    ∃ (P : Measure (Fin 2 → Bool)) (_ : IsProbabilityMeasure P)
      (X : Fin 2 → (Fin 2 → Bool) → ℝ),
      (∀ j, AEMeasurable (X j) P) ∧
      iIndepFun X P ∧
      (∀ j, ∫ ω, X j ω ∂P = 0) ∧
      (∀ j, Integrable (fun ω ↦ |X j ω| ^ (3 : ℕ)) P) ∧
      (∑ j, ∫ ω, X j ω ^ 2 ∂P = 1) ∧
      (∑ j, ∫ ω, |X j ω| ^ (3 : ℕ) ∂P ≤ (1 : ℝ) ^ 3) ∧
      (∀ j, ∫ ω, X j ω ^ 2 ∂P ≤ 1 / 2) ∧
      ∫ ω, |deriv (normalSteinSol (steinSmoothing 0 1))
          ((∑ j : Fin 1, X j.castSucc ω) + 1) -
          deriv (normalSteinSol (steinSmoothing 0 1))
            (∑ j : Fin 1, X j.castSucc ω)| ∂P ≤
        12 * |(1 : ℝ)| * (1 + berryEsseenDelta 1 (2 * 1) / 1) := by
  have : IsProbabilityMeasure rademacherBoolMeasure := isProbabilityMeasure_rademacherBool
  let P : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ rademacherBoolMeasure)
  let r : Bool → ℝ := fun b ↦ (if b then (1 : ℝ) else -1) / √2
  let X : Fin 2 → (Fin 2 → Bool) → ℝ := fun j ω ↦ r (ω j)
  have hX_meas : ∀ j, AEMeasurable (X j) P := fun _ ↦ (measurable_of_countable _).aemeasurable
  have hX_indep : iIndepFun X P :=
    iIndepFun_pi (μ := fun _ : Fin 2 ↦ rademacherBoolMeasure) (X := fun _ ↦ r)
      fun _ ↦ (measurable_of_countable _).aemeasurable
  have hX_mean : ∀ j, ∫ ω, X j ω ∂P = 0 := fun j ↦ by
    rw [integral_eval_pi_rademacher j r, integral_rademacherBool]
    simp [r]; ring
  have hX3 : ∀ j, Integrable (fun ω ↦ |X j ω| ^ (3 : ℕ)) P := fun _ ↦ Integrable.of_finite
  have hsq_j : ∀ j, ∫ ω, X j ω ^ 2 ∂P = 1 / 2 := fun j ↦ by
    rw [integral_eval_pi_rademacher j (fun b ↦ r b ^ 2), integral_rademacherBool]
    have h2 : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [r, ite_true, Bool.false_eq_true, ite_false, div_pow, one_pow, neg_sq, h2]
    norm_num
  have hvar : ∑ j, ∫ ω, X j ω ^ 2 ∂P = 1 := by simp_rw [hsq_j]; norm_num
  have hsq_half : ∀ j, ∫ ω, X j ω ^ 2 ∂P ≤ 1 / 2 := fun j ↦ (hsq_j j).le
  have hρ : ∑ j, ∫ ω, |X j ω| ^ (3 : ℕ) ∂P ≤ (1 : ℝ) ^ 3 := by
    have hcube_j : ∀ j, ∫ ω, |X j ω| ^ (3 : ℕ) ∂P = (√2)⁻¹ ^ 3 := fun j ↦ by
      rw [integral_eval_pi_rademacher j (fun b ↦ |r b| ^ (3 : ℕ)), integral_rademacherBool]
      have hpos : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
      simp [r, abs_div, abs_of_pos hpos, one_div]; ring
    simp_rw [hcube_j]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
      one_pow]
    have hsq2 : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have heq : 2 * (√(2 : ℝ))⁻¹ ^ 3 = (√2)⁻¹ := by field_simp [hpos.ne']; linarith
    rw [heq]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
  exact ⟨P, inferInstance, X, hX_meas, hX_indep, hX_mean, hX3, hvar, hρ, hsq_half,
    stein_averaged_increment_bound_explicit (m := 0) zero_le_one zero_lt_one
      hX_meas hX_indep hX_mean hX3 hvar hρ hsq_half 1⟩

/-- Non-vacuity witness for `stein_berryEsseen_explicit` on `n ≥ 1` i.i.d. scaled Rademacher
random variables `± 1 / √n`, yielding the explicit `O(n^(-1/2))` rate
`sup_a |P(S_n ≤ a) - P(G ≤ a)| ≤ steinBerryEsseenConst / √n`. -/
theorem stein_berryEsseen_rademacher_witness {n : ℕ} (hn : 1 ≤ n) :
    ∃ (P : Measure (Fin n → Bool)) (_ : IsProbabilityMeasure P)
      (X : ℕ → (Fin n → Bool) → ℝ),
      (∀ k ∈ Finset.range n, AEMeasurable (X k) P) ∧
      iIndepFun ((Finset.range n).restrict X) P ∧
      (∀ k ∈ Finset.range n, ∫ ω, X k ω ∂P = 0) ∧
      (∀ k ∈ Finset.range n, Integrable (fun ω ↦ |X k ω| ^ (3 : ℕ)) P) ∧
      Var[fun ω ↦ ∑ k ∈ Finset.range n, X k ω; P] = 1 ∧
      (∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P = 1 / √n) ∧
      sSup (Set.range fun a : ℝ ↦
          |P.real {ω | (∑ k ∈ Finset.range n, X k ω) ≤ a} -
            (gaussianReal 0 1).real {x | x ≤ a}|) ≤
        steinBerryEsseenConst / √n := by
  have : IsProbabilityMeasure rademacherBoolMeasure := isProbabilityMeasure_rademacherBool
  let P : Measure (Fin n → Bool) := Measure.pi (fun _ : Fin n ↦ rademacherBoolMeasure)
  let r : Bool → ℝ := fun b ↦ (if b then (1 : ℝ) else -1) / √n
  let X : ℕ → (Fin n → Bool) → ℝ := fun k ω ↦ if h : k < n then r (ω ⟨k, h⟩) else 0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : (0 : ℝ) < √n := Real.sqrt_pos.mpr hn_pos
  have hX_meas : ∀ k ∈ Finset.range n, AEMeasurable (X k) P :=
    fun _ _ ↦ (measurable_of_countable _).aemeasurable
  have hpi : iIndepFun (fun (j : Fin n) (ω : Fin n → Bool) ↦ r (ω j)) P :=
    iIndepFun_pi (μ := fun _ : Fin n ↦ rademacherBoolMeasure) (X := fun _ ↦ r)
      fun _ ↦ (measurable_of_countable _).aemeasurable
  have hX_indep : iIndepFun ((Finset.range n).restrict X) P := by
    let e : {k : ℕ // k ∈ Finset.range n} → Fin n := fun k ↦ ⟨k.1, Finset.mem_range.mp k.2⟩
    have he_inj : Function.Injective e := fun _ _ hab ↦ Subtype.ext (congrArg Fin.val hab)
    have hpre := hpi.precomp he_inj
    have hfun : (fun k : {k : ℕ // k ∈ Finset.range n} ↦ fun ω : Fin n → Bool ↦ r (ω (e k))) =
        (Finset.range n).restrict X := by
      ext k ω; simp [e, X, Finset.mem_range.mp k.2]
    rwa [hfun] at hpre
  have heval : ∀ (k : ℕ) (hk : k ∈ Finset.range n) (g : ℝ → ℝ),
      ∫ ω, g (X k ω) ∂P = ∫ b, g (r b) ∂rademacherBoolMeasure := fun k hk g ↦ by
    have hk' : k < n := Finset.mem_range.mp hk
    have hEq : (fun ω : Fin n → Bool ↦ g (X k ω)) = fun ω ↦ g (r (ω ⟨k, hk'⟩)) := by
      ext ω; simp [X, hk']
    rw [hEq]
    exact integral_eval_pi_rademacher ⟨k, hk'⟩ (fun b ↦ g (r b))
  have hX_mean : ∀ k ∈ Finset.range n, ∫ ω, X k ω ∂P = 0 := fun k hk ↦ by
    change ∫ ω, id (X k ω) ∂P = 0
    rw [heval k hk id, integral_rademacherBool]
    simp [r]; ring
  have hX3 : ∀ k ∈ Finset.range n, Integrable (fun ω ↦ |X k ω| ^ (3 : ℕ)) P :=
    fun _ _ ↦ Integrable.of_finite
  have hsq_k : ∀ k ∈ Finset.range n, ∫ ω, X k ω ^ 2 ∂P = (n : ℝ)⁻¹ := fun k hk ↦ by
    rw [heval k hk (fun x ↦ x ^ 2), integral_rademacherBool]
    have hsq : (√(n : ℝ)) ^ 2 = n := Real.sq_sqrt hn_pos.le
    simp only [r, ite_true, Bool.false_eq_true, ite_false, div_pow, one_pow, neg_sq, hsq]
    ring
  have hvar : Var[fun ω ↦ ∑ k ∈ Finset.range n, X k ω; P] = 1 := by
    have hmem : ∀ k ∈ Finset.range n, MemLp (X k) 2 P := fun k hk ↦
      (memLp_two_iff_integrable_sq (hX_meas k hk).aestronglyMeasurable).mpr
        (integrable_sq_of_integrable_abs_cube (hX_meas k hk) (hX3 k hk))
    have hpair : Set.Pairwise ↑(Finset.range n) (fun i j ↦ X i ⟂ᵢ[P] X j) := by
      intro i hi j hj hij
      exact hX_indep.indepFun (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
        (fun h ↦ hij (congrArg Subtype.val h))
    have hsum_eq : (fun ω ↦ ∑ k ∈ Finset.range n, X k ω) = ∑ k ∈ Finset.range n, X k := by
      ext ω; simp
    rw [hsum_eq, IndepFun.variance_sum hmem hpair]
    have hvar_k : ∀ k ∈ Finset.range n, Var[X k; P] = (n : ℝ)⁻¹ := fun k hk ↦ by
      rw [variance_of_integral_eq_zero (hX_meas k hk) (hX_mean k hk), hsq_k k hk]
    rw [Finset.sum_congr rfl hvar_k, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_inv_cancel₀ hn_pos.ne']
  have hcube_sum : ∑ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P = 1 / √n := by
    have hcube_k : ∀ k ∈ Finset.range n, ∫ ω, |X k ω| ^ (3 : ℕ) ∂P = (√n)⁻¹ ^ 3 := fun k hk ↦ by
      rw [heval k hk (fun x ↦ |x| ^ (3 : ℕ)), integral_rademacherBool]
      simp [r, abs_div, abs_of_pos hsqrt_pos, one_div]; ring
    rw [Finset.sum_congr rfl hcube_k, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsq : (√(n : ℝ)) ^ 2 = n := Real.sq_sqrt hn_pos.le
    field_simp [hsqrt_pos.ne']; linarith
  have hbe := stein_berryEsseen_explicit hX_meas hX_indep hX_mean hX3 hvar
    (HasLaw.id (μ := gaussianReal 0 1))
  rw [hcube_sum, mul_one_div] at hbe
  exact ⟨P, inferInstance, X, hX_meas, hX_indep, hX_mean, hX3, hvar, hcube_sum, hbe⟩

end Papers.arxiv_2602_06234

end
