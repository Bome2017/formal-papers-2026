module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu, "Stochastic
   Indexing Primitives for Non-Deterministic Molecular Archives", arXiv:2601.20921,
   https://arxiv.org/abs/2601.20921. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2601_20921.Defs
public import TauCeti.Probability.Distributions.Gaussian.Quantile

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Quantile

/-!
# Concentration, Abstract Margin Decoding, Extreme-Value Thresholds, and Baselines

Formalizes all sound probabilistic results from Faruk Alpay and Levent Sarioglu, *"Stochastic
Indexing Primitives for Non-Deterministic Molecular Archives"* (`arXiv:2601.20921`):

- **Lemma 1 (`lem:rademacher_inner_product`, `main.tex:177-185`)**: sub-Gaussianity and two-sided
  Hoeffding tail bound for inner products of independent Rademacher vectors.
- **Theorem 1 (`thm:margin_success`, `main.tex:352-369`)**: counterexample showing the necessity
  of the true-score tail hypothesis invoked in the paper's proof (`main.tex:365-367`), the sharp
  repaired margin-decoder failure bound, exponential decay for polynomial-sized codebooks, and an
  unconditional joint non-vacuity witness built from Lemma 1.
- **Extreme-value thresholding (`main.tex:371-393`)**: exact CDF and quantile-threshold identity
  for the maximum of `m` i.i.d. centered Gaussians.
- **Corollary 1 (`cor:params`, `main.tex:433-442`)**: faithful Part 1 (non-member threshold
  setting), counterexample to literal Part 2 without true-score concentration and margin dominance,
  repaired Part 2, and unconditional joint non-vacuity witness.
- **Multi-index amplification (`main.tex:492-494`)**: exponential error decay of majority voting
  over `r` independent trials.
- **Pointer-chasing baseline (`main.tex:502-515`)**: exact single-lookup success probability `p^ℓ`
  and repeat-until-success expected time `ℓ * T / p^ℓ`.
-/

public section

open scoped BigOperators NNReal ENNReal
open MeasureTheory ProbabilityTheory Finset Filter Topology

namespace Papers.arxiv_2601_20921

/-! ### Lemma 1: Rademacher Inner-Product Concentration (`main.tex:177-185`) -/

section RademacherConcentration

/-- Every Rademacher random variable has sub-Gaussian MGF with variance proxy `1`. -/
theorem hasSubgaussianMGF_of_isRademacher {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : IsRademacher X P) :
    HasSubgaussianMGF X 1 P := by
  have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (μ := P) (X := X)
    (a := -1) (b := 1) hX.aemeasurable hX.ae_mem_Icc hX.integral_eq_zero
  have hc : ((‖(1 : ℝ) - (-1 : ℝ)‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by
    ext
    norm_num
  rwa [hc] at hsub

/-- On the product of two canonical Rademacher spaces, the inner product `⟨x, y⟩` has
sub-Gaussian MGF with parameter `d`. -/
private theorem hasSubgaussianMGF_vecInner_prod (d : ℕ) :
    HasSubgaussianMGF
      (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ vecInner p.1 p.2)
      (d : ℝ≥0)
      ((rademacherTableMeasure (Fin d)).prod (rademacherTableMeasure (Fin d))) := by
  set μd : Measure (Fin d → ℝ) := rademacherTableMeasure (Fin d)
  have hmeas_vec : Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦ vecInner p.1 p.2) :=
    measurable_vecInner
  have hae_coord : ∀ᵐ x ∂μd, ∀ j : Fin d, x j = 1 ∨ x j = -1 :=
    ae_all_iff.mpr fun j ↦ (isRademacher_eval_rademacherTableMeasure j).ae_eq_one_or_neg_one
  have hae_bound : ∀ᵐ p ∂(μd.prod μd), |vecInner p.1 p.2| ≤ (d : ℝ) := by
    have h1 : ∀ᵐ p ∂(μd.prod μd), ∀ j : Fin d, p.1 j = 1 ∨ p.1 j = -1 :=
      Measure.quasiMeasurePreserving_fst.ae hae_coord
    have h2 : ∀ᵐ p ∂(μd.prod μd), ∀ j : Fin d, p.2 j = 1 ∨ p.2 j = -1 :=
      Measure.quasiMeasurePreserving_snd.ae hae_coord
    filter_upwards [h1, h2] with p hp1 hp2
    rw [vecInner_apply]
    calc
      |∑ j : Fin d, p.1 j * p.2 j| ≤ ∑ j : Fin d, |p.1 j * p.2 j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _j : Fin d, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases hp1 j with h1' | h1' <;> rcases hp2 j with h2' | h2' <;> simp [h1', h2']
      _ = (d : ℝ) := by simp
  have hint : ∀ t : ℝ, Integrable (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      Real.exp (t * vecInner p.1 p.2)) (μd.prod μd) := by
    intro t
    refine Integrable.mono' (integrable_const (Real.exp (|t| * (d : ℝ)))) ?_ ?_
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
        hmeas_vec |>.aestronglyMeasurable
    · filter_upwards [hae_bound] with p hp
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      calc
        t * vecInner p.1 p.2 ≤ |t * vecInner p.1 p.2| := le_abs_self _
        _ = |t| * |vecInner p.1 p.2| := abs_mul _ _
        _ ≤ |t| * (d : ℝ) := mul_le_mul_of_nonneg_left hp (abs_nonneg t)
  refine ⟨hint, fun t ↦ ?_⟩
  rw [mgf, MeasureTheory.integral_prod _ (hint t)]
  have hinner : ∀ᵐ x ∂μd,
      ∫ y, Real.exp (t * vecInner x y) ∂μd ≤ Real.exp (((d : ℝ≥0) : ℝ) * t ^ 2 / 2) := by
    filter_upwards [hae_coord] with x hx
    have hindep : iIndepFun (fun (j : Fin d) (y : Fin d → ℝ) ↦ x j * y j) μd :=
      (iIndepFun_eval_rademacherTableMeasure (Fin d)).comp
        (fun j r ↦ x j * r) (fun j ↦ measurable_const.mul measurable_id)
    have hsub : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        HasSubgaussianMGF (fun y : Fin d → ℝ ↦ x j * y j) 1 μd := by
      intro j _
      have h1 : HasSubgaussianMGF (fun y : Fin d → ℝ ↦ y j) 1 μd :=
        hasSubgaussianMGF_of_isRademacher (isRademacher_eval_rademacherTableMeasure j)
      rcases hx j with hxj | hxj
      · simpa only [hxj, one_mul] using h1
      · exact h1.neg.congr (Eventually.of_forall fun y ↦ by simp [hxj])
    have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindep hsub
    have hcard : (∑ _j ∈ (Finset.univ : Finset (Fin d)), (1 : ℝ≥0)) = (d : ℝ≥0) := by
      simp
    rw [hcard] at hsum
    simpa only [mgf, vecInner_apply] using hsum.mgf_le t
  have hbound_int : ∫ x, (∫ y, Real.exp (t * vecInner x y) ∂μd) ∂μd ≤
      ∫ _x, Real.exp (((d : ℝ≥0) : ℝ) * t ^ 2 / 2) ∂μd := by
    refine integral_mono_ae ?_ (integrable_const _) hinner
    exact (hint t).integral_prod_left
  simpa using hbound_int

/-- The inner product of two independent Rademacher vectors in `{-1, 1}^d` has sub-Gaussian MGF
with variance proxy `d` (`main.tex:177-185`). -/
theorem hasSubgaussianMGF_vecInner {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u v : Ω → Fin d → ℝ}
    (hu : IsRademacherVec u P) (hv : IsRademacherVec v P) (huv : IndepFun u v P) :
    HasSubgaussianMGF (fun ω ↦ vecInner (u ω) (v ω)) (d : ℝ≥0) P := by
  have hlaw_u : HasLaw u (rademacherTableMeasure (Fin d)) P := hu.hasLaw_table
  have hlaw_v : HasLaw v (rademacherTableMeasure (Fin d)) P := hv.hasLaw_table
  have hmap : P.map (fun ω ↦ (u ω, v ω)) =
      (rademacherTableMeasure (Fin d)).prod (rademacherTableMeasure (Fin d)) := by
    rw [huv.map_prod_eq_prod_map_map hlaw_u.aemeasurable hlaw_v.aemeasurable,
      hlaw_u.map_eq, hlaw_v.map_eq]
  have hpair_meas : AEMeasurable (fun ω ↦ (u ω, v ω)) P :=
    hlaw_u.aemeasurable.prodMk hlaw_v.aemeasurable
  have hsub := hasSubgaussianMGF_vecInner_prod d
  rw [← hmap] at hsub
  exact hsub.of_map hpair_meas

/-- **Lemma 1 (Inner-product concentration, `lem:rademacher_inner_product`, `main.tex:177-185`)**:
for independent Rademacher vectors `u, v ∈ {±1}^d`,
`Pr(|⟨u, v⟩| ≥ t) ≤ 2 * exp (-t ^ 2 / (2 * d))` for all `t ≥ 0`. -/
theorem lem_rademacher_inner_product {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {u v : Ω → Fin d → ℝ}
    (hu : IsRademacherVec u P) (hv : IsRademacherVec v P) (huv : IndepFun u v P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |vecInner (u ω) (v ω)|} ≤ 2 * Real.exp (-(t ^ 2) / (2 * (d : ℝ))) := by
  have hsub := hasSubgaussianMGF_vecInner hu hv huv
  have hpos : P.real {ω | t ≤ vecInner (u ω) (v ω)} ≤ Real.exp (-(t ^ 2) / (2 * (d : ℝ))) := by
    simpa [NNReal.coe_natCast] using hsub.measure_ge_le ht
  have hneg : P.real {ω | t ≤ -(vecInner (u ω) (v ω))} ≤
      Real.exp (-(t ^ 2) / (2 * (d : ℝ))) := by
    simpa [NNReal.coe_natCast] using hsub.neg.measure_ge_le ht
  have hsub_set : {ω | t ≤ |vecInner (u ω) (v ω)|} ⊆
      {ω | t ≤ vecInner (u ω) (v ω)} ∪ {ω | t ≤ -(vecInner (u ω) (v ω))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    rcases le_abs.mp hω with h | h
    · exact Or.inl h
    · exact Or.inr h
  calc
    P.real {ω | t ≤ |vecInner (u ω) (v ω)|}
      ≤ P.real ({ω | t ≤ vecInner (u ω) (v ω)} ∪ {ω | t ≤ -(vecInner (u ω) (v ω))}) :=
        measureReal_mono hsub_set
    _ ≤ P.real {ω | t ≤ vecInner (u ω) (v ω)} + P.real {ω | t ≤ -(vecInner (u ω) (v ω))} :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(t ^ 2) / (2 * (d : ℝ))) + Real.exp (-(t ^ 2) / (2 * (d : ℝ))) :=
        add_le_add hpos hneg
    _ = 2 * Real.exp (-(t ^ 2) / (2 * (d : ℝ))) := by ring

/-- Joint non-vacuity of Lemma 1 on a concrete non-degenerate probability space (`d = 4`). -/
theorem lem_rademacher_inner_product_nonvacuity :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (u v : Ω → Fin 4 → ℝ),
      IsRademacherVec u P ∧ IsRademacherVec v P ∧ IndepFun u v P := by
  let μ4 := rademacherTableMeasure (Fin 4)
  refine ⟨(Fin 4 → ℝ) × (Fin 4 → ℝ), inferInstance, μ4.prod μ4, inferInstance,
    Prod.fst, Prod.snd, ?_, ?_, ?_⟩
  · refine IsRademacherVec.of_hasLaw_table ⟨measurable_fst.aemeasurable, ?_⟩
    simp only [Measure.map_fst_prod, measure_univ, one_smul]
    rfl
  · refine IsRademacherVec.of_hasLaw_table ⟨measurable_snd.aemeasurable, ?_⟩
    simp only [Measure.map_snd_prod, measure_univ, one_smul]
    rfl
  · rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    simp only [Prod.mk.eta, Measure.map_id', Measure.map_fst_prod, Measure.map_snd_prod,
      measure_univ, one_smul]

end RademacherConcentration

/-! ### Theorem 1: Abstract Margin Decoder Bound (`thm:margin_success`, `main.tex:352-369`) -/

section MarginSuccess

/-- Counterexample showing that Theorem 1 (`thm:margin_success`, `main.tex:352-369`) fails without
a concentration hypothesis on the true-match score `S y` (invoked in the paper's proof at
`main.tex:365-367` but omitted from the formal statement): taking `S ≡ 0` satisfies the non-match
tail bound for any `c > 0`, yet the margin decoder always returns `none` (`⊥`). -/
theorem thm_margin_success_counterexample_without_true_tail :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : Type) (_ : Fintype Y) (y : Y) (S : Y → Ω → ℝ) (ρ c : ℝ) (d : ℕ),
      0 < ρ ∧ 0 < c ∧ 0 < d ∧ 2 ≤ Fintype.card Y ∧
      (∀ w : Y, w ≠ y → ∀ t : ℝ, 0 ≤ t →
        P.real {ω | t ≤ |S w ω|} ≤ 2 * Real.exp (-(t ^ 2) / (2 * c * d))) ∧
      2 * Real.exp (-(ρ ^ 2 * d) / (8 * c)) +
          2 * (Fintype.card Y : ℝ) * Real.exp (-(ρ ^ 2 * d) / (32 * c)) <
        P.real {ω | hbfDecodeScores (fun w ↦ S w ω) (ρ * d / 2) (ρ * d / 4) ≠ some y} := by
  refine ⟨Unit, inferInstance, Measure.dirac (), inferInstance, Fin 2, inferInstance, 0,
    fun _ _ ↦ 0, 1, 1 / 100, 1, by norm_num, by norm_num, by norm_num, by decide, ?_, ?_⟩
  · intro w _ t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp only [abs_zero, le_refl, Set.ofPred_true, probReal_univ, sq, mul_zero,
        neg_zero, zero_div, Real.exp_zero, mul_one]
      norm_num
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hempty : {ω : Unit | t ≤ |(0 : ℝ)|} = ∅ := by
        ext ω
        simp [abs_zero, not_le.mpr htpos]
      rw [hempty, measureReal_empty]
      positivity
  · have hall : {ω : Unit |
        hbfDecodeScores (fun (_ : Fin 2) ↦ (0 : ℝ)) (1 * (1 : ℕ) / 2) (1 * (1 : ℕ) / 4) ≠
          some (0 : Fin 2)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro h
      have hτ := (hbfDecodeScores_eq_some_imp h).1
      norm_num at hτ
    rw [hall, probReal_univ]
    have h1 : Real.exp (-(1 ^ 2 * (1 : ℕ) : ℝ) / (8 * (1 / 100 : ℝ))) ≤
        Real.exp (-(3 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      norm_num
    have h2 : Real.exp (-(1 ^ 2 * (1 : ℕ) : ℝ) / (32 * (1 / 100 : ℝ))) ≤
        Real.exp (-(3 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      norm_num
    have hexp3 : Real.exp (-(3 : ℝ)) < 1 / 8 := by
      have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpow : (8 : ℝ) < Real.exp 3 := by
        calc
          (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [Real.exp_neg]
      exact (inv_lt_comm₀ (Real.exp_pos 3) (by norm_num)).mpr (by linarith)
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith

/-- **Theorem 1 (Repaired abstract margin-decoder bound, `thm:margin_success`,
`main.tex:352-369`)**: for a codebook `Y` and true label `y : Y`, if every non-match score `S w`
(`w ≠ y`) satisfies `Pr(|S w| ≥ t) ≤ 2 exp (-t^2 / (2 c d))` and the true score `S y` satisfies
concentration around `ρ d` invoked in `main.tex:365-367`, then setting `τ = ρ d / 2` and
`Δ = ρ d / 4` yields failure probability at most
`2 exp (-ρ^2 d / (8 c)) + 2 |Y| exp (-ρ^2 d / (32 c))`. -/
theorem thm_margin_success {Ω Y : Type*} [MeasurableSpace Ω] [Fintype Y]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Y → Ω → ℝ} {y : Y} {ρ c : ℝ} {d : ℕ}
    (hρ : 0 < ρ) (hc : 0 < c) (hd : 0 < d)
    (hNonMatch : ∀ w : Y, w ≠ y → ∀ t : ℝ, 0 ≤ t →
      P.real {ω | t ≤ |S w ω|} ≤ 2 * Real.exp (-(t ^ 2) / (2 * c * (d : ℝ))))
    (hTrue : ∀ t : ℝ, 0 ≤ t →
      P.real {ω | t ≤ |S y ω - ρ * (d : ℝ)|} ≤ 2 * Real.exp (-(t ^ 2) / (2 * c * (d : ℝ)))) :
    P.real {ω | hbfDecodeScores (fun w ↦ S w ω) (ρ * d / 2) (ρ * d / 4) ≠ some y} ≤
      2 * Real.exp (-(ρ ^ 2 * (d : ℝ)) / (8 * c)) +
        2 * (Fintype.card Y : ℝ) * Real.exp (-(ρ ^ 2 * (d : ℝ)) / (32 * c)) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hΔ_pos : 0 < ρ * (d : ℝ) / 4 := by positivity
  have hsub : {ω | hbfDecodeScores (fun w ↦ S w ω) (ρ * d / 2) (ρ * d / 4) ≠ some y} ⊆
      {ω | ρ * (d : ℝ) / 2 ≤ |S y ω - ρ * (d : ℝ)|} ∪
        ⋃ w ∈ (Finset.univ.erase y), {ω | ρ * (d : ℝ) / 4 ≤ |S w ω|} := by
    intro ω hfail
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hnot
    obtain ⟨htrue_ok, hother_ok⟩ := hnot
    apply hfail
    refine hbfDecodeScores_eq_some_of_margin hΔ_pos ?_ ?_
    · have h1 : -(ρ * (d : ℝ) / 2) < S y ω - ρ * (d : ℝ) := (abs_lt.mp htrue_ok).1
      linarith
    · intro w hw
      have hw_mem : w ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩
      have h1 : -(ρ * (d : ℝ) / 2) < S y ω - ρ * (d : ℝ) := (abs_lt.mp htrue_ok).1
      have h2 : S w ω < ρ * (d : ℝ) / 4 := (abs_lt.mp (hother_ok w hw_mem)).2
      linarith
  have htrue_bd : P.real {ω | ρ * (d : ℝ) / 2 ≤ |S y ω - ρ * (d : ℝ)|} ≤
      2 * Real.exp (-(ρ ^ 2 * (d : ℝ)) / (8 * c)) := by
    have h := hTrue (ρ * (d : ℝ) / 2) (by positivity)
    have heq : -((ρ * (d : ℝ) / 2) ^ 2) / (2 * c * (d : ℝ)) = -(ρ ^ 2 * (d : ℝ)) / (8 * c) := by
      field_simp [hd_pos.ne', hc.ne']
      ring
    rwa [heq] at h
  have hother_bd :
      P.real (⋃ w ∈ (Finset.univ.erase y), {ω | ρ * (d : ℝ) / 4 ≤ |S w ω|}) ≤
        2 * (Fintype.card Y : ℝ) * Real.exp (-(ρ ^ 2 * (d : ℝ)) / (32 * c)) := by
    calc
      P.real (⋃ w ∈ (Finset.univ.erase y), {ω | ρ * (d : ℝ) / 4 ≤ |S w ω|})
        ≤ ∑ w ∈ Finset.univ.erase y, P.real {ω | ρ * (d : ℝ) / 4 ≤ |S w ω|} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _w ∈ Finset.univ.erase y,
            2 * Real.exp (-(ρ ^ 2 * (d : ℝ)) / (32 * c)) := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          have h := hNonMatch w (Finset.mem_erase.mp hw).1 (ρ * (d : ℝ) / 4) (by positivity)
          have heq : -((ρ * (d : ℝ) / 4) ^ 2) / (2 * c * (d : ℝ)) =
              -(ρ ^ 2 * (d : ℝ)) / (32 * c) := by
            field_simp [hd_pos.ne', hc.ne']
            ring
          rwa [heq] at h
      _ = ((Finset.univ.erase y).card : ℝ) *
            (2 * Real.exp (-(ρ ^ 2 * (d : ℝ)) / (32 * c))) := by
          simp
      _ ≤ (Fintype.card Y : ℝ) * (2 * Real.exp (-(ρ ^ 2 * (d : ℝ)) / (32 * c))) := by
          have hcard : ((Finset.univ.erase y).card : ℝ) ≤ (Fintype.card Y : ℝ) := by
            exact_mod_cast (Finset.card_erase_le.trans (by simp))
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * (Fintype.card Y : ℝ) * Real.exp (-(ρ ^ 2 * (d : ℝ)) / (32 * c)) := by ring
  calc
    P.real {ω | hbfDecodeScores (fun w ↦ S w ω) (ρ * d / 2) (ρ * d / 4) ≠ some y}
      ≤ P.real ({ω | ρ * (d : ℝ) / 2 ≤ |S y ω - ρ * (d : ℝ)|} ∪
          ⋃ w ∈ (Finset.univ.erase y), {ω | ρ * (d : ℝ) / 4 ≤ |S w ω|}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | ρ * (d : ℝ) / 2 ≤ |S y ω - ρ * (d : ℝ)|} +
          P.real (⋃ w ∈ (Finset.univ.erase y), {ω | ρ * (d : ℝ) / 4 ≤ |S w ω|}) :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-(ρ ^ 2 * (d : ℝ)) / (8 * c)) +
          2 * (Fintype.card Y : ℝ) * Real.exp (-(ρ ^ 2 * (d : ℝ)) / (32 * c)) :=
        add_le_add htrue_bd hother_bd

/-- Exponential decay of the Theorem 1 bound for polynomial-sized codebooks
`|Y(d)| ≤ A * d ^ k` (`main.tex:360`). -/
theorem thm_margin_success_poly_decay {ρ c A : ℝ} {k : ℕ}
    (hρ : 0 < ρ) (hc : 0 < c) (hA : 0 ≤ A) :
    ∃ C > 0, ∀ d : ℕ,
      2 * Real.exp (-(ρ ^ 2 * (d : ℝ)) / (8 * c)) +
          2 * (A * (d : ℝ) ^ k) * Real.exp (-(ρ ^ 2 * (d : ℝ)) / (32 * c)) ≤
        C * Real.exp (-(ρ ^ 2 * (d : ℝ)) / (64 * c)) := by
  set α : ℝ := ρ ^ 2 / (64 * c)
  have hα : 0 < α := by positivity
  refine ⟨2 + 2 * A * (k.factorial : ℝ) / α ^ k, by positivity, fun d ↦ ?_⟩
  have h1 : Real.exp (-(ρ ^ 2 * (d : ℝ)) / (8 * c)) ≤
      Real.exp (-(ρ ^ 2 * (d : ℝ)) / (64 * c)) := by
    apply Real.exp_le_exp.mpr
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hdiff : -(ρ ^ 2 * (d : ℝ)) / (64 * c) - -(ρ ^ 2 * (d : ℝ)) / (8 * c) =
        7 * (ρ ^ 2 * (d : ℝ)) / (64 * c) := by
      field_simp [hc.ne']
      ring
    linarith [show 0 ≤ 7 * (ρ ^ 2 * (d : ℝ)) / (64 * c) by positivity]
  have hpow : (d : ℝ) ^ k * Real.exp (-(α * (d : ℝ))) ≤ (k.factorial : ℝ) / α ^ k := by
    have hfac := Real.pow_div_factorial_le_exp (α * (d : ℝ)) (by positivity) k
    have hpos_e : 0 < Real.exp (α * (d : ℝ)) := Real.exp_pos _
    have hpos_f : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hpos_e (pow_pos hα k)]
    have hmul : (α * (d : ℝ)) ^ k ≤ Real.exp (α * (d : ℝ)) * (k.factorial : ℝ) :=
      (div_le_iff₀ hpos_f).mp hfac
    have hmul' : (d : ℝ) ^ k * α ^ k ≤ (k.factorial : ℝ) * Real.exp (α * (d : ℝ)) := by
      rw [← mul_pow, mul_comm (d : ℝ) α, mul_comm (k.factorial : ℝ)]
      exact hmul
    exact hmul'
  have hsplit : Real.exp (-(ρ ^ 2 * (d : ℝ)) / (32 * c)) =
      Real.exp (-(α * (d : ℝ))) * Real.exp (-(ρ ^ 2 * (d : ℝ)) / (64 * c)) := by
    rw [← Real.exp_add]
    congr 1
    simp only [α]
    field_simp [hc.ne']
    ring
  rw [hsplit]
  have h2 : 2 * (A * (d : ℝ) ^ k) *
      (Real.exp (-(α * (d : ℝ))) * Real.exp (-(ρ ^ 2 * (d : ℝ)) / (64 * c))) ≤
      (2 * A * (k.factorial : ℝ) / α ^ k) * Real.exp (-(ρ ^ 2 * (d : ℝ)) / (64 * c)) := by
    have hrew : 2 * (A * (d : ℝ) ^ k) *
        (Real.exp (-(α * (d : ℝ))) * Real.exp (-(ρ ^ 2 * (d : ℝ)) / (64 * c))) =
        2 * A * ((d : ℝ) ^ k * Real.exp (-(α * (d : ℝ)))) *
          Real.exp (-(ρ ^ 2 * (d : ℝ)) / (64 * c)) := by ring
    rw [hrew]
    have hmulA : 2 * A * ((d : ℝ) ^ k * Real.exp (-(α * (d : ℝ)))) ≤
        2 * A * (k.factorial : ℝ) / α ^ k := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    exact mul_le_mul_of_nonneg_right hmulA (Real.exp_pos _).le
  linarith

/-- Unconditional joint non-vacuity of Theorem 1 on concrete Rademacher inner-product scores
(`|Y| = 3`, `d = 4`, `ρ = 1`, `c = 1`), built directly from Lemma 1. -/
theorem thm_margin_success_nonvacuity :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : Fin 3 → Ω → ℝ),
      (∀ w : Fin 3, w ≠ 0 → ∀ t : ℝ, 0 ≤ t →
        P.real {ω | t ≤ |S w ω|} ≤ 2 * Real.exp (-(t ^ 2) / (2 * 1 * (4 : ℕ)))) ∧
      (∀ t : ℝ, 0 ≤ t →
        P.real {ω | t ≤ |S 0 ω - 1 * (4 : ℕ)|} ≤ 2 * Real.exp (-(t ^ 2) / (2 * 1 * (4 : ℕ)))) := by
  let μ4 := rademacherTableMeasure (Fin 4)
  let P := μ4.prod μ4
  let S : Fin 3 → ((Fin 4 → ℝ) × (Fin 4 → ℝ)) → ℝ := fun w p ↦
    if w = 0 then (4 : ℝ) + vecInner p.1 p.2 else vecInner p.1 p.2
  have hsub : HasSubgaussianMGF (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ vecInner p.1 p.2) 4 P :=
    hasSubgaussianMGF_vecInner_prod 4
  have htail : ∀ t : ℝ, 0 ≤ t →
      P.real {p | t ≤ |vecInner p.1 p.2|} ≤ 2 * Real.exp (-(t ^ 2) / (2 * 1 * (4 : ℕ))) := by
    intro t ht
    have hpos : P.real {p | t ≤ vecInner p.1 p.2} ≤ Real.exp (-(t ^ 2) / (2 * 1 * (4 : ℕ))) := by
      simpa using hsub.measure_ge_le ht
    have hneg : P.real {p | t ≤ -(vecInner p.1 p.2)} ≤
        Real.exp (-(t ^ 2) / (2 * 1 * (4 : ℕ))) := by
      simpa using hsub.neg.measure_ge_le ht
    have hset : {p : (Fin 4 → ℝ) × (Fin 4 → ℝ) | t ≤ |vecInner p.1 p.2|} ⊆
        {p | t ≤ vecInner p.1 p.2} ∪ {p | t ≤ -(vecInner p.1 p.2)} := by
      intro p hp
      simp only [Set.mem_ofPred_eq] at hp
      rcases le_abs.mp hp with h | h
      · exact Or.inl h
      · exact Or.inr h
    calc
      P.real {p | t ≤ |vecInner p.1 p.2|}
        ≤ P.real ({p | t ≤ vecInner p.1 p.2} ∪ {p | t ≤ -(vecInner p.1 p.2)}) :=
          measureReal_mono hset
      _ ≤ P.real {p | t ≤ vecInner p.1 p.2} + P.real {p | t ≤ -(vecInner p.1 p.2)} :=
          measureReal_union_le _ _
      _ ≤ _ := by linarith
  refine ⟨(Fin 4 → ℝ) × (Fin 4 → ℝ), inferInstance, P, inferInstance, S, ?_, ?_⟩
  · intro w hw t ht
    simpa only [S, ite_eq_right_iff.mpr (fun h ↦ absurd h hw)] using htail t ht
  · intro t ht
    simpa only [S, ↓reduceIte, one_mul, Nat.cast_ofNat, add_sub_cancel_left] using htail t ht

end MarginSuccess

/-! ### Section 4.2: Extreme-Value Thresholding (`main.tex:371-393`) -/

section ExtremeValue

/-- Exact CDF identity for the maximum of `m` i.i.d. centered Gaussian scores
`S_1, ..., S_m ∼ N(0, σ^2)` (`main.tex:376-380`):
`Pr(max_j S_j ≤ t) = Φ(t / σ)^m`. -/
theorem gaussian_max_cdf {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m : ℕ}
    {S : Fin m → Ω → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hindep : iIndepFun S P)
    (hlaw : ∀ j : Fin m, HasLaw (S j) (gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) P)
    (t : ℝ) :
    P.real {ω | ∀ j : Fin m, S j ω ≤ t} = (cdf (gaussianReal 0 1) (t / σ)) ^ m := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_ne : v ≠ 0 := by
    intro h
    have h0 : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact (sq_pos_of_pos hσ).ne' h0
  have hset : {ω | ∀ j : Fin m, S j ω ≤ t} =
      ⋂ j ∈ (Finset.univ : Finset (Fin m)), S j ⁻¹' Set.Iic t := by
    ext ω
    simp
  rw [hset, measureReal_def]
  have hprod := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindep)
    Finset.univ (sets := fun _ ↦ Set.Iic t) (fun _ _ ↦ measurableSet_Iic)
  rw [hprod, ENNReal.toReal_prod]
  have hterm : ∀ j : Fin m, (P (S j ⁻¹' Set.Iic t)).toReal = cdf (gaussianReal 0 1) (t / σ) := by
    intro j
    have h1 : P (S j ⁻¹' Set.Iic t) = gaussianReal 0 v (Set.Iic t) := by
      rw [← (hlaw j).map_eq, Measure.map_apply_of_aemeasurable (hlaw j).aemeasurable
        measurableSet_Iic]
    rw [h1, ← measureReal_def, ← cdf_eq_real,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv_ne t]
    have hv_coe : (v : ℝ) = σ ^ 2 := rfl
    rw [sub_zero, hv_coe, Real.sqrt_sq hσ.le]
  simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact extreme-value threshold `t_ε = σ * Φ⁻¹((1 - ε)^(1/m))` (`main.tex:381-386`):
for `m ≥ 1` i.i.d. `N(0, σ^2)` scores and `ε ∈ (0, 1)`, `Pr(max_j S_j > t_ε) = ε`. -/
theorem gaussian_max_tail_threshold {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    {S : Fin m → Ω → ℝ} {σ ε : ℝ} (hσ : 0 < σ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hindep : iIndepFun S P)
    (hlaw : ∀ j : Fin m, HasLaw (S j) (gaussianReal 0 (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0)) P) :
    let tε : ℝ := σ * (gaussianReal 0 1).quantile ((1 - ε) ^ (1 / (m : ℝ)))
    P.real {ω | ∃ j : Fin m, tε < S j ω} = ε := by
  intro tε
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set u : ℝ := (1 - ε) ^ (1 / (m : ℝ))
  have h1mε_pos : 0 < 1 - ε := by linarith
  have h1mε_lt : 1 - ε < 1 := by linarith
  have hu0 : 0 < u := Real.rpow_pos_of_pos h1mε_pos _
  have hu1 : u < 1 := Real.rpow_lt_one h1mε_pos.le h1mε_lt (by positivity)
  have hcont : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have hcdf_u : cdf (gaussianReal 0 1) (tε / σ) = u := by
    have hdiv : tε / σ = (gaussianReal 0 1).quantile u := mul_div_cancel_left₀ _ hσ.ne'
    rw [hdiv, Measure.cdf_quantile _ hcont hu0 hu1]
  have hupow : u ^ m = 1 - ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1mε_pos.le]
    have hexp : 1 / (m : ℝ) * (m : ℝ) = 1 := one_div_mul_cancel hm_pos.ne'
    rw [hexp, Real.rpow_one]
  have hle_eq : P.real {ω | ∀ j : Fin m, S j ω ≤ tε} = 1 - ε := by
    rw [gaussian_max_cdf hσ hindep hlaw tε, hcdf_u, hupow]
  have hcompl : {ω | ∃ j : Fin m, tε < S j ω} = {ω | ∀ j : Fin m, S j ω ≤ tε}ᶜ := by
    ext ω
    simp [not_forall]
  have hmeas_le : NullMeasurableSet {ω | ∀ j : Fin m, S j ω ≤ tε} P := by
    have hset : {ω | ∀ j : Fin m, S j ω ≤ tε} =
        ⋂ j : Fin m, S j ⁻¹' Set.Iic tε := by
      ext ω
      simp
    rw [hset]
    exact NullMeasurableSet.iInter fun j ↦
      (hlaw j).aemeasurable.nullMeasurable measurableSet_Iic
  rw [hcompl, measureReal_compl₀ hmeas_le, probReal_univ, hle_eq]
  ring

end ExtremeValue

/-! ### Corollary 1: Explicit Parameter Choice (`cor:params`, `main.tex:433-442`) -/

section ExplicitParams

/-- **Corollary 1, Part 1 (`cor:params`, `main.tex:433-437`)**:
in the normalized sub-Gaussian regime where every candidate score `S w` has variance proxy
`v w ≤ c d` (`c > 0, d > 0`), setting `τ = √(2 c d ln (|Y| / ε))` ensures that any non-member
query triggers an output with probability at most `ε` (for any margin `Δ`). -/
theorem cor_params_nonmember {Ω Y : Type*} [MeasurableSpace Ω] [Fintype Y]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Y → Ω → ℝ} {v : Y → ℝ≥0} {c ε Δ : ℝ} {d : ℕ}
    (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε) (hεY : ε ≤ (Fintype.card Y : ℝ))
    (hsub : ∀ w : Y, HasSubgaussianMGF (S w) (v w) P)
    (hv : ∀ w : Y, (v w : ℝ) ≤ c * (d : ℝ)) :
    let τ : ℝ := Real.sqrt (2 * c * (d : ℝ) * Real.log ((Fintype.card Y : ℝ) / ε))
    P.real {ω | (hbfDecodeScores (fun w ↦ S w ω) τ Δ).isSome} ≤ ε := by
  intro τ
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := lt_of_lt_of_le hε hεY
  have hratio_ge : (1 : ℝ) ≤ (Fintype.card Y : ℝ) / ε := (one_le_div hε).mpr hεY
  have hlog_nn : 0 ≤ Real.log ((Fintype.card Y : ℝ) / ε) := Real.log_nonneg hratio_ge
  have hτ_nn : 0 ≤ τ := Real.sqrt_nonneg _
  have hτ_sq : τ ^ 2 = 2 * c * (d : ℝ) * Real.log ((Fintype.card Y : ℝ) / ε) :=
    Real.sq_sqrt (by positivity)
  have hsub_set : {ω | (hbfDecodeScores (fun w ↦ S w ω) τ Δ).isSome} ⊆
      ⋃ w ∈ (Finset.univ : Finset Y), {ω | τ ≤ S w ω} := by
    intro ω hω
    obtain ⟨w, hw⟩ := exists_score_ge_of_isSome hω
    exact Set.mem_biUnion (Finset.mem_univ w) hw
  have hterm : ∀ w : Y, P.real {ω | τ ≤ S w ω} ≤ ε / (Fintype.card Y : ℝ) := by
    intro w
    have htail := (hsub w).measure_ge_le hτ_nn
    by_cases hv0 : v w = 0
    · have hae : S w =ᵐ[P] 0 := (hv0 ▸ hsub w).ae_eq_zero_of_hasSubgaussianMGF_zero
      by_cases hτ0 : τ = 0
      · have hlog0 : Real.log ((Fintype.card Y : ℝ) / ε) = 0 := by
          have hsq0 : 2 * c * (d : ℝ) * Real.log ((Fintype.card Y : ℝ) / ε) = 0 := by
            rw [← hτ_sq, hτ0, zero_pow two_ne_zero]
          exact (mul_eq_zero.mp hsq0).resolve_left (by positivity)
        have hratio1 : (Fintype.card Y : ℝ) / ε = 1 :=
          (Real.log_eq_zero.mp hlog0).resolve_left (by positivity) |>.resolve_right
            (by linarith)
        have hYeq : ε / (Fintype.card Y : ℝ) = 1 := by
          rw [div_eq_one_iff_eq hY_pos.ne']
          exact ((div_eq_one_iff_eq hε.ne').mp hratio1).symm
        rw [hYeq]
        exact measureReal_le_one
      · have hτpos : 0 < τ := lt_of_le_of_ne hτ_nn (Ne.symm hτ0)
        have hzero : P {ω | τ ≤ S w ω} = 0 := by
          rw [measure_eq_zero_iff_ae_notMem]
          filter_upwards [hae] with ω hω
          simp only [hω, Pi.zero_apply, not_le]
          exact hτpos
        rw [measureReal_def, hzero, ENNReal.toReal_zero]
        positivity
    · have hv_pos : (0 : ℝ) < (v w : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0)
      have hexp_le : Real.exp (-(τ ^ 2) / (2 * (v w : ℝ))) ≤
          Real.exp (-(τ ^ 2) / (2 * c * (d : ℝ))) := by
        apply Real.exp_le_exp.mpr
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg τ) (by positivity) (by linarith [hv w])
      have hexp_eq : Real.exp (-(τ ^ 2) / (2 * c * (d : ℝ))) = ε / (Fintype.card Y : ℝ) := by
        rw [hτ_sq]
        have hdiv : -(2 * c * (d : ℝ) * Real.log ((Fintype.card Y : ℝ) / ε)) /
            (2 * c * (d : ℝ)) = -Real.log ((Fintype.card Y : ℝ) / ε) := by
          field_simp [hc.ne', hd_pos.ne']
        rw [hdiv, Real.exp_neg, Real.exp_log (div_pos hY_pos hε), inv_div]
      exact htail.trans (hexp_le.trans hexp_eq.le)
  calc
    P.real {ω | (hbfDecodeScores (fun w ↦ S w ω) τ Δ).isSome}
      ≤ P.real (⋃ w ∈ (Finset.univ : Finset Y), {ω | τ ≤ S w ω}) :=
        measureReal_mono hsub_set (measure_ne_top P _)
    _ ≤ ∑ w ∈ (Finset.univ : Finset Y), P.real {ω | τ ≤ S w ω} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _w ∈ (Finset.univ : Finset Y), (ε / (Fintype.card Y : ℝ)) :=
        Finset.sum_le_sum fun w _ ↦ hterm w
    _ = ε := by
        simp [mul_div_cancel₀ _ hY_pos.ne']

/-- Counterexample showing that Corollary 1, Part 2 (`cor:params`, `main.tex:438`) fails without
assuming sub-Gaussian concentration of the true-match score `S y` around `μ`: a symmetric
two-point true score with mean `μ = 10` (taking values `20` and `0` equally often) fails to clear
threshold `τ = μ / 2` with probability `1/2`, exceeding `ε + exp (-μ^2 / (8 c d))`. -/
theorem cor_params_match_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : Type) (_ : Fintype Y) (y : Y) (S : Y → Ω → ℝ) (c ε μ : ℝ) (d : ℕ)
      (hcd : 0 ≤ c * (d : ℝ)),
      0 < c ∧ 0 < ε ∧ ε < 1 / 4 ∧ 0 < μ ∧ 0 < d ∧ 2 ≤ Fintype.card Y ∧
      (∀ w : Y, w ≠ y → HasSubgaussianMGF (S w) (⟨c * (d : ℝ), hcd⟩ : ℝ≥0) P) ∧
      (∫ ω, S y ω ∂P = μ) ∧
      ε + Real.exp (-(μ ^ 2) / (8 * c * (d : ℝ))) <
        P.real {ω | hbfDecodeScores (fun w ↦ S w ω) (μ / 2) (μ / 4) ≠ some y} := by
  let P : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem,
      Set.mem_univ, mul_one]
    rw [ENNReal.add_halves]
  let S : Fin 2 → Bool → ℝ := fun w b ↦
    if w = 0 then (if b then 20 else 0) else 0
  refine ⟨Bool, inferInstance, P, hP_prob, Fin 2, inferInstance, 0, S, 1, 1 / 10, 10, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by decide,
    ?_, ?_, ?_⟩
  · intro w hw
    have hzero : S w = 0 := by
      funext b
      simp [S, hw]
    rw [hzero]
    refine ⟨fun t ↦ by simp, fun t ↦ ?_⟩
    simp only [mgf, Pi.zero_apply, mul_zero, Real.exp_zero, integral_const, probReal_univ,
      one_smul]
    exact Real.one_le_exp
      (div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg t)) zero_le_two)
  · simp only [S, ↓reduceIte, P]
    rw [integral_add_measure, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    · simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul,
        ↓reduceIte, Bool.false_eq_true, mul_zero, add_zero]
      norm_num
    · exact Integrable.smul_measure (integrable_dirac (by norm_num)) (by simp)
    · exact Integrable.smul_measure (integrable_dirac (by norm_num)) (by simp)
  · have hfalse_mem : false ∈ {b : Bool |
        hbfDecodeScores (fun w ↦ S w b) (10 / 2) (10 / 4) ≠ some (0 : Fin 2)} := by
      simp only [Set.mem_ofPred_eq]
      intro h
      have hτ := (hbfDecodeScores_eq_some_imp h).1
      simp only [S, ↓reduceIte, Bool.false_eq_true] at hτ
      norm_num at hτ
    have hge : (1 / 2 : ℝ) ≤
        P.real {b : Bool |
          hbfDecodeScores (fun w ↦ S w b) (10 / 2) (10 / 4) ≠ some (0 : Fin 2)} := by
      calc
        (1 / 2 : ℝ) = P.real {false} := by
          simp [P, measureReal_def]
        _ ≤ P.real {b : Bool |
              hbfDecodeScores (fun w ↦ S w b) (10 / 2) (10 / 4) ≠ some (0 : Fin 2)} :=
          measureReal_mono (Set.singleton_subset_iff.mpr hfalse_mem)
    have hexp : Real.exp (-(10 ^ 2 : ℝ) / (8 * 1 * (1 : ℕ))) < 1 / 4 := by
      have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpow : (4 : ℝ) < Real.exp 2 := by
        calc
          (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ < (Real.exp 1) ^ 2 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have hle2 : Real.exp (-(10 ^ 2 : ℝ) / (8 * 1 * (1 : ℕ))) ≤ Real.exp (-(2 : ℝ)) := by
        apply Real.exp_le_exp.mpr
        norm_num
      have hlt : Real.exp (-(2 : ℝ)) < 1 / 4 := by
        rw [Real.exp_neg]
        exact (inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)).mpr (by linarith)
      exact lt_of_le_of_lt hle2 hlt
    linarith

/-- **Corollary 1, Part 2 (Repaired, `cor:params`, `main.tex:438-442`)**:
under sub-Gaussian non-match scores `v w ≤ c d` (`w ≠ y`), sub-Gaussian centered true score
`S y - μ` with proxy `v_y ≤ c d`, and signal separation `√(2 c d ln (|Y| / ε)) ≤ μ / 4`,
the margin decoder with `τ = μ / 2` and `Δ = μ / 4` fails with probability at most
`ε + exp (-μ^2 / (8 c d))`. -/
theorem cor_params_match {Ω Y : Type*} [MeasurableSpace Ω] [Fintype Y]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Y → Ω → ℝ} {v : Y → ℝ≥0} {v_y : ℝ≥0} {y : Y} {c ε μ : ℝ} {d : ℕ}
    (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε) (hεY : ε ≤ (Fintype.card Y : ℝ)) (hμ : 0 < μ)
    (hNonMatch : ∀ w : Y, w ≠ y → HasSubgaussianMGF (S w) (v w) P)
    (hv : ∀ w : Y, w ≠ y → (v w : ℝ) ≤ c * (d : ℝ))
    (hTrue : HasSubgaussianMGF (fun ω ↦ S y ω - μ) v_y P)
    (hvy : (v_y : ℝ) ≤ c * (d : ℝ))
    (hsep : Real.sqrt (2 * c * (d : ℝ) * Real.log ((Fintype.card Y : ℝ) / ε)) ≤ μ / 4) :
    P.real {ω | hbfDecodeScores (fun w ↦ S w ω) (μ / 2) (μ / 4) ≠ some y} ≤
      ε + Real.exp (-(μ ^ 2) / (8 * c * (d : ℝ))) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := lt_of_lt_of_le hε hεY
  have hlog_nn : 0 ≤ Real.log ((Fintype.card Y : ℝ) / ε) :=
    Real.log_nonneg ((one_le_div hε).mpr hεY)
  have hsub : {ω | hbfDecodeScores (fun w ↦ S w ω) (μ / 2) (μ / 4) ≠ some y} ⊆
      {ω | μ / 2 ≤ -(S y ω - μ)} ∪
        ⋃ w ∈ (Finset.univ.erase y), {ω | μ / 4 ≤ S w ω} := by
    intro ω hfail
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hnot
    obtain ⟨htrue_ok, hother_ok⟩ := hnot
    apply hfail
    refine hbfDecodeScores_eq_some_of_margin (by positivity) (by linarith) fun w hw ↦ ?_
    have hw_mem : w ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩
    linarith [hother_ok w hw_mem]
  have htrue_bd : P.real {ω | μ / 2 ≤ -(S y ω - μ)} ≤
      Real.exp (-(μ ^ 2) / (8 * c * (d : ℝ))) := by
    have htail := hTrue.neg.measure_ge_le (show 0 ≤ μ / 2 by positivity)
    by_cases hv0 : v_y = 0
    · have hae : (fun ω ↦ S y ω - μ) =ᵐ[P] 0 :=
        (hv0 ▸ hTrue).ae_eq_zero_of_hasSubgaussianMGF_zero
      have hzero : P {ω | μ / 2 ≤ -(S y ω - μ)} = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hae] with ω hω
        simp only [Pi.zero_apply] at hω ⊢
        rw [hω]
        linarith
      rw [measureReal_def, hzero, ENNReal.toReal_zero]
      positivity
    · have hv_pos : (0 : ℝ) < (v_y : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0)
      have hexp_le : Real.exp (-((μ / 2) ^ 2) / (2 * (v_y : ℝ))) ≤
          Real.exp (-(μ ^ 2) / (8 * c * (d : ℝ))) := by
        apply Real.exp_le_exp.mpr
        have hrew : -((μ / 2) ^ 2) / (2 * (v_y : ℝ)) = -(μ ^ 2) / (8 * (v_y : ℝ)) := by ring
        rw [hrew, neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg μ) (by positivity) (by linarith)
      exact htail.trans hexp_le
  have hother_bd : P.real (⋃ w ∈ (Finset.univ.erase y), {ω | μ / 4 ≤ S w ω}) ≤ ε := by
    have hsq_le : 2 * c * (d : ℝ) * Real.log ((Fintype.card Y : ℝ) / ε) ≤ (μ / 4) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsep 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hterm : ∀ w ∈ Finset.univ.erase y,
        P.real {ω | μ / 4 ≤ S w ω} ≤ ε / (Fintype.card Y : ℝ) := by
      intro w hw
      have hne : w ≠ y := (Finset.mem_erase.mp hw).1
      have htail := (hNonMatch w hne).measure_ge_le (show 0 ≤ μ / 4 by positivity)
      by_cases hv0 : v w = 0
      · have hae : S w =ᵐ[P] 0 :=
          (hv0 ▸ hNonMatch w hne).ae_eq_zero_of_hasSubgaussianMGF_zero
        have hzero : P {ω | μ / 4 ≤ S w ω} = 0 := by
          rw [measure_eq_zero_iff_ae_notMem]
          filter_upwards [hae] with ω hω
          simp only [hω, Pi.zero_apply, not_le]
          positivity
        rw [measureReal_def, hzero, ENNReal.toReal_zero]
        positivity
      · have hv_pos : (0 : ℝ) < (v w : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0)
        have hexp_le : Real.exp (-((μ / 4) ^ 2) / (2 * (v w : ℝ))) ≤
            Real.exp (-Real.log ((Fintype.card Y : ℝ) / ε)) := by
          apply Real.exp_le_exp.mpr
          rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
          calc
            Real.log ((Fintype.card Y : ℝ) / ε) * (2 * (v w : ℝ))
              ≤ Real.log ((Fintype.card Y : ℝ) / ε) * (2 * c * (d : ℝ)) := by
                apply mul_le_mul_of_nonneg_left _ hlog_nn
                linarith [hv w hne]
            _ = 2 * c * (d : ℝ) * Real.log ((Fintype.card Y : ℝ) / ε) := by ring
            _ ≤ (μ / 4) ^ 2 := hsq_le
        have hexp_eq : Real.exp (-Real.log ((Fintype.card Y : ℝ) / ε)) =
            ε / (Fintype.card Y : ℝ) := by
          rw [Real.exp_neg, Real.exp_log (div_pos hY_pos hε), inv_div]
        exact htail.trans (hexp_le.trans hexp_eq.le)
    calc
      P.real (⋃ w ∈ (Finset.univ.erase y), {ω | μ / 4 ≤ S w ω})
        ≤ ∑ w ∈ Finset.univ.erase y, P.real {ω | μ / 4 ≤ S w ω} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _w ∈ Finset.univ.erase y, (ε / (Fintype.card Y : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.univ.erase y).card : ℝ) * (ε / (Fintype.card Y : ℝ)) := by simp
      _ ≤ (Fintype.card Y : ℝ) * (ε / (Fintype.card Y : ℝ)) := by
          have hcard : ((Finset.univ.erase y).card : ℝ) ≤ (Fintype.card Y : ℝ) := by
            exact_mod_cast (Finset.card_erase_le.trans (by simp))
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ε := mul_div_cancel₀ _ hY_pos.ne'
  calc
    P.real {ω | hbfDecodeScores (fun w ↦ S w ω) (μ / 2) (μ / 4) ≠ some y}
      ≤ P.real ({ω | μ / 2 ≤ -(S y ω - μ)} ∪
          ⋃ w ∈ (Finset.univ.erase y), {ω | μ / 4 ≤ S w ω}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | μ / 2 ≤ -(S y ω - μ)} +
          P.real (⋃ w ∈ (Finset.univ.erase y), {ω | μ / 4 ≤ S w ω}) :=
        measureReal_union_le _ _
    _ ≤ Real.exp (-(μ ^ 2) / (8 * c * (d : ℝ))) + ε := add_le_add htrue_bd hother_bd
    _ = ε + Real.exp (-(μ ^ 2) / (8 * c * (d : ℝ))) := add_comm _ _

/-- Unconditional joint non-vacuity of Corollary 1 on concrete Rademacher inner-product scores
(`|Y| = 3`, `d = 4`, `c = 1`, `ε = 1 / 2`, `μ = 20`). -/
theorem cor_params_nonvacuity :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (S : Fin 3 → Ω → ℝ) (v : Fin 3 → ℝ≥0) (v_y : ℝ≥0),
      (∀ w : Fin 3, w ≠ 0 → HasSubgaussianMGF (S w) (v w) P) ∧
      (∀ w : Fin 3, w ≠ 0 → (v w : ℝ) ≤ 1 * (4 : ℕ)) ∧
      HasSubgaussianMGF (fun ω ↦ S 0 ω - 20) v_y P ∧
      ((v_y : ℝ) ≤ 1 * (4 : ℕ)) ∧
      Real.sqrt (2 * 1 * (4 : ℕ) * Real.log ((Fintype.card (Fin 3) : ℝ) / (1 / 2))) ≤ 20 / 4 := by
  let μ4 := rademacherTableMeasure (Fin 4)
  let P := μ4.prod μ4
  let S : Fin 3 → ((Fin 4 → ℝ) × (Fin 4 → ℝ)) → ℝ := fun w p ↦
    if w = 0 then (20 : ℝ) + vecInner p.1 p.2 else vecInner p.1 p.2
  have hsub : HasSubgaussianMGF (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ vecInner p.1 p.2) 4 P := by
    simpa only [Nat.cast_ofNat] using hasSubgaussianMGF_vecInner_prod 4
  refine ⟨(Fin 4 → ℝ) × (Fin 4 → ℝ), inferInstance, P, inferInstance, S,
    fun _ ↦ 4, 4, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    simpa only [S, ite_eq_right_iff.mpr (fun h ↦ absurd h hw)] using hsub
  · intro _ _
    norm_num
  · simpa only [S, ↓reduceIte, add_sub_cancel_left] using hsub
  · norm_num
  · rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have hlog6 : Real.log 6 < 3 := by
      have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h6 : (6 : ℝ) < Real.exp 3 := by
        calc
          (6 : ℝ) < (2 : ℝ) ^ 3 := by norm_num
          _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h6
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    have hdiv6 : (3 : ℝ) / (1 / 2 : ℝ) = 6 := by norm_num
    rw [hdiv6]
    linarith

end ExplicitParams

/-! ### Section 4.6: Multi-Index Amplification (`main.tex:492-494`) -/

section MultiIndexAmplification

/-- **Corollary (Multi-index amplification, `main.tex:492-494`)**:
given `r ≥ 1` mutually independent `{0, 1}`-valued error indicators `F_1, ..., F_r` each with
failure expectation at most `p < 1/2`, the probability that at least half of the `r` independent
indices fail (hence majority vote fails) is at most `exp (-2 r (1/2 - p)^2)`. -/
theorem cor_multi_index_amplification {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℕ} (hr : 0 < r)
    {F : Fin r → Ω → ℝ} {p : ℝ} (hp : p < 1 / 2)
    (hindep : iIndepFun F P)
    (hmeas : ∀ i : Fin r, AEMeasurable (F i) P)
    (h01 : ∀ i : Fin r, ∀ᵐ ω ∂P, F i ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i : Fin r, ∫ ω, F i ω ∂P ≤ p) :
    P.real {ω | (r : ℝ) / 2 ≤ ∑ i : Fin r, F i ω} ≤
      Real.exp (-2 * (r : ℝ) * (1 / 2 - p) ^ 2) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hindep_c : iIndepFun (fun i ω ↦ F i ω - ∫ ω', F i ω' ∂P) P :=
    hindep.comp (fun i x ↦ x - ∫ ω', F i ω' ∂P) (fun i ↦ measurable_id.sub_const _)
  have hsub_i : ∀ i ∈ (Finset.univ : Finset (Fin r)),
      HasSubgaussianMGF (fun ω ↦ F i ω - ∫ ω', F i ω' ∂P) (1 / 4 : ℝ≥0) P := by
    intro i _
    have h := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := F i) (a := 0) (b := 1) (hmeas i) (h01 i)
    have hc : ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by
      ext
      norm_num
    rwa [hc] at h
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hindep_c hsub_i
  have hparam : (∑ _i ∈ (Finset.univ : Finset (Fin r)), (1 / 4 : ℝ≥0)) = (r : ℝ≥0) * (1 / 4) := by
    simp
  rw [hparam] at hsum
  have hsub_set : {ω | (r : ℝ) / 2 ≤ ∑ i : Fin r, F i ω} ⊆
      {ω | (r : ℝ) * (1 / 2 - p) ≤ ∑ i : Fin r, (F i ω - ∫ ω', F i ω' ∂P)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [Finset.sum_sub_distrib]
    have hsum_mean : ∑ i : Fin r, ∫ ω', F i ω' ∂P ≤ (r : ℝ) * p := by
      calc
        ∑ i : Fin r, ∫ ω', F i ω' ∂P ≤ ∑ _i : Fin r, p := Finset.sum_le_sum fun i _ ↦ hmean i
        _ = (r : ℝ) * p := by simp
    linarith
  have htail := hsum.measure_ge_le (ε := (r : ℝ) * (1 / 2 - p)) (by nlinarith)
  have hexp : -(((r : ℝ) * (1 / 2 - p)) ^ 2) / (2 * (((r : ℝ≥0) * (1 / 4) : ℝ≥0) : ℝ)) =
      -2 * (r : ℝ) * (1 / 2 - p) ^ 2 := by
    push_cast
    field_simp [hr_pos.ne']
    ring
  rw [hexp] at htail
  exact (measureReal_mono hsub_set).trans htail

end MultiIndexAmplification

/-! ### Section 5.1: Quantitative Comparison to Pointer-Chasing Baselines (`main.tex:502-515`) -/

section PointerChasing

/-- Single-lookup success probability `P_succ^ptr = p ^ ℓ` for `ℓ` independent sequential hops
each succeeding with probability `p` (`main.tex:504-506`). -/
theorem ptr_single_lookup_success {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ℓ : ℕ}
    {E : Fin ℓ → Set Ω} {p : ℝ}
    (hindep : iIndepSet E P)
    (hprob : ∀ i : Fin ℓ, P.real (E i) = p) :
    P.real (⋂ i : Fin ℓ, E i) = p ^ ℓ := by
  have hset : (⋂ i : Fin ℓ, E i) = ⋂ i ∈ (Finset.univ : Finset (Fin ℓ)), E i := by
    ext ω
    simp
  rw [hset, measureReal_def, hindep.meas_biInter Finset.univ, ENNReal.toReal_prod]
  simp only [← measureReal_def, hprob, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Repeat-until-success expected wall-clock time `𝔼[time]_repeat^ptr = ℓ * T / p ^ ℓ`
(`main.tex:511-514`), computed via the geometric expectation series. -/
theorem ptr_expected_time_repeat {p T : ℝ} {ℓ : ℕ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∑' k : ℕ, ((k + 1 : ℝ) * ((ℓ : ℝ) * T)) * ((1 - p ^ ℓ) ^ k * p ^ ℓ) =
      (ℓ : ℝ) * T / p ^ ℓ := by
  set q : ℝ := p ^ ℓ
  have hq0 : 0 < q := pow_pos hp0 ℓ
  have hq1 : q ≤ 1 := pow_le_one₀ hp0.le hp1
  set r : ℝ := 1 - q
  have hr_nn : 0 ≤ r := by linarith
  have hr_lt : r < 1 := by linarith
  have hnorm : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr_nn]
    exact hr_lt
  have hsum1 : Summable (fun k : ℕ ↦ (k : ℝ) * r ^ k) :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).congr fun k ↦ by simp
  have hsum2 : Summable (fun k : ℕ ↦ r ^ k) := summable_geometric_of_lt_one hr_nn hr_lt
  have htsum1 : ∑' k : ℕ, (k : ℝ) * r ^ k = r / (1 - r) ^ 2 :=
    tsum_coe_mul_geometric_of_norm_lt_one hnorm
  have htsum2 : ∑' k : ℕ, r ^ k = (1 - r)⁻¹ :=
    tsum_geometric_of_lt_one hr_nn hr_lt
  have hrew : (fun k : ℕ ↦ ((k + 1 : ℝ) * ((ℓ : ℝ) * T)) * (r ^ k * q)) =
      fun k : ℕ ↦ ((ℓ : ℝ) * T * q) * ((k : ℝ) * r ^ k + r ^ k) := by
    funext k
    ring
  rw [hrew, tsum_mul_left, hsum1.tsum_add hsum2, htsum1, htsum2]
  have h1mr : 1 - r = q := by simp [r]
  rw [h1mr]
  have hq_ne : q ≠ 0 := hq0.ne'
  field_simp [hq_ne]
  simp only [r]
  ring

end PointerChasing

end Papers.arxiv_2601_20921
