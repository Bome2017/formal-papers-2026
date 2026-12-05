module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Proportional Hazards and Cox Partial Likelihood Examples

This module formalizes the proportional-hazards failure-order bijection, algebraic baseline-hazard
cancellation, exact Cox partial-likelihood event probabilities, and non-uniformity of naive
discrete rank sums from H. S. Battey and N. Reid, *Induced replication and the assessment of
models* (`arXiv:2603.27718v3`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.27718».failureOrderEquiv`, `failureOrderEquiv_spec`, `riskSet`,
  `riskSet_ordered_eq_image_Ici`, `coxHazardRatio_eq`: failure-order bijection between distinct
  failure times and ordered times paired with failure-rank permutations, risk sets, and algebraic
  cancellation of `h₀`.
* `Papers.«arxiv-2603.27718».propHazards_survival_eq`, `coxPartialLikelihood_eq`: survival law
  and exact Cox partial-likelihood probability for a strict failure ordering.
* `Papers.«arxiv-2603.27718».coxNaiveRankSum1`, `coxNaiveRankSum1_full_gt_one`,
  `coxNaiveRankSum2`, `coxNaiveRankSum2_eq_single`,
  `not_hasLaw_coxNaiveRankSums_uniformMeasure`: non-uniformity of discrete rank-based sums.

## Source correspondence

* `inducedRepl20261115.tex` Section 7 (`secSynthetic`, `examplePH`, `eqCoxPL`, `eqPartialLik`),
  lines 682–716 (note line 711 prints product index `l` with `\mathscr{R}_j`).
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal

private lemma uniformMeasure_zero_one_eq_restrict_Icc :
    uniformMeasure 0 1 = volume.restrict (Icc (0 : ℝ) 1) := by
  rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul,
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

/-! ### Proportional hazards & conditional co-sufficiency (`examplePH`) -/

/-- Explicit bijection between distinct unordered failure times `y : Fin n → ℝ` and pairs
`(y_ord, σ)` of strictly increasing ordered failure times and failure-rank permutation `σ`. -/
noncomputable def failureOrderEquiv (n : ℕ) :
    {y : Fin n → ℝ // Function.Injective y} ≃
      {p : (Fin n → ℝ) × Equiv.Perm (Fin n) // StrictMono p.1} where
  toFun y := ⟨(y.1 ∘ Tuple.sort y.1, Tuple.sort y.1),
    (Tuple.monotone_sort y.1).strictMono_of_injective (y.2.comp (Tuple.sort y.1).injective)⟩
  invFun p := ⟨p.1.1 ∘ p.1.2.symm, p.2.injective.comp p.1.2.symm.injective⟩
  left_inv y := by ext i; simp only [Function.comp_apply, Equiv.apply_symm_apply]
  right_inv p := by
    rcases p with ⟨⟨y_ord, σ⟩, hmono⟩
    have hf_σ : (y_ord ∘ σ.symm) ∘ σ = y_ord := by ext j; simp
    have hcomp_eq : (y_ord ∘ σ.symm) ∘ Tuple.sort (y_ord ∘ σ.symm) = y_ord := by
      have h := Tuple.unique_monotone (Tuple.monotone_sort (y_ord ∘ σ.symm))
        (hf_σ.symm ▸ hmono.monotone)
      rwa [hf_σ] at h
    have hsort_eq : Tuple.sort (y_ord ∘ σ.symm) = σ := by
      ext j
      have hinj : Function.Injective (y_ord ∘ σ.symm) := hmono.injective.comp σ.symm.injective
      exact congrArg Fin.val (hinj ((congrFun hcomp_eq j).trans (congrFun hf_σ j).symm))
    ext : 1; exact Prod.ext hcomp_eq hsort_eq

/-- Under `failureOrderEquiv`, `y (σ j) = y_ord j` and `i = σ j ↔ y i = y_ord j`. -/
theorem failureOrderEquiv_spec {n : ℕ} (y : {y : Fin n → ℝ // Function.Injective y}) :
    let p := (failureOrderEquiv n y).1
    (∀ j, y.1 (p.2 j) = p.1 j) ∧ ∀ i j, i = p.2 j ↔ y.1 i = p.1 j :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ ⟨fun h ↦ h ▸ rfl, fun h ↦ y.2 h⟩⟩

/-- Risk set `{i | t ≤ y i}` of individuals still at risk of failure at time `t`. -/
noncomputable def riskSet {n : ℕ} (y : Fin n → ℝ) (t : ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ t ≤ y i)
theorem riskSet_def {n : ℕ} (y : Fin n → ℝ) (t : ℝ) :
    riskSet y t = Finset.univ.filter (fun i ↦ t ≤ y i) := by rfl
@[simp] theorem mem_riskSet_iff {n : ℕ} {y : Fin n → ℝ} {t : ℝ} {i : Fin n} :
    i ∈ riskSet y t ↔ t ≤ y i := by simp [riskSet_def]

/-- At the `j`-th ordered failure time `y_ord j`, `riskSet y (y_ord j)` is `image σ (Ici j)`. -/
theorem riskSet_ordered_eq_image_Ici {n : ℕ} {y y_ord : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (hmono : StrictMono y_ord) (hrel : ∀ k, y (σ k) = y_ord k) (j : Fin n) :
    riskSet y (y_ord j) = Finset.image σ (Finset.Ici j) := by
  ext i; simp only [mem_riskSet_iff, Finset.mem_image, Finset.mem_Ici]
  refine ⟨fun hi ↦ ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩, ?_⟩
  · have hi' : y_ord j ≤ y (σ (σ.symm i)) := by simpa using hi
    rw [hrel] at hi'; exact hmono.le_iff_le.mp hi'
  · rintro ⟨k, hjk, rfl⟩; rw [hrel k]; exact hmono.monotone hjk

/-- Algebraic proportional-hazards cancellation eliminating the baseline hazard `h₀`. -/
theorem coxHazardRatio_eq {n : ℕ} (h₀ : ℝ → ℝ) (g_cov : Fin n → ℝ) (y y_ord : Fin n → ℝ)
    (j i : Fin n) (hh₀ : h₀ (y_ord j) ≠ 0)
    (hrisk : ∑ k ∈ riskSet y (y_ord j), g_cov k ≠ 0) :
    (h₀ (y_ord j) * g_cov i) / (∑ k ∈ riskSet y (y_ord j), h₀ (y_ord j) * g_cov k) =
      g_cov i / ∑ k ∈ riskSet y (y_ord j), g_cov k := by
  rw [← Finset.mul_sum, div_eq_div_iff (mul_ne_zero hh₀ hrisk) hrisk]; ring

private lemma pi_smul_ofReal {m : ℕ} (c : Fin m → ℝ) (ν : Fin m → Measure ℝ)
    [∀ i, IsFiniteMeasure (ν i)] :
    Measure.pi (fun i ↦ ENNReal.ofReal (c i) • ν i) =
      (∏ i, ENNReal.ofReal (c i)) • Measure.pi ν := by
  have _ : ∀ i, IsFiniteMeasure (ENNReal.ofReal (c i) • ν i) := fun i ↦
    ⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top (ν i) univ)]⟩
  refine Measure.pi_eq fun s _ ↦ ?_
  simp only [smul_apply, Measure.pi_pi, smul_eq_mul, Finset.prod_mul_distrib]

private lemma restrict_Ioi_map_sub_expMeasure {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    ((expMeasure r).restrict (Ioi s)).map (fun x ↦ x - s) =
      ENNReal.ofReal (Real.exp (-(r * s))) • expMeasure r := by
  have _ := isProbabilityMeasure_expMeasure hr
  have htail : expMeasure r (Ioi s) = ENNReal.ofReal (Real.exp (-(r * s))) := by
    rw [measure_Ioi_expMeasure hr s, ite_eq_left_iff.mpr fun hn ↦ absurd hs hn]
  have hne0 : expMeasure r (Ioi s) ≠ 0 := by
    rw [htail]; exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  ext A hA
  have hm : Measurable (fun x : ℝ ↦ x - s) := by fun_prop
  have hcA := congrArg (fun μ : Measure ℝ ↦ μ A) (map_sub_cond_expMeasure hr hs)
  simp only [ProbabilityTheory.cond, Measure.map_apply hm hA, smul_apply, smul_eq_mul] at hcA ⊢
  calc ((expMeasure r).restrict (Ioi s)) ((fun x ↦ x - s) ⁻¹' A)
      = expMeasure r (Ioi s) * ((expMeasure r (Ioi s))⁻¹ *
          ((expMeasure r).restrict (Ioi s)) ((fun x ↦ x - s) ⁻¹' A)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 (measure_ne_top _ _), one_mul]
    _ = ENNReal.ofReal (Real.exp (-(r * s))) * expMeasure r A := by rw [hcA, htail]

private lemma measurableSet_strictMono (n : ℕ) :
    MeasurableSet {z : Fin n → ℝ | StrictMono z} := by
  have heq : {z : Fin n → ℝ | StrictMono z} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {z : Fin n → ℝ | z i < z j} := by
    ext z; simp [StrictMono]
  rw [heq]; exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

private lemma strictMono_pi_expMeasure_real :
    ∀ (n : ℕ) (r : Fin n → ℝ), (∀ j, 0 < r j) →
      (Measure.pi fun j ↦ expMeasure (r j)).real {z : Fin n → ℝ | StrictMono z} =
        ∏ j : Fin n, (r j / ∑ k ∈ Finset.Ici j, r k)
  | 0, r, _ => by
    have _ : ∀ j : Fin 0, IsProbabilityMeasure (expMeasure (r j)) := fun j ↦ Fin.elim0 j
    have huniv : {z : Fin 0 → ℝ | StrictMono z} = univ := eq_univ_of_forall fun _ i ↦ Fin.elim0 i
    rw [huniv, probReal_univ]; simp
  | n' + 1, r, hr => by
    have _ : ∀ j, IsProbabilityMeasure (expMeasure (r j)) :=
      fun j ↦ isProbabilityMeasure_expMeasure (hr j)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) ↦ ℝ) 0
    have hmp := measurePreserving_piFinSuccAbove (fun j : Fin (n' + 1) ↦ expMeasure (r j)) 0
    have hset : {z : Fin (n' + 1) → ℝ | StrictMono z} =
        e ⁻¹' {p : ℝ × (Fin n' → ℝ) |
          (∀ j : Fin n', p.1 < p.2 j) ∧ StrictMono fun j ↦ p.2 j - p.1} := by
      ext z
      simp only [mem_preimage, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_zero,
        Fin.consEquiv_symm_apply]
      refine ⟨fun hz ↦ ⟨fun j ↦ hz (Fin.succ_pos j), fun i j hij ↦
        sub_lt_sub_right (hz (Fin.succ_lt_succ_iff.mpr hij)) _⟩, ?_⟩
      rintro ⟨h0, htail⟩ i j hij
      dsimp [Fin.tail] at h0 htail
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact absurd hij (lt_irrefl 0)
        · exact h0 j'
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · exact absurd hij (Fin.not_lt_zero _)
        · exact (sub_lt_sub_iff_right (z 0)).mp (htail (Fin.succ_lt_succ_iff.mp hij))
    have hmpair : MeasurableSet {p : ℝ × (Fin n' → ℝ) |
        (∀ j : Fin n', p.1 < p.2 j) ∧ StrictMono fun j ↦ p.2 j - p.1} := by
      change MeasurableSet ({p : ℝ × (Fin n' → ℝ) | ∀ j : Fin n', p.1 < p.2 j} ∩
        {p : ℝ × (Fin n' → ℝ) | StrictMono fun j ↦ p.2 j - p.1})
      have h1 : {p : ℝ × (Fin n' → ℝ) | ∀ j : Fin n', p.1 < p.2 j} =
          ⋂ j : Fin n', {p : ℝ × (Fin n' → ℝ) | p.1 < p.2 j} := by ext p; simp
      exact (h1 ▸ MeasurableSet.iInter fun j ↦
        measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd)).inter
        ((measurableSet_strictMono n').preimage (measurable_pi_iff.mpr fun j ↦
          ((measurable_pi_apply j).comp measurable_snd).sub measurable_fst))
    have hpenn : (Measure.pi fun j : Fin (n' + 1) ↦ expMeasure (r j)) {z | StrictMono z} =
        ∫⁻ x₀, ((Measure.pi fun j : Fin n' ↦ expMeasure (r j.succ))
          {w : Fin n' → ℝ | (∀ j, x₀ < w j) ∧ StrictMono fun j ↦ w j - x₀})
          ∂expMeasure (r 0) := by
      rw [hset, hmp.measure_preimage hmpair.nullMeasurableSet, Measure.prod_apply hmpair]; rfl
    have hinner : ∀ x₀ : ℝ, 0 ≤ x₀ →
        (Measure.pi fun j : Fin n' ↦ expMeasure (r j.succ))
          {w : Fin n' → ℝ | (∀ j, x₀ < w j) ∧ StrictMono fun j ↦ w j - x₀} =
        ENNReal.ofReal (Real.exp (-(∑ j : Fin n', r j.succ) * x₀)) *
          (Measure.pi fun j : Fin n' ↦ expMeasure (r j.succ)) {u | StrictMono u} := by
      intro x₀ hx₀
      let sh : (Fin n' → ℝ) → (Fin n' → ℝ) := fun w j ↦ w j - x₀
      have hsh : Measurable sh :=
        measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).sub measurable_const
      have hev : {w : Fin n' → ℝ | (∀ j, x₀ < w j) ∧ StrictMono fun j ↦ w j - x₀} =
          univ.pi (fun _ : Fin n' ↦ Ioi x₀) ∩ sh ⁻¹' {u : Fin n' → ℝ | StrictMono u} := by
        ext w; simp [sh]
      rw [hev, inter_comm, ← Measure.restrict_apply ((measurableSet_strictMono n').preimage hsh),
        Measure.restrict_pi_pi, ← Measure.map_apply hsh (measurableSet_strictMono n')]
      have hcoord : (fun j : Fin n' ↦
          ((expMeasure (r j.succ)).restrict (Ioi x₀)).map (fun y ↦ y - x₀)) =
          fun j : Fin n' ↦ ENNReal.ofReal (Real.exp (-(r j.succ * x₀))) • expMeasure (r j.succ) :=
        funext fun j ↦ restrict_Ioi_map_sub_expMeasure (hr j.succ) hx₀
      have hsf : ∀ j : Fin n',
          SigmaFinite (((expMeasure (r j.succ)).restrict (Ioi x₀)).map (fun y ↦ y - x₀)) := by
        intro j; rw [congrFun hcoord j]
        have _ : IsFiniteMeasure
            (ENNReal.ofReal (Real.exp (-(r j.succ * x₀))) • expMeasure (r j.succ)) := ⟨by simp⟩
        infer_instance
      have hmpi : (Measure.pi fun j : Fin n' ↦ (expMeasure (r j.succ)).restrict (Ioi x₀)).map sh =
          Measure.pi fun j : Fin n' ↦
            ENNReal.ofReal (Real.exp (-(r j.succ * x₀))) • expMeasure (r j.succ) := by
        rw [Measure.pi_map_pi (f := fun _ : Fin n' ↦ fun y : ℝ ↦ y - x₀)
          fun _ ↦ (measurable_id.sub measurable_const).aemeasurable]; simp_rw [hcoord]
      rw [hmpi, pi_smul_ofReal, smul_apply, smul_eq_mul]; congr 1
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _), ← Real.exp_sum]
      congr 2; simp_rw [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
    have hl_eq : ∫⁻ x₀, ((Measure.pi fun j : Fin n' ↦ expMeasure (r j.succ))
          {w : Fin n' → ℝ | (∀ j, x₀ < w j) ∧ StrictMono fun j ↦ w j - x₀}) ∂expMeasure (r 0) =
        (∫⁻ x₀, ENNReal.ofReal (Real.exp (-(∑ j : Fin n', r j.succ) * x₀)) ∂expMeasure (r 0)) *
          (Measure.pi fun j : Fin n' ↦ expMeasure (r j.succ)) {u | StrictMono u} := by
      rw [← lintegral_mul_const _ (by fun_prop)]
      exact lintegral_congr_ae (((ae_pos_expMeasure (r 0)).mono fun _ h ↦ h.le).mono hinner)
    rw [Measure.real_def, hpenn, hl_eq, ENNReal.toReal_mul, ← Measure.real_def,
      strictMono_pi_expMeasure_real n' (fun j ↦ r j.succ) (fun j ↦ hr j.succ)]
    let R := ∑ j : Fin n', r j.succ
    have hR_nn : 0 ≤ R := Finset.sum_nonneg fun j _ ↦ (hr j.succ).le
    have hl_real : (∫⁻ x₀, ENNReal.ofReal (Real.exp (-R * x₀)) ∂expMeasure (r 0)).toReal =
        r 0 / (r 0 + R) := by
      rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ Real.exp_nonneg _)
        (Continuous.aestronglyMeasurable (by fun_prop))]
      simpa [mgf, sub_neg_eq_add] using mgf_id_expMeasure (hr 0) (t := -R) (by linarith [hr 0])
    rw [hl_real]; conv_rhs => rw [Fin.prod_univ_succ]
    congr 1
    · congr 1
      have hIci0 : (Finset.Ici (0 : Fin (n' + 1))) = Finset.univ := by ext k; simp
      rw [hIci0, Fin.sum_univ_succ]
    · refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 1
      have hIci_succ : Finset.Ici j.succ =
          (Finset.Ici j).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext k; simp only [Finset.mem_Ici, Finset.mem_map, Function.Embedding.coeFn_mk]
        exact Fin.cases (by simp [Fin.succ_ne_zero]) (fun _ ↦ by simp [Fin.succ_le_succ_iff]) k
      rw [hIci_succ, Finset.sum_map]; rfl

/-- Proportional hazards survival probability `P.real {ω | t < T ω} = exp (-H₀ t * w)`. -/
theorem propHazards_survival_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {H₀ : ℝ → ℝ}
    {T : Ω → ℝ} {w t : ℝ} (hH₀_zero : H₀ 0 = 0) (hH₀_mono : StrictMonoOn H₀ (Ici 0))
    (hT_nn : ∀ᵐ ω ∂P, 0 ≤ T ω) (hw : 0 < w)
    (hLaw : HasLaw (fun ω ↦ H₀ (T ω)) (expMeasure w) P) (ht : 0 ≤ t) :
    P.real {ω | t < T ω} = Real.exp (-H₀ t * w) := by
  have hH₀t_nn : 0 ≤ H₀ t := hH₀_zero ▸ hH₀_mono.monotoneOn (le_refl (0 : ℝ)) ht ht
  have hae : ({ω | t < T ω} : Set Ω) =ᵐ[P] {ω | H₀ t < H₀ (T ω)} := by
    filter_upwards [hT_nn] with ω hω; exact (hH₀_mono.lt_iff_lt ht hω).symm
  rw [measureReal_congr hae, hLaw.measureReal_eq measurableSet_Ioi]
  change (expMeasure w).real (Ioi (H₀ t)) = _
  rw [measureReal_Ioi_expMeasure hw (H₀ t), ite_eq_left_iff.mpr fun hn ↦ absurd hH₀t_nn hn]
  congr 1; ring

/-- Exact probabilistic Cox partial likelihood law for the strict failure-order event. -/
theorem coxPartialLikelihood_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} {T : Fin n → Ω → ℝ} {H₀ : ℝ → ℝ} {w : Fin n → ℝ}
    (hIndep : iIndepFun T P) (hT_nn : ∀ i, ∀ᵐ ω ∂P, 0 ≤ T i ω)
    (hH₀_zero : H₀ 0 = 0) (hH₀_mono : StrictMonoOn H₀ (Ici 0))
    (hw : ∀ i, 0 < w i) (hLaw : ∀ i, HasLaw (fun ω ↦ H₀ (T i ω)) (expMeasure (w i)) P)
    (σ : Equiv.Perm (Fin n)) :
    P.real {ω | StrictMono (fun j ↦ T (σ j) ω)} =
      ∏ j : Fin n, (w (σ j) / ∑ k ∈ Finset.Ici j, w (σ k)) := by
  let g : ℝ → ℝ := fun t ↦ if 0 ≤ t then H₀ t else t
  have hg_mono : Monotone g := fun a b hab ↦ by
    simp only [g]; by_cases ha : 0 ≤ a
    · have hb : 0 ≤ b := le_trans ha hab
      simp only [ha, hb, ↓reduceIte]; exact hH₀_mono.monotoneOn ha hb hab
    · by_cases hb : 0 ≤ b
      · simp only [ha, hb, ↓reduceIte]
        have h0b : 0 ≤ H₀ b := hH₀_zero ▸ hH₀_mono.monotoneOn (le_refl (0 : ℝ)) hb hb
        linarith
      · simp [ha, hb, hab]
  let E : Fin n → Ω → ℝ := fun j ω ↦ g (T (σ j) ω)
  have hE_indep : iIndepFun E P :=
    (hIndep.precomp σ.injective).comp (fun _ ↦ g) (fun _ ↦ hg_mono.measurable)
  have hE_law : ∀ j, HasLaw (E j) (expMeasure (w (σ j))) P := fun j ↦
    (hLaw (σ j)).congr ((hT_nn (σ j)).mono fun ω hω ↦ by simp [E, g, hω])
  have hset_ae : ({ω | StrictMono (fun j ↦ T (σ j) ω)} : Set Ω) =ᵐ[P]
      {ω | StrictMono (fun j ↦ E j ω)} := by
    filter_upwards [eventually_all.mpr fun j ↦ hT_nn (σ j)] with ω hω
    refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ ?_⟩
    · simp only [E, g, hω i, hω j, ↓reduceIte]; exact hH₀_mono (hω i) (hω j) (h hij)
    · exact (hH₀_mono.lt_iff_lt (hω i) (hω j)).mp (by simpa [E, g, hω i, hω j] using h hij)
  rw [measureReal_congr hset_ae,
    (hE_indep.hasLaw_pi hE_law).measureReal_eq (measurableSet_strictMono n),
    strictMono_pi_expMeasure_real n (fun j ↦ w (σ j)) (fun j ↦ hw (σ j))]

/-- First naive rank-based sum `∑ l ≤ j, w (σ l) / ∑ k ≥ l, w (σ k)` with changing risk set. -/
noncomputable def coxNaiveRankSum1 {n : ℕ} (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    ℝ := ∑ l ∈ Finset.Iic j, w (σ l) / ∑ k ∈ Finset.Ici l, w (σ k)
theorem coxNaiveRankSum1_def {n : ℕ} (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    coxNaiveRankSum1 w σ = fun j ↦ ∑ l ∈ Finset.Iic j, w (σ l) / ∑ k ∈ Finset.Ici l, w (σ k) := by
  rfl
@[simp] theorem coxNaiveRankSum1_apply {n : ℕ} (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (j : Fin n) : coxNaiveRankSum1 w σ j =
      ∑ l ∈ Finset.Iic j, w (σ l) / ∑ k ∈ Finset.Ici l, w (σ k) := by rfl

/-- For `2 ≤ n`, the summands of `coxNaiveRankSum1` sum to strictly more than `1`. -/
theorem coxNaiveRankSum1_full_gt_one {n : ℕ} (hn : 2 ≤ n) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (σ : Equiv.Perm (Fin n)) : 1 < ∑ l : Fin n, w (σ l) / ∑ k ∈ Finset.Ici l, w (σ k) := by
  let last : Fin n := ⟨n - 1, by omega⟩
  let first : Fin n := ⟨0, by omega⟩
  have hne : first ≠ last := fun h ↦ by
    have := congrArg Fin.val h; dsimp [first, last] at this; omega
  have hlast_eq : w (σ last) / (∑ k ∈ Finset.Ici last, w (σ k)) = 1 := by
    have hIci : Finset.Ici last = {last} := by
      ext k; simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.ext_iff, Fin.le_def, last]
      omega
    rw [hIci, Finset.sum_singleton, div_self (hw (σ last)).ne']
  have hpos : ∀ l : Fin n, 0 < w (σ l) / ∑ k ∈ Finset.Ici l, w (σ k) := fun l ↦
    div_pos (hw (σ l)) (Finset.sum_pos (fun k _ ↦ hw (σ k)) ⟨l, Finset.mem_Ici.mpr (le_refl l)⟩)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last), hlast_eq]
  have hr : 0 < ∑ l ∈ Finset.univ.erase last, w (σ l) / ∑ k ∈ Finset.Ici l, w (σ k) :=
    Finset.sum_pos (fun l _ ↦ hpos l) ⟨first, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ first⟩⟩
  linarith

/-- Second naive rank-based sum `∑ l ∈ (Ici j).filter (· ≤ j), w (σ l) / ∑ k ≥ j, w (σ k)`. -/
noncomputable def coxNaiveRankSum2 {n : ℕ} (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    ℝ := ∑ l ∈ (Finset.Ici j).filter (· ≤ j), w (σ l) / ∑ k ∈ Finset.Ici j, w (σ k)
theorem coxNaiveRankSum2_def {n : ℕ} (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    coxNaiveRankSum2 w σ = fun j ↦
      ∑ l ∈ (Finset.Ici j).filter (· ≤ j), w (σ l) / ∑ k ∈ Finset.Ici j, w (σ k) := by rfl
@[simp] theorem coxNaiveRankSum2_apply {n : ℕ} (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n))
    (j : Fin n) : coxNaiveRankSum2 w σ j =
      ∑ l ∈ (Finset.Ici j).filter (· ≤ j), w (σ l) / ∑ k ∈ Finset.Ici j, w (σ k) := by rfl

/-- In `coxNaiveRankSum2`, `(Ici j).filter (· < j) = ∅`, so only the `l = j` term contributes. -/
theorem coxNaiveRankSum2_eq_single {n : ℕ} (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (Finset.Ici j).filter (· < j) = ∅ ∧
      coxNaiveRankSum2 w σ j = w (σ j) / ∑ k ∈ Finset.Ici j, w (σ k) := by
  refine ⟨?_, ?_⟩
  · ext l; simp only [Finset.mem_filter, Finset.mem_Ici, Finset.notMem_empty, iff_false, not_and]
    exact fun hjl hlj ↦ not_lt_of_ge hjl hlj
  · have hfilt : (Finset.Ici j).filter (· ≤ j) = {j} := by
      ext l; simp only [Finset.mem_filter, Finset.mem_Ici, Finset.mem_singleton]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩
    rw [coxNaiveRankSum2_apply, hfilt, Finset.sum_singleton]

/-- No random variable with finite range can follow `uniformMeasure 0 1`. -/
private theorem not_hasLaw_uniformMeasure_of_finite_range {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hfin : (range X).Finite) :
    ¬ HasLaw X (uniformMeasure 0 1) P := by
  intro hLaw
  have _ : IsProbabilityMeasure P := hLaw.isProbabilityMeasure
  have hzero : uniformMeasure 0 1 (range X) = 0 := by
    rw [uniformMeasure_zero_one_eq_restrict_Icc]
    exact nonpos_iff_eq_zero.mp
      ((Measure.restrict_apply_le _ _).trans_eq (hfin.measure_zero volume))
  have hone : uniformMeasure 0 1 (range X) = 1 := by
    rw [← hLaw.map_eq, Measure.map_apply_of_aemeasurable hLaw.aemeasurable hfin.measurableSet,
      preimage_range, measure_univ]
  exact one_ne_zero (hone.symm.trans hzero)

/-- Neither `coxNaiveRankSum1` nor `coxNaiveRankSum2` can follow `uniformMeasure 0 1`. -/
theorem not_hasLaw_coxNaiveRankSums_uniformMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} (w : Fin n → ℝ) (σ_perm : Ω → Equiv.Perm (Fin n)) (j : Fin n) :
    ¬ HasLaw (fun ω ↦ coxNaiveRankSum1 w (σ_perm ω) j) (uniformMeasure 0 1) P ∧
      ¬ HasLaw (fun ω ↦ coxNaiveRankSum2 w (σ_perm ω) j) (uniformMeasure 0 1) P :=
  ⟨not_hasLaw_uniformMeasure_of_finite_range
    ((Set.finite_univ.image fun σ : Equiv.Perm (Fin n) ↦ coxNaiveRankSum1 w σ j).subset
      (by rintro _ ⟨ω, rfl⟩; exact ⟨σ_perm ω, mem_univ _, rfl⟩)),
   not_hasLaw_uniformMeasure_of_finite_range
    ((Set.finite_univ.image fun σ : Equiv.Perm (Fin n) ↦ coxNaiveRankSum2 w σ j).subset
      (by rintro _ ⟨ω, rfl⟩; exact ⟨σ_perm ω, mem_univ _, rfl⟩))⟩

end Papers.arxiv_2603_27718
