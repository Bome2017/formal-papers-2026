module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danilo Braghini, Eduardo S. Tognetti,
   Matthew M. Peet, "Static Output Feedback Stabilization of Linear Systems with Multiple
   Delays", arXiv:2605.16631 (v1), https://arxiv.org/abs/2605.16631v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16631.Defs
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Fubini Integration-by-Parts Identity for Delayed Lyapunov Witness

Fubini-based integration-by-parts identity on `unitMeasure` for Volterra integrals
$\phi(s) = x_0 - \int_s^0 g(\theta)\,d\theta$ with $g \in L_1[-1,0]$, used in
`FeasibilityWitness.lean` to verify $\Phi + \Phi^* \preccurlyeq 0$ for the analytical witness
of Braghini, Tognetti, and Peet (`arXiv:2605.16631v1`).

## Main declarations

- `Papers.arxiv_2605_16631.witness_ibp_identity`: quadratic integration-by-parts identity for
  the affine weight $r_0(s) = 4 + 3s$ and decay rate $\alpha = 1/4$.
- `Papers.arxiv_2605_16631.witness_dual_ibp_identity`: dual-side integration-by-parts identity
  for $\psi(s) = -\int_{-1}^s h(\theta)\,d\theta$ against the dual weight $1 - 3s$.
-/

namespace Papers.arxiv_2605_16631

open MeasureTheory Set Filter

private lemma unitMeasure_nullSingleton : NullSingletonClass unitMeasure := by
  refine ⟨fun x => ?_⟩
  rw [unitMeasure_def]
  exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) bot_le

private lemma unitMeasure_diag_null :
    (unitMeasure.prod unitMeasure) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  rw [Measure.prod_apply hmeas]
  have h0 : ∀ x : ℝ, unitMeasure (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x => by
    have hpre : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by
      ext y; simp [eq_comm]
    rw [hpre]
    exact @measure_singleton ℝ _ unitMeasure unitMeasure_nullSingleton x
  simp_rw [h0, lintegral_zero]

private lemma ae_unit_prod_Icc :
    ∀ᵐ p : ℝ × ℝ ∂(unitMeasure.prod unitMeasure),
      p.1 ∈ Set.Icc (-1 : ℝ) 0 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 0 := by
  rw [MeasureTheory.ae_iff]
  have hsub : {p : ℝ × ℝ | ¬(p.1 ∈ Set.Icc (-1 : ℝ) 0 ∧ p.2 ∈ Set.Icc (-1 : ℝ) 0)} ⊆
      ({x : ℝ | x ∉ Set.Icc (-1 : ℝ) 0} ×ˢ Set.univ) ∪
      (Set.univ ×ˢ {y : ℝ | y ∉ Set.Icc (-1 : ℝ) 0}) := by
    rintro ⟨x, y⟩ hxy
    simp only [not_and_or, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and,
      Set.mem_ofPred_eq] at hxy ⊢
    exact hxy
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · have h0 : unitMeasure {x : ℝ | x ∉ Set.Icc (-1 : ℝ) 0} = 0 :=
      ae_iff.mp (ae_restrict_mem measurableSet_Icc)
    rw [Measure.prod_prod, h0, zero_mul]
  · have h0 : unitMeasure {y : ℝ | y ∉ Set.Icc (-1 : ℝ) 0} = 0 :=
      ae_iff.mp (ae_restrict_mem measurableSet_Icc)
    rw [Measure.prod_prod, h0, mul_zero]

private lemma unitMeasure_Ico_eq {a : ℝ} (ha : a ∈ Set.Icc (-1 : ℝ) 0) :
    unitMeasure (Set.Ico (-1 : ℝ) a) = ENNReal.ofReal (a + 1) := by
  rw [unitMeasure_def, unitIntervalNeg_def, Measure.restrict_apply measurableSet_Ico]
  have hsub : Set.Ico (-1 : ℝ) a ∩ Set.Icc (-1 : ℝ) 0 = Set.Ico (-1 : ℝ) a :=
    Set.inter_eq_left.mpr (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc_right ha.2))
  rw [hsub, Real.volume_Ico]
  congr 1; ring

private lemma integral_Ioc_to_unit {g : ℝ → ℝ} (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 0) :
    ∫ θ in Set.Ioc s 0, g θ =
      ∫ θ, (if s < θ then g θ else 0) ∂unitMeasure := by
  rw [← integral_indicator measurableSet_Ioc, unitMeasure_def, unitIntervalNeg_def,
    ← integral_indicator measurableSet_Icc]
  congr 1
  ext θ
  by_cases hθ : θ ∈ Set.Icc (-1 : ℝ) 0 <;> by_cases hsθ : s < θ
  · have hm : θ ∈ Set.Ioc s 0 := ⟨hsθ, hθ.2⟩
    simp [hθ, hsθ, hm]
  · have hm : θ ∉ Set.Ioc s 0 := fun h => hsθ h.1
    simp [hθ, hsθ, hm]
  · have hm : θ ∉ Set.Ioc s 0 := fun h => hθ ⟨by linarith [hs.1, h.1], h.2⟩
    simp [hθ, hm]
  · have hm : θ ∉ Set.Ioc s 0 := fun h => hθ ⟨by linarith [hs.1, h.1], h.2⟩
    simp [hθ, hm]

private lemma integrable_lt_prod {F : ℝ × ℝ → ℝ}
    (hF : Integrable F (unitMeasure.prod unitMeasure)) :
    Integrable (fun p : ℝ × ℝ => if p.1 < p.2 then F p else 0)
      (unitMeasure.prod unitMeasure) := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    measurableSet_lt measurable_fst measurable_snd
  refine (hF.indicator hmeas).congr (ae_of_all _ fun p => ?_)
  by_cases hp : p.1 < p.2 <;> simp [hp]

private lemma integrable_gt_prod {F : ℝ × ℝ → ℝ}
    (hF : Integrable F (unitMeasure.prod unitMeasure)) :
    Integrable (fun p : ℝ × ℝ => if p.2 < p.1 then F p else 0)
      (unitMeasure.prod unitMeasure) := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
    measurableSet_lt measurable_snd measurable_fst
  refine (hF.indicator hmeas).congr (ae_of_all _ fun p => ?_)
  by_cases hp : p.2 < p.1 <;> simp [hp]

private lemma integral_integral_Ioc_unit {g : ℝ → ℝ} (hg : Integrable g unitMeasure) :
    ∫ s, (∫ θ in Set.Ioc s 0, g θ) ∂unitMeasure =
      ∫ θ, (θ + 1) * g θ ∂unitMeasure := by
  have hlt := integrable_lt_prod (hg.comp_snd unitMeasure)
  calc ∫ s, (∫ θ in Set.Ioc s 0, g θ) ∂unitMeasure
      = ∫ s, (∫ θ, (if s < θ then g θ else 0) ∂unitMeasure) ∂unitMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact integral_Ioc_to_unit s hs
    _ = ∫ θ, (∫ s, (if s < θ then g θ else 0) ∂unitMeasure) ∂unitMeasure :=
        integral_integral_swap hlt
    _ = ∫ θ, (θ + 1) * g θ ∂unitMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
        have hae : (fun s => if s < θ then g θ else 0) =ᵐ[unitMeasure]
            Set.indicator (Set.Ico (-1 : ℝ) θ) (fun _ => g θ) := by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          by_cases h1 : s < θ
          · have hm : s ∈ Set.Ico (-1 : ℝ) θ := ⟨hs.1, h1⟩
            simp [h1, hm]
          · simp [h1]
        rw [integral_congr_ae hae, integral_indicator measurableSet_Ico, setIntegral_const,
          smul_eq_mul, Measure.real_def, unitMeasure_Ico_eq hθ,
          ENNReal.toReal_ofReal (by linarith [hθ.1])]

private lemma two_mul_integral_lt_prod_symm {K : ℝ × ℝ → ℝ}
    (hK : Integrable K (unitMeasure.prod unitMeasure))
    (hsym : ∀ s θ, K (s, θ) = K (θ, s)) :
    2 * ∫ s, (∫ θ, (if s < θ then K (s, θ) else 0) ∂unitMeasure) ∂unitMeasure =
      ∫ p : ℝ × ℝ, K p ∂(unitMeasure.prod unitMeasure) := by
  have hlt := integrable_lt_prod hK
  have hgt := integrable_gt_prod hK
  have hswap : ∫ s, (∫ θ, (if s < θ then K (s, θ) else 0) ∂unitMeasure) ∂unitMeasure =
      ∫ s, (∫ θ, (if θ < s then K (s, θ) else 0) ∂unitMeasure) ∂unitMeasure := by
    rw [integral_integral_swap hlt]
    refine integral_congr_ae (ae_of_all _ fun θ => integral_congr_ae (ae_of_all _ fun s => ?_))
    by_cases h : s < θ
    · simp [h, hsym θ s]
    · simp [h]
  have h1 : ∫ s, (∫ θ, (if s < θ then K (s, θ) else 0) ∂unitMeasure) ∂unitMeasure =
      ∫ p : ℝ × ℝ, (if p.1 < p.2 then K p else 0) ∂(unitMeasure.prod unitMeasure) :=
    (integral_prod _ hlt).symm
  have h2 : ∫ s, (∫ θ, (if θ < s then K (s, θ) else 0) ∂unitMeasure) ∂unitMeasure =
      ∫ p : ℝ × ℝ, (if p.2 < p.1 then K p else 0) ∂(unitMeasure.prod unitMeasure) :=
    (integral_prod _ hgt).symm
  rw [two_mul]
  conv_lhs => rhs; rw [hswap]
  rw [h1, h2, ← integral_add hlt hgt]
  refine integral_congr_ae ?_
  have hnd : ∀ᵐ p : ℝ × ℝ ∂(unitMeasure.prod unitMeasure), p.1 ≠ p.2 :=
    ae_iff.mpr (by simpa using unitMeasure_diag_null)
  filter_upwards [hnd] with p hp
  rcases lt_trichotomy p.1 p.2 with hlt' | heq | hgt'
  · simp [hlt', not_lt_of_gt hlt']
  · exact absurd heq hp
  · simp [hgt', not_lt_of_gt hgt']

private lemma two_mul_integral_Ioc_mul_unit {g : ℝ → ℝ} (hg : Integrable g unitMeasure) :
    2 * ∫ s, (∫ θ in Set.Ioc s 0, g θ) * g s ∂unitMeasure =
      (∫ θ, g θ ∂unitMeasure) ^ 2 := by
  have hprod : Integrable (fun p : ℝ × ℝ => g p.1 * g p.2) (unitMeasure.prod unitMeasure) :=
    hg.mul_prod hg
  have hlhs : ∫ s, (∫ θ in Set.Ioc s 0, g θ) * g s ∂unitMeasure =
      ∫ s, (∫ θ, (if s < θ then g s * g θ else 0) ∂unitMeasure) ∂unitMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [integral_Ioc_to_unit s hs, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    by_cases h1 : s < θ
    · simp [h1]; ring
    · simp [h1]
  rw [hlhs, two_mul_integral_lt_prod_symm hprod (fun s θ => mul_comm _ _),
    integral_prod_mul g g, sq]

private lemma integrable_min_prod_unit {g : ℝ → ℝ} (hg : Integrable g unitMeasure) :
    Integrable (fun p : ℝ × ℝ => min p.1 p.2 * (g p.1 * g p.2))
      (unitMeasure.prod unitMeasure) := by
  have hprod : Integrable (fun p : ℝ × ℝ => g p.1 * g p.2) (unitMeasure.prod unitMeasure) :=
    hg.mul_prod hg
  refine hprod.norm.mono' ?_ ?_
  · exact (measurable_fst.min measurable_snd).aestronglyMeasurable.mul hprod.aestronglyMeasurable
  · filter_upwards [ae_unit_prod_Icc] with p ⟨hp1, hp2⟩
    rw [Real.norm_eq_abs, abs_mul]
    have hmin : |min p.1 p.2| ≤ 1 := by
      rw [abs_le]
      exact ⟨le_min hp1.1 hp2.1, (min_le_left _ _).trans (by linarith [hp1.2])⟩
    exact mul_le_of_le_one_left (norm_nonneg (g p.1 * g p.2))
      (by simpa [Real.norm_eq_abs] using hmin)

private lemma two_mul_integral_s_Ioc_mul_unit {g : ℝ → ℝ} (hg : Integrable g unitMeasure) :
    2 * ∫ s, s * g s * (∫ θ in Set.Ioc s 0, g θ) ∂unitMeasure =
      ∫ p : ℝ × ℝ, min p.1 p.2 * (g p.1 * g p.2) ∂(unitMeasure.prod unitMeasure) := by
  have hK := integrable_min_prod_unit hg
  have hlhs : ∫ s, s * g s * (∫ θ in Set.Ioc s 0, g θ) ∂unitMeasure =
      ∫ s, (∫ θ, (if s < θ then min s θ * (g s * g θ) else 0) ∂unitMeasure) ∂unitMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [integral_Ioc_to_unit s hs, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    by_cases h1 : s < θ
    · simp [h1, min_eq_left h1.le]; ring
    · simp [h1]
  rw [hlhs]
  exact two_mul_integral_lt_prod_symm hK (fun s θ => by rw [min_comm, mul_comm (g s)])

private lemma integral_sq_integral_Ioc_unit {g : ℝ → ℝ} (hg : Integrable g unitMeasure) :
    ∫ s, (∫ θ in Set.Ioc s 0, g θ) ^ 2 ∂unitMeasure =
      (∫ p : ℝ × ℝ, min p.1 p.2 * (g p.1 * g p.2) ∂(unitMeasure.prod unitMeasure)) +
        (∫ θ, g θ ∂unitMeasure) ^ 2 := by
  have hprod : Integrable (fun p : ℝ × ℝ => g p.1 * g p.2) (unitMeasure.prod unitMeasure) :=
    hg.mul_prod hg
  have hS : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.1 < q.2.1 ∧ q.1 < q.2.2} :=
    (measurableSet_lt measurable_fst measurable_snd.fst).inter
      (measurableSet_lt measurable_fst measurable_snd.snd)
  have h3 : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      if q.1 < q.2.1 ∧ q.1 < q.2.2 then g q.2.1 * g q.2.2 else 0)
      (unitMeasure.prod (unitMeasure.prod unitMeasure)) := by
    refine ((hprod.comp_snd unitMeasure).indicator hS).congr (ae_of_all _ fun q => ?_)
    by_cases hq : q.1 < q.2.1 ∧ q.1 < q.2.2 <;> simp [hq]
  have hsq_eq : ∀ s ∈ Set.Icc (-1 : ℝ) 0,
      (∫ θ in Set.Ioc s 0, g θ) ^ 2 =
        ∫ p : ℝ × ℝ, (if s < p.1 ∧ s < p.2 then g p.1 * g p.2 else 0)
          ∂(unitMeasure.prod unitMeasure) := by
    intro s hs
    let hs1 : ℝ → ℝ := fun θ => if s < θ then g θ else 0
    have hs1_eq : ∫ θ in Set.Ioc s 0, g θ = ∫ θ, hs1 θ ∂unitMeasure :=
      integral_Ioc_to_unit s hs
    rw [hs1_eq, sq, ← integral_prod_mul hs1 hs1]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only [hs1]
    by_cases h1 : s < p.1 <;> by_cases h2 : s < p.2 <;> simp [h1, h2]
  have hstep1 : ∫ s, (∫ θ in Set.Ioc s 0, g θ) ^ 2 ∂unitMeasure =
      ∫ p : ℝ × ℝ, (∫ s, (if s < p.1 ∧ s < p.2 then g p.1 * g p.2 else 0) ∂unitMeasure)
        ∂(unitMeasure.prod unitMeasure) := by
    rw [← integral_integral_swap h3]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact hsq_eq s hs
  rw [hstep1]
  have hstep2 : (∫ p : ℝ × ℝ, (∫ s, (if s < p.1 ∧ s < p.2 then g p.1 * g p.2 else 0) ∂unitMeasure)
        ∂(unitMeasure.prod unitMeasure)) =
      ∫ p : ℝ × ℝ, (min p.1 p.2 + 1) * (g p.1 * g p.2) ∂(unitMeasure.prod unitMeasure) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_unit_prod_Icc] with p ⟨hp1, hp2⟩
    have hm_icc : min p.1 p.2 ∈ Set.Icc (-1 : ℝ) 0 :=
      ⟨le_min hp1.1 hp2.1, (min_le_left _ _).trans hp1.2⟩
    have hae : (fun s => if s < p.1 ∧ s < p.2 then g p.1 * g p.2 else 0) =ᵐ[unitMeasure]
        Set.indicator (Set.Ico (-1 : ℝ) (min p.1 p.2)) (fun _ => g p.1 * g p.2) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      by_cases h1 : s < min p.1 p.2
      · have h12 : s < p.1 ∧ s < p.2 := lt_min_iff.mp h1
        have hm : s ∈ Set.Ico (-1 : ℝ) (min p.1 p.2) := ⟨hs.1, h1⟩
        simp [h12, hm]
      · have h12 : ¬(s < p.1 ∧ s < p.2) := fun hc => h1 (lt_min hc.1 hc.2)
        have hm : s ∉ Set.Ico (-1 : ℝ) (min p.1 p.2) := fun hc => h1 hc.2
        simp [h12, hm]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Ico, setIntegral_const,
      smul_eq_mul, Measure.real_def, unitMeasure_Ico_eq hm_icc,
      ENNReal.toReal_ofReal (by linarith [hm_icc.1])]
  rw [hstep2]
  have hsum : (fun p : ℝ × ℝ => (min p.1 p.2 + 1) * (g p.1 * g p.2)) =
      fun p : ℝ × ℝ => min p.1 p.2 * (g p.1 * g p.2) + g p.1 * g p.2 := by
    ext p; ring
  rw [hsum, integral_add (integrable_min_prod_unit hg) hprod, integral_prod_mul g g, sq]

public section

/-- Integrability of the Volterra tail $s \mapsto \int_s^0 g(\theta)\,d\theta$ on `unitMeasure`. -/
lemma integrable_unit_Ioc_tail {g : ℝ → ℝ} (hg : Integrable g unitMeasure) :
    Integrable (fun s => ∫ θ in Set.Ioc s 0, g θ) unitMeasure := by
  have hlt := integrable_lt_prod (hg.comp_snd unitMeasure)
  refine hlt.integral_prod_left.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (integral_Ioc_to_unit s hs).symm

/-- Square-integrability of the Volterra tail $s \mapsto \int_s^0 g(\theta)\,d\theta$ on
`unitMeasure`. -/
lemma memLp_unit_Ioc_tail {g : ℝ → ℝ} (hg : Integrable g unitMeasure) :
    MemLp (fun s => ∫ θ in Set.Ioc s 0, g θ) 2 unitMeasure := by
  have htail := integrable_unit_Ioc_tail hg
  refine MemLp.of_bound htail.aestronglyMeasurable (∫ θ, |g θ| ∂unitMeasure) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, integral_Ioc_to_unit s hs]
  have hf_int : Integrable (fun θ => if s < θ then g θ else 0) unitMeasure := by
    have hmeas : MeasurableSet {θ : ℝ | s < θ} := measurableSet_lt measurable_const measurable_id
    refine (hg.indicator hmeas).congr (ae_of_all _ fun θ => ?_)
    by_cases hθ : s < θ <;> simp [hθ]
  calc |∫ θ, (if s < θ then g θ else 0) ∂unitMeasure|
      ≤ ∫ θ, |if s < θ then g θ else 0| ∂unitMeasure := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun θ => if s < θ then g θ else 0)
    _ ≤ ∫ θ, |g θ| ∂unitMeasure := by
        refine integral_mono_ae hf_int.norm hg.norm (ae_of_all _ fun θ => ?_)
        by_cases hθ : s < θ
        · simp [hθ]
        · simp [hθ]

/-- Fubini-based integration-by-parts identity for $\phi(s) = x_0 - \int_s^0 g(\theta)\,d\theta$
against the weight $4 + 3s$ on $[-1, 0]$ with $\alpha = 1/4$. -/
theorem witness_ibp_identity (x₀ : ℝ) {g : ℝ → ℝ} (hg : Integrable g unitMeasure) :
    let φ : ℝ → ℝ := fun s => x₀ - ∫ θ in Set.Ioc s 0, g θ
    let I₀ : ℝ := ∫ θ, g θ ∂unitMeasure
    let w : ℝ := x₀ - I₀
    2 * ∫ s, φ s * (4 + 3 * s) * g s ∂unitMeasure +
        (1 / 2 : ℝ) * ∫ s, (4 + 3 * s) * φ s ^ 2 ∂unitMeasure =
      4 * x₀ ^ 2 - w ^ 2 + ∫ s, (-1 + (3 / 2 : ℝ) * s) * φ s ^ 2 ∂unitMeasure := by
  intro φ I₀ w
  have hmemφ : MemLp φ 2 unitMeasure := (memLp_const x₀).sub (memLp_unit_Ioc_tail hg)
  have hφ2_int : Integrable (fun s => φ s ^ 2) unitMeasure := by
    simpa only [sq, Pi.mul_def] using hmemφ.integrable_mul hmemφ
  have hsφ2_int : Integrable (fun s => s * φ s ^ 2) unitMeasure := by
    refine hφ2_int.mono' (measurable_id.aestronglyMeasurable.mul hφ2_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_mul]
    have habs : |s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    exact (mul_le_of_le_one_left (abs_nonneg (φ s ^ 2)) habs).trans_eq
      (abs_of_nonneg (sq_nonneg (φ s)))
  have h43φ2_int : Integrable (fun s => (4 + 3 * s) * φ s ^ 2) unitMeasure := by
    have hsplit : (fun s => (4 + 3 * s) * φ s ^ 2) =
        fun s => 4 * φ s ^ 2 + 3 * (s * φ s ^ 2) := by ext s; ring
    rw [hsplit]
    exact (hφ2_int.const_mul 4).add (hsφ2_int.const_mul 3)
  have h_sub_int : Integrable (fun s => (-1 + (3 / 2 : ℝ) * s) * φ s ^ 2) unitMeasure := by
    have hsplit : (fun s => (-1 + (3 / 2 : ℝ) * s) * φ s ^ 2) =
        fun s => (-1 : ℝ) * φ s ^ 2 + (3 / 2 : ℝ) * (s * φ s ^ 2) := by ext s; ring
    rw [hsplit]
    exact (hφ2_int.const_mul (-1)).add (hsφ2_int.const_mul _)
  have hmove : (1 / 2 : ℝ) * ∫ s, (4 + 3 * s) * φ s ^ 2 ∂unitMeasure -
      ∫ s, (-1 + (3 / 2 : ℝ) * s) * φ s ^ 2 ∂unitMeasure =
      3 * ∫ s, φ s ^ 2 ∂unitMeasure := by
    rw [← integral_const_mul, ← integral_sub (h43φ2_int.const_mul _) h_sub_int,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s => ?_); ring
  have hsg : Integrable (fun s => s * g s) unitMeasure := by
    refine hg.norm.mono' (measurable_id.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_mul]
    have habs : |s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    simpa only [Real.norm_eq_abs] using mul_le_of_le_one_left (abs_nonneg (g s)) habs
  have hlhs_eq : 2 * ∫ s, φ s * (4 + 3 * s) * g s ∂unitMeasure =
      4 * (2 * x₀ * I₀ - I₀ ^ 2) +
        3 * (2 * x₀ * ∫ s, s * g s ∂unitMeasure -
          ∫ p : ℝ × ℝ, min p.1 p.2 * (g p.1 * g p.2) ∂(unitMeasure.prod unitMeasure)) := by
    have htail_g : Integrable (fun s => (∫ θ in Set.Ioc s 0, g θ) * g s) unitMeasure := by
      have htail := memLp_unit_Ioc_tail hg
      obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧
          ∀ s ∈ Set.Icc (-1 : ℝ) 0, |∫ θ in Set.Ioc s 0, g θ| ≤ M := by
        refine ⟨∫ θ, |g θ| ∂unitMeasure, integral_nonneg (fun _ => abs_nonneg _), fun s hs => ?_⟩
        rw [integral_Ioc_to_unit s hs]
        have hf_int : Integrable (fun θ => if s < θ then g θ else 0) unitMeasure := by
          have hmeas : MeasurableSet {θ : ℝ | s < θ} :=
            measurableSet_lt measurable_const measurable_id
          refine (hg.indicator hmeas).congr (ae_of_all _ fun θ => ?_)
          by_cases hθ : s < θ <;> simp [hθ]
        calc |∫ θ, (if s < θ then g θ else 0) ∂unitMeasure|
            ≤ ∫ θ, |if s < θ then g θ else 0| ∂unitMeasure := by
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun θ => if s < θ then g θ else 0)
          _ ≤ ∫ θ, |g θ| ∂unitMeasure := by
              refine integral_mono_ae hf_int.norm hg.norm (ae_of_all _ fun θ => ?_)
              by_cases hθ : s < θ <;> simp [hθ]
      refine (hg.norm.const_mul M).mono'
        (htail.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hM s hs) le_rfl (abs_nonneg _) hM0
    have hstail_g : Integrable (fun s => s * g s * (∫ θ in Set.Ioc s 0, g θ)) unitMeasure := by
      refine htail_g.norm.mono' ((hsg.aestronglyMeasurable).mul
          (integrable_unit_Ioc_tail hg).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have habs : |s| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
      calc |s| * |g s| * |∫ θ in Set.Ioc s 0, g θ|
          = |s| * |(∫ θ in Set.Ioc s 0, g θ) * g s| := by rw [abs_mul]; ring
        _ ≤ 1 * |(∫ θ in Set.Ioc s 0, g θ) * g s| :=
            mul_le_mul_of_nonneg_right habs (abs_nonneg _)
        _ = ‖(∫ θ in Set.Ioc s 0, g θ) * g s‖ := by rw [one_mul, Real.norm_eq_abs]
    have hdecomp : (fun s => φ s * (4 + 3 * s) * g s) =
        fun s => 4 * (x₀ * g s - (∫ θ in Set.Ioc s 0, g θ) * g s) +
          3 * (x₀ * (s * g s) - s * g s * (∫ θ in Set.Ioc s 0, g θ)) := by
      ext s; dsimp only [φ]; ring
    have ha1 : Integrable (fun s => 4 * (x₀ * g s - (∫ θ in Set.Ioc s 0, g θ) * g s))
        unitMeasure := ((hg.const_mul x₀).sub htail_g).const_mul 4
    have ha2 : Integrable (fun s => 3 * (x₀ * (s * g s) - s * g s * (∫ θ in Set.Ioc s 0, g θ)))
        unitMeasure := ((hsg.const_mul x₀).sub hstail_g).const_mul 3
    have hint_decomp :
        ∫ s, (4 * (x₀ * g s - (∫ θ in Set.Ioc s 0, g θ) * g s) +
          3 * (x₀ * (s * g s) - s * g s * (∫ θ in Set.Ioc s 0, g θ))) ∂unitMeasure =
        4 * (x₀ * I₀ - ∫ s, (∫ θ in Set.Ioc s 0, g θ) * g s ∂unitMeasure) +
          3 * (x₀ * ∫ s, s * g s ∂unitMeasure -
            ∫ s, s * g s * (∫ θ in Set.Ioc s 0, g θ) ∂unitMeasure) := by
      rw [integral_add ha1 ha2, integral_const_mul, integral_const_mul,
        integral_sub (hg.const_mul x₀) htail_g, integral_sub (hsg.const_mul x₀) hstail_g,
        integral_const_mul, integral_const_mul]
    rw [hdecomp, hint_decomp]
    have h21 := two_mul_integral_Ioc_mul_unit hg
    have h22 := two_mul_integral_s_Ioc_mul_unit hg
    linarith
  have hphi_sq : ∫ s, φ s ^ 2 ∂unitMeasure =
      x₀ ^ 2 - 2 * x₀ * (∫ θ, θ * g θ ∂unitMeasure + I₀) +
        ((∫ p : ℝ × ℝ, min p.1 p.2 * (g p.1 * g p.2) ∂(unitMeasure.prod unitMeasure)) +
          I₀ ^ 2) := by
    have htail := integrable_unit_Ioc_tail hg
    have htail2 : Integrable (fun s => (∫ θ in Set.Ioc s 0, g θ) ^ 2) unitMeasure := by
      have hm := memLp_unit_Ioc_tail hg
      simpa only [sq, Pi.mul_def] using hm.integrable_mul hm
    have hsq : (fun s => φ s ^ 2) =
        fun s => (x₀ ^ 2 - 2 * x₀ * (∫ θ in Set.Ioc s 0, g θ)) +
          (∫ θ in Set.Ioc s 0, g θ) ^ 2 := by
      ext s; dsimp only [φ]; ring
    have hint1 : Integrable (fun s => x₀ ^ 2 - 2 * x₀ * ∫ θ in Set.Ioc s 0, g θ) unitMeasure :=
      (integrable_const (x₀ ^ 2)).sub (htail.const_mul (2 * x₀))
    have hint_split :
        ∫ s, ((x₀ ^ 2 - 2 * x₀ * (∫ θ in Set.Ioc s 0, g θ)) +
          (∫ θ in Set.Ioc s 0, g θ) ^ 2) ∂unitMeasure =
        (∫ _ : ℝ, x₀ ^ 2 ∂unitMeasure - 2 * x₀ * ∫ s, (∫ θ in Set.Ioc s 0, g θ) ∂unitMeasure) +
          ∫ s, (∫ θ in Set.Ioc s 0, g θ) ^ 2 ∂unitMeasure := by
      rw [integral_add hint1 htail2,
        integral_sub (integrable_const (x₀ ^ 2)) (htail.const_mul (2 * x₀)),
        integral_const_mul]
    rw [hsq, hint_split, integral_const]
    have huniv : (unitMeasure.real Set.univ) = 1 := by
      rw [Measure.real_def, unitMeasure_def, unitIntervalNeg_def]; simp
    have hI1 := integral_integral_Ioc_unit hg
    have hI1' : ∫ θ, (θ + 1) * g θ ∂unitMeasure = (∫ θ, θ * g θ ∂unitMeasure) + I₀ := by
      rw [show (fun θ => (θ + 1) * g θ) = fun θ => θ * g θ + g θ by ext θ; ring,
        integral_add hsg hg]
    have hI2 := integral_sq_integral_Ioc_unit hg
    rw [huniv, smul_eq_mul, one_mul, hI1, hI1', hI2]
  have hsg_eq : ∫ s, s * g s ∂unitMeasure = ∫ θ, θ * g θ ∂unitMeasure := rfl
  have hw_eq : w ^ 2 = x₀ ^ 2 - 2 * x₀ * I₀ + I₀ ^ 2 := by dsimp only [w]; ring
  linarith

private lemma measurePreserving_reflect_unit :
    MeasurePreserving (fun r : ℝ => -1 - r) unitMeasure unitMeasure := by
  have hvol : MeasurePreserving (fun r : ℝ => (-1 : ℝ) - r) volume volume :=
    Measure.measurePreserving_sub_left volume (-1 : ℝ)
  have hpre : (fun r : ℝ => (-1 : ℝ) - r) ⁻¹' unitIntervalNeg = unitIntervalNeg := by
    ext r
    simp only [Set.mem_preimage, unitIntervalNeg_def, Set.mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [unitMeasure_def]
  have hres := hvol.restrict_preimage_emb (measurableEmbedding_subLeft (-1 : ℝ)) unitIntervalNeg
  rwa [hpre] at hres

private lemma integral_Ioc_reflect (h : ℝ → ℝ) (r : ℝ) :
    ∫ θ in Set.Ioc r 0, h (-1 - θ) = ∫ u in Set.Ioc (-1 : ℝ) (-1 - r), h u := by
  have hvol : MeasurePreserving (fun θ : ℝ => (-1 : ℝ) - θ) volume volume :=
    Measure.measurePreserving_sub_left volume (-1 : ℝ)
  have hpre : (fun θ : ℝ => (-1 : ℝ) - θ) ⁻¹' Set.Ico (-1 : ℝ) (-1 - r) = Set.Ioc r 0 := by
    ext θ
    simp only [Set.mem_preimage, Set.mem_Ico, Set.mem_Ioc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have h1 := hvol.setIntegral_preimage_emb (measurableEmbedding_subLeft (-1 : ℝ))
    h (Set.Ico (-1 : ℝ) (-1 - r))
  rw [hpre] at h1
  rw [h1, integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo]

private lemma integral_reflect_unit (f : ℝ → ℝ) :
    ∫ r, f (-1 - r) ∂unitMeasure = ∫ s, f s ∂unitMeasure := by
  have hmp : MeasurePreserving (MeasurableEquiv.subLeft (-1 : ℝ)) unitMeasure unitMeasure :=
    measurePreserving_reflect_unit
  exact hmp.integral_comp' f

/-- Integrability of the Volterra head $s \mapsto \int_{-1}^s h(\theta)\,d\theta$ on
`unitMeasure`. -/
lemma integrable_unit_Ioc_head {h : ℝ → ℝ} (hh : Integrable h unitMeasure) :
    Integrable (fun s => ∫ θ in Set.Ioc (-1 : ℝ) s, h θ) unitMeasure := by
  let g : ℝ → ℝ := fun r => h (-1 - r)
  have hg : Integrable g unitMeasure :=
    measurePreserving_reflect_unit.integrable_comp_of_integrable hh
  have hcomp : Integrable ((fun r => ∫ θ in Set.Ioc r 0, g θ) ∘ fun s => -1 - s) unitMeasure :=
    measurePreserving_reflect_unit.integrable_comp_of_integrable (integrable_unit_Ioc_tail hg)
  refine hcomp.congr (ae_of_all _ fun s => ?_)
  change ∫ θ in Set.Ioc (-1 - s) 0, h (-1 - θ) = ∫ θ in Set.Ioc (-1 : ℝ) s, h θ
  rw [integral_Ioc_reflect h (-1 - s), sub_sub_cancel]

/-- Square-integrability of the Volterra head $s \mapsto \int_{-1}^s h(\theta)\,d\theta$ on
`unitMeasure`. -/
lemma memLp_unit_Ioc_head {h : ℝ → ℝ} (hh : Integrable h unitMeasure) :
    MemLp (fun s => ∫ θ in Set.Ioc (-1 : ℝ) s, h θ) 2 unitMeasure := by
  let g : ℝ → ℝ := fun r => h (-1 - r)
  have hg : Integrable g unitMeasure :=
    measurePreserving_reflect_unit.integrable_comp_of_integrable hh
  have hcomp : MemLp ((fun r => ∫ θ in Set.Ioc r 0, g θ) ∘ fun s => -1 - s) 2 unitMeasure :=
    (memLp_unit_Ioc_tail hg).comp_measurePreserving measurePreserving_reflect_unit
  refine hcomp.ae_eq (ae_of_all _ fun s => ?_)
  change ∫ θ in Set.Ioc (-1 - s) 0, h (-1 - θ) = ∫ θ in Set.Ioc (-1 : ℝ) s, h θ
  rw [integral_Ioc_reflect h (-1 - s), sub_sub_cancel]

/-- Dual-side Fubini integration-by-parts identity for
$\psi(s) = -\int_{-1}^s h(\theta)\,d\theta$ against the dual weight $1 - 3s$ on $[-1, 0]$. -/
theorem witness_dual_ibp_identity {h : ℝ → ℝ} (hh : Integrable h unitMeasure) :
    let ψ : ℝ → ℝ := fun s => -(∫ θ in Set.Ioc (-1 : ℝ) s, h θ)
    let ψ₀ : ℝ := -(∫ θ, h θ ∂unitMeasure)
    2 * ∫ s, ψ s * (1 - 3 * s) * h s ∂unitMeasure +
        (1 / 2 : ℝ) * ∫ s, (1 - 3 * s) * ψ s ^ 2 ∂unitMeasure =
      -(ψ₀ ^ 2) + ∫ s, (-(5 / 2 : ℝ) - (3 / 2 : ℝ) * s) * ψ s ^ 2 ∂unitMeasure := by
  intro ψ ψ₀
  let g : ℝ → ℝ := fun r => h (-1 - r)
  have hg : Integrable g unitMeasure :=
    measurePreserving_reflect_unit.integrable_comp_of_integrable hh
  have hibp := witness_ibp_identity 0 hg
  dsimp only at hibp
  have hφ : ∀ r : ℝ, (0 : ℝ) - ∫ θ in Set.Ioc r 0, g θ = ψ (-1 - r) := fun r => by
    dsimp only [g, ψ]
    rw [zero_sub, integral_Ioc_reflect h r]
  have hI₀ : ∫ θ, g θ ∂unitMeasure = -ψ₀ := by
    dsimp only [g, ψ₀]
    rw [integral_reflect_unit h, neg_neg]
  have h1 : ∫ r, (0 - ∫ θ in Set.Ioc r 0, g θ) * (4 + 3 * r) * g r ∂unitMeasure =
      ∫ s, ψ s * (1 - 3 * s) * h s ∂unitMeasure := by
    rw [← integral_reflect_unit (fun s => ψ s * (1 - 3 * s) * h s)]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    dsimp only
    rw [hφ r]
    dsimp only [g]
    ring
  have h2 : ∫ r, (4 + 3 * r) * (0 - ∫ θ in Set.Ioc r 0, g θ) ^ 2 ∂unitMeasure =
      ∫ s, (1 - 3 * s) * ψ s ^ 2 ∂unitMeasure := by
    rw [← integral_reflect_unit (fun s => (1 - 3 * s) * ψ s ^ 2)]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    dsimp only
    rw [hφ r]
    ring
  have h3 : ∫ r, (-1 + (3 / 2 : ℝ) * r) * (0 - ∫ θ in Set.Ioc r 0, g θ) ^ 2 ∂unitMeasure =
      ∫ s, (-(5 / 2 : ℝ) - (3 / 2 : ℝ) * s) * ψ s ^ 2 ∂unitMeasure := by
    rw [← integral_reflect_unit (fun s => (-(5 / 2 : ℝ) - (3 / 2 : ℝ) * s) * ψ s ^ 2)]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    dsimp only
    rw [hφ r]
    ring
  rw [h1, h2, h3, hI₀] at hibp
  linarith

end

end Papers.arxiv_2605_16631
