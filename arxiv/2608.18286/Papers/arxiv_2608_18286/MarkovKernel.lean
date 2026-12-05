module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damjana Kokol Bukovšek, Nik Stopar,
   Wolfgang Trutschnig, "How far are $d$-dimensional copulas with uniform $(d-1)$-marginals from
   (total) independence?", arXiv:2608.18286, https://arxiv.org/abs/2608.18286, DOI:
   https://doi.org/10.1016/j.spl.2026.110948. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18286.Defs

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Unit-Cube Lebesgue Measure and `(d - 1)`-Markov Kernels of Copulas

This module formalizes the `m`-dimensional unit-cube Lebesgue measure $\lambda_m$ and the
$(d - 1)$-Markov kernel representation $K_A$ of copulas in the linkage family
$\hat{\mathcal{C}}_{m+1}$ from Section 2 of Kokol Bukovšek, Stopar, and Trutschnig
(`arXiv:2608.18286`), together with almost-sure uniqueness via $\pi$-system uniqueness.

## Main declarations

* `Papers.arxiv_2608_18286.unitCubeMeasure`: `m`-dimensional Lebesgue measure on `[0, 1]^m`.
* `Papers.arxiv_2608_18286.IsCopulaMarkovKernel`: regular conditional CDF kernel predicate for
  `(m + 1)`-copulas with respect to `unitCubeMeasure m`.
* `Papers.arxiv_2608_18286.isCopulaMarkovKernel_indep`: constant Markov kernel of the
  independence copula `MultivariateCopula.indep (m + 1)`.
* `Papers.arxiv_2608_18286.measure_eq_of_isPiSystem`: $\pi$-system uniqueness criterion for
  finite measures.
* `Papers.arxiv_2608_18286.isCopulaMarkovKernel_ae_eq`: almost-sure uniqueness of
  `(d - 1)`-Markov kernels.

## Source correspondence

* Section 2 (`\label{sec:2}`, `manuscript.tex`): definitions of
  $\lambda_{d-1}$, $(d - 1)$-Markov kernel $K_A$, disintegration, and almost-sure uniqueness.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2608_18286

/-! ### 1. Unit-Cube Lebesgue Measure `λ_m` -/

/-- The `m`-dimensional Lebesgue measure on the unit cube `[0, 1]^m`, defined as the `m`-fold
product of `unitUniformMeasure`. -/
def unitCubeMeasure (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi (fun _ : Fin m ↦ unitUniformMeasure)

/-- Definitional unfolding of `unitCubeMeasure`. -/
theorem unitCubeMeasure_def (m : ℕ) :
    unitCubeMeasure m = Measure.pi (fun _ : Fin m ↦ unitUniformMeasure) := (rfl)

/-- `unitCubeMeasure m` is a probability measure for every `m : ℕ`. -/
instance instIsProbabilityMeasureUnitCubeMeasure (m : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure m) := by
  rw [unitCubeMeasure_def]
  infer_instance

/-- Coordinate evaluation `x ↦ x i` pushes `unitCubeMeasure m` forward to `unitUniformMeasure`. -/
theorem map_eval_unitCubeMeasure (m : ℕ) (i : Fin m) :
    (unitCubeMeasure m).map (fun x : Fin m → ℝ ↦ x i) = unitUniformMeasure :=
  (measurePreserving_eval (fun _ : Fin m ↦ unitUniformMeasure) i).map_eq

/-- Almost every point under `unitCubeMeasure m` has all coordinates in `[0, 1]`. -/
theorem ae_mem_Icc_unitCubeMeasure (m : ℕ) :
    ∀ᵐ x ∂(unitCubeMeasure m), ∀ i : Fin m, x i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  have hmap := map_eval_unitCubeMeasure m i
  have hae :
      ∀ᵐ y ∂((unitCubeMeasure m).map (fun x : Fin m → ℝ ↦ x i)), y ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hmap]
    exact ae_mem_Icc_unitUniformMeasure
  exact (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Icc).mp hae

/-- Real measure of the sublevel box `∏ i, (-∞, u i]` under `unitCubeMeasure m` equals
`(MultivariateCopula.indep m) u`. -/
theorem measureReal_sublevel_unitCubeMeasure {m : ℕ} (u : Fin m → unitInterval) :
    (unitCubeMeasure m).real (Set.pi Set.univ (fun i ↦ Set.Iic (u i : ℝ))) =
      (MultivariateCopula.indep m) u := by
  rw [measureReal_def, unitCubeMeasure_def, Measure.pi_pi, ENNReal.toReal_prod,
    MultivariateCopula.indep_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def, measureReal_Iic_unitUniformMeasure_of_mem_Icc ⟨(u i).2.1, (u i).2.2⟩]

/-- Simp-normal-form version of `measureReal_sublevel_unitCubeMeasure` on `Set.Iic`. -/
@[simp]
theorem measureReal_Iic_unitCubeMeasure {m : ℕ} (u : Fin m → unitInterval) :
    (unitCubeMeasure m).real (Set.Iic fun i ↦ (u i : ℝ)) =
      (MultivariateCopula.indep m) u := by
  rw [← Set.pi_univ_Iic, measureReal_sublevel_unitCubeMeasure]

/-! ### 2. `(d - 1)`-Markov Kernels of Copulas and Uniqueness -/

/-- A function `K : (Fin m → ℝ) → ℝ → ℝ` is a regular conditional distribution (Markov) kernel of
the last coordinate given the first `m` coordinates for `C : MultivariateCopula (m + 1)` with
respect to `unitCubeMeasure m` if every slice `K x` is a unit-interval CDF, every section
`x ↦ K x y` is measurable, and integrating `K · v` over every sublevel box `∏ i, (-∞, u i]`
recovers `C (Fin.snoc u v)`. -/
def IsCopulaMarkovKernel {m : ℕ} (C : MultivariateCopula (m + 1))
    (K : (Fin m → ℝ) → ℝ → ℝ) : Prop :=
  (∀ x, IsUnitCdf (K x)) ∧
  (∀ y, Measurable (fun x ↦ K x y)) ∧
  (∀ (u : Fin m → unitInterval) (v : unitInterval),
    (∫ x in Set.pi Set.univ (fun i ↦ Set.Iic (u i : ℝ)), K x (v : ℝ) ∂(unitCubeMeasure m)) =
      C (Fin.snoc u v))

/-- Definitional unfolding of `IsCopulaMarkovKernel`. -/
theorem isCopulaMarkovKernel_def {m : ℕ} {C : MultivariateCopula (m + 1)}
    {K : (Fin m → ℝ) → ℝ → ℝ} :
    IsCopulaMarkovKernel C K ↔
      (∀ x, IsUnitCdf (K x)) ∧
      (∀ y, Measurable (fun x ↦ K x y)) ∧
      (∀ (u : Fin m → unitInterval) (v : unitInterval),
        (∫ x in Set.pi Set.univ (fun i ↦ Set.Iic (u i : ℝ)), K x (v : ℝ) ∂(unitCubeMeasure m)) =
          C (Fin.snoc u v)) :=
  Iff.rfl

/-- Simp characterization of `IsCopulaMarkovKernel`. -/
@[simp, grind =]
theorem isCopulaMarkovKernel_iff {m : ℕ} {C : MultivariateCopula (m + 1)}
    {K : (Fin m → ℝ) → ℝ → ℝ} :
    IsCopulaMarkovKernel C K ↔
      (∀ x, IsUnitCdf (K x)) ∧
      (∀ y, Measurable (fun x ↦ K x y)) ∧
      (∀ (u : Fin m → unitInterval) (v : unitInterval),
        (∫ x in Set.pi Set.univ (fun i ↦ Set.Iic (u i : ℝ)), K x (v : ℝ) ∂(unitCubeMeasure m)) =
          C (Fin.snoc u v)) :=
  Iff.rfl

namespace IsCopulaMarkovKernel

/-- Every slice `K x` of a copula Markov kernel is a unit-interval CDF. -/
theorem isUnitCdf {m : ℕ} {C : MultivariateCopula (m + 1)} {K : (Fin m → ℝ) → ℝ → ℝ}
    (hK : IsCopulaMarkovKernel C K) (x : Fin m → ℝ) : IsUnitCdf (K x) :=
  hK.1 x

/-- Every section `x ↦ K x y` of a copula Markov kernel is measurable. -/
theorem measurable_left {m : ℕ} {C : MultivariateCopula (m + 1)} {K : (Fin m → ℝ) → ℝ → ℝ}
    (hK : IsCopulaMarkovKernel C K) (y : ℝ) : Measurable (fun x ↦ K x y) :=
  hK.2.1 y

/-- Integrating a copula Markov kernel over `∏ i, (-∞, u i]` recovers `C (Fin.snoc u v)`. -/
theorem integral_eq {m : ℕ} {C : MultivariateCopula (m + 1)} {K : (Fin m → ℝ) → ℝ → ℝ}
    (hK : IsCopulaMarkovKernel C K) (u : Fin m → unitInterval) (v : unitInterval) :
    (∫ x in Set.pi Set.univ (fun i ↦ Set.Iic (u i : ℝ)), K x (v : ℝ) ∂(unitCubeMeasure m)) =
      C (Fin.snoc u v) :=
  hK.2.2 u v

/-- Any copula admitting a Markov kernel with respect to `unitCubeMeasure m` belongs to the
linkage family $\hat{\mathcal{C}}_{m+1}$. -/
theorem isLinkageCopula {m : ℕ} {C : MultivariateCopula (m + 1)} {K : (Fin m → ℝ) → ℝ → ℝ}
    (hK : IsCopulaMarkovKernel C K) : IsLinkageCopula C := by
  rw [isLinkageCopula_def]
  ext u
  rw [MultivariateCopula.marginalLast_apply, ← hK.integral_eq u 1]
  have hone : ∀ x, K x ((1 : unitInterval) : ℝ) = 1 := fun x ↦ by
    simpa using (hK.isUnitCdf x).eq_one_of_one_le le_rfl
  rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic)
    (fun x _ ↦ hone x), setIntegral_const, smul_eq_mul, mul_one,
    measureReal_sublevel_unitCubeMeasure, MultivariateCopula.indep_apply]

/-- Integrating `K x y` over the entire space `unitCubeMeasure m` yields `cdf unitUniformMeasure y`
for every real `y : ℝ`. -/
theorem integral_eq_cdf {m : ℕ} {C : MultivariateCopula (m + 1)} {K : (Fin m → ℝ) → ℝ → ℝ}
    (hK : IsCopulaMarkovKernel C K) (y : ℝ) :
    (∫ x, K x y ∂(unitCubeMeasure m)) = cdf unitUniformMeasure y := by
  rw [cdf_unitUniformMeasure]
  rcases lt_or_ge y 0 with hy0 | hy0
  · have hzero : ∀ x, K x y = 0 := fun x ↦ (hK.isUnitCdf x).eq_zero_of_lt_zero hy0
    simp [hzero, hy0.le]
  · rcases le_or_gt 1 y with hy1 | hy1
    · have hone : ∀ x, K x y = 1 := fun x ↦ (hK.isUnitCdf x).eq_one_of_one_le hy1
      simp [hone, min_eq_right hy1]
    · let v : unitInterval := ⟨y, hy0, hy1.le⟩
      have huniv : Set.pi Set.univ (fun _ : Fin m ↦ Set.Iic (1 : ℝ)) =ᵐ[
          unitCubeMeasure m] Set.univ := by
        refine Filter.eventuallyEqSet_iff.mpr ?_
        filter_upwards [ae_mem_Icc_unitCubeMeasure m] with x hx
        simp only [Set.mem_univ_pi, Set.mem_Iic, Set.mem_univ, iff_true]
        exact fun i ↦ (hx i).2
      have hset : (∫ x, K x y ∂(unitCubeMeasure m)) =
          ∫ x in Set.pi Set.univ (fun _ : Fin m ↦ Set.Iic (1 : ℝ)),
            K x (v : ℝ) ∂(unitCubeMeasure m) := by
        rw [setIntegral_congr_set huniv, setIntegral_univ]
      have hsnoc : Fin.snoc (1 : Fin m → unitInterval) v =
          Function.update (1 : Fin (m + 1) → unitInterval) (Fin.last m) v := by
        ext k
        refine Fin.lastCases ?_ ?_ k
        · simp
        · intro i
          simp
      rw [hset]
      change (∫ x in Set.pi Set.univ
          (fun i : Fin m ↦ Set.Iic (((1 : Fin m → unitInterval) i : ℝ))),
        K x (v : ℝ) ∂(unitCubeMeasure m)) = max 0 (min y 1)
      rw [hK.integral_eq (1 : Fin m → unitInterval) v, hsnoc,
        C.uniform_margin (Fin.last m) v, min_eq_left hy1.le, max_eq_right hy0]

end IsCopulaMarkovKernel

private lemma isUnitCdf_cdf_unitUniformMeasure :
    IsUnitCdf (fun y ↦ cdf unitUniformMeasure y) := by
  rw [isUnitCdf_def]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y₁ y₂ h12
    simp only [cdf_unitUniformMeasure]
    exact max_le_max le_rfl (min_le_min h12 le_rfl)
  · intro y
    have hcont : Continuous (fun t ↦ cdf unitUniformMeasure t) := by
      simp only [cdf_unitUniformMeasure]
      exact continuous_const.max (continuous_id'.min continuous_const)
    exact hcont.continuousWithinAt
  · intro y hy
    simp [cdf_unitUniformMeasure, hy.le]
  · intro y hy
    simp [cdf_unitUniformMeasure, min_eq_right hy]

/-- The independence copula `MultivariateCopula.indep (m + 1)` admits the constant Markov kernel
`K x y := cdf unitUniformMeasure y`. -/
theorem isCopulaMarkovKernel_indep (m : ℕ) :
    IsCopulaMarkovKernel (MultivariateCopula.indep (m + 1))
      (fun _ y ↦ cdf unitUniformMeasure y) := by
  refine ⟨fun _ ↦ isUnitCdf_cdf_unitUniformMeasure, fun _ ↦ measurable_const, fun u v ↦ ?_⟩
  rw [setIntegral_const, smul_eq_mul, measureReal_sublevel_unitCubeMeasure,
    cdf_unitUniformMeasure, min_eq_left v.2.2, max_eq_right v.2.1,
    MultivariateCopula.indep_apply, MultivariateCopula.indep_apply, Fin.prod_univ_castSucc]
  simp [mul_comm]

/-- Two finite measures on a measurable space generated by a $\pi$-system `C` coincide whenever
they agree on `Set.univ` and on every member of `C`. -/
theorem measure_eq_of_isPiSystem {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] {C : Set (Set α)} (h_pi : IsPiSystem C)
    (h_gen : (inferInstance : MeasurableSpace α) = MeasurableSpace.generateFrom C)
    (h_univ : μ Set.univ = ν Set.univ) (h_basic : ∀ s ∈ C, μ s = ν s) :
    μ = ν := by
  have hfin_ν : IsFiniteMeasure ν := ⟨h_univ ▸ measure_lt_top μ Set.univ⟩
  ext s hs
  refine MeasurableSpace.induction_on_inter h_gen h_pi (by simp)
    (fun t ht ↦ h_basic t ht)
    (fun t htm ih ↦ ?_)
    (fun f hfd hfm ih ↦ ?_) s hs
  · rw [measure_compl htm (measure_ne_top μ t), measure_compl htm (measure_ne_top ν t), h_univ, ih]
  · rw [measure_iUnion hfd hfm, measure_iUnion hfd hfm]
    exact tsum_congr ih

private lemma isPiSystem_sublevel_pi (m : ℕ) :
    IsPiSystem (Set.range fun x : Fin m → ℝ ↦ Set.pi Set.univ (fun i ↦ Set.Iic (x i))) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _
  refine ⟨fun i ↦ min (x i) (y i), ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Iic, le_min_iff]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun ⟨hx, hy⟩ i ↦ ⟨hx i, hy i⟩⟩

private lemma measurableSpace_eq_generateFrom_sublevel_pi (m : ℕ) :
    (inferInstance : MeasurableSpace (Fin m → ℝ)) =
      MeasurableSpace.generateFrom
        (Set.range fun x : Fin m → ℝ ↦ Set.pi Set.univ (fun i ↦ Set.Iic (x i))) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · refine iSup_le fun i ↦ ?_
    change MeasurableSpace.comap (fun b : Fin m → ℝ ↦ b i) (borel ℝ) ≤ _
    rw [borel_eq_generateFrom_Iic ℝ, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    have hunion : (fun x : Fin m → ℝ ↦ x i) ⁻¹' Set.Iic a =
        ⋃ n : ℕ, Set.pi Set.univ (fun j ↦ Set.Iic (if j = i then a else (n : ℝ))) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, Set.mem_univ_pi]
      refine ⟨fun hxi ↦ ?_, fun ⟨n, hn⟩ ↦ by simpa using hn i⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (Finset.sup' Finset.univ ⟨i, Finset.mem_univ i⟩
        (fun j ↦ max 0 (x j)))
      refine ⟨n, fun j ↦ ?_⟩
      split_ifs with hji
      · simpa [hji] using hxi
      · have hle := Finset.le_sup' (fun k : Fin m ↦ max 0 (x k)) (Finset.mem_univ j)
        exact (le_max_right 0 (x j)).trans (hle.trans hn)
    rw [hunion]
    exact MeasurableSet.iUnion fun n ↦
      MeasurableSpace.measurableSet_generateFrom ⟨_, rfl⟩
  · rintro _ ⟨x, rfl⟩
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic

/-- Almost-sure uniqueness of `(d - 1)`-Markov kernels: any two Markov kernels `K₁, K₂` for the
same copula `C` agree for `unitCubeMeasure m`-almost every `x` at every `y : ℝ`. -/
theorem isCopulaMarkovKernel_ae_eq {m : ℕ} {C : MultivariateCopula (m + 1)}
    {K₁ K₂ : (Fin m → ℝ) → ℝ → ℝ}
    (hK₁ : IsCopulaMarkovKernel C K₁) (hK₂ : IsCopulaMarkovKernel C K₂) :
    ∀ᵐ x ∂(unitCubeMeasure m), ∀ y : ℝ, K₁ x y = K₂ x y := by
  have hrat : ∀ q : ℚ, ∀ᵐ x ∂(unitCubeMeasure m), K₁ x q = K₂ x q := by
    intro q
    rcases lt_or_ge (q : ℝ) 0 with hq0 | hq0
    · exact Filter.Eventually.of_forall fun x ↦ by
        rw [(hK₁.isUnitCdf x).eq_zero_of_lt_zero hq0, (hK₂.isUnitCdf x).eq_zero_of_lt_zero hq0]
    · rcases le_or_gt 1 (q : ℝ) with hq1 | hq1
      · exact Filter.Eventually.of_forall fun x ↦ by
          rw [(hK₁.isUnitCdf x).eq_one_of_one_le hq1, (hK₂.isUnitCdf x).eq_one_of_one_le hq1]
      · let v : unitInterval := ⟨q, hq0, hq1.le⟩
        let f₁ : (Fin m → ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (K₁ x (v : ℝ))
        let f₂ : (Fin m → ℝ) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (K₂ x (v : ℝ))
        let ν₁ : Measure (Fin m → ℝ) := (unitCubeMeasure m).withDensity f₁
        let ν₂ : Measure (Fin m → ℝ) := (unitCubeMeasure m).withDensity f₂
        have hf₁_meas : Measurable f₁ := (hK₁.measurable_left _).ennreal_ofReal
        have hf₂_meas : Measurable f₂ := (hK₂.measurable_left _).ennreal_ofReal
        have hbox_eq : ∀ x : Fin m → ℝ,
            ν₁ (Set.pi Set.univ (fun i ↦ Set.Iic (x i))) =
              ν₂ (Set.pi Set.univ (fun i ↦ Set.Iic (x i))) := by
          intro x
          by_cases hneg : ∃ i : Fin m, x i < 0
          · obtain ⟨i₀, hi₀⟩ := hneg
            have hnull : unitCubeMeasure m (Set.pi Set.univ (fun i ↦ Set.Iic (x i))) = 0 := by
              refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.mp (ae_mem_Icc_unitCubeMeasure m))
              intro hall
              have hzi := hz i₀ trivial
              simp only [Set.mem_Iic] at hzi
              linarith [(hall i₀).1]
            have h1 : ν₁ (Set.pi Set.univ (fun i ↦ Set.Iic (x i))) = 0 :=
              withDensity_absolutelyContinuous _ _ hnull
            have h2 : ν₂ (Set.pi Set.univ (fun i ↦ Set.Iic (x i))) = 0 :=
              withDensity_absolutelyContinuous _ _ hnull
            rw [h1, h2]
          · push Not at hneg
            let u : Fin m → unitInterval := fun i ↦ Set.projIcc 0 1 zero_le_one (x i)
            have hae_set : Set.pi Set.univ (fun i ↦ Set.Iic (x i)) =ᵐ[unitCubeMeasure m]
                Set.pi Set.univ (fun i ↦ Set.Iic (u i : ℝ)) := by
              refine Filter.eventuallyEqSet_iff.mpr ?_
              filter_upwards [ae_mem_Icc_unitCubeMeasure m] with z hz
              simp only [Set.mem_univ_pi, Set.mem_Iic]
              refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
              · dsimp only [u]
                rw [Set.coe_projIcc]
                exact le_max_of_le_right (le_min (hz i).2 (h i))
              · have hzi := h i
                dsimp only [u] at hzi
                rw [Set.coe_projIcc, max_eq_right (le_min zero_le_one (hneg i))] at hzi
                exact hzi.trans (min_le_right _ _)
            have hν₁_congr : ν₁ (Set.pi Set.univ (fun i ↦ Set.Iic (x i))) =
                ν₁ (Set.pi Set.univ (fun i ↦ Set.Iic (u i : ℝ))) :=
              measure_congr (Filter.eventuallyEqSet_iff.mpr (ae_iff.mpr
                (withDensity_absolutelyContinuous (unitCubeMeasure m) f₁
                  (ae_iff.mp (Filter.eventuallyEqSet_iff.mp hae_set)))))
            have hν₂_congr : ν₂ (Set.pi Set.univ (fun i ↦ Set.Iic (x i))) =
                ν₂ (Set.pi Set.univ (fun i ↦ Set.Iic (u i : ℝ))) :=
              measure_congr (Filter.eventuallyEqSet_iff.mpr (ae_iff.mpr
                (withDensity_absolutelyContinuous (unitCubeMeasure m) f₂
                  (ae_iff.mp (Filter.eventuallyEqSet_iff.mp hae_set)))))
            have hB_meas : MeasurableSet (Set.pi Set.univ (fun i ↦ Set.Iic (u i : ℝ))) :=
              MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
            have hint₁ : IntegrableOn (fun z ↦ K₁ z (v : ℝ))
                (Set.pi Set.univ (fun i ↦ Set.Iic (u i : ℝ))) (unitCubeMeasure m) :=
              Integrable.integrableOn (Integrable.of_bound
                (hK₁.measurable_left _).aestronglyMeasurable
                1 (Filter.Eventually.of_forall fun z ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg ((hK₁.isUnitCdf z).mem_Icc _).1]
                  exact ((hK₁.isUnitCdf z).mem_Icc _).2))
            have hint₂ : IntegrableOn (fun z ↦ K₂ z (v : ℝ))
                (Set.pi Set.univ (fun i ↦ Set.Iic (u i : ℝ))) (unitCubeMeasure m) :=
              Integrable.integrableOn (Integrable.of_bound
                (hK₂.measurable_left _).aestronglyMeasurable
                1 (Filter.Eventually.of_forall fun z ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg ((hK₂.isUnitCdf z).mem_Icc _).1]
                  exact ((hK₂.isUnitCdf z).mem_Icc _).2))
            rw [hν₁_congr, hν₂_congr]
            dsimp only [ν₁, ν₂]
            rw [withDensity_apply f₁ hB_meas, withDensity_apply f₂ hB_meas,
              ← ofReal_integral_eq_lintegral_ofReal hint₁
                (Filter.Eventually.of_forall fun z ↦ ((hK₁.isUnitCdf z).mem_Icc _).1),
              ← ofReal_integral_eq_lintegral_ofReal hint₂
                (Filter.Eventually.of_forall fun z ↦ ((hK₂.isUnitCdf z).mem_Icc _).1),
              hK₁.integral_eq u v, hK₂.integral_eq u v]
        have huniv : ν₁ Set.univ = ν₂ Set.univ := by
          have h1 : (Set.univ : Set (Fin m → ℝ)) =
              Set.pi Set.univ (fun _ : Fin m ↦ Set.Iic (1 : ℝ)) ∪
                (Set.univ \ Set.pi Set.univ (fun _ : Fin m ↦ Set.Iic (1 : ℝ))) :=
            (Set.union_sdiff_cancel (Set.subset_univ _)).symm
          have hB1 : MeasurableSet (Set.pi Set.univ (fun _ : Fin m ↦ Set.Iic (1 : ℝ))) :=
            MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic
          have hnull_compl :
              unitCubeMeasure m
                (Set.univ \ Set.pi Set.univ (fun _ : Fin m ↦ Set.Iic (1 : ℝ))) = 0 := by
            refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.mp (ae_mem_Icc_unitCubeMeasure m))
            intro hall
            exact hz.2 fun i _ ↦ (hall i).2
          rw [h1, measure_union disjoint_sdiff_self_right (MeasurableSet.univ.diff hB1),
            measure_union disjoint_sdiff_self_right (MeasurableSet.univ.diff hB1),
            withDensity_absolutelyContinuous _ _ hnull_compl,
            withDensity_absolutelyContinuous _ _ hnull_compl, add_zero, add_zero]
          exact hbox_eq (fun _ ↦ 1)
        have hfin₁ : IsFiniteMeasure ν₁ := by
          refine ⟨?_⟩
          rw [huniv]
          dsimp only [ν₂]
          rw [withDensity_apply f₂ MeasurableSet.univ]
          calc ∫⁻ z in Set.univ, f₂ z ∂(unitCubeMeasure m)
              ≤ ∫⁻ _ in Set.univ, (1 : ℝ≥0∞) ∂(unitCubeMeasure m) :=
                setLIntegral_mono' MeasurableSet.univ fun z _ ↦
                  ENNReal.ofReal_le_one.mpr ((hK₂.isUnitCdf z).mem_Icc _).2
            _ = 1 := by simp
            _ < ⊤ := ENNReal.one_lt_top
        have hν_eq : ν₁ = ν₂ :=
          measure_eq_of_isPiSystem (isPiSystem_sublevel_pi m)
            (measurableSpace_eq_generateFrom_sublevel_pi m) huniv
            (by rintro _ ⟨x, rfl⟩; exact hbox_eq x)
        have hlint_lt : ∫⁻ z, f₁ z ∂(unitCubeMeasure m) ≠ ⊤ := by
          have : ∫⁻ z, f₁ z ∂(unitCubeMeasure m) = ν₁ Set.univ := by
            rw [← setLIntegral_univ]
            dsimp only [ν₁]
            exact (withDensity_apply f₁ MeasurableSet.univ).symm
          rw [this]
          exact measure_ne_top ν₁ Set.univ
        have hf_ae : f₁ =ᵐ[unitCubeMeasure m] f₂ :=
          (withDensity_eq_iff hf₁_meas.aemeasurable hf₂_meas.aemeasurable hlint_lt).mp hν_eq
        filter_upwards [hf_ae] with x hx
        have h1_nonneg := ((hK₁.isUnitCdf x).mem_Icc (v : ℝ)).1
        have h2_nonneg := ((hK₂.isUnitCdf x).mem_Icc (v : ℝ)).1
        exact (ENNReal.ofReal_eq_ofReal_iff h1_nonneg h2_nonneg).mp hx
  filter_upwards [ae_all_iff.mpr hrat] with x hx y
  have hq_ex : ∀ n : ℕ, ∃ q : ℚ, y < (q : ℝ) ∧ (q : ℝ) < y + 1 / ((n : ℝ) + 1) :=
    fun n ↦ exists_rat_btwn (lt_add_of_pos_right y (div_pos one_pos (by positivity)))
  choose q hqy hqlt using hq_ex
  have hq_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 y) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := y))
      (by simpa using (tendsto_const_nhds (x := y)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      (fun n ↦ (hqy n).le) (fun n ↦ (hqlt n).le)
  have hq_nhds : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝[Set.Ici y] y) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_lim
      (Filter.Eventually.of_forall fun n ↦ (hqy n).le)
  have h1 : Tendsto (fun n : ℕ ↦ K₁ x (q n)) atTop (𝓝 (K₁ x y)) :=
    ((hK₁.isUnitCdf x).continuousWithinAt y).tendsto.comp hq_nhds
  have h2 : Tendsto (fun n : ℕ ↦ K₂ x (q n)) atTop (𝓝 (K₂ x y)) :=
    ((hK₂.isUnitCdf x).continuousWithinAt y).tendsto.comp hq_nhds
  have heq_seq : (fun n : ℕ ↦ K₁ x (q n)) = fun n : ℕ ↦ K₂ x (q n) := funext fun n ↦ hx (q n)
  rw [heq_seq] at h1
  exact tendsto_nhds_unique h1 h2

end Papers.arxiv_2608_18286
