module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Hore, Rina Foygel Barber,
   "Distribution-free certificate of similarity between distributions with blurred total
   variation distance", arXiv:2602.05862 (v3), https://arxiv.org/abs/2602.05862. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05862.ConfidenceBounds
public import Papers.arxiv_2602_05862.MonteCarloExpectations

import PaperLib.Probability.Concentration.BoundedDifferences
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Monte Carlo Distribution-Free Confidence Bounds

This module proves the Monte Carlo distribution-free upper and lower confidence bounds
(`thm:monte_carlo_ucb`, including both the `DF-UCB` from Section~\ref{sec:monte_carlo_approximation}
and the extended `DF-LCB` from Appendix~\ref{app:proof_of_monte_carlo_confidence_bounds}) of
`arXiv:2602.05862v3`.

## Main declarations

- `Papers.«arxiv-2602.05862».thm_monte_carlo_ucb`,
  `Papers.«arxiv-2602.05862».thm_monte_carlo_lcb`,
  `Papers.«arxiv-2602.05862».thm_monte_carlo`

## Source correspondence

- `main.tex` (`arXiv:2602.05862v3`):
  - `\label{thm:monte_carlo_ucb}` (`main.tex:424-430`, extended version `main.tex:1271-1359`):
    `thm_monte_carlo_ucb`, `thm_monte_carlo_lcb`, `thm_monte_carlo`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_05862

section MonteCarloBounds

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- **Theorem (`thm:monte_carlo_ucb`, UCB part)**: `mcUCB` is a `DF-UCB` at level `1 - α` for all
`d ≥ 0`, `n, m, B ≥ 1`, `h > 0`, `α ∈ (0, 1)`. -/
theorem thm_monte_carlo_ucb {d n m B : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hB : 1 ≤ B)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) :
    IsDFUCB (fun P Q ↦ blurredTvDist P Q ψ h) α
      (fun z ↦ mcUCB (B := B) hn hm hψ h α z) := by
  refine (isDFUCB_iff _ _ _).2 fun P Q _ _ ↦ ?_
  have hα2_0 : 0 < α / 2 := half_pos hα0
  have hα2_1 : α / 2 < 1 := by linarith
  let A : Set (((Fin n → Euc d) × (Fin m → Euc d)) × I) :=
    {z | blurredTvDist P Q ψ h ≤ naiveUCB ψ h (α / 2) z.1.1 z.1.2}
  let C : Set (((Fin n → Euc d) × (Fin m → Euc d)) × I) :=
    {z | blurredTvDist (empMeasure z.1.1) (empMeasure z.1.2) ψ h ≤
      mcEstEmp ψ h z.1.1 z.1.2 (mcSeedDecode n m B hn hm hψ z.2).1 + mcEpsTerm B (α / 2)}
  have hA : 1 - α / 2 ≤ (randomizedSampleLaw n m P Q).real A :=
    (isDFUCB_iff _ _ _).1 (thm_naive_confidence_bounds_ucb hn hm hψ hh hα2_0 hα2_1) P Q
  have hC : 1 - α / 2 ≤ (randomizedSampleLaw n m P Q).real C :=
    randomizedSampleLaw_mcEstEmp_upper_tail hn hm hB P Q hψ hh hα2_0 hα2_1
  have hA_eq : A = {z : ((Fin n → Euc d) × (Fin m → Euc d)) × I |
      blurredTvDist P Q ψ h ≤
        blurredTvDist (empMeasure z.1.1) (empMeasure z.1.2) ψ h + epsTerm n m (α / 2)} := by
    ext z; simp only [A, naiveUCB_def, Set.mem_ofPred_eq]
  have hA_meas : MeasurableSet A := by
    rw [hA_eq]
    exact measurableSet_le measurable_const
      (((measurable_blurredTvDist_emp hn hm hψ hh).comp measurable_fst).add measurable_const)
  have hmc_meas : Measurable fun z : ((Fin n → Euc d) × (Fin m → Euc d)) × I ↦
      mcEstEmp ψ h z.1.1 z.1.2 (mcSeedDecode n m B hn hm hψ z.2).1 :=
    (measurable_mcEstEmp_pair hψ hh).comp
      (measurable_fst.prodMk (measurable_fst.comp
        ((measurable_mcSeedDecode n m B hn hm hψ).comp measurable_snd)))
  have hC_meas : MeasurableSet C := measurableSet_le
    ((measurable_blurredTvDist_emp hn hm hψ hh).comp measurable_fst)
    (hmc_meas.add measurable_const)
  have hAC_sub : A ∩ C ⊆ {z | blurredTvDist P Q ψ h ≤ mcUCB (B := B) hn hm hψ h α z} := by
    intro z ⟨hzA, hzC⟩
    simp only [A, C, naiveUCB_def, Set.mem_ofPred_eq] at hzA hzC ⊢
    rw [mcUCB_def]; linarith
  have hcompl_le : (randomizedSampleLaw n m P Q).real (A ∩ C)ᶜ ≤ α := by
    rw [Set.compl_inter]
    calc (randomizedSampleLaw n m P Q).real (Aᶜ ∪ Cᶜ)
        ≤ (randomizedSampleLaw n m P Q).real Aᶜ + (randomizedSampleLaw n m P Q).real Cᶜ :=
          measureReal_union_le _ _
      _ = (1 - (randomizedSampleLaw n m P Q).real A) +
            (1 - (randomizedSampleLaw n m P Q).real C) := by
          rw [measureReal_compl hA_meas, measureReal_compl hC_meas, probReal_univ]
      _ ≤ α / 2 + α / 2 := add_le_add (by linarith) (by linarith)
      _ = α := by ring
  have hAC_ge : 1 - α ≤ (randomizedSampleLaw n m P Q).real (A ∩ C) := by
    rw [measureReal_compl (hA_meas.inter hC_meas), probReal_univ] at hcompl_le
    linarith
  exact hAC_ge.trans (measureReal_mono hAC_sub)

private lemma mcLcbDiff_upper_tail {d n m B : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hn2 : 2 ≤ n) (hm2 : 2 ≤ m) (hB : 1 ≤ B)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h β : ℝ} (hh : 0 < h)
    (hβ0 : 0 < β) (hβ1 : β < 1)
    (x : Fin n → Euc d) (y : Fin m → Euc d) :
    1 - β ≤ (volume : Measure I).real
      {ζ |
        let s := mcSeedDecode n m B hn hm hψ ζ
        mcEstEmp ψ h x y s.1 - mcSplitEmp hn ψ h x s.2.1 - mcSplitEmp hm ψ h y s.2.2 -
          √3 * mcEpsTerm B β ≤
        blurredTvDist (empMeasure x) (empMeasure y) ψ h -
          blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h -
          blurredTvDist (splitEmpMeasure1 y) (splitEmpMeasure2 y) ψ h} := by
  have := hψ.isProbabilityMeasure_kernelMeasure
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have : NeZero (max (n / 2) 1) := ⟨by omega⟩
  have : NeZero (max (n - n / 2) 1) := ⟨by omega⟩
  have : NeZero (max (m / 2) 1) := ⟨by omega⟩
  have : NeZero (max (m - m / 2) 1) := ⟨by omega⟩
  let κU := (Bool × Fin n × Fin m) × Euc d
  let κSn := (Bool × Fin (max (n / 2) 1) × Fin (max (n - n / 2) 1)) × Euc d
  let κSm := (Bool × Fin (max (m / 2) 1) × Fin (max (m - m / 2) 1)) × Euc d
  let mU : Measure κU := (uniformOn (univ : Set (Bool × Fin n × Fin m))).prod (kernelMeasure ψ)
  let mSn : Measure κSn := (uniformOn (univ : Set (Bool × Fin (max (n / 2) 1) ×
    Fin (max (n - n / 2) 1)))).prod (kernelMeasure ψ)
  let mSm : Measure κSm := (uniformOn (univ : Set (Bool × Fin (max (m / 2) 1) ×
    Fin (max (m - m / 2) 1)))).prod (kernelMeasure ψ)
  let μU : Measure (McBlockU n m B d) := Measure.pi fun _ ↦ mU
  let μSn : Measure (McBlockS n B d) := Measure.pi fun _ ↦ mSn
  let μSm : Measure (McBlockS m B d) := Measure.pi fun _ ↦ mSm
  let μ_seed : Measure (McSeedSpace n m B d) :=
    (mcSeedProbMeasure n m B hn hm hψ : Measure (McSeedSpace n m B d))
  have hμ_seed_eq : μ_seed = μU.prod (μSn.prod μSm) := coe_mcSeedProbMeasure n m B hn hm hψ
  let H0 : McSeedSpace n m B d → ℝ := fun s ↦
    mcEstEmp ψ h x y s.1 - mcSplitEmp hn ψ h x s.2.1 - mcSplitEmp hm ψ h y s.2.2
  have h1_meas : Measurable fun s : McSeedSpace n m B d ↦ mcEstEmp ψ h x y s.1 :=
    (measurable_mcEstEmp_pair hψ hh).comp
      ((measurable_const : Measurable fun _ : McSeedSpace n m B d ↦ (x, y)).prodMk measurable_fst)
  have h2_meas : Measurable fun s : McSeedSpace n m B d ↦ mcSplitEmp hn ψ h x s.2.1 :=
    (measurable_mcSplitEmp hn hψ hh).comp
      ((measurable_const : Measurable fun _ : McSeedSpace n m B d ↦ x).prodMk
        (measurable_fst.comp measurable_snd))
  have h3_meas : Measurable fun s : McSeedSpace n m B d ↦ mcSplitEmp hm ψ h y s.2.2 :=
    (measurable_mcSplitEmp hm hψ hh).comp
      ((measurable_const : Measurable fun _ : McSeedSpace n m B d ↦ y).prodMk
        (measurable_snd.comp measurable_snd))
  have hH0_meas : Measurable H0 := (h1_meas.sub h2_meas).sub h3_meas
  let G : ℝ :=
    blurredTvDist (empMeasure x) (empMeasure y) ψ h -
      blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h -
      blurredTvDist (splitEmpMeasure1 y) (splitEmpMeasure2 y) ψ h
  let α23 : Fin B ⊕ Fin B → Type := fun k ↦ match k with | .inl _ => κSn | .inr _ => κSm
  let α123 : Fin B ⊕ (Fin B ⊕ Fin B) → Type :=
    fun k ↦ match k with | .inl _ => κU | .inr k' => α23 k'
  let inst23 : ∀ k, MeasurableSpace (α23 k) := fun k ↦
    match k with | .inl _ => inferInstance | .inr _ => inferInstance
  let inst123 : ∀ k, MeasurableSpace (α123 k) := fun k ↦
    match k with | .inl _ => inferInstance | .inr k' => inst23 k'
  let m23 : ∀ k, Measure (α23 k) := fun k ↦ match k with | .inl _ => mSn | .inr _ => mSm
  let m123 : ∀ k, Measure (α123 k) := fun k ↦ match k with | .inl _ => mU | .inr k' => m23 k'
  have hm23_prob : ∀ k, IsProbabilityMeasure (m23 k) := by
    rintro (k | k) <;> dsimp only [m23] <;> infer_instance
  have hm123_prob : ∀ k, IsProbabilityMeasure (m123 k) := by
    rintro (k | (k | k)) <;> dsimp only [m123, m23] <;> infer_instance
  let e23 := MeasurableEquiv.sumPiEquivProdPi α23
  let e1 := MeasurableEquiv.sumPiEquivProdPi α123
  let e_seed : (∀ k, α123 k) ≃ᵐ McSeedSpace n m B d :=
    e1.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) e23)
  have he_seed_eq : ∀ u : ∀ k, α123 k,
      e_seed u = ((fun i : Fin B ↦ u (.inl i)), (fun i : Fin B ↦ u (.inr (.inl i))),
        (fun i : Fin B ↦ u (.inr (.inr i)))) := fun _ ↦ rfl
  have hmp_seed : MeasurePreserving e_seed (Measure.pi m123) μ_seed := by
    rw [hμ_seed_eq]
    have h1 : MeasurePreserving e1 (Measure.pi m123) (μU.prod (Measure.pi m23)) :=
      measurePreserving_sumPiEquivProdPi m123
    have h2 : MeasurePreserving e23 (Measure.pi m23) (μSn.prod μSm) :=
      measurePreserving_sumPiEquivProdPi m23
    exact ((MeasurePreserving.id μU).prod h2).comp h1
  let f_s : (∀ k, α123 k) → ℝ := fun z ↦ H0 (e_seed z)
  have hf_s_meas : Measurable f_s := hH0_meas.comp e_seed.measurable
  have hbd_s : HasBoundedDifferences f_s (fun _ ↦ (B : ℝ)⁻¹) := by
    refine hasBoundedDifferences_iff_update.2 fun k z v ↦ ?_
    rcases k with k | (k | k)
    · have he : e_seed (Function.update z (.inl k) v) =
          (Function.update (e_seed z).1 k v, (e_seed z).2) := by
        rw [he_seed_eq, he_seed_eq]
        refine Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_))
        · by_cases hjk : j = k
          · subst hjk; simp
          · simp [hjk]
        · simp
        · simp
      dsimp only [f_s]; rw [he]
      have hsub : H0 (Function.update (e_seed z).1 k v, (e_seed z).2) - H0 (e_seed z) =
          mcEstEmp ψ h x y (Function.update (e_seed z).1 k v) -
            mcEstEmp ψ h x y (e_seed z).1 := by
        dsimp only [H0]; ring
      rw [hsub]; simp only [mcEstEmp_def]
      exact mcPairDist_coord_bd hB (empMeasure x) (empMeasure y) hψ hh
        (fun t : (Bool × Fin n × Fin m) × Euc d ↦
          if t.1.1 then x t.1.2.1 else y t.1.2.2) Prod.snd (e_seed z).1 k v
    · have he : e_seed (Function.update z (.inr (.inl k)) v) =
          ((e_seed z).1, Function.update (e_seed z).2.1 k v, (e_seed z).2.2) := by
        rw [he_seed_eq, he_seed_eq]
        refine Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_))
        · simp
        · by_cases hjk : j = k
          · subst hjk; simp
          · simp [hjk]
        · simp
      dsimp only [f_s]; rw [he]
      have hsub : H0 ((e_seed z).1, Function.update (e_seed z).2.1 k v, (e_seed z).2.2) -
            H0 (e_seed z) =
          -(mcSplitEmp hn ψ h x (Function.update (e_seed z).2.1 k v) -
            mcSplitEmp hn ψ h x (e_seed z).2.1) := by
        dsimp only [H0]; ring
      rw [hsub, abs_neg]; simp only [mcSplitEmp_def]
      exact mcPairDist_coord_bd hB (splitEmpMeasure1 x) (splitEmpMeasure2 x) hψ hh
        (fun t : (Bool × Fin (max (n / 2) 1) × Fin (max (n - n / 2) 1)) × Euc d ↦
          if t.1.1 then x ⟨min t.1.2.1.1 (n - 1), by omega⟩
          else x ⟨min (n / 2 + t.1.2.2.1) (n - 1), by omega⟩)
        Prod.snd (e_seed z).2.1 k v
    · have he : e_seed (Function.update z (.inr (.inr k)) v) =
          ((e_seed z).1, (e_seed z).2.1, Function.update (e_seed z).2.2 k v) := by
        rw [he_seed_eq, he_seed_eq]
        refine Prod.ext (funext fun j ↦ ?_) (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_))
        · simp
        · simp
        · by_cases hjk : j = k
          · subst hjk; simp
          · simp [hjk]
      dsimp only [f_s]; rw [he]
      have hsub : H0 ((e_seed z).1, (e_seed z).2.1, Function.update (e_seed z).2.2 k v) -
            H0 (e_seed z) =
          -(mcSplitEmp hm ψ h y (Function.update (e_seed z).2.2 k v) -
            mcSplitEmp hm ψ h y (e_seed z).2.2) := by
        dsimp only [H0]; ring
      rw [hsub, abs_neg]; simp only [mcSplitEmp_def]
      exact mcPairDist_coord_bd hB (splitEmpMeasure1 y) (splitEmpMeasure2 y) hψ hh
        (fun t : (Bool × Fin (max (m / 2) 1) × Fin (max (m - m / 2) 1)) × Euc d ↦
          if t.1.1 then y ⟨min t.1.2.1.1 (m - 1), by omega⟩
          else y ⟨min (m / 2 + t.1.2.2.1) (m - 1), by omega⟩)
        Prod.snd (e_seed z).2.2 k v
  have hmean_seed : ∫ s, H0 s ∂μ_seed = G := by
    have hm1_f : Integrable (fun s : McSeedSpace n m B d ↦ mcEstEmp ψ h x y s.1) μ_seed :=
      Integrable.of_bound h1_meas.aestronglyMeasurable 1
        (Eventually.of_forall fun s ↦ by
          have hb := mcPairDist_bounds (empMeasure x) (empMeasure y) hψ hh
            (fun k ↦ if (s.1 k).1.1 then x (s.1 k).1.2.1 else y (s.1 k).1.2.2)
            (fun k ↦ (s.1 k).2)
          rw [Real.norm_eq_abs, mcEstEmp_def, abs_of_nonneg hb.1]; exact hb.2)
    have hm2_f : Integrable (fun s : McSeedSpace n m B d ↦ mcSplitEmp hn ψ h x s.2.1) μ_seed :=
      Integrable.of_bound h2_meas.aestronglyMeasurable 1
        (Eventually.of_forall fun s ↦ by
          have hb := mcPairDist_bounds (splitEmpMeasure1 x) (splitEmpMeasure2 x) hψ hh
            (fun k ↦ if (s.2.1 k).1.1 then x ⟨min (s.2.1 k).1.2.1.1 (n - 1), by omega⟩
              else x ⟨min (n / 2 + (s.2.1 k).1.2.2.1) (n - 1), by omega⟩)
            (fun k ↦ (s.2.1 k).2)
          rw [Real.norm_eq_abs, mcSplitEmp_def, abs_of_nonneg hb.1]; exact hb.2)
    have hm3_f : Integrable (fun s : McSeedSpace n m B d ↦ mcSplitEmp hm ψ h y s.2.2) μ_seed :=
      Integrable.of_bound h3_meas.aestronglyMeasurable 1
        (Eventually.of_forall fun s ↦ by
          have hb := mcPairDist_bounds (splitEmpMeasure1 y) (splitEmpMeasure2 y) hψ hh
            (fun k ↦ if (s.2.2 k).1.1 then y ⟨min (s.2.2 k).1.2.1.1 (m - 1), by omega⟩
              else y ⟨min (m / 2 + (s.2.2 k).1.2.2.1) (m - 1), by omega⟩)
            (fun k ↦ (s.2.2 k).2)
          rw [Real.norm_eq_abs, mcSplitEmp_def, abs_of_nonneg hb.1]; exact hb.2)
    have hmpU : MeasurePreserving Prod.fst μ_seed μU := by
      rw [hμ_seed_eq]; exact ⟨measurable_fst, by simp⟩
    have hmpSn : MeasurePreserving (Prod.fst ∘ Prod.snd) μ_seed μSn := by
      rw [hμ_seed_eq]
      exact (⟨measurable_fst, by simp⟩ : MeasurePreserving Prod.fst (μSn.prod μSm) μSn).comp
        ⟨measurable_snd, by simp⟩
    have hmpSm : MeasurePreserving (Prod.snd ∘ Prod.snd) μ_seed μSm := by
      rw [hμ_seed_eq]
      exact (⟨measurable_snd, by simp⟩ : MeasurePreserving Prod.snd (μSn.prod μSm) μSm).comp
        ⟨measurable_snd, by simp⟩
    have hi1 : ∫ s, mcEstEmp ψ h x y s.1 ∂μ_seed =
        blurredTvDist (empMeasure x) (empMeasure y) ψ h := by
      have hm1_m : Measurable (fun u : McBlockU n m B d ↦ mcEstEmp ψ h x y u) :=
        (measurable_mcEstEmp_pair hψ hh).comp
          ((measurable_const : Measurable fun _ : McBlockU n m B d ↦ (x, y)).prodMk measurable_id)
      change ∫ s, (fun u : McBlockU n m B d ↦ mcEstEmp ψ h x y u) (Prod.fst s) ∂μ_seed = _
      rw [← integral_map hmpU.measurable.aemeasurable hm1_m.aestronglyMeasurable, hmpU.map_eq]
      exact integral_mcEstEmp_eq hn hm hB hψ hh x y
    have hi2 : ∫ s, mcSplitEmp hn ψ h x s.2.1 ∂μ_seed =
        blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h := by
      have hm2_m : Measurable (fun u : McBlockS n B d ↦ mcSplitEmp hn ψ h x u) :=
        (measurable_mcSplitEmp hn hψ hh).comp
          ((measurable_const : Measurable fun _ : McBlockS n B d ↦ x).prodMk measurable_id)
      change ∫ s, (fun u : McBlockS n B d ↦ mcSplitEmp hn ψ h x u)
          ((Prod.fst ∘ Prod.snd) s) ∂μ_seed = _
      rw [← integral_map hmpSn.measurable.aemeasurable hm2_m.aestronglyMeasurable, hmpSn.map_eq]
      exact integral_mcSplitEmp_eq hn hn2 hB hψ hh x
    have hi3 : ∫ s, mcSplitEmp hm ψ h y s.2.2 ∂μ_seed =
        blurredTvDist (splitEmpMeasure1 y) (splitEmpMeasure2 y) ψ h := by
      have hm3_m : Measurable (fun u : McBlockS m B d ↦ mcSplitEmp hm ψ h y u) :=
        (measurable_mcSplitEmp hm hψ hh).comp
          ((measurable_const : Measurable fun _ : McBlockS m B d ↦ y).prodMk measurable_id)
      change ∫ s, (fun u : McBlockS m B d ↦ mcSplitEmp hm ψ h y u)
          ((Prod.snd ∘ Prod.snd) s) ∂μ_seed = _
      rw [← integral_map hmpSm.measurable.aemeasurable hm3_m.aestronglyMeasurable, hmpSm.map_eq]
      exact integral_mcSplitEmp_eq hm hm2 hB hψ hh y
    have hs1 : ∫ s, (mcEstEmp ψ h x y s.1 - mcSplitEmp hn ψ h x s.2.1) -
        mcSplitEmp hm ψ h y s.2.2 ∂μ_seed =
        (∫ s, mcEstEmp ψ h x y s.1 - mcSplitEmp hn ψ h x s.2.1 ∂μ_seed) -
          (∫ s, mcSplitEmp hm ψ h y s.2.2 ∂μ_seed) := by
      simpa only [Pi.sub_apply] using integral_sub (hm1_f.sub hm2_f) hm3_f
    have hs2 : ∫ s, mcEstEmp ψ h x y s.1 - mcSplitEmp hn ψ h x s.2.1 ∂μ_seed =
        (∫ s, mcEstEmp ψ h x y s.1 ∂μ_seed) -
          (∫ s, mcSplitEmp hn ψ h x s.2.1 ∂μ_seed) := by
      simpa only [Pi.sub_apply] using integral_sub hm1_f hm2_f
    dsimp only [H0, G]
    rw [hs1, hs2, hi1, hi2, hi3]
  have hmean : ∫ z, f_s z ∂Measure.pi m123 = G := by
    dsimp only [f_s]
    rw [hmp_seed.integral_comp' H0, hmean_seed]
  have htail := hbd_s.measureReal_sub_integral_ge_le m123 hf_s_meas
    (mul_nonneg (Real.sqrt_nonneg 3) (mcEpsTerm_nonneg B β))
  have hcsum_s : ∑ _k : Fin B ⊕ (Fin B ⊕ Fin B), ((B : ℝ)⁻¹) ^ 2 = 3 / (B : ℝ) := by
    have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hB0]; norm_num
  have hexp : Real.exp (-2 * (√3 * mcEpsTerm B β) ^ 2 /
      ∑ _k : Fin B ⊕ (Fin B ⊕ Fin B), ((B : ℝ)⁻¹) ^ 2) = β := by
    have hB0 : (0 : ℝ) < B := Nat.cast_pos.2 hB
    have hlog : 0 ≤ Real.log (1 / β) := Real.log_nonneg ((one_le_div hβ0).2 hβ1.le)
    have hsq : (√3 * mcEpsTerm B β) ^ 2 = 3 * (Real.log (1 / β) / (2 * (B : ℝ))) := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), mcEpsTerm_def,
        Real.sq_sqrt (div_nonneg hlog (by positivity))]
    rw [hcsum_s, hsq]
    have heq : -2 * (3 * (Real.log (1 / β) / (2 * (B : ℝ)))) / (3 / (B : ℝ)) =
        -Real.log (1 / β) := by
      field_simp [hB0.ne']
    rw [heq, Real.exp_neg, Real.exp_log (one_div_pos.2 hβ0), one_div, inv_inv]
  rw [hexp, hmean] at htail
  let T : Set (McSeedSpace n m B d) := {s | H0 s - √3 * mcEpsTerm B β ≤ G}
  have hT_meas : MeasurableSet T :=
    measurableSet_le (hH0_meas.sub measurable_const) measurable_const
  have hcompl_sub : e_seed ⁻¹' Tᶜ ⊆ {z | √3 * mcEpsTerm B β ≤ f_s z - G} := fun z hz ↦ by
    simp only [T, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz ⊢
    change G < f_s z - √3 * mcEpsTerm B β at hz
    linarith
  have hcompl_le : μ_seed.real Tᶜ ≤ β := by
    rw [← hmp_seed.measureReal_preimage hT_meas.compl.nullMeasurableSet]
    exact (measureReal_mono hcompl_sub).trans htail
  rw [measureReal_compl hT_meas, probReal_univ] at hcompl_le
  have hmp_decode : MeasurePreserving (mcSeedDecode n m B hn hm hψ) (volume : Measure I) μ_seed :=
    ⟨measurable_mcSeedDecode n m B hn hm hψ, map_volume_mcSeedDecode n m B hn hm hψ⟩
  have hpre : (mcSeedDecode n m B hn hm hψ ⁻¹' T) =
      {ζ |
        let s := mcSeedDecode n m B hn hm hψ ζ
        mcEstEmp ψ h x y s.1 - mcSplitEmp hn ψ h x s.2.1 - mcSplitEmp hm ψ h y s.2.2 -
          √3 * mcEpsTerm B β ≤
        blurredTvDist (empMeasure x) (empMeasure y) ψ h -
          blurredTvDist (splitEmpMeasure1 x) (splitEmpMeasure2 x) ψ h -
          blurredTvDist (splitEmpMeasure1 y) (splitEmpMeasure2 y) ψ h} := rfl
  rw [← hpre, hmp_decode.measureReal_preimage hT_meas.nullMeasurableSet]
  linarith

private lemma randomizedSampleLaw_mcLcbDiff_upper_tail {d n m B : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hn2 : 2 ≤ n) (hm2 : 2 ≤ m) (hB : 1 ≤ B) (P Q : Measure (Euc d))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : Euc d → ℝ} (hψ : IsKernel d ψ) {h β : ℝ} (hh : 0 < h)
    (hβ0 : 0 < β) (hβ1 : β < 1) :
    1 - β ≤ (randomizedSampleLaw n m P Q).real
      {z |
        let s := mcSeedDecode n m B hn hm hψ z.2
        mcEstEmp ψ h z.1.1 z.1.2 s.1 - mcSplitEmp hn ψ h z.1.1 s.2.1 -
          mcSplitEmp hm ψ h z.1.2 s.2.2 - √3 * mcEpsTerm B β ≤
        blurredTvDist (empMeasure z.1.1) (empMeasure z.1.2) ψ h -
          blurredTvDist (splitEmpMeasure1 z.1.1) (splitEmpMeasure2 z.1.1) ψ h -
          blurredTvDist (splitEmpMeasure1 z.1.2) (splitEmpMeasure2 z.1.2) ψ h} := by
  let S : Set (((Fin n → Euc d) × (Fin m → Euc d)) × I) :=
    {z |
      let s := mcSeedDecode n m B hn hm hψ z.2
      mcEstEmp ψ h z.1.1 z.1.2 s.1 - mcSplitEmp hn ψ h z.1.1 s.2.1 -
        mcSplitEmp hm ψ h z.1.2 s.2.2 - √3 * mcEpsTerm B β ≤
      blurredTvDist (empMeasure z.1.1) (empMeasure z.1.2) ψ h -
        blurredTvDist (splitEmpMeasure1 z.1.1) (splitEmpMeasure2 z.1.1) ψ h -
        blurredTvDist (splitEmpMeasure1 z.1.2) (splitEmpMeasure2 z.1.2) ψ h}
  have h1 : Measurable fun z : ((Fin n → Euc d) × (Fin m → Euc d)) × I ↦
      mcEstEmp ψ h z.1.1 z.1.2 (mcSeedDecode n m B hn hm hψ z.2).1 :=
    (measurable_mcEstEmp_pair hψ hh).comp
      (measurable_fst.prodMk (measurable_fst.comp
        ((measurable_mcSeedDecode n m B hn hm hψ).comp measurable_snd)))
  have h2 : Measurable fun z : ((Fin n → Euc d) × (Fin m → Euc d)) × I ↦
      mcSplitEmp hn ψ h z.1.1 (mcSeedDecode n m B hn hm hψ z.2).2.1 :=
    (measurable_mcSplitEmp_pair hn hψ hh).comp
      (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp
        ((measurable_mcSeedDecode n m B hn hm hψ).comp measurable_snd))))
  have h3 : Measurable fun z : ((Fin n → Euc d) × (Fin m → Euc d)) × I ↦
      mcSplitEmp hm ψ h z.1.2 (mcSeedDecode n m B hn hm hψ z.2).2.2 :=
    (measurable_mcSplitEmp_pair_snd hm hψ hh).comp
      (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp
        ((measurable_mcSeedDecode n m B hn hm hψ).comp measurable_snd))))
  have hG_meas : Measurable fun z : ((Fin n → Euc d) × (Fin m → Euc d)) × I ↦
      blurredTvDist (empMeasure z.1.1) (empMeasure z.1.2) ψ h -
        blurredTvDist (splitEmpMeasure1 z.1.1) (splitEmpMeasure2 z.1.1) ψ h -
        blurredTvDist (splitEmpMeasure1 z.1.2) (splitEmpMeasure2 z.1.2) ψ h :=
    (((measurable_blurredTvDist_emp hn hm hψ hh).sub
      ((measurable_blurredTvDist_splitEmp hn2 hψ hh).comp measurable_fst)).sub
      ((measurable_blurredTvDist_splitEmp hm2 hψ hh).comp measurable_snd)).comp measurable_fst
  have hS_meas : MeasurableSet S :=
    measurableSet_le (((h1.sub h2).sub h3).sub measurable_const) hG_meas
  have hpt (p : (Fin n → Euc d) × (Fin m → Euc d)) :
      ENNReal.ofReal (1 - β) ≤ (volume : Measure I) ((Prod.mk p) ⁻¹' S) := by
    have h0 := mcLcbDiff_upper_tail hn hm hn2 hm2 hB hψ hh hβ0 hβ1 p.1 p.2
    rw [measureReal_def] at h0
    exact (ENNReal.ofReal_le_ofReal h0).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
  have hS_enn : ENNReal.ofReal (1 - β) ≤ randomizedSampleLaw n m P Q S := by
    rw [randomizedSampleLaw_def, Measure.prod_apply hS_meas]
    calc ENNReal.ofReal (1 - β)
        = ∫⁻ _p, ENNReal.ofReal (1 - β) ∂twoSampleLaw n m P Q := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ p, (volume : Measure I) ((Prod.mk p) ⁻¹' S) ∂twoSampleLaw n m P Q :=
          lintegral_mono hpt
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) hS_enn
  rw [ENNReal.toReal_ofReal (sub_nonneg.2 hβ1.le), ← measureReal_def] at hreal
  exact hreal

/-- **Theorem (`thm:monte_carlo_ucb`, extended LCB part)**: `mcLCB` is a `DF-LCB` at level `1 - α`
for all `d ≥ 0`, `n, m, B ≥ 1`, `h > 0`, `α ∈ (0, 1)`. -/
theorem thm_monte_carlo_lcb {d n m B : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hB : 1 ≤ B)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) :
    IsDFLCB (fun P Q ↦ blurredTvDist P Q ψ h) α
      (fun z ↦ mcLCB (B := B) hn hm hψ h α z) := by
  refine (isDFLCB_iff _ _ _).2 fun P Q _ _ ↦ ?_
  by_cases h2 : 2 ≤ n ∧ 2 ≤ m
  swap
  · have huniv : {z : ((Fin n → Euc d) × (Fin m → Euc d)) × I |
        mcLCB (B := B) hn hm hψ h α z ≤ blurredTvDist P Q ψ h} = Set.univ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, mcLCB_def, h2, ↓reduceIte]
      exact blurredTvDist_nonneg
    rw [huniv, probReal_univ]; linarith
  rcases h2 with ⟨hn2, hm2⟩
  have hα2_0 : 0 < α / 2 := half_pos hα0
  have hα2_1 : α / 2 < 1 := by linarith
  let A : Set (((Fin n → Euc d) × (Fin m → Euc d)) × I) :=
    {z | naiveLCB ψ h (α / 2) z.1.1 z.1.2 ≤ blurredTvDist P Q ψ h}
  let C : Set (((Fin n → Euc d) × (Fin m → Euc d)) × I) :=
    {z |
      let s := mcSeedDecode n m B hn hm hψ z.2
      mcEstEmp ψ h z.1.1 z.1.2 s.1 - mcSplitEmp hn ψ h z.1.1 s.2.1 -
        mcSplitEmp hm ψ h z.1.2 s.2.2 - √3 * mcEpsTerm B (α / 2) ≤
      blurredTvDist (empMeasure z.1.1) (empMeasure z.1.2) ψ h -
        blurredTvDist (splitEmpMeasure1 z.1.1) (splitEmpMeasure2 z.1.1) ψ h -
        blurredTvDist (splitEmpMeasure1 z.1.2) (splitEmpMeasure2 z.1.2) ψ h}
  have hA : 1 - α / 2 ≤ (randomizedSampleLaw n m P Q).real A :=
    (isDFLCB_iff _ _ _).1 (thm_naive_confidence_bounds_lcb hn hm hψ hh hα2_0 hα2_1) P Q
  have hC : 1 - α / 2 ≤ (randomizedSampleLaw n m P Q).real C :=
    randomizedSampleLaw_mcLcbDiff_upper_tail hn hm hn2 hm2 hB P Q hψ hh hα2_0 hα2_1
  have hG_meas : Measurable fun z : ((Fin n → Euc d) × (Fin m → Euc d)) × I ↦
      blurredTvDist (empMeasure z.1.1) (empMeasure z.1.2) ψ h -
        blurredTvDist (splitEmpMeasure1 z.1.1) (splitEmpMeasure2 z.1.1) ψ h -
        blurredTvDist (splitEmpMeasure1 z.1.2) (splitEmpMeasure2 z.1.2) ψ h :=
    (((measurable_blurredTvDist_emp hn hm hψ hh).sub
      ((measurable_blurredTvDist_splitEmp hn2 hψ hh).comp measurable_fst)).sub
      ((measurable_blurredTvDist_splitEmp hm2 hψ hh).comp measurable_snd)).comp measurable_fst
  have hA_eq : A = {z : ((Fin n → Euc d) × (Fin m → Euc d)) × I |
      max (blurredTvDist (empMeasure z.1.1) (empMeasure z.1.2) ψ h -
        blurredTvDist (splitEmpMeasure1 z.1.1) (splitEmpMeasure2 z.1.1) ψ h -
        blurredTvDist (splitEmpMeasure1 z.1.2) (splitEmpMeasure2 z.1.2) ψ h -
        3 * epsTerm (n - 1) (m - 1) (α / 2)) 0 ≤ blurredTvDist P Q ψ h} := by
    ext z; simp only [A, naiveLCB_def, hn2, hm2, and_self, ↓reduceIte, Set.mem_ofPred_eq]
  have hA_meas : MeasurableSet A := by
    rw [hA_eq]
    exact measurableSet_le ((hG_meas.sub measurable_const).max measurable_const) measurable_const
  have h1_meas : Measurable fun z : ((Fin n → Euc d) × (Fin m → Euc d)) × I ↦
      mcEstEmp ψ h z.1.1 z.1.2 (mcSeedDecode n m B hn hm hψ z.2).1 :=
    (measurable_mcEstEmp_pair hψ hh).comp
      (measurable_fst.prodMk (measurable_fst.comp
        ((measurable_mcSeedDecode n m B hn hm hψ).comp measurable_snd)))
  have h2_meas : Measurable fun z : ((Fin n → Euc d) × (Fin m → Euc d)) × I ↦
      mcSplitEmp hn ψ h z.1.1 (mcSeedDecode n m B hn hm hψ z.2).2.1 :=
    (measurable_mcSplitEmp_pair hn hψ hh).comp
      (measurable_fst.prodMk (measurable_fst.comp (measurable_snd.comp
        ((measurable_mcSeedDecode n m B hn hm hψ).comp measurable_snd))))
  have h3_meas : Measurable fun z : ((Fin n → Euc d) × (Fin m → Euc d)) × I ↦
      mcSplitEmp hm ψ h z.1.2 (mcSeedDecode n m B hn hm hψ z.2).2.2 :=
    (measurable_mcSplitEmp_pair_snd hm hψ hh).comp
      (measurable_fst.prodMk (measurable_snd.comp (measurable_snd.comp
        ((measurable_mcSeedDecode n m B hn hm hψ).comp measurable_snd))))
  have hC_meas : MeasurableSet C :=
    measurableSet_le (((h1_meas.sub h2_meas).sub h3_meas).sub measurable_const) hG_meas
  have hAC_sub : A ∩ C ⊆ {z | mcLCB (B := B) hn hm hψ h α z ≤ blurredTvDist P Q ψ h} := by
    intro z ⟨hzA, hzC⟩
    simp only [A, C, naiveLCB_def, hn2, hm2, and_self, ↓reduceIte, Set.mem_ofPred_eq,
      max_le_iff] at hzA hzC ⊢
    rw [mcLCB_def]
    simp only [hn2, hm2, and_self, ↓reduceIte, max_le_iff]
    exact ⟨by linarith [hzA.1], blurredTvDist_nonneg⟩
  have hcompl_le : (randomizedSampleLaw n m P Q).real (A ∩ C)ᶜ ≤ α := by
    rw [Set.compl_inter]
    calc (randomizedSampleLaw n m P Q).real (Aᶜ ∪ Cᶜ)
        ≤ (randomizedSampleLaw n m P Q).real Aᶜ + (randomizedSampleLaw n m P Q).real Cᶜ :=
          measureReal_union_le _ _
      _ = (1 - (randomizedSampleLaw n m P Q).real A) +
            (1 - (randomizedSampleLaw n m P Q).real C) := by
          rw [measureReal_compl hA_meas, measureReal_compl hC_meas, probReal_univ]
      _ ≤ α / 2 + α / 2 := add_le_add (by linarith) (by linarith)
      _ = α := by ring
  have hAC_ge : 1 - α ≤ (randomizedSampleLaw n m P Q).real (A ∩ C) := by
    rw [measureReal_compl (hA_meas.inter hC_meas), probReal_univ] at hcompl_le
    linarith
  exact hAC_ge.trans (measureReal_mono hAC_sub)

/-- **Theorem (`thm:monte_carlo_ucb`, combined)**: `mcUCB` is a `DF-UCB` and `mcLCB` is a `DF-LCB`
for `blurredTvDist` at level `1 - α`. -/
theorem thm_monte_carlo {d n m B : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hB : 1 ≤ B)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) :
    IsDFUCB (fun P Q ↦ blurredTvDist P Q ψ h) α (fun z ↦ mcUCB (B := B) hn hm hψ h α z) ∧
      IsDFLCB (fun P Q ↦ blurredTvDist P Q ψ h) α (fun z ↦ mcLCB (B := B) hn hm hψ h α z) :=
  ⟨thm_monte_carlo_ucb hn hm hB hψ hh hα0 hα1, thm_monte_carlo_lcb hn hm hB hψ hh hα0 hα1⟩

end MonteCarloBounds

end Papers.arxiv_2602_05862
