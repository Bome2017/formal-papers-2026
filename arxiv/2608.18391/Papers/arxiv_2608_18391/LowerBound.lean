module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liyan Xie, Martina Cardone, "Quickest
   Change Detection in Parametric Models With 1-Bit Measurements", arXiv:2608.18391 (v1),
   https://arxiv.org/abs/2608.18391. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18391.Model

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Process.Stopping

/-!
# Asymptotic WADD Lower Bound for Adaptive 1-Bit Change Detection

This module proves Theorem `thm:lower` (`eq:LBT`) from Liyan Xie and Martina Cardone,
*Quickest Change Detection in Parametric Models With 1-Bit Measurements* (`arXiv:2608.18391v1`),
establishing the universal asymptotic lower bound
`WADD(π, T) ≥ ((1 - ε) * log γ) / KL_M` as `γ → ∞` across all causal adaptive 1-bit
quantization policies `π` and stopping times `T` satisfying `ARL(T) ≥ γ`.

## Main declarations

- `Papers.arxiv_2608_18391.wadd_lower_bound_asymptotic`: per-procedure asymptotic WADD
  lower bound for every causal policy `π` and stopping time `T` with `ENNReal.ofReal γ ≤ arl T`.
- `Papers.arxiv_2608_18391.inf_wadd_ge_lower_bound`: infimum form over all `(π, T)` pairs
  matching `eq:LBT`.

## Source correspondence

From `ITW_Final_Final.tex` (`arXiv:2608.18391v1`):

- Section `sec:setup`, Theorem `thm:lower` (`eq:LBT`):
  `wadd_lower_bound_asymptotic`, `inf_wadd_ge_lower_bound`.

## Formalization notes

None in this module; the theorem holds under standard Lean axioms without modifying `thm:lower`.
-/

public section

open Filter Function InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_18391

/-! ### 1. Prefix cylinder atoms and finite-horizon change of measure -/

private def boolToBit (b : Bool) : ℤ := if b then 1 else -1

private lemma boolToBit_injective : Function.Injective boolToBit := by
  intro a b h; cases a <;> cases b <;> simp_all [boolToBit]

private def bitCyl {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (v : Fin n → Bool) : Set (ℕ → ℝ) :=
  {ω | bitPrefix π ω n = fun i ↦ boolToBit (v i)}

private lemma measurableSet_bitCyl {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (v : Fin n → Bool) : MeasurableSet[bitFiltration π n] (bitCyl π n v) :=
  (measurable_bitPrefix_filtration π n) (measurableSet_singleton _)

private lemma measurableSet_amb_bitCyl {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (v : Fin n → Bool) : MeasurableSet (bitCyl π n v) :=
  (bitFiltration π).le n _ (measurableSet_bitCyl π n v)

private lemma pairwiseDisjoint_bitCyl {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (n : ℕ) : (Set.univ : Set (Fin n → Bool)).PairwiseDisjoint (bitCyl π n) := fun _ _ _ _ hne ↦
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne <| funext fun i ↦
    boolToBit_injective (congrFun (h₁.symm.trans h₂) i)

private lemma mem_bitCyl_of_bitPrefix {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (ω : ℕ → ℝ) : ∃ v : Fin n → Bool, ω ∈ bitCyl π n v := by
  refine ⟨fun i ↦ decide (bitPrefix π ω n i = 1), funext fun i ↦ ?_⟩
  rcases (by rw [bitPrefix_apply]; exact bitSeq_eq_one_or_neg_one π i.1 ω :
      bitPrefix π ω n i = 1 ∨ bitPrefix π ω n i = -1) with h | h <;> simp [boolToBit, h]

private lemma bitFiltration_le_comap_bitPrefix {τ_min τ_max : ℝ}
    (π : QuantizationPolicy τ_min τ_max) (n : ℕ) :
    bitFiltration π n ≤ MeasurableSpace.comap (bitPrefix π · n) ⊤ := by
  rw [bitFiltration_def, prefixFiltration_def]
  refine iSup₂_le fun k hk ↦ ?_
  have hcoord : bitSeq π k = (fun f : Fin n → ℤ ↦ f ⟨k, hk⟩) ∘ (bitPrefix π · n) :=
    funext fun ω ↦ (bitPrefix_apply π ω n ⟨k, hk⟩).symm
  rw [hcoord, ← MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_mono le_top

private lemma exists_finset_bitCyl_eq {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    {n : ℕ} {A : Set (ℕ → ℝ)} (hA : MeasurableSet[bitFiltration π n] A) :
    ∃ S : Finset (Fin n → Bool), A = ⋃ v ∈ S, bitCyl π n v := by
  classical
  rcases bitFiltration_le_comap_bitPrefix π n A hA with ⟨T, _, rfl⟩
  refine ⟨Finset.univ.filter (fun v ↦ (fun i ↦ boolToBit (v i)) ∈ T), ?_⟩
  ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, bitCyl, Set.mem_ofPred_eq]
  refine ⟨fun hω ↦ ?_, fun ⟨v, hvT, hvω⟩ ↦ hvω ▸ (Finset.mem_filter.mp hvT).2⟩
  obtain ⟨v, hv⟩ := mem_bitCyl_of_bitPrefix π n ω
  rw [bitCyl, Set.mem_ofPred_eq] at hv
  exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hv]; exact hω⟩, hv⟩

private lemma eq_const_on_bitCyl {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    {n : ℕ} {f : (ℕ → ℝ) → ℝ} (hf : Measurable[bitFiltration π n] f) (v : Fin n → Bool) :
    ∃ c : ℝ, ∀ ω ∈ bitCyl π n v, f ω = c := by
  classical
  by_cases hne : (bitCyl π n v).Nonempty
  · obtain ⟨ω₀, hω₀⟩ := hne
    refine ⟨f ω₀, fun ω hω ↦ ?_⟩
    rcases bitFiltration_le_comap_bitPrefix π n _ (hf (measurableSet_singleton (f ω₀))) with
      ⟨T, _, hT⟩
    have hmem₀ : bitPrefix π ω₀ n ∈ T := (Set.ext_iff.mp hT ω₀).mpr rfl
    have hmem : bitPrefix π ω n ∈ T := by rwa [hω, ← hω₀]
    exact (Set.ext_iff.mp hT ω).mp hmem
  · exact ⟨0, fun ω hω ↦ absurd ⟨ω, hω⟩ hne⟩

private lemma integrable_of_measurable_bitFiltration {τ_min τ_max : ℝ}
    (π : QuantizationPolicy τ_min τ_max) {n : ℕ} {f : (ℕ → ℝ) → ℝ}
    (hf : Measurable[bitFiltration π n] f) (μ : Measure (ℕ → ℝ)) [IsFiniteMeasure μ] :
    Integrable f μ := by
  choose c hc using fun v ↦ eq_const_on_bitCyl π hf v
  refine Integrable.of_bound (hf.mono ((bitFiltration π).le n) le_rfl).aestronglyMeasurable
    (Finset.univ.sup' Finset.univ_nonempty (fun v ↦ ‖c v‖)) (Filter.Eventually.of_forall fun ω ↦ ?_)
  obtain ⟨v, hv⟩ := mem_bitCyl_of_bitPrefix π n ω
  rw [hc v ω hv]; exact Finset.le_sup' (fun w : Fin n → Bool ↦ ‖c w‖) (Finset.mem_univ v)

private def cylThresh {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    {n : ℕ} (v : Fin n → Bool) (i : Fin n) : ℝ :=
  π.step i.1 (fun j : Fin i.1 ↦ boolToBit (v ⟨j.1, lt_trans j.2 i.2⟩))

private lemma bitCyl_succ {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (n : ℕ) (v : Fin (n + 1) → Bool) :
    bitCyl π (n + 1) v =
      bitCyl π n (fun i ↦ v i.castSucc) ∩ (bitSeq π n ⁻¹' {boolToBit (v (Fin.last n))}) := by
  ext ω
  simp only [bitCyl, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ⟨funext fun i ↦ by simpa [bitPrefix_apply] using congrFun h i.castSucc,
      by simpa [bitPrefix_apply] using congrFun h (Fin.last n)⟩, fun ⟨hpre, hlast⟩ ↦ ?_⟩
  ext i
  exact Fin.lastCases (by simpa [bitPrefix_apply] using hlast)
    (fun j ↦ by simpa [bitPrefix_apply] using congrFun hpre j) i

private lemma measureReal_bitCyl_infinitePi (μs : ℕ → Measure ℝ)
    [∀ k, IsProbabilityMeasure (μs k)] {τ_min τ_max : ℝ}
    (π : QuantizationPolicy τ_min τ_max) :
    ∀ (n : ℕ) (v : Fin n → Bool),
      (Measure.infinitePi μs).real (bitCyl π n v) =
        ∏ i : Fin n,
          if v i then cdf (μs i.1) (cylThresh π v i) else 1 - cdf (μs i.1) (cylThresh π v i)
  | 0, v => by
    have huniv : bitCyl π 0 v = Set.univ := by
      ext ω; simp only [bitCyl, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; ext i; exact Fin.elim0 i
    rw [huniv, probReal_univ, Finset.univ_eq_empty, Finset.prod_empty]
  | n + 1, v => by
    let P := Measure.infinitePi μs
    let v' : Fin n → Bool := fun i ↦ v i.castSucc
    let b₀ : Bool := v (Fin.last n)
    let φ : ℝ → ℤ → ℝ := fun _ b ↦ if b = boolToBit b₀ then 1 else 0
    have hmφ : Measurable[bitFiltration π (n + 1)]
        (fun ω ↦ φ (threshSeq π n ω) (bitSeq π n ω)) := by
      let _ : MeasurableSpace (ℕ → ℝ) := bitFiltration π (n + 1)
      exact Measurable.ite ((measurable_bitSeq_succ π n) (measurableSet_singleton _))
        measurable_const measurable_const
    have hint := integrable_of_measurable_bitFiltration π hmφ P
    let g : (ℕ → ℝ) → ℝ := fun ω ↦
      cdf (μs n) (threshSeq π n ω) * φ (threshSeq π n ω) 1 +
        (1 - cdf (μs n) (threshSeq π n ω)) * φ (threshSeq π n ω) (-1)
    have hmcdf : Measurable fun τ : ℝ ↦ cdf (μs n) τ := (monotone_cdf (μs n)).measurable
    have hmg : Measurable[bitFiltration π n] g := by
      let _ : MeasurableSpace (ℕ → ℝ) := bitFiltration π n
      have hc := hmcdf.comp (measurable_threshSeq_filtration π n)
      exact (hc.mul measurable_const).add ((measurable_const.sub hc).mul measurable_const)
    have hint_g := integrable_of_measurable_bitFiltration π hmg P
    have hce := condExp_bitSeq_fn_infinitePi μs π n φ measurable_const measurable_const hint hint_g
    let S_last : Set (ℕ → ℝ) := bitSeq π n ⁻¹' {boolToBit b₀}
    have hS_last : MeasurableSet S_last := (measurable_bitSeq π n) (measurableSet_singleton _)
    have hset : ∫ ω in bitCyl π n v', φ (threshSeq π n ω) (bitSeq π n ω) ∂P =
        P.real (bitCyl π (n + 1) v) := by
      have hind_eq : (fun ω ↦ φ (threshSeq π n ω) (bitSeq π n ω)) =
          S_last.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases h : bitSeq π n ω = boolToBit b₀ <;> simp [φ, S_last, h]
      rw [hind_eq, setIntegral_indicator hS_last, setIntegral_const, smul_eq_mul, mul_one]
      exact congrArg P.real (bitCyl_succ π n v).symm
    have hce_int : ∫ ω in bitCyl π n v', φ (threshSeq π n ω) (bitSeq π n ω) ∂P =
        ∫ ω in bitCyl π n v', g ω ∂P := by
      rw [← setIntegral_condExp ((bitFiltration π).le n) hint (measurableSet_bitCyl π n v')]
      exact setIntegral_congr_ae (measurableSet_amb_bitCyl π n v') (hce.mono fun ω hω _ ↦ hω)
    have hconst_g : ∀ ω ∈ bitCyl π n v',
        g ω = if b₀ then cdf (μs n) (cylThresh π v (Fin.last n))
          else 1 - cdf (μs n) (cylThresh π v (Fin.last n)) := fun ω hω ↦ by
      have hτ : threshSeq π n ω = cylThresh π v (Fin.last n) := by
        rw [threshSeq_def, cylThresh]
        exact congrArg (π.step n) (funext fun j ↦ by
          rw [bitPrefix_apply, ← bitPrefix_apply π ω n j, hω]; rfl)
      dsimp [g, φ]; rw [hτ]; cases b₀ <;> simp [boolToBit]
    have hg_int : ∫ ω in bitCyl π n v', g ω ∂P =
        (if b₀ then cdf (μs n) (cylThresh π v (Fin.last n))
          else 1 - cdf (μs n) (cylThresh π v (Fin.last n))) * P.real (bitCyl π n v') := by
      rw [setIntegral_congr_fun (measurableSet_amb_bitCyl π n v') hconst_g,
        setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hset, hce_int, hg_int, measureReal_bitCyl_infinitePi μs π n v', Fin.prod_univ_castSucc,
      mul_comm]
    rfl

private lemma bitProb_boolToBit (P_X : ℝ → Measure ℝ) (b : Bool) (θ τ : ℝ) :
    bitProb P_X (boolToBit b) θ τ = if b then cdf (P_X θ) τ else 1 - cdf (P_X θ) τ := by
  cases b <;> simp [boolToBit, bitProb_one, bitProb_neg_one]

private noncomputable def postLikRatio (P_X : ℝ → Measure ℝ) (θ₀ θ₁ : ℝ)
    {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max) (κ n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∏ k ∈ Finset.Ico κ n,
    bitProb P_X (bitSeq π k ω) θ₁ (threshSeq π k ω) /
      bitProb P_X (bitSeq π k ω) θ₀ (threshSeq π k ω)

private lemma postLikRatio_nonneg (P_X : ℝ → Measure ℝ) (θ₀ θ₁ : ℝ)
    {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max) (κ n : ℕ) (ω : ℕ → ℝ) :
    0 ≤ postLikRatio P_X θ₀ θ₁ π κ n ω :=
  Finset.prod_nonneg fun _ _ ↦ div_nonneg (bitProb_nonneg _ _ _ _) (bitProb_nonneg _ _ _ _)

private lemma measurable_bitProb_bitSeq (P_X : ℝ → Measure ℝ) (θ : ℝ)
    {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max) (k : ℕ) :
    Measurable[bitFiltration π (k + 1)]
      (fun ω ↦ bitProb P_X (bitSeq π k ω) θ (threshSeq π k ω)) := by
  let _ : MeasurableSpace (ℕ → ℝ) := bitFiltration π (k + 1)
  have hb := measurable_bitSeq_succ π k
  have hcdf : Measurable (fun ω ↦ cdf (P_X θ) (threshSeq π k ω)) :=
    (monotone_cdf (P_X θ)).measurable.comp
      ((measurable_threshSeq_filtration π k).mono ((bitFiltration π).mono (Nat.le_succ k)) le_rfl)
  simp_rw [bitProb_def]
  exact Measurable.ite (hb (measurableSet_singleton 1)) hcdf
    (Measurable.ite (hb (measurableSet_singleton (-1))) (measurable_const.sub hcdf)
      measurable_const)

private lemma measurable_postLikRatio_filtration (P_X : ℝ → Measure ℝ) (θ₀ θ₁ : ℝ)
    {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max) (κ n : ℕ) :
    Measurable[bitFiltration π n] (postLikRatio P_X θ₀ θ₁ π κ n) := by
  let _ : MeasurableSpace (ℕ → ℝ) := bitFiltration π n
  refine Finset.measurable_prod (Finset.Ico κ n) fun k hk ↦ ?_
  have hle : k + 1 ≤ n := (Finset.mem_Ico.mp hk).2
  exact ((measurable_bitProb_bitSeq P_X θ₁ π k).mono ((bitFiltration π).mono hle) le_rfl).div
    ((measurable_bitProb_bitSeq P_X θ₀ π k).mono ((bitFiltration π).mono hle) le_rfl)

private noncomputable def cylLikRatio (P_X : ℝ → Measure ℝ) (θ₀ θ₁ : ℝ)
    {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    (κ n : ℕ) (v : Fin n → Bool) : ℝ :=
  ∏ k : Fin n,
    if κ ≤ k.1 then
      bitProb P_X (boolToBit (v k)) θ₁ (cylThresh π v k) /
        bitProb P_X (boolToBit (v k)) θ₀ (cylThresh π v k)
    else 1

private lemma postLikRatio_eq_cylLikRatio_on_bitCyl (P_X : ℝ → Measure ℝ) (θ₀ θ₁ : ℝ)
    {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max) (κ n : ℕ)
    (v : Fin n → Bool) {ω : ℕ → ℝ} (hω : ω ∈ bitCyl π n v) :
    postLikRatio P_X θ₀ θ₁ π κ n ω = cylLikRatio P_X θ₀ θ₁ π κ n v := by
  rw [postLikRatio, cylLikRatio]
  let g : ℕ → ℝ := fun k ↦
    bitProb P_X (bitSeq π k ω) θ₁ (threshSeq π k ω) /
      bitProb P_X (bitSeq π k ω) θ₀ (threshSeq π k ω)
  have hsplit : (∏ k : Fin n, if κ ≤ k.1 then g k.1 else 1) = ∏ k ∈ Finset.Ico κ n, g k := by
    rw [← Finset.prod_filter (p := fun k : Fin n ↦ κ ≤ k.1)]
    exact Finset.prod_bij (fun k _ ↦ k.1)
      (fun k hk ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hk).2, k.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_Ico.mp hk).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hk).1⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [← hsplit]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  split_ifs
  · have hb : bitSeq π k.1 ω = boolToBit (v k) := by rw [← bitPrefix_apply π ω n k, hω]
    have hτ : threshSeq π k.1 ω = cylThresh π v k := by
      rw [threshSeq_def, cylThresh]
      exact congrArg (π.step k.1) (funext fun j ↦ by
        rw [bitPrefix_apply, ← bitPrefix_apply π ω n ⟨j.1, lt_trans j.2 k.2⟩, hω])
    dsimp [g]; rw [hb, hτ]
  · rfl

private lemma changeMeasure_bitCyl_eq {P_X : ℝ → Measure ℝ} {θ₀ θ₁ τ_min τ_max : ℝ}
    [IsProbabilityMeasure (P_X θ₀)] [IsProbabilityMeasure (P_X θ₁)]
    (h0 : ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ₀) τ ∈ Set.Ioo 0 1)
    (π : QuantizationPolicy τ_min τ_max) (κ n : ℕ) (v : Fin n → Bool) :
    (changeMeasure P_X θ₀ θ₁ κ).real (bitCyl π n v) =
      cylLikRatio P_X θ₀ θ₁ π κ n v * (preChangeMeasure P_X θ₀).real (bitCyl π n v) := by
  let _ : ∀ k : ℕ, IsProbabilityMeasure (if k < κ then P_X θ₀ else P_X θ₁) :=
    fun k ↦ by split_ifs <;> infer_instance
  rw [changeMeasure_def, preChangeMeasure_def, measureReal_bitCyl_infinitePi,
    measureReal_bitCyl_infinitePi, cylLikRatio, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hpos : bitProb P_X (boolToBit (v i)) θ₀ (cylThresh π v i) ≠ 0 := by
    have hmem := h0 (cylThresh π v i) (π.mem_Icc i.1 _)
    cases v i
    · simp only [boolToBit, reduceCtorEq, ↓reduceIte, bitProb_neg_one]; linarith [hmem.2]
    · simp only [boolToBit, ↓reduceIte, bitProb_one]; exact hmem.1.ne'
  rw [← bitProb_boolToBit P_X (v i) θ₀ (cylThresh π v i)]
  by_cases hlt : i.1 < κ
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn,
      ite_eq_right_iff.mpr fun hle ↦ absurd hle (Nat.not_le_of_lt hlt),
      ← bitProb_boolToBit, one_mul]
  · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hlt,
      ite_eq_left_iff.mpr fun hn ↦ absurd (Nat.le_of_not_lt hlt) hn,
      ← bitProb_boolToBit, div_mul_cancel₀ _ hpos]

private lemma changeMeasure_eq_preChangeMeasure_of_le {P_X : ℝ → Measure ℝ} {θ₀ θ₁ τ_min τ_max : ℝ}
    [IsProbabilityMeasure (P_X θ₀)] [IsProbabilityMeasure (P_X θ₁)]
    (h0 : ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ₀) τ ∈ Set.Ioo 0 1)
    (π : QuantizationPolicy τ_min τ_max) {κ n : ℕ} (hn : n ≤ κ)
    {A : Set (ℕ → ℝ)} (hA : MeasurableSet[bitFiltration π n] A) :
    changeMeasure P_X θ₀ θ₁ κ A = preChangeMeasure P_X θ₀ A := by
  obtain ⟨S, rfl⟩ := exists_finset_bitCyl_eq π hA
  have hmeas : ∀ v ∈ S, MeasurableSet (bitCyl π n v) := fun v _ ↦ measurableSet_amb_bitCyl π n v
  have hdisj : (S : Set (Fin n → Bool)).PairwiseDisjoint (bitCyl π n) :=
    (pairwiseDisjoint_bitCyl π n).subset (Set.subset_univ _)
  have hreal : (changeMeasure P_X θ₀ θ₁ κ).real (⋃ v ∈ S, bitCyl π n v) =
      (preChangeMeasure P_X θ₀).real (⋃ v ∈ S, bitCyl π n v) := by
    rw [measureReal_biUnion_finset hdisj hmeas, measureReal_biUnion_finset hdisj hmeas]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have h1 : cylLikRatio P_X θ₀ θ₁ π κ n v = 1 :=
      Finset.prod_eq_one fun k _ ↦ ite_eq_right_iff.mpr fun hle ↦ absurd hle (by omega)
    rw [changeMeasure_bitCyl_eq h0 π κ n v, h1, one_mul]
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),
    ← ENNReal.ofReal_toReal (measure_ne_top (preChangeMeasure P_X θ₀) _)]
  exact congrArg ENNReal.ofReal hreal

private lemma setIntegral_changeMeasure_eq_postLikRatio {P_X : ℝ → Measure ℝ}
    {θ₀ θ₁ τ_min τ_max : ℝ}
    [IsProbabilityMeasure (P_X θ₀)] [IsProbabilityMeasure (P_X θ₁)]
    (h0 : ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ₀) τ ∈ Set.Ioo 0 1)
    (π : QuantizationPolicy τ_min τ_max) (κ n : ℕ)
    {A : Set (ℕ → ℝ)} (hA : MeasurableSet[bitFiltration π n] A)
    {f : (ℕ → ℝ) → ℝ} (hf : Measurable[bitFiltration π n] f) :
    ∫ ω in A, f ω ∂(changeMeasure P_X θ₀ θ₁ κ) =
      ∫ ω in A, postLikRatio P_X θ₀ θ₁ π κ n ω * f ω ∂(preChangeMeasure P_X θ₀) := by
  obtain ⟨S, rfl⟩ := exists_finset_bitCyl_eq π hA
  have hmeas_cyl : ∀ v ∈ S, MeasurableSet (bitCyl π n v) :=
    fun v _ ↦ measurableSet_amb_bitCyl π n v
  have hdisj : (S : Set (Fin n → Bool)).PairwiseDisjoint (bitCyl π n) :=
    (pairwiseDisjoint_bitCyl π n).subset (Set.subset_univ _)
  have hint_kap := integrable_of_measurable_bitFiltration π hf (changeMeasure P_X θ₀ θ₁ κ)
  have hint_inf : Integrable (fun ω ↦ postLikRatio P_X θ₀ θ₁ π κ n ω * f ω)
      (preChangeMeasure P_X θ₀) :=
    integrable_of_measurable_bitFiltration π
      ((measurable_postLikRatio_filtration P_X θ₀ θ₁ π κ n).mul hf) (preChangeMeasure P_X θ₀)
  rw [integral_biUnion_finset S hmeas_cyl hdisj (fun _ _ ↦ hint_kap.integrableOn),
    integral_biUnion_finset S hmeas_cyl hdisj (fun _ _ ↦ hint_inf.integrableOn)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  obtain ⟨c, hc⟩ := eq_const_on_bitCyl π hf v
  rw [setIntegral_congr_fun (measurableSet_amb_bitCyl π n v) hc, setIntegral_const, smul_eq_mul,
    setIntegral_congr_fun (measurableSet_amb_bitCyl π n v) (fun ω hω ↦ by
      rw [postLikRatio_eq_cylLikRatio_on_bitCyl P_X θ₀ θ₁ π κ n v hω, hc ω hω]),
    setIntegral_const, smul_eq_mul, changeMeasure_bitCyl_eq h0 π κ n v]
  ring

/-! ### 2. Stopping-time level sets and geometric pre-change lemma -/

private lemma withTop_cases {x : WithTop ℕ} :
    x = ⊤ ∨ ∃ t : ℕ, x = ((t : ℕ) : WithTop ℕ) := by
  cases x with
  | top => exact Or.inl rfl
  | coe t => exact Or.inr ⟨t, rfl⟩

private lemma untopD_natCast (d k : ℕ) : WithTop.untopD d ((k : ℕ) : WithTop ℕ) = k := rfl

private lemma set_ge_eq_compl_le (T : (ℕ → ℝ) → WithTop ℕ) (k : ℕ) :
    {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ T ω} = {ω | T ω ≤ (k : WithTop ℕ)}ᶜ := by
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
  rcases withTop_cases (x := T ω) with hTw | ⟨t, hTw⟩
  · simp [hTw]
  · rw [hTw, Nat.cast_le, Nat.cast_lt]; omega

private lemma set_gt_eq_compl_le (T : (ℕ → ℝ) → WithTop ℕ) (k : ℕ) :
    {ω | (k : WithTop ℕ) < T ω} = {ω | T ω ≤ (k : WithTop ℕ)}ᶜ := by ext ω; simp

private lemma measurableSet_ge_stop {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    {T : (ℕ → ℝ) → WithTop ℕ} (hT : IsStoppingTime (bitFiltration π) T) (k : ℕ) :
    MeasurableSet[bitFiltration π k] {ω | (k : WithTop ℕ) ≤ T ω} := by
  cases k with
  | zero =>
    have : {ω | ((0 : ℕ) : WithTop ℕ) ≤ T ω} = Set.univ := by ext ω; simp
    exact this ▸ MeasurableSet.univ
  | succ k' =>
    rw [set_ge_eq_compl_le]
    let _ : MeasurableSpace (ℕ → ℝ) := bitFiltration π (k' + 1)
    exact MeasurableSet.compl ((bitFiltration π).mono (Nat.le_succ k') _ (hT k'))

private lemma measurableSet_lt_stop {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    {T : (ℕ → ℝ) → WithTop ℕ} (hT : IsStoppingTime (bitFiltration π) T)
    {n : ℕ} (hn : 1 ≤ n) :
    MeasurableSet[bitFiltration π (n - 1)] {ω | T ω < (n : WithTop ℕ)} := by
  have heq : {ω | T ω < (n : WithTop ℕ)} = {ω | T ω ≤ ((n - 1 : ℕ) : WithTop ℕ)} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    rcases withTop_cases (x := T ω) with hTw | ⟨t, hTw⟩
    · simp [hTw]
    · rw [hTw, Nat.cast_lt, Nat.cast_le]; omega
  exact heq ▸ hT (n - 1)

private lemma arl_eq_tsum_measure (P_X : ℝ → Measure ℝ) (θ₀ : ℝ) {τ_min τ_max : ℝ}
    (π : QuantizationPolicy τ_min τ_max) {T : (ℕ → ℝ) → WithTop ℕ}
    (hT : IsStoppingTime (bitFiltration π) T) :
    arl P_X θ₀ T =
      ∑' k : ℕ, preChangeMeasure P_X θ₀ {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ T ω} := by
  have hmeas_set : ∀ k : ℕ, MeasurableSet {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ T ω} := fun k ↦ by
    rw [set_ge_eq_compl_le]; exact ((bitFiltration π).le k _ (hT k)).compl
  have hpoint : ∀ ω, ENat.toENNReal (T ω) =
      ∑' k : ℕ, {ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ T ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω :=
    fun ω ↦ by
      rcases withTop_cases (x := T ω) with hTw | ⟨n, hTw⟩
      · have htop : ENat.toENNReal (T ω) = ⊤ := by
          change ENat.toENNReal (show ℕ∞ from T ω) = ⊤
          rw [show (show ℕ∞ from T ω) = (⊤ : ℕ∞) from hTw, ENat.toENNReal_top]
        rw [htop]
        simp_rw [Set.indicator_of_mem (by simp [hTw] : ω ∈ {ω' | _ ≤ T ω'})]
        exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
      · rw [tsum_eq_sum (s := Finset.range n) fun k hk ↦ by
          simp only [Set.indicator_apply_eq_zero, Set.mem_ofPred_eq, hTw, Nat.cast_le]
          intro hle; exact absurd hle (by have := Finset.mem_range.not.mp hk; omega)]
        have hcoe : ENat.toENNReal (T ω) = (n : ℝ≥0∞) := by
          change ENat.toENNReal (show ℕ∞ from T ω) = (n : ℝ≥0∞)
          rw [show (show ℕ∞ from T ω) = (n : ℕ∞) from hTw, ENat.toENNReal_coe]
        rw [hcoe, Finset.sum_congr rfl fun k hk ↦ Set.indicator_of_mem (by
            simp only [Set.mem_ofPred_eq, hTw, Nat.cast_le]
            exact Finset.mem_range.mp hk :
            ω ∈ {ω' | ((k + 1 : ℕ) : WithTop ℕ) ≤ T ω'}) _,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [arl_def]; simp_rw [hpoint]
  rw [lintegral_tsum (fun k ↦ (measurable_const.indicator (hmeas_set k)).aemeasurable)]
  exact tsum_congr fun k ↦ by rw [lintegral_indicator (hmeas_set k), setLIntegral_const, one_mul]

private lemma exists_preChange_good_kappa {P_X : ℝ → Measure ℝ} {θ₀ : ℝ}
    [IsProbabilityMeasure (P_X θ₀)] {τ_min τ_max : ℝ}
    (π : QuantizationPolicy τ_min τ_max) {T : (ℕ → ℝ) → WithTop ℕ}
    (hT : IsStoppingTime (bitFiltration π) T)
    {γ : ℝ} (hγ : 1 < γ) {m : ℕ} (hm1 : 1 ≤ m) (hmγ : (m : ℝ) < γ)
    (harl : ENNReal.ofReal γ ≤ arl P_X θ₀ T) :
    ∃ κ : ℕ, preChangeMeasure P_X θ₀ {ω | (κ : WithTop ℕ) ≤ T ω} ≠ 0 ∧
      (preChangeMeasure P_X θ₀).real
          ({ω | (κ : WithTop ℕ) ≤ T ω} ∩ {ω | T ω < ((κ + m : ℕ) : WithTop ℕ)}) ≤
        ((m : ℝ) / γ) * (preChangeMeasure P_X θ₀).real {ω | (κ : WithTop ℕ) ≤ T ω} := by
  let P := preChangeMeasure P_X θ₀
  let E : ℕ → Set (ℕ → ℝ) := fun k ↦ {ω | (k : WithTop ℕ) ≤ T ω}
  by_contra hcontra; push Not at hcontra
  let r : ℝ := 1 - (m : ℝ) / γ
  have hr0 : 0 < r := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hγ)).mpr hmγ)
  have hm0 : 0 < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hr1 : r < 1 := sub_lt_self 1 (div_pos hm0 (zero_lt_one.trans hγ))
  have hstep_strict : ∀ k : ℕ, P (E k) ≠ 0 → P.real (E (k + m)) < r * P.real (E k) :=
    fun k hk0 ↦ by
      have hdisj : Disjoint (E k ∩ {ω | T ω < ((k + m : ℕ) : WithTop ℕ)}) (E (k + m)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt (show T _ < _ from h1.2) h2
      have hunion : (E k ∩ {ω | T ω < ((k + m : ℕ) : WithTop ℕ)}) ∪ E (k + m) = E k := by
        ext ω; simp only [E, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ h.elim And.left fun hω ↦
            le_trans (Nat.cast_le.mpr (Nat.le_add_right k m)) hω,
          fun h ↦ (lt_or_ge (T ω) ((k + m : ℕ) : WithTop ℕ)).elim (fun hlt ↦ Or.inl ⟨h, hlt⟩)
            Or.inr⟩
      have hsum := measureReal_union (μ := P) hdisj
        ((bitFiltration π).le _ _ (measurableSet_ge_stop π hT (k + m)))
      rw [hunion] at hsum; have := hcontra k hk0; dsimp [r]; linarith
  have hstep_le : ∀ k : ℕ, P.real (E (k + m)) ≤ r * P.real (E k) := fun k ↦ by
    by_cases hk0 : P (E k) = 0
    · have hkm0 : P (E (k + m)) = 0 := le_antisymm ((measure_mono fun ω hω ↦
        show (k : WithTop ℕ) ≤ T ω from
          le_trans (Nat.cast_le.mpr (Nat.le_add_right k m)) hω).trans hk0.le) bot_le
      simp [measureReal_def, hk0, hkm0]
    · exact (hstep_strict k hk0).le
  have hgeom : ∀ (i : Fin m) (j : ℕ), P.real (E (m * j + (i.1 + 1))) ≤ r ^ j * P.real (E (i.1 + 1))
    | i, j => by
      induction j with
      | zero => simp
      | succ j ih =>
        have heq : m * (j + 1) + (i.1 + 1) = m * j + (i.1 + 1) + m := by ring
        rw [heq, pow_succ']
        calc P.real (E (m * j + (i.1 + 1) + m)) ≤ r * P.real (E (m * j + (i.1 + 1))) := hstep_le _
          _ ≤ r * (r ^ j * P.real (E (i.1 + 1))) := mul_le_mul_of_nonneg_left ih hr0.le
          _ = r * r ^ j * P.real (E (i.1 + 1)) := by ring
  have hE1_ne : P (E 1) ≠ 0 := fun h0 ↦ by
    have hall : ∀ k : ℕ, preChangeMeasure P_X θ₀ {ω | ((k + 1 : ℕ) : WithTop ℕ) ≤ T ω} = 0 :=
      fun k ↦ le_antisymm
        ((measure_mono fun ω hω ↦ show ((1 : ℕ) : WithTop ℕ) ≤ T ω from
          le_trans (Nat.cast_le.mpr (Nat.succ_pos k)) hω).trans h0.le) bot_le
    rw [arl_eq_tsum_measure P_X θ₀ π hT] at harl
    simp_rw [hall, tsum_zero] at harl
    exact absurd harl (not_le_of_gt (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hγ)))
  have hinv : (1 - r)⁻¹ = γ / (m : ℝ) := by
    dsimp [r]; field_simp [hm0.ne', (zero_lt_one.trans hγ).ne']; ring
  have htsum_row : ∀ i : Fin m, ∑' j : ℕ, P.real (E (m * j + (i.1 + 1))) ≤ γ / (m : ℝ) := fun i ↦ by
    have hsum_r := (summable_geometric_of_lt_one hr0.le hr1).mul_right (P.real (E (i.1 + 1)))
    have h1 := (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (hgeom i) hsum_r).tsum_le_tsum
      (hgeom i) hsum_r
    rw [tsum_mul_right, tsum_geometric_of_lt_one hr0.le hr1, hinv] at h1
    exact h1.trans (mul_le_of_le_one_right (div_nonneg (zero_lt_one.trans hγ).le hm0.le)
      measureReal_le_one)
  have htsum_row0 : ∑' j : ℕ, P.real (E (m * j + (0 + 1))) < γ / (m : ℝ) := by
    have hsum_r := (summable_geometric_of_lt_one hr0.le hr1).mul_right (P.real (E 1))
    have hE1_strict : P.real (E (m * 1 + 1)) < r ^ 1 * P.real (E 1) := by
      rw [mul_one, pow_one, add_comm m 1]; exact hstep_strict 1 hE1_ne
    have hlt := (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (hgeom ⟨0, hm1⟩)
      hsum_r).tsum_lt_tsum (hgeom ⟨0, hm1⟩) hE1_strict hsum_r
    rw [tsum_mul_right, tsum_geometric_of_lt_one hr0.le hr1, hinv] at hlt
    exact hlt.trans_le (mul_le_of_le_one_right (div_nonneg (zero_lt_one.trans hγ).le hm0.le)
      measureReal_le_one)
  let e : Fin m × ℕ ≃ ℕ :=
    { toFun := fun p ↦ m * p.2 + p.1.1
      invFun := fun k ↦ (⟨k % m, Nat.mod_lt k hm1⟩, k / m)
      left_inv := fun ⟨⟨i, hi⟩, j⟩ ↦ by
        ext <;> simp [Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hi,
          Nat.mul_add_div hm1, Nat.div_eq_of_lt hi]
      right_inv := fun k ↦ Nat.div_add_mod k m }
  have harl_lt : arl P_X θ₀ T < ENNReal.ofReal γ := by
    rw [arl_eq_tsum_measure P_X θ₀ π hT, ← e.tsum_eq]
    have hidx : (fun p : Fin m × ℕ ↦ P (E (e p + 1))) =
        fun p ↦ P (E (m * p.2 + (p.1.1 + 1))) := funext fun p ↦ by dsimp [e]; ring_nf
    rw [hidx, tsum_prod (f := fun (i : Fin m) (j : ℕ) ↦ P (E (m * j + (i.1 + 1))))]
    have hrow_enn : ∀ i : Fin m, ∑' j : ℕ, P (E (m * j + (i.1 + 1))) =
        ENNReal.ofReal (∑' j : ℕ, P.real (E (m * j + (i.1 + 1)))) := fun i ↦ by
      have hsum_P := Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (hgeom i)
        ((summable_geometric_of_lt_one hr0.le hr1).mul_right _)
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_P]
      exact tsum_congr fun j ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    rw [tsum_fintype]; simp_rw [hrow_enn]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ tsum_nonneg fun _ ↦ measureReal_nonneg)]
    refine (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hγ)).mpr ?_
    have hsum_lt :=
      Finset.sum_lt_sum (fun i _ ↦ htsum_row i) ⟨⟨0, hm1⟩, Finset.mem_univ _, htsum_row0⟩
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hm0.ne'] at hsum_lt
  exact absurd (harl.trans_lt harl_lt) (lt_irrefl _)

/-! ### 3. Binary KL lower bound and asymptotic parameter threshold -/

private lemma log_two_add_le_binaryKLDiv {p q : ℝ} (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Ioo 0 1) :
    -Real.log 2 + p * Real.log (1 / q) ≤ binaryKLDiv p q := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2
  have hlog_1q : Real.log (1 - q) ≤ 0 := Real.log_nonpos h1q.le (by linarith [hq.1])
  have hbin : Real.binEntropy p ≤ Real.log 2 := Real.binEntropy_le_log_two
  have hdiv : ∀ x y : ℝ, y ≠ 0 → x * Real.log (x / y) = x * Real.log x - x * Real.log y :=
    fun x y hy ↦ by by_cases hx : x = 0 <;> [simp [hx]; (rw [Real.log_div hx hy]; ring)]
  rw [binaryKLDiv_def, hdiv p q hq.1.ne', hdiv (1 - p) (1 - q) h1q.ne']
  have hrew : p * Real.log p - p * Real.log q +
      ((1 - p) * Real.log (1 - p) - (1 - p) * Real.log (1 - q)) =
      -(Real.negMulLog p + Real.negMulLog (1 - p)) + p * (-Real.log q) +
        (-(1 - p) * Real.log (1 - q)) := by simp [Real.negMulLog]; ring
  rw [hrew, ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← Real.log_inv q, ← one_div q]
  have hneg : 0 ≤ -(1 - p) * Real.log (1 - q) :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sub_nonneg.mpr hp.2)) hlog_1q
  linarith

private lemma exists_gamma_threshold {K ε : ℝ} (hK : 0 < K) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Γ : ℝ, 1 < Γ ∧ ∀ γ : ℝ, Γ ≤ γ →
      let m := Nat.ceil ((4 / ε) * Real.log γ / K)
      1 ≤ m ∧ (m : ℝ) / γ < 1 - ε / 4 ∧
        (1 - ε) * Real.log γ < (1 - ε / 4) * Real.log (γ / (m : ℝ)) - Real.log 2 := by
  let C : ℝ := (4 / ε) / K
  have hC : 0 < C := div_pos (div_pos (by norm_num) hε0) hK
  have hlog_div : Tendsto (fun γ : ℝ ↦ Real.log γ / γ) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hratio : Tendsto (fun γ : ℝ ↦ C * (Real.log γ / γ) + 1 / γ) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := C)).mul hlog_div).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
    simpa only [mul_zero, zero_add, id_eq] using h
  have hzero : Tendsto (fun γ : ℝ ↦ (Real.log (2 * C) + Real.log (Real.log γ)) / Real.log γ)
      atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := Real.log (2 * C))).div_atTop Real.tendsto_log_atTop).add
      (hlog_div.comp Real.tendsto_log_atTop)
    simpa only [zero_add, add_div, Function.comp_def] using h
  have hmain_lim : Tendsto (fun γ : ℝ ↦ (1 - ε / 4) *
      (1 - (Real.log (2 * C) + Real.log (Real.log γ)) / Real.log γ) - Real.log 2 / Real.log γ)
      atTop (𝓝 (1 - ε / 4)) := by
    have h := ((tendsto_const_nhds (x := 1 - ε / 4)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hzero)).sub
        ((tendsto_const_nhds (x := Real.log 2)).div_atTop Real.tendsto_log_atTop)
    simpa only [sub_zero, mul_one] using h
  obtain ⟨Γ, hΓ⟩ := Filter.eventually_atTop.mp ((eventually_ge_atTop 2).and
    (((Real.tendsto_log_atTop.const_mul_atTop hC).eventually (eventually_ge_atTop 1)).and
      ((hratio.eventually (gt_mem_nhds (show (0 : ℝ) < 1 - ε / 4 by linarith))).and
        (hmain_lim.eventually (lt_mem_nhds (show 1 - ε < 1 - ε / 4 by linarith))))))
  refine ⟨Γ, by have := (hΓ Γ le_rfl).1; linarith, fun γ hγ ↦ ?_⟩
  rcases hΓ γ hγ with ⟨hγ2, hClog1, hrat, hmain⟩
  set m := Nat.ceil ((4 / ε) * Real.log γ / K)
  have hγ0 : 0 < γ := by linarith
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos (by linarith)
  have hm_eq : (4 / ε) * Real.log γ / K = C * Real.log γ := by dsimp [C]; ring
  have hm_ge1 : 1 ≤ m := Nat.one_le_ceil_iff.mpr (by rw [hm_eq]; linarith)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_ge1
  have hm_lt : (m : ℝ) < C * Real.log γ + 1 := by
    rw [← hm_eq]; exact Nat.ceil_lt_add_one (by rw [hm_eq]; linarith)
  have hm_div : (m : ℝ) / γ < 1 - ε / 4 := by
    calc (m : ℝ) / γ < (C * Real.log γ + 1) / γ := div_lt_div_of_pos_right hm_lt hγ0
      _ = C * (Real.log γ / γ) + 1 / γ := by ring
      _ < 1 - ε / 4 := hrat
  have hlog_m : Real.log (m : ℝ) ≤ Real.log (2 * C) + Real.log (Real.log γ) := by
    rw [← Real.log_mul (by positivity) hlogγ_pos.ne']; exact Real.log_le_log hm_pos (by linarith)
  have hsub : 1 - (Real.log (2 * C) + Real.log (Real.log γ)) / Real.log γ ≤
      Real.log (γ / (m : ℝ)) / Real.log γ := by
    have := div_le_div_of_nonneg_right hlog_m hlogγ_pos.le
    rw [Real.log_div hγ0.ne' hm_pos.ne', sub_div, div_self hlogγ_pos.ne']; linarith
  have hmul := mul_le_mul_of_nonneg_left hsub (show (0 : ℝ) ≤ 1 - ε / 4 by linarith)
  have h1 : (1 - ε / 4) * (1 - (Real.log (2 * C) + Real.log (Real.log γ)) / Real.log γ) -
      Real.log 2 / Real.log γ ≤
      ((1 - ε / 4) * Real.log (γ / (m : ℝ)) - Real.log 2) / Real.log γ := by
    linarith [show ((1 - ε / 4) * Real.log (γ / (m : ℝ)) - Real.log 2) / Real.log γ =
      (1 - ε / 4) * (Real.log (γ / (m : ℝ)) / Real.log γ) - Real.log 2 / Real.log γ by ring]
  exact ⟨hm_ge1, hm_div, (lt_div_iff₀ hlogγ_pos).mp (hmain.trans_le h1)⟩

/-! ### 4. Stopped KL contradiction and main lower bound theorems -/

private noncomputable def llrStep (P_X : ℝ → Measure ℝ) (θ₀ θ₁ : ℝ)
    {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max) (k : ℕ) (ω : ℕ → ℝ) : ℝ :=
  Real.log (bitProb P_X (bitSeq π k ω) θ₁ (threshSeq π k ω) /
    bitProb P_X (bitSeq π k ω) θ₀ (threshSeq π k ω))

private lemma measurable_llrStep_filtration (P_X : ℝ → Measure ℝ) (θ₀ θ₁ : ℝ)
    {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max) (k : ℕ) :
    Measurable[bitFiltration π (k + 1)] (llrStep P_X θ₀ θ₁ π k) := by
  let _ : MeasurableSpace (ℕ → ℝ) := bitFiltration π (k + 1)
  exact ((measurable_bitProb_bitSeq P_X θ₁ π k).div (measurable_bitProb_bitSeq P_X θ₀ π k)).log

private lemma setIntegral_llrStep_changeMeasure_le {P_X : ℝ → Measure ℝ}
    {θ₀ θ₁ τ_min τ_max : ℝ}
    [IsProbabilityMeasure (P_X θ₀)] [IsProbabilityMeasure (P_X θ₁)]
    (hbdd : BddAbove (oneBitKL P_X θ₀ θ₁ '' Set.Icc τ_min τ_max))
    (π : QuantizationPolicy τ_min τ_max) (κ s : ℕ)
    {C : Set (ℕ → ℝ)} (hC : MeasurableSet[bitFiltration π (κ + s)] C) :
    ∫ ω in C, llrStep P_X θ₀ θ₁ π (κ + s) ω ∂(changeMeasure P_X θ₀ θ₁ κ) ≤
      maxOneBitKL P_X θ₀ θ₁ τ_min τ_max * (changeMeasure P_X θ₀ θ₁ κ).real C := by
  let μs : ℕ → Measure ℝ := fun k ↦ if k < κ then P_X θ₀ else P_X θ₁
  let _ : ∀ k, IsProbabilityMeasure (μs k) := fun k ↦ by dsimp [μs]; split_ifs <;> infer_instance
  let n := κ + s
  let φ : ℝ → ℤ → ℝ := fun τ b ↦ Real.log (bitProb P_X b θ₁ τ / bitProb P_X b θ₀ τ)
  have hm0 : Measurable (fun τ ↦ cdf (P_X θ₀) τ) := (monotone_cdf (P_X θ₀)).measurable
  have hm1 : Measurable (fun τ ↦ cdf (P_X θ₁) τ) := (monotone_cdf (P_X θ₁)).measurable
  have hφ1 : Measurable (fun τ ↦ φ τ 1) := by
    simpa [φ, bitProb_one] using (hm1.div hm0).log
  have hφ2 : Measurable (fun τ ↦ φ τ (-1)) := by
    simpa [φ, bitProb_neg_one] using ((measurable_const.sub hm1).div (measurable_const.sub hm0)).log
  have hint := integrable_of_measurable_bitFiltration π
    (measurable_llrStep_filtration P_X θ₀ θ₁ π n) (Measure.infinitePi μs)
  have hμn : μs n = P_X θ₁ := ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (by omega)
  have hg_eq : (fun ω ↦ cdf (μs n) (threshSeq π n ω) * φ (threshSeq π n ω) 1 +
      (1 - cdf (μs n) (threshSeq π n ω)) * φ (threshSeq π n ω) (-1)) =
      fun ω ↦ oneBitKL P_X θ₀ θ₁ (threshSeq π n ω) := funext fun ω ↦ by
    dsimp [φ]; rw [hμn, oneBitKL_eq_sum, Finset.sum_pair (by norm_num)]
    simp only [bitProb_one, bitProb_neg_one]
  have hm_kl : Measurable[bitFiltration π n] (fun ω ↦ oneBitKL P_X θ₀ θ₁ (threshSeq π n ω)) := by
    let _ : MeasurableSpace (ℕ → ℝ) := bitFiltration π n
    have hfun : (fun τ ↦ oneBitKL P_X θ₀ θ₁ τ) =
        fun τ ↦ cdf (P_X θ₁) τ * φ τ 1 + (1 - cdf (P_X θ₁) τ) * φ τ (-1) := funext fun τ ↦ by
      dsimp [φ]; rw [oneBitKL_eq_sum, Finset.sum_pair (by norm_num)]
      simp only [bitProb_one, bitProb_neg_one]
    rw [show (fun ω ↦ oneBitKL P_X θ₀ θ₁ (threshSeq π n ω)) =
        (fun τ ↦ cdf (P_X θ₁) τ * φ τ 1 + (1 - cdf (P_X θ₁) τ) * φ τ (-1)) ∘ threshSeq π n
      from funext fun ω ↦ congrFun hfun _]
    exact ((hm1.mul hφ1).add ((measurable_const.sub hm1).mul hφ2)).comp
      (measurable_threshSeq_filtration π n)
  have hint_g : Integrable (fun ω ↦ cdf (μs n) (threshSeq π n ω) * φ (threshSeq π n ω) 1 +
      (1 - cdf (μs n) (threshSeq π n ω)) * φ (threshSeq π n ω) (-1)) (Measure.infinitePi μs) :=
    hg_eq ▸ integrable_of_measurable_bitFiltration π hm_kl _
  have hce := condExp_bitSeq_fn_infinitePi μs π n φ hφ1 hφ2 hint hint_g
  rw [hg_eq] at hce
  have hint' : Integrable (fun ω ↦ φ (threshSeq π n ω) (bitSeq π n ω)) (Measure.infinitePi μs) :=
    hint
  rw [changeMeasure_def]
  change ∫ ω in C, φ (threshSeq π n ω) (bitSeq π n ω) ∂(Measure.infinitePi μs) ≤ _
  rw [← setIntegral_condExp ((bitFiltration π).le n) hint' hC,
    setIntegral_congr_ae ((bitFiltration π).le n _ hC) (hce.mono fun ω hω _ ↦ hω)]
  calc ∫ ω in C, oneBitKL P_X θ₀ θ₁ (threshSeq π n ω) ∂Measure.infinitePi μs
      ≤ ∫ _ in C, maxOneBitKL P_X θ₀ θ₁ τ_min τ_max ∂Measure.infinitePi μs :=
        setIntegral_mono_on (integrable_of_measurable_bitFiltration π hm_kl _).integrableOn
          (integrable_const _).integrableOn ((bitFiltration π).le n _ hC)
          fun ω _ ↦ oneBitKL_le_maxOneBitKL hbdd (threshSeq_mem_Icc π n ω)
    _ = maxOneBitKL P_X θ₀ θ₁ τ_min τ_max * (Measure.infinitePi μs).real C := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]

private noncomputable def cappedStop (T : (ℕ → ℝ) → WithTop ℕ) (κ m : ℕ) (ω : ℕ → ℝ) : ℕ :=
  min (WithTop.untopD (κ + m) (T ω)) (κ + m)

private lemma cappedStop_eq_of_eq {T : (ℕ → ℝ) → WithTop ℕ} {κ m k : ℕ} {ω : ℕ → ℝ}
    (hk : k < m) (hT : T ω = ((κ + k : ℕ) : WithTop ℕ)) : cappedStop T κ m ω = κ + k := by
  simp only [cappedStop, hT, untopD_natCast]; exact min_eq_left (by omega)

private lemma cappedStop_eq_of_le {T : (ℕ → ℝ) → WithTop ℕ} {κ m : ℕ} {ω : ℕ → ℝ}
    (hT : ((κ + m : ℕ) : WithTop ℕ) ≤ T ω) : cappedStop T κ m ω = κ + m := by
  dsimp [cappedStop]
  rcases withTop_cases (x := T ω) with hTw | ⟨t, hTw⟩
  · simp [hTw]
  · have ht : κ + m ≤ t := Nat.cast_le.mp (hTw ▸ hT)
    rw [hTw, untopD_natCast]; exact min_eq_right ht

private lemma measurable_postLikRatio_cappedStop (P_X : ℝ → Measure ℝ) (θ₀ θ₁ : ℝ)
    {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max) {T : (ℕ → ℝ) → WithTop ℕ}
    (hT : IsStoppingTime (bitFiltration π) T) {κ m : ℕ} (hm1 : 1 ≤ m) :
    Measurable[bitFiltration π (κ + m)]
      (fun ω ↦ postLikRatio P_X θ₀ θ₁ π κ (cappedStop T κ m ω) ω) := by
  let _ : MeasurableSpace (ℕ → ℝ) := bitFiltration π (κ + m)
  have hD_m : MeasurableSet[bitFiltration π (κ + m)]
      {ω | T ω < ((κ + m : ℕ) : WithTop ℕ)} :=
    (bitFiltration π).mono (Nat.sub_le (κ + m) 1) _
      (measurableSet_lt_stop π hT (by omega : 1 ≤ κ + m))
  have hB_m : MeasurableSet {ω | ((κ + m : ℕ) : WithTop ℕ) ≤ T ω} := by
    rw [show {ω | ((κ + m : ℕ) : WithTop ℕ) ≤ T ω} =
        {ω | T ω < ((κ + m : ℕ) : WithTop ℕ)}ᶜ from by ext ω; simp]
    exact MeasurableSet.compl hD_m
  have heq : (fun ω ↦ postLikRatio P_X θ₀ θ₁ π κ (cappedStop T κ m ω) ω) = fun ω ↦
      if ((κ + m : ℕ) : WithTop ℕ) ≤ T ω then postLikRatio P_X θ₀ θ₁ π κ (κ + m) ω
      else ∑ t ∈ Finset.range (κ + m),
        if T ω = (t : WithTop ℕ) then postLikRatio P_X θ₀ θ₁ π κ t ω else 0 := by
    ext ω
    by_cases hge : ((κ + m : ℕ) : WithTop ℕ) ≤ T ω
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hge hn, cappedStop_eq_of_le hge]
    · have hlt := lt_of_not_ge hge
      rcases withTop_cases (x := T ω) with hTw | ⟨t, hTw⟩
      · exact absurd hlt (hTw ▸ not_lt_of_ge le_top)
      · have ht : t < κ + m := Nat.cast_lt.mp (hTw ▸ hlt)
        have hcap : cappedStop T κ m ω = t := by
          simp only [cappedStop, hTw, untopD_natCast, min_eq_left ht.le]
        rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn hge, hcap, Finset.sum_eq_single t]
        · rw [hTw]; simp only [↓reduceIte]
        · intro b _ hb; rw [hTw]; split_ifs with heq'
          · exact absurd (Nat.cast_inj.mp heq').symm hb
          · rfl
        · intro hmem; exact absurd (Finset.mem_range.mpr ht) hmem
  rw [heq]
  refine Measurable.ite hB_m (measurable_postLikRatio_filtration P_X θ₀ θ₁ π κ (κ + m))
    (Finset.measurable_sum (Finset.range (κ + m)) fun t ht ↦ ?_)
  have hle : t ≤ κ + m := (Finset.mem_range.mp ht).le
  exact Measurable.ite ((bitFiltration π).mono hle _ (hT.measurableSet_eq t))
    ((measurable_postLikRatio_filtration P_X θ₀ θ₁ π κ t).mono ((bitFiltration π).mono hle) le_rfl)
    measurable_const

private lemma postLikRatio_cappedStop_mul_log_eq (P_X : ℝ → Measure ℝ) (θ₀ θ₁ : ℝ)
    {τ_min τ_max : ℝ} (π : QuantizationPolicy τ_min τ_max)
    {T : (ℕ → ℝ) → WithTop ℕ} {κ m : ℕ} {ω : ℕ → ℝ} (hE : (κ : WithTop ℕ) ≤ T ω) :
    let g := postLikRatio P_X θ₀ θ₁ π κ (cappedStop T κ m ω) ω
    g * Real.log g = ∑ s ∈ Finset.range m,
      (if ((κ + s : ℕ) : WithTop ℕ) < T ω then (1 : ℝ) else 0) *
        (g * llrStep P_X θ₀ θ₁ π (κ + s) ω) := by
  classical
  intro g
  by_cases hg0 : g = 0
  · simp [hg0]
  · have hbounds : κ ≤ cappedStop T κ m ω ∧ cappedStop T κ m ω ≤ κ + m := by
      dsimp [cappedStop]
      rcases withTop_cases (x := T ω) with hTw | ⟨t, hTw⟩
      · simp [hTw]
      · have ht : κ ≤ t := Nat.cast_le.mp (hTw ▸ hE)
        rw [hTw, untopD_natCast]; omega
    set d : ℕ := cappedStop T κ m ω - κ
    have hcap_eq : cappedStop T κ m ω = κ + d := by omega
    have hlog : Real.log g = ∑ k ∈ Finset.Ico κ (κ + d), llrStep P_X θ₀ θ₁ π k ω := by
      dsimp [g]
      rw [hcap_eq, postLikRatio, Real.log_prod (Finset.prod_ne_zero_iff.mp (hcap_eq ▸ hg0))]
      rfl
    have hiff : ∀ s ∈ Finset.range m, (((κ + s : ℕ) : WithTop ℕ) < T ω ↔ s < d) := fun s hs ↦ by
      have hsm := Finset.mem_range.mp hs
      rcases withTop_cases (x := T ω) with hTw | ⟨t, hTw⟩
      · have hdm : d = m := by
          have := cappedStop_eq_of_le (T := T) (κ := κ) (m := m) (hTw ▸ le_top)
          omega
        simp [hTw, hdm, hsm]
      · have ht : κ ≤ t := Nat.cast_le.mp (hTw ▸ hE)
        have hcap : cappedStop T κ m ω = min t (κ + m) := by
          simp only [cappedStop, hTw, untopD_natCast]
        rw [hTw, Nat.cast_lt]; omega
    have hfilt : ∑ s ∈ Finset.range m,
        (if ((κ + s : ℕ) : WithTop ℕ) < T ω then (1 : ℝ) else 0) * llrStep P_X θ₀ θ₁ π (κ + s) ω =
        ∑ s ∈ Finset.range d, llrStep P_X θ₀ θ₁ π (κ + s) ω := by
      have h1 : (Finset.range m).filter (· < d) = Finset.range d := by
        ext s; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans_le (by omega), h⟩⟩
      rw [← h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      split_ifs with h1' h2' h2'
      · simp
      · exact absurd ((hiff s hs).mp h1') h2'
      · exact absurd ((hiff s hs).mpr h2') h1'
      · simp
    rw [hlog, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left, ← hfilt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; split_ifs <;> ring

private lemma stopped_kl_summary {P_X : ℝ → Measure ℝ} {θ₀ θ₁ τ_min τ_max : ℝ}
    [IsProbabilityMeasure (P_X θ₀)] [IsProbabilityMeasure (P_X θ₁)]
    (h0 : ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ₀) τ ∈ Set.Ioo 0 1)
    (hbdd : BddAbove (oneBitKL P_X θ₀ θ₁ '' Set.Icc τ_min τ_max))
    (hKL_pos : 0 < maxOneBitKL P_X θ₀ θ₁ τ_min τ_max)
    (π : QuantizationPolicy τ_min τ_max) {T : (ℕ → ℝ) → WithTop ℕ}
    (hT : IsStoppingTime (bitFiltration π) T) {κ m : ℕ} (hm1 : 1 ≤ m)
    (hcond_ne : condDelay P_X θ₀ θ₁ π T κ ≠ ⊤)
    (hdelay_le : ∫⁻ ω in {ω | (κ : WithTop ℕ) ≤ T ω},
        ENat.toENNReal ((show ℕ∞ from T ω) - (κ : ℕ∞)) ∂(changeMeasure P_X θ₀ θ₁ κ) ≤
      condDelay P_X θ₀ θ₁ π T κ * changeMeasure P_X θ₀ θ₁ κ {ω | (κ : WithTop ℕ) ≤ T ω}) :
    let P_inf := preChangeMeasure P_X θ₀
    let P_kap := changeMeasure P_X θ₀ θ₁ κ
    let E_κ : Set (ℕ → ℝ) := {ω | (κ : WithTop ℕ) ≤ T ω}
    let D : Set (ℕ → ℝ) := {ω | T ω < ((κ + m : ℕ) : WithTop ℕ)}
    let B_ge : Set (ℕ → ℝ) := {ω | ((κ + m : ℕ) : WithTop ℕ) ≤ T ω}
    let g_stop : (ℕ → ℝ) → ℝ := fun ω ↦ postLikRatio P_X θ₀ θ₁ π κ (cappedStop T κ m ω) ω
    (E_κ ∩ D ∪ B_ge = E_κ) ∧ Disjoint (E_κ ∩ D) B_ge ∧
    (∫ ω in E_κ ∩ D, g_stop ω ∂P_inf = P_kap.real (E_κ ∩ D)) ∧
    (∫ ω in E_κ, g_stop ω ∂P_inf = P_kap.real E_κ) ∧
    (∫ ω in E_κ, g_stop ω * Real.log (g_stop ω) ∂P_inf ≤
      maxOneBitKL P_X θ₀ θ₁ τ_min τ_max *
        ((condDelay P_X θ₀ θ₁ π T κ).toReal * P_kap.real E_κ)) := by
  intro P_inf P_kap E_κ D B_ge g_stop
  let A_eq : ℕ → Set (ℕ → ℝ) := fun k ↦ {ω | T ω = ((κ + k : ℕ) : WithTop ℕ)}
  have hE_meas : MeasurableSet[bitFiltration π κ] E_κ := measurableSet_ge_stop π hT κ
  have hE_amb : MeasurableSet E_κ := (bitFiltration π).le κ _ hE_meas
  have hA_meas : ∀ k, MeasurableSet[bitFiltration π (κ + k)] (A_eq k) :=
    fun k ↦ hT.measurableSet_eq (κ + k)
  have hA_amb : ∀ k, MeasurableSet (A_eq k) := fun k ↦ (bitFiltration π).le _ _ (hA_meas k)
  have hD_m : MeasurableSet[bitFiltration π (κ + m)] D :=
    (bitFiltration π).mono (Nat.sub_le (κ + m) 1) _
      (measurableSet_lt_stop π hT (by omega : 1 ≤ κ + m))
  have hB_meas : MeasurableSet[bitFiltration π (κ + m)] B_ge := by
    let _ : MeasurableSpace (ℕ → ℝ) := bitFiltration π (κ + m)
    rw [show B_ge = Dᶜ from by ext ω; simp [B_ge, D]]
    exact MeasurableSet.compl hD_m
  have hB_amb : MeasurableSet B_ge := (bitFiltration π).le (κ + m) _ hB_meas
  have hA_disj : (Finset.range m : Set ℕ).PairwiseDisjoint A_eq := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (by
      have := (Nat.cast_inj (R := WithTop ℕ)).mp ((show T ω = _ from h1).symm.trans h2)
      omega)
  have hAB_disj : Disjoint (E_κ ∩ D) B_ge :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ not_le_of_gt (show T ω < _ from h1.2) h2
  have hED_eq : E_κ ∩ D = ⋃ k ∈ Finset.range m, A_eq k := by
    ext ω
    simp only [E_κ, D, A_eq, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
    refine ⟨fun ⟨hge, hlt⟩ ↦ ?_, fun ⟨k, hkm, hTk⟩ ↦
      ⟨by rw [hTk]; exact Nat.cast_le.mpr (by omega),
       by rw [hTk]; exact Nat.cast_lt.mpr (by omega)⟩⟩
    rcases withTop_cases (x := T ω) with hTw | ⟨t, hTw⟩
    · exact absurd hlt (hTw ▸ not_lt_of_ge le_top)
    · rw [hTw, Nat.cast_le] at hge; rw [hTw, Nat.cast_lt] at hlt
      exact ⟨t - κ, by omega, by rw [hTw, Nat.cast_inj]; omega⟩
  have hE_part : E_κ ∩ D ∪ B_ge = E_κ := by
    ext ω; simp only [E_κ, D, B_ge, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left (le_trans (Nat.cast_le.mpr (Nat.le_add_right κ m))),
      fun h ↦ (lt_or_ge (T ω) ((κ + m : ℕ) : WithTop ℕ)).elim (fun hlt ↦ Or.inl ⟨h, hlt⟩) Or.inr⟩
  have hg_meas : Measurable[bitFiltration π (κ + m)] g_stop :=
    measurable_postLikRatio_cappedStop P_X θ₀ θ₁ π hT hm1
  have hg_int := integrable_of_measurable_bitFiltration π hg_meas P_inf
  have hbridge : ∀ (S : Finset ℕ), (∀ k ∈ S, k < m) → ∀ {f : (ℕ → ℝ) → ℝ},
      Measurable[bitFiltration π (κ + m)] f →
      (∀ k ∈ S, Measurable[bitFiltration π (κ + k)] f) →
      ∫ ω in (⋃ k ∈ S, A_eq k) ∪ B_ge, g_stop ω * f ω ∂P_inf =
        ∫ ω in (⋃ k ∈ S, A_eq k) ∪ B_ge, f ω ∂P_kap := by
    intro S hSm f hf_m hf_k
    have hint_prod : Integrable (fun ω ↦ g_stop ω * f ω) P_inf :=
      integrable_of_measurable_bitFiltration π
        (by let _ := bitFiltration π (κ + m); exact hg_meas.mul hf_m) P_inf
    have hint_f := integrable_of_measurable_bitFiltration π hf_m P_kap
    have hS_disj := hA_disj.subset fun k hk ↦ Finset.mem_range.mpr (hSm k hk)
    have hSB_disj : Disjoint (⋃ k ∈ S, A_eq k) B_ge := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      simp only [Set.mem_iUnion, A_eq, Set.mem_ofPred_eq] at h1
      rcases h1 with ⟨k, hk, hTk⟩
      have := Nat.cast_le (α := WithTop ℕ).mp
        (hTk ▸ (show ((κ + m : ℕ) : WithTop ℕ) ≤ T ω from h2))
      have := hSm k hk; omega
    rw [setIntegral_union hSB_disj hB_amb hint_prod.integrableOn hint_prod.integrableOn,
      setIntegral_union hSB_disj hB_amb hint_f.integrableOn hint_f.integrableOn,
      integral_biUnion_finset S (fun k _ ↦ hA_amb k) hS_disj (fun _ _ ↦ hint_prod.integrableOn),
      integral_biUnion_finset S (fun k _ ↦ hA_amb k) hS_disj (fun _ _ ↦ hint_f.integrableOn)]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hcongr : ∫ ω in A_eq k, g_stop ω * f ω ∂P_inf =
          ∫ ω in A_eq k, postLikRatio P_X θ₀ θ₁ π κ (κ + k) ω * f ω ∂P_inf :=
        setIntegral_congr_fun (hA_amb k) fun ω hω ↦ by
          simp [g_stop, cappedStop_eq_of_eq (hSm k hk) hω]
      rw [hcongr, ← setIntegral_changeMeasure_eq_postLikRatio h0 π κ (κ + k)
        (hA_meas k) (hf_k k hk)]
    · have hcongr : ∫ ω in B_ge, g_stop ω * f ω ∂P_inf =
          ∫ ω in B_ge, postLikRatio P_X θ₀ θ₁ π κ (κ + m) ω * f ω ∂P_inf :=
        setIntegral_congr_fun hB_amb fun ω hω ↦ by simp [g_stop, cappedStop_eq_of_le hω]
      rw [hcongr, ← setIntegral_changeMeasure_eq_postLikRatio h0 π κ (κ + m) hB_meas hf_m]
  have hg_B : ∫ ω in B_ge, g_stop ω ∂P_inf = P_kap.real B_ge := by
    have hcongr : ∫ ω in B_ge, g_stop ω ∂P_inf =
        ∫ ω in B_ge, postLikRatio P_X θ₀ θ₁ π κ (κ + m) ω * 1 ∂P_inf :=
      setIntegral_congr_fun hB_amb fun ω hω ↦ by simp [g_stop, cappedStop_eq_of_le hω]
    rw [hcongr, ← setIntegral_changeMeasure_eq_postLikRatio h0 π κ (κ + m) hB_meas
      measurable_const, setIntegral_const, smul_eq_mul, mul_one]
  have hg_E : ∫ ω in E_κ, g_stop ω ∂P_inf = P_kap.real E_κ := by
    have h := hbridge (Finset.range m) (fun _ hk ↦ Finset.mem_range.mp hk)
      (f := fun _ ↦ (1 : ℝ)) measurable_const (fun _ _ ↦ measurable_const)
    rw [← hED_eq, hE_part] at h
    simpa [setIntegral_const, smul_eq_mul, mul_one] using h
  have hg_ED : ∫ ω in E_κ ∩ D, g_stop ω ∂P_inf = P_kap.real (E_κ ∩ D) := by
    have h1 := setIntegral_union hAB_disj hB_amb hg_int.integrableOn hg_int.integrableOn
    have h2 := measureReal_union hAB_disj hB_amb (μ := P_kap)
    rw [hE_part] at h1 h2; linarith
  let term : ℕ → (ℕ → ℝ) → ℝ := fun s ω ↦
    (if ((κ + s : ℕ) : WithTop ℕ) < T ω then (1 : ℝ) else 0) *
      (g_stop ω * llrStep P_X θ₀ θ₁ π (κ + s) ω)
  let C_s : ℕ → Set (ℕ → ℝ) := fun s ↦ E_κ ∩ {ω | ((κ + s : ℕ) : WithTop ℕ) < T ω}
  have hC_meas : ∀ s, MeasurableSet[bitFiltration π (κ + s)] (C_s s) := fun s ↦ by
    let _ : MeasurableSpace (ℕ → ℝ) := bitFiltration π (κ + s)
    exact ((bitFiltration π).mono (Nat.le_add_right κ s) _ hE_meas).inter
      (set_gt_eq_compl_le T (κ + s) ▸ MeasurableSet.compl (hT (κ + s)))
  have hlt_amb : ∀ s, MeasurableSet {ω | ((κ + s : ℕ) : WithTop ℕ) < T ω} := fun s ↦
    set_gt_eq_compl_le T (κ + s) ▸ ((bitFiltration π).le (κ + s) _ (hT (κ + s))).compl
  have hterm_int : ∀ s ∈ Finset.range m, IntegrableOn (term s) E_κ P_inf := fun s hs ↦ by
    let _ : MeasurableSpace (ℕ → ℝ) := bitFiltration π (κ + m)
    have hsm := Finset.mem_range.mp hs
    have hle : κ + s + 1 ≤ κ + m := Nat.add_le_add_left (Nat.succ_le_of_lt hsm) κ
    have hC_m : MeasurableSet {ω | ((κ + s : ℕ) : WithTop ℕ) < T ω} :=
      set_gt_eq_compl_le T (κ + s) ▸ MeasurableSet.compl
        ((bitFiltration π).mono (Nat.add_le_add_left hsm.le κ) _ (hT (κ + s)))
    have hllr_m := (measurable_llrStep_filtration P_X θ₀ θ₁ π (κ + s)).mono
      ((bitFiltration π).mono hle) le_rfl
    exact (integrable_of_measurable_bitFiltration π
      ((Measurable.ite hC_m measurable_const measurable_const).mul (hg_meas.mul hllr_m))
      P_inf).integrableOn
  have hcongr_sum : ∫ ω in E_κ, g_stop ω * Real.log (g_stop ω) ∂P_inf =
      ∑ s ∈ Finset.range m, ∫ ω in E_κ, term s ω ∂P_inf := by
    rw [setIntegral_congr_fun hE_amb (fun ω hω ↦ postLikRatio_cappedStop_mul_log_eq P_X θ₀ θ₁ π hω),
      integral_finsetSum _ hterm_int]
  have hterm_bound : ∀ s ∈ Finset.range m,
      ∫ ω in E_κ, term s ω ∂P_inf ≤ maxOneBitKL P_X θ₀ θ₁ τ_min τ_max * P_kap.real (C_s s) :=
    fun s hs ↦ by
      have hsm := Finset.mem_range.mp hs
      have hs_set : ∫ ω in E_κ, term s ω ∂P_inf =
          ∫ ω in C_s s, g_stop ω * llrStep P_X θ₀ θ₁ π (κ + s) ω ∂P_inf := by
        have hind : ∀ ω ∈ E_κ, term s ω = {ω' | ((κ + s : ℕ) : WithTop ℕ) < T ω'}.indicator
            (fun ω' ↦ g_stop ω' * llrStep P_X θ₀ θ₁ π (κ + s) ω') ω := fun ω _ ↦ by
          dsimp [term]
          by_cases h : ((κ + s : ℕ) : WithTop ℕ) < T ω
          · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn, one_mul, Set.indicator_of_mem
              (show ω ∈ {ω' | ((κ + s : ℕ) : WithTop ℕ) < T ω'} from h)]
          · rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn h, zero_mul, Set.indicator_of_notMem
              (show ω ∉ {ω' | ((κ + s : ℕ) : WithTop ℕ) < T ω'} from h)]
        rw [setIntegral_congr_fun hE_amb hind, setIntegral_indicator (hlt_amb s)]
      have hC_part : C_s s = (⋃ k ∈ Finset.Ico (s + 1) m, A_eq k) ∪ B_ge := by
        ext ω
        simp only [C_s, E_κ, A_eq, B_ge, Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion,
          Finset.mem_Ico, Set.mem_ofPred_eq]
        refine ⟨fun ⟨hge, hlt⟩ ↦ ?_, fun h ↦ h.elim
          (fun ⟨k, ⟨hsk, hkm⟩, hTk⟩ ↦
            ⟨by rw [hTk]; exact Nat.cast_le.mpr (by omega),
             by rw [hTk]; exact Nat.cast_lt.mpr (by omega)⟩)
          (fun hgem ↦ ⟨le_trans (Nat.cast_le.mpr (Nat.le_add_right κ m)) hgem,
            lt_of_lt_of_le (Nat.cast_lt (α := WithTop ℕ).mpr (by omega)) hgem⟩)⟩
        rcases lt_or_ge (T ω) ((κ + m : ℕ) : WithTop ℕ) with hltm | hgem
        · rcases withTop_cases (x := T ω) with hTw | ⟨t, hTw⟩
          · exact absurd hltm (hTw ▸ not_lt_of_ge le_top)
          · rw [hTw, Nat.cast_lt] at hlt hltm
            exact Or.inl ⟨t - κ, ⟨by omega, by omega⟩, by rw [hTw, Nat.cast_inj]; omega⟩
        · exact Or.inr hgem
      have hPinf_to_Pkap := hbridge (Finset.Ico (s + 1) m) (fun k hk ↦ (Finset.mem_Ico.mp hk).2)
        ((measurable_llrStep_filtration P_X θ₀ θ₁ π (κ + s)).mono
          ((bitFiltration π).mono (Nat.add_le_add_left (Nat.succ_le_of_lt hsm) κ)) le_rfl)
        (fun k hk ↦ (measurable_llrStep_filtration P_X θ₀ θ₁ π (κ + s)).mono
          ((bitFiltration π).mono (Nat.add_le_add_left (Finset.mem_Ico.mp hk).1 κ)) le_rfl)
      rw [← hC_part] at hPinf_to_Pkap
      rw [hs_set, hPinf_to_Pkap]
      exact setIntegral_llrStep_changeMeasure_le hbdd π κ s (hC_meas s)
  have hsum_Pkap : ∑ s ∈ Finset.range m, P_kap.real (C_s s) ≤
      (condDelay P_X θ₀ θ₁ π T κ).toReal * P_kap.real E_κ := by
    have henn_le : ∑ s ∈ Finset.range m, P_kap (C_s s) ≤ condDelay P_X θ₀ θ₁ π T κ * P_kap E_κ := by
      have heq_lint : ∀ s : ℕ, P_kap (C_s s) =
          ∫⁻ ω in E_κ, {ω' | ((κ + s : ℕ) : WithTop ℕ) < T ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω
            ∂P_kap := fun s ↦ by
        rw [lintegral_indicator (hlt_amb s), setLIntegral_const, one_mul,
          Measure.restrict_apply (hlt_amb s), Set.inter_comm]
      simp_rw [heq_lint]
      rw [← lintegral_finsetSum _ fun s _ ↦ measurable_const.indicator (hlt_amb s)]
      refine (setLIntegral_mono' hE_amb fun ω hω ↦ ?_).trans hdelay_le
      rcases withTop_cases (x := T ω) with hTw | ⟨t, hTw⟩
      · rw [show (show ℕ∞ from T ω) - (κ : ℕ∞) = ⊤ from by
            rw [hTw]; exact WithTop.top_sub_coe, ENat.toENNReal_top]
        exact le_top
      · dsimp only [E_κ, Set.mem_ofPred_eq] at hω
        have ht : κ ≤ t := Nat.cast_le.mp (hTw ▸ hω)
        have hnat : (∑ s ∈ Finset.range m, if κ + s < t then 1 else 0) ≤ t - κ := by
          rw [← Finset.sum_filter (p := fun s ↦ κ + s < t) (f := fun _ ↦ 1),
            Finset.sum_const, smul_eq_mul, mul_one]
          exact (Finset.card_le_card fun s hs ↦ Finset.mem_range.mpr
            (by have := (Finset.mem_filter.mp hs).2; omega)).trans_eq (Finset.card_range _)
        have hcast : (∑ s ∈ Finset.range m,
            {ω' | ((κ + s : ℕ) : WithTop ℕ) < T ω'}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) =
            ((∑ s ∈ Finset.range m, if κ + s < t then 1 else 0 : ℕ) : ℝ≥0∞) := by
          rw [Nat.cast_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by
            by_cases hlt : κ + s < t
            · have hmem : ω ∈ {ω' | ((κ + s : ℕ) : WithTop ℕ) < T ω'} := by
                change ((κ + s : ℕ) : WithTop ℕ) < T ω; rw [hTw, Nat.cast_lt]; exact hlt
              simp only [Set.indicator_of_mem hmem, hlt, ↓reduceIte, Nat.cast_one]
            · have hnot : ω ∉ {ω' | ((κ + s : ℕ) : WithTop ℕ) < T ω'} := fun h ↦
                hlt (Nat.cast_lt.mp (hTw ▸ (show ((κ + s : ℕ) : WithTop ℕ) < T ω from h)))
              simp only [Set.indicator_of_notMem hnot, hlt, ↓reduceIte, Nat.cast_zero]
        rw [hcast]
        change _ ≤ ENat.toENNReal ((show ℕ∞ from T ω) - (κ : ℕ∞))
        rw [hTw]
        change _ ≤ ENat.toENNReal ((t : ℕ∞) - (κ : ℕ∞))
        rw [show (t : ℕ∞) - (κ : ℕ∞) = ((t - κ : ℕ) : ℕ∞) from rfl, ENat.toENNReal_coe]
        exact Nat.cast_le.mpr hnat
    have htoReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top hcond_ne (measure_ne_top P_kap E_κ)) henn_le
    rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P_kap _), ENNReal.toReal_mul] at htoReal
    simpa only [measureReal_def] using htoReal
  refine ⟨hE_part, hAB_disj, hg_ED, hg_E, ?_⟩
  calc ∫ ω in E_κ, g_stop ω * Real.log (g_stop ω) ∂P_inf
      = ∑ s ∈ Finset.range m, ∫ ω in E_κ, term s ω ∂P_inf := hcongr_sum
    _ ≤ ∑ s ∈ Finset.range m, maxOneBitKL P_X θ₀ θ₁ τ_min τ_max * P_kap.real (C_s s) :=
        Finset.sum_le_sum hterm_bound
    _ = maxOneBitKL P_X θ₀ θ₁ τ_min τ_max * ∑ s ∈ Finset.range m, P_kap.real (C_s s) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ maxOneBitKL P_X θ₀ θ₁ τ_min τ_max *
          ((condDelay P_X θ₀ θ₁ π T κ).toReal * P_kap.real E_κ) :=
        mul_le_mul_of_nonneg_left hsum_Pkap hKL_pos.le

/-- **Theorem `thm:lower` (`eq:LBT`), per-procedure asymptotic WADD lower bound.**
For every `ε ∈ (0, 1)`, once the ARL threshold `γ` is sufficiently large (`γ ≥ Γ`), every
causal 1-bit quantization policy `π` and stopping time `T` satisfying `ARL(T) ≥ γ` has
`WADD(π, T) ≥ ((1 - ε) * log γ) / KL_M` (`0 < maxOneBitKL` already implies `τ_min ≤ τ_max`). -/
theorem wadd_lower_bound_asymptotic
    (P_X : ℝ → Measure ℝ) (θ₀ θ₁ τ_min τ_max : ℝ)
    [IsProbabilityMeasure (P_X θ₀)] [IsProbabilityMeasure (P_X θ₁)]
    (h0 : ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ₀) τ ∈ Set.Ioo 0 1)
    (hbdd : BddAbove (oneBitKL P_X θ₀ θ₁ '' Set.Icc τ_min τ_max))
    (hKL_pos : 0 < maxOneBitKL P_X θ₀ θ₁ τ_min τ_max)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Γ : ℝ, 1 < Γ ∧ ∀ γ : ℝ, Γ ≤ γ →
      ∀ (π : QuantizationPolicy τ_min τ_max) (T : (ℕ → ℝ) → WithTop ℕ),
        IsStoppingTime (bitFiltration π) T →
        ENNReal.ofReal γ ≤ arl P_X θ₀ T →
        ENNReal.ofReal ((1 - ε) * Real.log γ / maxOneBitKL P_X θ₀ θ₁ τ_min τ_max) ≤
          wadd P_X θ₀ θ₁ π T := by
  let K := maxOneBitKL P_X θ₀ θ₁ τ_min τ_max
  obtain ⟨Γ₀, hΓ₀, hthresh⟩ := exists_gamma_threshold hKL_pos hε0 hε1
  refine ⟨max Γ₀ 2, lt_max_of_lt_left hΓ₀, fun γ hγ π T hT harl ↦ ?_⟩
  have hγΓ : Γ₀ ≤ γ := (le_max_left _ _).trans hγ
  have hγ1 : 1 < γ := lt_of_lt_of_le (lt_max_of_lt_left hΓ₀) hγ
  have hlogγ_pos : 0 < Real.log γ := Real.log_pos hγ1
  obtain ⟨hm1, hmγ_div, hlog_main⟩ := hthresh γ hγΓ
  set m := Nat.ceil ((4 / ε) * Real.log γ / K)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hm_lt_γ : (m : ℝ) < γ :=
    (div_lt_one (zero_lt_one.trans hγ1)).mp (hmγ_div.trans (by linarith))
  have hm_ge_real : (4 / ε) * Real.log γ / K ≤ (m : ℝ) := Nat.le_ceil _
  by_contra hwadd_lt; push Not at hwadd_lt
  let P_inf := preChangeMeasure P_X θ₀
  obtain ⟨κ, hE_ne, hE_markov⟩ := exists_preChange_good_kappa π hT hγ1 hm1 hm_lt_γ harl
  let P_kap := changeMeasure P_X θ₀ θ₁ κ
  let E_κ : Set (ℕ → ℝ) := {ω | (κ : WithTop ℕ) ≤ T ω}
  let D : Set (ℕ → ℝ) := {ω | T ω < ((κ + m : ℕ) : WithTop ℕ)}
  let B_ge : Set (ℕ → ℝ) := {ω | ((κ + m : ℕ) : WithTop ℕ) ≤ T ω}
  have hE_meas : MeasurableSet[bitFiltration π κ] E_κ := measurableSet_ge_stop π hT κ
  have hD_amb : MeasurableSet D := (bitFiltration π).le _ _ (measurableSet_lt_stop π hT (by omega))
  have hB_amb : MeasurableSet B_ge := by
    have hD_m : MeasurableSet[bitFiltration π (κ + m)] D :=
      (bitFiltration π).mono (Nat.sub_le (κ + m) 1) _
        (measurableSet_lt_stop π hT (by omega : 1 ≤ κ + m))
    have hB_m : MeasurableSet[bitFiltration π (κ + m)] B_ge := by
      let _ : MeasurableSpace (ℕ → ℝ) := bitFiltration π (κ + m)
      rw [show B_ge = Dᶜ from by ext ω; simp [B_ge, D]]
      exact MeasurableSet.compl hD_m
    exact (bitFiltration π).le (κ + m) _ hB_m
  have hP_E_eq : P_kap E_κ = P_inf E_κ :=
    changeMeasure_eq_preChangeMeasure_of_le h0 π le_rfl hE_meas
  have hP_E_real_eq : P_kap.real E_κ = P_inf.real E_κ := by simp [measureReal_def, hP_E_eq]
  have hP_E_pos : 0 < P_inf.real E_κ := ENNReal.toReal_pos hE_ne (measure_ne_top P_inf E_κ)
  have hPkap_E_ne : P_kap E_κ ≠ 0 := hP_E_eq ▸ hE_ne
  let ν : Measure (ℕ → ℝ) := (P_inf E_κ)⁻¹ • P_inf.restrict E_κ
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel hE_ne (measure_ne_top P_inf E_κ)⟩
  have hν_real : ∀ {S : Set (ℕ → ℝ)}, MeasurableSet S →
      ν.real S = P_inf.real (E_κ ∩ S) / P_inf.real E_κ := fun hS ↦ by
    simp only [ν, measureReal_def, smul_apply, Measure.restrict_apply hS, smul_eq_mul,
      ENNReal.toReal_mul, ENNReal.toReal_inv, Set.inter_comm, div_eq_inv_mul]
  have hν_int : ∀ f : (ℕ → ℝ) → ℝ, ∫ ω, f ω ∂ν = (P_inf.real E_κ)⁻¹ * ∫ ω in E_κ, f ω ∂P_inf :=
    fun f ↦ by
      simp only [ν, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, measureReal_def]
  let g_stop : (ℕ → ℝ) → ℝ := fun ω ↦ postLikRatio P_X θ₀ θ₁ π κ (cappedStop T κ m ω) ω
  have hg_meas : Measurable[bitFiltration π (κ + m)] g_stop :=
    measurable_postLikRatio_cappedStop P_X θ₀ θ₁ π hT hm1
  have hg_int := integrable_of_measurable_bitFiltration π hg_meas ν
  have hkl_int : Integrable (fun ω ↦ klFun (g_stop ω)) ν :=
    integrable_of_measurable_bitFiltration π
      (by let _ : MeasurableSpace (ℕ → ℝ) := bitFiltration π (κ + m)
          exact measurable_klFun.comp hg_meas) ν
  have hcondDelay_lt : condDelay P_X θ₀ θ₁ π T κ < ENNReal.ofReal ((1 - ε) * Real.log γ / K) := by
    rw [wadd_def] at hwadd_lt; exact (le_iSup (condDelay P_X θ₀ θ₁ π T) κ).trans_lt hwadd_lt
  have hcondDelay_ne_top : condDelay P_X θ₀ θ₁ π T κ ≠ ⊤ := hcondDelay_lt.ne_top
  have hcondDelay_real_lt : (condDelay P_X θ₀ θ₁ π T κ).toReal < (1 - ε) * Real.log γ / K := by
    have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hcondDelay_lt
    rwa [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (sub_nonneg.mpr hε1.le) hlogγ_pos.le)
      hKL_pos.le)] at h1
  have hdelay_le : ∫⁻ ω in E_κ, ENat.toENNReal ((show ℕ∞ from T ω) - (κ : ℕ∞)) ∂P_kap ≤
      condDelay P_X θ₀ θ₁ π T κ * P_kap E_κ := by
    have hdiv : (∫⁻ ω in E_κ, ENat.toENNReal ((show ℕ∞ from T ω) - (κ : ℕ∞)) ∂P_kap) / P_kap E_κ ≤
        condDelay P_X θ₀ θ₁ π T κ := by
      rw [condDelay_def]; exact le_iSup₂_of_le E_κ hE_meas (le_iSup_of_le hPkap_E_ne le_rfl)
    exact (ENNReal.div_le_iff hPkap_E_ne (measure_ne_top P_kap E_κ)).mp hdiv
  obtain ⟨hE_part, hAB_disj, hg_ED, hg_E, hstep_sum⟩ :=
    stopped_kl_summary h0 hbdd hKL_pos π hT hm1 hcondDelay_ne_top hdelay_le
  have hg_one : ∫ ω, g_stop ω ∂ν = 1 := by
    rw [hν_int, hg_E, hP_E_real_eq, inv_mul_cancel₀ hP_E_pos.ne']
  have hμD_eq : ∫ ω in D, g_stop ω ∂ν = P_kap.real (E_κ ∩ D) / P_kap.real E_κ := by
    rw [← integral_indicator hD_amb, hν_int, setIntegral_indicator hD_amb,
      hg_ED, hP_E_real_eq, div_eq_inv_mul]
  have hPkap_B_le : (m : ℝ) * P_kap.real B_ge ≤
      (condDelay P_X θ₀ θ₁ π T κ).toReal * P_kap.real E_κ := by
    have hmono : (m : ℝ≥0∞) * P_kap B_ge ≤
        ∫⁻ ω in E_κ, ENat.toENNReal ((show ℕ∞ from T ω) - (κ : ℕ∞)) ∂P_kap := by
      have h1 : (m : ℝ≥0∞) * P_kap B_ge = ∫⁻ _ in B_ge, (m : ℝ≥0∞) ∂P_kap :=
        (setLIntegral_const _ _).symm
      have h2 : ∫⁻ _ in B_ge, (m : ℝ≥0∞) ∂P_kap ≤
          ∫⁻ ω in B_ge, ENat.toENNReal ((show ℕ∞ from T ω) - (κ : ℕ∞)) ∂P_kap := by
        refine setLIntegral_mono' hB_amb fun ω hω ↦ ?_
        have hm_le : (m : ℕ∞) ≤ (show ℕ∞ from T ω) - (κ : ℕ∞) := by
          rcases withTop_cases (x := T ω) with hTw | ⟨t, hTw⟩
          · rw [hTw]
            exact le_top.trans_eq (show (⊤ : ℕ∞) - (κ : ℕ∞) = ⊤ from WithTop.top_sub_coe).symm
          · dsimp only [B_ge, Set.mem_ofPred_eq] at hω
            have ht := Nat.cast_le.mp (hTw ▸ hω)
            rw [hTw]
            change (m : ℕ∞) ≤ ((t - κ : ℕ) : ℕ∞); exact Nat.cast_le.mpr (by omega)
        simpa using ENat.toENNReal_mono hm_le
      exact h1 ▸ h2.trans (lintegral_mono_set fun _ hω ↦ show (κ : WithTop ℕ) ≤ T _ from
        le_trans (Nat.cast_le.mpr (Nat.le_add_right κ m)) hω)
    have htoReal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top hcondDelay_ne_top (measure_ne_top P_kap E_κ)) (hmono.trans hdelay_le)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def] at htoReal
  have hμD_gt : 1 - ε / 4 < ∫ ω in D, g_stop ω ∂ν := by
    have hsum := measureReal_union hAB_disj hB_amb (μ := P_kap); rw [hE_part] at hsum
    have hB_ratio : P_kap.real B_ge / P_kap.real E_κ < ε / 4 := by
      have h1 : P_kap.real B_ge / P_kap.real E_κ ≤ (condDelay P_X θ₀ θ₁ π T κ).toReal / m := by
        rw [div_le_div_iff₀ (hP_E_real_eq ▸ hP_E_pos) hm_pos]; linarith
      have h2 := div_lt_div_of_pos_right hcondDelay_real_lt hm_pos
      have h3 : ((1 - ε) * Real.log γ / K) / m ≤ (1 - ε) * ε / 4 := by
        calc ((1 - ε) * Real.log γ / K) / m
            ≤ ((1 - ε) * Real.log γ / K) / ((4 / ε) * Real.log γ / K) :=
              div_le_div_of_nonneg_left
                (div_nonneg (mul_nonneg (sub_nonneg.mpr hε1.le) hlogγ_pos.le) hKL_pos.le)
                (div_pos (mul_pos (div_pos (by norm_num) hε0) hlogγ_pos) hKL_pos) hm_ge_real
          _ = (1 - ε) * ε / 4 := by
              rw [div_div_div_cancel_right₀ (hKL_pos.ne' : K ≠ 0),
                mul_div_mul_right _ _ hlogγ_pos.ne', div_div_eq_mul_div]
      exact h1.trans_lt (h2.trans_le h3) |>.trans (by nlinarith)
    rw [hμD_eq, show P_kap.real (E_κ ∩ D) / P_kap.real E_κ = 1 - P_kap.real B_ge / P_kap.real E_κ by
      rw [show P_kap.real (E_κ ∩ D) = P_kap.real E_κ - P_kap.real B_ge by linarith, sub_div,
        div_self (hP_E_real_eq ▸ hP_E_pos).ne']]
    linarith
  have hνD_pos : 0 < ν.real D := by
    rcases eq_or_lt_of_le (measureReal_nonneg (μ := ν) (s := D)) with h0_eq | hpos
    · have hνD0 : ν D = 0 := by
        have := congrArg ENNReal.ofReal h0_eq.symm
        rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν D),
          ENNReal.ofReal_zero] at this
      have hzero : ∫ ω in D, g_stop ω ∂ν = 0 := by simp [Measure.restrict_eq_zero.mpr hνD0]
      linarith
    · exact hpos
  have hνD_le : ν.real D ≤ (m : ℝ) / γ := by
    rw [hν_real hD_amb]; exact (div_le_iff₀ hP_E_pos).mpr hE_markov
  have hνD_Ioo : ν.real D ∈ Set.Ioo 0 1 := ⟨hνD_pos, hνD_le.trans_lt (hmγ_div.trans (by linarith))⟩
  have hμD_Icc : (∫ ω in D, g_stop ω ∂ν) ∈ Set.Icc 0 1 :=
    ⟨by linarith, by
      rw [hμD_eq, div_le_one (hP_E_real_eq ▸ hP_E_pos)]
      exact measureReal_mono Set.inter_subset_left⟩
  have hKL_lower : (1 - ε) * Real.log γ < binaryKLDiv (∫ ω in D, g_stop ω ∂ν) (ν.real D) := by
    have hlog_inv : Real.log (γ / (m : ℝ)) ≤ Real.log (1 / ν.real D) := by
      refine Real.log_le_log (div_pos (zero_lt_one.trans hγ1) hm_pos) ?_
      rw [← inv_div (m : ℝ) γ, one_div]; exact inv_anti₀ hνD_pos hνD_le
    have hlog_gm_pos : 0 ≤ Real.log (γ / (m : ℝ)) :=
      Real.log_nonneg ((one_le_div hm_pos).mpr hm_lt_γ.le)
    calc (1 - ε) * Real.log γ < (1 - ε / 4) * Real.log (γ / (m : ℝ)) - Real.log 2 := hlog_main
      _ ≤ (∫ ω in D, g_stop ω ∂ν) * Real.log (γ / (m : ℝ)) - Real.log 2 := by
          linarith [mul_le_mul_of_nonneg_right hμD_gt.le hlog_gm_pos]
      _ ≤ (∫ ω in D, g_stop ω ∂ν) * Real.log (1 / ν.real D) - Real.log 2 := by
          linarith [mul_le_mul_of_nonneg_left hlog_inv hμD_Icc.1]
      _ ≤ binaryKLDiv (∫ ω in D, g_stop ω ∂ν) (ν.real D) := by
          linarith [log_two_add_le_binaryKLDiv hμD_Icc hνD_Ioo]
  have hKL_jensen := binaryKLDiv_setIntegral_le_integral_klFun
    (Filter.Eventually.of_forall fun ω ↦ postLikRatio_nonneg P_X θ₀ θ₁ π κ _ ω)
    hg_int hg_one hkl_int hD_amb hνD_Ioo
  have hkl_eq_log : ∫ ω, klFun (g_stop ω) ∂ν =
      (P_inf.real E_κ)⁻¹ * ∫ ω in E_κ, g_stop ω * Real.log (g_stop ω) ∂P_inf := by
    have hglog_int : Integrable (fun ω ↦ g_stop ω * Real.log (g_stop ω)) ν := by
      rw [show (fun ω ↦ g_stop ω * Real.log (g_stop ω)) =
          fun ω ↦ klFun (g_stop ω) + g_stop ω - 1 from
        funext fun ω ↦ by rw [klFun_apply]; ring]
      exact (hkl_int.add hg_int).sub (integrable_const 1)
    have h1 : ∫ ω, klFun (g_stop ω) ∂ν = ∫ ω, g_stop ω * Real.log (g_stop ω) ∂ν := by
      rw [show (fun ω ↦ klFun (g_stop ω)) =
            fun ω ↦ g_stop ω * Real.log (g_stop ω) + (1 - g_stop ω) from
          funext fun ω ↦ by rw [klFun_apply]; ring,
        integral_add (f := fun ω ↦ g_stop ω * Real.log (g_stop ω)) (g := fun ω ↦ 1 - g_stop ω)
          hglog_int ((integrable_const 1).sub hg_int),
        integral_sub (integrable_const 1) hg_int, integral_const, probReal_univ, one_smul, hg_one]
      ring
    rw [h1, hν_int]
  have hKL_upper : ∫ ω, klFun (g_stop ω) ∂ν < (1 - ε) * Real.log γ := by
    calc ∫ ω, klFun (g_stop ω) ∂ν
        = (P_inf.real E_κ)⁻¹ * ∫ ω in E_κ, g_stop ω * Real.log (g_stop ω) ∂P_inf := hkl_eq_log
      _ ≤ (P_inf.real E_κ)⁻¹ * (K * ((condDelay P_X θ₀ θ₁ π T κ).toReal * P_kap.real E_κ)) :=
          mul_le_mul_of_nonneg_left hstep_sum (inv_nonneg.mpr hP_E_pos.le)
      _ = K * (condDelay P_X θ₀ θ₁ π T κ).toReal := by rw [hP_E_real_eq]; field_simp [hP_E_pos.ne']
      _ < K * ((1 - ε) * Real.log γ / K) := mul_lt_mul_of_pos_left hcondDelay_real_lt hKL_pos
      _ = (1 - ε) * Real.log γ := mul_div_cancel₀ _ hKL_pos.ne'
  linarith [hKL_lower, hKL_jensen, hKL_upper]

/-- **Theorem `thm:lower` (`eq:LBT`), infimum form.**
For every `ε ∈ (0, 1)`, once `γ` is sufficiently large (`γ ≥ Γ`), the infimum of `WADD(π, T)`
over all causal 1-bit quantization policies `π` and stopping times `T` satisfying `ARL(T) ≥ γ`
is at least `((1 - ε) * log γ) / KL_M`. -/
theorem inf_wadd_ge_lower_bound
    (P_X : ℝ → Measure ℝ) (θ₀ θ₁ τ_min τ_max : ℝ)
    [IsProbabilityMeasure (P_X θ₀)] [IsProbabilityMeasure (P_X θ₁)]
    (h0 : ∀ τ ∈ Set.Icc τ_min τ_max, cdf (P_X θ₀) τ ∈ Set.Ioo 0 1)
    (hbdd : BddAbove (oneBitKL P_X θ₀ θ₁ '' Set.Icc τ_min τ_max))
    (hKL_pos : 0 < maxOneBitKL P_X θ₀ θ₁ τ_min τ_max)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Γ : ℝ, 1 < Γ ∧ ∀ γ : ℝ, Γ ≤ γ →
      ENNReal.ofReal ((1 - ε) * Real.log γ / maxOneBitKL P_X θ₀ θ₁ τ_min τ_max) ≤
        ⨅ (π : QuantizationPolicy τ_min τ_max) (T : (ℕ → ℝ) → WithTop ℕ)
          (_ : IsStoppingTime (bitFiltration π) T)
          (_ : ENNReal.ofReal γ ≤ arl P_X θ₀ T),
          wadd P_X θ₀ θ₁ π T := by
  obtain ⟨Γ, hΓ, h⟩ := wadd_lower_bound_asymptotic P_X θ₀ θ₁ τ_min τ_max h0 hbdd hKL_pos hε0 hε1
  exact ⟨Γ, hΓ, fun γ hγ ↦ le_iInf fun π ↦ le_iInf fun T ↦ le_iInf fun hT ↦
    le_iInf fun harl ↦ h γ hγ π T hT harl⟩

end Papers.arxiv_2608_18391
