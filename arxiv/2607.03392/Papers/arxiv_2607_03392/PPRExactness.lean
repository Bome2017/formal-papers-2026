module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Flamich, Öykü Sıla Güner, Yanxiao
   Liu, Deniz Gündüz, "Scalable Differentially Private Data Compression via Diffusion and
   Stochastic Codes", arXiv:2607.03392, https://arxiv.org/abs/2607.03392. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2607_03392.Defs
public import Papers.arxiv_2607_03392.PPRCalculus
public import Papers.arxiv_2607_03392.PPRGamma

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Distributions.Exponential
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Exact Poisson Private Representation (PPR) Sampling Correctness (`arXiv:2607.03392`)

Proves from first principles under standard Lean axioms the exact joint strict-minimizer formula
and exact sampling correctness `M_K ~ P` for the Poisson Private Representation (Section 2.3,
Definition 1, `def:ppr`, `main.tex:922-959`).

## Main definitions

- `Papers.arxiv_2607_03392.exactPPRStrictMinAt`: event that index `k : ℕ` is the strict global
  minimizer of the exact PPR score.
- `Papers.arxiv_2607_03392.pprPoissonPhi`, `pprPoissonKernel`: Poisson intensity and kernel
  appearing in the exact PPR strict-minimizer integral identity.

## Main results

- `lintegral_exactPPR_strictMin_at`: exact closed-form integral formula on `exactPPRStrictMinAt`.
- `lintegral_exactPPR_strictMin_sum`: summing over all `k : ℕ` gives `∫⁻ m, f m * r m ∂Q`.
- `ae_exists_strict_min_exactPPR`: almost surely a unique strict global minimizer exists.
- `exactPPR_hasLaw_withDensity`, `exactPPR_hasLaw`: exact sampling correctness `M_K ~ P`
  (`main.tex:957`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_03392

/-! ### Section 1: Splitting Infinite Product Spaces and Elementary Integrals -/

private lemma measurable_prod_snd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : α × β → γ} (hf : Measurable f) (a : α) :
    Measurable (fun b : β ↦ f (a, b)) :=
  hf.comp (measurable_const.prodMk measurable_id)

private def splitSeq {α : Type*} [MeasurableSpace α] (n : ℕ) :
    (ℕ → α) ≃ᵐ (Fin n → α) × (ℕ → α) where
  toFun f := (fun i : Fin n ↦ f i.val, fun j : ℕ ↦ f (n + j))
  invFun p k := if h : k < n then p.1 ⟨k, h⟩ else p.2 (k - n)
  left_inv f := by
    funext k
    by_cases h : k < n
    · simp [h]
    · simp [h, Nat.add_sub_cancel' (not_lt.mp h)]
  right_inv p := by
    ext i
    · simp [i.isLt]
    · have hnot : ¬ (n + i < n) := by omega
      simp [hnot]
  measurable_toFun :=
    (Measurable.of_eval fun i ↦ measurable_pi_apply i.val).prodMk
      (Measurable.of_eval fun j ↦ measurable_pi_apply (n + j))
  measurable_invFun := by
    refine Measurable.of_eval fun k ↦ ?_
    change Measurable (fun p : (Fin n → α) × (ℕ → α) ↦
      if h : k < n then p.1 ⟨k, h⟩ else p.2 (k - n))
    by_cases h : k < n
    · simp only [dite_eq_left h]
      exact (measurable_pi_apply (Fin.mk k h)).comp measurable_fst
    · simp only [dite_eq_right h]
      exact (measurable_pi_apply (k - n)).comp measurable_snd

private lemma measurePreserving_splitSeq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (n : ℕ) :
    MeasurePreserving (splitSeq (α := α) n)
      (Measure.infinitePi fun _ : ℕ ↦ μ)
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ μ)) := by
  have hsymm :
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.infinitePi fun _ : ℕ ↦ μ)).map
        (splitSeq (α := α) n).symm = Measure.infinitePi fun _ : ℕ ↦ μ := by
    refine Measure.eq_infinitePi (fun _ : ℕ ↦ μ) fun s t ht ↦ ?_
    rw [Measure.map_apply (splitSeq n).symm.measurable
      (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
    let A : Set (Fin n → α) :=
      Set.univ.pi fun i : Fin n ↦ if i.val ∈ s then t i.val else Set.univ
    let s₂ : Finset ℕ := s.filter (n ≤ ·)
    let B : Set (ℕ → α) := ((s₂.image (· - n) : Finset ℕ) : Set ℕ).pi fun j ↦ t (n + j)
    have hpre : (splitSeq (α := α) n).symm ⁻¹' (s : Set ℕ).pi t = A ×ˢ B := by
      ext p
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, A, B,
        Set.mem_univ, forall_const, Finset.mem_image, Finset.mem_filter, s₂]
      constructor
      · intro hp
        refine ⟨fun i ↦ ?_, fun j ⟨k, ⟨hks, hnk⟩, hkj⟩ ↦ ?_⟩
        · by_cases hi : i.val ∈ s
          · rw [ite_eq_left hi]
            have h1 := hp i.val hi
            change (if h : i.val < n then p.1 ⟨i.val, h⟩ else p.2 (i.val - n)) ∈ t i.val at h1
            rwa [dite_eq_left i.isLt] at h1
          · rw [ite_eq_right hi]; exact Set.mem_univ _
        · have h1 := hp k hks
          have hnot : ¬ (k < n) := not_lt.mpr hnk
          change (if h : k < n then p.1 ⟨k, h⟩ else p.2 (k - n)) ∈ t k at h1
          rw [dite_eq_right hnot] at h1
          subst hkj
          rwa [Nat.add_sub_cancel' hnk]
      · rintro ⟨hA, hB⟩ k hks
        change (if h : k < n then p.1 ⟨k, h⟩ else p.2 (k - n)) ∈ t k
        by_cases hk : k < n
        · rw [dite_eq_left hk]
          have h1 := hA ⟨k, hk⟩
          simpa [hks] using h1
        · rw [dite_eq_right hk]
          have hnk : n ≤ k := not_lt.mp hk
          have h1 := hB (k - n) ⟨k, ⟨hks, hnk⟩, rfl⟩
          rwa [Nat.add_sub_cancel' hnk] at h1
    rw [hpre, Measure.prod_prod]
    have hA_val : (Measure.pi fun _ : Fin n ↦ μ) A = ∏ k ∈ s.filter (· < n), μ (t k) := by
      rw [Measure.pi_pi]
      calc
        ∏ i : Fin n, μ (if i.val ∈ s then t i.val else Set.univ)
          = ∏ i : Fin n, (if i.val ∈ s then μ (t i.val) else 1) := by
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            split_ifs <;> simp
        _ = ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val ∈ s), μ (t i.val) := by
            rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        _ = ∏ k ∈ s.filter (· < n), μ (t k) := by
            refine Finset.prod_bij (fun i _ ↦ i.val) ?_ ?_ ?_ ?_
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              exact ⟨hi, i.isLt⟩
            · intro a _ b _ hab; exact Fin.ext hab
            · intro k hk
              simp only [Finset.mem_filter] at hk
              exact ⟨⟨k, hk.2⟩, by simp [hk.1], rfl⟩
            · intro _ _; rfl
    have hB_val : (Measure.infinitePi fun _ : ℕ ↦ μ) B = ∏ k ∈ s.filter (n ≤ ·), μ (t k) := by
      rw [Measure.infinitePi_pi (μ := fun _ : ℕ ↦ μ) (fun j _ ↦ ht (n + j))]
      rw [Finset.prod_image]
      · refine Finset.prod_congr rfl fun k hk ↦ ?_
        rw [Nat.add_sub_cancel' (Finset.mem_filter.mp hk).2]
      · intro a ha b hb hab
        dsimp only at hab
        have hna : n ≤ a := (Finset.mem_filter.mp ha).2
        have hnb : n ≤ b := (Finset.mem_filter.mp hb).2
        omega
    rw [hA_val, hB_val]
    have hnot_eq : s.filter (n ≤ ·) = s.filter (fun k ↦ ¬ k < n) := by
      ext k; simp [not_lt]
    rw [hnot_eq, Finset.prod_filter_mul_prod_filter_not]
  refine ⟨(splitSeq n).measurable, ?_⟩
  conv_lhs => rw [← hsymm]
  rw [Measure.map_map (splitSeq n).measurable (splitSeq n).symm.measurable]
  simp

private def pprPrefix {𝓜 : Type*} (n : ℕ) (ω : PPRSpace 𝓜) :
    (Fin n → 𝓜) × (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i ↦ ω.1 i.val, fun i ↦ ω.2.1 i.val, fun i ↦ ω.2.2 i.val)

private def pprSuffix {𝓜 : Type*} (n : ℕ) (ω : PPRSpace 𝓜) : PPRSpace 𝓜 :=
  (fun j ↦ ω.1 (n + j), fun j ↦ ω.2.1 (n + j), fun j ↦ ω.2.2 (n + j))

private def pprPrefixMeasure {𝓜 : Type*} [MeasurableSpace 𝓜] (Q : Measure 𝓜) (n : ℕ) :
    Measure ((Fin n → 𝓜) × (Fin n → ℝ) × (Fin n → ℝ)) :=
  (Measure.pi fun _ : Fin n ↦ Q).prod
    ((Measure.pi fun _ : Fin n ↦ expMeasure 1).prod (Measure.pi fun _ : Fin n ↦ expMeasure 1))

private lemma lintegral_pprMeasure_split {𝓜 : Type*} [MeasurableSpace 𝓜] (Q : Measure 𝓜)
    [IsProbabilityMeasure Q] (n : ℕ)
    {F : ((Fin n → 𝓜) × (Fin n → ℝ) × (Fin n → ℝ)) → PPRSpace 𝓜 → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    ∫⁻ ω, F (pprPrefix n ω) (pprSuffix n ω) ∂pprMeasure Q =
      ∫⁻ pre, ∫⁻ suf, F pre suf ∂pprMeasure Q ∂pprPrefixMeasure Q n := by
  have : IsProbabilityMeasure (expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hmpM := measurePreserving_splitSeq Q n
  have hmpE := measurePreserving_splitSeq (expMeasure 1) n
  have hmpV := measurePreserving_splitSeq (expMeasure 1) n
  let μM₁ := Measure.pi fun _ : Fin n ↦ Q
  let μM₂ := Measure.infinitePi fun _ : ℕ ↦ Q
  let μE₁ := Measure.pi fun _ : Fin n ↦ expMeasure 1
  let μE₂ := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let μV₁ := Measure.pi fun _ : Fin n ↦ expMeasure 1
  let μV₂ := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let G : (Fin n → 𝓜) → (ℕ → 𝓜) → (Fin n → ℝ) → (ℕ → ℝ) → (Fin n → ℝ) → (ℕ → ℝ) → ℝ≥0∞ :=
    fun M₁ M₂ E₁ E₂ V₁ V₂ ↦ F (M₁, E₁, V₁) (M₂, E₂, V₂)
  have hM_meas : Measurable (fun ω : PPRSpace 𝓜 ↦ F (pprPrefix n ω) (pprSuffix n ω)) := by
    refine hF.comp (Measurable.prodMk ?_ ?_)
    · exact ((Measurable.of_eval fun i : Fin n ↦
          (measurable_pi_apply i.val).comp measurable_fst).prodMk
        ((Measurable.of_eval fun i : Fin n ↦
            (measurable_pi_apply i.val).comp (measurable_fst.comp measurable_snd)).prodMk
          (Measurable.of_eval fun i : Fin n ↦
            (measurable_pi_apply i.val).comp (measurable_snd.comp measurable_snd))))
    · exact ((Measurable.of_eval fun j : ℕ ↦
          (measurable_pi_apply (n + j)).comp measurable_fst).prodMk
        ((Measurable.of_eval fun j : ℕ ↦
            (measurable_pi_apply (n + j)).comp (measurable_fst.comp measurable_snd)).prodMk
          (Measurable.of_eval fun j : ℕ ↦
            (measurable_pi_apply (n + j)).comp (measurable_snd.comp measurable_snd))))
  have hlhs : ∫⁻ ω, F (pprPrefix n ω) (pprSuffix n ω) ∂pprMeasure Q =
      ∫⁻ M₁, ∫⁻ M₂, ∫⁻ E₁, ∫⁻ E₂, ∫⁻ V₁, ∫⁻ V₂, G M₁ M₂ E₁ E₂ V₁ V₂
        ∂μV₂ ∂μV₁ ∂μE₂ ∂μE₁ ∂μM₂ ∂μM₁ := by
    rw [lintegral_pprMeasure Q hM_meas.aemeasurable]
    have hinner1 (M : ℕ → 𝓜) :
        ∫⁻ ev : (ℕ → ℝ) × (ℕ → ℝ),
            F (pprPrefix n (M, ev)) (pprSuffix n (M, ev)) ∂μE₂.prod μV₂ =
          ∫⁻ E₁, ∫⁻ E₂, ∫⁻ V₁, ∫⁻ V₂,
            G ((splitSeq n M).1) ((splitSeq n M).2) E₁ E₂ V₁ V₂ ∂μV₂ ∂μV₁ ∂μE₂ ∂μE₁ := by
      rw [lintegral_prod _ (measurable_prod_snd hM_meas M).aemeasurable]
      have hinner2 (E : ℕ → ℝ) :
          ∫⁻ V : ℕ → ℝ, F (pprPrefix n (M, E, V)) (pprSuffix n (M, E, V)) ∂μV₂ =
            ∫⁻ V₁, ∫⁻ V₂,
              G ((splitSeq n M).1) ((splitSeq n M).2)
                ((splitSeq n E).1) ((splitSeq n E).2) V₁ V₂ ∂μV₂ ∂μV₁ := by
        have hm2 : Measurable (fun p : (Fin n → ℝ) × (ℕ → ℝ) ↦
            G ((splitSeq n M).1) ((splitSeq n M).2)
              ((splitSeq n E).1) ((splitSeq n E).2) p.1 p.2) :=
          hF.comp ((measurable_const.prodMk (measurable_const.prodMk measurable_fst)).prodMk
            (measurable_const.prodMk (measurable_const.prodMk measurable_snd)))
        rw [← lintegral_prod _ hm2.aemeasurable, ← hmpV.lintegral_comp hm2]
        rfl
      simp_rw [hinner2]
      have hm3' : Measurable (fun q : ((Fin n → ℝ) × (ℕ → ℝ)) × ((Fin n → ℝ) × (ℕ → ℝ)) ↦
          G ((splitSeq n M).1) ((splitSeq n M).2) q.1.1 q.1.2 q.2.1 q.2.2) :=
        hF.comp ((measurable_const.prodMk
            ((measurable_fst.comp measurable_fst).prodMk
              (measurable_fst.comp measurable_snd))).prodMk
          (measurable_const.prodMk
            ((measurable_snd.comp measurable_fst).prodMk
              (measurable_snd.comp measurable_snd))))
      have hm3 : Measurable (fun p : (Fin n → ℝ) × (ℕ → ℝ) ↦
          ∫⁻ V₁, ∫⁻ V₂,
            G ((splitSeq n M).1) ((splitSeq n M).2) p.1 p.2 V₁ V₂ ∂μV₂ ∂μV₁) := by
        have hrew : (fun p : (Fin n → ℝ) × (ℕ → ℝ) ↦
            ∫⁻ V₁, ∫⁻ V₂,
              G ((splitSeq n M).1) ((splitSeq n M).2) p.1 p.2 V₁ V₂ ∂μV₂ ∂μV₁) =
            fun p ↦ ∫⁻ v : (Fin n → ℝ) × (ℕ → ℝ),
              G ((splitSeq n M).1) ((splitSeq n M).2) p.1 p.2 v.1 v.2 ∂μV₁.prod μV₂ :=
          funext fun p ↦ (lintegral_prod _ (measurable_prod_snd hm3' p).aemeasurable).symm
        rw [hrew]
        exact hm3'.lintegral_prod_right'
      rw [← lintegral_prod _ hm3.aemeasurable, ← hmpE.lintegral_comp hm3]
    change ∫⁻ M : ℕ → 𝓜, ∫⁻ ev : (ℕ → ℝ) × (ℕ → ℝ),
      F (pprPrefix n (M, ev)) (pprSuffix n (M, ev)) ∂μE₂.prod μV₂ ∂μM₂ = _
    simp_rw [hinner1]
    have hm4' : Measurable (fun q : ((Fin n → 𝓜) × (ℕ → 𝓜)) ×
        (((Fin n → ℝ) × (ℕ → ℝ)) × ((Fin n → ℝ) × (ℕ → ℝ))) ↦
        G q.1.1 q.1.2 q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2) :=
      hF.comp ((((measurable_fst.comp measurable_fst).prodMk
          ((measurable_fst.comp (measurable_fst.comp measurable_snd)).prodMk
            (measurable_fst.comp (measurable_snd.comp measurable_snd))))).prodMk
        (((measurable_snd.comp measurable_fst).prodMk
          ((measurable_snd.comp (measurable_fst.comp measurable_snd)).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
    have hm4 : Measurable (fun p : (Fin n → 𝓜) × (ℕ → 𝓜) ↦
        ∫⁻ E₁, ∫⁻ E₂, ∫⁻ V₁, ∫⁻ V₂, G p.1 p.2 E₁ E₂ V₁ V₂ ∂μV₂ ∂μV₁ ∂μE₂ ∂μE₁) := by
      have hrew : (fun p : (Fin n → 𝓜) × (ℕ → 𝓜) ↦
          ∫⁻ E₁, ∫⁻ E₂, ∫⁻ V₁, ∫⁻ V₂, G p.1 p.2 E₁ E₂ V₁ V₂ ∂μV₂ ∂μV₁ ∂μE₂ ∂μE₁) =
          fun p ↦ ∫⁻ ev : ((Fin n → ℝ) × (ℕ → ℝ)) × ((Fin n → ℝ) × (ℕ → ℝ)),
            G p.1 p.2 ev.1.1 ev.1.2 ev.2.1 ev.2.2 ∂(μE₁.prod μE₂).prod (μV₁.prod μV₂) := by
        funext p
        have hp_m := measurable_prod_snd hm4' p
        rw [lintegral_prod _ hp_m.aemeasurable,
          lintegral_prod _ hp_m.lintegral_prod_right'.aemeasurable]
        refine lintegral_congr fun E₁ ↦ lintegral_congr fun E₂ ↦ ?_
        exact (lintegral_prod _ (measurable_prod_snd hp_m (E₁, E₂)).aemeasurable).symm
      rw [hrew]
      exact hm4'.lintegral_prod_right'
    rw [← lintegral_prod _ hm4.aemeasurable, ← hmpM.lintegral_comp hm4]
  have hrhs : ∫⁻ pre, ∫⁻ suf, F pre suf ∂pprMeasure Q ∂pprPrefixMeasure Q n =
      ∫⁻ M₁, ∫⁻ E₁, ∫⁻ V₁, ∫⁻ M₂, ∫⁻ E₂, ∫⁻ V₂, G M₁ M₂ E₁ E₂ V₁ V₂
        ∂μV₂ ∂μE₂ ∂μM₂ ∂μV₁ ∂μE₁ ∂μM₁ := by
    have hinner_suf (pre : (Fin n → 𝓜) × (Fin n → ℝ) × (Fin n → ℝ)) :
        ∫⁻ suf, F pre suf ∂pprMeasure Q =
          ∫⁻ M₂, ∫⁻ E₂, ∫⁻ V₂, G pre.1 M₂ pre.2.1 E₂ pre.2.2 V₂ ∂μV₂ ∂μE₂ ∂μM₂ := by
      have hp_m : Measurable (fun suf : PPRSpace 𝓜 ↦ F pre suf) := measurable_prod_snd hF pre
      rw [lintegral_pprMeasure Q hp_m.aemeasurable]
      refine lintegral_congr fun M₂ ↦ ?_
      rw [lintegral_prod _ (measurable_prod_snd hp_m M₂).aemeasurable]
    have hm_outer : Measurable (fun pre : (Fin n → 𝓜) × (Fin n → ℝ) × (Fin n → ℝ) ↦
        ∫⁻ suf, F pre suf ∂pprMeasure Q) := hF.lintegral_prod_right'
    unfold pprPrefixMeasure
    rw [lintegral_prod _ hm_outer.aemeasurable]
    refine lintegral_congr fun M₁ ↦ ?_
    rw [lintegral_prod _ (measurable_prod_snd hm_outer M₁).aemeasurable]
    refine lintegral_congr fun E₁ ↦ lintegral_congr fun V₁ ↦ hinner_suf (M₁, E₁, V₁)
  rw [hlhs, hrhs]
  refine lintegral_congr fun M₁ ↦ ?_
  have hswap1 (M₂ : ℕ → 𝓜) (E₁ : Fin n → ℝ) :
      ∫⁻ E₂, ∫⁻ V₁, ∫⁻ V₂, G M₁ M₂ E₁ E₂ V₁ V₂ ∂μV₂ ∂μV₁ ∂μE₂ =
        ∫⁻ V₁, ∫⁻ E₂, ∫⁻ V₂, G M₁ M₂ E₁ E₂ V₁ V₂ ∂μV₂ ∂μE₂ ∂μV₁ := by
    have hm' : Measurable (fun q : ((ℕ → ℝ) × (Fin n → ℝ)) × (ℕ → ℝ) ↦
        G M₁ M₂ E₁ q.1.1 q.1.2 q.2) :=
      hF.comp ((measurable_const.prodMk (measurable_const.prodMk
          (measurable_snd.comp measurable_fst))).prodMk
        (measurable_const.prodMk ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
    exact lintegral_lintegral_swap hm'.lintegral_prod_right'.aemeasurable
  simp_rw [hswap1]
  have hswap2 :
      ∫⁻ M₂, ∫⁻ E₁, ∫⁻ V₁, ∫⁻ E₂, ∫⁻ V₂, G M₁ M₂ E₁ E₂ V₁ V₂ ∂μV₂ ∂μE₂ ∂μV₁ ∂μE₁ ∂μM₂ =
        ∫⁻ E₁, ∫⁻ M₂, ∫⁻ V₁, ∫⁻ E₂, ∫⁻ V₂, G M₁ M₂ E₁ E₂ V₁ V₂ ∂μV₂ ∂μE₂ ∂μV₁ ∂μM₂ ∂μE₁ := by
    have hm' : Measurable (fun q : ((ℕ → 𝓜) × (Fin n → ℝ)) × ((Fin n → ℝ) × (ℕ → ℝ) × (ℕ → ℝ)) ↦
        G M₁ q.1.1 q.1.2 q.2.2.1 q.2.1 q.2.2.2) :=
      hF.comp ((measurable_const.prodMk
          ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
        ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
            (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
    have hm : Measurable (fun p : (ℕ → 𝓜) × (Fin n → ℝ) ↦
        ∫⁻ V₁, ∫⁻ E₂, ∫⁻ V₂, G M₁ p.1 p.2 E₂ V₁ V₂ ∂μV₂ ∂μE₂ ∂μV₁) := by
      have hrew : (fun p : (ℕ → 𝓜) × (Fin n → ℝ) ↦
          ∫⁻ V₁, ∫⁻ E₂, ∫⁻ V₂, G M₁ p.1 p.2 E₂ V₁ V₂ ∂μV₂ ∂μE₂ ∂μV₁) =
          fun p ↦ ∫⁻ q : (Fin n → ℝ) × (ℕ → ℝ) × (ℕ → ℝ),
            G M₁ p.1 p.2 q.2.1 q.1 q.2.2 ∂μV₁.prod (μE₂.prod μV₂) := by
        funext p
        have hp_m := measurable_prod_snd hm' p
        rw [lintegral_prod _ hp_m.aemeasurable]
        refine lintegral_congr fun V₁ ↦ ?_
        exact (lintegral_prod _ (measurable_prod_snd hp_m V₁).aemeasurable).symm
      rw [hrew]
      exact hm'.lintegral_prod_right'
    exact lintegral_lintegral_swap hm.aemeasurable
  rw [hswap2]
  refine lintegral_congr fun E₁ ↦ ?_
  have hm3' : Measurable (fun q : ((ℕ → 𝓜) × (Fin n → ℝ)) × ((ℕ → ℝ) × (ℕ → ℝ)) ↦
      G M₁ q.1.1 E₁ q.2.1 q.1.2 q.2.2) :=
    hF.comp ((measurable_const.prodMk (measurable_const.prodMk
        (measurable_snd.comp measurable_fst))).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have hm3 : Measurable (fun p : (ℕ → 𝓜) × (Fin n → ℝ) ↦
      ∫⁻ E₂, ∫⁻ V₂, G M₁ p.1 E₁ E₂ p.2 V₂ ∂μV₂ ∂μE₂) := by
    have hrew : (fun p : (ℕ → 𝓜) × (Fin n → ℝ) ↦
        ∫⁻ E₂, ∫⁻ V₂, G M₁ p.1 E₁ E₂ p.2 V₂ ∂μV₂ ∂μE₂) =
        fun p ↦ ∫⁻ ev : (ℕ → ℝ) × (ℕ → ℝ), G M₁ p.1 E₁ ev.1 p.2 ev.2 ∂μE₂.prod μV₂ :=
      funext fun p ↦ (lintegral_prod _ (measurable_prod_snd hm3' p).aemeasurable).symm
    rw [hrew]
    exact hm3'.lintegral_prod_right'
  exact lintegral_lintegral_swap hm3.aemeasurable

private lemma lintegral_pi_prod_fn {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (k : ℕ) (f : Fin k → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin k → α, (∏ i : Fin k, f i (x i)) ∂Measure.pi (fun _ : Fin k ↦ μ) =
      ∏ i : Fin k, ∫⁻ a, f i a ∂μ := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) 0
    have hm : Measurable (fun x : Fin (m + 1) → α ↦ ∏ i : Fin (m + 1), f i (x i)) :=
      Finset.measurable_prod _ fun i _ ↦ (hf i).comp (measurable_pi_apply i)
    rw [← hmp.symm.lintegral_comp hm, lintegral_prod]
    swap
    · exact (hm.comp (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable).aemeasurable
    have hstep (a : α) (v : Fin m → α) :
        ∏ i : Fin (m + 1), f i
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0).symm (a, v) i) =
          f 0 a * ∏ j : Fin m, f j.succ (v j) := by
      rw [Fin.prod_univ_succAbove _ 0]
      simp
    simp_rw [hstep]
    have hmv : Measurable (fun v : Fin m → α ↦ ∏ j : Fin m, f j.succ (v j)) :=
      Finset.measurable_prod _ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)
    simp_rw [lintegral_const_mul _ hmv, ih (fun j ↦ f j.succ) (fun j ↦ hf j.succ)]
    rw [lintegral_mul_const _ (hf 0), Fin.prod_univ_succAbove _ 0]
    rfl

/-! ### Section 2: Exact PPR Poisson Kernel, Strict-Minimizer Identity, and Exactness -/

/-- The event on `PPRSpace 𝓜` that index `k : ℕ` is the strict global minimizer of the exact PPR
selection score `V_j * (T_j / r(M_j))^α` (`eq:ppr_index`, `main.tex:938`). -/
@[expose] def exactPPRStrictMinAt {𝓜 : Type*} (α : ℝ) (r : 𝓜 → ℝ≥0∞) (k : ℕ) : Set (PPRSpace 𝓜) :=
  {ω | ∀ j : ℕ, j ≠ k →
    pprScore α r (ω.1 k) (pprArrivalTime ω.2.1 k) (ω.2.2 k) <
      pprScore α r (ω.1 j) (pprArrivalTime ω.2.1 j) (ω.2.2 j)}

/-- Prefix survival intensity `Φ(m, v, t) = ∫_{0 < u < t} ∫_x exp(-s (r(x) / u)^α) dQ(x) du`
appearing in the exact PPR strict-minimizer distribution. -/
@[expose] def pprPoissonPhi {𝓜 : Type*} [MeasurableSpace 𝓜] (Q : Measure 𝓜) (α : ℝ)
    (r : 𝓜 → ℝ≥0∞) (m : 𝓜) (v t : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Ioo (0 : ℝ) t,
    ∫⁻ x, (ENNReal.expNeg (pprScore α r m t v * (r x / ENNReal.ofReal u) ^ α) : ℝ≥0∞) ∂Q

/-- Exact Poisson-weighted integrand appearing in `lintegral_exactPPR_strictMin_at`. -/
@[expose] def pprPoissonKernel {𝓜 : Type*} [MeasurableSpace 𝓜] (Q : Measure 𝓜) (α : ℝ)
    (r : 𝓜 → ℝ≥0∞) (k : ℕ) (m : 𝓜) (v t : ℝ) : ℝ≥0∞ :=
  let Φ := pprPoissonPhi Q α r m v t
  (Φ ^ k / (Nat.factorial k : ℝ≥0∞)) * (ENNReal.expNeg Φ : ℝ≥0∞) *
    (ENNReal.expNeg (ENNReal.ofReal
      (Real.Gamma (1 - 1 / α) * v ^ (1 / α) * t / (r m).toReal)) : ℝ≥0∞)

/-- Product factorization of `pprPoissonKernel` into the Poisson weight at `pprPoissonPhi` and the
tail void factor `exp(-Γ(1 - 1 / α) v^(1 / α) t / r(m))`. -/
theorem pprPoissonKernel_eq_mul_tail {𝓜 : Type*} [MeasurableSpace 𝓜] (Q : Measure 𝓜) (α : ℝ)
    (r : 𝓜 → ℝ≥0∞) (k : ℕ) (m : 𝓜) (v t : ℝ) :
    pprPoissonKernel Q α r k m v t =
      ((pprPoissonPhi Q α r m v t ^ k / (Nat.factorial k : ℝ≥0∞)) *
        (ENNReal.expNeg (pprPoissonPhi Q α r m v t) : ℝ≥0∞)) *
      (ENNReal.expNeg (ENNReal.ofReal
        (Real.Gamma (1 - 1 / α) * v ^ (1 / α) * t / (r m).toReal)) : ℝ≥0∞) := rfl

/-- Upper bound `pprPoissonPhi Q α r m v t ≤ ENNReal.ofReal t` for any probability measure `Q`. -/
theorem pprPoissonPhi_le {𝓜 : Type*} [MeasurableSpace 𝓜] (Q : Measure 𝓜)
    [IsProbabilityMeasure Q] (α : ℝ) (r : 𝓜 → ℝ≥0∞) (m : 𝓜) (v t : ℝ) :
    pprPoissonPhi Q α r m v t ≤ ENNReal.ofReal t := by
  unfold pprPoissonPhi
  calc
    ∫⁻ u in Ioo (0 : ℝ) t,
        ∫⁻ x, (ENNReal.expNeg (pprScore α r m t v * (r x / ENNReal.ofReal u) ^ α) : ℝ≥0∞) ∂Q
      ≤ ∫⁻ _ in Ioo (0 : ℝ) t, (1 : ℝ≥0∞) := by
        refine setLIntegral_mono' measurableSet_Ioo fun u _ ↦ ?_
        calc
          ∫⁻ x, (ENNReal.expNeg (pprScore α r m t v * (r x / ENNReal.ofReal u) ^ α) : ℝ≥0∞) ∂Q
            ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂Q :=
              lintegral_mono fun x ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
          _ = 1 := by simp
    _ = ENNReal.ofReal t := by rw [setLIntegral_one, Real.volume_Ioo, sub_zero]

/-- Joint measurability of `pprPoissonPhi` in `(m, v, t)`. -/
theorem measurable_pprPoissonPhi {𝓜 : Type*} [MeasurableSpace 𝓜] (Q : Measure 𝓜)
    [IsProbabilityMeasure Q] (α : ℝ) {r : 𝓜 → ℝ≥0∞} (hr : Measurable r) :
    Measurable (fun p : 𝓜 × ℝ × ℝ ↦ pprPoissonPhi Q α r p.1 p.2.1 p.2.2) := by
  let q_fun : ℝ≥0∞ → ℝ → ℝ≥0∞ := fun s u ↦
    ∫⁻ x, (ENNReal.expNeg (s * (r x / ENNReal.ofReal u) ^ α) : ℝ≥0∞) ∂Q
  have hq_meas : Measurable (Function.uncurry q_fun) := by
    have hm : Measurable (fun p : (ℝ≥0∞ × ℝ) × 𝓜 ↦
        (ENNReal.expNeg (p.1.1 * (r p.2 / ENNReal.ofReal p.1.2) ^ α) : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        ((measurable_fst.comp measurable_fst).mul
          (((hr.comp measurable_snd).div
            (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_fst))).pow_const α)))
    exact hm.lintegral_prod_right'
  have hs_m : Measurable (fun p : 𝓜 × ℝ × ℝ ↦ pprScore α r p.1 p.2.2 p.2.1) :=
    (measurable_pprScore (α := α) hr).comp
      (measurable_fst.prodMk ((measurable_snd.comp measurable_snd).prodMk
        (measurable_fst.comp measurable_snd)))
  have h1 : Measurable (fun q : (𝓜 × ℝ × ℝ) × ℝ ↦
      Set.indicator {q : (𝓜 × ℝ × ℝ) × ℝ | 0 < q.2 ∧ q.2 < q.1.2.2}
        (fun q ↦ q_fun (pprScore α r q.1.1 q.1.2.2 q.1.2.1) q.2) q) :=
    (hq_meas.comp ((hs_m.comp measurable_fst).prodMk measurable_snd)).indicator
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd
          (measurable_snd.comp (measurable_snd.comp measurable_fst))))
  have hrew : (fun p : 𝓜 × ℝ × ℝ ↦ pprPoissonPhi Q α r p.1 p.2.1 p.2.2) =
      fun p ↦ ∫⁻ u : ℝ, Set.indicator {q : (𝓜 × ℝ × ℝ) × ℝ | 0 < q.2 ∧ q.2 < q.1.2.2}
        (fun q ↦ q_fun (pprScore α r q.1.1 q.1.2.2 q.1.2.1) q.2) (p, u) := by
    funext p
    unfold pprPoissonPhi
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : 0 < u ∧ u < p.2.2
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]
  rw [hrew]
  exact h1.lintegral_prod_right'

/-- Joint measurability of `pprPoissonKernel` in `(m, v, t)`. -/
theorem measurable_pprPoissonKernel {𝓜 : Type*} [MeasurableSpace 𝓜] (Q : Measure 𝓜)
    [IsProbabilityMeasure Q] (α : ℝ) {r : 𝓜 → ℝ≥0∞} (hr : Measurable r) (k : ℕ) :
    Measurable (fun p : 𝓜 × ℝ × ℝ ↦ pprPoissonKernel Q α r k p.1 p.2.1 p.2.2) := by
  have hΦ := measurable_pprPoissonPhi Q α hr
  unfold pprPoissonKernel
  refine (((hΦ.pow_const k).div_const _).mul
    (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hΦ))).mul ?_
  refine measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
    (ENNReal.measurable_ofReal.comp ?_))
  exact ((measurable_const.mul ((measurable_fst.comp measurable_snd).pow_const (1 / α))).mul
    (measurable_snd.comp measurable_snd)).div
    (ENNReal.measurable_toReal.comp (hr.comp measurable_fst))

/-- Measurability of `m ↦ ∫⁻ v, (∫⁻ t in Ioi 0, pprPoissonKernel Q α r k m v t) ∂expMeasure 1`. -/
theorem measurable_lintegral_pprPoissonKernel {𝓜 : Type*} [MeasurableSpace 𝓜] (Q : Measure 𝓜)
    [IsProbabilityMeasure Q] (α : ℝ) {r : 𝓜 → ℝ≥0∞} (hr : Measurable r) (k : ℕ) :
    Measurable (fun m : 𝓜 ↦
      ∫⁻ v, (∫⁻ t in Ioi (0 : ℝ), pprPoissonKernel Q α r k m v t) ∂expMeasure 1) := by
  have : IsProbabilityMeasure (expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hm := measurable_pprPoissonKernel Q α hr k
  have hrew : (fun m : 𝓜 ↦
      ∫⁻ v, (∫⁻ t in Ioi (0 : ℝ), pprPoissonKernel Q α r k m v t) ∂expMeasure 1) =
      fun m ↦ ∫⁻ vt : ℝ × ℝ, pprPoissonKernel Q α r k m vt.1 vt.2
        ∂(expMeasure 1).prod (volume.restrict (Ioi 0)) := by
    funext m
    symm
    have hm_m : Measurable (fun vt : ℝ × ℝ ↦ pprPoissonKernel Q α r k m vt.1 vt.2) :=
      measurable_prod_snd hm m
    exact lintegral_prod (μ := expMeasure 1) (ν := volume.restrict (Ioi 0)) _ hm_m.aemeasurable
  rw [hrew]
  exact hm.lintegral_prod_right'

/-- Measurability of `exactPPRStrictMinAt`. -/
theorem measurableSet_exactPPRStrictMinAt {𝓜 : Type*} [MeasurableSpace 𝓜] (α : ℝ)
    {r : 𝓜 → ℝ≥0∞} (hr : Measurable r) (k : ℕ) :
    MeasurableSet (exactPPRStrictMinAt α r k) := by
  let s : ℕ → PPRSpace 𝓜 → ℝ≥0∞ := fun j ω ↦
    pprScore α r (ω.1 j) (pprArrivalTime ω.2.1 j) (ω.2.2 j)
  have hs (j : ℕ) : Measurable (s j) := by
    have hm1 : Measurable (fun ω : PPRSpace 𝓜 ↦ ω.1 j) :=
      (measurable_pi_apply j).comp measurable_fst
    have hm2 : Measurable (fun ω : PPRSpace 𝓜 ↦ pprArrivalTime ω.2.1 j) :=
      (measurable_pprArrivalTime j).comp (measurable_fst.comp measurable_snd)
    have hm3 : Measurable (fun ω : PPRSpace 𝓜 ↦ ω.2.2 j) :=
      (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
    exact (measurable_pprScore (α := α) hr).comp (hm1.prodMk (hm2.prodMk hm3))
  have heq : exactPPRStrictMinAt α r k = ⋂ j : ℕ, ⋂ (_ : j ≠ k), {ω | s k ω < s j ω} := by
    ext ω; simp [exactPPRStrictMinAt, s]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt (hs k) (hs j)

/-- The strict-minimizer events `exactPPRStrictMinAt α r k` are pairwise disjoint in `k`. -/
theorem pairwise_disjoint_exactPPRStrictMinAt {𝓜 : Type*} (α : ℝ) (r : 𝓜 → ℝ≥0∞) :
    Pairwise (Disjoint on exactPPRStrictMinAt α r) := by
  intro k₁ k₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro ω h1 h2
  exact lt_asymm (h1 k₂ hne.symm) (h2 k₁ hne)

private lemma lintegral_total_ppr_intensity {𝓜 : Type*} [MeasurableSpace 𝓜] (Q : Measure 𝓜)
    [IsProbabilityMeasure Q] {α t v : ℝ} (hα : 1 < α) (ht : 0 < t) (hv : 0 < v)
    {r : 𝓜 → ℝ≥0∞} (hr : Measurable r) (hr1 : ∫⁻ x, r x ∂Q = 1) {r_m : ℝ≥0∞}
    (hrm0 : 0 < r_m) (hrmtop : r_m ≠ ∞) :
    let s := ENNReal.ofReal v * (ENNReal.ofReal t / r_m) ^ α
    ∫⁻ y in Ioi (0 : ℝ),
        ∫⁻ x, (1 - (ENNReal.expNeg (s * (r x / ENNReal.ofReal y) ^ α) : ℝ≥0∞)) ∂Q =
      ENNReal.ofReal (Real.Gamma (1 - 1 / α) * v ^ (1 / α) * t / r_m.toReal) := by
  intro s
  have hα0 : 0 < α := by linarith
  have hmeas : Measurable (fun p : ℝ × 𝓜 ↦
      (1 : ℝ≥0∞) - (ENNReal.expNeg (s * (r p.2 / ENNReal.ofReal p.1) ^ α) : ℝ≥0∞)) :=
    measurable_const.sub (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
      (measurable_const.mul (((hr.comp measurable_snd).div
        (ENNReal.measurable_ofReal.comp measurable_fst)).pow_const α))))
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  have hr_fin : ∀ᵐ x ∂Q, r x ≠ ∞ :=
    (ae_lt_top hr (by rw [hr1]; exact ENNReal.one_ne_top)).mono fun _ hx ↦ hx.ne
  have hrm_pos : 0 < r_m.toReal := ENNReal.toReal_pos hrm0.ne' hrmtop
  have hinner : ∀ᵐ x ∂Q,
      ∫⁻ y in Ioi (0 : ℝ),
          (1 - (ENNReal.expNeg (s * (r x / ENNReal.ofReal y) ^ α) : ℝ≥0∞)) =
        ENNReal.ofReal (Real.Gamma (1 - 1 / α) * v ^ (1 / α) * t / r_m.toReal) * r x := by
    filter_upwards [hr_fin] with x hxtop
    rcases eq_or_ne (r x) 0 with hx0 | hx0
    · simp [hx0, ENNReal.zero_rpow_of_pos hα0]
    have hx_pos : 0 < (r x).toReal := ENNReal.toReal_pos hx0 hxtop
    set c : ℝ := v * (t * (r x).toReal / r_m.toReal) ^ α
    have hc_pos : 0 < c := by positivity
    have hcongr : ∫⁻ y in Ioi (0 : ℝ),
          (1 - (ENNReal.expNeg (s * (r x / ENNReal.ofReal y) ^ α) : ℝ≥0∞)) =
        ∫⁻ y in Ioi (0 : ℝ),
          (1 - (ENNReal.expNeg (ENNReal.ofReal (c * y ^ (-α))) : ℝ≥0∞)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      have hy0 : 0 < y := Set.mem_Ioi.mp hy
      congr 2
      have hrm_of : r_m = ENNReal.ofReal r_m.toReal := (ENNReal.ofReal_toReal hrmtop).symm
      have hrx_of : r x = ENNReal.ofReal (r x).toReal := (ENNReal.ofReal_toReal hxtop).symm
      have h1 : s * (r x / ENNReal.ofReal y) ^ α = ENNReal.ofReal (c * y ^ (-α)) := by
        simp only [s]
        rw [hrm_of, hrx_of, ← ENNReal.ofReal_div_of_pos hrm_pos, ← ENNReal.ofReal_div_of_pos hy0,
          ENNReal.ofReal_rpow_of_pos (div_pos ht hrm_pos),
          ENNReal.ofReal_rpow_of_pos (div_pos hx_pos hy0),
          ← ENNReal.ofReal_mul hv.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [c]
        rw [Real.div_rpow ht.le hrm_pos.le, Real.div_rpow hx_pos.le hy0.le,
          Real.div_rpow (mul_nonneg ht.le hx_pos.le) hrm_pos.le,
          Real.mul_rpow ht.le hx_pos.le, Real.rpow_neg hy0.le]
        ring
      rw [h1]
    rw [hcongr, lintegral_one_sub_expNeg_rpow hα hc_pos.le]
    have hc_rpow : c ^ (1 / α) = v ^ (1 / α) * (t * (r x).toReal / r_m.toReal) := by
      simp only [c]
      rw [Real.mul_rpow hv.le (by positivity), ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hα0.ne', Real.rpow_one]
    have hG_pos : 0 < Real.Gamma (1 - 1 / α) :=
      Real.Gamma_pos_of_pos (by rw [sub_pos, div_lt_one hα0]; exact hα)
    rw [hc_rpow]
    conv_rhs => rw [← ENNReal.ofReal_toReal hxtop, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [lintegral_congr_ae hinner, lintegral_const_mul _ hr, hr1, mul_one]

/-- **Exact PPR strict-minimizer integral identity**: for `α > 1`, measurable density `r` with
`∫ r dQ = 1`, index `k : ℕ`, and measurable `f : 𝓜 → ℝ≥0∞`, integrating `f (M k)` over
`exactPPRStrictMinAt α r k` equals `∫⁻ m, f m * (if 0 < r m < ∞ then ∫⁻ v, ∫⁻ t > 0, K_k)`. -/
theorem lintegral_exactPPR_strictMin_at {𝓜 : Type*} [MeasurableSpace 𝓜] (Q : Measure 𝓜)
    [IsProbabilityMeasure Q] {α : ℝ} (hα : 1 < α) {r : 𝓜 → ℝ≥0∞} (hr : Measurable r)
    (hr1 : ∫⁻ m, r m ∂Q = 1) (k : ℕ) {f : 𝓜 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in exactPPRStrictMinAt α r k, f (ω.1 k) ∂pprMeasure Q =
      ∫⁻ m, f m * (if 0 < r m ∧ r m ≠ ∞ then
        ∫⁻ v, (∫⁻ t in Ioi (0 : ℝ), pprPoissonKernel Q α r k m v t) ∂expMeasure 1
      else 0) ∂Q := by
  have : IsProbabilityMeasure (expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hα0 : 0 < α := by linarith
  let P_pref : ((Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) → Prop :=
    fun pre ↦ ∀ j : Fin k,
      pprScore α r (pre.1 (Fin.last k)) (∑ i : Fin (k + 1), pre.2.1 i) (pre.2.2 (Fin.last k)) <
        pprScore α r (pre.1 j.castSucc)
          (∑ i : Fin (k + 1) with i ≤ j.castSucc, pre.2.1 i) (pre.2.2 j.castSucc)
  let P_suf : ((Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) → PPRSpace 𝓜 → Prop :=
    fun pre suf ↦ ∀ i : ℕ,
      pprScore α r (pre.1 (Fin.last k)) (∑ l : Fin (k + 1), pre.2.1 l) (pre.2.2 (Fin.last k)) <
        pprScore α r (suf.1 i) ((∑ l : Fin (k + 1), pre.2.1 l) + pprArrivalTime suf.2.1 i)
          (suf.2.2 i)
  let S_F : Set (((Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) × PPRSpace 𝓜) :=
    {p | P_pref p.1 ∧ P_suf p.1 p.2}
  let F : ((Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) → PPRSpace 𝓜 → ℝ≥0∞ :=
    fun pre suf ↦ S_F.indicator (fun p ↦ f (p.1.1 (Fin.last k))) (pre, suf)
  have hscore_k : Measurable (fun p :
      ((Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) × PPRSpace 𝓜 ↦
      pprScore α r (p.1.1 (Fin.last k)) (∑ i : Fin (k + 1), p.1.2.1 i)
        (p.1.2.2 (Fin.last k))) := by
    have hm1 : Measurable (fun p :
        ((Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) × PPRSpace 𝓜 ↦
        p.1.1 (Fin.last k)) :=
      (measurable_pi_apply (Fin.last k)).comp (measurable_fst.comp measurable_fst)
    have hm2 : Measurable (fun p :
        ((Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) × PPRSpace 𝓜 ↦
        ∑ i : Fin (k + 1), p.1.2.1 i) :=
      Finset.measurable_sum _ fun i _ ↦
        (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
    have hm3 : Measurable (fun p :
        ((Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) × PPRSpace 𝓜 ↦
        p.1.2.2 (Fin.last k)) :=
      (measurable_pi_apply (Fin.last k)).comp
        (measurable_snd.comp (measurable_snd.comp measurable_fst))
    exact (measurable_pprScore (α := α) hr).comp (hm1.prodMk (hm2.prodMk hm3))
  have hset_F : MeasurableSet S_F := by
    have h1 : MeasurableSet {p :
        ((Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) × PPRSpace 𝓜 |
        P_pref p.1} := by
      have : {p : ((Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) × PPRSpace 𝓜 |
          P_pref p.1} = ⋂ j : Fin k, {p |
            pprScore α r (p.1.1 (Fin.last k)) (∑ i : Fin (k + 1), p.1.2.1 i)
              (p.1.2.2 (Fin.last k)) <
            pprScore α r (p.1.1 j.castSucc)
              (∑ i : Fin (k + 1) with i ≤ j.castSucc, p.1.2.1 i) (p.1.2.2 j.castSucc)} := by
        ext; simp [P_pref]
      rw [this]
      refine MeasurableSet.iInter fun j ↦ measurableSet_lt hscore_k ?_
      have hm1 : Measurable (fun p :
          ((Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) × PPRSpace 𝓜 ↦
          p.1.1 j.castSucc) :=
        (measurable_pi_apply j.castSucc).comp (measurable_fst.comp measurable_fst)
      have hm2 : Measurable (fun p :
          ((Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) × PPRSpace 𝓜 ↦
          ∑ i : Fin (k + 1) with i ≤ j.castSucc, p.1.2.1 i) :=
        Finset.measurable_sum _ fun i _ ↦
          (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp measurable_fst))
      have hm3 : Measurable (fun p :
          ((Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) × PPRSpace 𝓜 ↦
          p.1.2.2 j.castSucc) :=
        (measurable_pi_apply j.castSucc).comp
          (measurable_snd.comp (measurable_snd.comp measurable_fst))
      exact (measurable_pprScore (α := α) hr).comp (hm1.prodMk (hm2.prodMk hm3))
    have h2 : MeasurableSet {p :
        ((Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) × PPRSpace 𝓜 |
        P_suf p.1 p.2} := by
      have : {p : ((Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) × PPRSpace 𝓜 |
          P_suf p.1 p.2} = ⋂ i : ℕ, {p |
            pprScore α r (p.1.1 (Fin.last k)) (∑ l : Fin (k + 1), p.1.2.1 l)
              (p.1.2.2 (Fin.last k)) <
            pprScore α r (p.2.1 i)
              ((∑ l : Fin (k + 1), p.1.2.1 l) + pprArrivalTime p.2.2.1 i) (p.2.2.2 i)} := by
        ext; simp [P_suf]
      rw [this]
      refine MeasurableSet.iInter fun i ↦ measurableSet_lt hscore_k ?_
      have hm1 : Measurable (fun p :
          ((Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) × PPRSpace 𝓜 ↦
          p.2.1 i) :=
        (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
      have hm2 : Measurable (fun p :
          ((Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) × PPRSpace 𝓜 ↦
          (∑ l : Fin (k + 1), p.1.2.1 l) + pprArrivalTime p.2.2.1 i) :=
        (Finset.measurable_sum _ fun l _ ↦
            (measurable_pi_apply l).comp
              (measurable_fst.comp (measurable_snd.comp measurable_fst))).add
          ((measurable_pprArrivalTime i).comp
            (measurable_fst.comp (measurable_snd.comp measurable_snd)))
      have hm3 : Measurable (fun p :
          ((Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) × PPRSpace 𝓜 ↦
          p.2.2.2 i) :=
        (measurable_pi_apply i).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
      exact (measurable_pprScore (α := α) hr).comp (hm1.prodMk (hm2.prodMk hm3))
    exact h1.inter h2
  have hF_meas : Measurable (Function.uncurry F) :=
    (hf.comp ((measurable_pi_apply (Fin.last k)).comp
      (measurable_fst.comp measurable_fst))).indicator hset_F
  have hrew : ∫⁻ ω in exactPPRStrictMinAt α r k, f (ω.1 k) ∂pprMeasure Q =
      ∫⁻ ω, F (pprPrefix (k + 1) ω) (pprSuffix (k + 1) ω) ∂pprMeasure Q := by
    rw [← lintegral_indicator (measurableSet_exactPPRStrictMinAt α hr k)]
    refine lintegral_congr fun ω ↦ ?_
    have hTk : ∑ i : Fin (k + 1), ω.2.1 i.val = pprArrivalTime ω.2.1 k :=
      sum_univ_eq_pprArrivalTime ω.2.1 k
    have hTj (j : Fin k) :
        ∑ i : Fin (k + 1) with i ≤ j.castSucc, ω.2.1 i.val = pprArrivalTime ω.2.1 j.val :=
      sum_le_castSucc_eq_pprArrivalTime ω.2.1 j
    have hTsuf (i : ℕ) :
        pprArrivalTime ω.2.1 (k + 1 + i) =
          pprArrivalTime ω.2.1 k + pprArrivalTime (fun l ↦ ω.2.1 (k + 1 + l)) i :=
      pprArrivalTime_add_succ ω.2.1 k i
    have hiff : ω ∈ exactPPRStrictMinAt α r k ↔
        (pprPrefix (k + 1) ω, pprSuffix (k + 1) ω) ∈ S_F := by
      simp only [exactPPRStrictMinAt, S_F, Set.mem_ofPred_eq, P_pref, P_suf, pprPrefix, pprSuffix,
        Fin.val_last, Fin.val_castSucc, hTk, hTj]
      constructor
      · intro h
        refine ⟨fun j ↦ h j.val (Nat.ne_of_lt j.isLt), fun i ↦ ?_⟩
        rw [← hTsuf i]
        exact h (k + 1 + i) (by omega)
      · rintro ⟨h1, h2⟩ j hne
        by_cases hjk : j < k
        · exact h1 ⟨j, hjk⟩
        · have hgt : k + 1 ≤ j := by omega
          have hsub := h2 (j - (k + 1))
          rw [← hTsuf, Nat.add_sub_cancel' hgt] at hsub
          exact hsub
    by_cases hω : ω ∈ exactPPRStrictMinAt α r k
    · rw [Set.indicator_of_mem hω]
      change f (ω.1 k) = S_F.indicator (fun p ↦ f (p.1.1 (Fin.last k)))
        (pprPrefix (k + 1) ω, pprSuffix (k + 1) ω)
      rw [Set.indicator_of_mem (hiff.mp hω)]
      rfl
    · rw [Set.indicator_of_notMem hω]
      change 0 = S_F.indicator (fun p ↦ f (p.1.1 (Fin.last k)))
        (pprPrefix (k + 1) ω, pprSuffix (k + 1) ω)
      rw [Set.indicator_of_notMem (mt hiff.mpr hω)]
  rw [hrew, lintegral_pprMeasure_split Q (k + 1) hF_meas]
  let μM₁ := Measure.pi fun _ : Fin (k + 1) ↦ Q
  let μE₁ := Measure.pi fun _ : Fin (k + 1) ↦ expMeasure 1
  let μV₁ := Measure.pi fun _ : Fin (k + 1) ↦ expMeasure 1
  have hgood_E : ∀ᵐ E : Fin (k + 1) → ℝ ∂μE₁, ∀ i : Fin (k + 1), 0 < E i := by
    rw [ae_all_iff]
    intro i
    have hlaw : μE₁.map (fun E : Fin (k + 1) → ℝ ↦ E i) = expMeasure 1 :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin (k + 1) ↦ expMeasure 1) i).map_eq
    exact (ae_map_iff (measurable_pi_apply i).aemeasurable measurableSet_Ioi).mp
      (hlaw.symm ▸ TauCeti.Probability.ae_pos_expMeasure 1)
  have hgood_V : ∀ᵐ V : Fin (k + 1) → ℝ ∂μV₁, 0 < V (Fin.last k) := by
    have hlaw : μV₁.map (fun V : Fin (k + 1) → ℝ ↦ V (Fin.last k)) = expMeasure 1 :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin (k + 1) ↦ expMeasure 1)
        (Fin.last k)).map_eq
    exact (ae_map_iff (measurable_pi_apply (Fin.last k)).aemeasurable measurableSet_Ioi).mp
      (hlaw.symm ▸ TauCeti.Probability.ae_pos_expMeasure 1)
  have hgood_M : ∀ᵐ M : Fin (k + 1) → 𝓜 ∂μM₁, r (M (Fin.last k)) ≠ ∞ := by
    have hlaw : μM₁.map (fun M : Fin (k + 1) → 𝓜 ↦ M (Fin.last k)) = Q :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin (k + 1) ↦ Q) (Fin.last k)).map_eq
    have hr_fin : ∀ᵐ m ∂Q, r m ≠ ∞ :=
      (ae_lt_top hr (by rw [hr1]; exact ENNReal.one_ne_top)).mono fun _ hx ↦ hx.ne
    exact (ae_map_iff (measurable_pi_apply (Fin.last k)).aemeasurable
      (measurableSet_eq_fun hr measurable_const).compl).mp (hlaw.symm ▸ hr_fin)
  let tailVal : ((Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) → ℝ≥0∞ :=
    fun pre ↦
      let m := pre.1 (Fin.last k)
      let t := ∑ i : Fin (k + 1), pre.2.1 i
      let v := pre.2.2 (Fin.last k)
      let s := pprScore α r m t v
      if 0 < r m ∧ r m ≠ ∞ ∧ 0 < t ∧ 0 < v then
        Set.indicator {pre | P_pref pre} (fun pre ↦
          f (pre.1 (Fin.last k)) *
            (ENNReal.expNeg (∫⁻ y in Ioi t,
              ∫⁻ x, (1 - (ENNReal.expNeg
                (s * (r x / ENNReal.ofReal y) ^ α) : ℝ≥0∞)) ∂Q) : ℝ≥0∞)) pre
      else 0
  have hae_suf : ∀ᵐ pre ∂pprPrefixMeasure Q (k + 1),
      (∫⁻ suf, F pre suf ∂pprMeasure Q) = tailVal pre := by
    have hgood : ∀ᵐ pre ∂pprPrefixMeasure Q (k + 1),
        r (pre.1 (Fin.last k)) ≠ ∞ ∧ (∀ i : Fin (k + 1), 0 < pre.2.1 i) ∧
          0 < pre.2.2 (Fin.last k) := by
      unfold pprPrefixMeasure
      have h1 : ∀ᵐ pre ∂μM₁.prod (μE₁.prod μV₁), r (pre.1 (Fin.last k)) ≠ ∞ :=
        Measure.quasiMeasurePreserving_fst.ae hgood_M
      have h2 : ∀ᵐ pre ∂μM₁.prod (μE₁.prod μV₁), ∀ i : Fin (k + 1), 0 < pre.2.1 i :=
        Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_fst.ae hgood_E)
      have h3 : ∀ᵐ pre ∂μM₁.prod (μE₁.prod μV₁), 0 < pre.2.2 (Fin.last k) :=
        Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae hgood_V)
      filter_upwards [h1, h2, h3] with pre h1 h2 h3 using ⟨h1, h2, h3⟩
    filter_upwards [hgood] with pre ⟨hrmtop, hEpos, hvpos⟩
    set m := pre.1 (Fin.last k)
    set t := ∑ i : Fin (k + 1), pre.2.1 i
    set v := pre.2.2 (Fin.last k)
    set s := pprScore α r m t v
    have htpos : 0 < t := Finset.sum_pos (fun i _ ↦ hEpos i) Finset.univ_nonempty
    rcases eq_or_ne (r m) 0 with hrm0 | hrm0
    · have hcond : ¬ (0 < r m ∧ r m ≠ ∞ ∧ 0 < t ∧ 0 < v) := by simp [hrm0]
      have hs_top : s = ∞ := pprScore_eq_top_of_zero hα0 hrm0 htpos hvpos
      have hF0 : ∀ suf : PPRSpace 𝓜, F pre suf = 0 := by
        intro suf
        refine Set.indicator_of_notMem ?_ _
        rintro ⟨_, hsuf⟩
        have hlt := hsuf 0
        change s < _ at hlt
        rw [hs_top] at hlt
        exact not_top_lt hlt
      simp_rw [hF0]
      rw [lintegral_zero]
      change 0 = if 0 < r m ∧ r m ≠ ∞ ∧ 0 < t ∧ 0 < v then _ else 0
      rw [ite_eq_right hcond]
    · have hrm_pos : 0 < r m := pos_iff_ne_zero.mpr hrm0
      have hcond : 0 < r m ∧ r m ≠ ∞ ∧ 0 < t ∧ 0 < v := ⟨hrm_pos, hrmtop, htpos, hvpos⟩
      change ∫⁻ suf, F pre suf ∂pprMeasure Q = if 0 < r m ∧ r m ≠ ∞ ∧ 0 < t ∧ 0 < v then _ else 0
      rw [ite_eq_left hcond]
      by_cases hpref : P_pref pre
      · rw [Set.indicator_of_mem (show pre ∈ {pre | P_pref pre} from hpref)]
        have hs0 : s ≠ 0 := pprScore_ne_zero hrm0 hrmtop htpos hvpos
        have hstop : s ≠ ∞ := pprScore_ne_top hα0.le hrm0
        have hF_ind (suf : PPRSpace 𝓜) :
            F pre suf = Set.indicator {suf | P_suf pre suf} (fun _ ↦ f m) suf := by
          by_cases hsuf : P_suf pre suf
          · change S_F.indicator (fun p ↦ f (p.1.1 (Fin.last k))) (pre, suf) = _
            rw [Set.indicator_of_mem (show (pre, suf) ∈ S_F from ⟨hpref, hsuf⟩),
              Set.indicator_of_mem (show suf ∈ {suf | P_suf pre suf} from hsuf)]
          · change S_F.indicator (fun p ↦ f (p.1.1 (Fin.last k))) (pre, suf) = _
            rw [Set.indicator_of_notMem (show (pre, suf) ∉ S_F from fun h ↦ hsuf h.2),
              Set.indicator_of_notMem (show suf ∉ {suf | P_suf pre suf} from hsuf)]
        simp_rw [hF_ind]
        have hsuf_eq : {suf : PPRSpace 𝓜 | P_suf pre suf} = Prod.mk pre ⁻¹' S_F := by
          ext suf; simp [S_F, hpref]
        have hsuf_meas : MeasurableSet {suf : PPRSpace 𝓜 | P_suf pre suf} := by
          rw [hsuf_eq]
          exact hset_F.preimage measurable_prodMk_left
        rw [lintegral_indicator hsuf_meas, setLIntegral_const,
          ppr_tail_void_prob Q hα htpos.le hr hs0 hstop]
      · rw [Set.indicator_of_notMem (show pre ∉ {pre | P_pref pre} from hpref)]
        have hF0 : ∀ suf : PPRSpace 𝓜, F pre suf = 0 := fun suf ↦
          Set.indicator_of_notMem (show (pre, suf) ∉ S_F from fun h ↦ hpref h.1) _
        simp_rw [hF0]
        simp
  rw [lintegral_congr_ae hae_suf]
  have hmpM := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) ↦ Q) (Fin.last k)
  have hmpV := MeasureTheory.measurePreserving_piFinSuccAbove
    (fun _ : Fin (k + 1) ↦ expMeasure 1) (Fin.last k)
  let q_fun : ℝ≥0∞ → ℝ → ℝ≥0∞ := fun s u ↦
    ∫⁻ x, (ENNReal.expNeg (s * (r x / ENNReal.ofReal u) ^ α) : ℝ≥0∞) ∂Q
  have hq_meas : Measurable (Function.uncurry q_fun) := by
    have hm : Measurable (fun p : (ℝ≥0∞ × ℝ) × 𝓜 ↦
        (ENNReal.expNeg (p.1.1 * (r p.2 / ENNReal.ofReal p.1.2) ^ α) : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
        ((measurable_fst.comp measurable_fst).mul
          (((hr.comp measurable_snd).div
            (ENNReal.measurable_ofReal.comp (measurable_snd.comp measurable_fst))).pow_const α)))
    exact hm.lintegral_prod_right'
  have hq_le1 (s : ℝ≥0∞) (u : ℝ) : q_fun s u ≤ 1 := by
    calc
      q_fun s u ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂Q :=
        lintegral_mono fun x ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
      _ = 1 := by simp
  have htail_meas : Measurable tailVal := by
    have hm_t : Measurable (fun pre : (Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) ↦
        ∑ i : Fin (k + 1), pre.2.1 i) :=
      Finset.measurable_sum _ fun i _ ↦
        (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
    have hm_m : Measurable (fun pre : (Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) ↦
        pre.1 (Fin.last k)) := (measurable_pi_apply (Fin.last k)).comp measurable_fst
    have hm_v : Measurable (fun pre : (Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) ↦
        pre.2.2 (Fin.last k)) :=
      (measurable_pi_apply (Fin.last k)).comp (measurable_snd.comp measurable_snd)
    have hm_s : Measurable (fun pre : (Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) ↦
        pprScore α r (pre.1 (Fin.last k)) (∑ i : Fin (k + 1), pre.2.1 i)
          (pre.2.2 (Fin.last k))) :=
      (measurable_pprScore (α := α) hr).comp (hm_m.prodMk (hm_t.prodMk hm_v))
    have hm_cond : MeasurableSet
        {pre : (Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) |
          0 < r (pre.1 (Fin.last k)) ∧ r (pre.1 (Fin.last k)) ≠ ∞ ∧
            0 < ∑ i : Fin (k + 1), pre.2.1 i ∧ 0 < pre.2.2 (Fin.last k)} := by
      have h1 : MeasurableSet {pre : (Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) |
          0 < r (pre.1 (Fin.last k))} := measurableSet_lt measurable_const (hr.comp hm_m)
      have h2 : MeasurableSet {pre : (Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) |
          r (pre.1 (Fin.last k)) ≠ ∞} :=
        (measurableSet_eq_fun (hr.comp hm_m) measurable_const).compl
      have h3 : MeasurableSet {pre : (Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) |
          0 < ∑ i : Fin (k + 1), pre.2.1 i} := measurableSet_lt measurable_const hm_t
      have h4 : MeasurableSet {pre : (Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) |
          0 < pre.2.2 (Fin.last k)} := measurableSet_lt measurable_const hm_v
      exact h1.inter (h2.inter (h3.inter h4))
    have hm_pref : MeasurableSet {pre | P_pref pre} := by
      have : {pre | P_pref pre} = ⋂ j : Fin k, {pre |
          pprScore α r (pre.1 (Fin.last k)) (∑ i : Fin (k + 1), pre.2.1 i) (pre.2.2 (Fin.last k)) <
            pprScore α r (pre.1 j.castSucc)
              (∑ i : Fin (k + 1) with i ≤ j.castSucc, pre.2.1 i) (pre.2.2 j.castSucc)} := by
        ext; simp [P_pref]
      rw [this]
      refine MeasurableSet.iInter fun j ↦ measurableSet_lt hm_s ?_
      have hm_tj : Measurable
          (fun pre : (Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) ↦
            ∑ i : Fin (k + 1) with i ≤ j.castSucc, pre.2.1 i) :=
        Finset.measurable_sum _ fun i _ ↦
          (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)
      exact (measurable_pprScore (α := α) hr).comp
        (((measurable_pi_apply j.castSucc).comp measurable_fst).prodMk
          (hm_tj.prodMk
            ((measurable_pi_apply j.castSucc).comp (measurable_snd.comp measurable_snd))))
    have hm_psi : Measurable (fun pre : (Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) ↦
        ∫⁻ y in Ioi (∑ i : Fin (k + 1), pre.2.1 i),
          ∫⁻ x, (1 - (ENNReal.expNeg (pprScore α r (pre.1 (Fin.last k))
            (∑ i : Fin (k + 1), pre.2.1 i) (pre.2.2 (Fin.last k)) *
              (r x / ENNReal.ofReal y) ^ α) : ℝ≥0∞)) ∂Q) := by
      have h1 : Measurable (fun p :
          ((Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) × ℝ ↦
          Set.indicator {p | (∑ i : Fin (k + 1), p.1.2.1 i) < p.2}
            (fun p ↦ (1 : ℝ≥0∞) - q_fun (pprScore α r (p.1.1 (Fin.last k))
              (∑ i : Fin (k + 1), p.1.2.1 i) (p.1.2.2 (Fin.last k))) p.2) p) := by
        refine Measurable.indicator ?_ (measurableSet_lt (hm_t.comp measurable_fst) measurable_snd)
        exact measurable_const.sub (hq_meas.comp ((hm_s.comp measurable_fst).prodMk measurable_snd))
      have hrew_psi : (fun pre : (Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ) ↦
          ∫⁻ y in Ioi (∑ i : Fin (k + 1), pre.2.1 i),
            ∫⁻ x, (1 - (ENNReal.expNeg (pprScore α r (pre.1 (Fin.last k))
              (∑ i : Fin (k + 1), pre.2.1 i) (pre.2.2 (Fin.last k)) *
                (r x / ENNReal.ofReal y) ^ α) : ℝ≥0∞)) ∂Q) =
          fun pre ↦ ∫⁻ y : ℝ,
            Set.indicator {p : ((Fin (k + 1) → 𝓜) × (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ)) × ℝ |
                (∑ i : Fin (k + 1), p.1.2.1 i) < p.2}
              (fun p ↦ (1 : ℝ≥0∞) - q_fun (pprScore α r (p.1.1 (Fin.last k))
                (∑ i : Fin (k + 1), p.1.2.1 i) (p.1.2.2 (Fin.last k))) p.2) (pre, y) := by
        funext pre
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : ∑ i : Fin (k + 1), pre.2.1 i < y
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hy), Set.indicator_of_mem hy, lintegral_sub]
          · simp [q_fun]
          · exact measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
              (measurable_const.mul ((hr.div measurable_const).pow_const α)))
          · exact ((hq_le1 _ _).trans_lt ENNReal.one_lt_top).ne
          · exact ae_of_all _ fun x ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
        · rw [Set.indicator_of_notMem (show y ∉ Ioi _ from hy), Set.indicator_of_notMem hy]
      rw [hrew_psi]
      exact h1.lintegral_prod_right'
    exact Measurable.ite hm_cond
      (((hf.comp hm_m).mul
        (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hm_psi))).indicator
        hm_pref)
      measurable_const
  unfold pprPrefixMeasure
  rw [lintegral_prod _ htail_meas.aemeasurable, ← hmpM.symm.lintegral_comp
    (htail_meas.lintegral_prod_right'), lintegral_prod]
  swap
  · exact ((htail_meas.lintegral_prod_right').comp
      (MeasurableEquiv.piFinSuccAbove _ _).symm.measurable).aemeasurable
  refine lintegral_congr fun m ↦ ?_
  by_cases hrm : 0 < r m ∧ r m ≠ ∞
  · rw [ite_eq_left hrm]
    have hinner_M' (M' : Fin k → 𝓜) :
        ∫⁻ ev : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ),
            tailVal ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ 𝓜) (Fin.last k)).symm
              (m, M'), ev) ∂μE₁.prod μV₁ =
          ∫⁻ v : ℝ, ∫⁻ E : Fin (k + 1) → ℝ, ∫⁻ V' : Fin k → ℝ,
            tailVal ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ 𝓜) (Fin.last k)).symm
              (m, M'), E, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ)
                (Fin.last k)).symm (v, V')) ∂(Measure.pi fun _ : Fin k ↦ expMeasure 1)
              ∂μE₁ ∂expMeasure 1 := by
      have hm_ev := measurable_prod_snd htail_meas
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ 𝓜) (Fin.last k)).symm (m, M'))
      rw [lintegral_prod _ hm_ev.aemeasurable]
      have hV_step (E : Fin (k + 1) → ℝ) :
          ∫⁻ V : Fin (k + 1) → ℝ,
              tailVal ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ 𝓜) (Fin.last k)).symm
                (m, M'), E, V) ∂μV₁ =
            ∫⁻ v : ℝ, ∫⁻ V' : Fin k → ℝ,
              tailVal ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ 𝓜) (Fin.last k)).symm
                (m, M'), E, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ)
                  (Fin.last k)).symm (v, V')) ∂(Measure.pi fun _ : Fin k ↦ expMeasure 1)
                ∂expMeasure 1 := by
        have hmV := measurable_prod_snd hm_ev E
        rw [← hmpV.symm.lintegral_comp hmV, lintegral_prod]
        exact (hmV.comp (MeasurableEquiv.piFinSuccAbove _ _).symm.measurable).aemeasurable
      simp_rw [hV_step]
      have hm' : Measurable (fun q : ((Fin (k + 1) → ℝ) × ℝ) × (Fin k → ℝ) ↦
          tailVal ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ 𝓜) (Fin.last k)).symm
            (m, M'), q.1.1, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ)
              (Fin.last k)).symm (q.1.2, q.2))) :=
        htail_meas.comp (measurable_const.prodMk
          ((measurable_fst.comp measurable_fst).prodMk
            ((MeasurableEquiv.piFinSuccAbove _ _).symm.measurable.comp
              ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
      exact lintegral_lintegral_swap hm'.lintegral_prod_right'.aemeasurable
    change ∫⁻ M' : Fin k → 𝓜, ∫⁻ ev : (Fin (k + 1) → ℝ) × (Fin (k + 1) → ℝ),
      tailVal ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ 𝓜) (Fin.last k)).symm
        (m, M'), ev) ∂μE₁.prod μV₁ ∂(Measure.pi fun _ : Fin k ↦ Q) = _
    simp_rw [hinner_M']
    have hm_M'v' : Measurable (fun q : ((Fin k → 𝓜) × ℝ) × ((Fin (k + 1) → ℝ) × (Fin k → ℝ)) ↦
        tailVal ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ 𝓜) (Fin.last k)).symm
          (m, q.1.1), q.2.1, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ)
            (Fin.last k)).symm (q.1.2, q.2.2))) :=
      htail_meas.comp
        (((MeasurableEquiv.piFinSuccAbove _ _).symm.measurable.comp
            (measurable_const.prodMk (measurable_fst.comp measurable_fst))).prodMk
          ((measurable_fst.comp measurable_snd).prodMk
            ((MeasurableEquiv.piFinSuccAbove _ _).symm.measurable.comp
              ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)))))
    have hm_M'v : Measurable (fun p : (Fin k → 𝓜) × ℝ ↦
        ∫⁻ E : Fin (k + 1) → ℝ, ∫⁻ V' : Fin k → ℝ,
          tailVal ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ 𝓜) (Fin.last k)).symm
            (m, p.1), E, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ)
              (Fin.last k)).symm (p.2, V')) ∂(Measure.pi fun _ : Fin k ↦ expMeasure 1) ∂μE₁) := by
      have hrew : (fun p : (Fin k → 𝓜) × ℝ ↦
          ∫⁻ E : Fin (k + 1) → ℝ, ∫⁻ V' : Fin k → ℝ,
            tailVal ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ 𝓜) (Fin.last k)).symm
              (m, p.1), E, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ)
                (Fin.last k)).symm (p.2, V')) ∂(Measure.pi fun _ : Fin k ↦ expMeasure 1) ∂μE₁) =
          fun p ↦ ∫⁻ q : (Fin (k + 1) → ℝ) × (Fin k → ℝ),
            tailVal ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ 𝓜) (Fin.last k)).symm
              (m, p.1), q.1, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ)
                (Fin.last k)).symm (p.2, q.2))
            ∂μE₁.prod (Measure.pi fun _ : Fin k ↦ expMeasure 1) :=
        funext fun p ↦ (lintegral_prod _ (measurable_prod_snd hm_M'v' p).aemeasurable).symm
      rw [hrew]
      exact hm_M'v'.lintegral_prod_right'
    rw [lintegral_lintegral_swap hm_M'v.aemeasurable]
    have hm_ker_m : Measurable (fun vt : ℝ × ℝ ↦ pprPoissonKernel Q α r k m vt.1 vt.2) :=
      measurable_prod_snd (measurable_pprPoissonKernel Q α hr k) m
    have hm_ker_v : Measurable (fun v : ℝ ↦
        ∫⁻ t in Ioi (0 : ℝ), pprPoissonKernel Q α r k m v t) :=
      Measurable.lintegral_prod_right' hm_ker_m
    rw [← lintegral_const_mul _ hm_ker_v]
    refine lintegral_congr_ae ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with v hv
    have hm_M'E' : Measurable (fun q : ((Fin k → 𝓜) × (Fin (k + 1) → ℝ)) × (Fin k → ℝ) ↦
        tailVal ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ 𝓜) (Fin.last k)).symm
          (m, q.1.1), q.1.2, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ)
            (Fin.last k)).symm (v, q.2))) :=
      htail_meas.comp
        (((MeasurableEquiv.piFinSuccAbove _ _).symm.measurable.comp
            (measurable_const.prodMk (measurable_fst.comp measurable_fst))).prodMk
          ((measurable_snd.comp measurable_fst).prodMk
            ((MeasurableEquiv.piFinSuccAbove _ _).symm.measurable.comp
              (measurable_const.prodMk measurable_snd))))
    rw [lintegral_lintegral_swap hm_M'E'.lintegral_prod_right'.aemeasurable]
    let ψ : ℝ → ℝ → ℝ≥0∞ := fun u t ↦ q_fun (pprScore α r m t v) u
    let η : ℝ → ℝ≥0∞ := fun t ↦
      f m * (ENNReal.expNeg (∫⁻ y in Ioi t,
        ∫⁻ x, (1 - (ENNReal.expNeg (pprScore α r m t v *
          (r x / ENNReal.ofReal y) ^ α) : ℝ≥0∞)) ∂Q) : ℝ≥0∞)
    have hE_eval : ∀ᵐ E : Fin (k + 1) → ℝ ∂μE₁,
        (∫⁻ M' : Fin k → 𝓜, ∫⁻ V' : Fin k → ℝ,
          tailVal ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ 𝓜) (Fin.last k)).symm
            (m, M'), E, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ)
              (Fin.last k)).symm (v, V'))
          ∂(Measure.pi fun _ : Fin k ↦ expMeasure 1) ∂(Measure.pi fun _ : Fin k ↦ Q)) =
        (∏ j : Fin k, ψ (∑ i : Fin (k + 1) with i ≤ j.castSucc, E i)
          (∑ i : Fin (k + 1), E i)) * η (∑ i : Fin (k + 1), E i) := by
      filter_upwards [hgood_E] with E hEpos
      set t := ∑ i : Fin (k + 1), E i
      have htpos : 0 < t := Finset.sum_pos (fun i _ ↦ hEpos i) Finset.univ_nonempty
      set s := pprScore α r m t v
      have hs0 : s ≠ 0 := pprScore_ne_zero hrm.1.ne' hrm.2 htpos hv
      have hstop : s ≠ ∞ := pprScore_ne_top hα0.le hrm.1.ne'
      have hcond : 0 < r m ∧ r m ≠ ∞ ∧ 0 < t ∧ 0 < v := ⟨hrm.1, hrm.2, htpos, hv⟩
      have hV_int (M' : Fin k → 𝓜) :
          ∫⁻ V' : Fin k → ℝ,
              tailVal ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ 𝓜) (Fin.last k)).symm
                (m, M'), E, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ)
                  (Fin.last k)).symm (v, V'))
              ∂(Measure.pi fun _ : Fin k ↦ expMeasure 1) =
            (∏ j : Fin k, (ENNReal.expNeg (s * (r (M' j) /
              ENNReal.ofReal (∑ i : Fin (k + 1) with i ≤ j.castSucc, E i)) ^ α) : ℝ≥0∞)) *
              η t := by
        have hrewV (V' : Fin k → ℝ) :
            tailVal ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ 𝓜) (Fin.last k)).symm
              (m, M'), E, (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ)
                (Fin.last k)).symm (v, V')) =
            (Set.univ.pi fun j : Fin k ↦
                {w : ℝ | s < pprScore α r (M' j)
                  (∑ i : Fin (k + 1) with i ≤ j.castSucc, E i) w}).indicator
              (fun _ ↦ η t) V' := by
          have hm_last : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ 𝓜)
              (Fin.last k)).symm (m, M') (Fin.last k) = m := by simp
          have hv_last : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ)
              (Fin.last k)).symm (v, V') (Fin.last k) = v := by simp
          have hmem : P_pref ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ 𝓜)
              (Fin.last k)).symm (m, M'), E,
              (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).symm
                (v, V')) ↔
              V' ∈ Set.univ.pi fun j : Fin k ↦
                {w : ℝ | s < pprScore α r (M' j)
                  (∑ i : Fin (k + 1) with i ≤ j.castSucc, E i) w} := by
            simp [P_pref, s, t]
          dsimp only [tailVal]
          simp only [hm_last, hv_last,
            ite_eq_left (show 0 < r m ∧ r m ≠ ∞ ∧ 0 < ∑ i, E i ∧ 0 < v from hcond)]
          by_cases hV' : V' ∈ Set.univ.pi fun j : Fin k ↦
              {w : ℝ | s < pprScore α r (M' j)
                (∑ i : Fin (k + 1) with i ≤ j.castSucc, E i) w}
          · rw [Set.indicator_of_mem (show _ ∈ {pre | P_pref pre} from hmem.mpr hV'),
              Set.indicator_of_mem hV']
            simp only [hm_last, η, t]
          · rw [Set.indicator_of_notMem (show _ ∉ {pre | P_pref pre} from mt hmem.mp hV'),
              Set.indicator_of_notMem hV']
        simp_rw [hrewV]
        have hpi_meas : MeasurableSet (Set.univ.pi fun j : Fin k ↦
            {w : ℝ | s < pprScore α r (M' j)
              (∑ i : Fin (k + 1) with i ≤ j.castSucc, E i) w}) :=
          MeasurableSet.univ_pi fun j ↦ measurableSet_lt measurable_const
            ((measurable_pprScore (α := α) hr).comp
              (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
        rw [lintegral_indicator hpi_meas, setLIntegral_const, Measure.pi_pi, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hTj_pos : 0 < ∑ i : Fin (k + 1) with i ≤ j.castSucc, E i :=
          Finset.sum_pos (fun i _ ↦ hEpos i)
            ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
        exact expMeasure_gt_pprScore hα0 hTj_pos hs0 hstop (r (M' j))
      simp_rw [hV_int]
      have hm_prod : Measurable (fun M' : Fin k → 𝓜 ↦
          ∏ j : Fin k, (ENNReal.expNeg (s * (r (M' j) /
            ENNReal.ofReal (∑ i : Fin (k + 1) with i ≤ j.castSucc, E i)) ^ α) : ℝ≥0∞)) :=
        Finset.measurable_prod _ fun j _ ↦
          measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
            (measurable_const.mul (((hr.comp (measurable_pi_apply j)).div
              measurable_const).pow_const α)))
      rw [lintegral_mul_const _ hm_prod,
        lintegral_pi_prod_fn Q k
          (fun j x ↦ (ENNReal.expNeg (s * (r x /
            ENNReal.ofReal (∑ i : Fin (k + 1) with i ≤ j.castSucc, E i)) ^ α) : ℝ≥0∞))
          (fun j ↦ measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
            (measurable_const.mul ((hr.div measurable_const).pow_const α))))]
    rw [lintegral_congr_ae hE_eval]
    have hψ_meas : Measurable (Function.uncurry ψ) :=
      hq_meas.comp (((measurable_pprScore (α := α) hr).comp
        (measurable_const.prodMk (measurable_snd.prodMk measurable_const))).prodMk measurable_fst)
    have hη_meas : Measurable η := by
      have hm_psi : Measurable (fun t : ℝ ↦
          ∫⁻ y in Ioi t, ∫⁻ x, (1 - (ENNReal.expNeg (pprScore α r m t v *
            (r x / ENNReal.ofReal y) ^ α) : ℝ≥0∞)) ∂Q) := by
        have h1 : Measurable (fun p : ℝ × ℝ ↦
            Set.indicator {p : ℝ × ℝ | p.1 < p.2}
              (fun p ↦ (1 : ℝ≥0∞) - q_fun (pprScore α r m p.1 v) p.2) p) :=
          (measurable_const.sub (hq_meas.comp (((measurable_pprScore (α := α) hr).comp
            (measurable_const.prodMk (measurable_fst.prodMk measurable_const))).prodMk
            measurable_snd))).indicator (measurableSet_lt measurable_fst measurable_snd)
        have hrew : (fun t : ℝ ↦
            ∫⁻ y in Ioi t, ∫⁻ x, (1 - (ENNReal.expNeg (pprScore α r m t v *
              (r x / ENNReal.ofReal y) ^ α) : ℝ≥0∞)) ∂Q) =
            fun t ↦ ∫⁻ y : ℝ, Set.indicator {p : ℝ × ℝ | p.1 < p.2}
              (fun p ↦ (1 : ℝ≥0∞) - q_fun (pprScore α r m p.1 v) p.2) (t, y) := by
          funext t
          rw [← lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr fun y ↦ ?_
          by_cases hy : t < y
          · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hy), Set.indicator_of_mem hy, lintegral_sub]
            · simp [q_fun]
            · exact measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
                (measurable_const.mul ((hr.div measurable_const).pow_const α)))
            · exact ((hq_le1 _ _).trans_lt ENNReal.one_lt_top).ne
            · exact ae_of_all _ fun x ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
          · rw [Set.indicator_of_notMem (show y ∉ Ioi t from hy), Set.indicator_of_notMem hy]
        rw [hrew]
        exact h1.lintegral_prod_right'
      exact measurable_const.mul
        (measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hm_psi))
    rw [lintegral_ordered_exp_prod k hψ_meas hη_meas,
      ← lintegral_const_mul _ (measurable_prod_snd hm_ker_m v)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    set s := pprScore α r m t v
    set Φ := pprPoissonPhi Q α r m v t
    set Ψ := ∫⁻ y in Ioi t,
      ∫⁻ x, (1 - (ENNReal.expNeg (s * (r x / ENNReal.ofReal y) ^ α) : ℝ≥0∞)) ∂Q
    set I_all := ∫⁻ y in Ioi (0 : ℝ),
      ∫⁻ x, (1 - (ENNReal.expNeg (s * (r x / ENNReal.ofReal y) ^ α) : ℝ≥0∞)) ∂Q
    have hI_all : I_all =
        ENNReal.ofReal (Real.Gamma (1 - 1 / α) * v ^ (1 / α) * t / (r m).toReal) :=
      lintegral_total_ppr_intensity Q hα ht0 hv hr hr1 hrm.1 hrm.2
    have hsub_q (y : ℝ) :
        ∫⁻ x, (1 - (ENNReal.expNeg (s * (r x / ENNReal.ofReal y) ^ α) : ℝ≥0∞)) ∂Q =
          1 - q_fun s y := by
      rw [lintegral_sub]
      · simp [q_fun]
      · exact measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp
          (measurable_const.mul ((hr.div measurable_const).pow_const α)))
      · exact ((hq_le1 s y).trans_lt ENNReal.one_lt_top).ne
      · exact ae_of_all _ fun x ↦ ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
    have hsplit_I : I_all = (∫⁻ u in Ioo (0 : ℝ) t, (1 - q_fun s u)) + Ψ := by
      have hunion : Ioi (0 : ℝ) =ᵐ[volume] (Ioo (0 : ℝ) t ∪ Ioi t) := by
        rw [MeasureTheory.ae_eq_set]
        have h1 : Ioi (0 : ℝ) \ (Ioo (0 : ℝ) t ∪ Ioi t) = {t} := by
          ext y
          simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
          constructor
          · rintro ⟨hy0, hnot⟩; push Not at hnot; exact le_antisymm hnot.2 (hnot.1 hy0)
          · rintro rfl; exact ⟨ht0, fun h ↦ h.elim (fun h1 ↦ lt_irrefl _ h1.2) (lt_irrefl _)⟩
        have h2 : (Ioo (0 : ℝ) t ∪ Ioi t) \ Ioi (0 : ℝ) = ∅ := by
          ext y
          simp only [Set.mem_sdiff, Set.mem_union, Set.mem_Ioo, Set.mem_Ioi,
            Set.mem_empty_iff_false, iff_false, not_and, not_not]
          rintro (h | h)
          · exact h.1
          · exact lt_trans ht0 h
        rw [h1, h2, Real.volume_singleton, measure_empty]
        exact ⟨rfl, rfl⟩
      have hdisj : Disjoint (Ioo (0 : ℝ) t) (Ioi t) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1.2 h2
      rw [show I_all = ∫⁻ y in Ioi (0 : ℝ), (1 - q_fun s y) from
          setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ hsub_q y,
        setLIntegral_congr hunion, lintegral_union measurableSet_Ioi hdisj]
      congr 1
      exact (setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦ hsub_q y).symm
    have hΦ_add : Φ + ∫⁻ u in Ioo (0 : ℝ) t, (1 - q_fun s u) = ENNReal.ofReal t := by
      have hq_u : Measurable (q_fun s) := hq_meas.comp (measurable_const.prodMk measurable_id)
      change (∫⁻ u in Ioo (0 : ℝ) t, q_fun s u) + _ = _
      rw [← lintegral_add_left hq_u]
      have h1 : ∫⁻ u in Ioo (0 : ℝ) t, (q_fun s u + (1 - q_fun s u)) =
          ∫⁻ _ in Ioo (0 : ℝ) t, (1 : ℝ≥0∞) :=
        setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ add_tsub_cancel_of_le (hq_le1 s u)
      rw [h1, setLIntegral_one, Real.volume_Ioo, sub_zero]
    have hexp_eq :
        (ENNReal.expNeg Ψ : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-t)) =
          (ENNReal.expNeg Φ : ℝ≥0∞) * (ENNReal.expNeg I_all : ℝ≥0∞) := by
      rw [← expNeg_ofReal ht0.le, ← ENNReal.coe_mul, ← ENNReal.expNeg_add,
        ← ENNReal.coe_mul, ← ENNReal.expNeg_add]
      congr 2
      rw [hsplit_I, ← add_assoc, hΦ_add, add_comm]
    simp only [η, ψ, pprPoissonKernel]
    calc
      (Φ ^ k / (Nat.factorial k : ℝ≥0∞)) * (f m * (ENNReal.expNeg Ψ : ℝ≥0∞)) *
          ENNReal.ofReal (Real.exp (-t))
        = f m * ((Φ ^ k / (Nat.factorial k : ℝ≥0∞)) *
            ((ENNReal.expNeg Ψ : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-t)))) := by ring
      _ = f m * ((Φ ^ k / (Nat.factorial k : ℝ≥0∞)) *
            ((ENNReal.expNeg Φ : ℝ≥0∞) * (ENNReal.expNeg I_all : ℝ≥0∞))) := by rw [hexp_eq]
      _ = f m * ((Φ ^ k / (Nat.factorial k : ℝ≥0∞)) * (ENNReal.expNeg Φ : ℝ≥0∞) *
            (ENNReal.expNeg (ENNReal.ofReal
              (Real.Gamma (1 - 1 / α) * v ^ (1 / α) * t / (r m).toReal)) : ℝ≥0∞)) := by
          rw [hI_all, ← mul_assoc (Φ ^ k / _)]
  · rw [ite_eq_right hrm, mul_zero]
    refine (lintegral_eq_zero_iff ?_).mpr (ae_of_all _ fun M' ↦ ?_)
    · exact (htail_meas.lintegral_prod_right').comp
        ((MeasurableEquiv.piFinSuccAbove _ _).symm.measurable.comp
          (measurable_const.prodMk measurable_id))
    refine (lintegral_eq_zero_iff (measurable_prod_snd htail_meas _)).mpr
      (ae_of_all _ fun ev ↦ ?_)
    change tailVal ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ 𝓜) (Fin.last k)).symm
      (m, M'), ev) = 0
    have hm_last : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ 𝓜) (Fin.last k)).symm
      (m, M') (Fin.last k) = m := by simp
    dsimp only [tailVal]
    have hnot : ¬ (0 < r m ∧ r m ≠ ∞ ∧ 0 < ∑ i : Fin (k + 1), ev.1 i ∧ 0 < ev.2 (Fin.last k)) :=
      fun h ↦ hrm ⟨h.1, h.2.1⟩
    simp only [hm_last, ite_eq_right hnot]

/-- Summing `lintegral_exactPPR_strictMin_at` over all `k : ℕ` yields `∫⁻ m, f m * r m ∂Q`. -/
theorem lintegral_exactPPR_strictMin_sum {𝓜 : Type*} [MeasurableSpace 𝓜] (Q : Measure 𝓜)
    [IsProbabilityMeasure Q] {α : ℝ} (hα : 1 < α) {r : 𝓜 → ℝ≥0∞} (hr : Measurable r)
    (hr1 : ∫⁻ m, r m ∂Q = 1) {f : 𝓜 → ℝ≥0∞} (hf : Measurable f) :
    ∑' k : ℕ, (∫⁻ ω in exactPPRStrictMinAt α r k, f (ω.1 k) ∂pprMeasure Q) =
      ∫⁻ m, f m * r m ∂Q := by
  have hα0 : 0 < α := by linarith
  have h1α_pos : 0 < 1 - 1 / α := by rw [sub_pos, div_lt_one hα0]; exact hα
  have hG_pos : 0 < Real.Gamma (1 - 1 / α) := Real.Gamma_pos_of_pos h1α_pos
  have : IsProbabilityMeasure (expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  simp_rw [lintegral_exactPPR_strictMin_at Q hα hr hr1 _ hf]
  let g : ℕ → 𝓜 → ℝ≥0∞ := fun k m ↦
    f m * (if 0 < r m ∧ r m ≠ ∞ then
      ∫⁻ v, (∫⁻ t in Ioi (0 : ℝ), pprPoissonKernel Q α r k m v t) ∂expMeasure 1
    else 0)
  have hg_meas (k : ℕ) : Measurable (g k) :=
    hf.mul (Measurable.ite
      ((measurableSet_lt measurable_const hr).inter
        (measurableSet_eq_fun hr measurable_const).compl)
      (measurable_lintegral_pprPoissonKernel Q α hr k) measurable_const)
  rw [← lintegral_tsum (fun k ↦ (hg_meas k).aemeasurable)]
  have hr_fin : ∀ᵐ m ∂Q, r m ≠ ∞ :=
    (ae_lt_top hr (by rw [hr1]; exact ENNReal.one_ne_top)).mono fun _ hx ↦ hx.ne
  refine lintegral_congr_ae ?_
  filter_upwards [hr_fin] with m hrmtop
  rcases eq_or_ne (r m) 0 with hrm0 | hrm0
  · simp [g, hrm0]
  have hrm : 0 < r m ∧ r m ≠ ∞ := ⟨pos_iff_ne_zero.mpr hrm0, hrmtop⟩
  have hrm_pos : 0 < (r m).toReal := ENNReal.toReal_pos hrm0 hrmtop
  simp only [g, ite_eq_left hrm]
  rw [ENNReal.tsum_mul_left]
  congr 1
  have hker_m (k : ℕ) : Measurable (fun vt : ℝ × ℝ ↦ pprPoissonKernel Q α r k m vt.1 vt.2) :=
    measurable_prod_snd (measurable_pprPoissonKernel Q α hr k) m
  have hker_v (k : ℕ) : Measurable (fun v : ℝ ↦
      ∫⁻ t in Ioi (0 : ℝ), pprPoissonKernel Q α r k m v t) :=
    Measurable.lintegral_prod_right' (hker_m k)
  rw [← lintegral_tsum (fun k ↦ (hker_v k).aemeasurable)]
  have hstep_v : ∀ᵐ v ∂expMeasure 1,
      (∑' k : ℕ, ∫⁻ t in Ioi (0 : ℝ), pprPoissonKernel Q α r k m v t) =
        ENNReal.ofReal ((r m).toReal / (Real.Gamma (1 - 1 / α) * v ^ (1 / α))) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with v hv
    rw [← lintegral_tsum (fun k ↦ (measurable_prod_snd (hker_m k) v).aemeasurable)]
    have hsum_t : ∫⁻ t in Ioi (0 : ℝ), (∑' k : ℕ, pprPoissonKernel Q α r k m v t) =
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (0 : ℝ) *
            Real.exp (-((Real.Gamma (1 - 1 / α) * v ^ (1 / α) / (r m).toReal) * t))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := Set.mem_Ioi.mp ht
      have hΦ_ne_top : pprPoissonPhi Q α r m v t ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (pprPoissonPhi_le Q α r m v t)
      simp only [pprPoissonKernel]
      rw [ENNReal.tsum_mul_right, tsum_poisson_weight_ennreal hΦ_ne_top, one_mul, Real.rpow_zero,
        one_mul, expNeg_ofReal (by positivity)]
      congr 2; ring
    rw [hsum_t]
    have hlam : 0 < Real.Gamma (1 - 1 / α) * v ^ (1 / α) / (r m).toReal := by positivity
    rw [lintegral_exp_rpow_Ioi hlam (by norm_num : (-1 : ℝ) < 0), add_zero, Real.Gamma_one,
      Real.rpow_one]
    congr 1
    field_simp [hG_pos.ne', (Real.rpow_pos_of_pos hv (1 / α)).ne', hrm_pos.ne']
  rw [lintegral_congr_ae hstep_v]
  have hrew_v : ∀ᵐ v ∂expMeasure 1,
      ENNReal.ofReal ((r m).toReal / (Real.Gamma (1 - 1 / α) * v ^ (1 / α))) =
        ENNReal.ofReal ((r m).toReal / Real.Gamma (1 - 1 / α)) * ENNReal.ofReal (v ^ (-1 / α)) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with v hv
    rw [← ENNReal.ofReal_mul (div_nonneg hrm_pos.le hG_pos.le)]
    congr 1
    rw [neg_div, Real.rpow_neg hv.le]
    ring
  rw [lintegral_congr_ae hrew_v, lintegral_const_mul _ (by fun_prop),
    lintegral_expMeasure_rpow (show -1 < -1 / α by rw [neg_div]; linarith),
    ← ENNReal.ofReal_mul (div_nonneg hrm_pos.le hG_pos.le)]
  have h1 : 1 + -1 / α = 1 - 1 / α := by ring
  rw [h1, div_mul_cancel₀ _ hG_pos.ne', ENNReal.ofReal_toReal hrmtop]

/-- Almost surely under `pprMeasure Q`, there exists a unique strict global minimizer of the
exact PPR score (`main.tex:938`). -/
theorem ae_exists_strict_min_exactPPR {𝓜 : Type*} [MeasurableSpace 𝓜] (Q : Measure 𝓜)
    [IsProbabilityMeasure Q] {α : ℝ} (hα : 1 < α) {r : 𝓜 → ℝ≥0∞} (hr : Measurable r)
    (hr1 : ∫⁻ m, r m ∂Q = 1) :
    ∀ᵐ ω ∂pprMeasure Q, ∃ k : ℕ, ω ∈ exactPPRStrictMinAt α r k := by
  have hmeas_u : MeasurableSet (⋃ k : ℕ, exactPPRStrictMinAt α r k) :=
    MeasurableSet.iUnion fun k ↦ measurableSet_exactPPRStrictMinAt α hr k
  have hprob : pprMeasure Q (⋃ k : ℕ, exactPPRStrictMinAt α r k) = 1 := by
    rw [measure_iUnion (pairwise_disjoint_exactPPRStrictMinAt α r)
      (fun k ↦ measurableSet_exactPPRStrictMinAt α hr k)]
    have hsum := lintegral_exactPPR_strictMin_sum Q hα hr hr1 (f := fun _ ↦ 1) measurable_const
    simpa [setLIntegral_one, hr1] using hsum
  have hcompl : pprMeasure Q (⋃ k : ℕ, exactPPRStrictMinAt α r k)ᶜ = 0 := by
    rw [measure_compl hmeas_u (measure_ne_top _ _), measure_univ, hprob, tsub_self]
  filter_upwards [compl_mem_ae_iff.mpr hcompl] with ω hω
  simpa only [Set.mem_compl_iff, not_not, Set.mem_iUnion] using hω

/-- **Exact PPR sampling correctness (canonical space, density form)** (`main.tex:957`):
selecting `M_K` where `K` minimizes `V_k (T_k / r(M_k))^α` produces exact samples from
`Q.withDensity r`. -/
theorem exactPPR_hasLaw_withDensity {𝓜 : Type*} [MeasurableSpace 𝓜] (Q : Measure 𝓜)
    [IsProbabilityMeasure Q] {α : ℝ} (hα : 1 < α) {r : 𝓜 → ℝ≥0∞} (hr : Measurable r)
    (hr1 : ∫⁻ m, r m ∂Q = 1) :
    (pprMeasure Q).map
        (fun ω ↦ ω.1 (exactPPRIndex α r (fun k ω ↦ ω.1 k) (fun k ω ↦ ω.2.1 k)
          (fun k ω ↦ ω.2.2 k) ω)) = Q.withDensity r := by
  have hK_meas : Measurable (exactPPRIndex α r (fun k (ω : PPRSpace 𝓜) ↦ ω.1 k)
      (fun k ω ↦ ω.2.1 k) (fun k ω ↦ ω.2.2 k)) :=
    measurable_exactPPRIndex hr (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
      (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
      (fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
  have hMK_meas : Measurable (fun ω : PPRSpace 𝓜 ↦
      ω.1 (exactPPRIndex α r (fun k ω ↦ ω.1 k) (fun k ω ↦ ω.2.1 k) (fun k ω ↦ ω.2.2 k) ω)) := by
    intro S hS
    have hpre : (fun ω : PPRSpace 𝓜 ↦
        ω.1 (exactPPRIndex α r (fun k ω ↦ ω.1 k) (fun k ω ↦ ω.2.1 k) (fun k ω ↦ ω.2.2 k) ω)) ⁻¹' S =
        ⋃ k : ℕ, (exactPPRIndex α r (fun k ω ↦ ω.1 k) (fun k ω ↦ ω.2.1 k)
          (fun k ω ↦ ω.2.2 k) ⁻¹' {k}) ∩ {ω : PPRSpace 𝓜 | ω.1 k ∈ S} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk ▸ h⟩
    rw [hpre]
    refine MeasurableSet.iUnion fun k ↦ (hK_meas (measurableSet_singleton k)).inter ?_
    exact ((measurable_pi_apply k).comp measurable_fst) hS
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply hMK_meas hS, withDensity_apply _ hS]
  have hpre_ae :
      (fun ω : PPRSpace 𝓜 ↦ ω.1 (exactPPRIndex α r (fun k ω ↦ ω.1 k) (fun k ω ↦ ω.2.1 k)
          (fun k ω ↦ ω.2.2 k) ω)) ⁻¹' S =ᵐ[pprMeasure Q]
        ⋃ k : ℕ, (exactPPRStrictMinAt α r k ∩ {ω : PPRSpace 𝓜 | ω.1 k ∈ S}) := by
    filter_upwards [ae_exists_strict_min_exactPPR Q hα hr hr1] with ω ⟨k, hk⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    have hKe : exactPPRIndex α r (fun k ω ↦ ω.1 k) (fun k ω ↦ ω.2.1 k)
        (fun k ω ↦ ω.2.2 k) ω = k := exactPPRIndex_eq_of_strict_min hk
    rw [hKe]
    constructor
    · intro h; exact ⟨k, hk, h⟩
    · rintro ⟨j, hj, h⟩
      have hjk : j = k := by
        by_contra hne
        exact Set.disjoint_left.mp (pairwise_disjoint_exactPPRStrictMinAt α r hne) hj hk
      exact hjk ▸ h
  rw [measure_congr hpre_ae, measure_iUnion]
  · have hsum := lintegral_exactPPR_strictMin_sum Q hα hr hr1
      (f := S.indicator (fun _ ↦ 1)) (measurable_const.indicator hS)
    have hterm (k : ℕ) :
        pprMeasure Q (exactPPRStrictMinAt α r k ∩ {ω : PPRSpace 𝓜 | ω.1 k ∈ S}) =
          ∫⁻ ω in exactPPRStrictMinAt α r k, S.indicator (fun _ ↦ 1) (ω.1 k) ∂pprMeasure Q := by
      have hSk : MeasurableSet {ω : PPRSpace 𝓜 | ω.1 k ∈ S} :=
        ((measurable_pi_apply k).comp measurable_fst) hS
      have h1 : (fun ω : PPRSpace 𝓜 ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 k)) =
          ({ω : PPRSpace 𝓜 | ω.1 k ∈ S}).indicator (fun _ ↦ 1) := by
        ext ω; by_cases h : ω.1 k ∈ S <;> simp [h]
      rw [h1, lintegral_indicator hSk, setLIntegral_one,
        Measure.restrict_apply' (measurableSet_exactPPRStrictMinAt α hr k), Set.inter_comm]
    simp_rw [hterm]
    rw [hsum]
    have hr_ind : (fun m ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) m * r m) = S.indicator r := by
      ext m; by_cases h : m ∈ S <;> simp [h]
    rw [hr_ind, lintegral_indicator hS]
  · intro i j hij
    exact (pairwise_disjoint_exactPPRStrictMinAt α r hij).mono
      Set.inter_subset_left Set.inter_subset_left
  · intro k
    exact (measurableSet_exactPPRStrictMinAt α hr k).inter
      (((measurable_pi_apply k).comp measurable_fst) hS)

/-- **Exact PPR sampling correctness (general PPR process)** (Section 2.3, `main.tex:957`):
for any valid PPR process `(M, E, V)` with proposal `Q`, any `P ≪ Q`, and any `α > 1`, the
output `M_K` has exact distribution `P`. -/
theorem exactPPR_hasLaw {Ω 𝓜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓜]
    {μ : Measure Ω} {P Q : Measure 𝓜} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : P ≪ Q) {α : ℝ} (hα : 1 < α) {M : ℕ → Ω → 𝓜} {E V : ℕ → Ω → ℝ}
    (hproc : IsPPRProcess μ Q M E V) :
    μ.map (fun ω ↦ M (exactPPRIndex α (P.rnDeriv Q) M E V ω) ω) = P := by
  have hr : Measurable (P.rnDeriv Q) := Measure.measurable_rnDeriv P Q
  have hr1 : ∫⁻ m, P.rnDeriv Q m ∂Q = 1 := by
    rw [Measure.lintegral_rnDeriv hPQ, measure_univ]
  let Φ : Ω → PPRSpace 𝓜 := fun ω ↦ (fun k ↦ M k ω, fun k ↦ E k ω, fun k ↦ V k ω)
  let out : PPRSpace 𝓜 → 𝓜 := fun p ↦
    p.1 (exactPPRIndex α (P.rnDeriv Q) (fun k q ↦ q.1 k) (fun k q ↦ q.2.1 k) (fun k q ↦ q.2.2 k) p)
  have hK_meas : Measurable (exactPPRIndex α (P.rnDeriv Q) (fun k (q : PPRSpace 𝓜) ↦ q.1 k)
      (fun k q ↦ q.2.1 k) (fun k q ↦ q.2.2 k)) :=
    measurable_exactPPRIndex hr (fun k ↦ (measurable_pi_apply k).comp measurable_fst)
      (fun k ↦ (measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
      (fun k ↦ (measurable_pi_apply k).comp (measurable_snd.comp measurable_snd))
  have hout_meas : Measurable out := by
    intro S hS
    have hpre : out ⁻¹' S = ⋃ k : ℕ,
        (exactPPRIndex α (P.rnDeriv Q) (fun k (q : PPRSpace 𝓜) ↦ q.1 k)
          (fun k q ↦ q.2.1 k) (fun k q ↦ q.2.2 k) ⁻¹' {k}) ∩ {q : PPRSpace 𝓜 | q.1 k ∈ S} := by
      ext q
      simp only [out, Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff,
        Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk ▸ h⟩
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦ (hK_meas (measurableSet_singleton k)).inter
      (((measurable_pi_apply k).comp measurable_fst) hS)
  have hcomp : (fun ω ↦ M (exactPPRIndex α (P.rnDeriv Q) M E V ω) ω) = out ∘ Φ := by
    funext ω
    simp only [out, Φ, Function.comp_apply]
    rw [exactPPRIndex_comp α (P.rnDeriv Q) (fun k q ↦ q.1 k) (fun k q ↦ q.2.1 k)
      (fun k q ↦ q.2.2 k) Φ ω]
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hout_meas.aemeasurable hproc.2.aemeasurable,
    hproc.2.map_eq, exactPPR_hasLaw_withDensity Q hα hr hr1, Measure.withDensity_rnDeriv_eq P Q hPQ]

end Papers.arxiv_2607_03392
