module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Nir Petruschka, "Fast
   Nearest Neighbor Search for $\ell_p$ Metrics", arXiv:2603.21148 (v1),
   https://arxiv.org/abs/2603.21148. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21148.MazurStep
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Multi-Layer Mazur-Cover Chain and Section 3 Overview Recurrences

This module formalizes the generic sequential $k$-step inner recursion (`ANN.tex:148-176`) on
`ConcreteANN.mazurCoverChain`, its space, preprocessing-time, and query-time complexity bounds,
and the Section 3 overview recurrences (`Overviews.tex:6-46`) from `arXiv:2603.21148v1` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_21148.MazurChainSpace`, `Papers.arxiv_2603_21148.mazurChainMeasure`,
  `Papers.arxiv_2603_21148.buildMazurChain`,
  `Papers.arxiv_2603_21148.isMeasurableRandomizedANN_buildMazurChain`: concrete $k$-step
  Mazur-cover chain builder and correctness proof.
* `Papers.arxiv_2603_21148.space_buildMazurChain_le`,
  `Papers.arxiv_2603_21148.preprocTime_buildMazurChain_le`,
  `Papers.arxiv_2603_21148.queryTime_buildMazurChain_le`: space, preprocessing-time, and
  query-time bounds for `buildMazurChain`.
* `Papers.arxiv_2603_21148.bg19_approx_recurrence`,
  `Papers.arxiv_2603_21148.kps25_single_level_approx`,
  `Papers.arxiv_2603_21148.kps25_approx_space_recurrence`: Section 3 overview recurrences.

## Source correspondence

* Inner recursion (`ANN.tex:148-176`): `MazurChainSpace`, `mazurChainMeasure`, `buildMazurChain`,
  `isMeasurableRandomizedANN_buildMazurChain`, `space_buildMazurChain_le`,
  `preprocTime_buildMazurChain_le`, `queryTime_buildMazurChain_le`
* Section 3 overview recurrences (`Overviews.tex:6-46`): `bg19_approx_recurrence`,
  `kps25_single_level_approx`, `kps25_approx_space_recurrence`
-/

public section

namespace Papers.arxiv_2603_21148

open scoped ENNReal NNReal BigOperators
open Metric Finset MeasureTheory

/-- Sample space for a $k_{\mathrm{inner}}$-step Mazur-cover chain with $m_{\mathrm{rep}}$
independent repetitions at the initial stage and at each layer. -/
abbrev MazurChainSpace (Ω_init Ω_lower : Type*) (kInner mRep : ℕ) :=
  (Fin mRep → Ω_init) × (Fin kInner → Fin mRep → Ω_lower)

/-- Product probability measure on `MazurChainSpace Ω_init Ω_lower kInner mRep`. -/
noncomputable def mazurChainMeasure {Ω_init Ω_lower : Type*}
    [MeasurableSpace Ω_init] [MeasurableSpace Ω_lower]
    (μ_init : Measure Ω_init) (μ_lower : Measure Ω_lower) (kInner mRep : ℕ) :
    Measure (MazurChainSpace Ω_init Ω_lower kInner mRep) :=
  (Measure.pi fun _ : Fin mRep ↦ μ_init).prod
    (Measure.pi fun _ : Fin kInner ↦ Measure.pi fun _ : Fin mRep ↦ μ_lower)

theorem mazurChainMeasure_def {Ω_init Ω_lower : Type*}
    [MeasurableSpace Ω_init] [MeasurableSpace Ω_lower]
    (μ_init : Measure Ω_init) (μ_lower : Measure Ω_lower) (kInner mRep : ℕ) :
    mazurChainMeasure μ_init μ_lower kInner mRep =
      (Measure.pi fun _ : Fin mRep ↦ μ_init).prod
        (Measure.pi fun _ : Fin kInner ↦ Measure.pi fun _ : Fin mRep ↦ μ_lower) := by rfl

/-- `mazurChainMeasure` is a probability measure whenever `μ_init` and `μ_lower` are. -/
theorem isProbabilityMeasure_mazurChainMeasure {Ω_init Ω_lower : Type*}
    [MeasurableSpace Ω_init] [MeasurableSpace Ω_lower]
    (μ_init : Measure Ω_init) (μ_lower : Measure Ω_lower)
    [IsProbabilityMeasure μ_init] [IsProbabilityMeasure μ_lower] (kInner mRep : ℕ) :
    IsProbabilityMeasure (mazurChainMeasure μ_init μ_lower kInner mRep) := by
  rw [mazurChainMeasure_def]; infer_instance

private theorem isMeasurableRandomizedANNWithProb_comp_measurePreserving
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    {p : ℝ} {d : ℕ} [Fact (1 ≤ ENNReal.ofReal p)] {X : Finset (LpSpace p d)} {c r pSucc : ℝ}
    {build : β → ConcreteANN d} (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν)
    (h : IsMeasurableRandomizedANNWithProb ν X c r pSucc build) :
    IsMeasurableRandomizedANNWithProb μ X c r pSucc (fun a ↦ build (e a)) := by
  have h' := (isMeasurableRandomizedANNWithProb_iff ν X c r pSucc build).mp h
  rw [isMeasurableRandomizedANNWithProb_iff]
  refine ⟨h'.1, h'.2.1, fun a q ↦ h'.2.2.1 (e a) q,
    fun q x ↦ e.measurable (h'.2.2.2.1 q x), fun q hq ↦ ?_⟩
  have hmeas := h.measurableSet_pred q (fun x ↦ dist q x ≤ c * r)
  have hpre :
      μ.real (e ⁻¹' {b | (build b).evalLp p q ∈ X ∧ dist q ((build b).evalLp p q) ≤ c * r}) =
        ν.real {b | (build b).evalLp p q ∈ X ∧ dist q ((build b).evalLp p q) ≤ c * r} := by
    rw [Measure.real_def, Measure.real_def, he.measure_preimage hmeas.nullMeasurableSet]
  exact (h'.2.2.2.2 q hq).trans (le_of_eq hpre.symm)

private noncomputable def splitLastChainEquiv (Ω_init Ω_lower : Type*)
    [MeasurableSpace Ω_init] [MeasurableSpace Ω_lower] (j mRep : ℕ) :
    MazurChainSpace Ω_init Ω_lower (j + 1) mRep ≃ᵐ
      MazurChainSpace Ω_init Ω_lower j mRep × (Fin mRep → Ω_lower) :=
  ((MeasurableEquiv.refl _).prodCongr
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) ↦ Fin mRep → Ω_lower)
      (Fin.last j)).trans MeasurableEquiv.prodComm)).trans
    MeasurableEquiv.prodAssoc.symm

private theorem splitLastChainEquiv_apply {Ω_init Ω_lower : Type*}
    [MeasurableSpace Ω_init] [MeasurableSpace Ω_lower] (j mRep : ℕ)
    (ω : MazurChainSpace Ω_init Ω_lower (j + 1) mRep) :
    splitLastChainEquiv Ω_init Ω_lower j mRep ω =
      ((ω.1, fun i : Fin j ↦ ω.2 i.castSucc), ω.2 (Fin.last j)) := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · funext i
      change ω.2 ((Fin.last j).succAbove i) = ω.2 i.castSucc
      rw [Fin.succAbove_last]
  · rfl

private theorem measurePreserving_splitLastChainEquiv {Ω_init Ω_lower : Type*}
    [MeasurableSpace Ω_init] [MeasurableSpace Ω_lower]
    (μ_init : Measure Ω_init) (μ_lower : Measure Ω_lower)
    [IsProbabilityMeasure μ_init] [IsProbabilityMeasure μ_lower] (j mRep : ℕ) :
    MeasurePreserving (splitLastChainEquiv Ω_init Ω_lower j mRep)
      (mazurChainMeasure μ_init μ_lower (j + 1) mRep)
      ((mazurChainMeasure μ_init μ_lower j mRep).prod
        (Measure.pi fun _ : Fin mRep ↦ μ_lower)) := by
  let μI := Measure.pi fun _ : Fin mRep ↦ μ_init
  let μL := Measure.pi fun _ : Fin mRep ↦ μ_lower
  exact (measurePreserving_prodAssoc μI (Measure.pi fun _ : Fin j ↦ μL) μL).symm.comp
    ((MeasurePreserving.id μI).prod (Measure.measurePreserving_swap.comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (j + 1) ↦ μL) (Fin.last j))))

private theorem list_sum_map_real_le_mul {α : Type*} (l : List α) (f : α → ℝ) (B : ℝ)
    (h : ∀ a ∈ l, f a ≤ B) : (l.map f).sum ≤ (l.length : ℝ) * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have := h a (List.mem_cons_self ..)
    have := ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    linarith

private theorem list_sum_map_nat_le_mul {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ a ∈ l, f a ≤ B) : (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have := h a (List.mem_cons_self ..)
    have := ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    omega

private theorem list_foldl_max_le (l : List ℕ) (a B : ℕ) (ha : a ≤ B) (hl : ∀ x ∈ l, x ≤ B) :
    l.foldl max a ≤ B := by
  induction l generalizing a with
  | nil => exact ha
  | cons x t ih =>
    simp only [List.foldl_cons]
    exact ih (max a x) (max_le ha (hl x (List.mem_cons_self ..)))
      fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)

private theorem sum_clusters_rpow_charge {M : Type*}
    {X : Finset M} (hX : X.Nonempty) {𝒮 : Finset (Finset M)} {kCov : ℕ}
    (hsub : ∀ S ∈ 𝒮, S ⊆ X) (hne : ∀ S ∈ 𝒮, S.Nonempty)
    (hsp : (coverSparsity 𝒮 : ℝ) ≤ 2 * (kCov : ℝ) * (X.card : ℝ) ^ (1 + 1 / (kCov : ℝ)))
    {c₁ c₂ α : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hα : 1 ≤ α)
    (f : Finset M → ℝ) (hf : ∀ S ∈ 𝒮, f S ≤ c₁ + c₂ * (S.card : ℝ) ^ α) :
    (𝒮.toList.map f).sum ≤
      2 * (kCov : ℝ) * (X.card : ℝ) ^ (1 + 1 / (kCov : ℝ)) * c₁ +
      2 * (kCov : ℝ) * c₂ * (X.card : ℝ) ^ (α + 1 / (kCov : ℝ)) := by
  classical
  have hn_pos : (0 : ℝ) < (X.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hX)
  have hlist : (𝒮.toList.map f).sum = ∑ S ∈ 𝒮, f S := by
    rw [← List.sum_toFinset f (Finset.nodup_toList 𝒮), Finset.toList_toFinset]
  rw [hlist]
  calc ∑ S ∈ 𝒮, f S ≤ ∑ S ∈ 𝒮, (c₁ + c₂ * (S.card : ℝ) ^ α) := Finset.sum_le_sum hf
    _ = (𝒮.card : ℝ) * c₁ + c₂ * ∑ S ∈ 𝒮, (S.card : ℝ) ^ α := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ (coverSparsity 𝒮 : ℝ) * c₁ +
        c₂ * ((coverSparsity 𝒮 : ℝ) * (X.card : ℝ) ^ (α - 1)) := by
        gcongr
        · exact Nat.cast_le.mpr (cover_card_le_sparsity hne)
        · exact sum_card_rpow_le_sparsity_mul 𝒮 X.card hα
            fun S hS ↦ Finset.card_le_card (hsub S hS)
    _ ≤ (2 * (kCov : ℝ) * (X.card : ℝ) ^ (1 + 1 / (kCov : ℝ))) * c₁ +
        c₂ * ((2 * (kCov : ℝ) * (X.card : ℝ) ^ (1 + 1 / (kCov : ℝ))) *
          (X.card : ℝ) ^ (α - 1)) := by gcongr
    _ = 2 * (kCov : ℝ) * (X.card : ℝ) ^ (1 + 1 / (kCov : ℝ)) * c₁ +
        2 * (kCov : ℝ) * c₂ * (X.card : ℝ) ^ (α + 1 / (kCov : ℝ)) := by
        have hrp : (X.card : ℝ) ^ (1 + 1 / (kCov : ℝ)) * (X.card : ℝ) ^ (α - 1) =
            (X.card : ℝ) ^ (α + 1 / (kCov : ℝ)) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
        calc 2 * (kCov : ℝ) * (X.card : ℝ) ^ (1 + 1 / (kCov : ℝ)) * c₁ +
              c₂ * (2 * (kCov : ℝ) * (X.card : ℝ) ^ (1 + 1 / (kCov : ℝ)) *
                (X.card : ℝ) ^ (α - 1))
              = 2 * (kCov : ℝ) * (X.card : ℝ) ^ (1 + 1 / (kCov : ℝ)) * c₁ +
                2 * (kCov : ℝ) * c₂ *
                  ((X.card : ℝ) ^ (1 + 1 / (kCov : ℝ)) * (X.card : ℝ) ^ (α - 1)) := by ring
          _ = _ := by rw [hrp]

section Chain

variable {Ω_init Ω_lower : Type*} {p t : ℝ} {d : ℕ} [Fact (1 ≤ ENNReal.ofReal p)]
  (ht : 1 ≤ t) (htp : t < p) (kCov : ℕ) (hkCov : 1 ≤ kCov)
  {c₀ cT r : ℝ} (hc₀ : 1 ≤ c₀) (hcT : 1 ≤ cT) (hr : 0 < r)
  (X : Finset (LpSpace p d)) (hX : X.Nonempty)

private noncomputable def chainCover (j : ℕ) : Finset (Finset (LpSpace p d)) :=
  have hβ : 1 ≤ 4 * (kCov : ℝ) - 2 := by
    have : (1 : ℝ) ≤ (kCov : ℝ) := Nat.one_le_cast.mpr hkCov; linarith
  have hcj := innerApproxSeq_ge_one ht htp hβ hc₀ hcT j
  Classical.choose (exists_sparseCover_sharp X hX kCov hkCov
    (mul_pos (mul_pos two_pos (lt_of_lt_of_le zero_lt_one hcj)) hr))

private theorem chainCover_spec (j : ℕ) :
    let β := 4 * (kCov : ℝ) - 2; let cj := innerApproxSeq p t β c₀ cT j
    let 𝒮 := chainCover ht htp kCov hkCov hc₀ hcT hr X hX j
    IsSparseCover X β (2 * cj * r) 𝒮 ∧ (∀ S ∈ 𝒮, S.Nonempty) ∧
    (coverSparsity 𝒮 : ℝ) ≤ 2 * (kCov : ℝ) * (X.card : ℝ) ^ (1 + 1 / (kCov : ℝ)) := by
  have hβ : 1 ≤ 4 * (kCov : ℝ) - 2 := by
    have : (1 : ℝ) ≤ (kCov : ℝ) := Nat.one_le_cast.mpr hkCov; linarith
  have hcj := innerApproxSeq_ge_one ht htp hβ hc₀ hcT j
  exact Classical.choose_spec (exists_sparseCover_sharp X hX kCov hkCov
    (mul_pos (mul_pos two_pos (lt_of_lt_of_le zero_lt_one hcj)) hr))

private noncomputable def chainSub (mRep : ℕ)
    (buildLower : ∀ (Y : Finset (LpSpace t d)), Y.Nonempty → Y.card ≤ X.card →
      Ω_lower → ConcreteANN d)
    (j : ℕ) (ω_layer : Fin mRep → Ω_lower) (S : Finset (LpSpace p d)) : ConcreteANN d :=
  have := Classical.propDecidable
  let β : ℝ := 4 * (kCov : ℝ) - 2
  let C₀ : ℝ := (2 * β * innerApproxSeq p t β c₀ cT j + 1) * r
  let 𝒮 := chainCover ht htp kCov hkCov hc₀ hcT hr X hX j
  let hspec := chainCover_spec ht htp kCov hkCov hc₀ hcT hr X hX j
  if hS : S ∈ 𝒮 then
    let y := mazurClusterCenter hX.choose S
    let Y := S.image (shiftedScaledMazurMap p t C₀ y)
    have hYne : Y.Nonempty := (hspec.2.1 S hS).image _
    have hYcard : Y.card ≤ X.card := Finset.card_image_le.trans
      (Finset.card_le_card (((isSparseCover_iff X _ _ 𝒮).mp hspec.1).1 S hS))
    buildRepeatAmplify cT r (shiftedScaledMazurMap p t C₀ y y) mRep
      (buildLower Y hYne hYcard) ω_layer
  else ConcreteANN.repeatAmplify t cT r (WithLp.ofLp hX.choose) []

private theorem chainSub_of_mem (mRep : ℕ)
    (buildLower : ∀ (Y : Finset (LpSpace t d)), Y.Nonempty → Y.card ≤ X.card →
      Ω_lower → ConcreteANN d)
    (j : ℕ) (ω_layer : Fin mRep → Ω_lower) {S : Finset (LpSpace p d)}
    (hS : S ∈ chainCover ht htp kCov hkCov hc₀ hcT hr X hX j) :
    let β : ℝ := 4 * (kCov : ℝ) - 2
    let C₀ : ℝ := (2 * β * innerApproxSeq p t β c₀ cT j + 1) * r
    let hspec := chainCover_spec ht htp kCov hkCov hc₀ hcT hr X hX j
    let y := mazurClusterCenter hX.choose S
    let Y := S.image (shiftedScaledMazurMap p t C₀ y)
    chainSub ht htp kCov hkCov hc₀ hcT hr X hX mRep buildLower j ω_layer S =
      buildRepeatAmplify cT r (shiftedScaledMazurMap p t C₀ y y) mRep
        (buildLower Y ((hspec.2.1 S hS).image _)
          (Finset.card_image_le.trans
            (Finset.card_le_card (((isSparseCover_iff X _ _ _).mp hspec.1).1 S hS))))
        ω_layer := by
  dsimp only [chainSub]; split_ifs; convert rfl

private noncomputable def chainLayer (mRep : ℕ)
    (buildLower : ∀ (Y : Finset (LpSpace t d)), Y.Nonempty → Y.card ≤ X.card →
      Ω_lower → ConcreteANN d)
    (j : ℕ) (ω_layer : Fin mRep → Ω_lower) :
    KeyTree (Lex (Fin d → ℝ)) ℕ × List ((Fin d → ℝ) × ℝ × ConcreteANN d) :=
  buildMazurLayer X (4 * (kCov : ℝ) - 2) (innerApproxSeq p t (4 * (kCov : ℝ) - 2) c₀ cT j) r
    hX.choose (chainCover ht htp kCov hkCov hc₀ hcT hr X hX j)
    (chainCover_spec ht htp kCov hkCov hc₀ hcT hr X hX j).1
    (chainSub ht htp kCov hkCov hc₀ hcT hr X hX mRep buildLower j ω_layer)

/-- Generic $k_{\mathrm{inner}}$-step `ConcreteANN.mazurCoverChain` builder with $m_{\mathrm{rep}}$
independent repetitions per stage. -/
noncomputable def buildMazurChainN (kInner mRep : ℕ)
    (buildInit : Ω_init → ConcreteANN d)
    (buildLower : ∀ (Y : Finset (LpSpace t d)), Y.Nonempty → Y.card ≤ X.card →
      Ω_lower → ConcreteANN d)
    (ω : MazurChainSpace Ω_init Ω_lower kInner mRep) : ConcreteANN d :=
  ConcreteANN.mazurCoverChain p t kCov (WithLp.ofLp hX.choose)
    (buildRepeatAmplify c₀ r hX.choose mRep buildInit ω.1)
    ((List.finRange kInner).map fun j ↦
      chainLayer ht htp kCov hkCov hc₀ hcT hr X hX mRep buildLower j.val (ω.2 j))

/-- Full sequential Mazur-cover chain builder using `innerSteps c₀` layers and
`innerReps (innerSteps c₀)` independent repetitions per stage (`ANN.tex:148-176`). -/
noncomputable def buildMazurChain (buildInit : Ω_init → ConcreteANN d)
    (buildLower : ∀ (Y : Finset (LpSpace t d)), Y.Nonempty → Y.card ≤ X.card →
      Ω_lower → ConcreteANN d)
    (ω : MazurChainSpace Ω_init Ω_lower (innerSteps c₀) (innerReps (innerSteps c₀))) :
    ConcreteANN d :=
  buildMazurChainN ht htp kCov hkCov hc₀ hcT hr X hX
    (innerSteps c₀) (innerReps (innerSteps c₀)) buildInit buildLower ω

theorem buildMazurChain_def (buildInit : Ω_init → ConcreteANN d)
    (buildLower : ∀ (Y : Finset (LpSpace t d)), Y.Nonempty → Y.card ≤ X.card →
      Ω_lower → ConcreteANN d)
    (ω : MazurChainSpace Ω_init Ω_lower (innerSteps c₀) (innerReps (innerSteps c₀))) :
    buildMazurChain ht htp kCov hkCov hc₀ hcT hr X hX buildInit buildLower ω =
      buildMazurChainN ht htp kCov hkCov hc₀ hcT hr X hX
        (innerSteps c₀) (innerReps (innerSteps c₀)) buildInit buildLower ω := by rfl

private theorem isMeasurableRandomizedANNWithProb_buildMazurChainN
    [MeasurableSpace Ω_init] [MeasurableSpace Ω_lower]
    {μ_init : Measure Ω_init} {μ_lower : Measure Ω_lower}
    [IsProbabilityMeasure μ_init] [IsProbabilityMeasure μ_lower]
    [Fact (1 ≤ ENNReal.ofReal t)] (kInner mRep : ℕ)
    (buildInit : Ω_init → ConcreteANN d) (hInit : IsMeasurableRandomizedANN μ_init X c₀ r buildInit)
    (buildLower : ∀ (Y : Finset (LpSpace t d)), Y.Nonempty → Y.card ≤ X.card →
      Ω_lower → ConcreteANN d)
    (hLower : ∀ (Y : Finset (LpSpace t d)) (hY : Y.Nonempty) (hle : Y.card ≤ X.card),
      IsMeasurableRandomizedANN μ_lower Y cT r (buildLower Y hY hle)) :
    IsMeasurableRandomizedANNWithProb (mazurChainMeasure μ_init μ_lower kInner mRep) X
      (innerApproxSeq p t (4 * (kCov : ℝ) - 2) c₀ cT kInner) r
      (1 - ((kInner : ℝ) + 1) * (1 / 3 : ℝ) ^ mRep)
      (buildMazurChainN ht htp kCov hkCov hc₀ hcT hr X hX kInner mRep buildInit buildLower) := by
  have hp : 1 ≤ p := ht.trans htp.le
  have hβ : 1 ≤ 4 * (kCov : ℝ) - 2 := by
    have : (1 : ℝ) ≤ (kCov : ℝ) := Nat.one_le_cast.mpr hkCov; linarith
  induction kInner with
  | zero =>
    have hamp := isMeasurableRandomizedANNWithProb_repeatAmplify hp hX.choose_spec mRep
      ((isMeasurableRandomizedANN_iff μ_init X c₀ r buildInit).mp hInit)
    rw [show (1 : ℝ) - (1 - 2 / 3) ^ mRep = 1 - ((0 : ℕ) + 1 : ℝ) * (1 / 3 : ℝ) ^ mRep by
      norm_num] at hamp
    have hamp' := (isMeasurableRandomizedANNWithProb_iff _ X c₀ r _ _).mp hamp
    set b0 := buildMazurChainN ht htp kCov hkCov hc₀ hcT hr X hX 0 mRep buildInit buildLower
    have heval0 : ∀ (ω : MazurChainSpace Ω_init Ω_lower 0 mRep) (q : LpSpace p d),
        (b0 ω).evalLp p q = (buildRepeatAmplify c₀ r hX.choose mRep buildInit ω.1).evalLp p q :=
      fun ω q ↦ by
        simp [b0, buildMazurChainN, ConcreteANN.evalLp_def, ConcreteANN.eval_mazurCoverChain]
    rw [innerApproxSeq_zero, isMeasurableRandomizedANNWithProb_iff]
    refine ⟨hamp'.1, hamp'.2.1, fun ω q ↦ by rw [heval0]; exact hamp'.2.2.1 ω.1 q,
      fun q x ↦ ?_, fun q hq ↦ ?_⟩
    · have hset : {ω : MazurChainSpace Ω_init Ω_lower 0 mRep | (b0 ω).evalLp p q = x} =
          {ω₁ | (buildRepeatAmplify c₀ r hX.choose mRep buildInit ω₁).evalLp p q = x} ×ˢ
            Set.univ := by ext ⟨ω₁, ω₂⟩; simp [heval0]
      rw [hset]; exact (hamp'.2.2.2.1 q x).prod MeasurableSet.univ
    · have hset : {ω : MazurChainSpace Ω_init Ω_lower 0 mRep |
            (b0 ω).evalLp p q ∈ X ∧ dist q ((b0 ω).evalLp p q) ≤ c₀ * r} =
          {ω₁ | (buildRepeatAmplify c₀ r hX.choose mRep buildInit ω₁).evalLp p q ∈ X ∧
            dist q ((buildRepeatAmplify c₀ r hX.choose mRep buildInit ω₁).evalLp p q) ≤
              c₀ * r} ×ˢ Set.univ := by ext ⟨ω₁, ω₂⟩; simp [heval0]
      rw [hset, mazurChainMeasure_def, measureReal_prod_prod, probReal_univ, mul_one]
      exact hamp'.2.2.2.2 q hq
  | succ j ih =>
    have := isProbabilityMeasure_mazurChainMeasure μ_init μ_lower j mRep
    let e := splitLastChainEquiv Ω_init Ω_lower j mRep
    have he := measurePreserving_splitLastChainEquiv μ_init μ_lower j mRep
    let buildProd : MazurChainSpace Ω_init Ω_lower j mRep × (Fin mRep → Ω_lower) → ConcreteANN d :=
      fun p_ω ↦ buildMazurChainN ht htp kCov hkCov hc₀ hcT hr X hX (j + 1) mRep
        buildInit buildLower (e.symm p_ω)
    have hcomp : (fun ω ↦ buildProd (e ω)) =
        buildMazurChainN ht htp kCov hkCov hc₀ hcT hr X hX (j + 1) mRep buildInit buildLower :=
      funext fun ω ↦ by dsimp only [buildProd]; rw [e.symm_apply_apply]
    rw [← hcomp]
    refine isMeasurableRandomizedANNWithProb_comp_measurePreserving e he ?_
    set β : ℝ := 4 * (kCov : ℝ) - 2
    set cj : ℝ := innerApproxSeq p t β c₀ cT j
    set C₀ : ℝ := (2 * β * cj + 1) * r
    set 𝒮 := chainCover ht htp kCov hkCov hc₀ hcT hr X hX j
    have hspec := chainCover_spec ht htp kCov hkCov hc₀ hcT hr X hX j
    set sub := chainSub ht htp kCov hkCov hc₀ hcT hr X hX mRep buildLower j
    have hSub : ∀ S ∈ 𝒮,
        let y := mazurClusterCenter hX.choose S
        IsMeasurableRandomizedANNWithProb (Measure.pi fun _ : Fin mRep ↦ μ_lower)
          (S.image (shiftedScaledMazurMap p t C₀ y)) cT r (1 - (1 / 3 : ℝ) ^ mRep)
          (fun ω_layer ↦ sub ω_layer S) := by
      intro S hS
      have hfun : (fun ω_layer ↦ sub ω_layer S) = fun ω_layer ↦
          buildRepeatAmplify cT r
            (shiftedScaledMazurMap p t C₀ (mazurClusterCenter hX.choose S)
              (mazurClusterCenter hX.choose S)) mRep
            (buildLower (S.image (shiftedScaledMazurMap p t C₀ (mazurClusterCenter hX.choose S)))
              ((hspec.2.1 S hS).image _)
              (Finset.card_image_le.trans
                (Finset.card_le_card (((isSparseCover_iff X _ _ 𝒮).mp hspec.1).1 S hS))))
            ω_layer := funext fun ω_layer ↦
        chainSub_of_mem ht htp kCov hkCov hc₀ hcT hr X hX mRep buildLower j ω_layer hS
      rw [hfun]
      have hy_mem := Finset.mem_image_of_mem
        (shiftedScaledMazurMap p t C₀ (mazurClusterCenter hX.choose S))
        (mazurClusterCenter_mem hX.choose (hspec.2.1 S hS))
      have hamp := isMeasurableRandomizedANNWithProb_repeatAmplify ht hy_mem mRep
        ((isMeasurableRandomizedANN_iff μ_lower _ cT r _).mp
          (hLower (S.image (shiftedScaledMazurMap p t C₀ (mazurClusterCenter hX.choose S)))
            ((hspec.2.1 S hS).image _)
            (Finset.card_image_le.trans
              (Finset.card_le_card (((isSparseCover_iff X _ _ 𝒮).mp hspec.1).1 S hS)))))
      rwa [show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num] at hamp
    have hp₂0 : 0 ≤ 1 - (1 / 3 : ℝ) ^ mRep := by
      linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) ≤ 1)
        (n := mRep)]
    have heval_step : ∀ (p_ω : MazurChainSpace Ω_init Ω_lower j mRep × (Fin mRep → Ω_lower))
        (q : LpSpace p d), (buildProd p_ω).evalLp p q =
          WithLp.toLp (ENNReal.ofReal p)
            (evalMazurLayer p t (WithLp.ofLp hX.choose) (WithLp.ofLp q)
              (WithLp.ofLp ((buildMazurChainN ht htp kCov hkCov hc₀ hcT hr X hX j mRep
                buildInit buildLower p_ω.1).evalLp p q))
              (buildMazurLayer X β cj r hX.choose 𝒮 hspec.1 (sub p_ω.2))) := by
      intro p_ω q
      obtain ⟨ω, rfl⟩ := e.surjective p_ω
      dsimp only [buildProd]
      rw [e.symm_apply_apply, splitLastChainEquiv_apply]
      simp only [buildMazurChainN, ConcreteANN.evalLp_def, ConcreteANN.eval_mazurCoverChain]
      rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.foldl_append,
        List.foldl_cons, List.foldl_nil, List.map_map, evalMazurLayer_def]
      dsimp only [chainLayer, Function.comp_apply, Fin.val_castSucc, Fin.val_last]
      rfl
    have hstep := isMeasurableRandomizedANNWithProb_stepMazurLayer ht htp hβ hcT hp₂0
      X hX.choose 𝒮 hspec.1 hspec.2.1
      (buildMazurChainN ht htp kCov hkCov hc₀ hcT hr X hX j mRep buildInit buildLower) ih
      sub hSub buildProd heval_step
    refine hstep.mono (by rw [innerApproxSeq_succ]) ?_
    have ha : 0 ≤ ((j : ℝ) + 1) * (1 / 3 : ℝ) ^ mRep := by positivity
    have hb : 0 ≤ (1 / 3 : ℝ) ^ mRep := by positivity
    rw [show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; ring]
    nlinarith

/-- Main correctness theorem for `buildMazurChain`: on `MazurChainSpace` equipped with
`mazurChainMeasure`, `buildMazurChain` is a measurable randomized
`(innerApproxSeq p t (4 * kCov - 2) c₀ cT (innerSteps c₀), r)`-ANN with success probability at
least $2 / 3$. -/
theorem isMeasurableRandomizedANN_buildMazurChain
    [MeasurableSpace Ω_init] [MeasurableSpace Ω_lower]
    {μ_init : Measure Ω_init} {μ_lower : Measure Ω_lower}
    [IsProbabilityMeasure μ_init] [IsProbabilityMeasure μ_lower]
    [Fact (1 ≤ ENNReal.ofReal t)]
    (buildInit : Ω_init → ConcreteANN d) (hInit : IsMeasurableRandomizedANN μ_init X c₀ r buildInit)
    (buildLower : ∀ (Y : Finset (LpSpace t d)), Y.Nonempty → Y.card ≤ X.card →
      Ω_lower → ConcreteANN d)
    (hLower : ∀ (Y : Finset (LpSpace t d)) (hY : Y.Nonempty) (hle : Y.card ≤ X.card),
      IsMeasurableRandomizedANN μ_lower Y cT r (buildLower Y hY hle)) :
    IsMeasurableRandomizedANN
      (mazurChainMeasure μ_init μ_lower (innerSteps c₀) (innerReps (innerSteps c₀))) X
      (innerApproxSeq p t (4 * (kCov : ℝ) - 2) c₀ cT (innerSteps c₀)) r
      (buildMazurChain ht htp kCov hkCov hc₀ hcT hr X hX buildInit buildLower) := by
  have := isProbabilityMeasure_mazurChainMeasure μ_init μ_lower
    (innerSteps c₀) (innerReps (innerSteps c₀))
  rw [isMeasurableRandomizedANN_iff]
  have hN := isMeasurableRandomizedANNWithProb_buildMazurChainN ht htp kCov hkCov hc₀ hcT hr
    X hX (innerSteps c₀) (innerReps (innerSteps c₀)) buildInit hInit buildLower hLower
  refine hN.mono le_rfl ?_
  have hk_pos : (0 : ℝ) < (innerSteps c₀ : ℝ) + 1 := by positivity
  have hmul : ((innerSteps c₀ : ℝ) + 1) * (1 / 3 : ℝ) ^ innerReps (innerSteps c₀) ≤ 1 / 3 := by
    calc ((innerSteps c₀ : ℝ) + 1) * (1 / 3 : ℝ) ^ innerReps (innerSteps c₀)
          ≤ ((innerSteps c₀ : ℝ) + 1) * (1 / (3 * ((innerSteps c₀ : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (innerReps_prob (innerSteps c₀)) hk_pos.le
      _ = 1 / 3 := by field_simp [hk_pos.ne']
  linarith

private theorem chainLayer_sum_real_le
    (kInner mRep : ℕ)
    (buildLower : ∀ (Y : Finset (LpSpace t d)), Y.Nonempty → Y.card ≤ X.card →
      Ω_lower → ConcreteANN d)
    (ω₂ : Fin kInner → Fin mRep → Ω_lower)
    (cost : KeyTree (Lex (Fin d → ℝ)) ℕ × List ((Fin d → ℝ) × ℝ × ConcreteANN d) → ℕ)
    (B : ℝ)
    (hlayer : ∀ j : Fin kInner,
      (cost (chainLayer ht htp kCov hkCov hc₀ hcT hr X hX mRep buildLower j.val (ω₂ j)) : ℝ) ≤ B) :
    (List.map Nat.cast
      (List.map cost
        ((List.finRange kInner).map fun j ↦
          chainLayer ht htp kCov hkCov hc₀ hcT hr X hX mRep buildLower j.val (ω₂ j)))).sum ≤
      (kInner : ℝ) * B := by
  rw [List.map_map, List.map_map]
  exact (list_sum_map_real_le_mul (List.finRange kInner) _ B fun j _ ↦ hlayer j).trans_eq
    (by rw [List.length_finRange])

private theorem chainLayer_cluster_rpow_le {C α : ℝ} (mRep : ℕ)
    (buildLower : ∀ (Y : Finset (LpSpace t d)), Y.Nonempty → Y.card ≤ X.card →
      Ω_lower → ConcreteANN d)
    (j : ℕ) (ω_layer : Fin mRep → Ω_lower)
    (f : ConcreteANN d → ℕ) (c₁ : ℝ) (hc₁ : 0 ≤ c₁) (hC : 0 ≤ C) (hα : 1 ≤ α)
    (hf_rep : ∀ (y₀ : LpSpace t d) (b : Ω_lower → ConcreteANN d),
      (f (buildRepeatAmplify cT r y₀ mRep b ω_layer) : ℝ) ≤
        c₁ + (List.map (fun l : Fin mRep ↦ (f (b (ω_layer l)) : ℝ)) (List.finRange mRep)).sum)
    (hf_lower : ∀ (Y : Finset (LpSpace t d)) (hY : Y.Nonempty) (hle : Y.card ≤ X.card)
      (ω : Ω_lower), (f (buildLower Y hY hle ω) : ℝ) ≤ C * (Y.card : ℝ) ^ α)
    (g : (Fin d → ℝ) × ℝ × ConcreteANN d → ℕ) (c₀' : ℝ) (hc₀' : 0 ≤ c₀')
    (hg : ∀ u, (g u : ℝ) ≤ c₀' + (f u.2.2 : ℝ)) :
    (List.map Nat.cast
      (List.map g (chainLayer ht htp kCov hkCov hc₀ hcT hr X hX mRep buildLower j ω_layer).2)).sum ≤
      2 * (kCov : ℝ) * (X.card : ℝ) ^ (1 + 1 / (kCov : ℝ)) * (c₀' + c₁) +
      2 * (kCov : ℝ) * (mRep : ℝ) * C * (X.card : ℝ) ^ (α + 1 / (kCov : ℝ)) := by
  set 𝒮 := chainCover ht htp kCov hkCov hc₀ hcT hr X hX j
  have hspec := chainCover_spec ht htp kCov hkCov hc₀ hcT hr X hX j
  rw [chainLayer, buildMazurLayer_snd, List.map_map, List.map_map]
  refine (sum_clusters_rpow_charge hX ((isSparseCover_iff X _ _ 𝒮).mp hspec.1).1
    hspec.2.1 hspec.2.2 (add_nonneg hc₀' hc₁) (mul_nonneg (Nat.cast_nonneg mRep) hC) hα _
    fun S hS ↦ ?_).trans_eq (by ring)
  dsimp only [Function.comp_apply]
  rw [chainSub_of_mem ht htp kCov hkCov hc₀ hcT hr X hX mRep buildLower j ω_layer hS]
  have hgu := hg (WithLp.ofLp (mazurClusterCenter hX.choose S),
    (2 * (4 * (kCov : ℝ) - 2) * innerApproxSeq p t (4 * (kCov : ℝ) - 2) c₀ cT j + 1) * r,
    buildRepeatAmplify cT r
      (shiftedScaledMazurMap p t
        ((2 * (4 * (kCov : ℝ) - 2) * innerApproxSeq p t (4 * (kCov : ℝ) - 2) c₀ cT j + 1) * r)
        (mazurClusterCenter hX.choose S) (mazurClusterCenter hX.choose S)) mRep
      (buildLower (S.image (shiftedScaledMazurMap p t
          ((2 * (4 * (kCov : ℝ) - 2) * innerApproxSeq p t (4 * (kCov : ℝ) - 2) c₀ cT j + 1) * r)
          (mazurClusterCenter hX.choose S)))
        ((hspec.2.1 S hS).image _)
        (Finset.card_image_le.trans
          (Finset.card_le_card (((isSparseCover_iff X _ _ 𝒮).mp hspec.1).1 S hS))))
      ω_layer)
  dsimp only at hgu
  set β : ℝ := 4 * (kCov : ℝ) - 2
  set C₀ : ℝ := (2 * β * innerApproxSeq p t β c₀ cT j + 1) * r
  set y := mazurClusterCenter hX.choose S
  set Y := S.image (shiftedScaledMazurMap p t C₀ y)
  have hYne : Y.Nonempty := (hspec.2.1 S hS).image _
  have hYcard : Y.card ≤ X.card := Finset.card_image_le.trans
    (Finset.card_le_card (((isSparseCover_iff X _ _ 𝒮).mp hspec.1).1 S hS))
  have hrep_step := hf_rep (shiftedScaledMazurMap p t C₀ y y) (buildLower Y hYne hYcard)
  have hrep_sum := list_sum_map_real_le_mul (List.finRange mRep)
    (fun l : Fin mRep ↦ (f (buildLower Y hYne hYcard (ω_layer l)) : ℝ))
    (C * (S.card : ℝ) ^ α)
    (fun l _ ↦ (hf_lower Y hYne hYcard (ω_layer l)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (Finset.card_image_le : Y.card ≤ S.card)) (by linarith)) hC))
  rw [List.length_finRange] at hrep_sum
  linarith

/-- Space complexity bound for `buildMazurChain`: charges cluster-level sub-ANN space against the
sharp sparse-cover sparsity $2 k_{\mathrm{cov}} |X|^{1 + 1 / k_{\mathrm{cov}}}$. -/
theorem space_buildMazurChain_le {A α : ℝ}
    (buildInit : Ω_init → ConcreteANN d)
    (buildLower : ∀ (Y : Finset (LpSpace t d)), Y.Nonempty → Y.card ≤ X.card →
      Ω_lower → ConcreteANN d)
    (S_init : ℕ) (hS_init : ∀ ω, (buildInit ω).space ≤ S_init) (hA : 0 ≤ A) (hα : 1 ≤ α)
    (hS_lower : ∀ (Y : Finset (LpSpace t d)) (hY : Y.Nonempty) (hle : Y.card ≤ X.card)
      (ω : Ω_lower), ((buildLower Y hY hle ω).space : ℝ) ≤ A * (Y.card : ℝ) ^ α)
    (ω : MazurChainSpace Ω_init Ω_lower (innerSteps c₀) (innerReps (innerSteps c₀))) :
    let kInner := innerSteps c₀; let mRep := innerReps kInner
    ((buildMazurChain ht htp kCov hkCov hc₀ hcT hr X hX buildInit buildLower ω).space : ℝ) ≤
      (2 * (d : ℝ) + (mRep : ℝ) * (S_init : ℝ)) +
      (kInner : ℝ) *
        ((X.card : ℝ) * ((d : ℝ) + 1) +
         2 * (kCov : ℝ) * (X.card : ℝ) ^ (1 + 1 / (kCov : ℝ)) * (2 * (d : ℝ) + 1) +
         2 * (kCov : ℝ) * (mRep : ℝ) * A * (X.card : ℝ) ^ (α + 1 / (kCov : ℝ))) := by
  dsimp only
  rw [buildMazurChain_def, buildMazurChainN, ConcreteANN.space_mazurCoverChain]
  push_cast
  have hinit_le :
      ((buildRepeatAmplify c₀ r hX.choose (innerReps (innerSteps c₀)) buildInit ω.1).space : ℝ) ≤
        (d : ℝ) + (innerReps (innerSteps c₀) : ℝ) * (S_init : ℝ) := by
    exact_mod_cast space_buildRepeatAmplify_le c₀ r hX.choose (innerReps (innerSteps c₀))
      buildInit S_init hS_init ω.1
  have hlayers_le := chainLayer_sum_real_le ht htp kCov hkCov hc₀ hcT hr X hX
    (innerSteps c₀) (innerReps (innerSteps c₀)) buildLower ω.2
    (fun x ↦ x.1.size * (d + 1) + (x.2.map fun (_, _, s) ↦ d + 1 + s.space).sum)
    ((X.card : ℝ) * ((d : ℝ) + 1) +
      2 * (kCov : ℝ) * (X.card : ℝ) ^ (1 + 1 / (kCov : ℝ)) * (2 * (d : ℝ) + 1) +
      2 * (kCov : ℝ) * (innerReps (innerSteps c₀) : ℝ) * A * (X.card : ℝ) ^ (α + 1 / (kCov : ℝ)))
    fun j ↦ by
      push_cast
      have hptrs : (chainLayer ht htp kCov hkCov hc₀ hcT hr X hX (innerReps (innerSteps c₀))
          buildLower j.val (ω.2 j)).1.size = X.card :=
        buildMazurLayer_ptrs_size X _ _ r _ _
          (chainCover_spec ht htp kCov hkCov hc₀ hcT hr X hX j.val).1 _
      rw [hptrs]
      have hcls := chainLayer_cluster_rpow_le ht htp kCov hkCov hc₀ hcT hr X hX
        (innerReps (innerSteps c₀)) buildLower j.val (ω.2 j)
        ConcreteANN.space (d : ℝ) (Nat.cast_nonneg d) hA hα
        (fun y₀ b ↦ by
          rw [space_buildRepeatAmplify]; push_cast; rw [List.map_map]; rfl)
        hS_lower (fun x ↦ d + 1 + x.2.2.space) ((d : ℝ) + 1) (by positivity)
        (fun u ↦ by push_cast; linarith)
      have hring : ((d : ℝ) + 1) + (d : ℝ) = 2 * (d : ℝ) + 1 := by ring
      rw [hring] at hcls
      linarith
  linarith

/-- Preprocessing time bound for `buildMazurChain`, accounting for both the per-layer sparse-cover
and pointer-table construction cost and the cluster-level sub-ANN preprocessing time. -/
theorem preprocTime_buildMazurChain_le {B α : ℝ}
    (buildInit : Ω_init → ConcreteANN d)
    (buildLower : ∀ (Y : Finset (LpSpace t d)), Y.Nonempty → Y.card ≤ X.card →
      Ω_lower → ConcreteANN d)
    (P_init : ℕ) (hP_init : ∀ ω, (buildInit ω).preprocTime ≤ P_init) (hB : 0 ≤ B) (hα : 1 ≤ α)
    (hP_lower : ∀ (Y : Finset (LpSpace t d)) (hY : Y.Nonempty) (hle : Y.card ≤ X.card)
      (ω : Ω_lower), ((buildLower Y hY hle ω).preprocTime : ℝ) ≤ B * (Y.card : ℝ) ^ α)
    (ω : MazurChainSpace Ω_init Ω_lower (innerSteps c₀) (innerReps (innerSteps c₀))) :
    let kInner := innerSteps c₀; let mRep := innerReps kInner
    ((buildMazurChain ht htp kCov hkCov hc₀ hcT hr X hX buildInit buildLower ω).preprocTime : ℝ) ≤
      (mRep : ℝ) * (P_init : ℝ) +
      (kInner : ℝ) *
        ((kCov : ℝ) * (X.card : ℝ) ^ 3 * ((d : ℝ) + 1) +
         (X.card : ℝ) * (d : ℝ) * ((Nat.log 2 X.card : ℝ) + 2) +
         2 * (kCov : ℝ) * (X.card : ℝ) ^ (1 + 1 / (kCov : ℝ)) * (d : ℝ) +
         2 * (kCov : ℝ) * (mRep : ℝ) * B * (X.card : ℝ) ^ (α + 1 / (kCov : ℝ))) := by
  dsimp only
  rw [buildMazurChain_def, buildMazurChainN, ConcreteANN.preprocTime_mazurCoverChain]
  push_cast
  have hinit_le :
      ((buildRepeatAmplify c₀ r hX.choose (innerReps (innerSteps c₀))
        buildInit ω.1).preprocTime : ℝ) ≤ (innerReps (innerSteps c₀) : ℝ) * (P_init : ℝ) := by
    exact_mod_cast preprocTime_buildRepeatAmplify_le c₀ r hX.choose (innerReps (innerSteps c₀))
      buildInit P_init hP_init ω.1
  have hlayers_le := chainLayer_sum_real_le ht htp kCov hkCov hc₀ hcT hr X hX
    (innerSteps c₀) (innerReps (innerSteps c₀)) buildLower ω.2
    (fun x ↦ kCov * x.1.size ^ 3 * (d + 1) + x.1.size * d * (x.1.height + 1) +
      (x.2.map fun (_, _, s) ↦ d + s.preprocTime).sum)
    ((kCov : ℝ) * (X.card : ℝ) ^ 3 * ((d : ℝ) + 1) +
      (X.card : ℝ) * (d : ℝ) * ((Nat.log 2 X.card : ℝ) + 2) +
      2 * (kCov : ℝ) * (X.card : ℝ) ^ (1 + 1 / (kCov : ℝ)) * (d : ℝ) +
      2 * (kCov : ℝ) * (innerReps (innerSteps c₀) : ℝ) * B * (X.card : ℝ) ^ (α + 1 / (kCov : ℝ)))
    fun j ↦ by
      push_cast
      have hptrs_sz : (chainLayer ht htp kCov hkCov hc₀ hcT hr X hX (innerReps (innerSteps c₀))
          buildLower j.val (ω.2 j)).1.size = X.card :=
        buildMazurLayer_ptrs_size X _ _ r _ _
          (chainCover_spec ht htp kCov hkCov hc₀ hcT hr X hX j.val).1 _
      have hptrs_ht : ((chainLayer ht htp kCov hkCov hc₀ hcT hr X hX (innerReps (innerSteps c₀))
          buildLower j.val (ω.2 j)).1.height : ℝ) ≤ (Nat.log 2 X.card : ℝ) + 1 := by
        have hnat : (chainLayer ht htp kCov hkCov hc₀ hcT hr X hX (innerReps (innerSteps c₀))
            buildLower j.val (ω.2 j)).1.height ≤ Nat.log 2 X.card + 1 :=
          buildMazurLayer_ptrs_height_le X _ _ r _ _
            (chainCover_spec ht htp kCov hkCov hc₀ hcT hr X hX j.val).1 _
        exact_mod_cast hnat
      rw [hptrs_sz]
      have hht_mul : (X.card : ℝ) * (d : ℝ) *
          (((chainLayer ht htp kCov hkCov hc₀ hcT hr X hX (innerReps (innerSteps c₀))
            buildLower j.val (ω.2 j)).1.height : ℝ) + 1) ≤
          (X.card : ℝ) * (d : ℝ) * ((Nat.log 2 X.card : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hcls := chainLayer_cluster_rpow_le ht htp kCov hkCov hc₀ hcT hr X hX
        (innerReps (innerSteps c₀)) buildLower j.val (ω.2 j)
        ConcreteANN.preprocTime 0 le_rfl hB hα
        (fun y₀ b ↦ by
          rw [preprocTime_buildRepeatAmplify]; push_cast; rw [List.map_map, zero_add]; rfl)
        hP_lower (fun x ↦ d + x.2.2.preprocTime) (d : ℝ) (Nat.cast_nonneg d)
        (fun u ↦ by push_cast; linarith)
      rw [add_zero] at hcls
      linarith
  linarith

/-- Query time bound for `buildMazurChain`: each of the `innerSteps c₀` layers performs one
balanced BST lookup of height at most $\lfloor \log_2 |X| \rfloor + 1$, two $O(d)$ Mazur-map
evaluations, and `innerReps (innerSteps c₀)` queries to a lower-exponent sub-ANN. -/
theorem queryTime_buildMazurChain_le
    (buildInit : Ω_init → ConcreteANN d)
    (buildLower : ∀ (Y : Finset (LpSpace t d)), Y.Nonempty → Y.card ≤ X.card →
      Ω_lower → ConcreteANN d)
    (T_init T_lower : ℕ) (hT_init : ∀ ω, (buildInit ω).queryTime ≤ T_init)
    (hT_lower : ∀ (Y : Finset (LpSpace t d)) (hY : Y.Nonempty) (hle : Y.card ≤ X.card)
      (ω : Ω_lower), (buildLower Y hY hle ω).queryTime ≤ T_lower)
    (ω : MazurChainSpace Ω_init Ω_lower (innerSteps c₀) (innerReps (innerSteps c₀))) :
    let kInner := innerSteps c₀; let mRep := innerReps kInner
    (buildMazurChain ht htp kCov hkCov hc₀ hcT hr X hX buildInit buildLower ω).queryTime ≤
      mRep * (T_init + d + 1) +
      kInner * (d * (Nat.log 2 X.card + 2) + 2 * d + mRep * (T_lower + d + 1)) := by
  dsimp only
  rw [buildMazurChain_def, buildMazurChainN, ConcreteANN.queryTime_mazurCoverChain, List.map_map]
  have hinit_le := queryTime_buildRepeatAmplify_le c₀ r hX.choose (innerReps (innerSteps c₀))
    buildInit T_init hT_init ω.1
  have hsum :
      (((List.finRange (innerSteps c₀)).map
        ((fun x : KeyTree (Lex (Fin d → ℝ)) ℕ × List ((Fin d → ℝ) × ℝ × ConcreteANN d) ↦
          d * (x.1.height + 1) + 2 * d + (x.2.map fun (_, _, s) ↦ s.queryTime).foldl max 0) ∘
        fun j ↦ chainLayer ht htp kCov hkCov hc₀ hcT hr X hX (innerReps (innerSteps c₀))
          buildLower j.val (ω.2 j))).sum) ≤
      innerSteps c₀ *
        (d * (Nat.log 2 X.card + 2) + 2 * d + innerReps (innerSteps c₀) * (T_lower + d + 1)) := by
    refine (list_sum_map_nat_le_mul (List.finRange (innerSteps c₀)) _ _ fun j _ ↦ ?_).trans_eq
      (by rw [List.length_finRange])
    dsimp only [Function.comp_apply]
    have hht : (chainLayer ht htp kCov hkCov hc₀ hcT hr X hX (innerReps (innerSteps c₀))
        buildLower j.val (ω.2 j)).1.height ≤ Nat.log 2 X.card + 1 :=
      buildMazurLayer_ptrs_height_le X _ _ r _ _
        (chainCover_spec ht htp kCov hkCov hc₀ hcT hr X hX j.val).1 _
    have hmax : ((chainLayer ht htp kCov hkCov hc₀ hcT hr X hX (innerReps (innerSteps c₀))
        buildLower j.val (ω.2 j)).2.map fun x ↦ x.2.2.queryTime).foldl max 0 ≤
        innerReps (innerSteps c₀) * (T_lower + d + 1) := by
      refine list_foldl_max_le _ 0 _ (Nat.zero_le _) fun qtime hqtime ↦ ?_
      rw [chainLayer, buildMazurLayer_snd, List.map_map] at hqtime
      obtain ⟨S, hS_list, rfl⟩ := List.mem_map.mp hqtime
      dsimp only [Function.comp_apply]
      rw [chainSub_of_mem ht htp kCov hkCov hc₀ hcT hr X hX (innerReps (innerSteps c₀))
        buildLower j.val (ω.2 j) (Finset.mem_toList.mp hS_list)]
      exact queryTime_buildRepeatAmplify_le cT r _ _ _ T_lower (hT_lower _ _ _) (ω.2 j)
    have hd_mul := Nat.mul_le_mul_left d (Nat.add_le_add_right hht 1)
    exact Nat.add_le_add (Nat.add_le_add_right hd_mul (2 * d)) hmax
  exact Nat.add_le_add hinit_le hsum

end Chain

/-! ### 5. Section 3 Overview Recurrences (`Overviews.tex:6-46`) -/

/-- Bartal--Gottlieb (2019) approximation recurrence (`Overviews.tex:6-33`): with $t = 2$,
$\beta = 1$, $c_2 = 2$, and $p > 2$, iterating `innerApproxSeq` for
$k = \lceil \frac{p}{2} \log_2 \log_2 c_0 \rceil$ steps yields approximation at most $2^{3 p}$. -/
theorem bg19_approx_recurrence {p c₀ : ℝ} (hp : 2 < p) (hc₀ : 2 ≤ c₀) :
    let k := Nat.ceil ((p / 2) * Real.logb 2 (Real.logb 2 c₀))
    innerApproxSeq p 2 1 c₀ 2 k ≤ 2 ^ (3 * p) := by
  dsimp only
  set k : ℕ := Nat.ceil ((p / 2) * Real.logb 2 (Real.logb 2 c₀))
  have hp0 : 0 < p := by linarith
  have hc₀_pos : 0 < c₀ := by linarith
  have hc₀1 : 1 ≤ c₀ := by linarith
  have hlin : ∀ i : ℕ, 4 * (1 : ℝ) * innerApproxSeq p 2 1 c₀ 2 i + 2 ≤
      6 * innerApproxSeq p 2 1 c₀ 2 i := fun i ↦ by
    have := innerApproxSeq_ge_one (by norm_num : (1 : ℝ) ≤ 2) hp le_rfl hc₀1
      (by norm_num : (1 : ℝ) ≤ 2) i; linarith
  have hgen := innerApproxSeq_le_general (by norm_num : (1 : ℝ) ≤ 2) hp le_rfl hc₀1
    (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) ≤ 6) hlin k
  set θ : ℝ := 1 - 2 / p; set F : ℝ := (p / 2) * 2 * (6 : ℝ) ^ (p / 2 - 1)
  have hθ_nn : 0 ≤ θ := sub_nonneg.mpr ((div_le_one hp0).mpr hp.le)
  have hF_eq : F = p * (6 : ℝ) ^ (p / 2 - 1) := by dsimp [F]; ring
  have hF_ge1 : 1 ≤ F := by
    rw [hF_eq]; have := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 6) (by linarith : 0 ≤ p / 2 - 1)
    nlinarith
  have hlog2_lt1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog2_gt : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 c₀ := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact (Real.logb_le_logb (by norm_num) (by norm_num) hc₀_pos).mpr hc₀
  have hlog_pos : 0 < Real.logb 2 c₀ := lt_of_lt_of_le zero_lt_one hlog_ge1
  have hlog_nn : 0 ≤ Real.logb 2 (Real.logb 2 c₀) := Real.logb_nonneg (by norm_num) hlog_ge1
  have hnat_le_logb : Real.log (Real.logb 2 c₀) ≤ Real.logb 2 (Real.logb 2 c₀) := by
    have h1 : Real.log (Real.logb 2 c₀) = Real.log 2 * Real.logb 2 (Real.logb 2 c₀) := by
      change Real.log (Real.logb 2 c₀) = Real.log 2 * (Real.log (Real.logb 2 c₀) / Real.log 2)
      rw [mul_div_cancel₀ _ (by linarith : Real.log 2 ≠ 0)]
    rw [h1]; nlinarith
  have h2kp : Real.log (Real.logb 2 c₀) ≤ (2 / p) * (k : ℝ) := by
    calc Real.log (Real.logb 2 c₀) ≤ Real.logb 2 (Real.logb 2 c₀) := hnat_le_logb
      _ = (2 / p) * ((p / 2) * Real.logb 2 (Real.logb 2 c₀)) := by field_simp [hp0.ne']
      _ ≤ (2 / p) * (k : ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
  have hθ_pow : θ ^ k ≤ 1 / Real.logb 2 c₀ := by
    calc θ ^ k ≤ (Real.exp (-(2 / p))) ^ k :=
          pow_le_pow_left₀ hθ_nn (by linarith [Real.add_one_le_exp (-(2 / p))]) k
      _ = Real.exp (-((2 / p) * (k : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log (Real.logb 2 c₀)) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / Real.logb 2 c₀ := by rw [Real.exp_neg, Real.exp_log hlog_pos, one_div]
  have hc₀_pow : c₀ ^ (θ ^ k) ≤ 2 := by
    have hexp_le : Real.logb 2 c₀ * θ ^ k ≤ 1 :=
      (mul_le_mul_of_nonneg_left hθ_pow hlog_pos.le).trans_eq (mul_one_div_cancel hlog_pos.ne')
    calc c₀ ^ (θ ^ k) = ((2 : ℝ) ^ Real.logb 2 c₀) ^ (θ ^ k) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hc₀_pos]
      _ = (2 : ℝ) ^ (Real.logb 2 c₀ * θ ^ k) :=
          (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = 2 := Real.rpow_one 2
  have hp3_le : p / 3 ≤ (2 : ℝ) ^ p := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have hpl : p / 2 < p * Real.log 2 := by nlinarith
    linarith [Real.add_one_le_exp (p * Real.log 2)]
  have h2F_le : 2 * F ≤ (2 : ℝ) ^ (3 * p) := by
    have h6split : (6 : ℝ) ^ (p / 2 - 1) = (6 : ℝ) ^ (p / 2) / 6 := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 6), Real.rpow_one]
    have h6le : (6 : ℝ) ^ (p / 2) ≤ (2 : ℝ) ^ (3 * p / 2) := by
      calc (6 : ℝ) ^ (p / 2) ≤ (8 : ℝ) ^ (p / 2) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith)
        _ = ((2 : ℝ) ^ (3 : ℝ)) ^ (p / 2) := by norm_num
        _ = (2 : ℝ) ^ (3 * p / 2) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    calc 2 * F = (p / 3) * (6 : ℝ) ^ (p / 2) := by rw [hF_eq, h6split]; ring
      _ ≤ (2 : ℝ) ^ p * (2 : ℝ) ^ (3 * p / 2) :=
          mul_le_mul hp3_le h6le (Real.rpow_nonneg (by norm_num) _) (by positivity)
      _ = (2 : ℝ) ^ (p + 3 * p / 2) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ ≤ (2 : ℝ) ^ (3 * p) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hF_pow : F ^ (1 - θ ^ k) ≤ F :=
    (Real.rpow_le_rpow_of_exponent_le hF_ge1 (by linarith [pow_nonneg hθ_nn k])).trans_eq
      (Real.rpow_one F)
  calc innerApproxSeq p 2 1 c₀ 2 k ≤ F ^ (1 - θ ^ k) * c₀ ^ (θ ^ k) := hgen
    _ ≤ F * 2 := mul_le_mul hF_pow hc₀_pow (Real.rpow_nonneg (by linarith) _) (by linarith)
    _ = 2 * F := by ring
    _ ≤ 2 ^ (3 * p) := h2F_le

/-- Single outer-level KPS25 approximation step (`Overviews.tex:34-46`): for $t = p / 2$,
$\beta = 1$, $p \ge 2$, $c_0 \ge 2$, $c_t \ge 1$, the inner chain multiplies the approximation by
at most $20$. -/
theorem kps25_single_level_approx {p c₀ cT : ℝ} (hp : 2 ≤ p) (hc₀ : 2 ≤ c₀) (hcT : 1 ≤ cT) :
    innerApproxSeq p (p / 2) 1 c₀ cT (innerSteps c₀) ≤ 20 * cT := by
  have hp0 : 0 < p := by linarith
  have ht1 : 1 ≤ p / 2 := by linarith
  have htp : p / 2 < p := by linarith
  have hc₀1 : 1 ≤ c₀ := by linarith
  have hdiv1 : p / (p / 2) = 2 := by field_simp [hp0.ne']
  have hdiv2 : (p / 2) / p = 1 / 2 := by field_simp [hp0.ne']
  have hge2 : ∀ i : ℕ, 2 ≤ innerApproxSeq p (p / 2) 1 c₀ cT i := fun i ↦ by
    cases i with
    | zero => rw [innerApproxSeq_zero]; exact hc₀
    | succ i =>
      rw [innerApproxSeq_succ, mazurStepApprox_def, hdiv1, hdiv2,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      have hci := innerApproxSeq_ge_one ht1 htp le_rfl hc₀1 hcT i
      have hm1 : (2 : ℝ) ^ (1 / 2 : ℝ) * cT ^ (1 / 2 : ℝ) = (2 * cT) ^ (1 / 2 : ℝ) :=
        (Real.mul_rpow (by norm_num) (by linarith)).symm
      have hm2 : (2 * cT) ^ (1 / 2 : ℝ) *
            (4 * 1 * innerApproxSeq p (p / 2) 1 c₀ cT i + 2) ^ (1 / 2 : ℝ) =
          (2 * cT * (4 * 1 * innerApproxSeq p (p / 2) 1 c₀ cT i + 2)) ^ (1 / 2 : ℝ) :=
        (Real.mul_rpow (by positivity) (by nlinarith)).symm
      have h4 : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      rw [hm1, hm2]
      exact (le_of_eq h4).trans (Real.rpow_le_rpow (by norm_num) (by nlinarith) (by norm_num))
  have hgen := innerApproxSeq_le_general ht1 htp le_rfl hc₀1 hcT
    (by norm_num : (1 : ℝ) ≤ 5) (fun i ↦ by linarith [hge2 i]) (innerSteps c₀)
  have hF_eq : p / (p / 2) * cT * (5 : ℝ) ^ (p / (p / 2) - 1) = 10 * cT := by
    rw [hdiv1]; norm_num; ring
  rw [hF_eq, show (1 : ℝ) - (p / 2) / p = 1 / 2 by rw [hdiv2]; norm_num] at hgen
  have hF_pow : (10 * cT) ^ (1 - (1 / 2 : ℝ) ^ innerSteps c₀) ≤ 10 * cT :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (innerSteps c₀)])).trans_eq
      (Real.rpow_one _)
  calc innerApproxSeq p (p / 2) 1 c₀ cT (innerSteps c₀)
        ≤ (10 * cT) ^ (1 - (1 / 2 : ℝ) ^ innerSteps c₀) *
          c₀ ^ ((1 / 2 : ℝ) ^ innerSteps c₀) := hgen
    _ ≤ (10 * cT) * 2 :=
        mul_le_mul hF_pow (innerSteps_bound hc₀) (Real.rpow_nonneg (by linarith) _) (by linarith)
    _ = 20 * cT := by ring

/-- KPS25 outer-level approximation and space recurrence (`Overviews.tex:34-46`): halving the
exponent $t = p / 2$ across $L$ outer levels with $2^L \le p$ multiplies the approximation by at
most $20$ per level (yielding $\le 2 \cdot 20^L \le 2 p^5$) and multiplies per-point ball space by
$n$ per level (yielding $\le n^L S_0$). -/
theorem kps25_approx_space_recurrence {p c₀ S₀ : ℝ} {L n : ℕ}
    (hc₀ : 2 ≤ c₀) (hL : (2 : ℝ) ^ L ≤ p) (approx space : ℕ → ℝ)
    (happrox0 : approx 0 ≤ 2) (happrox1 : ∀ l, 1 ≤ approx l)
    (happrox_step : ∀ l, ∃ q : ℝ, 2 ≤ q ∧
      approx (l + 1) ≤ innerApproxSeq q (q / 2) 1 c₀ (approx l) (innerSteps c₀))
    (hspace0 : space 0 ≤ S₀) (hspace_step : ∀ l, space (l + 1) ≤ (n : ℝ) * space l) :
    approx L ≤ 2 * (20 : ℝ) ^ L ∧
    2 * (20 : ℝ) ^ L ≤ 2 * p ^ 5 ∧
    space L ≤ (n : ℝ) ^ L * S₀ := by
  have happrox_le : ∀ l : ℕ, approx l ≤ 2 * (20 : ℝ) ^ l := fun l ↦ by
    induction l with
    | zero => simpa using happrox0
    | succ l ih =>
      obtain ⟨q, hq, hstep⟩ := happrox_step l
      calc approx (l + 1) ≤ 20 * approx l :=
            hstep.trans (kps25_single_level_approx hq hc₀ (happrox1 l))
        _ ≤ 20 * (2 * (20 : ℝ) ^ l) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = 2 * (20 : ℝ) ^ (l + 1) := by rw [pow_succ]; ring
  have h20_le : 2 * (20 : ℝ) ^ L ≤ 2 * p ^ 5 := by
    have hpow : (20 : ℝ) ^ L ≤ p ^ 5 := by
      calc (20 : ℝ) ^ L ≤ ((2 : ℝ) ^ 5) ^ L := pow_le_pow_left₀ (by norm_num) (by norm_num) L
        _ = ((2 : ℝ) ^ L) ^ 5 := by rw [← pow_mul, mul_comm 5 L, pow_mul]
        _ ≤ p ^ 5 := pow_le_pow_left₀ (by positivity) hL 5
    linarith
  have hspace_le : ∀ l : ℕ, space l ≤ (n : ℝ) ^ l * S₀ := fun l ↦ by
    induction l with
    | zero => simpa using hspace0
    | succ l ih =>
      calc space (l + 1) ≤ (n : ℝ) * space l := hspace_step l
        _ ≤ (n : ℝ) * ((n : ℝ) ^ l * S₀) := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg n)
        _ = (n : ℝ) ^ (l + 1) * S₀ := by rw [pow_succ]; ring
  exact ⟨happrox_le L, h20_le, hspace_le L⟩

end Papers.arxiv_2603_21148
