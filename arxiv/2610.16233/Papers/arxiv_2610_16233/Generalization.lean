module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gengze Xu, Anxin Guo, Yifei Hu, Xiangyu Wu,
   Yong Liu, Ziqiao Wang, "Learning Rules, Memorizing Facts: An Information-Theoretic View of
   Hallucination", arXiv:2610.16233 (v1), https://arxiv.org/abs/2610.16233v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Serfling
public import Papers.arxiv_2610_16233.RandomCoordinateGen
public import TauCeti.InformationTheory.KullbackLeibler.Variational

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Uniform

/-!
# Global Evaluated CMI Generalization Bounds, Balanced Specialization, and Domain Witness

This module re-exports `RandomCoordinateGen` (and transitively `GeneralizationRisks`) and proves
the global Serfling–Donsker–Varadhan evaluated-CMI generalization bound, its inverted eCMI and
selector-CMI lower bounds used in the joint information-budget analysis, the balanced $N = 2n$
specialization and pair-collision selector distinction, and a concrete non-degenerate
intended-domain witness with exact expected generalization error $1/4$ and strictly positive
random-coordinate and global evaluated CMI for *Learning Rules, Memorizing Facts: An
Information-Theoretic View of Hallucination* (`arXiv:2610.16233v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_16233.abs_expectedGenErrorRV_le_min_globalEvaluatedCMI`,
  `Papers.arxiv_2610_16233.abs_expectedGenError_supersample_le_min_globalEvaluatedCMI`,
  `Papers.arxiv_2610_16233.mul_sq_expectedGenErrorRV_le_globalEvaluatedCMIReal`,
  `Papers.arxiv_2610_16233.mul_sq_expectedGenErrorRV_le_selectorCMIReal`:
  global evaluated-CMI generalization bound via without-replacement Serfling MGF bounds and the
  Donsker–Varadhan variational inequality, together with inverted quadratic lower bounds on
  $\mathrm{eCMI}^\ell_\rho$ and $I(W; K \mid \tilde Z)$.
* `Papers.arxiv_2610_16233.abs_expectedGenErrorRV_le_balanced_ecmi`,
  `Papers.arxiv_2610_16233.uniformSelectorMeasure_four_two_same_pair_pos`:
  balanced $N = 2n$ specialization $|\mathcal{E}| \le \sqrt{2 \mathrm{eCMI}^\ell_{1/2} / n}$ and
  pair-collision distinction for `uniformSelectorMeasure 4 2`.
* `Papers.arxiv_2610_16233.exists_nontrivial_generalization_witness`:
  concrete non-degenerate intended-domain witness (`N = 2`, `n = 1`, binary observations and
  outputs, 0-1 loss) with exact generalization gap $\mathcal{E}(\mathcal{A}) = 1 / 4$ and strictly
  positive random-coordinate and global evaluated CMI.

## Source correspondence

* `CMI_framework.tex` (`\label{thm:global-ecmi}`, Lines 30–42):
  `abs_expectedGenErrorRV_le_min_globalEvaluatedCMI`,
  `abs_expectedGenError_supersample_le_min_globalEvaluatedCMI`.
* `Appendix.tex` (`\label{rem:existing-cmi-bounds}`,
  Lines 219–292, 505–540):
  global Serfling–DV proof, inverted lower bounds
  `mul_sq_expectedGenErrorRV_le_globalEvaluatedCMIReal` and
  `mul_sq_expectedGenErrorRV_le_selectorCMIReal`, balanced $N = 2n$ specialization
  `abs_expectedGenErrorRV_le_balanced_ecmi`, and `uniformSelectorMeasure_four_two_same_pair_pos`.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2610_16233

/-! ### 1. Global evaluated CMI bound via Serfling MGF and Donsker–Varadhan -/

section GlobalBound

variable {Ω W Z : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace Z]

private noncomputable def gapFn {N n : ℕ} (t : Fin N → ℝ) (u : Selector N n) : ℝ :=
  ((∑ i ∈ (u : Finset (Fin N))ᶜ, t i) / ((N - n : ℕ) : ℝ)) -
    ((∑ i ∈ (u : Finset (Fin N)), t i) / (n : ℝ))

private lemma gapFn_eq_selected {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N)
    (t : Fin N → ℝ) (u : Selector N n) :
    gapFn t u =
      ((N : ℝ) / ((N - n : ℕ) : ℝ) / (n : ℝ)) *
        ((∑ i : Fin N, t i) * ((n : ℝ) / (N : ℝ)) - ∑ i ∈ (u : Finset (Fin N)), t i) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : ((N - n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hnN).ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_cast : (N : ℝ) = (n : ℝ) + ((N - n : ℕ) : ℝ) := by
    rw [← Nat.cast_add, Nat.add_sub_cancel' hnN.le]
  have hsplit : ∑ i : Fin N, t i =
      (∑ i ∈ (u : Finset (Fin N)), t i) + (∑ i ∈ (u : Finset (Fin N))ᶜ, t i) :=
    (Finset.sum_add_sum_compl (u : Finset (Fin N)) t).symm
  rw [gapFn, hsplit]
  field_simp [hn0, hm0, hN0]
  rw [hN_cast]
  ring

private lemma gapFn_eq_unselected {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N)
    (t : Fin N → ℝ) (u : Selector N n) :
    gapFn t u =
      ((N : ℝ) / (n : ℝ) / ((N - n : ℕ) : ℝ)) *
        ((∑ i ∈ (u : Finset (Fin N))ᶜ, t i) -
          (∑ i : Fin N, t i) * (((N - n : ℕ) : ℝ) / (N : ℝ))) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm0 : ((N - n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hnN).ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_cast : (N : ℝ) = (n : ℝ) + ((N - n : ℕ) : ℝ) := by
    rw [← Nat.cast_add, Nat.add_sub_cancel' hnN.le]
  have hsplit : ∑ i : Fin N, t i =
      (∑ i ∈ (u : Finset (Fin N)), t i) + (∑ i ∈ (u : Finset (Fin N))ᶜ, t i) :=
    (Finset.sum_add_sum_compl (u : Finset (Fin N)) t).symm
  rw [gapFn, hsplit]
  field_simp [hn0, hm0, hN0]
  rw [hN_cast]
  ring

private lemma uniformSelectorMeasure_integral_eq_powersetCard {N n : ℕ} (hnN : n ≤ N)
    (g : Finset (Fin N) → ℝ) :
    (∫ u : Selector N n, g u.1 ∂(uniformSelectorMeasure N n)) =
      ∫ Q : Finset (Fin N), g Q
        ∂(uniformOn ((Finset.univ : Finset (Fin N)).powersetCard n : Set (Finset (Fin N)))) := by
  have hmap : (uniformSelectorMeasure N n).map Subtype.val =
      uniformOn ((Finset.univ : Finset (Fin N)).powersetCard n : Set (Finset (Fin N))) := by
    rw [map_val_uniformSelectorMeasure hnN, uniformSubsetMeasure_def]
  rw [← hmap, integral_map measurable_subtype_coe.aemeasurable
    (measurable_of_countable g).aestronglyMeasurable]

private lemma map_compl_uniformOn_powersetCard {N n : ℕ} (hnN : n ≤ N) :
    (uniformOn ((Finset.univ : Finset (Fin N)).powersetCard n : Set (Finset (Fin N)))).map
        (fun Q : Finset (Fin N) ↦ Qᶜ) =
      uniformOn ((Finset.univ : Finset (Fin N)).powersetCard (N - n) : Set (Finset (Fin N))) := by
  classical
  let A : Finset (Fin N) := Finset.univ
  have hcompl_mem : ∀ Q ∈ A.powersetCard n, Qᶜ ∈ A.powersetCard (N - n) := fun Q hQ ↦ by
    rw [Finset.mem_powersetCard] at hQ ⊢
    exact ⟨Finset.subset_univ _, by rw [Finset.card_compl, Fintype.card_fin, hQ.2]⟩
  have hcard_eq : (A.powersetCard n).card = (A.powersetCard (N - n)).card := by
    rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      Nat.choose_symm hnN]
  apply Measure.ext
  intro T _
  rw [Measure.map_apply (measurable_of_countable _) (by trivial),
    ← uniformOn_inter_self (A.powersetCard n).finite_toSet,
    ← uniformOn_inter_self (A.powersetCard (N - n)).finite_toSet]
  let T₁ : Finset (Finset (Fin N)) := (A.powersetCard n).filter fun Q ↦ Qᶜ ∈ T
  let T₂ : Finset (Finset (Fin N)) := (A.powersetCard (N - n)).filter fun Q ↦ Q ∈ T
  have h1 : (A.powersetCard n : Set (Finset (Fin N))) ∩ (compl ⁻¹' T) =
      (T₁ : Set (Finset (Fin N))) := by ext Q; simp [T₁]
  have h2 : (A.powersetCard (N - n) : Set (Finset (Fin N))) ∩ T =
      (T₂ : Set (Finset (Fin N))) := by ext Q; simp [T₂]
  have hcard_T : T₁.card = T₂.card := by
    refine Finset.card_bij (fun Q _ ↦ Qᶜ) ?_ ?_ ?_
    · intro Q hQ
      rw [Finset.mem_filter] at hQ ⊢
      exact ⟨hcompl_mem Q hQ.1, hQ.2⟩
    · intro Q₁ _ Q₂ _ h; exact compl_injective h
    · intro R hR
      rw [Finset.mem_filter] at hR
      refine ⟨Rᶜ, Finset.mem_filter.mpr ⟨?_, by simpa only [compl_compl] using hR.2⟩, compl_compl R⟩
      rw [Finset.mem_powersetCard] at hR ⊢
      exact ⟨Finset.subset_univ _, by
        rw [Finset.card_compl, Fintype.card_fin, hR.1.2, Nat.sub_sub_self hnN]⟩
  rw [h1, h2, uniformOn_apply_finset, uniformOn_apply_finset,
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
    hcard_T, hcard_eq]

private lemma serfling_gapFn_mgf_selected {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N)
    {t : Fin N → ℝ} (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) (lam : ℝ) :
    (∫ u : Selector N n, Real.exp (lam * gapFn t u) ∂(uniformSelectorMeasure N n)) ≤
      Real.exp (lam ^ 2 * (N : ℝ) ^ 2 / (8 * (n : ℝ) * ((N - n : ℕ) : ℝ) ^ 2)) := by
  have hcard : n ≤ (Finset.univ : Finset (Fin N)).card := by simp [hnN.le]
  let c : ℝ := (N : ℝ) / ((N - n : ℕ) : ℝ) / (n : ℝ)
  have hmgf := powersetCard_serfling_mgf_le (A := (Finset.univ : Finset (Fin N))) hn hcard
    (x := t) (a := 0) (b := 1) zero_le_one (fun i _ ↦ ht i) (-lam * c)
  have heq :
      (∫ u : Selector N n, Real.exp (lam * gapFn t u) ∂(uniformSelectorMeasure N n)) =
        ∫ Q : Finset (Fin N),
          Real.exp ((-lam * c) * ((∑ i ∈ Q, t i) -
            (n : ℝ) * ((∑ i : Fin N, t i) / ((Finset.univ : Finset (Fin N)).card : ℝ))))
          ∂(uniformOn ((Finset.univ : Finset (Fin N)).powersetCard n : Set (Finset (Fin N)))) := by
    rw [← uniformSelectorMeasure_integral_eq_powersetCard hnN.le]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    congr 1
    rw [gapFn_eq_selected hn hnN t u]
    simp only [Finset.card_univ, Fintype.card_fin]
    dsimp only [c]
    ring
  rw [heq]
  refine hmgf.trans (Real.exp_le_exp.mpr ?_)
  simp only [Finset.card_univ, Fintype.card_fin]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < ((N - n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hnN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hfac_le : 1 - ((n : ℝ) - 1) / (N : ℝ) ≤ 1 := by
    rw [sub_le_self_iff]
    exact div_nonneg (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith) hN_pos.le
  have hle_exp :
      (-lam * c) ^ 2 * (1 - 0) ^ 2 * (n : ℝ) * (1 - ((n : ℝ) - 1) / (N : ℝ)) / 8 ≤
        (-lam * c) ^ 2 * (1 - 0) ^ 2 * (n : ℝ) * 1 / 8 := by
    gcongr
  refine hle_exp.trans_eq ?_
  dsimp only [c]
  field_simp [hn_pos.ne', hm_pos.ne', hN_pos.ne']
  ring

private lemma serfling_gapFn_mgf_unselected {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N)
    {t : Fin N → ℝ} (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1) (lam : ℝ) :
    (∫ u : Selector N n, Real.exp (lam * gapFn t u) ∂(uniformSelectorMeasure N n)) ≤
      Real.exp (lam ^ 2 * (N : ℝ) ^ 2 / (8 * ((N - n : ℕ) : ℝ) * (n : ℝ) ^ 2)) := by
  have hm1 : 1 ≤ N - n := Nat.sub_pos_of_lt hnN
  have hm_card : N - n ≤ (Finset.univ : Finset (Fin N)).card := by simp
  let c : ℝ := (N : ℝ) / (n : ℝ) / ((N - n : ℕ) : ℝ)
  have hmgf := powersetCard_serfling_mgf_le (A := (Finset.univ : Finset (Fin N))) hm1 hm_card
    (x := t) (a := 0) (b := 1) zero_le_one (fun i _ ↦ ht i) (lam * c)
  have hmap :
      (uniformSelectorMeasure N n).map (fun u : Selector N n ↦ (u.1)ᶜ) =
        uniformOn ((Finset.univ : Finset (Fin N)).powersetCard (N - n) : Set (Finset (Fin N))) := by
    have hcomp : (fun u : Selector N n ↦ (u.1)ᶜ) = (compl : Finset (Fin N) → Finset (Fin N)) ∘
        Subtype.val := rfl
    rw [hcomp, ← Measure.map_map (measurable_of_countable _) measurable_subtype_coe,
      map_val_uniformSelectorMeasure hnN.le, uniformSubsetMeasure_def,
      map_compl_uniformOn_powersetCard hnN.le]
  have heq :
      (∫ u : Selector N n, Real.exp (lam * gapFn t u) ∂(uniformSelectorMeasure N n)) =
        ∫ Q : Finset (Fin N),
          Real.exp ((lam * c) * ((∑ i ∈ Q, t i) -
            ((N - n : ℕ) : ℝ) * ((∑ i : Fin N, t i) / ((Finset.univ : Finset (Fin N)).card : ℝ))))
          ∂(uniformOn ((Finset.univ : Finset (Fin N)).powersetCard (N - n) :
            Set (Finset (Fin N)))) := by
    rw [← hmap, integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    congr 1
    rw [gapFn_eq_unselected hn hnN t u]
    simp only [Finset.card_univ, Fintype.card_fin]
    dsimp only [c]
    ring
  rw [heq]
  refine hmgf.trans (Real.exp_le_exp.mpr ?_)
  simp only [Finset.card_univ, Fintype.card_fin]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < ((N - n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hnN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hfac_le : 1 - (((N - n : ℕ) : ℝ) - 1) / (N : ℝ) ≤ 1 := by
    rw [sub_le_self_iff]
    exact div_nonneg (by have : (1 : ℝ) ≤ ((N - n : ℕ) : ℝ) := Nat.one_le_cast.mpr hm1; linarith)
      hN_pos.le
  have hle_exp :
      (lam * c) ^ 2 * (1 - 0) ^ 2 * ((N - n : ℕ) : ℝ) *
          (1 - (((N - n : ℕ) : ℝ) - 1) / (N : ℝ)) / 8 ≤
        (lam * c) ^ 2 * (1 - 0) ^ 2 * ((N - n : ℕ) : ℝ) * 1 / 8 := by
    gcongr
  refine hle_exp.trans_eq ?_
  dsimp only [c]
  field_simp [hn_pos.ne', hm_pos.ne', hN_pos.ne']
  ring

private lemma abs_condExpect_gap_le_of_mgf {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N)
    {ℓ : W → Z → ℝ} (hℓm : Measurable (Function.uncurry ℓ))
    (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    {W_rv : Ω → W} {U_rv : Ω → Selector N n} {Z_tilde : Ω → (Fin N → Z)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P)
    (hind : U_rv ⟂ᵢ[P] Z_tilde) (hlawU : P.map U_rv = uniformSelectorMeasure N n)
    {c : ℝ} (hc_pos : 0 < c)
    (hmgf : ∀ {t : Fin N → ℝ}, (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) → ∀ lam : ℝ,
      (∫ u : Selector N n, Real.exp (lam * gapFn t u) ∂(uniformSelectorMeasure N n)) ≤
        Real.exp (lam ^ 2 * c / 4)) :
    let _ : Nonempty (Selector N n) := Selector.nonempty_of_le hnN.le
    |expectedGenErrorRV ℓ W_rv U_rv Z_tilde P| ≤
      Real.sqrt (c * globalEvaluatedCMIReal ℓ W_rv U_rv Z_tilde P) := by
  have : Nonempty (Selector N n) := Selector.nonempty_of_le hnN.le
  have : IsProbabilityMeasure (uniformSelectorMeasure N n) :=
    isProbabilityMeasure_uniformSelectorMeasure hnN.le
  let T_rv : Ω → (Fin N → ℝ) := evalOutputs ℓ W_rv Z_tilde
  have hT : AEMeasurable T_rv P := aemeasurable_evalOutputs hℓm hW hZ
  have hsupp_T : ∀ ω, ∀ i, T_rv ω i ∈ Set.Icc (0 : ℝ) 1 := fun ω i ↦ by
    dsimp [T_rv]; rw [evalOutputs_apply]; exact hℓ _ _
  have hgap_mem : ∀ (t : Fin N → ℝ) (u : Selector N n), (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) →
      gapFn t u ∈ Set.Icc (-1 : ℝ) 1 := fun t u ht ↦ by
    have h1 : (∑ i ∈ (u : Finset (Fin N))ᶜ, t i) / ((N - n : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      have hm_pos : (0 : ℝ) < ((N - n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hnN)
      refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (ht i).1) hm_pos.le,
        (div_le_one hm_pos).mpr ?_⟩
      calc ∑ i ∈ (u : Finset (Fin N))ᶜ, t i
          ≤ ∑ _i ∈ (u : Finset (Fin N))ᶜ, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (ht i).2
        _ = ((N - n : ℕ) : ℝ) := by simp [Finset.card_compl, u.card_val]
    have h2 : (∑ i ∈ (u : Finset (Fin N)), t i) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      refine ⟨div_nonneg (Finset.sum_nonneg fun i _ ↦ (ht i).1) hn_pos.le,
        (div_le_one hn_pos).mpr ?_⟩
      calc ∑ i ∈ (u : Finset (Fin N)), t i
          ≤ ∑ _i ∈ (u : Finset (Fin N)), (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (ht i).2
        _ = (n : ℝ) := by simp [u.card_val]
    rw [gapFn]
    exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hgap_meas : Measurable (fun p : (Fin N → ℝ) × Selector N n ↦ gapFn p.1 p.2) := by
    have heq : (fun p : (Fin N → ℝ) × Selector N n ↦ gapFn p.1 p.2) =
        fun p ↦ (∑ i : Fin N, (if membershipIndicator i p.2 then (0 : ℝ) else 1) * p.1 i) /
            ((N - n : ℕ) : ℝ) -
          (∑ i : Fin N, (if membershipIndicator i p.2 then (1 : ℝ) else 0) * p.1 i) / (n : ℝ) := by
      ext ⟨t, u⟩
      rw [gapFn]
      congr 1
      · congr 1
        have h1 : ∑ i ∈ (u : Finset (Fin N))ᶜ, t i =
            ∑ i ∈ Finset.univ, if i ∈ (u : Finset (Fin N))ᶜ then t i else 0 := by
          rw [← Finset.sum_filter]; congr 1; ext i; simp
        rw [h1]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ (u : Finset (Fin N)) <;> simp [membershipIndicator_def, hi]
      · congr 1
        have h1 : ∑ i ∈ (u : Finset (Fin N)), t i =
            ∑ i ∈ Finset.univ, if i ∈ (u : Finset (Fin N)) then t i else 0 := by
          rw [← Finset.sum_filter]; congr 1; ext i; simp
        rw [h1]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ (u : Finset (Fin N)) <;> simp [membershipIndicator_def, hi]
    rw [heq]
    refine (Measurable.div_const (Finset.measurable_sum _ fun i _ ↦ ?_) _).sub
      (Measurable.div_const (Finset.measurable_sum _ fun i _ ↦ ?_) _)
    · exact ((measurable_of_countable (fun u : Selector N n ↦
          if membershipIndicator i u then (0 : ℝ) else 1)).comp measurable_snd).mul
        ((measurable_pi_apply i).comp measurable_fst)
    · exact ((measurable_of_countable (fun u : Selector N n ↦
          if membershipIndicator i u then (1 : ℝ) else 0)).comp measurable_snd).mul
        ((measurable_pi_apply i).comp measurable_fst)
  let κ_joint := condDistrib (fun ω ↦ (T_rv ω, U_rv ω)) Z_tilde P
  let κ_T := condDistrib T_rv Z_tilde P
  let κ_U := condDistrib U_rv Z_tilde P
  have : IsProbabilityMeasure (P.map Z_tilde) :=
    (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  have hcond_U_const :
      κ_U =ᵐ[P.map Z_tilde] Kernel.const (Fin N → Z) (uniformSelectorMeasure N n) := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hZ hU ?_
    have hmap_ind := hind.symm.map_prod_eq_prod_map_map hZ hU
    rwa [hlawU, ← Measure.compProd_const] at hmap_ind
  have hset_box : MeasurableSet {t : Fin N → ℝ | ∀ i, t i ∈ Set.Icc (0 : ℝ) 1} := by
    have heq : {t : Fin N → ℝ | ∀ i, t i ∈ Set.Icc (0 : ℝ) 1} =
        Set.univ.pi (fun _ : Fin N ↦ Set.Icc (0 : ℝ) 1) := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    rw [heq]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hsupp_κT : ∀ᵐ z ∂(P.map Z_tilde), ∀ᵐ t ∂(κ_T z), ∀ i, t i ∈ Set.Icc (0 : ℝ) 1 := by
    have hae_map : ∀ᵐ t ∂(P.map T_rv), ∀ i, t i ∈ Set.Icc (0 : ℝ) 1 :=
      (ae_map_iff hT hset_box).mpr (Eventually.of_forall hsupp_T)
    have hsnd : (P.map Z_tilde ⊗ₘ κ_T).snd = P.map T_rv := by
      rw [compProd_map_condDistrib hZ hT, Measure.snd_map_prodMk₀ hZ hT]
    have hae_cp : ∀ᵐ p ∂(P.map Z_tilde ⊗ₘ κ_T), ∀ i, p.2 i ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_iff]
      change (P.map Z_tilde ⊗ₘ κ_T)
        (Prod.snd ⁻¹' ({t : Fin N → ℝ | ∀ i, t i ∈ Set.Icc (0 : ℝ) 1}ᶜ)) = 0
      rw [← Measure.snd_apply hset_box.compl, hsnd]
      exact ae_iff.mp hae_map
    exact Measure.ae_ae_of_ae_compProd hae_cp
  have hsupp_κJ : ∀ᵐ z ∂(P.map Z_tilde),
      ∀ᵐ p ∂(κ_joint z), ∀ i, p.1 i ∈ Set.Icc (0 : ℝ) 1 := by
    have hset : MeasurableSet {p : (Fin N → ℝ) × Selector N n | ∀ i, p.1 i ∈ Set.Icc (0 : ℝ) 1} :=
      hset_box.preimage measurable_fst
    have hae_map : ∀ᵐ p ∂(P.map (fun ω ↦ (T_rv ω, U_rv ω))), ∀ i, p.1 i ∈ Set.Icc (0 : ℝ) 1 :=
      (ae_map_iff (hT.prodMk hU) hset).mpr (Eventually.of_forall hsupp_T)
    have hsnd : (P.map Z_tilde ⊗ₘ κ_joint).snd = P.map (fun ω ↦ (T_rv ω, U_rv ω)) := by
      rw [compProd_map_condDistrib hZ (hT.prodMk hU), Measure.snd_map_prodMk₀ hZ (hT.prodMk hU)]
    have hae_cp : ∀ᵐ q ∂(P.map Z_tilde ⊗ₘ κ_joint), ∀ i, q.2.1 i ∈ Set.Icc (0 : ℝ) 1 := by
      rw [ae_iff]
      change (P.map Z_tilde ⊗ₘ κ_joint) (Prod.snd ⁻¹'
        ({p : (Fin N → ℝ) × Selector N n | ∀ i, p.1 i ∈ Set.Icc (0 : ℝ) 1}ᶜ)) = 0
      rw [← Measure.snd_apply hset.compl, hsnd]
      exact ae_iff.mp hae_map
    exact Measure.ae_ae_of_ae_compProd hae_cp
  let κ_prod : Kernel (Fin N → Z) ((Fin N → ℝ) × Selector N n) :=
    κ_T ×ₖ Kernel.const (Fin N → Z) (uniformSelectorMeasure N n)
  have hmeas_kl : AEMeasurable (fun z : Fin N → Z ↦
      klDiv (κ_joint z) ((κ_T z).prod (uniformSelectorMeasure N n))) (P.map Z_tilde) := by
    have hmeas : Measurable (fun z : Fin N → Z ↦ klDiv (κ_joint z) (κ_prod z)) :=
      Kernel.measurable_klDiv κ_joint κ_prod
    have heq : (fun z : Fin N → Z ↦
        klDiv (κ_joint z) ((κ_T z).prod (uniformSelectorMeasure N n))) =
        fun z ↦ klDiv (κ_joint z) (κ_prod z) := by
      ext z; rw [Kernel.prod_apply, Kernel.const_apply]
    exact heq ▸ hmeas.aemeasurable
  have hcmi_enn :
      globalEvaluatedCMI ℓ W_rv U_rv Z_tilde P =
        ∫⁻ z, klDiv (κ_joint z) ((κ_T z).prod (uniformSelectorMeasure N n)) ∂(P.map Z_tilde) := by
    rw [globalEvaluatedCMI_def, condMutualInfoRV_eq_lintegral hT hU hZ]
    refine lintegral_congr_ae ?_
    filter_upwards [hcond_U_const] with z hz
    rw [hz, Kernel.const_apply]
  have hlt_top :
      ∫⁻ z, klDiv (κ_joint z) ((κ_T z).prod (uniformSelectorMeasure N n)) ∂(P.map Z_tilde) < ∞ :=
    hcmi_enn ▸ globalEvaluatedCMI_lt_top hℓm hW hU hZ
  have hkl_ae_lt_top :
      ∀ᵐ z ∂(P.map Z_tilde),
        klDiv (κ_joint z) ((κ_T z).prod (uniformSelectorMeasure N n)) < ∞ :=
    ae_lt_top' hmeas_kl hlt_top.ne
  have hcmi_int :
      globalEvaluatedCMIReal ℓ W_rv U_rv Z_tilde P =
        ∫ z, (klDiv (κ_joint z) ((κ_T z).prod (uniformSelectorMeasure N n))).toReal
          ∂(P.map Z_tilde) := by
    rw [globalEvaluatedCMIReal_def, hcmi_enn]
    exact (integral_toReal hmeas_kl hkl_ae_lt_top).symm
  have hfiber_bound : ∀ᵐ z ∂(P.map Z_tilde),
      |∫ p : (Fin N → ℝ) × Selector N n, gapFn p.1 p.2 ∂(κ_joint z)| ≤
        Real.sqrt (c * (klDiv (κ_joint z) ((κ_T z).prod (uniformSelectorMeasure N n))).toReal) := by
    filter_upwards [hsupp_κT, hsupp_κJ, hkl_ae_lt_top] with z hzT hzJ hz_lt
    set μz := κ_joint z
    set νz := (κ_T z).prod (uniformSelectorMeasure N n)
    have : IsProbabilityMeasure μz := IsMarkovKernel.isProbabilityMeasure z
    have : IsProbabilityMeasure νz := inferInstance
    have hdv (lam : ℝ) :
        lam * (∫ p, gapFn p.1 p.2 ∂μz) ≤ (klDiv μz νz).toReal + lam ^ 2 * c / 4 := by
      have hmem_μ : ∀ᵐ p ∂μz, |gapFn p.1 p.2| ≤ 1 := by
        filter_upwards [hzJ] with p hp; exact abs_le.mpr (hgap_mem p.1 p.2 hp)
      have hint_f : Integrable (fun p : (Fin N → ℝ) × Selector N n ↦ lam * gapFn p.1 p.2) μz :=
        Integrable.of_bound (hgap_meas.const_mul lam).aestronglyMeasurable |lam| (by
          filter_upwards [hmem_μ] with p hp
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul_of_nonneg_left hp (abs_nonneg lam)).trans_eq (mul_one _))
      have hmem_ν : ∀ᵐ p ∂νz, ∀ i, p.1 i ∈ Set.Icc (0 : ℝ) 1 := by
        have hsnd : νz.fst = κ_T z := Measure.fst_prod
        rw [ae_iff]
        change νz (Prod.fst ⁻¹' ({t : Fin N → ℝ | ∀ i, t i ∈ Set.Icc (0 : ℝ) 1}ᶜ)) = 0
        rw [← Measure.fst_apply hset_box.compl, hsnd]
        exact ae_iff.mp hzT
      have hint_exp : Integrable (fun p : (Fin N → ℝ) × Selector N n ↦
          Real.exp (lam * gapFn p.1 p.2)) νz := by
        refine Integrable.of_bound (hgap_meas.const_mul lam).exp.aestronglyMeasurable
          (Real.exp |lam|) ?_
        filter_upwards [hmem_ν] with p hp
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
        have habs : |gapFn p.1 p.2| ≤ 1 := abs_le.mpr (hgap_mem p.1 p.2 hp)
        calc lam * gapFn p.1 p.2 ≤ |lam * gapFn p.1 p.2| := le_abs_self _
          _ = |lam| * |gapFn p.1 p.2| := abs_mul _ _
          _ ≤ |lam| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg lam)
          _ = |lam| := mul_one _
      have hdv_raw := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hint_f hint_exp
      have hdv_real :
          (∫ p, lam * gapFn p.1 p.2 ∂μz) - Real.log (∫ p, Real.exp (lam * gapFn p.1 p.2) ∂νz) ≤
            (klDiv μz νz).toReal := by
        have h1 := ENNReal.toReal_mono hz_lt.ne hdv_raw
        rw [ENNReal.toReal_ofReal'] at h1
        exact (le_max_left _ 0).trans h1
      have hexp_bound : ∫ p, Real.exp (lam * gapFn p.1 p.2) ∂νz ≤
          Real.exp (lam ^ 2 * c / 4) := by
        rw [integral_prod _ hint_exp]
        calc ∫ t : Fin N → ℝ, ∫ u : Selector N n, Real.exp (lam * gapFn t u)
                ∂(uniformSelectorMeasure N n) ∂(κ_T z)
            ≤ ∫ _t : Fin N → ℝ, Real.exp (lam ^ 2 * c / 4) ∂(κ_T z) :=
              integral_mono_ae hint_exp.integral_prod_left (integrable_const _)
                (hzT.mono fun t ht ↦ hmgf ht lam)
          _ = Real.exp (lam ^ 2 * c / 4) := by simp
      have hlog_bound : Real.log (∫ p, Real.exp (lam * gapFn p.1 p.2) ∂νz) ≤
          lam ^ 2 * c / 4 :=
        (Real.log_le_log (integral_exp_pos hint_exp) hexp_bound).trans_eq (Real.log_exp _)
      rw [integral_const_mul] at hdv_real
      linarith
    set d : ℝ := (klDiv μz νz).toReal
    set x : ℝ := ∫ p, gapFn p.1 p.2 ∂μz
    have hlam_sq : x ^ 2 ≤ c * d := by
      have hspec : 0 ≤ (c / 4) * (2 * x / c) ^ 2 - x * (2 * x / c) + d := by
        linarith [hdv (2 * x / c)]
      have halg : (c / 4) * (2 * x / c) ^ 2 - x * (2 * x / c) + d = d - x ^ 2 / c := by
        field_simp [hc_pos.ne']; ring
      rw [halg] at hspec
      exact (div_le_iff₀ hc_pos).mp (sub_nonneg.mp hspec) |>.trans_eq (mul_comm d c)
    rw [← sq_abs] at hlam_sq
    exact Real.le_sqrt_of_sq_le hlam_sq
  have hcomp_exp :
      expectedGenErrorRV ℓ W_rv U_rv Z_tilde P =
        ∫ z, (∫ p : (Fin N → ℝ) × Selector N n, gapFn p.1 p.2 ∂(κ_joint z)) ∂(P.map Z_tilde) := by
    have hmap_law :
        expectedGenErrorRV ℓ W_rv U_rv Z_tilde P =
          ∫ q : (Fin N → Z) × ((Fin N → ℝ) × Selector N n), gapFn q.2.1 q.2.2
            ∂(P.map (fun ω ↦ (Z_tilde ω, (T_rv ω, U_rv ω)))) := by
      rw [expectedGenErrorRV_def]
      have heq_f : (fun ω ↦ heldOutRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω) -
          empiricalRisk ℓ (W_rv ω) (Z_tilde ω) (U_rv ω)) =
          fun ω ↦ gapFn (T_rv ω) (U_rv ω) := by
        ext ω; simp [T_rv, heldOutRisk_def, empiricalRisk_def, gapFn]
      rw [heq_f]
      exact (integral_map (hZ.prodMk (hT.prodMk hU))
        (hgap_meas.comp measurable_snd).aestronglyMeasurable).symm
    rw [hmap_law, ← compProd_map_condDistrib hZ (hT.prodMk hU)]
    refine Measure.integral_compProd (Integrable.of_mem_Icc (-1) 1
      (hgap_meas.comp measurable_snd).aemeasurable ?_)
    rw [compProd_map_condDistrib hZ (hT.prodMk hU)]
    have hpre : MeasurableSet
        {q : (Fin N → Z) × ((Fin N → ℝ) × Selector N n) |
          gapFn q.2.1 q.2.2 ∈ Set.Icc (-1 : ℝ) 1} :=
      measurableSet_Icc.preimage (hgap_meas.comp measurable_snd)
    rw [ae_map_iff (hZ.prodMk (hT.prodMk hU)) hpre]
    exact Eventually.of_forall fun ω ↦ hgap_mem (T_rv ω) (U_rv ω) (hsupp_T ω)
  have hmeas_fiber : Measurable (fun z : Fin N → Z ↦
      ∫ p : (Fin N → ℝ) × Selector N n, gapFn p.1 p.2 ∂(κ_joint z)) :=
    (hgap_meas.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right'
      (κ := κ_joint) |>.measurable
  have hint_fiber : Integrable (fun z : Fin N → Z ↦
      ∫ p : (Fin N → ℝ) × Selector N n, gapFn p.1 p.2 ∂(κ_joint z)) (P.map Z_tilde) := by
    refine Integrable.of_mem_Icc (-1) 1 hmeas_fiber.aemeasurable ?_
    filter_upwards [hsupp_κJ] with z hzJ
    have : IsProbabilityMeasure (κ_joint z) := IsMarkovKernel.isProbabilityMeasure z
    have hint_z : Integrable (fun p : (Fin N → ℝ) × Selector N n ↦ gapFn p.1 p.2) (κ_joint z) :=
      Integrable.of_mem_Icc (-1) 1 hgap_meas.aemeasurable (hzJ.mono fun p hp ↦ hgap_mem p.1 p.2 hp)
    refine ⟨?_, ?_⟩
    · calc (-1 : ℝ) = ∫ _p, (-1 : ℝ) ∂(κ_joint z) := by simp
        _ ≤ ∫ p, gapFn p.1 p.2 ∂(κ_joint z) :=
            integral_mono_ae (integrable_const _) hint_z
              (hzJ.mono fun p hp ↦ (hgap_mem p.1 p.2 hp).1)
    · calc ∫ p, gapFn p.1 p.2 ∂(κ_joint z)
          ≤ ∫ _p, (1 : ℝ) ∂(κ_joint z) :=
            integral_mono_ae hint_z (integrable_const _)
              (hzJ.mono fun p hp ↦ (hgap_mem p.1 p.2 hp).2)
        _ = 1 := by simp
  have hkl_int : Integrable (fun z : Fin N → Z ↦
      (klDiv (κ_joint z) ((κ_T z).prod (uniformSelectorMeasure N n))).toReal) (P.map Z_tilde) :=
    integrable_toReal_of_lintegral_ne_top hmeas_kl hlt_top.ne
  have hsq_eq :
      (fun z : Fin N → Z ↦
        (Real.sqrt (c * (klDiv (κ_joint z) ((κ_T z).prod (uniformSelectorMeasure N n))).toReal)) ^
          2) =
      fun z ↦ c * (klDiv (κ_joint z) ((κ_T z).prod (uniformSelectorMeasure N n))).toReal := by
    ext z; exact Real.sq_sqrt (mul_nonneg hc_pos.le ENNReal.toReal_nonneg)
  have hsqrt_int : Integrable (fun z : Fin N → Z ↦
      Real.sqrt (c * (klDiv (κ_joint z) ((κ_T z).prod (uniformSelectorMeasure N n))).toReal))
      (P.map Z_tilde) := by
    have hsq : Integrable (fun z : Fin N → Z ↦
        (Real.sqrt (c * (klDiv (κ_joint z)
          ((κ_T z).prod (uniformSelectorMeasure N n))).toReal)) ^ 2) (P.map Z_tilde) :=
      hsq_eq ▸ hkl_int.const_mul c
    have hmeas_sqrt : AEMeasurable (fun z : Fin N → Z ↦
        Real.sqrt (c * (klDiv (κ_joint z) ((κ_T z).prod (uniformSelectorMeasure N n))).toReal))
        (P.map Z_tilde) :=
      (hmeas_kl.ennreal_toReal.const_mul c).sqrt
    exact (memLp_two_iff_integrable_sq hmeas_sqrt.aestronglyMeasurable).mpr hsq
      |>.integrable one_le_two
  have hjensen :
      (∫ z, Real.sqrt (c * (klDiv (κ_joint z) ((κ_T z).prod (uniformSelectorMeasure N n))).toReal)
          ∂(P.map Z_tilde)) ≤
        Real.sqrt (c * globalEvaluatedCMIReal ℓ W_rv U_rv Z_tilde P) := by
    have hle_sq := ConvexOn.map_integral_le (convexOn_pow 2) (continuousOn_pow 2) isClosed_Ici
      (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) hsqrt_int
      (hsq_eq ▸ hkl_int.const_mul c : Integrable (fun z ↦ (Real.sqrt _) ^ 2) (P.map Z_tilde))
    rw [hsq_eq, integral_const_mul, ← hcmi_int] at hle_sq
    exact Real.le_sqrt_of_sq_le hle_sq
  rw [hcomp_exp]
  calc |∫ z, ∫ p : (Fin N → ℝ) × Selector N n, gapFn p.1 p.2 ∂(κ_joint z) ∂(P.map Z_tilde)|
      ≤ ∫ z, |∫ p : (Fin N → ℝ) × Selector N n, gapFn p.1 p.2 ∂(κ_joint z)| ∂(P.map Z_tilde) :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z, Real.sqrt (c * (klDiv (κ_joint z)
            ((κ_T z).prod (uniformSelectorMeasure N n))).toReal) ∂(P.map Z_tilde) :=
        integral_mono_ae hint_fiber.abs hsqrt_int hfiber_bound
    _ ≤ Real.sqrt (c * globalEvaluatedCMIReal ℓ W_rv U_rv Z_tilde P) := hjensen

/-- Global evaluated-CMI generalization bound: for any bounded loss
$\ell : \mathcal W \times \mathcal Z \to [0, 1]$ and $1 \le n < N$ with $m = N - n$,
$$|\mathcal{E}| \le \min\left\{
    \frac{N}{m}\sqrt{\frac{\mathrm{eCMI}^\ell_\rho}{2n}},
    \frac{N}{n}\sqrt{\frac{\mathrm{eCMI}^\ell_\rho}{2m}}
  \right\}.$$ -/
theorem abs_expectedGenErrorRV_le_min_globalEvaluatedCMI {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N)
    {ℓ : W → Z → ℝ} (hℓm : Measurable (Function.uncurry ℓ))
    (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    {W_rv : Ω → W} {U_rv : Ω → Selector N n} {Z_tilde : Ω → (Fin N → Z)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P)
    (hind : U_rv ⟂ᵢ[P] Z_tilde) (hlawU : P.map U_rv = uniformSelectorMeasure N n) :
    let _ : Nonempty (Selector N n) := Selector.nonempty_of_le hnN.le
    let m : ℕ := N - n
    |expectedGenErrorRV ℓ W_rv U_rv Z_tilde P| ≤
      min ((N : ℝ) / (m : ℝ) * Real.sqrt (globalEvaluatedCMIReal ℓ W_rv U_rv Z_tilde P /
            (2 * (n : ℝ))))
          ((N : ℝ) / (n : ℝ) * Real.sqrt (globalEvaluatedCMIReal ℓ W_rv U_rv Z_tilde P /
            (2 * (m : ℝ)))) := by
  have : Nonempty (Selector N n) := Selector.nonempty_of_le hnN.le
  set m : ℕ := N - n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hnN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1 : |expectedGenErrorRV ℓ W_rv U_rv Z_tilde P| ≤
      (N : ℝ) / (m : ℝ) * Real.sqrt (globalEvaluatedCMIReal ℓ W_rv U_rv Z_tilde P /
        (2 * (n : ℝ))) := by
    let c : ℝ := (N : ℝ) ^ 2 / (2 * (n : ℝ) * (m : ℝ) ^ 2)
    have hc_pos : 0 < c := by positivity
    have hmgf : ∀ {t : Fin N → ℝ}, (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) → ∀ lam : ℝ,
        (∫ u : Selector N n, Real.exp (lam * gapFn t u) ∂(uniformSelectorMeasure N n)) ≤
          Real.exp (lam ^ 2 * c / 4) := fun ht lam ↦ by
      refine (serfling_gapFn_mgf_selected hn hnN ht lam).trans_eq ?_
      congr 1; dsimp only [c, m]; ring
    have hbound := abs_condExpect_gap_le_of_mgf hn hnN hℓm hℓ hW hU hZ hind hlawU hc_pos hmgf
    refine hbound.trans_eq ?_
    have hrew : c * globalEvaluatedCMIReal ℓ W_rv U_rv Z_tilde P =
        ((N : ℝ) / (m : ℝ)) ^ 2 *
          (globalEvaluatedCMIReal ℓ W_rv U_rv Z_tilde P / (2 * (n : ℝ))) := by
      dsimp only [c]; ring
    rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have h2 : |expectedGenErrorRV ℓ W_rv U_rv Z_tilde P| ≤
      (N : ℝ) / (n : ℝ) * Real.sqrt (globalEvaluatedCMIReal ℓ W_rv U_rv Z_tilde P /
        (2 * (m : ℝ))) := by
    let c : ℝ := (N : ℝ) ^ 2 / (2 * (m : ℝ) * (n : ℝ) ^ 2)
    have hc_pos : 0 < c := by positivity
    have hmgf : ∀ {t : Fin N → ℝ}, (∀ i, t i ∈ Set.Icc (0 : ℝ) 1) → ∀ lam : ℝ,
        (∫ u : Selector N n, Real.exp (lam * gapFn t u) ∂(uniformSelectorMeasure N n)) ≤
          Real.exp (lam ^ 2 * c / 4) := fun ht lam ↦ by
      refine (serfling_gapFn_mgf_unselected hn hnN ht lam).trans_eq ?_
      congr 1; dsimp only [c, m]; ring
    have hbound := abs_condExpect_gap_le_of_mgf hn hnN hℓm hℓ hW hU hZ hind hlawU hc_pos hmgf
    refine hbound.trans_eq ?_
    have hrew : c * globalEvaluatedCMIReal ℓ W_rv U_rv Z_tilde P =
        ((N : ℝ) / (n : ℝ)) ^ 2 *
          (globalEvaluatedCMIReal ℓ W_rv U_rv Z_tilde P / (2 * (m : ℝ))) := by
      dsimp only [c]; ring
    rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  exact le_min h1 h2

/-- Global evaluated-CMI generalization bound specialized to the canonical supersample measure
`supersampleMeasure N μ κ` for any $1 \le n < N$. -/
theorem abs_expectedGenError_supersample_le_min_globalEvaluatedCMI {N n : ℕ}
    (hn : 1 ≤ n) (hnN : n < N) (μ : Measure Z) [IsProbabilityMeasure μ]
    (κ : Kernel (Fin n → Z) W) [IsMarkovKernel κ]
    {ℓ : W → Z → ℝ} (hℓm : Measurable (Function.uncurry ℓ))
    (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1) :
    let _ : Nonempty (Selector N n) := Selector.nonempty_of_le hnN.le
    let _ : IsProbabilityMeasure (supersampleMeasure N μ κ) :=
      isProbabilityMeasure_supersampleMeasure hnN.le μ κ
    let m : ℕ := N - n
    |expectedGenError N μ κ ℓ| ≤
      min ((N : ℝ) / (m : ℝ) * Real.sqrt (globalEvaluatedCMIReal ℓ Prod.snd (fun p ↦ p.1.2)
            (fun p ↦ p.1.1) (supersampleMeasure N μ κ) / (2 * (n : ℝ))))
          ((N : ℝ) / (n : ℝ) * Real.sqrt (globalEvaluatedCMIReal ℓ Prod.snd (fun p ↦ p.1.2)
            (fun p ↦ p.1.1) (supersampleMeasure N μ κ) / (2 * (m : ℝ)))) := by
  have : Nonempty (Selector N n) := Selector.nonempty_of_le hnN.le
  have : IsProbabilityMeasure (supersampleMeasure N μ κ) :=
    isProbabilityMeasure_supersampleMeasure hnN.le μ κ
  rw [expectedGenError_def]
  exact abs_expectedGenErrorRV_le_min_globalEvaluatedCMI hn hnN hℓm hℓ
    measurable_snd.aemeasurable (measurable_snd.comp measurable_fst).aemeasurable
    (measurable_fst.comp measurable_fst).aemeasurable
    (indepFun_selector_supersampleMeasure hnN.le μ κ)
    (map_selector_supersampleMeasure hnN.le μ κ)

/-- Inverted global evaluated-CMI generalization lower bound:
$$\mathrm{eCMI}^\ell_\rho \ge
  \frac{2nm \max\{n, m\}}{N^2} |\mathcal{E}|^2.$$ -/
theorem mul_sq_expectedGenErrorRV_le_globalEvaluatedCMIReal {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N)
    {ℓ : W → Z → ℝ} (hℓm : Measurable (Function.uncurry ℓ))
    (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    {W_rv : Ω → W} {U_rv : Ω → Selector N n} {Z_tilde : Ω → (Fin N → Z)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P)
    (hind : U_rv ⟂ᵢ[P] Z_tilde) (hlawU : P.map U_rv = uniformSelectorMeasure N n) :
    let _ : Nonempty (Selector N n) := Selector.nonempty_of_le hnN.le
    let m : ℕ := N - n
    (2 * (n : ℝ) * (m : ℝ) * max (n : ℝ) (m : ℝ)) / (N : ℝ) ^ 2 *
        (expectedGenErrorRV ℓ W_rv U_rv Z_tilde P) ^ 2 ≤
      globalEvaluatedCMIReal ℓ W_rv U_rv Z_tilde P := by
  have : Nonempty (Selector N n) := Selector.nonempty_of_le hnN.le
  set m : ℕ := N - n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < ((N - n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hnN)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hmin := abs_expectedGenErrorRV_le_min_globalEvaluatedCMI hn hnN hℓm hℓ hW hU hZ hind hlawU
  have h1_le : (2 * (n : ℝ) * (m : ℝ) ^ 2) / (N : ℝ) ^ 2 *
      (expectedGenErrorRV ℓ W_rv U_rv Z_tilde P) ^ 2 ≤
        globalEvaluatedCMIReal ℓ W_rv U_rv Z_tilde P := by
    have h1 := le_trans hmin (min_le_left _ _)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (div_nonneg (globalEvaluatedCMIReal_nonneg _ _ _ _ _)
      (by positivity))] at hsq
    have hle' := mul_le_mul_of_nonneg_left hsq (by positivity :
      (0 : ℝ) ≤ (2 * (n : ℝ) * (m : ℝ) ^ 2) / (N : ℝ) ^ 2)
    refine le_trans hle' (le_of_eq ?_)
    dsimp only [m]
    field_simp [hn_pos.ne', hm_pos.ne', hN_pos.ne']
  have h2_le : (2 * (m : ℝ) * (n : ℝ) ^ 2) / (N : ℝ) ^ 2 *
      (expectedGenErrorRV ℓ W_rv U_rv Z_tilde P) ^ 2 ≤
        globalEvaluatedCMIReal ℓ W_rv U_rv Z_tilde P := by
    have h2 := le_trans hmin (min_le_right _ _)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) h2 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (div_nonneg (globalEvaluatedCMIReal_nonneg _ _ _ _ _)
      (by positivity))] at hsq
    have hle' := mul_le_mul_of_nonneg_left hsq (by positivity :
      (0 : ℝ) ≤ (2 * (m : ℝ) * (n : ℝ) ^ 2) / (N : ℝ) ^ 2)
    refine le_trans hle' (le_of_eq ?_)
    dsimp only [m]
    field_simp [hn_pos.ne', hm_pos.ne', hN_pos.ne']
  have hmax_eq :
      (2 * (n : ℝ) * (m : ℝ) * max (n : ℝ) (m : ℝ)) / (N : ℝ) ^ 2 =
        max ((2 * (n : ℝ) * (m : ℝ) ^ 2) / (N : ℝ) ^ 2)
            ((2 * (m : ℝ) * (n : ℝ) ^ 2) / (N : ℝ) ^ 2) := by
    have hm_pos' : (0 : ℝ) < (m : ℝ) := hm_pos
    rcases le_total n m with hnm | hmn
    · have hnm' : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
      rw [max_eq_right hnm', max_eq_left]
      · ring
      · exact div_le_div_of_nonneg_right
          (by nlinarith [mul_nonneg (mul_nonneg hn_pos.le hm_pos'.le) (sub_nonneg.mpr hnm')])
          (by positivity)
    · have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      rw [max_eq_left hmn', max_eq_right]
      · ring
      · exact div_le_div_of_nonneg_right
          (by nlinarith [mul_nonneg (mul_nonneg hn_pos.le hm_pos'.le) (sub_nonneg.mpr hmn')])
          (by positivity)
  change (2 * (n : ℝ) * (m : ℝ) * max (n : ℝ) (m : ℝ)) / (N : ℝ) ^ 2 *
      (expectedGenErrorRV ℓ W_rv U_rv Z_tilde P) ^ 2 ≤
    globalEvaluatedCMIReal ℓ W_rv U_rv Z_tilde P
  rw [hmax_eq, max_mul_of_nonneg _ _ (sq_nonneg _)]
  exact max_le h1_le h2_le

/-- Inverted selector-CMI generalization lower bound:
$$I_P(W; K \mid \tilde Z) \ge
  \frac{2nm \max\{n, m\}}{N^2} |\mathcal{E}|^2.$$ -/
theorem mul_sq_expectedGenErrorRV_le_selectorCMIReal {N n : ℕ} (hn : 1 ≤ n) (hnN : n < N)
    [StandardBorelSpace W] [Nonempty W]
    {ℓ : W → Z → ℝ} (hℓm : Measurable (Function.uncurry ℓ))
    (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    {W_rv : Ω → W} {U_rv : Ω → Selector N n} {Z_tilde : Ω → (Fin N → Z)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P)
    (hind : U_rv ⟂ᵢ[P] Z_tilde) (hlawU : P.map U_rv = uniformSelectorMeasure N n) :
    let _ : Nonempty (Selector N n) := Selector.nonempty_of_le hnN.le
    let m : ℕ := N - n
    (2 * (n : ℝ) * (m : ℝ) * max (n : ℝ) (m : ℝ)) / (N : ℝ) ^ 2 *
        (expectedGenErrorRV ℓ W_rv U_rv Z_tilde P) ^ 2 ≤
      selectorCMIReal W_rv U_rv Z_tilde P := by
  have : Nonempty (Selector N n) := Selector.nonempty_of_le hnN.le
  exact (mul_sq_expectedGenErrorRV_le_globalEvaluatedCMIReal hn hnN hℓm hℓ hW hU hZ
      hind hlawU).trans
    (globalEvaluatedCMIReal_le_selectorCMIReal hℓm hW hU hZ)

end GlobalBound

/-! ### 2. Balanced N = 2n specialization and pair-collision selector distinction -/

section BalancedRemark

variable {Ω W Z : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace Z]

/-- Balanced $N = 2n$ specialization ($m = n$, $\rho = 1/2$): the global evaluated-CMI bound
reduces to $|\mathcal{E}| \le \sqrt{2 \mathrm{eCMI}^\ell_{1/2} / n}$. -/
theorem abs_expectedGenErrorRV_le_balanced_ecmi {n : ℕ} (hn : 1 ≤ n)
    {ℓ : W → Z → ℝ} (hℓm : Measurable (Function.uncurry ℓ))
    (hℓ : ∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1)
    {W_rv : Ω → W} {U_rv : Ω → Selector (2 * n) n} {Z_tilde : Ω → (Fin (2 * n) → Z)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hW : AEMeasurable W_rv P) (hU : AEMeasurable U_rv P) (hZ : AEMeasurable Z_tilde P)
    (hind : U_rv ⟂ᵢ[P] Z_tilde) (hlawU : P.map U_rv = uniformSelectorMeasure (2 * n) n) :
    let _ : Nonempty (Selector (2 * n) n) := Selector.nonempty_of_le (by omega)
    |expectedGenErrorRV ℓ W_rv U_rv Z_tilde P| ≤
      Real.sqrt (2 * globalEvaluatedCMIReal ℓ W_rv U_rv Z_tilde P / (n : ℝ)) := by
  have hnN : n < 2 * n := by omega
  have : Nonempty (Selector (2 * n) n) := Selector.nonempty_of_le hnN.le
  have hmin := abs_expectedGenErrorRV_le_min_globalEvaluatedCMI hn hnN hℓm hℓ hW hU hZ hind hlawU
  have h1 := le_trans hmin (min_le_left _ _)
  have hm_eq : ((2 * n - n : ℕ) : ℝ) = (n : ℝ) := by
    rw [show 2 * n - n = n by omega]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine h1.trans_eq ?_
  rw [hm_eq, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_right₀ 2 hn_pos.ne']
  conv_lhs => arg 1; rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  rw [← Real.sqrt_mul (by positivity)]
  congr 1
  field_simp [hn_pos.ne']

/-- Pair-collision distinction: unlike pairwise-independent supersample selectors,
`uniformSelectorMeasure 4 2` assigns strictly positive probability (`1 / 6`) to `{0, 1}`,
selecting both elements of the first pair and neither element of the second pair. -/
theorem uniformSelectorMeasure_four_two_same_pair_pos :
    let u01 : Selector 4 2 := ⟨{0, 1}, by decide⟩
    uniformSelectorMeasure 4 2 {u01} = (6 : ℝ≥0∞)⁻¹ ∧
      0 < uniformSelectorMeasure 4 2 {u01} := by
  intro u01
  have hsing := uniformSelectorMeasure_singleton u01
  have hch : Nat.choose 4 2 = 6 := by decide
  rw [hch] at hsing
  refine ⟨hsing, ?_⟩
  rw [hsing]
  exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top 6)

end BalancedRemark

/-! ### 3. Concrete non-degenerate intended-domain witness -/

section ConcreteWitness

private noncomputable def witnessKernel : Kernel (Fin 1 → Bool) Bool :=
  Kernel.ofFunOfCountable fun z ↦
    if z 0 then bernoulliProb (3 / 4) else bernoulliProb (1 / 4)

private lemma witnessKernel_apply (z : Fin 1 → Bool) :
    witnessKernel z = if z 0 then bernoulliProb (3 / 4) else bernoulliProb (1 / 4) := rfl

private instance : IsMarkovKernel witnessKernel := by
  refine ⟨fun z ↦ ?_⟩
  rw [witnessKernel_apply]
  split_ifs <;> infer_instance

private def witnessLoss (w z : Bool) : ℝ := if w = z then 0 else 1

private lemma witness_populationRisk_eq (w : Bool) :
    populationRisk (bernoulliProb (1 / 2)) witnessLoss w = 1 / 2 := by
  rw [populationRisk_apply, integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have h01 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  rw [bernoulliProb_real_true h01, bernoulliProb_real_false h01]
  cases w <;> norm_num [witnessLoss]

private lemma witness_selector_singleton (u : Selector 2 1) :
    (u : Finset (Fin 2)) = {(u : Finset (Fin 2)).orderEmbOfFin u.card_val 0} := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp u.card_val
  have hmem : (u : Finset (Fin 2)).orderEmbOfFin u.card_val 0 ∈ ({a} : Finset (Fin 2)) := by
    rw [← ha]; exact Finset.orderEmbOfFin_mem (u : Finset (Fin 2)) u.card_val 0
  rw [Finset.mem_singleton] at hmem
  rw [hmem]
  exact ha

private lemma witness_kernel_empiricalRisk_eq (q : (Fin 2 → Bool) × Selector 2 1) :
    (∫ w, empiricalRisk witnessLoss w q.1 q.2 ∂(supersampleChannel 2 witnessKernel q)) =
      1 / 4 := by
  have hemp (w : Bool) : empiricalRisk witnessLoss w q.1 q.2 =
      witnessLoss w (selectSubtuple q.1 q.2 0) := by
    rw [empiricalRisk_def, witness_selector_singleton q.2, Finset.sum_singleton, Nat.cast_one,
      div_one, selectSubtuple_def]
  simp_rw [hemp, supersampleChannel_apply, witnessKernel_apply]
  have h34 : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have h14 : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  cases hb : selectSubtuple q.1 q.2 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool,
      bernoulliProb_real_true h14, bernoulliProb_real_false h14]
    norm_num [witnessLoss]
  · simp only [↓reduceIte]
    rw [integral_fintype Integrable.of_finite, Fintype.sum_bool,
      bernoulliProb_real_true h34, bernoulliProb_real_false h34]
    norm_num [witnessLoss]

private lemma witness_expectedGenError_eq :
    expectedGenError 2 (bernoulliProb (1 / 2)) witnessKernel witnessLoss = 1 / 4 := by
  have hℓm : Measurable (Function.uncurry witnessLoss) := measurable_of_countable _
  have hℓ : ∀ w z, witnessLoss w z ∈ Set.Icc (0 : ℝ) 1 := fun w z ↦ by
    dsimp [witnessLoss]; split_ifs <;> norm_num
  have : IsProbabilityMeasure (uniformSelectorMeasure 2 1) :=
    isProbabilityMeasure_uniformSelectorMeasure (by omega)
  have : IsProbabilityMeasure (supersampleMeasure 2 (bernoulliProb (1 / 2)) witnessKernel) :=
    isProbabilityMeasure_supersampleMeasure (by omega) (bernoulliProb (1 / 2)) witnessKernel
  rw [expectedGenError_eq_integral_populationRisk_sub le_rfl (by omega)
    (bernoulliProb (1 / 2)) witnessKernel hℓm hℓ]
  have hpop : (∫ p, populationRisk (bernoulliProb (1 / 2)) witnessLoss p.2
      ∂(supersampleMeasure 2 (bernoulliProb (1 / 2)) witnessKernel)) = 1 / 2 := by
    simp_rw [witness_populationRisk_eq]
    rw [integral_const, probReal_univ, one_smul]
  have hemp_int : Integrable
      (fun p : ((Fin 2 → Bool) × Selector 2 1) × Bool ↦
        empiricalRisk witnessLoss p.2 p.1.1 p.1.2)
      (supersampleMeasure 2 (bernoulliProb (1 / 2)) witnessKernel) :=
    integrable_empiricalRisk le_rfl hℓm hℓ measurable_snd.aemeasurable
      (measurable_snd.comp measurable_fst).aemeasurable
      (measurable_fst.comp measurable_fst).aemeasurable
  have hemp : (∫ p, empiricalRisk witnessLoss p.2 p.1.1 p.1.2
      ∂(supersampleMeasure 2 (bernoulliProb (1 / 2)) witnessKernel)) = 1 / 4 := by
    rw [supersampleMeasure_def] at hemp_int ⊢
    rw [Measure.integral_compProd hemp_int]
    simp_rw [witness_kernel_empiricalRisk_eq]
    rw [integral_const, probReal_univ, one_smul]
  rw [hpop, hemp]; norm_num

/-- Concrete non-degenerate intended-domain witness (`N = 2`, `n = 1`, `Z = Bool`, `W = Bool`,
0-1 mismatch loss) satisfying every hypothesis of the random-coordinate and global evaluated-CMI
bounds with exact expected generalization error `1 / 4`, strictly positive random-coordinate CMI,
and strictly positive global evaluated CMI. -/
theorem exists_nontrivial_generalization_witness :
    ∃ (N n : ℕ) (hn : 1 ≤ n) (hnN : n < N)
      (μ : Measure Bool) (_ : IsProbabilityMeasure μ)
      (κ : Kernel (Fin n → Bool) Bool) (_ : IsMarkovKernel κ)
      (ℓ : Bool → Bool → ℝ),
      Measurable (Function.uncurry ℓ) ∧
      (∀ w z, ℓ w z ∈ Set.Icc (0 : ℝ) 1) ∧
      let _ : NeZero N := ⟨Nat.ne_zero_of_lt (hn.trans_lt hnN)⟩
      let _ : Nonempty (Selector N n) := Selector.nonempty_of_le hnN.le
      let _ : IsProbabilityMeasure (supersampleMeasure N μ κ) :=
        isProbabilityMeasure_supersampleMeasure hnN.le μ κ
      expectedGenError N μ κ ℓ = 1 / 4 ∧
      0 < randomCoordinateCMIReal ℓ Prod.snd (fun p ↦ p.1.2) (fun p ↦ p.1.1)
        (supersampleMeasure N μ κ) ∧
      0 < globalEvaluatedCMIReal ℓ Prod.snd (fun p ↦ p.1.2) (fun p ↦ p.1.1)
        (supersampleMeasure N μ κ) ∧
      |expectedGenError N μ κ ℓ| ≤
        Real.sqrt (randomCoordinateCMIReal ℓ Prod.snd (fun p ↦ p.1.2) (fun p ↦ p.1.1)
            (supersampleMeasure N μ κ) /
          (2 * selectorDensity N n * (1 - selectorDensity N n))) ∧
      |expectedGenError N μ κ ℓ| ≤
        min ((N : ℝ) / ((N - n : ℕ) : ℝ) * Real.sqrt (globalEvaluatedCMIReal ℓ Prod.snd
              (fun p ↦ p.1.2) (fun p ↦ p.1.1) (supersampleMeasure N μ κ) / (2 * (n : ℝ))))
            ((N : ℝ) / (n : ℝ) * Real.sqrt (globalEvaluatedCMIReal ℓ Prod.snd
              (fun p ↦ p.1.2) (fun p ↦ p.1.1) (supersampleMeasure N μ κ) /
              (2 * ((N - n : ℕ) : ℝ)))) := by
  let μ : Measure Bool := bernoulliProb (1 / 2)
  let κ : Kernel (Fin 1 → Bool) Bool := witnessKernel
  have hℓm : Measurable (Function.uncurry witnessLoss) := measurable_of_countable _
  have hℓ : ∀ w z, witnessLoss w z ∈ Set.Icc (0 : ℝ) 1 := fun w z ↦ by
    dsimp [witnessLoss]; split_ifs <;> norm_num
  have hμ : IsProbabilityMeasure μ := inferInstance
  have hκ : IsMarkovKernel κ := inferInstance
  refine ⟨2, 1, le_rfl, by omega, μ, hμ, κ, hκ, witnessLoss, hℓm, hℓ, ?_⟩
  have : NeZero 2 := ⟨by omega⟩
  have : Nonempty (Selector 2 1) := Selector.nonempty_of_le (by omega)
  have : IsProbabilityMeasure (supersampleMeasure 2 μ κ) :=
    isProbabilityMeasure_supersampleMeasure (by omega) μ κ
  have hgen : expectedGenError 2 μ κ witnessLoss = 1 / 4 := witness_expectedGenError_eq
  have hrc : |expectedGenError 2 μ κ witnessLoss| ≤
      Real.sqrt (randomCoordinateCMIReal witnessLoss Prod.snd (fun p ↦ p.1.2) (fun p ↦ p.1.1)
          (supersampleMeasure 2 μ κ) /
        (2 * selectorDensity 2 1 * (1 - selectorDensity 2 1))) :=
    abs_expectedGenError_supersample_le_sqrt_randomCoordinate (N := 2) (n := 1)
      le_rfl (by omega) μ κ hℓm hℓ
  have hglob := abs_expectedGenError_supersample_le_min_globalEvaluatedCMI (N := 2) (n := 1)
    le_rfl (by omega) μ κ hℓm hℓ
  have hrc_pos : 0 < randomCoordinateCMIReal witnessLoss Prod.snd (fun p ↦ p.1.2)
      (fun p ↦ p.1.1) (supersampleMeasure 2 μ κ) := by
    by_contra hle
    have h0 : randomCoordinateCMIReal witnessLoss Prod.snd (fun p ↦ p.1.2) (fun p ↦ p.1.1)
        (supersampleMeasure 2 μ κ) = 0 :=
      le_antisymm (not_lt.mp hle) (randomCoordinateCMIReal_nonneg _ _ _ _ _)
    rw [hgen, h0, zero_div, Real.sqrt_zero] at hrc
    norm_num at hrc
  have hglob_pos : 0 < globalEvaluatedCMIReal witnessLoss Prod.snd (fun p ↦ p.1.2)
      (fun p ↦ p.1.1) (supersampleMeasure 2 μ κ) := by
    by_contra hle
    have h0 : globalEvaluatedCMIReal witnessLoss Prod.snd (fun p ↦ p.1.2) (fun p ↦ p.1.1)
        (supersampleMeasure 2 μ κ) = 0 :=
      le_antisymm (not_lt.mp hle) (globalEvaluatedCMIReal_nonneg _ _ _ _ _)
    have h1 := le_trans hglob (min_le_left _ _)
    rw [hgen, h0, zero_div, Real.sqrt_zero, mul_zero] at h1
    norm_num at h1
  exact ⟨hgen, hrc_pos, hglob_pos, hrc, hglob⟩

end ConcreteWitness

end Papers.arxiv_2610_16233
