module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiril Bangachev, Guy Bresler, Jonathan
   Kogan, Yury Polyanskiy, "Is Dimensionality a Barrier for Retrieval Models?", arXiv:2605.23556
   (v1), https://arxiv.org/abs/2605.23556v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2605_23556.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Analysis.Normed.Group.Cover
import TauCeti.Analysis.Normed.Module.CoveringNumber

/-!
# Margin Importance, Robustness, Sigmoid Loss, Quantization, and InfoNCE

Formalization of Appendix Section `sec:margin-importance` (`ProofsofMarginImportance.tex`) and
Section `sec:freeembedding` (`FreeEmbedding.tex`) from Bangachev, Bresler, Kogan, and Polyanskiy
("Is Dimensionality a Barrier for Retrieval Models?", `arXiv:2605.23556v1`), proved under standard
Lean axioms:

* `compositional_generalization_of_margin` (`prop:margincompositional`)
* `downward_generalization_of_margin` (`prop:margindownward`)
* `robustness_of_margin_query`, `robustness_of_margin_object`, `robustness_of_margin`
  (`prop:marginrobustness`)
* `sigmoidLoss`, `exists_margin_of_sigmoidLoss_lt_log_two`, `exactEmbeddingMargin`,
  `tendsto_div_log_sigmoidLoss` (`prop:marginsigmoid`)
* `exists_quantization_codebook_of_margin`, `exists_quantized_marginEmbedding_of_margin`
  (`prop:marginquantization`)
* `infoNCELoss`, `tendsto_infoNCELoss_atTop` (`FreeEmbedding.tex`)
-/

public section

namespace Papers.arxiv_2605_23556

open scoped InnerProductSpace NNReal

/-! ## 1. Compositional and Downward Generalization -/

section Generalization

private lemma real_inner_ge_neg_one_of_unit {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : -1 ≤ ⟪u, v⟫_ℝ :=
  (abs_le.mp ((abs_real_inner_le_norm u v).trans_eq (by rw [hu, hv, mul_one]))).1

private lemma real_inner_le_one_of_unit {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ⟪u, v⟫_ℝ ≤ 1 :=
  (real_inner_le_norm u v).trans_eq (by rw [hu, hv, mul_one])

private lemma normalize_separator {d n : ℕ} {V : Fin n → EuclideanSpace ℝ (Fin d)}
    {T : Finset (Fin n)} {hT_vec : EuclideanSpace ℝ (Fin d)} (hne : hT_vec ≠ 0) {c' : ℝ}
    (hge : ∀ i ∈ T, c' ≤ ⟪hT_vec, V i⟫_ℝ) (hle : ∀ j ∉ T, ⟪hT_vec, V j⟫_ℝ ≤ c') :
    ∃ (h : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      ‖h‖ = 1 ∧ (∀ i ∈ T, c ≤ ⟪h, V i⟫_ℝ) ∧ (∀ j ∉ T, ⟪h, V j⟫_ℝ ≤ c) := by
  have hnorm_pos : 0 < ‖hT_vec‖ := norm_pos_iff.mpr hne
  refine ⟨‖hT_vec‖⁻¹ • hT_vec, c' / ‖hT_vec‖, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_pos.ne']
  · intro i hi; rw [real_inner_smul_left, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hge i hi) hnorm_pos.le
  · intro j hj; rw [real_inner_smul_left, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hle j hj) hnorm_pos.le

/-- **Proposition `prop:margincompositional` (`ProofsofMarginImportance.tex`)**: if `(U, V)` is a
margin-`m`, relative-bias-`0` embedding of `kSubsetIncidenceMatrix n k` with `0 < m < 1`, then
every subset `T` with `k ≤ T.card ≤ min (k + 2 * k * m / (1 - m)) (n - 1)` is linearly
separable by a unit vector `h`. -/
theorem compositional_generalization_of_margin {d n k : ℕ} {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    {U : Fin (Nat.choose n k) → EuclideanSpace ℝ (Fin d)}
    {V : Fin n → EuclideanSpace ℝ (Fin d)}
    (hUV : IsMarginEmbedding (kSubsetIncidenceMatrix n k) m 0 U V)
    {T : Finset (Fin n)} (hT_lo : k ≤ T.card)
    (hT_hi : (T.card : ℝ) ≤ min ((k : ℝ) + 2 * (k : ℝ) * m / (1 - m)) ((n : ℝ) - 1)) :
    ∃ (h : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      ‖h‖ = 1 ∧ (∀ i ∈ T, c ≤ ⟪h, V i⟫_ℝ) ∧ (∀ j ∉ T, ⟪h, V j⟫_ℝ ≤ c) := by
  have hUV' := (isMarginEmbedding_iff (kSubsetIncidenceMatrix n k) m 0 U V).mp hUV
  have hU := hUV'.2.1; have hV := hUV'.2.2.1; have hinner := hUV'.2.2.2
  have hT_bound : (T.card : ℝ) ≤ (k : ℝ) + 2 * (k : ℝ) * m / (1 - m) :=
    hT_hi.trans (min_le_left _ _)
  have hTn_real : (T.card : ℝ) ≤ (n : ℝ) - 1 := hT_hi.trans (min_le_right _ _)
  have hTn : T.card < n := by exact_mod_cast show (T.card : ℝ) < n by linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hT_empty : T = ∅ := Finset.card_eq_zero.mp <| Nat.eq_zero_of_le_zero <| by
      have h0 : (T.card : ℝ) ≤ 0 := by simpa using hT_bound
      exact_mod_cast h0
    obtain ⟨j₀, hj₀⟩ := exists_row_kSubsetIncidenceMatrix (n := n) (k := 0) ∅ Finset.card_empty
    refine ⟨U j₀, 0, hU j₀, fun i hi ↦ absurd (hT_empty ▸ hi) (Finset.notMem_empty i),
      fun j _ ↦ ?_⟩
    have h0 : kSubsetIncidenceMatrix n 0 j₀ j = 0 := by
      rw [kSubsetIncidenceMatrix_eq_zero_iff, ← rowSupport_kSubsetIncidenceMatrix, hj₀]
      exact Finset.notMem_empty j
    linarith [(hinner j₀ j).2 h0]
  · classical
    have hT_pos : 0 < T.card := lt_of_lt_of_le hk hT_lo
    let A := kSubsetIncidenceMatrix n k
    let J : Finset (Fin (Nat.choose n k)) := Finset.univ.filter fun s ↦ rowSupport A s ⊆ T
    let hT_vec : EuclideanSpace ℝ (Fin d) := ∑ s ∈ J, U s
    have hJ_card : J.card = T.card.choose k := by
      rw [← Finset.card_powersetCard]
      refine Finset.card_bij (fun s _ ↦ rowSupport A s) ?_ ?_ ?_
      · intro s hs
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        rw [Finset.mem_powersetCard, rowSupport_kSubsetIncidenceMatrix]
        exact ⟨by simpa [A, rowSupport_kSubsetIncidenceMatrix] using hs, (kSubsetEquiv n k s).2⟩
      · intro s₁ _ s₂ _ h; exact rowSupport_kSubsetIncidenceMatrix_injective n k h
      · intro S hS
        rw [Finset.mem_powersetCard] at hS
        obtain ⟨s, hs⟩ := exists_row_kSubsetIncidenceMatrix (n := n) (k := k) S hS.2
        refine ⟨s, ?_, hs⟩
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
        change rowSupport (kSubsetIncidenceMatrix n k) s ⊆ T
        rw [hs]
        exact hS.1
    let c' : ℝ := -m * (T.card.choose k : ℝ)
    have hc'_ge : ∀ i ∈ T, c' ≤ ⟪hT_vec, V i⟫_ℝ := by
      intro i hi
      let J₁ : Finset (Fin (Nat.choose n k)) := J.filter fun s ↦ i ∈ rowSupport A s
      let J₀ : Finset (Fin (Nat.choose n k)) := J.filter fun s ↦ i ∉ rowSupport A s
      have hJ₁_card : J₁.card = (T.card - 1).choose (k - 1) := by
        rw [← Finset.card_erase_of_mem hi, ← Finset.card_powersetCard]
        refine Finset.card_bij (fun s _ ↦ (rowSupport A s).erase i) ?_ ?_ ?_
        · intro s hs
          simp only [J₁, J, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.erase_subset_erase i hs.1, by
            rw [Finset.card_erase_of_mem hs.2, rowSupport_kSubsetIncidenceMatrix,
              (kSubsetEquiv n k s).2]⟩
        · intro s₁ hs₁ s₂ hs₂ h
          simp only [J₁, Finset.mem_filter] at hs₁ hs₂
          exact rowSupport_kSubsetIncidenceMatrix_injective n k <| by
            rw [← Finset.insert_erase hs₁.2, h, Finset.insert_erase hs₂.2]
        · intro S' hS'
          rw [Finset.mem_powersetCard] at hS'
          have hiS' : i ∉ S' := fun hmem ↦ (Finset.notMem_erase i T) (hS'.1 hmem)
          have hsub : insert i S' ⊆ T :=
            Finset.insert_subset hi (hS'.1.trans (Finset.erase_subset i T))
          have hcard : (insert i S').card = k := by
            rw [Finset.card_insert_of_notMem hiS', hS'.2]; omega
          obtain ⟨s, hs⟩ :=
            exists_row_kSubsetIncidenceMatrix (n := n) (k := k) (insert i S') hcard
          refine ⟨s, ?_, by rw [hs, Finset.erase_insert hiS']⟩
          simp only [J₁, J, Finset.mem_filter, Finset.mem_univ, true_and]
          change rowSupport (kSubsetIncidenceMatrix n k) s ⊆ T ∧
            i ∈ rowSupport (kSubsetIncidenceMatrix n k) s
          rw [hs]
          exact ⟨hsub, Finset.mem_insert_self i S'⟩
      have hsplit_card : J₁.card + J₀.card = J.card :=
        J.card_filter_add_card_filter_not (fun s ↦ i ∈ rowSupport A s)
      have hinner_split :
          ⟪hT_vec, V i⟫_ℝ = (∑ s ∈ J₁, ⟪U s, V i⟫_ℝ) + ∑ s ∈ J₀, ⟪U s, V i⟫_ℝ := by
        dsimp [hT_vec]; rw [sum_inner]
        exact (Finset.sum_filter_add_sum_filter_not J (fun s ↦ i ∈ rowSupport A s)
          (fun s ↦ ⟪U s, V i⟫_ℝ)).symm
      have hsum₁ : (J₁.card : ℝ) * m ≤ ∑ s ∈ J₁, ⟪U s, V i⟫_ℝ := by
        calc (J₁.card : ℝ) * m = ∑ _ ∈ J₁, m := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ s ∈ J₁, ⟪U s, V i⟫_ℝ := Finset.sum_le_sum fun s hs ↦ by
            simp only [J₁, Finset.mem_filter] at hs
            linarith [(hinner s i).1 ((mem_rowSupport_iff A s i).mp hs.2)]
      have hsum₀ : (J₀.card : ℝ) * (-1) ≤ ∑ s ∈ J₀, ⟪U s, V i⟫_ℝ := by
        calc (J₀.card : ℝ) * (-1) = ∑ _ ∈ J₀, (-1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ s ∈ J₀, ⟪U s, V i⟫_ℝ :=
            Finset.sum_le_sum fun s _ ↦ real_inner_ge_neg_one_of_unit (hU s) (hV i)
      have hJ_mul : (T.card : ℝ) * (J₁.card : ℝ) = (J.card : ℝ) * (k : ℝ) := by
        have hnat := Nat.add_one_mul_choose_eq (T.card - 1) (k - 1)
        rw [Nat.sub_add_cancel hT_pos, Nat.sub_add_cancel hk, ← hJ₁_card, ← hJ_card] at hnat
        exact_mod_cast hnat
      have hT_ineq : -m * (T.card : ℝ) ≤ (1 + m) * (k : ℝ) - (T.card : ℝ) := by
        have hm1_pos : 0 < 1 - m := sub_pos.mpr hm1
        have h1 := mul_le_mul_of_nonneg_right hT_bound hm1_pos.le
        have hdiv : (2 * (k : ℝ) * m / (1 - m)) * (1 - m) = 2 * (k : ℝ) * m :=
          div_mul_cancel₀ _ hm1_pos.ne'
        linarith
      have hscaled : (T.card : ℝ) * c' ≤
          (T.card : ℝ) * ((1 + m) * (J₁.card : ℝ) - (J.card : ℝ)) := by
        calc (T.card : ℝ) * c' = (J.card : ℝ) * (-m * (T.card : ℝ)) := by
              dsimp [c']; rw [hJ_card]; ring
          _ ≤ (J.card : ℝ) * ((1 + m) * (k : ℝ) - (T.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hT_ineq (Nat.cast_nonneg J.card)
          _ = (1 + m) * ((T.card : ℝ) * (J₁.card : ℝ)) - (T.card : ℝ) * (J.card : ℝ) := by
              rw [mul_sub, hJ_mul]; ring
          _ = (T.card : ℝ) * ((1 + m) * (J₁.card : ℝ) - (J.card : ℝ)) := by ring
      have hc'_le_lin : c' ≤ (1 + m) * (J₁.card : ℝ) - (J.card : ℝ) :=
        le_of_mul_le_mul_left hscaled (Nat.cast_pos.mpr hT_pos)
      have hJ₀_cast : (J₀.card : ℝ) = (J.card : ℝ) - (J₁.card : ℝ) := by
        have hnat : (J₁.card : ℝ) + (J₀.card : ℝ) = (J.card : ℝ) := by exact_mod_cast hsplit_card
        linarith
      linarith
    have hc'_le : ∀ j ∉ T, ⟪hT_vec, V j⟫_ℝ ≤ c' := fun j hj ↦ by
      dsimp [hT_vec]; rw [sum_inner]
      calc ∑ s ∈ J, ⟪U s, V j⟫_ℝ ≤ ∑ _ ∈ J, (-m) := Finset.sum_le_sum fun s hs ↦ by
            simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hs
            have h0 : A s j = 0 := by
              rw [kSubsetIncidenceMatrix_eq_zero_iff, ← rowSupport_kSubsetIncidenceMatrix]
              exact fun hmem ↦ hj (hs hmem)
            linarith [(hinner s j).2 h0]
        _ = c' := by rw [Finset.sum_const, nsmul_eq_mul, hJ_card]; dsimp [c']; ring
    have hex_not : ∃ j₀ : Fin n, j₀ ∉ T := by
      by_contra hnone; push Not at hnone
      have : n ≤ T.card := (Finset.card_fin n).symm.trans_le
        (Finset.card_le_card fun x _ ↦ hnone x)
      omega
    obtain ⟨j₀, hj₀⟩ := hex_not
    have hc'_neg : c' < 0 := by
      have : (0 : ℝ) < (T.card.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hT_lo)
      dsimp [c']; nlinarith
    have hvec_ne : hT_vec ≠ 0 := fun h0 ↦ by
      have hj₀_le := hc'_le j₀ hj₀; rw [h0, inner_zero_left] at hj₀_le; linarith
    exact normalize_separator hvec_ne hc'_ge hc'_le

/-- **Proposition `prop:margindownward` (`ProofsofMarginImportance.tex`)**: if `(U, V)` is a
margin-`m`, relative-bias-`0` embedding of `kSubsetIncidenceMatrix n k` with `0 < m < 1` and
`k ≤ n`, then every subset `T` with `max 1 (k - 2 * m * (n - k) / (1 - m)) ≤ T.card ≤ k` is
linearly separable by a unit vector `h`. -/
theorem downward_generalization_of_margin {d n k : ℕ} (hkn : k ≤ n) {m : ℝ} (hm0 : 0 < m)
    (hm1 : m < 1) {U : Fin (Nat.choose n k) → EuclideanSpace ℝ (Fin d)}
    {V : Fin n → EuclideanSpace ℝ (Fin d)}
    (hUV : IsMarginEmbedding (kSubsetIncidenceMatrix n k) m 0 U V)
    {T : Finset (Fin n)}
    (hT_lo : max (1 : ℝ) ((k : ℝ) - 2 * m * ((n : ℝ) - (k : ℝ)) / (1 - m)) ≤ (T.card : ℝ))
    (hT_hi : T.card ≤ k) :
    ∃ (h : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      ‖h‖ = 1 ∧ (∀ i ∈ T, c ≤ ⟪h, V i⟫_ℝ) ∧ (∀ j ∉ T, ⟪h, V j⟫_ℝ ≤ c) := by
  have hUV' := (isMarginEmbedding_iff (kSubsetIncidenceMatrix n k) m 0 U V).mp hUV
  have hU := hUV'.2.1; have hV := hUV'.2.2.1; have hinner := hUV'.2.2.2
  have hT1 : 1 ≤ T.card := by exact_mod_cast (le_max_left _ _).trans hT_lo
  have hT_bound : (k : ℝ) - 2 * m * ((n : ℝ) - (k : ℝ)) / (1 - m) ≤ (T.card : ℝ) :=
    (le_max_right _ _).trans hT_lo
  rcases eq_or_lt_of_le hT_hi with hTk | hTk_lt
  · obtain ⟨s, hs⟩ := exists_row_kSubsetIncidenceMatrix (n := n) (k := k) T hTk
    refine ⟨U s, 0, hU s, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · have h1 : kSubsetIncidenceMatrix n k s i = 1 := by
        rw [kSubsetIncidenceMatrix_eq_one_iff, ← rowSupport_kSubsetIncidenceMatrix, hs]; exact hi
      linarith [(hinner s i).1 h1]
    · have h0 : kSubsetIncidenceMatrix n k s j = 0 := by
        rw [kSubsetIncidenceMatrix_eq_zero_iff, ← rowSupport_kSubsetIncidenceMatrix, hs]; exact hj
      linarith [(hinner s j).2 h0]
  · classical
    let A := kSubsetIncidenceMatrix n k
    let J : Finset (Fin (Nat.choose n k)) := Finset.univ.filter fun s ↦ T ⊆ rowSupport A s
    let hT_vec : EuclideanSpace ℝ (Fin d) := ∑ s ∈ J, U s
    have hJ_card : J.card = (n - T.card).choose (k - T.card) := by
      have huniv : (Finset.univ \ T).card = n - T.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
          Fintype.card_fin]
      rw [← huniv, ← Finset.card_powersetCard]
      refine Finset.card_bij (fun s _ ↦ rowSupport A s \ T) ?_ ?_ ?_
      · intro s hs
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl, by
          rw [Finset.card_sdiff_of_subset hs, rowSupport_kSubsetIncidenceMatrix,
            (kSubsetEquiv n k s).2]⟩
      · intro s₁ hs₁ s₂ hs₂ h
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
        exact rowSupport_kSubsetIncidenceMatrix_injective n k <| by
          rw [← Finset.union_sdiff_of_subset hs₁, h, Finset.union_sdiff_of_subset hs₂]
      · intro S' hS'
        rw [Finset.mem_powersetCard] at hS'
        have hdisj : Disjoint T S' := disjoint_sdiff_self_right.mono_right hS'.1
        have hcard : (T ∪ S').card = k := by
          rw [Finset.card_union_of_disjoint hdisj, hS'.2]; omega
        obtain ⟨s, hs⟩ := exists_row_kSubsetIncidenceMatrix (n := n) (k := k) (T ∪ S') hcard
        refine ⟨s, ?_, by rw [hs, Finset.union_sdiff_cancel_left hdisj]⟩
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
        change T ⊆ rowSupport (kSubsetIncidenceMatrix n k) s
        rw [hs]
        exact Finset.subset_union_left
    let c' : ℝ := m * ((n - T.card).choose (k - T.card) : ℝ)
    have hc'_ge : ∀ i ∈ T, c' ≤ ⟪hT_vec, V i⟫_ℝ := fun i hi ↦ by
      dsimp [hT_vec]; rw [sum_inner]
      calc c' = ∑ _ ∈ J, m := by rw [Finset.sum_const, nsmul_eq_mul, hJ_card]; dsimp [c']; ring
        _ ≤ ∑ s ∈ J, ⟪U s, V i⟫_ℝ := Finset.sum_le_sum fun s hs ↦ by
          simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          linarith [(hinner s i).1 ((mem_rowSupport_iff A s i).mp (hs hi))]
    have hc'_le : ∀ j ∉ T, ⟪hT_vec, V j⟫_ℝ ≤ c' := by
      intro j hj
      let a := n - T.card - 1; let b := k - T.card - 1
      have ha_eq : n - T.card = a + 1 := by omega
      have hb_eq : k - T.card = b + 1 := by omega
      let J₁ : Finset (Fin (Nat.choose n k)) := J.filter fun s ↦ j ∈ rowSupport A s
      let J₀ : Finset (Fin (Nat.choose n k)) := J.filter fun s ↦ j ∉ rowSupport A s
      have hJ₁_card : J₁.card = a.choose b := by
        have hcard_ins : (insert j T).card = T.card + 1 := Finset.card_insert_of_notMem hj
        have huniv : (Finset.univ \ insert j T).card = a := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, hcard_ins]; omega
        have hb_sub : k - (insert j T).card = b := by omega
        rw [← huniv, ← hb_sub, ← Finset.card_powersetCard]
        refine Finset.card_bij (fun s _ ↦ rowSupport A s \ insert j T) ?_ ?_ ?_
        · intro s hs
          simp only [J₁, J, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          have hsub : insert j T ⊆ rowSupport A s := Finset.insert_subset hs.2 hs.1
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl, by
            rw [Finset.card_sdiff_of_subset hsub, rowSupport_kSubsetIncidenceMatrix,
              (kSubsetEquiv n k s).2]⟩
        · intro s₁ hs₁ s₂ hs₂ h
          simp only [J₁, J, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
          have h1 : insert j T ⊆ rowSupport A s₁ := Finset.insert_subset hs₁.2 hs₁.1
          have h2 : insert j T ⊆ rowSupport A s₂ := Finset.insert_subset hs₂.2 hs₂.1
          exact rowSupport_kSubsetIncidenceMatrix_injective n k <| by
            rw [← Finset.union_sdiff_of_subset h1, h, Finset.union_sdiff_of_subset h2]
        · intro S' hS'
          rw [Finset.mem_powersetCard] at hS'
          have hdisj : Disjoint (insert j T) S' := disjoint_sdiff_self_right.mono_right hS'.1
          have hcard : (insert j T ∪ S').card = k := by
            rw [Finset.card_union_of_disjoint hdisj, hS'.2, hcard_ins]; omega
          obtain ⟨s, hs⟩ :=
            exists_row_kSubsetIncidenceMatrix (n := n) (k := k) (insert j T ∪ S') hcard
          refine ⟨s, ?_, by rw [hs, Finset.union_sdiff_cancel_left hdisj]⟩
          simp only [J₁, J, Finset.mem_filter, Finset.mem_univ, true_and]
          change T ⊆ rowSupport (kSubsetIncidenceMatrix n k) s ∧
            j ∈ rowSupport (kSubsetIncidenceMatrix n k) s
          rw [hs]
          exact ⟨(Finset.subset_insert j T).trans Finset.subset_union_left,
            Finset.subset_union_left (Finset.mem_insert_self j T)⟩
      have hJ₀_card : J₀.card = a.choose (b + 1) := by
        have hsplit : J₁.card + J₀.card = J.card :=
          J.card_filter_add_card_filter_not (fun s ↦ j ∈ rowSupport A s)
        have hpas : J.card = a.choose b + a.choose (b + 1) := by
          rw [hJ_card, ha_eq, hb_eq, Nat.choose_succ_succ]
        omega
      have hinner_split :
          ⟪hT_vec, V j⟫_ℝ = (∑ s ∈ J₁, ⟪U s, V j⟫_ℝ) + ∑ s ∈ J₀, ⟪U s, V j⟫_ℝ := by
        dsimp [hT_vec]; rw [sum_inner]
        exact (Finset.sum_filter_add_sum_filter_not J (fun s ↦ j ∈ rowSupport A s)
          (fun s ↦ ⟪U s, V j⟫_ℝ)).symm
      have hsum₁ : ∑ s ∈ J₁, ⟪U s, V j⟫_ℝ ≤ (a.choose b : ℝ) := by
        calc ∑ s ∈ J₁, ⟪U s, V j⟫_ℝ ≤ ∑ _ ∈ J₁, (1 : ℝ) :=
              Finset.sum_le_sum fun s _ ↦ real_inner_le_one_of_unit (hU s) (hV j)
          _ = (a.choose b : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, hJ₁_card, mul_one]
      have hsum₀ : ∑ s ∈ J₀, ⟪U s, V j⟫_ℝ ≤ -m * (a.choose (b + 1) : ℝ) := by
        calc ∑ s ∈ J₀, ⟪U s, V j⟫_ℝ ≤ ∑ _ ∈ J₀, (-m) := Finset.sum_le_sum fun s hs ↦ by
              simp only [J₀, Finset.mem_filter] at hs
              have h0 : A s j = 0 := by
                rw [kSubsetIncidenceMatrix_eq_zero_iff, ← rowSupport_kSubsetIncidenceMatrix]
                exact hs.2
              linarith [(hinner s j).2 h0]
          _ = -m * (a.choose (b + 1) : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, hJ₀_card, mul_comm]
      have hchoose_mul : (a.choose (b + 1) : ℝ) * ((k : ℝ) - (T.card : ℝ)) =
          (a.choose b : ℝ) * ((n : ℝ) - (k : ℝ)) := by
        have hcast : (a.choose (b + 1) : ℝ) * ((b + 1 : ℕ) : ℝ) =
            (a.choose b : ℝ) * ((a - b : ℕ) : ℝ) := by exact_mod_cast Nat.choose_succ_right_eq a b
        have hkb : ((b + 1 : ℕ) : ℝ) = (k : ℝ) - (T.card : ℝ) := by
          have h1 : ((b + 1 : ℕ) : ℝ) + (T.card : ℝ) = (k : ℝ) := by
            exact_mod_cast (by omega : b + 1 + T.card = k)
          linarith
        have hnk : ((a - b : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := by
          have h1 : ((a - b : ℕ) : ℝ) + (k : ℝ) = (n : ℝ) := by
            exact_mod_cast (by omega : a - b + k = n)
          linarith
        rwa [hkb, hnk] at hcast
      have hT_ineq : (1 - m) * ((k : ℝ) - (T.card : ℝ)) ≤ 2 * m * ((n : ℝ) - (k : ℝ)) := by
        have hm1_pos : 0 < 1 - m := sub_pos.mpr hm1
        have h1 := mul_le_mul_of_nonneg_right hT_bound hm1_pos.le
        have hdiv : (2 * m * ((n : ℝ) - (k : ℝ)) / (1 - m)) * (1 - m) =
            2 * m * ((n : ℝ) - (k : ℝ)) := div_mul_cancel₀ _ hm1_pos.ne'
        linarith
      have hchoose_ineq : (1 - m) * (a.choose b : ℝ) ≤ 2 * m * (a.choose (b + 1) : ℝ) := by
        have hscaled : ((1 - m) * (a.choose b : ℝ)) * ((k : ℝ) - (T.card : ℝ)) ≤
            (2 * m * (a.choose (b + 1) : ℝ)) * ((k : ℝ) - (T.card : ℝ)) := by
          calc ((1 - m) * (a.choose b : ℝ)) * ((k : ℝ) - (T.card : ℝ))
              = (a.choose b : ℝ) * ((1 - m) * ((k : ℝ) - (T.card : ℝ))) := by ring
            _ ≤ (a.choose b : ℝ) * (2 * m * ((n : ℝ) - (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hT_ineq (Nat.cast_nonneg _)
            _ = 2 * m * ((a.choose b : ℝ) * ((n : ℝ) - (k : ℝ))) := by ring
            _ = 2 * m * ((a.choose (b + 1) : ℝ) * ((k : ℝ) - (T.card : ℝ))) := by rw [hchoose_mul]
            _ = (2 * m * (a.choose (b + 1) : ℝ)) * ((k : ℝ) - (T.card : ℝ)) := by ring
        exact le_of_mul_le_mul_right hscaled (sub_pos.mpr (Nat.cast_lt.mpr hTk_lt))
      have hc'_eq : c' = m * ((a.choose b : ℝ) + (a.choose (b + 1) : ℝ)) := by
        have hpas : (n - T.card).choose (k - T.card) = a.choose b + a.choose (b + 1) := by
          rw [ha_eq, hb_eq, Nat.choose_succ_succ]
        dsimp [c']; rw [hpas, Nat.cast_add]
      linarith
    have hc'_pos : 0 < c' := by
      have : (0 : ℝ) < ((n - T.card).choose (k - T.card) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      dsimp [c']; exact mul_pos hm0 this
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hT1
    have hvec_ne : hT_vec ≠ 0 := fun h0 ↦ by
      have hge := hc'_ge i₀ hi₀; rw [h0, inner_zero_left] at hge; linarith
    exact normalize_separator hvec_ne hc'_ge hc'_le

end Generalization

/-! ## 2. Robustness and Margin -/

section Robustness

/-- **Proposition `prop:marginrobustness` (query perturbation, `ProofsofMarginImportance.tex`)**:
for an `L`-Lipschitz query encoder `g`, any query perturbation `Q'` with `dist Q' (Q j) < m / L`
preserves strict separation at threshold `τ`. -/
theorem robustness_of_margin_query {d N n : ℕ} {𝒪 𝒬 : Type*} [MetricSpace 𝒬]
    {A : Matrix (Fin N) (Fin n) ℝ} {m τ : ℝ} {L : NNReal} (hL : 0 < (L : ℝ))
    {f : 𝒪 → EuclideanSpace ℝ (Fin d)} {g : 𝒬 → EuclideanSpace ℝ (Fin d)}
    (hg : LipschitzWith L g) {Q : Fin N → 𝒬} {O : Fin n → 𝒪}
    (hUV : IsMarginEmbedding A m τ (g ∘ Q) (f ∘ O))
    (j : Fin N) {Q' : 𝒬} (hdist : dist Q' (Q j) < m / (L : ℝ)) (i : Fin n) :
    (A j i = 1 → τ < ⟪g Q', f (O i)⟫_ℝ) ∧ (A j i = 0 → ⟪g Q', f (O i)⟫_ℝ < τ) := by
  have hUV' := (isMarginEmbedding_iff A m τ (g ∘ Q) (f ∘ O)).mp hUV
  have hL_ne : L ≠ 0 := fun h0 ↦ by simp [h0] at hL
  have hnorm_diff : ‖g Q' - g (Q j)‖ < m := by
    rw [← dist_eq_norm]
    calc dist (g Q') (g (Q j)) < (L : ℝ) * (m / (L : ℝ)) := hg.dist_lt_mul_of_lt hL_ne hdist
      _ = m := mul_div_cancel₀ m hL.ne'
  have hfi : ‖f (O i)‖ = 1 := hUV'.2.2.1 i
  have habs : |⟪g Q' - g (Q j), f (O i)⟫_ℝ| < m := by
    calc |⟪g Q' - g (Q j), f (O i)⟫_ℝ|
        ≤ ‖g Q' - g (Q j)‖ * ‖f (O i)‖ := abs_real_inner_le_norm _ _
      _ = ‖g Q' - g (Q j)‖ := by rw [hfi, mul_one]
      _ < m := hnorm_diff
  have hdiff : ⟪g Q', f (O i)⟫_ℝ = ⟪g Q' - g (Q j), f (O i)⟫_ℝ + ⟪g (Q j), f (O i)⟫_ℝ := by
    rw [inner_sub_left]; ring
  have hlt := abs_lt.mp habs
  refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩
  · have hle : τ + m ≤ ⟪g (Q j), f (O i)⟫_ℝ := (hUV'.2.2.2 j i).1 h1
    linarith
  · have hle : ⟪g (Q j), f (O i)⟫_ℝ ≤ τ - m := (hUV'.2.2.2 j i).2 h0
    linarith

/-- **Proposition `prop:marginrobustness` (object perturbation, `ProofsofMarginImportance.tex`)**:
for an `L`-Lipschitz object encoder `f`, any object perturbation `O'` with `dist O' (O i) < m / L`
preserves strict separation at threshold `τ`. -/
theorem robustness_of_margin_object {d N n : ℕ} {𝒪 𝒬 : Type*} [MetricSpace 𝒪]
    {A : Matrix (Fin N) (Fin n) ℝ} {m τ : ℝ} {L : NNReal} (hL : 0 < (L : ℝ))
    {f : 𝒪 → EuclideanSpace ℝ (Fin d)} {g : 𝒬 → EuclideanSpace ℝ (Fin d)}
    (hf : LipschitzWith L f) {Q : Fin N → 𝒬} {O : Fin n → 𝒪}
    (hUV : IsMarginEmbedding A m τ (g ∘ Q) (f ∘ O))
    (j : Fin N) (i : Fin n) {O' : 𝒪} (hdist : dist O' (O i) < m / (L : ℝ)) :
    (A j i = 1 → τ < ⟪g (Q j), f O'⟫_ℝ) ∧ (A j i = 0 → ⟪g (Q j), f O'⟫_ℝ < τ) := by
  have hUV' := (isMarginEmbedding_iff A m τ (g ∘ Q) (f ∘ O)).mp hUV
  have hL_ne : L ≠ 0 := fun h0 ↦ by simp [h0] at hL
  have hnorm_diff : ‖f O' - f (O i)‖ < m := by
    rw [← dist_eq_norm]
    calc dist (f O') (f (O i)) < (L : ℝ) * (m / (L : ℝ)) := hf.dist_lt_mul_of_lt hL_ne hdist
      _ = m := mul_div_cancel₀ m hL.ne'
  have hgj : ‖g (Q j)‖ = 1 := hUV'.2.1 j
  have habs : |⟪g (Q j), f O' - f (O i)⟫_ℝ| < m := by
    calc |⟪g (Q j), f O' - f (O i)⟫_ℝ|
        ≤ ‖g (Q j)‖ * ‖f O' - f (O i)‖ := abs_real_inner_le_norm _ _
      _ = ‖f O' - f (O i)‖ := by rw [hgj, one_mul]
      _ < m := hnorm_diff
  have hdiff : ⟪g (Q j), f O'⟫_ℝ = ⟪g (Q j), f O' - f (O i)⟫_ℝ + ⟪g (Q j), f (O i)⟫_ℝ := by
    rw [inner_sub_right]; ring
  have hlt := abs_lt.mp habs
  refine ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩
  · have hle : τ + m ≤ ⟪g (Q j), f (O i)⟫_ℝ := (hUV'.2.2.2 j i).1 h1
    linarith
  · have hle : ⟪g (Q j), f (O i)⟫_ℝ ≤ τ - m := (hUV'.2.2.2 j i).2 h0
    linarith

/-- **Proposition `prop:marginrobustness` (`ProofsofMarginImportance.tex`)**: if both encoders `f`
and `g` are `L`-Lipschitz with `L > 0`, then perturbations of radius `< m / L` of either queries
or objects preserve perfect retrieval at threshold `τ`. -/
theorem robustness_of_margin {d N n : ℕ} {𝒪 𝒬 : Type*} [MetricSpace 𝒪] [MetricSpace 𝒬]
    {A : Matrix (Fin N) (Fin n) ℝ} {m τ : ℝ} {L : NNReal} (hL : 0 < (L : ℝ))
    {f : 𝒪 → EuclideanSpace ℝ (Fin d)} {g : 𝒬 → EuclideanSpace ℝ (Fin d)}
    (hf : LipschitzWith L f) (hg : LipschitzWith L g) {Q : Fin N → 𝒬} {O : Fin n → 𝒪}
    (hUV : IsMarginEmbedding A m τ (g ∘ Q) (f ∘ O)) :
    (∀ j {Q' : 𝒬}, dist Q' (Q j) < m / (L : ℝ) → ∀ i,
      (A j i = 1 → τ < ⟪g Q', f (O i)⟫_ℝ) ∧ (A j i = 0 → ⟪g Q', f (O i)⟫_ℝ < τ)) ∧
    (∀ i {O' : 𝒪}, dist O' (O i) < m / (L : ℝ) → ∀ j,
      (A j i = 1 → τ < ⟪g (Q j), f O'⟫_ℝ) ∧ (A j i = 0 → ⟪g (Q j), f O'⟫_ℝ < τ)) :=
  ⟨fun j _ hdist i ↦ robustness_of_margin_query hL hg hUV j hdist i,
    fun i _ hdist j ↦ robustness_of_margin_object hL hf hUV j i hdist⟩

end Robustness

/-! ## 3. Maximal-Margin Embeddings and Sigmoid Loss -/

section SigmoidLoss

/-- Sigmoid contrastive loss over `(U, V)` with inverse temperature `t` and bias `b`. -/
noncomputable def sigmoidLoss {d N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (U : Fin N → EuclideanSpace ℝ (Fin d)) (V : Fin n → EuclideanSpace ℝ (Fin d))
    (t b : ℝ) : ℝ :=
  ∑ j : Fin N, ∑ i : Fin n,
    Real.log (1 + Real.exp (-entrySign A j i * (t * ⟪U j, V i⟫_ℝ - b)))

/-- Definitional unfolding of `sigmoidLoss`. -/
theorem sigmoidLoss_def {d N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (U : Fin N → EuclideanSpace ℝ (Fin d)) (V : Fin n → EuclideanSpace ℝ (Fin d)) (t b : ℝ) :
    sigmoidLoss A U V t b =
      ∑ j : Fin N, ∑ i : Fin n,
        Real.log (1 + Real.exp (-entrySign A j i * (t * ⟪U j, V i⟫_ℝ - b))) := by rfl

private lemma log_one_add_exp_nonneg (x : ℝ) : 0 ≤ Real.log (1 + Real.exp x) :=
  Real.log_nonneg (by linarith [Real.exp_pos x])

private lemma single_le_sigmoidLoss {d N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (U : Fin N → EuclideanSpace ℝ (Fin d)) (V : Fin n → EuclideanSpace ℝ (Fin d))
    (t b : ℝ) (j : Fin N) (i : Fin n) :
    Real.log (1 + Real.exp (-entrySign A j i * (t * ⟪U j, V i⟫_ℝ - b))) ≤
      sigmoidLoss A U V t b := by
  rw [sigmoidLoss_def]
  have h1 :
      Real.log (1 + Real.exp (-entrySign A j i * (t * ⟪U j, V i⟫_ℝ - b))) ≤
        ∑ i' : Fin n,
          Real.log (1 + Real.exp (-entrySign A j i' * (t * ⟪U j, V i'⟫_ℝ - b))) :=
    Finset.single_le_sum
      (f := fun i' ↦ Real.log (1 + Real.exp (-entrySign A j i' * (t * ⟪U j, V i'⟫_ℝ - b))))
      (fun i' _ ↦ log_one_add_exp_nonneg _) (Finset.mem_univ i)
  have h2 :
      ∑ i' : Fin n,
          Real.log (1 + Real.exp (-entrySign A j i' * (t * ⟪U j, V i'⟫_ℝ - b))) ≤
        ∑ j' : Fin N, ∑ i' : Fin n,
          Real.log (1 + Real.exp (-entrySign A j' i' * (t * ⟪U j', V i'⟫_ℝ - b))) :=
    Finset.single_le_sum
      (f := fun j' ↦ ∑ i' : Fin n,
        Real.log (1 + Real.exp (-entrySign A j' i' * (t * ⟪U j', V i'⟫_ℝ - b))))
      (fun j' _ ↦ Finset.sum_nonneg fun _ _ ↦ log_one_add_exp_nonneg _) (Finset.mem_univ j)
  exact h1.trans h2

/-- Sigmoid loss is always nonnegative. -/
theorem sigmoidLoss_nonneg {d N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (U : Fin N → EuclideanSpace ℝ (Fin d)) (V : Fin n → EuclideanSpace ℝ (Fin d)) (t b : ℝ) :
    0 ≤ sigmoidLoss A U V t b := by
  rw [sigmoidLoss_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ log_one_add_exp_nonneg _

/-- Equivalent `(-1)^{A_{ji}}` formulation of `sigmoidLoss`. -/
theorem sigmoidLoss_eq_sum_neg_one_pow {d N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (U : Fin N → EuclideanSpace ℝ (Fin d)) (V : Fin n → EuclideanSpace ℝ (Fin d)) (t b : ℝ) :
    sigmoidLoss A U V t b =
      ∑ j : Fin N, ∑ i : Fin n,
        Real.log (1 + Real.exp ((-1 : ℝ) ^ (if A j i = 1 then (1 : ℕ) else 0) *
          (t * ⟪U j, V i⟫_ℝ - b))) := by
  rw [sigmoidLoss_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h1 : A j i = 1
  · rw [entrySign_of_eq_one h1, ite_eq_left_iff.mpr fun h ↦ absurd h1 h, pow_one]
  · have hsign : entrySign A j i = -1 := by
      rw [entrySign_def, ite_eq_right_iff.mpr fun h ↦ absurd h h1]
    rw [hsign, ite_eq_right_iff.mpr fun h ↦ absurd h h1, pow_zero, neg_neg]

/-- **Proposition `prop:marginsigmoid` (Part 1, `ProofsofMarginImportance.tex`)**: if
`sigmoidLoss A U V t b < log 2` with `t > 0` and unit-norm `(U, V)`, then `(U, V)` forms a
positive-margin embedding of `A` at relative bias `b / t`. -/
theorem exists_margin_of_sigmoidLoss_lt_log_two {d N n : ℕ} {A : Matrix (Fin N) (Fin n) ℝ}
    (hA : IsBinaryMatrix A) {U : Fin N → EuclideanSpace ℝ (Fin d)}
    {V : Fin n → EuclideanSpace ℝ (Fin d)} (hU : ∀ j, ‖U j‖ = 1) (hV : ∀ i, ‖V i‖ = 1)
    {t b : ℝ} (ht : 0 < t) (hloss : sigmoidLoss A U V t b < Real.log 2) :
    ∃ m > 0, IsMarginEmbedding A m (b / t) U V := by
  by_cases hne : N = 0 ∨ n = 0
  · refine ⟨1, one_pos, (isMarginEmbedding_iff A 1 (b / t) U V).mpr ⟨zero_le_one, hU, hV,
      fun j i ↦ ?_⟩⟩
    rcases hne with rfl | rfl
    · exact j.elim0
    · exact i.elim0
  · have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h ↦ hne (Or.inl h)
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h ↦ hne (Or.inr h)
    have hne_univ : (Finset.univ : Finset (Fin N × Fin n)).Nonempty :=
      ⟨(⟨0, hN_pos⟩, ⟨0, hn_pos⟩), Finset.mem_univ _⟩
    let γ : Fin N × Fin n → ℝ := fun p ↦ entrySign A p.1 p.2 * (⟪U p.1, V p.2⟫_ℝ - b / t)
    have hγ_pos : ∀ p : Fin N × Fin n, 0 < γ p := fun ⟨j, i⟩ ↦ by
      have hterm_lt :
          Real.log (1 + Real.exp (-entrySign A j i * (t * ⟪U j, V i⟫_ℝ - b))) < Real.log 2 :=
        (single_le_sigmoidLoss A U V t b j i).trans_lt hloss
      have hexp_add_lt : 1 + Real.exp (-entrySign A j i * (t * ⟪U j, V i⟫_ℝ - b)) < 2 :=
        (Real.log_lt_log_iff (by positivity) two_pos).mp hterm_lt
      have harg_neg : -entrySign A j i * (t * ⟪U j, V i⟫_ℝ - b) < 0 :=
        Real.exp_lt_one_iff.mp (by linarith)
      have hmul : t * γ (j, i) = -(-entrySign A j i * (t * ⟪U j, V i⟫_ℝ - b)) := by
        dsimp [γ]
        calc t * (entrySign A j i * (⟪U j, V i⟫_ℝ - b / t))
            = entrySign A j i * (t * ⟪U j, V i⟫_ℝ - t * (b / t)) := by ring
          _ = -(-entrySign A j i * (t * ⟪U j, V i⟫_ℝ - b)) := by
            rw [mul_div_cancel₀ b ht.ne']; ring
      nlinarith
    let m : ℝ := (Finset.univ : Finset (Fin N × Fin n)).inf' hne_univ γ
    have hm_pos : 0 < m := (Finset.lt_inf'_iff hne_univ).mpr fun p _ ↦ hγ_pos p
    refine ⟨m, hm_pos, (isMarginEmbedding_iff A m (b / t) U V).mpr ⟨hm_pos.le, hU, hV,
      fun j i ↦ ?_⟩⟩
    have hm_le : m ≤ γ (j, i) := Finset.inf'_le γ (Finset.mem_univ (j, i))
    rcases (isBinaryMatrix_iff A).mp hA j i with h0 | h1
    · refine ⟨fun h1' ↦ by linarith, fun _ ↦ ?_⟩
      dsimp [γ] at hm_le; rw [entrySign_of_eq_zero h0] at hm_le; linarith
    · refine ⟨fun _ ↦ ?_, fun h0' ↦ by linarith⟩
      dsimp [γ] at hm_le; rw [entrySign_of_eq_one h1] at hm_le; linarith

/-- Exact margin `m_*` of `(U, V)` with respect to `A` and relative bias `τ`. -/
noncomputable def exactEmbeddingMargin {d N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    (A : Matrix (Fin N) (Fin n) ℝ) (U : Fin N → EuclideanSpace ℝ (Fin d))
    (V : Fin n → EuclideanSpace ℝ (Fin d)) (τ : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin N × Fin n)).inf' ⟨(⟨0, hN⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
    fun p ↦ entrySign A p.1 p.2 * (⟪U p.1, V p.2⟫_ℝ - τ)

/-- Definitional unfolding of `exactEmbeddingMargin`. -/
theorem exactEmbeddingMargin_def {d N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    (A : Matrix (Fin N) (Fin n) ℝ) (U : Fin N → EuclideanSpace ℝ (Fin d))
    (V : Fin n → EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    exactEmbeddingMargin hN hn A U V τ =
      (Finset.univ : Finset (Fin N × Fin n)).inf' ⟨(⟨0, hN⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
        fun p ↦ entrySign A p.1 p.2 * (⟪U p.1, V p.2⟫_ℝ - τ) := by rfl

/-- Every entrywise signed margin is at least `exactEmbeddingMargin`. -/
theorem exactEmbeddingMargin_le {d N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    (A : Matrix (Fin N) (Fin n) ℝ) (U : Fin N → EuclideanSpace ℝ (Fin d))
    (V : Fin n → EuclideanSpace ℝ (Fin d)) (τ : ℝ) (j : Fin N) (i : Fin n) :
    exactEmbeddingMargin hN hn A U V τ ≤ entrySign A j i * (⟪U j, V i⟫_ℝ - τ) := by
  rw [exactEmbeddingMargin_def]
  exact Finset.inf'_le (fun p : Fin N × Fin n ↦ entrySign A p.1 p.2 * (⟪U p.1, V p.2⟫_ℝ - τ))
    (Finset.mem_univ (j, i))

/-- There exists a pair `(j, i)` attaining `exactEmbeddingMargin`. -/
theorem exists_eq_exactEmbeddingMargin {d N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    (A : Matrix (Fin N) (Fin n) ℝ) (U : Fin N → EuclideanSpace ℝ (Fin d))
    (V : Fin n → EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    ∃ (j : Fin N) (i : Fin n),
      entrySign A j i * (⟪U j, V i⟫_ℝ - τ) = exactEmbeddingMargin hN hn A U V τ := by
  rw [exactEmbeddingMargin_def]
  obtain ⟨⟨j, i⟩, _, hmem⟩ := Finset.exists_mem_eq_inf'
    (s := (Finset.univ : Finset (Fin N × Fin n))) ⟨(⟨0, hN⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
    (fun p : Fin N × Fin n ↦ entrySign A p.1 p.2 * (⟪U p.1, V p.2⟫_ℝ - τ))
  exact ⟨j, i, hmem.symm⟩

/-- Unit vectors with nonnegative `exactEmbeddingMargin` form an `IsMarginEmbedding`. -/
theorem isMarginEmbedding_exactEmbeddingMargin {d N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    (A : Matrix (Fin N) (Fin n) ℝ) {U : Fin N → EuclideanSpace ℝ (Fin d)}
    {V : Fin n → EuclideanSpace ℝ (Fin d)} (hU : ∀ j, ‖U j‖ = 1) (hV : ∀ i, ‖V i‖ = 1)
    (τ : ℝ) (hm : 0 ≤ exactEmbeddingMargin hN hn A U V τ) :
    IsMarginEmbedding A (exactEmbeddingMargin hN hn A U V τ) τ U V := by
  rw [isMarginEmbedding_iff]
  refine ⟨hm, hU, hV, fun j i ↦ ⟨fun h1 ↦ ?_, fun h0 ↦ ?_⟩⟩
  · have hle := exactEmbeddingMargin_le hN hn A U V τ j i
    rw [entrySign_of_eq_one h1] at hle; linarith
  · have hle := exactEmbeddingMargin_le hN hn A U V τ j i
    rw [entrySign_of_eq_zero h0] at hle; linarith

/-- **Proposition `prop:marginsigmoid` (Part 2, `ProofsofMarginImportance.tex`)**: if `(U, V)` has
positive exact margin `m_* > 0` at relative bias `τ`, then
`(1 / T) * log (sigmoidLoss A U V T (T * τ)) → -m_*` as `T → +∞`. -/
theorem tendsto_div_log_sigmoidLoss {d N n : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n)
    {A : Matrix (Fin N) (Fin n) ℝ} (hA : IsBinaryMatrix A)
    {U : Fin N → EuclideanSpace ℝ (Fin d)} {V : Fin n → EuclideanSpace ℝ (Fin d)} {τ : ℝ}
    (hm : 0 < exactEmbeddingMargin hN hn A U V τ)
    (hUV : IsMarginEmbedding A (exactEmbeddingMargin hN hn A U V τ) τ U V) :
    Filter.Tendsto (fun T : ℝ ↦ (1 / T) * Real.log (sigmoidLoss A U V T (T * τ)))
      Filter.atTop (nhds (-exactEmbeddingMargin hN hn A U V τ)) := by
  set mstar : ℝ := exactEmbeddingMargin hN hn A U V τ
  have hUV' := (isMarginEmbedding_iff A mstar τ U V).mp hUV
  have hmargin : ∀ j i, mstar ≤ entrySign A j i * (⟪U j, V i⟫_ℝ - τ) := fun j i ↦ by
    rcases (isBinaryMatrix_iff A).mp hA j i with h0 | h1
    · rw [entrySign_of_eq_zero h0]; linarith [(hUV'.2.2.2 j i).2 h0]
    · rw [entrySign_of_eq_one h1]; linarith [(hUV'.2.2.2 j i).1 h1]
  obtain ⟨j₀, i₀, hj₀i₀⟩ := exists_eq_exactEmbeddingMargin hN hn A U V τ
  have hsingle_T : ∀ T : ℝ,
      Real.log (1 + Real.exp (-T * mstar)) ≤ sigmoidLoss A U V T (T * τ) := fun T ↦ by
    have hle := single_le_sigmoidLoss A U V T (T * τ) j₀ i₀
    have harg : -entrySign A j₀ i₀ * (T * ⟪U j₀, V i₀⟫_ℝ - T * τ) = -T * mstar := by
      have hm_eq : entrySign A j₀ i₀ * (⟪U j₀, V i₀⟫_ℝ - τ) = mstar := hj₀i₀
      rw [← hm_eq]; ring
    rwa [harg] at hle
  have hNn_pos : (0 : ℝ) < (N : ℝ) * (n : ℝ) := by positivity
  have hlo : ∀ᶠ T in Filter.atTop,
      -mstar - Real.log 2 / T ≤ (1 / T) * Real.log (sigmoidLoss A U V T (T * τ)) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    have hexp_le_one : Real.exp (-T * mstar) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hlog_ge :
        (1 / 2 : ℝ) * Real.exp (-T * mstar) ≤ Real.log (1 + Real.exp (-T * mstar)) := by
      set x : ℝ := Real.exp (-T * mstar)
      have hx0 : 0 ≤ x := (Real.exp_pos _).le
      have h1 : (1 / 2 : ℝ) * x ≤ 2 * x / (x + 2) := by
        rw [le_div_iff₀ (by linarith)]; nlinarith [hx0, hexp_le_one]
      exact h1.trans (Real.le_log_one_add_of_nonneg hx0)
    have hlog_ineq : Real.log ((1 / 2 : ℝ) * Real.exp (-T * mstar)) ≤
        Real.log (sigmoidLoss A U V T (T * τ)) :=
      Real.log_le_log (by positivity) (hlog_ge.trans (hsingle_T T))
    have hlog_lhs : Real.log ((1 / 2 : ℝ) * Real.exp (-T * mstar)) = -T * mstar - Real.log 2 := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, one_div, Real.log_inv]
      ring
    rw [hlog_lhs] at hlog_ineq
    have hmul := mul_le_mul_of_nonneg_left hlog_ineq (one_div_nonneg.mpr hT.le)
    calc -mstar - Real.log 2 / T = (1 / T) * (-T * mstar - Real.log 2) := by field_simp [hT.ne']
      _ ≤ (1 / T) * Real.log (sigmoidLoss A U V T (T * τ)) := hmul
  have hhi : ∀ᶠ T in Filter.atTop,
      (1 / T) * Real.log (sigmoidLoss A U V T (T * τ)) ≤ -mstar + Real.log ((N : ℝ) * n) / T := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
    have hloss_pos : 0 < sigmoidLoss A U V T (T * τ) :=
      lt_of_lt_of_le (Real.log_pos (by linarith [Real.exp_pos (-T * mstar)])) (hsingle_T T)
    have hloss_le : sigmoidLoss A U V T (T * τ) ≤ (N : ℝ) * (n : ℝ) * Real.exp (-T * mstar) := by
      rw [sigmoidLoss_def]
      calc ∑ j : Fin N, ∑ i : Fin n,
              Real.log (1 + Real.exp (-entrySign A j i * (T * ⟪U j, V i⟫_ℝ - T * τ)))
          ≤ ∑ _ : Fin N, ∑ _ : Fin n, Real.exp (-T * mstar) := by
            refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
            have harg : -entrySign A j i * (T * ⟪U j, V i⟫_ℝ - T * τ) =
                -T * (entrySign A j i * (⟪U j, V i⟫_ℝ - τ)) := by ring
            rw [harg]
            exact ((Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)).trans
              (Real.exp_le_exp.mpr (by nlinarith [hmargin j i]))
        _ = (N : ℝ) * (n : ℝ) * Real.exp (-T * mstar) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hlog_ineq : Real.log (sigmoidLoss A U V T (T * τ)) ≤
        Real.log ((N : ℝ) * (n : ℝ) * Real.exp (-T * mstar)) :=
      Real.log_le_log hloss_pos hloss_le
    have hlog_rhs : Real.log ((N : ℝ) * (n : ℝ) * Real.exp (-T * mstar)) =
        -T * mstar + Real.log ((N : ℝ) * n) := by
      rw [Real.log_mul hNn_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    rw [hlog_rhs] at hlog_ineq
    have hmul := mul_le_mul_of_nonneg_left hlog_ineq (one_div_nonneg.mpr hT.le)
    calc (1 / T) * Real.log (sigmoidLoss A U V T (T * τ))
        ≤ (1 / T) * (-T * mstar + Real.log ((N : ℝ) * n)) := hmul
      _ = -mstar + Real.log ((N : ℝ) * n) / T := by field_simp [hT.ne']
  have htend_lo : Filter.Tendsto (fun T : ℝ ↦ -mstar - Real.log 2 / T)
      Filter.atTop (nhds (-mstar)) := by
    simpa using (tendsto_const_nhds (x := -mstar)).sub
      (Filter.tendsto_id.const_div_atTop (Real.log 2))
  have htend_hi : Filter.Tendsto (fun T : ℝ ↦ -mstar + Real.log ((N : ℝ) * n) / T)
      Filter.atTop (nhds (-mstar)) := by
    simpa using (tendsto_const_nhds (x := -mstar)).add
      (Filter.tendsto_id.const_div_atTop (Real.log ((N : ℝ) * n)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lo htend_hi hlo hhi

end SigmoidLoss

/-! ## 4. Large Margins and Quantization -/

section Quantization

private lemma sphere_nonempty_of_one_le_dim {d : ℕ} (hd : 1 ≤ d) :
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty := by
  refine ⟨EuclideanSpace.single ⟨0, hd⟩ 1, ?_⟩
  rw [Metric.mem_sphere, dist_zero_right]
  simp

private lemma margin_half_of_cover_nearest {d N n : ℕ} {A : Matrix (Fin N) (Fin n) ℝ} {m : ℝ}
    (hm : 0 < m) {U : Fin N → EuclideanSpace ℝ (Fin d)} {V : Fin n → EuclideanSpace ℝ (Fin d)}
    (hUV : IsMarginEmbedding A m 0 U V) {C : Finset (EuclideanSpace ℝ (Fin d))}
    (hC_sub : (C : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1)
    (hC_cov :
      Metric.IsCover (Real.toNNReal (m / 4)) (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) C)
    {U' : Fin N → EuclideanSpace ℝ (Fin d)} {V' : Fin n → EuclideanSpace ℝ (Fin d)}
    (hU' : ∀ j, U' j ∈ C ∧ ∀ x ∈ C, ‖U' j - U j‖ ≤ ‖x - U j‖)
    (hV' : ∀ i, V' i ∈ C ∧ ∀ x ∈ C, ‖V' i - V i‖ ≤ ‖x - V i‖) :
    IsMarginEmbedding A (m / 2) 0 U' V' := by
  have hUV' := (isMarginEmbedding_iff A m 0 U V).mp hUV
  have hm4_pos : 0 < m / 4 := by linarith
  have hη_coe : ((Real.toNNReal (m / 4) : ℝ≥0) : ℝ) = m / 4 := Real.coe_toNNReal _ hm4_pos.le
  have hU'_norm : ∀ j, ‖U' j‖ = 1 := fun j ↦ by
    simpa [Metric.mem_sphere, dist_zero_right] using hC_sub (hU' j).1
  have hV'_norm : ∀ i, ‖V' i‖ = 1 := fun i ↦ by
    simpa [Metric.mem_sphere, dist_zero_right] using hC_sub (hV' i).1
  have hU'_dist : ∀ j, ‖U' j - U j‖ ≤ m / 4 := fun j ↦ by
    have hUj : U j ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]; exact hUV'.2.1 j
    obtain ⟨x, hxC, hxu⟩ := hC_cov.exists_norm_sub_le hUj
    calc ‖U' j - U j‖ ≤ ‖x - U j‖ := (hU' j).2 x (Finset.mem_coe.mp hxC)
      _ = ‖U j - x‖ := norm_sub_rev x (U j)
      _ ≤ m / 4 := by simpa only [hη_coe] using hxu
  have hV'_dist : ∀ i, ‖V' i - V i‖ ≤ m / 4 := fun i ↦ by
    have hVi : V i ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]; exact hUV'.2.2.1 i
    obtain ⟨x, hxC, hxv⟩ := hC_cov.exists_norm_sub_le hVi
    calc ‖V' i - V i‖ ≤ ‖x - V i‖ := (hV' i).2 x (Finset.mem_coe.mp hxC)
      _ = ‖V i - x‖ := norm_sub_rev x (V i)
      _ ≤ m / 4 := by simpa only [hη_coe] using hxv
  rw [isMarginEmbedding_iff]
  refine ⟨by linarith, hU'_norm, hV'_norm, fun j i ↦ ?_⟩
  have hdiff : |⟪U' j, V' i⟫_ℝ - ⟪U j, V i⟫_ℝ| ≤ m / 2 := by
    have hid : ⟪U' j, V' i⟫_ℝ - ⟪U j, V i⟫_ℝ =
        ⟪U' j - U j, V' i⟫_ℝ + ⟪U j, V' i - V i⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right]; ring
    rw [hid]
    calc |⟪U' j - U j, V' i⟫_ℝ + ⟪U j, V' i - V i⟫_ℝ|
        ≤ |⟪U' j - U j, V' i⟫_ℝ| + |⟪U j, V' i - V i⟫_ℝ| := abs_add_le _ _
      _ ≤ ‖U' j - U j‖ * ‖V' i‖ + ‖U j‖ * ‖V' i - V i‖ :=
        add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ (m / 4) * 1 + 1 * (m / 4) := by
        rw [hV'_norm i, hUV'.2.1 j]
        exact add_le_add (mul_le_mul_of_nonneg_right (hU'_dist j) zero_le_one)
          (mul_le_mul_of_nonneg_left (hV'_dist i) zero_le_one)
      _ = m / 2 := by ring
  have hbounds := abs_le.mp hdiff
  exact ⟨fun h1 ↦ by linarith [(hUV'.2.2.2 j i).1 h1],
    fun h0 ↦ by linarith [(hUV'.2.2.2 j i).2 h0]⟩

/-- **Proposition `prop:marginquantization` (`ProofsofMarginImportance.tex`)**: any margin-`m`
embedding admits a spherical codebook `C ⊆ sphere 0 1` of cardinality at most `(1 + 8 / m) ^ d`
(nonempty whenever `1 ≤ d`) such that any nearest-neighbor quantization `(U', V')` in `C` is a
margin-`m / 2` embedding. -/
theorem exists_quantization_codebook_of_margin {d N n : ℕ} {A : Matrix (Fin N) (Fin n) ℝ} {m : ℝ}
    (hm : 0 < m) {U : Fin N → EuclideanSpace ℝ (Fin d)} {V : Fin n → EuclideanSpace ℝ (Fin d)}
    (hUV : IsMarginEmbedding A m 0 U V) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin d)),
      (1 ≤ d → C.Nonempty) ∧
      (C : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1 ∧
      (C.card : ℝ) ≤ (1 + 8 / m) ^ d ∧
      ∀ (U' : Fin N → EuclideanSpace ℝ (Fin d)) (V' : Fin n → EuclideanSpace ℝ (Fin d)),
        (∀ j, U' j ∈ C ∧ ∀ x ∈ C, ‖U' j - U j‖ ≤ ‖x - U j‖) →
        (∀ i, V' i ∈ C ∧ ∀ x ∈ C, ‖V' i - V i‖ ≤ ‖x - V i‖) →
        IsMarginEmbedding A (m / 2) 0 U' V' := by
  let η : ℝ≥0 := Real.toNNReal (m / 4)
  have hm4_pos : 0 < m / 4 := by linarith
  have hη_ne : η ≠ 0 := fun h0 ↦ by
    have : (η : ℝ) = 0 := by rw [h0, NNReal.coe_zero]
    rw [Real.coe_toNNReal _ hm4_pos.le] at this
    linarith
  obtain ⟨C, hC_sub, hC_cov, hC_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin d)) hη_ne
  have hC_card' : (C.card : ℝ) ≤ (1 + 8 / m) ^ d := by
    rw [finrank_euclideanSpace_fin, Real.coe_toNNReal _ hm4_pos.le] at hC_card
    have h8 : (1 + 2 / (m / 4) : ℝ) = 1 + 8 / m := by ring
    rwa [h8] at hC_card
  have hC_ne : 1 ≤ d → C.Nonempty := fun hd ↦ by
    obtain ⟨x₀, hx₀⟩ := sphere_nonempty_of_one_le_dim hd
    obtain ⟨u, hu, _⟩ := hC_cov.exists_norm_sub_le hx₀
    exact ⟨u, Finset.mem_coe.mp hu⟩
  exact ⟨C, hC_ne, hC_sub, hC_card',
    fun U' V' hU' hV' ↦ margin_half_of_cover_nearest hm hUV hC_sub hC_cov hU' hV'⟩

/-- **Proposition `prop:marginquantization` (constructive nearest-neighbor existence)**: under the
hypotheses of `exists_quantization_codebook_of_margin`, there actually exist quantized nearest
neighbors `(U', V')` in `C` forming a margin-`m / 2` embedding. -/
theorem exists_quantized_marginEmbedding_of_margin {d N n : ℕ} {A : Matrix (Fin N) (Fin n) ℝ}
    {m : ℝ} (hm : 0 < m) {U : Fin N → EuclideanSpace ℝ (Fin d)}
    {V : Fin n → EuclideanSpace ℝ (Fin d)} (hUV : IsMarginEmbedding A m 0 U V) :
    ∃ (C : Finset (EuclideanSpace ℝ (Fin d)))
      (U' : Fin N → EuclideanSpace ℝ (Fin d)) (V' : Fin n → EuclideanSpace ℝ (Fin d)),
      (C : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1 ∧
      (C.card : ℝ) ≤ (1 + 8 / m) ^ d ∧
      (∀ j, U' j ∈ C ∧ ∀ x ∈ C, ‖U' j - U j‖ ≤ ‖x - U j‖) ∧
      (∀ i, V' i ∈ C ∧ ∀ x ∈ C, ‖V' i - V i‖ ≤ ‖x - V i‖) ∧
      IsMarginEmbedding A (m / 2) 0 U' V' := by
  obtain ⟨C, hC_ne, hC_sub, hC_card, hquant⟩ := exists_quantization_codebook_of_margin hm hUV
  have hUV' := (isMarginEmbedding_iff A m 0 U V).mp hUV
  by_cases hN0 : N = 0
  · subst hN0
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨C, Fin.elim0, Fin.elim0, hC_sub, hC_card, fun j ↦ j.elim0, fun i ↦ i.elim0,
        hquant Fin.elim0 Fin.elim0 (fun j ↦ j.elim0) (fun i ↦ i.elim0)⟩
    · have hd : 1 ≤ d := by
        by_contra hd0
        have hd_eq : d = 0 := by omega
        subst hd_eq
        have hnorm := hUV'.2.2.1 ⟨0, Nat.pos_of_ne_zero hn0⟩
        rw [Subsingleton.elim (V _) 0, norm_zero] at hnorm
        norm_num at hnorm
      choose V' hV' using fun i : Fin n ↦ C.exists_min_image (fun x ↦ ‖x - V i‖) (hC_ne hd)
      exact ⟨C, Fin.elim0, V', hC_sub, hC_card, fun j ↦ j.elim0, hV',
        hquant Fin.elim0 V' (fun j ↦ j.elim0) hV'⟩
  · have hd : 1 ≤ d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      subst hd_eq
      have hnorm := hUV'.2.1 ⟨0, Nat.pos_of_ne_zero hN0⟩
      rw [Subsingleton.elim (U _) 0, norm_zero] at hnorm
      norm_num at hnorm
    have hne := hC_ne hd
    choose U' hU' using fun j : Fin N ↦ C.exists_min_image (fun x ↦ ‖x - U j‖) hne
    choose V' hV' using fun i : Fin n ↦ C.exists_min_image (fun x ↦ ‖x - V i‖) hne
    exact ⟨C, U', V', hC_sub, hC_card, hU', hV', hquant U' V' hU' hV'⟩

end Quantization

/-! ## 5. InfoNCE Loss and Divergence in the Free Embedding Model -/

section InfoNCE

/-- InfoNCE loss over `(U, V)` with incidence matrix `A` and inverse temperature `t`. -/
noncomputable def infoNCELoss {d N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (U : Fin N → EuclideanSpace ℝ (Fin d)) (V : Fin n → EuclideanSpace ℝ (Fin d))
    (t : ℝ) : ℝ :=
  -∑ j : Fin N, ∑ i ∈ rowSupport A j,
    Real.log (Real.exp (t * ⟪U j, V i⟫_ℝ) / ∑ l : Fin n, Real.exp (t * ⟪U j, V l⟫_ℝ))

/-- Definitional unfolding of `infoNCELoss`. -/
theorem infoNCELoss_def {d N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (U : Fin N → EuclideanSpace ℝ (Fin d)) (V : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    infoNCELoss A U V t =
      -∑ j : Fin N, ∑ i ∈ rowSupport A j,
        Real.log (Real.exp (t * ⟪U j, V i⟫_ℝ) / ∑ l : Fin n, Real.exp (t * ⟪U j, V l⟫_ℝ)) := by
  rfl

private lemma neg_log_exp_div_sum_nonneg {d n : ℕ} (u : EuclideanSpace ℝ (Fin d))
    (V : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℝ) (i : Fin n) :
    0 ≤ -Real.log (Real.exp (t * ⟪u, V i⟫_ℝ) / ∑ l : Fin n, Real.exp (t * ⟪u, V l⟫_ℝ)) := by
  have hsingle : Real.exp (t * ⟪u, V i⟫_ℝ) ≤ ∑ l : Fin n, Real.exp (t * ⟪u, V l⟫_ℝ) :=
    Finset.single_le_sum (f := fun l ↦ Real.exp (t * ⟪u, V l⟫_ℝ))
      (fun l _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)
  have hden_pos : 0 < ∑ l : Fin n, Real.exp (t * ⟪u, V l⟫_ℝ) :=
    lt_of_lt_of_le (Real.exp_pos _) hsingle
  have hratio_le : Real.exp (t * ⟪u, V i⟫_ℝ) / ∑ l : Fin n, Real.exp (t * ⟪u, V l⟫_ℝ) ≤ 1 :=
    (div_le_one hden_pos).mpr hsingle
  have hlog_le :
      Real.log (Real.exp (t * ⟪u, V i⟫_ℝ) / ∑ l : Fin n, Real.exp (t * ⟪u, V l⟫_ℝ)) ≤ 0 :=
    Real.log_nonpos (div_pos (Real.exp_pos _) hden_pos).le hratio_le
  linarith

/-- InfoNCE loss is always nonnegative. -/
theorem infoNCELoss_nonneg {d N n : ℕ} (A : Matrix (Fin N) (Fin n) ℝ)
    (U : Fin N → EuclideanSpace ℝ (Fin d)) (V : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    0 ≤ infoNCELoss A U V t := by
  rw [infoNCELoss_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_nonneg fun i _ ↦ neg_log_exp_div_sum_nonneg (U j) V t i

/-- **Proposition (`FreeEmbedding.tex`)**: if row `j` of `A` has two ones `i₁, i₂` with distinct
inner products `⟪U j, V i₁⟫_ℝ ≠ ⟪U j, V i₂⟫_ℝ`, then `infoNCELoss A U V T → +∞` as `T → +∞`. -/
theorem tendsto_infoNCELoss_atTop {d N n : ℕ} {A : Matrix (Fin N) (Fin n) ℝ}
    {U : Fin N → EuclideanSpace ℝ (Fin d)} {V : Fin n → EuclideanSpace ℝ (Fin d)}
    {j : Fin N} {i₁ i₂ : Fin n} (h₁ : A j i₁ = 1) (h₂ : A j i₂ = 1)
    (hne : ⟪U j, V i₁⟫_ℝ ≠ ⟪U j, V i₂⟫_ℝ) :
    Filter.Tendsto (fun T : ℝ ↦ infoNCELoss A U V T) Filter.atTop Filter.atTop := by
  classical
  have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (by subst h; rfl)
  have hsub_supp : ({i₁, i₂} : Finset (Fin n)) ⊆ rowSupport A j := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (mem_rowSupport_iff A j x).mpr h₁
    · exact (mem_rowSupport_iff A j x).mpr h₂
  have hδ_pos : 0 < |⟪U j, V i₁⟫_ℝ - ⟪U j, V i₂⟫_ℝ| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hlower : ∀ᶠ T in Filter.atTop,
      T * |⟪U j, V i₁⟫_ℝ - ⟪U j, V i₂⟫_ℝ| ≤ infoNCELoss A U V T := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
    let S : ℝ := ∑ l : Fin n, Real.exp (T * ⟪U j, V l⟫_ℝ)
    let e₁ : ℝ := Real.exp (T * ⟪U j, V i₁⟫_ℝ)
    let e₂ : ℝ := Real.exp (T * ⟪U j, V i₂⟫_ℝ)
    have he₁_pos : 0 < e₁ := Real.exp_pos _
    have he₂_pos : 0 < e₂ := Real.exp_pos _
    have hS_ge : e₁ + e₂ ≤ S := by
      have h12 : ∑ l ∈ ({i₁, i₂} : Finset (Fin n)), Real.exp (T * ⟪U j, V l⟫_ℝ) = e₁ + e₂ :=
        Finset.sum_pair hi_ne
      rw [← h12]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ ↦ (Real.exp_pos _).le)
    have hS_pos : 0 < S := lt_of_lt_of_le (by positivity) hS_ge
    have hloss_ge_j :
        (-Real.log (e₁ / S)) + (-Real.log (e₂ / S)) ≤ infoNCELoss A U V T := by
      rw [infoNCELoss_def, ← Finset.sum_neg_distrib]
      have hrow : (-Real.log (e₁ / S)) + (-Real.log (e₂ / S)) ≤
          ∑ i ∈ rowSupport A j, (-Real.log (Real.exp (T * ⟪U j, V i⟫_ℝ) / S)) := by
        have hpair :
            ∑ i ∈ ({i₁, i₂} : Finset (Fin n)),
              (-Real.log (Real.exp (T * ⟪U j, V i⟫_ℝ) / S)) =
              (-Real.log (e₁ / S)) + (-Real.log (e₂ / S)) := Finset.sum_pair hi_ne
        rw [← hpair]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub_supp
          fun i _ _ ↦ neg_log_exp_div_sum_nonneg (U j) V T i
      refine hrow.trans ?_
      have hconv :
          ∑ j' : Fin N, -(∑ i ∈ rowSupport A j',
            Real.log (Real.exp (T * ⟪U j', V i⟫_ℝ) / ∑ l : Fin n, Real.exp (T * ⟪U j', V l⟫_ℝ))) =
            ∑ j' : Fin N, ∑ i ∈ rowSupport A j',
              (-Real.log (Real.exp (T * ⟪U j', V i⟫_ℝ) /
                ∑ l : Fin n, Real.exp (T * ⟪U j', V l⟫_ℝ))) :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_neg_distrib]
      rw [hconv]
      exact Finset.single_le_sum
        (f := fun j' ↦ ∑ i ∈ rowSupport A j',
          (-Real.log (Real.exp (T * ⟪U j', V i⟫_ℝ) / ∑ l : Fin n, Real.exp (T * ⟪U j', V l⟫_ℝ))))
        (fun j' _ ↦ Finset.sum_nonneg fun i _ ↦ neg_log_exp_div_sum_nonneg (U j') V T i)
        (Finset.mem_univ j)
    have hrew₁ : -Real.log (e₁ / S) = Real.log (S / e₁) := by
      rw [Real.log_div he₁_pos.ne' hS_pos.ne', Real.log_div hS_pos.ne' he₁_pos.ne']; ring
    have hrew₂ : -Real.log (e₂ / S) = Real.log (S / e₂) := by
      rw [Real.log_div he₂_pos.ne' hS_pos.ne', Real.log_div hS_pos.ne' he₂_pos.ne']; ring
    have hlog₁_nn : 0 ≤ Real.log (S / e₁) := by
      rw [← hrew₁]; exact neg_log_exp_div_sum_nonneg (U j) V T i₁
    have hlog₂_nn : 0 ≤ Real.log (S / e₂) := by
      rw [← hrew₂]; exact neg_log_exp_div_sum_nonneg (U j) V T i₂
    have hmin_le : Real.log ((e₁ + e₂) / min e₁ e₂) ≤
        (-Real.log (e₁ / S)) + (-Real.log (e₂ / S)) := by
      rw [hrew₁, hrew₂]
      rcases le_total e₁ e₂ with hle | hle
      · rw [min_eq_left hle]
        have h1 := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hS_ge he₁_pos.le)
        linarith
      · rw [min_eq_right hle]
        have h2 := Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hS_ge he₂_pos.le)
        linarith
    have hratio_eq :
        (e₁ + e₂) / min e₁ e₂ = 1 + Real.exp (T * |⟪U j, V i₁⟫_ℝ - ⟪U j, V i₂⟫_ℝ|) := by
      rcases le_or_gt ⟪U j, V i₁⟫_ℝ ⟪U j, V i₂⟫_ℝ with hle | hlt
      · have he_le : e₁ ≤ e₂ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hT)
        rw [min_eq_left he_le, add_div, div_self he₁_pos.ne', abs_of_nonpos (sub_nonpos.mpr hle)]
        dsimp [e₁, e₂]; rw [← Real.exp_sub]; ring_nf
      · have he_le : e₂ ≤ e₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt.le hT)
        rw [min_eq_right he_le, add_comm e₁ e₂, add_div, div_self he₂_pos.ne',
          abs_of_pos (sub_pos.mpr hlt)]
        dsimp [e₁, e₂]; rw [← Real.exp_sub]; ring_nf
    have hexp_le :
        T * |⟪U j, V i₁⟫_ℝ - ⟪U j, V i₂⟫_ℝ| ≤ Real.log ((e₁ + e₂) / min e₁ e₂) := by
      rw [hratio_eq]
      calc T * |⟪U j, V i₁⟫_ℝ - ⟪U j, V i₂⟫_ℝ|
          = Real.log (Real.exp (T * |⟪U j, V i₁⟫_ℝ - ⟪U j, V i₂⟫_ℝ|)) := (Real.log_exp _).symm
        _ ≤ Real.log (1 + Real.exp (T * |⟪U j, V i₁⟫_ℝ - ⟪U j, V i₂⟫_ℝ|)) :=
          Real.log_le_log (Real.exp_pos _) (by linarith)
    exact hexp_le.trans (hmin_le.trans hloss_ge_j)
  exact Filter.tendsto_atTop_mono' Filter.atTop hlower (Filter.tendsto_id.atTop_mul_const hδ_pos)

end InfoNCE

end Papers.arxiv_2605_23556
