module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Gulgowski, Paweł Sawicki,
   "Compactness in Combinatorial Banach Spaces and Beyond", arXiv:2610.09810,
   https://arxiv.org/abs/2610.09810v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jacek Gulgowski and Paweł Sawicki,
"Compactness in Combinatorial Banach Spaces and Beyond", arXiv:2610.09810 (v1),
https://arxiv.org/abs/2610.09810v1. Original paper copyright (c) 2026 Jacek Gulgowski and
Paweł Sawicki, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2610_09810/README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Papers.arxiv_2610_09810.HypergraphDuality

/-!
# Reciprocal Weight-Covering Duality and Linear Programming Formulations

This module formalizes the second half of Section 7 (lines 943–1009) of Jacek Gulgowski and
Paweł Sawicki, *Compactness in Combinatorial Banach Spaces and Beyond* (`arXiv:2610.09810v1`,
`combinatorial_paper.tex`): the reciprocal identity
`u(A, ℰ) · μ*(A, ℰ) = 1` and `u(A, ℰ) = 1 / ν*(A, ℰ)`, together with the Cover by Weight (`cbwOpt`)
and Fractional Set Cover (`fscOpt`) optimization problems and their linear programming duality.

## Main declarations

* **Reciprocal duality between weight covering and fractional invariants (§7, Thm. 16)**:
  `one_div_card_le_weightCoverSup`, `weightCoverSup_pos`,
  `coversByWeight_iff_forall_sum_eq_one_div`, `weightCoverSup_mul_fracAnticliqueNum_eq_one`, and
  `weightCoverSup_eq_one_div_fracSetCoverNum`.
* **Linear programming formulations of Cover by Weight and Fractional Set Cover (§7, Props. 2–3)**:
  `cbwOpt`, `fscOpt`, `cbwMatrix`, `fscMatrix`, `fscMatrix_eq_transpose_cbwMatrix`,
  `cbwOpt_eq_sSup_filter_and_indicator`, `exists_isGreatest_cbwLP`,
  `fscOpt_eq_sInf_filter_and_indicator`, `exists_isLeast_fscLP`, `cbwOpt_eq_fscOpt`,
  `weightCoverSup_mul_cbwOpt_eq_one`, and `weightCoverSup_eq_one_div_fscOpt`.

## Source correspondence

* `combinatorial_paper.tex` (`arXiv:2610.09810v1`), Section 7:
  - Lines 943–950, 959 (Theorem 16 and reciprocal consequence):
    `weightCoverSup_pos`, `coversByWeight_iff_forall_sum_eq_one_div`,
    `weightCoverSup_mul_fracAnticliqueNum_eq_one`, and `weightCoverSup_eq_one_div_fracSetCoverNum`.
  - Lines 965–1006 (Definitions 19–20, Proposition 2 `prop:lp:problems`, Proposition 3): `cbwOpt`,
    `fscOpt`, `cbwMatrix`, `fscMatrix`, `fscMatrix_eq_transpose_cbwMatrix`,
    `cbwOpt_eq_sSup_filter_and_indicator`, `exists_isGreatest_cbwLP`,
    `fscOpt_eq_sInf_filter_and_indicator`, `exists_isLeast_fscLP`, `cbwOpt_eq_fscOpt`,
    `weightCoverSup_mul_cbwOpt_eq_one`, and `weightCoverSup_eq_one_div_fscOpt`.

## Formalization Notes

None.
-/

public section

open scoped Hypergraph Matrix

namespace Papers.arxiv_2610_09810

/-! ### 5. Reciprocal Duality Between Weight Covering and Fractional Hypergraph Invariants -/

section WeightCoverReciprocalDuality

variable {V : Type*}

/-- If `ℰ` is a family of nonempty subsets covering a nonempty finite set `A`, then `ℰ` covers at
least fraction `1 / A.card` of `A` by weight, so `1 / A.card ≤ weightCoverSup A ℰ`. -/
theorem one_div_card_le_weightCoverSup {A : Finset V} (hA : A.Nonempty) {ℰ : Set (Finset V)}
    (hsub : ∀ E ∈ ℰ, E ⊆ A ∧ E.Nonempty) (hcov : ∀ a ∈ A, ∃ E ∈ ℰ, a ∈ E) :
    1 / (A.card : ℝ) ≤ weightCoverSup A ℰ := by
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hcard_ge : (1 : ℝ) ≤ (A.card : ℝ) := Nat.one_le_cast.mpr hA.card_pos
  refine le_weightCoverSup (by positivity) (div_le_one_of_le₀ hcard_ge hcard_pos.le) ?_
  refine coversByWeight_iff.mpr ⟨hsub, fun x ↦ ?_⟩
  obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image A (fun a ↦ |x a|) hA
  obtain ⟨E, hE, ha₀E⟩ := hcov a₀ ha₀
  refine ⟨E, hE, ?_⟩
  have hsum_le : ∑ i ∈ A, |x i| ≤ (A.card : ℝ) * |x a₀| := by
    calc ∑ i ∈ A, |x i| ≤ ∑ _ ∈ A, |x a₀| := Finset.sum_le_sum fun i hi ↦ hmax i hi
      _ = (A.card : ℝ) * |x a₀| := by simp [nsmul_eq_mul]
  have hdiv_le : (1 / (A.card : ℝ)) * ∑ i ∈ A, |x i| ≤ |x a₀| := by
    rw [one_div, inv_mul_eq_div]
    exact (div_le_iff₀ hcard_pos).mpr (by linarith)
  exact hdiv_le.trans (Finset.single_le_sum (fun i _ ↦ abs_nonneg (x i)) ha₀E)

/-- When a family `ℰ` of nonempty subsets covers a nonempty finite set `A`,
`0 < weightCoverSup A ℰ`. -/
theorem weightCoverSup_pos {A : Finset V} (hA : A.Nonempty) {ℰ : Set (Finset V)}
    (hsub : ∀ E ∈ ℰ, E ⊆ A ∧ E.Nonempty) (hcov : ∀ a ∈ A, ∃ E ∈ ℰ, a ∈ E) :
    0 < weightCoverSup A ℰ := by
  have hpos : (0 : ℝ) < 1 / (A.card : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hA.card_pos)
  exact hpos.trans_le (one_div_card_le_weightCoverSup hA hsub hcov)

/-- Proportionality characterization of `CoversByWeight α A ℰ` for `0 < α`: `ℰ` covers at least
fraction `α` of `A` by weight if and only if every nonnegative weight assignment on `A` of total
sum `1 / α` gives weight at least `1` to at least one `E ∈ ℰ`. -/
theorem coversByWeight_iff_forall_sum_eq_one_div {α : ℝ} (hα : 0 < α) {A : Finset V}
    {ℰ : Set (Finset V)} (hsub : ∀ E ∈ ℰ, E ⊆ A ∧ E.Nonempty) (hne : ℰ.Nonempty) :
    CoversByWeight α A ℰ ↔
      ∀ w : V → ℝ, (∀ a ∈ A, 0 ≤ w a) → ∑ a ∈ A, w a = 1 / α →
        ∃ E ∈ ℰ, 1 ≤ ∑ a ∈ E, w a := by
  rw [coversByWeight_iff]
  refine ⟨fun ⟨_, hcov⟩ w hw0 hsum ↦ ?_, fun hprop ↦ ⟨hsub, fun x ↦ ?_⟩⟩
  · obtain ⟨E, hE, hle⟩ := hcov w
    have hA_abs : ∑ a ∈ A, |w a| = 1 / α := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun a ha ↦ abs_of_nonneg (hw0 a ha)
    have hE_abs : ∑ a ∈ E, |w a| = ∑ a ∈ E, w a :=
      Finset.sum_congr rfl fun a ha ↦ abs_of_nonneg (hw0 a ((hsub E hE).1 ha))
    rw [hA_abs, hE_abs, mul_one_div_cancel hα.ne'] at hle
    exact ⟨E, hE, hle⟩
  · let M : ℝ := ∑ a ∈ A, |x a|
    rcases (Finset.sum_nonneg fun a _ ↦ abs_nonneg (x a) : 0 ≤ M).eq_or_lt with hM0 | hMpos
    · obtain ⟨E, hE⟩ := hne
      have hM0' : M = 0 := hM0.symm
      refine ⟨E, hE, ?_⟩
      change α * M ≤ _
      rw [hM0', mul_zero]
      exact Finset.sum_nonneg fun a _ ↦ abs_nonneg (x a)
    · have hMpos' : 0 < M := hMpos
      have hαM : 0 < α * M := mul_pos hα hMpos'
      let w : V → ℝ := fun a ↦ |x a| / (α * M)
      have hw0 : ∀ a ∈ A, 0 ≤ w a := fun a _ ↦ div_nonneg (abs_nonneg _) hαM.le
      have hsum : ∑ a ∈ A, w a = 1 / α := by
        dsimp only [w]
        rw [← Finset.sum_div]
        change M / (α * M) = 1 / α
        rw [div_mul_eq_div_div_swap, div_self hMpos'.ne']
      obtain ⟨E, hE, hle⟩ := hprop w hw0 hsum
      refine ⟨E, hE, ?_⟩
      dsimp only [w] at hle
      rw [← Finset.sum_div] at hle
      have hle' := (le_div_iff₀ hαM).mp hle
      change α * M ≤ _
      linarith

private def BelowWeightBound (A : Finset V) (ℰ : Set (Finset V)) (β : ℝ) : Prop :=
  ∃ w : V → ℝ, (∀ a ∈ A, 0 ≤ w a) ∧ ∑ a ∈ A, w a = β ∧ ∀ E ∈ ℰ, ∑ a ∈ E, w a < 1

private lemma belowWeightBound_iff_lt_one_div {A : Finset V} (hA : A.Nonempty)
    {ℰ : Set (Finset V)} (hsub : ∀ E ∈ ℰ, E ⊆ A ∧ E.Nonempty)
    (hcov : ∀ a ∈ A, ∃ E ∈ ℰ, a ∈ E) {β : ℝ} (hβ : 0 < β) :
    BelowWeightBound A ℰ β ↔ β < 1 / weightCoverSup A ℰ := by
  classical
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨E₀, hE₀, -⟩ := hcov a₀ ha₀
  have hne : ℰ.Nonempty := ⟨E₀, hE₀⟩
  have hu_pos : 0 < weightCoverSup A ℰ := weightCoverSup_pos ⟨a₀, ha₀⟩ hsub hcov
  have hinv_pos : 0 < 1 / β := one_div_pos.mpr hβ
  constructor
  · rintro ⟨w, hw0, hsum, hlt⟩
    have hnot : ¬ CoversByWeight (1 / β) A ℰ := by
      rw [coversByWeight_iff_forall_sum_eq_one_div hinv_pos hsub hne, one_div_one_div]
      intro hall
      obtain ⟨E, hE, hge⟩ := hall w hw0 hsum
      exact (hlt E hE).not_ge hge
    by_contra! hge
    have hle_u : 1 / β ≤ weightCoverSup A ℰ := by
      rw [div_le_iff₀ hβ]
      have h1 := (div_le_iff₀ hu_pos).mp hge
      linarith
    exact hnot ((coversByWeight_weightCoverSup hsub hne).anti_alpha hle_u)
  · intro hlt
    by_cases hβ1 : β < 1
    · have hsumA : ∑ a ∈ A, (if a = a₀ then β else 0) = β := by simp [ha₀]
      refine ⟨fun a ↦ if a = a₀ then β else 0,
        fun a _ ↦ by dsimp only; split_ifs <;> linarith, hsumA, fun E hE ↦ ?_⟩
      have hle_A : ∑ a ∈ E, (if a = a₀ then β else 0) ≤ ∑ a ∈ A, (if a = a₀ then β else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (hsub E hE).1 fun a _ _ ↦ by split_ifs <;> linarith
      exact (hle_A.trans_eq hsumA).trans_lt hβ1
    · push Not at hβ1
      have hle1 : 1 / β ≤ 1 := div_le_one_of_le₀ hβ1 hβ.le
      have hu_lt : weightCoverSup A ℰ < 1 / β := by
        rw [lt_div_iff₀ hβ]
        have h1 := (lt_div_iff₀ hu_pos).mp hlt
        linarith
      have hnot : ¬ CoversByWeight (1 / β) A ℰ := fun hcov_β ↦
        hu_lt.not_ge (le_weightCoverSup hinv_pos.le hle1 hcov_β)
      rw [coversByWeight_iff_forall_sum_eq_one_div hinv_pos hsub hne, one_div_one_div] at hnot
      push Not at hnot
      exact hnot

private lemma belowWeightBound_iff_lt_fracAnticliqueNum [Fintype V] {A : Finset V}
    (hA : A.Nonempty) {ℰ : Set (Finset V)} (hsub : ∀ E ∈ ℰ, E ⊆ A ∧ E.Nonempty)
    (hcov : ∀ a ∈ A, ∃ E ∈ ℰ, a ∈ E) {β : ℝ} (hβ : 0 < β) :
    BelowWeightBound A ℰ β ↔ β < (Hypergraph.ofFinsetFamily A ℰ).fracAnticliqueNum := by
  classical
  let H := Hypergraph.ofFinsetFamily A ℰ
  have hcovH : ⋃₀ E(H) = V(H) :=
    Hypergraph.sUnion_edgeSet_ofFinsetFamily_eq fun v hv ↦
      let ⟨E, hE, hvE⟩ := hcov v hv; ⟨E, hE, (hsub E hE).1, hvE⟩
  have hbdd : BddAbove {c : ℝ | ∃ w : V → ℝ, H.IsFracAnticlique w ∧ ∑ v : V, w v = c} :=
    Hypergraph.bddAbove_fracAnticlique_of_covering hcovH
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨E₁, hE₁, -⟩ := hcov a₀ ha₀
  have hne : ℰ.Nonempty := ⟨E₁, hE₁⟩
  have hℰ_fin : ℰ.Finite := (Finset.finite_toSet A.powerset).subset fun E hE ↦
    Finset.mem_coe.mpr (Finset.mem_powerset.mpr (hsub E hE).1)
  constructor
  · rintro ⟨w, hw0, hsum, hlt⟩
    obtain ⟨E₀, hE₀_mem, hE₀_max⟩ := Finset.exists_max_image hℰ_fin.toFinset
      (fun E ↦ ∑ a ∈ E, w a) ((Set.Finite.toFinset_nonempty hℰ_fin).mpr hne)
    have hE₀ : E₀ ∈ ℰ := (Set.Finite.mem_toFinset hℰ_fin).mp hE₀_mem
    let M : ℝ := ∑ a ∈ E₀, w a
    have hM_lt1 : M < 1 := hlt E₀ hE₀
    have hM_pos : 0 < M := by
      have hex_pos : ∃ a ∈ A, 0 < w a := by
        by_contra! hall
        have hle0 : ∑ a ∈ A, w a ≤ 0 := Finset.sum_nonpos hall
        linarith
      obtain ⟨a₁, ha₁A, hwa₁⟩ := hex_pos
      obtain ⟨E₂, hE₂, ha₁E₂⟩ := hcov a₁ ha₁A
      have h1 : w a₁ ≤ ∑ a ∈ E₂, w a :=
        Finset.single_le_sum (fun a ha ↦ hw0 a ((hsub E₂ hE₂).1 ha)) ha₁E₂
      exact hwa₁.trans_le (h1.trans (hE₀_max E₂ ((Set.Finite.mem_toFinset hℰ_fin).mpr hE₂)))
    let w' : V → ℝ := fun v ↦ if v ∈ A then w v / M else 0
    have hw'_feas : H.IsFracAnticlique w' := by
      refine ⟨fun v ↦ by dsimp only [w']; split_ifs with hv <;>
          [exact div_nonneg (hw0 v hv) hM_pos.le; exact le_rfl],
        fun v hv ↦ by
          have hvA : v ∉ A := by simpa [H] using hv
          simp [w', hvA],
        fun e he ↦ ?_⟩
      obtain ⟨E, hE, hEA, rfl⟩ := Hypergraph.mem_ofFinsetFamily_edgeSet_iff.mp he
      have htf : (Set.toFinite (E : Set V)).toFinset = E := by ext v; simp
      rw [htf]
      have hcongr : ∑ v ∈ E, w' v = (∑ v ∈ E, w v) / M := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun v hv ↦ by simp [w', hEA hv]
      rw [hcongr]
      exact div_le_one_of_le₀ (hE₀_max E ((Set.Finite.mem_toFinset hℰ_fin).mpr hE)) hM_pos.le
    have hw'_sum : ∑ v : V, w' v = β / M := by
      have hfilter : ∑ v : V, w' v = ∑ v ∈ A, w v / M := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A)]
        have hz : ∑ v ∈ Finset.univ.filter (· ∉ A), w' v = 0 :=
          Finset.sum_eq_zero fun v hv ↦ by simp [w', (Finset.mem_filter.mp hv).2]
        rw [hz, add_zero]
        have hf : Finset.univ.filter (· ∈ A) = A := by ext v; simp
        rw [hf]
        exact Finset.sum_congr rfl fun v hv ↦ by simp [w', hv]
      rw [hfilter, ← Finset.sum_div, hsum]
    have hlt_div : β < β / M := (lt_div_iff₀ hM_pos).mpr (by nlinarith)
    exact hlt_div.trans_le (le_csSup hbdd ⟨w', hw'_feas, hw'_sum⟩)
  · intro hlt
    have hne_set : {c : ℝ | ∃ w : V → ℝ, H.IsFracAnticlique w ∧ ∑ v : V, w v = c}.Nonempty :=
      ⟨0, 0, H.zero_isFracAnticlique, by simp⟩
    obtain ⟨S, ⟨w₀, hw₀, rfl⟩, hβS⟩ := exists_lt_of_lt_csSup hne_set hlt
    have hS_pos : 0 < ∑ v : V, w₀ v := hβ.trans hβS
    have hsum_A : ∑ a ∈ A, w₀ a = ∑ v : V, w₀ v := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ A)]
      have hz : ∑ v ∈ Finset.univ.filter (· ∉ A), w₀ v = 0 :=
        Finset.sum_eq_zero fun v hv ↦ hw₀.2.1 v (by simpa [H] using (Finset.mem_filter.mp hv).2)
      rw [hz, add_zero]
      have hf : Finset.univ.filter (· ∈ A) = A := by ext v; simp
      rw [hf]
    let t : ℝ := β / ∑ v : V, w₀ v
    have ht_pos : 0 < t := div_pos hβ hS_pos
    have ht_lt1 : t < 1 := (div_lt_one hS_pos).mpr hβS
    refine ⟨fun v ↦ t * w₀ v, fun a _ ↦ mul_nonneg ht_pos.le (hw₀.1 a), ?_, fun E hE ↦ ?_⟩
    · rw [← Finset.mul_sum, hsum_A]
      exact div_mul_cancel₀ β hS_pos.ne'
    · rw [← Finset.mul_sum]
      have he_mem : (E : Set V) ∈ E(H) :=
        Hypergraph.coe_mem_ofFinsetFamily_edgeSet_iff.mpr ⟨hE, (hsub E hE).1⟩
      have htf : (Set.toFinite (E : Set V)).toFinset = E := by ext v; simp
      have hE_le1 : ∑ a ∈ E, w₀ a ≤ 1 := htf ▸ hw₀.2.2 (E : Set V) he_mem
      have hE_nonneg : 0 ≤ ∑ a ∈ E, w₀ a := Finset.sum_nonneg fun a _ ↦ hw₀.1 a
      nlinarith

/-- Reciprocal identity between the supremal weight-covering threshold `weightCoverSup A ℰ` and the
fractional anticlique number of `Hypergraph.ofFinsetFamily A ℰ`: when `A` is nonempty and covered by
nonempty subsets `ℰ`, their product equals `1`. -/
theorem weightCoverSup_mul_fracAnticliqueNum_eq_one [Fintype V] {A : Finset V} (hA : A.Nonempty)
    {ℰ : Set (Finset V)} (hsub : ∀ E ∈ ℰ, E ⊆ A ∧ E.Nonempty)
    (hcov : ∀ a ∈ A, ∃ E ∈ ℰ, a ∈ E) :
    weightCoverSup A ℰ * (Hypergraph.ofFinsetFamily A ℰ).fracAnticliqueNum = 1 := by
  have hu_pos : 0 < weightCoverSup A ℰ := weightCoverSup_pos hA hsub hcov
  have h1_le_μ : 1 ≤ (Hypergraph.ofFinsetFamily A ℰ).fracAnticliqueNum :=
    Hypergraph.one_le_fracAnticliqueNum_ofFinsetFamily hA fun v hv ↦
      let ⟨E, hE, hvE⟩ := hcov v hv; ⟨E, hE, (hsub E hE).1, hvE⟩
  have hμ_pos : 0 < (Hypergraph.ofFinsetFamily A ℰ).fracAnticliqueNum :=
    zero_lt_one.trans_le h1_le_μ
  have hinv_pos : 0 < 1 / weightCoverSup A ℰ := one_div_pos.mpr hu_pos
  have heq : 1 / weightCoverSup A ℰ = (Hypergraph.ofFinsetFamily A ℰ).fracAnticliqueNum := by
    rcases lt_trichotomy (1 / weightCoverSup A ℰ)
        (Hypergraph.ofFinsetFamily A ℰ).fracAnticliqueNum with hlt | heq | hgt
    · have hb := (belowWeightBound_iff_lt_fracAnticliqueNum hA hsub hcov hinv_pos).mpr hlt
      exact absurd ((belowWeightBound_iff_lt_one_div hA hsub hcov hinv_pos).mp hb) (lt_irrefl _)
    · exact heq
    · have hb := (belowWeightBound_iff_lt_one_div hA hsub hcov hμ_pos).mpr hgt
      exact absurd ((belowWeightBound_iff_lt_fracAnticliqueNum hA hsub hcov hμ_pos).mp hb)
        (lt_irrefl _)
  rw [← heq, mul_one_div_cancel hu_pos.ne']

/-- Expressing `weightCoverSup A ℰ` as the reciprocal `1 / ν*(A, ℰ)` of the fractional set-cover
number of `Hypergraph.ofFinsetFamily A ℰ`. -/
theorem weightCoverSup_eq_one_div_fracSetCoverNum [Fintype V] {A : Finset V} (hA : A.Nonempty)
    {ℰ : Set (Finset V)} (hsub : ∀ E ∈ ℰ, E ⊆ A ∧ E.Nonempty)
    (hcov : ∀ a ∈ A, ∃ E ∈ ℰ, a ∈ E) :
    weightCoverSup A ℰ = 1 / (Hypergraph.ofFinsetFamily A ℰ).fracSetCoverNum := by
  have hcovH : ⋃₀ E(Hypergraph.ofFinsetFamily A ℰ) = V(Hypergraph.ofFinsetFamily A ℰ) :=
    Hypergraph.sUnion_edgeSet_ofFinsetFamily_eq fun v hv ↦
      let ⟨E, hE, hvE⟩ := hcov v hv; ⟨E, hE, (hsub E hE).1, hvE⟩
  have hmul : weightCoverSup A ℰ * (Hypergraph.ofFinsetFamily A ℰ).fracSetCoverNum = 1 := by
    rw [← hypergraph_fracAnticliqueNum_eq_fracSetCoverNum hcovH]
    exact weightCoverSup_mul_fracAnticliqueNum_eq_one hA hsub hcov
  have hsc_ne : (Hypergraph.ofFinsetFamily A ℰ).fracSetCoverNum ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hmul
    exact zero_ne_one hmul
  exact eq_one_div_of_mul_eq_one_left hmul

end WeightCoverReciprocalDuality

/-! ### 6. Linear Programming Formulations of Cover by Weight and Fractional Set Cover -/

section LinearProgrammingFormulations

variable {V : Type*}

/-- Optimal value `μ*(𝒮, P)` of the Cover by Weight problem for `𝒮 : Finset V` and
`P : Fin M → Finset V`: the infimum of `α ≥ 0` such that every nonnegative weight assignment on `𝒮`
summing to `α` assigns total weight at least `1` to at least one `P j`. -/
noncomputable def cbwOpt {M : ℕ} (𝒮 : Finset V) (P : Fin M → Finset V) : ℝ :=
  sInf {α : ℝ | 0 ≤ α ∧
    ∀ x : V → ℝ, (∀ s ∈ 𝒮, 0 ≤ x s) → ∑ s ∈ 𝒮, x s = α → ∃ j : Fin M, 1 ≤ ∑ s ∈ P j, x s}

theorem cbwOpt_def {M : ℕ} (𝒮 : Finset V) (P : Fin M → Finset V) :
    cbwOpt 𝒮 P = sInf {α : ℝ | 0 ≤ α ∧
      ∀ x : V → ℝ, (∀ s ∈ 𝒮, 0 ≤ x s) → ∑ s ∈ 𝒮, x s = α → ∃ j : Fin M, 1 ≤ ∑ s ∈ P j, x s} := by
  rfl

/-- Optimal value `ν*(𝒮, P)` of the Fractional Set Cover problem for `𝒮 : Finset V` and
`P : Fin M → Finset V`: the infimum of total nonnegative subset weights `∑ j, y j` covering every
`s ∈ 𝒮` with weight at least `1`. -/
noncomputable def fscOpt [DecidableEq V] {M : ℕ} (𝒮 : Finset V) (P : Fin M → Finset V) : ℝ :=
  sInf {β : ℝ | ∃ y : Fin M → ℝ, (∀ j, 0 ≤ y j) ∧
    (∀ s ∈ 𝒮, 1 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ s ∈ P j), y j) ∧ ∑ j, y j = β}

theorem fscOpt_def [DecidableEq V] {M : ℕ} (𝒮 : Finset V) (P : Fin M → Finset V) :
    fscOpt 𝒮 P = sInf {β : ℝ | ∃ y : Fin M → ℝ, (∀ j, 0 ≤ y j) ∧
      (∀ s ∈ 𝒮, 1 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ s ∈ P j), y j) ∧ ∑ j, y j = β} := by
  rfl

/-- The `M × N` `{0, 1}` subset-membership matrix `A_{j, i} = 𝟙_{P_j}(s_i)` of the Cover by Weight
linear program. -/
noncomputable def cbwMatrix {N M : ℕ} {𝒮 : Finset V} (s : Fin N ≃ ↥𝒮) (P : Fin M → Finset V) :
    Matrix (Fin M) (Fin N) ℝ :=
  Matrix.of fun j i ↦ (P j : Set V).indicator 1 (s i).1

theorem cbwMatrix_def {N M : ℕ} {𝒮 : Finset V} (s : Fin N ≃ ↥𝒮) (P : Fin M → Finset V) :
    cbwMatrix s P = Matrix.of fun j i ↦ (P j : Set V).indicator 1 (s i).1 := by rfl

@[simp]
theorem cbwMatrix_apply {N M : ℕ} {𝒮 : Finset V} (s : Fin N ≃ ↥𝒮) (P : Fin M → Finset V)
    (j : Fin M) (i : Fin N) :
    cbwMatrix s P j i = (P j : Set V).indicator 1 (s i).1 := by rfl

/-- The `N × M` `{0, 1}` element-coverage matrix `Ã_{i, j} = 𝟙_{P_j}(s_i)` of the Fractional Set
Cover linear program. -/
noncomputable def fscMatrix {N M : ℕ} {𝒮 : Finset V} (s : Fin N ≃ ↥𝒮) (P : Fin M → Finset V) :
    Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun i j ↦ (P j : Set V).indicator 1 (s i).1

theorem fscMatrix_def {N M : ℕ} {𝒮 : Finset V} (s : Fin N ≃ ↥𝒮) (P : Fin M → Finset V) :
    fscMatrix s P = Matrix.of fun i j ↦ (P j : Set V).indicator 1 (s i).1 := by rfl

@[simp]
theorem fscMatrix_apply {N M : ℕ} {𝒮 : Finset V} (s : Fin N ≃ ↥𝒮) (P : Fin M → Finset V)
    (i : Fin N) (j : Fin M) :
    fscMatrix s P i j = (P j : Set V).indicator 1 (s i).1 := by rfl

/-- The Fractional Set Cover matrix `fscMatrix s P` is the transpose of `cbwMatrix s P`. -/
theorem fscMatrix_eq_transpose_cbwMatrix {N M : ℕ} {𝒮 : Finset V} (s : Fin N ≃ ↥𝒮)
    (P : Fin M → Finset V) :
    fscMatrix s P = (cbwMatrix s P)ᵀ := by
  ext i j
  rfl

private lemma sum_filter_mem_eq_sum_indicator [DecidableEq V] {N M : ℕ} {𝒮 : Finset V}
    (s : Fin N ≃ ↥𝒮) (P : Fin M → Finset V) (x : Fin N → ℝ) (j : Fin M) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (s i).1 ∈ P j), x i =
      ∑ i : Fin N, x i * (P j : Set V).indicator 1 (s i).1 := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : (s i).1 ∈ P j <;> simp [hi]

private lemma sum_filter_set_eq_sum_indicator [DecidableEq V] {N M : ℕ} {𝒮 : Finset V}
    (s : Fin N ≃ ↥𝒮) (P : Fin M → Finset V) (y : Fin M → ℝ) (i : Fin N) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin M ↦ (s i).1 ∈ P j), y j =
      ∑ j : Fin M, y j * (P j : Set V).indicator 1 (s i).1 := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : (s i).1 ∈ P j <;> simp [hj]

private lemma cbwMatrix_mulVec_eq_indicator {N M : ℕ} {𝒮 : Finset V} (s : Fin N ≃ ↥𝒮)
    (P : Fin M → Finset V) (x : Fin N → ℝ) (j : Fin M) :
    (cbwMatrix s P *ᵥ x) j = ∑ i : Fin N, x i * (P j : Set V).indicator 1 (s i).1 := by
  simp only [Matrix.mulVec, dotProduct, cbwMatrix_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma fscMatrix_mulVec_eq_indicator {N M : ℕ} {𝒮 : Finset V} (s : Fin N ≃ ↥𝒮)
    (P : Fin M → Finset V) (y : Fin M → ℝ) (i : Fin N) :
    (fscMatrix s P *ᵥ y) i = ∑ j : Fin M, y j * (P j : Set V).indicator 1 (s i).1 := by
  simp only [Matrix.mulVec, dotProduct, fscMatrix_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma sum_finset_eq_sum_equiv {N : ℕ} {𝒮 : Finset V} (s : Fin N ≃ ↥𝒮) (z : V → ℝ) :
    ∑ u ∈ 𝒮, z u = ∑ i : Fin N, z (s i).1 := by
  rw [← Finset.sum_attach 𝒮 z]
  exact (Equiv.sum_comp s fun u : ↥𝒮 ↦ z u.1).symm

private lemma sum_subset_eq_sum_filter [DecidableEq V] {N : ℕ} {𝒮 Q : Finset V} (hQ : Q ⊆ 𝒮)
    (s : Fin N ≃ ↥𝒮) (z : V → ℝ) :
    ∑ u ∈ Q, z u = ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (s i).1 ∈ Q), z (s i).1 := by
  rw [Finset.sum_filter, ← sum_finset_eq_sum_equiv s (fun u ↦ if u ∈ Q then z u else 0),
    ← Finset.sum_filter]
  have hf : 𝒮.filter (· ∈ Q) = Q := Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hQ)
  rw [hf]

private lemma exists_fsc_primalFeasible {N M : ℕ} {𝒮 : Finset V} (s : Fin N ≃ ↥𝒮)
    {P : Fin M → Finset V} (hcov : ∀ u ∈ 𝒮, ∃ j, u ∈ P j) :
    ∃ y : Fin M → ℝ, LinearProgramming.IsIneqPrimalFeasible (fscMatrix s P) (fun _ ↦ 1) y := by
  refine ⟨fun _ ↦ 1, ⟨fun i ↦ ?_, fun _ ↦ zero_le_one⟩⟩
  rw [fscMatrix_mulVec_eq_indicator]
  obtain ⟨j₀, hj₀⟩ := hcov (s i).1 (s i).2
  have hterm : (1 : ℝ) ≤ 1 * (P j₀ : Set V).indicator 1 (s i).1 := by
    rw [one_mul, Set.indicator_of_mem (Finset.mem_coe.mpr hj₀)]
    rfl
  exact hterm.trans (Finset.single_le_sum
    (f := fun j : Fin M ↦ 1 * (P j : Set V).indicator 1 (s i).1)
    (fun j _ ↦ by
      classical
      rw [one_mul, Set.indicator_apply]
      split_ifs <;> norm_num)
    (Finset.mem_univ j₀))

private lemma zero_cbw_dualFeasible {N M : ℕ} {𝒮 : Finset V} (s : Fin N ≃ ↥𝒮)
    (P : Fin M → Finset V) :
    LinearProgramming.IsIneqDualFeasible (fscMatrix s P) (fun _ ↦ 1) 0 :=
  ⟨fun _ ↦ by simp, fun _ ↦ le_rfl⟩

/-- Linear programming formulation of Cover by Weight (`cbwOpt`): given an enumeration
`s : Fin N ≃ ↥𝒮` of a finite set `𝒮` covered by subsets `P : Fin M → Finset V`, `cbwOpt 𝒮 P`
equals both the subset-filter LP supremum and the indicator-sum LP supremum. -/
theorem cbwOpt_eq_sSup_filter_and_indicator [DecidableEq V] {N M : ℕ} {𝒮 : Finset V}
    {P : Fin M → Finset V} (hsub : ∀ j, P j ⊆ 𝒮) (hcov : ∀ u ∈ 𝒮, ∃ j, u ∈ P j)
    (s : Fin N ≃ ↥𝒮) :
    cbwOpt 𝒮 P = sSup {c : ℝ | ∃ x : Fin N → ℝ,
        ((∀ j : Fin M, ∑ i ∈ Finset.univ.filter (fun i ↦ (s i).1 ∈ P j), x i ≤ 1) ∧
          ∀ i, 0 ≤ x i) ∧ ∑ i : Fin N, x i = c} ∧
      sSup {c : ℝ | ∃ x : Fin N → ℝ,
        ((∀ j : Fin M, ∑ i ∈ Finset.univ.filter (fun i ↦ (s i).1 ∈ P j), x i ≤ 1) ∧
          ∀ i, 0 ≤ x i) ∧ ∑ i : Fin N, x i = c} =
      sSup {c : ℝ | ∃ x : Fin N → ℝ,
        ((∀ j : Fin M, ∑ i : Fin N, x i * (P j : Set V).indicator 1 (s i).1 ≤ 1) ∧
          ∀ i, 0 ≤ x i) ∧ ∑ i : Fin N, x i = c} := by
  have heq_sets : {c : ℝ | ∃ x : Fin N → ℝ,
      ((∀ j : Fin M, ∑ i ∈ Finset.univ.filter (fun i ↦ (s i).1 ∈ P j), x i ≤ 1) ∧
        ∀ i, 0 ≤ x i) ∧ ∑ i : Fin N, x i = c} =
    {c : ℝ | ∃ x : Fin N → ℝ,
      ((∀ j : Fin M, ∑ i : Fin N, x i * (P j : Set V).indicator 1 (s i).1 ≤ 1) ∧
        ∀ i, 0 ≤ x i) ∧ ∑ i : Fin N, x i = c} := by
    ext c
    simp only [Set.mem_ofPred_eq, sum_filter_mem_eq_sum_indicator]
  refine ⟨?_, congrArg sSup heq_sets⟩
  let F : Set ℝ := {c : ℝ | ∃ x : Fin N → ℝ,
      ((∀ j : Fin M, ∑ i ∈ Finset.univ.filter (fun i ↦ (s i).1 ∈ P j), x i ≤ 1) ∧
        ∀ i, 0 ≤ x i) ∧ ∑ i : Fin N, x i = c}
  have hF_ne : F.Nonempty := ⟨0, 0, ⟨⟨fun _ ↦ by simp, fun _ ↦ le_rfl⟩, by simp⟩⟩
  have hF_bdd : BddAbove F := by
    refine ⟨(N : ℝ), ?_⟩
    rintro _ ⟨x, ⟨hxP, hx0⟩, rfl⟩
    calc ∑ i : Fin N, x i ≤ ∑ _ : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          obtain ⟨j, hj⟩ := hcov (s i).1 (s i).2
          have hi_mem : i ∈ Finset.univ.filter (fun i' : Fin N ↦ (s i').1 ∈ P j) := by simp [hj]
          exact (Finset.single_le_sum (fun i' _ ↦ hx0 i') hi_mem).trans (hxP j)
      _ = (N : ℝ) := by simp
  have hL_nonneg : 0 ≤ sSup F := le_csSup hF_bdd ⟨0, ⟨fun _ ↦ by simp, fun _ ↦ le_rfl⟩, by simp⟩
  let S_cbw : Set ℝ := {α : ℝ | 0 ≤ α ∧
    ∀ z : V → ℝ, (∀ u ∈ 𝒮, 0 ≤ z u) → ∑ u ∈ 𝒮, z u = α → ∃ j : Fin M, 1 ≤ ∑ u ∈ P j, z u}
  have hgt_mem : ∀ α : ℝ, sSup F < α → α ∈ S_cbw := by
    intro α hlt
    refine ⟨hL_nonneg.trans hlt.le, fun z hz0 hsum ↦ ?_⟩
    by_contra! hall
    let x : Fin N → ℝ := fun i ↦ z (s i).1
    have hxF : ∑ i : Fin N, x i ∈ F := by
      refine ⟨x, ⟨fun j ↦ ?_, fun i ↦ hz0 (s i).1 (s i).2⟩, rfl⟩
      rw [← sum_subset_eq_sum_filter (hsub j) s z]
      exact (hall j).le
    have hle : α ≤ sSup F := by
      rw [← hsum, sum_finset_eq_sum_equiv s z]
      exact le_csSup hF_bdd hxF
    exact hlt.not_ge hle
  have hS_ne : S_cbw.Nonempty := ⟨sSup F + 1, hgt_mem (sSup F + 1) (by linarith)⟩
  have hS_bdd : BddBelow S_cbw := ⟨0, fun _ h ↦ h.1⟩
  rw [cbwOpt_def]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact csInf_le hS_bdd (hgt_mem (sSup F + ε) (by linarith))
  · refine le_csInf hS_ne fun α hα ↦ ?_
    by_contra! hlt
    obtain ⟨c, ⟨x, ⟨hxP, hx0⟩, rfl⟩, hαc⟩ := exists_lt_of_lt_csSup hF_ne hlt
    have hc_pos : 0 < ∑ i : Fin N, x i := hα.1.trans_lt hαc
    let t : ℝ := α / ∑ i : Fin N, x i
    have ht_nonneg : 0 ≤ t := div_nonneg hα.1 hc_pos.le
    have ht_lt1 : t < 1 := (div_lt_one hc_pos).mpr hαc
    let z : V → ℝ := fun u ↦ if hu : u ∈ 𝒮 then t * x (s.symm ⟨u, hu⟩) else 0
    have hz_eval : ∀ i : Fin N, z (s i).1 = t * x i := fun i ↦ by
      simp [z, (s i).2]
    have hz0 : ∀ u ∈ 𝒮, 0 ≤ z u := fun u hu ↦ by
      dsimp only [z]
      rw [dite_eq_left_of_eq_true (eq_true hu)]
      exact mul_nonneg ht_nonneg (hx0 _)
    have hz_sum : ∑ u ∈ 𝒮, z u = α := by
      rw [sum_finset_eq_sum_equiv s z]
      simp only [hz_eval, ← Finset.mul_sum]
      exact div_mul_cancel₀ α hc_pos.ne'
    obtain ⟨j, hj_ge⟩ := hα.2 z hz0 hz_sum
    have hj_lt : ∑ u ∈ P j, z u < 1 := by
      rw [sum_subset_eq_sum_filter (hsub j) s z]
      have hcongr : ∑ i ∈ Finset.univ.filter (fun i ↦ (s i).1 ∈ P j), z (s i).1 =
          t * ∑ i ∈ Finset.univ.filter (fun i ↦ (s i).1 ∈ P j), x i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ hz_eval i
      rw [hcongr]
      have hPj_le : ∑ i ∈ Finset.univ.filter (fun i ↦ (s i).1 ∈ P j), x i ≤ 1 := hxP j
      have hPj_nonneg : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ (s i).1 ∈ P j), x i :=
        Finset.sum_nonneg fun i _ ↦ hx0 i
      nlinarith
    exact hj_lt.not_ge hj_ge

/-- Attainment of the Cover by Weight LP maximum (`IsGreatest`) for both the subset-filter and
indicator-sum formulations at `cbwOpt 𝒮 P`. -/
theorem exists_isGreatest_cbwLP [DecidableEq V] {N M : ℕ} {𝒮 : Finset V}
    {P : Fin M → Finset V} (hsub : ∀ j, P j ⊆ 𝒮) (hcov : ∀ u ∈ 𝒮, ∃ j, u ∈ P j)
    (s : Fin N ≃ ↥𝒮) :
    IsGreatest {c : ℝ | ∃ x : Fin N → ℝ,
        ((∀ j : Fin M, ∑ i ∈ Finset.univ.filter (fun i ↦ (s i).1 ∈ P j), x i ≤ 1) ∧
          ∀ i, 0 ≤ x i) ∧ ∑ i : Fin N, x i = c} (cbwOpt 𝒮 P) ∧
      IsGreatest {c : ℝ | ∃ x : Fin N → ℝ,
        ((∀ j : Fin M, ∑ i : Fin N, x i * (P j : Set V).indicator 1 (s i).1 ≤ 1) ∧
          ∀ i, 0 ≤ x i) ∧ ∑ i : Fin N, x i = c} (cbwOpt 𝒮 P) := by
  have heq_sets : {c : ℝ | ∃ x : Fin N → ℝ,
      ((∀ j : Fin M, ∑ i ∈ Finset.univ.filter (fun i ↦ (s i).1 ∈ P j), x i ≤ 1) ∧
        ∀ i, 0 ≤ x i) ∧ ∑ i : Fin N, x i = c} =
    {c : ℝ | ∃ x : Fin N → ℝ,
      ((∀ j : Fin M, ∑ i : Fin N, x i * (P j : Set V).indicator 1 (s i).1 ≤ 1) ∧
        ∀ i, 0 ≤ x i) ∧ ∑ i : Fin N, x i = c} := by
    ext c
    simp only [Set.mem_ofPred_eq, sum_filter_mem_eq_sum_indicator]
  obtain ⟨_, x, _, hxopt, -⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible
      (exists_fsc_primalFeasible s hcov) ⟨0, zero_cbw_dualFeasible s P⟩
  have hdual_iff : ∀ x' : Fin N → ℝ,
      LinearProgramming.IsIneqDualFeasible (fscMatrix s P) (fun _ ↦ 1) x' ↔
        (∀ j : Fin M, ∑ i ∈ Finset.univ.filter (fun i ↦ (s i).1 ∈ P j), x' i ≤ 1) ∧
          ∀ i, 0 ≤ x' i := fun x' ↦ by
    rw [LinearProgramming.isIneqDualFeasible_iff, fscMatrix_eq_transpose_cbwMatrix,
      Matrix.transpose_transpose]
    refine and_congr (forall_congr' fun j ↦ ?_) Iff.rfl
    rw [cbwMatrix_mulVec_eq_indicator, ← sum_filter_mem_eq_sum_indicator]
  have hsup := hxopt.dotProduct_eq_sSup
  have hcbw := (cbwOpt_eq_sSup_filter_and_indicator hsub hcov s).1
  have hval : ∑ i : Fin N, x i = cbwOpt 𝒮 P := by
    have hdot : (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ x = ∑ i : Fin N, x i := by simp [dotProduct]
    rw [hcbw, ← hdot, hsup]
    congr 1
    ext c
    simp only [Set.mem_image, Set.mem_ofPred_eq, hdual_iff, dotProduct, one_mul]
  have hg1 : IsGreatest {c : ℝ | ∃ x : Fin N → ℝ,
      ((∀ j : Fin M, ∑ i ∈ Finset.univ.filter (fun i ↦ (s i).1 ∈ P j), x i ≤ 1) ∧
        ∀ i, 0 ≤ x i) ∧ ∑ i : Fin N, x i = c} (cbwOpt 𝒮 P) := by
    refine ⟨⟨x, (hdual_iff x).mp hxopt.isIneqDualFeasible, hval⟩, ?_⟩
    rintro _ ⟨x', hx', rfl⟩
    rw [← hval]
    simpa [dotProduct] using hxopt.dotProduct_le ((hdual_iff x').mpr hx')
  exact ⟨hg1, heq_sets ▸ hg1⟩

/-- Linear programming formulation of Fractional Set Cover (`fscOpt`): given an enumeration
`s : Fin N ≃ ↥𝒮`, `fscOpt 𝒮 P` equals both the element-indexed filter LP infimum and the
indicator-sum LP infimum. -/
theorem fscOpt_eq_sInf_filter_and_indicator [DecidableEq V] {N M : ℕ} {𝒮 : Finset V}
    (P : Fin M → Finset V) (s : Fin N ≃ ↥𝒮) :
    fscOpt 𝒮 P = sInf {c : ℝ | ∃ y : Fin M → ℝ,
        ((∀ i : Fin N, 1 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ (s i).1 ∈ P j), y j) ∧
          ∀ j, 0 ≤ y j) ∧ ∑ j : Fin M, y j = c} ∧
      sInf {c : ℝ | ∃ y : Fin M → ℝ,
        ((∀ i : Fin N, 1 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ (s i).1 ∈ P j), y j) ∧
          ∀ j, 0 ≤ y j) ∧ ∑ j : Fin M, y j = c} =
      sInf {c : ℝ | ∃ y : Fin M → ℝ,
        ((∀ i : Fin N, 1 ≤ ∑ j : Fin M, y j * (P j : Set V).indicator 1 (s i).1) ∧
          ∀ j, 0 ≤ y j) ∧ ∑ j : Fin M, y j = c} := by
  have heq1 : {β : ℝ | ∃ y : Fin M → ℝ, (∀ j, 0 ≤ y j) ∧
      (∀ u ∈ 𝒮, 1 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ u ∈ P j), y j) ∧ ∑ j, y j = β} =
    {c : ℝ | ∃ y : Fin M → ℝ,
      ((∀ i : Fin N, 1 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ (s i).1 ∈ P j), y j) ∧
        ∀ j, 0 ≤ y j) ∧ ∑ j : Fin M, y j = c} := by
    ext c
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun y ↦ ?_
    refine ⟨fun ⟨hy0, hycov, hsum⟩ ↦ ⟨⟨fun i ↦ hycov (s i).1 (s i).2, hy0⟩, hsum⟩,
      fun ⟨⟨hycov, hy0⟩, hsum⟩ ↦ ⟨hy0, fun u hu ↦ ?_, hsum⟩⟩
    simpa using hycov (s.symm ⟨u, hu⟩)
  have heq2 : {c : ℝ | ∃ y : Fin M → ℝ,
      ((∀ i : Fin N, 1 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ (s i).1 ∈ P j), y j) ∧
        ∀ j, 0 ≤ y j) ∧ ∑ j : Fin M, y j = c} =
    {c : ℝ | ∃ y : Fin M → ℝ,
      ((∀ i : Fin N, 1 ≤ ∑ j : Fin M, y j * (P j : Set V).indicator 1 (s i).1) ∧
        ∀ j, 0 ≤ y j) ∧ ∑ j : Fin M, y j = c} := by
    ext c
    simp only [Set.mem_ofPred_eq, sum_filter_set_eq_sum_indicator]
  exact ⟨by rw [fscOpt_def, heq1], congrArg sInf heq2⟩

/-- Attainment of the Fractional Set Cover LP minimum (`IsLeast`) for both the element-filter and
indicator-sum formulations at `fscOpt 𝒮 P`. -/
theorem exists_isLeast_fscLP [DecidableEq V] {N M : ℕ} {𝒮 : Finset V} {P : Fin M → Finset V}
    (hcov : ∀ u ∈ 𝒮, ∃ j, u ∈ P j) (s : Fin N ≃ ↥𝒮) :
    IsLeast {c : ℝ | ∃ y : Fin M → ℝ,
        ((∀ i : Fin N, 1 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ (s i).1 ∈ P j), y j) ∧
          ∀ j, 0 ≤ y j) ∧ ∑ j : Fin M, y j = c} (fscOpt 𝒮 P) ∧
      IsLeast {c : ℝ | ∃ y : Fin M → ℝ,
        ((∀ i : Fin N, 1 ≤ ∑ j : Fin M, y j * (P j : Set V).indicator 1 (s i).1) ∧
          ∀ j, 0 ≤ y j) ∧ ∑ j : Fin M, y j = c} (fscOpt 𝒮 P) := by
  have heq_sets : {c : ℝ | ∃ y : Fin M → ℝ,
      ((∀ i : Fin N, 1 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ (s i).1 ∈ P j), y j) ∧
        ∀ j, 0 ≤ y j) ∧ ∑ j : Fin M, y j = c} =
    {c : ℝ | ∃ y : Fin M → ℝ,
      ((∀ i : Fin N, 1 ≤ ∑ j : Fin M, y j * (P j : Set V).indicator 1 (s i).1) ∧
        ∀ j, 0 ≤ y j) ∧ ∑ j : Fin M, y j = c} := by
    ext c
    simp only [Set.mem_ofPred_eq, sum_filter_set_eq_sum_indicator]
  obtain ⟨y, _, hyopt, _, -⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible
      (exists_fsc_primalFeasible s hcov) ⟨0, zero_cbw_dualFeasible s P⟩
  have hprimal_iff : ∀ y' : Fin M → ℝ,
      LinearProgramming.IsIneqPrimalFeasible (fscMatrix s P) (fun _ ↦ 1) y' ↔
        (∀ i : Fin N, 1 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ (s i).1 ∈ P j), y' j) ∧
          ∀ j, 0 ≤ y' j := fun y' ↦ by
    rw [LinearProgramming.isIneqPrimalFeasible_iff]
    refine and_congr (forall_congr' fun i ↦ ?_) Iff.rfl
    rw [fscMatrix_mulVec_eq_indicator, ← sum_filter_set_eq_sum_indicator]
  have hinf := hyopt.dotProduct_eq_sInf
  have hfsc := (fscOpt_eq_sInf_filter_and_indicator P s).1
  have hval : ∑ j : Fin M, y j = fscOpt 𝒮 P := by
    have hdot : (fun _ : Fin M ↦ (1 : ℝ)) ⬝ᵥ y = ∑ j : Fin M, y j := by simp [dotProduct]
    rw [hfsc, ← hdot, hinf]
    congr 1
    ext c
    simp only [Set.mem_image, Set.mem_ofPred_eq, hprimal_iff, dotProduct, one_mul]
  have hl1 : IsLeast {c : ℝ | ∃ y : Fin M → ℝ,
      ((∀ i : Fin N, 1 ≤ ∑ j ∈ Finset.univ.filter (fun j ↦ (s i).1 ∈ P j), y j) ∧
        ∀ j, 0 ≤ y j) ∧ ∑ j : Fin M, y j = c} (fscOpt 𝒮 P) := by
    refine ⟨⟨y, (hprimal_iff y).mp hyopt.isIneqPrimalFeasible, hval⟩, ?_⟩
    rintro _ ⟨y', hy', rfl⟩
    rw [← hval]
    simpa [dotProduct] using hyopt.le_dotProduct ((hprimal_iff y').mpr hy')
  exact ⟨hl1, heq_sets ▸ hl1⟩

/-- Strong linear-programming duality between Cover by Weight and Fractional Set Cover: since
`fscMatrix s P = (cbwMatrix s P)ᵀ` and the objective/right-hand-side vectors are all-ones,
`cbwOpt 𝒮 P = fscOpt 𝒮 P`. -/
theorem cbwOpt_eq_fscOpt [DecidableEq V] {M : ℕ} {𝒮 : Finset V}
    {P : Fin M → Finset V} (hsub : ∀ j, P j ⊆ 𝒮) (hcov : ∀ u ∈ 𝒮, ∃ j, u ∈ P j) :
    cbwOpt 𝒮 P = fscOpt 𝒮 P := by
  let s : Fin 𝒮.card ≃ ↥𝒮 := (Finset.equivFin 𝒮).symm
  have hcbw := (cbwOpt_eq_sSup_filter_and_indicator hsub hcov s).1.trans
    (cbwOpt_eq_sSup_filter_and_indicator hsub hcov s).2
  have hfsc := (fscOpt_eq_sInf_filter_and_indicator P s).1.trans
    (fscOpt_eq_sInf_filter_and_indicator P s).2
  have hprimal_set : ((fun y : Fin M → ℝ ↦ (fun _ ↦ (1 : ℝ)) ⬝ᵥ y) ''
      {y | LinearProgramming.IsIneqPrimalFeasible (fscMatrix s P) (fun _ ↦ 1) y}) =
    {c : ℝ | ∃ y : Fin M → ℝ,
      ((∀ i : Fin 𝒮.card, 1 ≤ ∑ j : Fin M, y j * (P j : Set V).indicator 1 (s i).1) ∧
        ∀ j, 0 ≤ y j) ∧ ∑ j : Fin M, y j = c} := by
    ext c
    simp [LinearProgramming.isIneqPrimalFeasible_iff, fscMatrix_mulVec_eq_indicator, dotProduct]
  have hdual_set : ((fun x : Fin 𝒮.card → ℝ ↦ (fun _ ↦ (1 : ℝ)) ⬝ᵥ x) ''
      {x | LinearProgramming.IsIneqDualFeasible (fscMatrix s P) (fun _ ↦ 1) x}) =
    {c : ℝ | ∃ x : Fin 𝒮.card → ℝ,
      ((∀ j : Fin M, ∑ i : Fin 𝒮.card, x i * (P j : Set V).indicator 1 (s i).1 ≤ 1) ∧
        ∀ i, 0 ≤ x i) ∧ ∑ i : Fin 𝒮.card, x i = c} := by
    ext c
    simp [LinearProgramming.isIneqDualFeasible_iff, fscMatrix_eq_transpose_cbwMatrix,
      cbwMatrix_mulVec_eq_indicator, dotProduct]
  have hduality := LinearProgramming.sInf_ineqPrimalObj_eq_sSup_ineqDualObj_of_feasible
    (exists_fsc_primalFeasible s hcov) ⟨0, zero_cbw_dualFeasible s P⟩
  rw [hprimal_set, hdual_set] at hduality
  rw [hcbw, hfsc, hduality]

/-- Over an arbitrary ground type `V` (including infinite types such as `ℕ`), the product of
`weightCoverSup 𝒮 (Set.range P)` and `cbwOpt 𝒮 P` equals `1` for any nonempty finite set `𝒮`
covered by nonempty subsets `P : Fin M → Finset V`. -/
theorem weightCoverSup_mul_cbwOpt_eq_one {M : ℕ} {𝒮 : Finset V} (h𝒮 : 𝒮.Nonempty)
    {P : Fin M → Finset V} (hsub : ∀ j, P j ⊆ 𝒮) (hne : ∀ j, (P j).Nonempty)
    (hcov : ∀ u ∈ 𝒮, ∃ j, u ∈ P j) :
    weightCoverSup 𝒮 (Set.range P) * cbwOpt 𝒮 P = 1 := by
  classical
  have hsub_rng : ∀ E ∈ Set.range P, E ⊆ 𝒮 ∧ E.Nonempty := by
    rintro _ ⟨j, rfl⟩
    exact ⟨hsub j, hne j⟩
  have hcov_rng : ∀ u ∈ 𝒮, ∃ E ∈ Set.range P, u ∈ E := fun u hu ↦
    let ⟨j, hj⟩ := hcov u hu; ⟨P j, ⟨j, rfl⟩, hj⟩
  obtain ⟨u₀, hu₀⟩ := h𝒮
  obtain ⟨j₀, -⟩ := hcov u₀ hu₀
  have hrng_ne : (Set.range P).Nonempty := ⟨P j₀, j₀, rfl⟩
  have hu_pos : 0 < weightCoverSup 𝒮 (Set.range P) :=
    weightCoverSup_pos ⟨u₀, hu₀⟩ hsub_rng hcov_rng
  have hu_cov : CoversByWeight (weightCoverSup 𝒮 (Set.range P)) 𝒮 (Set.range P) :=
    coversByWeight_weightCoverSup hsub_rng hrng_ne
  let S_cbw : Set ℝ := {α : ℝ | 0 ≤ α ∧
    ∀ z : V → ℝ, (∀ u ∈ 𝒮, 0 ≤ z u) → ∑ u ∈ 𝒮, z u = α → ∃ j : Fin M, 1 ≤ ∑ u ∈ P j, z u}
  have hinv_mem : 1 / weightCoverSup 𝒮 (Set.range P) ∈ S_cbw := by
    refine ⟨(one_div_pos.mpr hu_pos).le, fun z hz0 hsum ↦ ?_⟩
    obtain ⟨_, ⟨j, rfl⟩, hge⟩ :=
      (coversByWeight_iff_forall_sum_eq_one_div hu_pos hsub_rng hrng_ne).mp hu_cov z hz0 hsum
    exact ⟨j, hge⟩
  have hcbw_eq : cbwOpt 𝒮 P = 1 / weightCoverSup 𝒮 (Set.range P) := by
    rw [cbwOpt_def]
    refine le_antisymm (csInf_le ⟨0, fun _ h ↦ h.1⟩ hinv_mem) ?_
    refine le_csInf ⟨_, hinv_mem⟩ fun α hα ↦ ?_
    have h1_le_α : 1 ≤ α := by
      by_contra! hlt1
      have hsumA : ∑ u ∈ 𝒮, (if u = u₀ then α else 0) = α := by simp [hu₀]
      obtain ⟨j, hj⟩ := hα.2 (fun u ↦ if u = u₀ then α else 0)
        (fun u _ ↦ by split_ifs <;> linarith [hα.1]) hsumA
      have hleA : ∑ u ∈ P j, (if u = u₀ then α else 0) ≤ ∑ u ∈ 𝒮, (if u = u₀ then α else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (hsub j) fun u _ _ ↦ by split_ifs <;> linarith [hα.1]
      linarith [(hleA.trans_eq hsumA).trans_lt hlt1]
    have hα_pos : 0 < α := zero_lt_one.trans_le h1_le_α
    have hinv_pos : 0 < 1 / α := one_div_pos.mpr hα_pos
    have hcov_inv : CoversByWeight (1 / α) 𝒮 (Set.range P) := by
      rw [coversByWeight_iff_forall_sum_eq_one_div hinv_pos hsub_rng hrng_ne, one_div_one_div]
      intro w hw0 hsum
      obtain ⟨j, hj⟩ := hα.2 w hw0 hsum
      exact ⟨P j, ⟨j, rfl⟩, hj⟩
    have hle_u : 1 / α ≤ weightCoverSup 𝒮 (Set.range P) :=
      le_weightCoverSup hinv_pos.le (div_le_one_of_le₀ h1_le_α hα_pos.le) hcov_inv
    rw [div_le_iff₀ hu_pos]
    have h1 := (div_le_iff₀ hα_pos).mp hle_u
    linarith
  rw [hcbw_eq, mul_one_div_cancel hu_pos.ne']

/-- Direct linear-programming proof that `weightCoverSup 𝒮 (Set.range P) = 1 / fscOpt 𝒮 P` over an
arbitrary ground type `V` (including `ℕ`), combining `weightCoverSup_mul_cbwOpt_eq_one` and
`cbwOpt_eq_fscOpt`. -/
theorem weightCoverSup_eq_one_div_fscOpt [DecidableEq V] {M : ℕ} {𝒮 : Finset V}
    (h𝒮 : 𝒮.Nonempty) {P : Fin M → Finset V} (hsub : ∀ j, P j ⊆ 𝒮)
    (hne : ∀ j, (P j).Nonempty) (hcov : ∀ u ∈ 𝒮, ∃ j, u ∈ P j) :
    weightCoverSup 𝒮 (Set.range P) = 1 / fscOpt 𝒮 P := by
  have hmul : weightCoverSup 𝒮 (Set.range P) * fscOpt 𝒮 P = 1 := by
    rw [← cbwOpt_eq_fscOpt hsub hcov]
    exact weightCoverSup_mul_cbwOpt_eq_one h𝒮 hsub hne hcov
  exact eq_one_div_of_mul_eq_one_left hmul

end LinearProgrammingFormulations


end Papers.arxiv_2610_09810
