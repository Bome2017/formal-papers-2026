module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiki Miyagawa, Akinori F. Ebihara,
   "Accurate Evaluation of Quickest Changepoint Detectors via Non-parametric Survival Analysis",
   arXiv:2605.18798 (v1), https://arxiv.org/abs/2605.18798. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18798.Estimators
public import Mathlib.Order.Prod.Lex.Basic
public import TauCeti.Data.Fin.Tuple.OrderStatistic

/-!
# Conditional Survival Chain Rule and Concomitant Order-Statistic Equivalences

This module formalizes the conditional survival probability product decomposition from Appendix A,
the tie-breaking concomitant order-statistic product-limit equivalence from Appendix B.1–B.2, and
censoring-observability invariance for KM-ARL and KM-ADD from Section 3 and Appendix A of Miyagawa
and Ebihara, *Accurate Evaluation of Quickest Changepoint Detectors via Non-parametric Survival
Analysis* (`arXiv:2605.18798v1`), proved under standard Lean axioms.

## Main declarations

- `survivalFun_eq_prod_cond_Ici`, `survivalFun_eq_prod_of_compl_eq_zero`: Appendix A decomposition
  of $S(t) = P(\tau > t)$ as the product $\prod_{t_{(m)} \le t} P(\tau > t_{(m)} \mid
  \tau \ge t_{(m)})$ of conditional step survival probabilities.
- `concomitantSort`, `concomitantSort_apply_eq_orderStatistic`,
  `concomitantSort_eq_sort_of_injective`, `kaplanMeier_eq_prod_concomitant`: Appendix B.1–B.2
  equivalence between the distinct-event-time product-limit formula
  $\prod_{t_j \le t} (1 - d_j / n_j)$ and the rank-indexed concomitant order-statistic product
  $\prod_{i=1}^N (1 - \delta_{[i:N]} / (N - i + 1))^{\mathbf{1}(Z_{i:N} \le t)}$ with tie-breaking
  rule placing uncensored detections before censorings.
- `kmArlSampleSurvival_congr_censored`, `kmArlEstimator_congr_censored`: invariance of the sample
  survival curve and KM-ARL estimator with respect to unobserved post-censoring detection values.

## Source correspondence

- `_main.tex` (Section 3, line 403; Appendix A, lines 1138–1251;
  Appendix B.1–B.2, lines 1285–1300 and 1418–1432), `arXiv:2605.18798v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_18798

open Filter Function MeasureTheory ProbabilityTheory Set

/-! ### Appendix A: Conditional Survival Probability Chain-Rule Decomposition -/

/-- Auxiliary chain-rule product identity for `μ.real (Set.Ici m)` across finite mass points
strictly below `m`. -/
private lemma measureReal_Ici_eq_prod_lt {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    ∀ (B : Finset ℝ) (m : ℝ), (∀ b ∈ B, b < m) → μ (Set.Iio m \ (B : Set ℝ)) = 0 →
      μ.real (Set.Ici m) =
        ∏ b ∈ B, (if μ.real (Set.Ici b) = 0 then 1
          else ProbabilityTheory.survivalFun μ b / μ.real (Set.Ici b)) := by
  intro B
  induction B using Finset.induction_on_max with
  | empty =>
    intro m _ hsupp
    simp only [Finset.coe_empty, Set.sdiff_empty] at hsupp
    have huniv : μ (Set.Ici m) = 1 := by
      have hcov : Set.Iio m ∪ Set.Ici m = Set.univ := Set.Iio_union_Ici
      have hdisj : Disjoint (Set.Iio m) (Set.Ici m) := Set.Iio_disjoint_Ici le_rfl
      have hsum := measure_union hdisj measurableSet_Ici (μ := μ)
      rw [hcov, measure_univ, hsupp, zero_add] at hsum
      exact hsum.symm
    simp [measureReal_def, huniv]
  | insert b₀ B' hb₀ ih =>
    intro m hlt hsupp
    have hb₀_lt_m : b₀ < m := hlt b₀ (Finset.mem_insert_self b₀ B')
    have hb₀_notMem : b₀ ∉ B' := fun hmem ↦ (hb₀ b₀ hmem).false
    have hB'_lt : ∀ b ∈ B', b < b₀ := hb₀
    have hsupp_b₀ : μ (Set.Iio b₀ \ (B' : Set ℝ)) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) hsupp
      refine ⟨hx.1.trans hb₀_lt_m, fun hmem ↦ ?_⟩
      rcases Finset.mem_insert.mp hmem with rfl | hxB'
      · exact hx.1.ne rfl
      · exact hx.2 hxB'
    have hIoo : μ (Set.Ioo b₀ m) = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_) hsupp
      refine ⟨hx.2, fun hmem ↦ ?_⟩
      rcases Finset.mem_insert.mp hmem with rfl | hxB'
      · exact hx.1.ne' rfl
      · exact (not_lt_of_gt hx.1) (hb₀ x hxB')
    have hsurv_b₀ : ProbabilityTheory.survivalFun μ b₀ = μ.real (Set.Ici m) := by
      rw [ProbabilityTheory.survivalFun_eq_measureReal_Ioi]
      have hunion : Set.Ioi b₀ = Set.Ioo b₀ m ∪ Set.Ici m :=
        (Set.Ioo_union_Ici_eq_Ioi hb₀_lt_m).symm
      have hdisj : Disjoint (Set.Ioo b₀ m) (Set.Ici m) :=
        Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_le_of_gt hx1.2 hx2
      rw [hunion, measureReal_union hdisj measurableSet_Ici,
        measureReal_def, hIoo, ENNReal.toReal_zero, zero_add]
    rw [Finset.prod_insert hb₀_notMem, ← ih b₀ hB'_lt hsupp_b₀]
    by_cases hzero : μ.real (Set.Ici b₀) = 0
    · simp only [hzero, ↓reduceIte, mul_zero]
      exact le_antisymm
        ((measureReal_mono (Set.Ici_subset_Ici.mpr hb₀_lt_m.le)).trans_eq hzero)
        measureReal_nonneg
    · simp only [hzero, ↓reduceIte, hsurv_b₀, div_mul_cancel₀ _ hzero]

/-- Conditional survival chain rule: whenever a finite set `S : Finset ℝ` carries all mass of a
probability measure `μ` on `(-∞, t]`, the survival function $S_\mu(t) = P(\tau > t)$ factors into
conditional step survival probabilities $P(\tau > u \mid \tau \ge u)$ over $u \in S$ with
$u \le t$. -/
theorem survivalFun_eq_prod_cond_Ici {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : Finset ℝ)
    (t : ℝ) (hsupp : μ (Set.Iic t \ (S : Set ℝ)) = 0) :
    ProbabilityTheory.survivalFun μ t =
      ∏ u ∈ S.filter (· ≤ t),
        (if μ.real (Set.Ici u) = 0 then 1
          else ProbabilityTheory.survivalFun μ u / μ.real (Set.Ici u)) := by
  let A := S.filter (· ≤ t)
  have hA_sub : Set.Iic t \ (A : Set ℝ) ⊆ Set.Iic t \ (S : Set ℝ) := by
    intro x hx
    refine ⟨hx.1, fun hxS ↦ hx.2 ?_⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hxS, hx.1⟩)
  have hA_supp : μ (Set.Iic t \ (A : Set ℝ)) = 0 := measure_mono_null hA_sub hsupp
  by_cases hA : A.Nonempty
  · let m := A.max' hA
    let B := A.erase m
    have hm_mem : m ∈ A := Finset.max'_mem A hA
    have hm_le_t : m ≤ t := (Finset.mem_filter.mp hm_mem).2
    have hB_lt : ∀ b ∈ B, b < m := fun b hb ↦
      lt_of_le_of_ne (Finset.le_max' A b (Finset.mem_of_mem_erase hb))
        (Finset.ne_of_mem_erase hb)
    have hB_sub : Set.Iio m \ (B : Set ℝ) ⊆ Set.Iic t \ (A : Set ℝ) := by
      intro x hx
      refine ⟨hx.1.le.trans hm_le_t, fun hxA ↦ hx.2 ?_⟩
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hx.1.ne, Finset.mem_coe.mp hxA⟩)
    have hB_supp : μ (Set.Iio m \ (B : Set ℝ)) = 0 := measure_mono_null hB_sub hA_supp
    have hIoc_sub : Set.Ioc m t ⊆ Set.Iic t \ (A : Set ℝ) := by
      intro x hx
      refine ⟨hx.2, fun hxA ↦ ?_⟩
      exact not_le_of_gt hx.1 (Finset.le_max' A x (Finset.mem_coe.mp hxA))
    have hIoc : μ (Set.Ioc m t) = 0 := measure_mono_null hIoc_sub hA_supp
    have hsurv_m : ProbabilityTheory.survivalFun μ m = ProbabilityTheory.survivalFun μ t := by
      rw [ProbabilityTheory.survivalFun_eq_measureReal_Ioi,
        ProbabilityTheory.survivalFun_eq_measureReal_Ioi]
      have hunion : Set.Ioi m = Set.Ioc m t ∪ Set.Ioi t :=
        (Set.Ioc_union_Ioi_eq_Ioi hm_le_t).symm
      rw [hunion, measureReal_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi,
        measureReal_def, hIoc, ENNReal.toReal_zero, zero_add]
    have hprod_B := measureReal_Ici_eq_prod_lt B m hB_lt hB_supp
    change ProbabilityTheory.survivalFun μ t = ∏ u ∈ A, _
    rw [← Finset.insert_erase hm_mem, Finset.prod_insert (Finset.notMem_erase m A), ← hprod_B]
    by_cases hzero : μ.real (Set.Ici m) = 0
    · simp only [hzero, ↓reduceIte, mul_zero]
      rw [ProbabilityTheory.survivalFun_eq_measureReal_Ioi]
      have hsub : Set.Ioi t ⊆ Set.Ici m := fun x hx ↦ hm_le_t.trans (le_of_lt hx)
      exact le_antisymm ((measureReal_mono hsub).trans_eq hzero) measureReal_nonneg
    · simp only [hzero, ↓reduceIte, div_mul_cancel₀ _ hzero, hsurv_m]
  · have hA_empty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    change ProbabilityTheory.survivalFun μ t = ∏ u ∈ A, _
    rw [hA_empty, Finset.prod_empty]
    rw [hA_empty, Finset.coe_empty, Set.sdiff_empty] at hA_supp
    exact ProbabilityTheory.survivalFun_eq_one_of_measure_Iic_eq_zero hA_supp

/-- Corollary of `survivalFun_eq_prod_cond_Ici` for any discrete probability measure `μ`
concentrated on a finite set `S : Finset ℝ`. -/
theorem survivalFun_eq_prod_of_compl_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (S : Finset ℝ) (hS : μ ((S : Set ℝ)ᶜ) = 0) (t : ℝ) :
    ProbabilityTheory.survivalFun μ t =
      ∏ u ∈ S.filter (· ≤ t),
        (if μ.real (Set.Ici u) = 0 then 1
          else ProbabilityTheory.survivalFun μ u / μ.real (Set.Ici u)) :=
  survivalFun_eq_prod_cond_Ici S t (measure_mono_null (fun _ hx ↦ hx.2) hS)

/-! ### Appendix B.1–B.2: Concomitant Order Statistics and Censoring Invariance -/

/-- Tie-breaking concomitant sorting permutation on `Fin N`, sorting observations `(Z i, !δ i)`
lexicographically so that uncensored detections (`δ = true`, `!δ = false`) precede censorings
(`δ = false`, `!δ = true`) at tied times. -/
noncomputable def concomitantSort {N : ℕ} (Z : Fin N → ℝ) (δ : Fin N → Bool) :
    Equiv.Perm (Fin N) :=
  Tuple.sort (fun i : Fin N ↦ toLex (Z i, !δ i))

/-- Definitional expansion of `concomitantSort`. -/
theorem concomitantSort_def {N : ℕ} (Z : Fin N → ℝ) (δ : Fin N → Bool) :
    concomitantSort Z δ = Tuple.sort (fun i : Fin N ↦ toLex (Z i, !δ i)) := by
  rfl

/-- Evaluating `Z` along `concomitantSort Z δ` recovers the canonical order statistics
`TauCeti.orderStatistic k Z` for every `Z : Fin N → ℝ` (even in the presence of ties). -/
theorem concomitantSort_apply_eq_orderStatistic {N : ℕ} (Z : Fin N → ℝ) (δ : Fin N → Bool)
    (k : Fin N) : Z (concomitantSort Z δ k) = TauCeti.orderStatistic k Z := by
  have hmono₁ : Monotone (Z ∘ concomitantSort Z δ) := by
    rw [concomitantSort_def]
    have hlex := Tuple.monotone_sort (fun i : Fin N ↦ toLex (Z i, !δ i))
    intro i j hij
    rcases Prod.Lex.toLex_le_toLex.mp (hlex hij) with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  have hmono₂ : Monotone (Z ∘ Tuple.sort Z) := Tuple.monotone_sort Z
  rw [TauCeti.orderStatistic_def]
  exact congr_fun (Tuple.unique_monotone hmono₁ hmono₂) k

/-- When the observed times `Z` are pairwise distinct (`Function.Injective Z`), `concomitantSort`
coincides with `Tuple.sort Z`. -/
theorem concomitantSort_eq_sort_of_injective {N : ℕ} {Z : Fin N → ℝ} (hZ : Function.Injective Z)
    (δ : Fin N → Bool) : concomitantSort Z δ = Tuple.sort Z := by
  ext1 k
  apply hZ
  have h1 := concomitantSort_apply_eq_orderStatistic Z δ k
  rw [TauCeti.orderStatistic_def] at h1
  exact h1

/-- Any downward-closed subset `S` of `Fin N` consists of indices `k` with `(k : ℕ) < S.card`. -/
private lemma mem_iff_val_lt_card_of_downward {N : ℕ} {S : Finset (Fin N)}
    (hdown : ∀ ⦃i j : Fin N⦄, i ≤ j → j ∈ S → i ∈ S) (k : Fin N) :
    k ∈ S ↔ (k : ℕ) < S.card := by
  let I : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < S.card
  have hS_le : S.card ≤ N := (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
  have hI_card : I.card = S.card := by
    have hbij : I = (Finset.range S.card).attach.image
        (fun x ↦ ⟨x.1, (Finset.mem_range.mp x.2).trans_le hS_le⟩) := by
      ext j
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨fun hj ↦ ⟨j.1, Finset.mem_range.mpr hj, Fin.ext rfl⟩,
        fun ⟨m, hm, hmj⟩ ↦ by subst hmj; exact Finset.mem_range.mp hm⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b hab ↦ Subtype.ext (Fin.mk.inj hab)),
      Finset.card_attach, Finset.card_range]
  have hsub : S ⊆ I := by
    intro x hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ x, ?_⟩
    by_contra hge
    have hle : S.card ≤ (x : ℕ) := not_lt.mp hge
    have hI_sub : I ⊆ S.erase x := by
      intro y hy
      have hy_lt : (y : ℕ) < (x : ℕ) :=
        ((Finset.mem_filter.mp hy).2).trans_le hle
      exact Finset.mem_erase.mpr ⟨Fin.ne_of_lt hy_lt, hdown (Fin.le_of_lt hy_lt) hx⟩
    have hcard := Finset.card_le_card hI_sub
    rw [hI_card, Finset.card_erase_of_mem hx] at hcard
    have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨x, hx⟩
    omega
  have hEq : S = I := Finset.eq_of_subset_of_card_le hsub (by rw [hI_card])
  have hkI : k ∈ I ↔ (k : ℕ) < S.card :=
    Finset.mem_filter.trans (by simp only [Finset.mem_univ, true_and])
  rwa [← hEq] at hkI

/-- Telescoping product $\prod_{r=0}^{d-1} (1 - 1 / (M - r)) = 1 - d / M$ for `d ≤ M` and
`0 < M`. -/
private lemma prod_one_sub_inv_sub_eq {M : ℕ} (hM : 0 < M) :
    ∀ d ≤ M, (∏ r ∈ Finset.range d, (1 - (1 : ℝ) / ((M - r : ℕ) : ℝ))) =
      1 - (d : ℝ) / (M : ℝ) := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    have hd_lt : d < M := Nat.lt_of_succ_le hd
    have hMd_pos : (0 : ℝ) < ((M - d : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hd_lt
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    rw [Finset.prod_range_succ, ih (Nat.le_of_succ_le hd)]
    have hcast1 : ((M - d : ℕ) : ℝ) = (M : ℝ) - (d : ℝ) := Nat.cast_sub (Nat.le_of_lt hd_lt)
    have hcast2 : (((d + 1 : ℕ) : ℝ)) = (d : ℝ) + 1 := by push_cast; ring
    rw [hcast2]
    field_simp [hMd_pos.ne', hM_pos.ne']
    rw [hcast1]
    ring

/-- Product-limit equivalence for sorted tuples: when `(Z', !δ')` is lexicographically monotone on
`Fin N`, `kaplanMeier Z' δ' t` equals the rank-indexed concomitant product. -/
private lemma kaplanMeier_eq_prod_of_monotone_lex {N : ℕ} {Z' : Fin N → ℝ} {δ' : Fin N → Bool}
    (hlex : Monotone (fun k : Fin N ↦ toLex (Z' k, !δ' k))) (t : ℝ) :
    ProbabilityTheory.kaplanMeier Z' δ' t =
      ∏ k : Fin N,
        if Z' k ≤ t then (1 - (if δ' k then (1 : ℝ) else 0) / ((N - (k : ℕ) : ℕ) : ℝ)) else 1 := by
  have hZ_mono : Monotone Z' := by
    intro i j hij
    rcases Prod.Lex.toLex_le_toLex.mp (hlex hij) with hlt | ⟨heq, _⟩
    · exact hlt.le
    · exact heq.le
  let g : Fin N → ℝ := fun k ↦ 1 - (1 : ℝ) / ((N - (k : ℕ) : ℕ) : ℝ)
  let S : Finset (Fin N) := Finset.univ.filter fun k ↦ Z' k ≤ t ∧ δ' k = true
  have hrhs : (∏ k : Fin N,
      if Z' k ≤ t then (1 - (if δ' k then (1 : ℝ) else 0) / ((N - (k : ℕ) : ℕ) : ℝ)) else 1) =
      ∏ k ∈ S, g k := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun k : Fin N ↦ Z' k ≤ t ∧ δ' k = true)]
    have h1 : ∏ k ∈ S,
        (if Z' k ≤ t then (1 - (if δ' k then (1 : ℝ) else 0) / ((N - (k : ℕ) : ℕ) : ℝ)) else 1) =
        ∏ k ∈ S, g k := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rcases (Finset.mem_filter.mp hk).2 with ⟨hle, hδ⟩
      simp [hle, hδ, g]
    have h2 : ∏ k ∈ Finset.univ.filter (fun k : Fin N ↦ ¬(Z' k ≤ t ∧ δ' k = true)),
        (if Z' k ≤ t then (1 - (if δ' k then (1 : ℝ) else 0) / ((N - (k : ℕ) : ℕ) : ℝ)) else 1) =
        1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hnot := (Finset.mem_filter.mp hk).2
      by_cases hle : Z' k ≤ t
      · have hδ : δ' k = false := Bool.eq_false_iff.mpr fun ht' ↦ hnot ⟨hle, ht'⟩
        simp [hle, hδ]
      · simp [hle]
    change (∏ k ∈ S, _) * _ = _
    rw [h1, h2, mul_one]
  rw [hrhs, ProbabilityTheory.kaplanMeier_def]
  let T_ev := (ProbabilityTheory.eventTimeFinset Z' δ').filter (· ≤ t)
  have hmaps : ∀ k ∈ S, Z' k ∈ T_ev := by
    intro k hk
    rcases (Finset.mem_filter.mp hk).2 with ⟨hle, hδ⟩
    exact Finset.mem_filter.mpr ⟨ProbabilityTheory.mem_eventTimeFinset_iff.mpr ⟨k, hδ, rfl⟩, hle⟩
  rw [← Finset.prod_fiberwise_of_maps_to hmaps g]
  refine Finset.prod_congr rfl fun u hu ↦ ?_
  have hu_le_t : u ≤ t := (Finset.mem_filter.mp hu).2
  have hu_ev : u ∈ ProbabilityTheory.eventTimeFinset Z' δ' := (Finset.mem_filter.mp hu).1
  let S₁ : Finset (Fin N) := Finset.univ.filter fun k ↦ Z' k < u
  let S₂ : Finset (Fin N) :=
    Finset.univ.filter fun k ↦ toLex (Z' k, !δ' k) ≤ toLex (u, false)
  let E : Finset (Fin N) := S.filter fun k ↦ Z' k = u
  have hE_eq : E = Finset.univ.filter (fun k ↦ Z' k = u ∧ δ' k = true) := by
    ext k
    simp only [E, S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨_, hδ⟩, hZ⟩ ↦ ⟨hZ, hδ⟩, fun ⟨hZ, hδ⟩ ↦ ⟨⟨hZ.trans_le hu_le_t, hδ⟩, hZ⟩⟩
  have hS₁_down : ∀ ⦃i j : Fin N⦄, i ≤ j → j ∈ S₁ → i ∈ S₁ := by
    intro i j hij hj
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact (hZ_mono hij).trans_lt hj
  have hS₂_down : ∀ ⦃i j : Fin N⦄, i ≤ j → j ∈ S₂ → i ∈ S₂ := by
    intro i j hij hj
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact (hlex hij).trans hj
  have hS₂_union : S₂ = S₁ ∪ E := by
    ext k
    simp only [S₂, S₁, hE_eq, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.Lex.toLex_le_toLex]
    cases hδ : δ' k <;> simp
  have hdisj : Disjoint S₁ E := by
    rw [hE_eq, Finset.disjoint_left]
    intro k hk1 hk2
    exact ((Finset.mem_filter.mp hk1).2).ne ((Finset.mem_filter.mp hk2).2.1)
  let m := S₁.card
  let d := ProbabilityTheory.eventCountAt Z' δ' u
  have hd_eq : E.card = d := by
    dsimp only [d]; rw [hE_eq, ProbabilityTheory.eventCountAt_def]
  have hS₂_card : S₂.card = m + d := by rw [hS₂_union, Finset.card_union_of_disjoint hdisj, hd_eq]
  have hatRisk : ProbabilityTheory.atRiskCount Z' u = N - m := by
    rw [ProbabilityTheory.atRiskCount_def]
    have hcompl : (Finset.univ.filter fun k : Fin N ↦ u ≤ Z' k) = S₁ᶜ := by
      ext k; simp [S₁, not_lt]
    rw [hcompl, Finset.card_compl, Fintype.card_fin]
  have hm_add_d_le : m + d ≤ N := by
    rw [← hS₂_card]; exact (Finset.card_le_univ S₂).trans_eq (Fintype.card_fin N)
  have hE_mem : ∀ k : Fin N, k ∈ E ↔ m ≤ (k : ℕ) ∧ (k : ℕ) < m + d := by
    intro k
    have hk1 := mem_iff_val_lt_card_of_downward hS₁_down k
    have hk2 := mem_iff_val_lt_card_of_downward hS₂_down k
    rw [hS₂_card] at hk2
    constructor
    · intro hkE
      have hkS₂ : k ∈ S₂ := by rw [hS₂_union]; exact Finset.mem_union_right _ hkE
      have hk_not_S₁ : k ∉ S₁ := Finset.disjoint_right.mp hdisj hkE
      exact ⟨not_lt.mp (mt hk1.mpr hk_not_S₁), hk2.mp hkS₂⟩
    · rintro ⟨hge, hlt⟩
      have hkS₂ : k ∈ S₂ := hk2.mpr hlt
      rw [hS₂_union] at hkS₂
      rcases Finset.mem_union.mp hkS₂ with hkS₁ | hkE
      · exact absurd (hk1.mp hkS₁) (not_lt.mpr hge)
      · exact hkE
  have hprod_E : (∏ k ∈ E, g k) =
      ∏ r ∈ Finset.range d, (1 - (1 : ℝ) / ((N - m - r : ℕ) : ℝ)) := by
    refine (Finset.prod_bij (fun (r : ℕ) (hr : r ∈ Finset.range d) ↦
        (⟨m + r, (Nat.add_lt_add_left (Finset.mem_range.mp hr) m).trans_le hm_add_d_le⟩ : Fin N))
      (fun r hr ↦ (hE_mem _).mpr ⟨Nat.le_add_right m r,
        Nat.add_lt_add_left (Finset.mem_range.mp hr) m⟩)
      (fun r₁ _ r₂ _ heq ↦ Nat.add_left_cancel (Fin.mk.inj heq))
      (fun k hk ↦ ?_)
      (fun r _ ↦ ?_)).symm
    · rcases (hE_mem k).mp hk with ⟨hge, hlt⟩
      refine ⟨(k : ℕ) - m, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
      change m + ((k : ℕ) - m) = (k : ℕ)
      omega
    · simp only [g]
      have hsub : N - (m + r) = N - m - r := by omega
      rw [hsub]
  change 1 - (d : ℝ) / (ProbabilityTheory.atRiskCount Z' u : ℝ) = ∏ k ∈ E, g k
  have hM_pos : 0 < ProbabilityTheory.atRiskCount Z' u :=
    ProbabilityTheory.atRiskCount_pos_of_mem_eventTimeFinset hu_ev
  have hd_le_M : d ≤ ProbabilityTheory.atRiskCount Z' u :=
    ProbabilityTheory.eventCountAt_le_atRiskCount Z' δ' u
  rw [hatRisk] at hM_pos hd_le_M ⊢
  rw [hprod_E, prod_one_sub_inv_sub_eq hM_pos d hd_le_M]

/-- Concomitant order-statistic product-limit representation of the Kaplan–Meier estimator:
sorting `(Z i, !δ i)` lexicographically via `σ := concomitantSort Z δ` (placing detections before
censorings at ties) expresses `kaplanMeier Z δ t` as
$\prod_{k=0}^{N-1} (1 - \delta_{[k+1:N]} / (N - k))^{\mathbf{1}(Z_{k+1:N} \le t)}$. -/
theorem kaplanMeier_eq_prod_concomitant {N : ℕ} (Z : Fin N → ℝ) (δ : Fin N → Bool) (t : ℝ) :
    ProbabilityTheory.kaplanMeier Z δ t =
      ∏ k : Fin N,
        if Z (concomitantSort Z δ k) ≤ t then
          (1 - (if δ (concomitantSort Z δ k) then (1 : ℝ) else 0) / ((N - (k : ℕ) : ℕ) : ℝ))
        else 1 := by
  let σ := concomitantSort Z δ
  rw [← ProbabilityTheory.kaplanMeier_comp_equiv σ Z δ t, concomitantSort_def]
  exact kaplanMeier_eq_prod_of_monotone_lex
    (Tuple.monotone_sort (fun i : Fin N ↦ toLex (Z i, !δ i))) t

/-- Censoring-observability invariance for `kmArlSampleSurvival`: any two detection-time vectors
`τ₁` and `τ₂` that agree on which sequences are uncensored (`τ i < C i`) and take equal detection
times on uncensored sequences yield identical Kaplan–Meier survival curves. -/
theorem kmArlSampleSurvival_congr_censored {ι : Type*} [Fintype ι] {τ₁ τ₂ C : ι → ℝ}
    (hobs : ∀ i, (τ₁ i < C i ↔ τ₂ i < C i) ∧ (τ₁ i < C i → τ₁ i = τ₂ i)) (t : ℝ) :
    kmArlSampleSurvival τ₁ C t = kmArlSampleSurvival τ₂ C t := by
  rw [kmArlSampleSurvival_def, kmArlSampleSurvival_def]
  have hmin : (fun i ↦ min (τ₁ i) (C i)) = fun i ↦ min (τ₂ i) (C i) := by
    ext i
    by_cases h1 : τ₁ i < C i
    · have h2 : τ₂ i < C i := (hobs i).1.mp h1
      rw [min_eq_left h1.le, min_eq_left h2.le, (hobs i).2 h1]
    · have h2 : ¬ τ₂ i < C i := fun h ↦ h1 ((hobs i).1.mpr h)
      rw [min_eq_right (not_lt.mp h1), min_eq_right (not_lt.mp h2)]
  have hδ : (fun i ↦ decide (τ₁ i < C i)) = fun i ↦ decide (τ₂ i < C i) := by
    ext i; simp [(hobs i).1]
  rw [hmin, hδ]

/-- Censoring-observability invariance for `kmArlEstimator`: unobserved post-censoring detection
times (`C i ≤ τ i`) do not affect `kmArlEstimator`. -/
theorem kmArlEstimator_congr_censored {ι : Type*} [Fintype ι] {τ₁ τ₂ C : ι → ℝ}
    (hobs : ∀ i, (τ₁ i < C i ↔ τ₂ i < C i) ∧ (τ₁ i < C i → τ₁ i = τ₂ i)) (a : ℝ) :
    kmArlEstimator τ₁ C a = kmArlEstimator τ₂ C a := by
  simp only [kmArlEstimator_def, kmArlSampleSurvival_congr_censored hobs]

end Papers.arxiv_2605_18798
