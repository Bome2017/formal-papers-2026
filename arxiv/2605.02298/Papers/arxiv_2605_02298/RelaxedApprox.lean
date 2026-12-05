module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Maga, "On the approximation of
   permutons", arXiv:2605.02298 (v1), https://arxiv.org/abs/2605.02298. Original paper copyright
   (c) 2026 Balázs Maga, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Permuton.Basic
public import PaperLib.Probability.Permuton.Empirical
public import Papers.arxiv_2605_02298.Defs
public import Papers.arxiv_2605_02298.FractalGrid

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.Real

/-!
# Admissible Permuton Rescaling Families and Relaxed Approximation Error

This module formalizes the Section 1.2 analysis of admissible permutation-rescaling families
$\mathrm{Perm}(\pi)$ and the relaxed approximation error $D_n'(\mu)$ from Balázs Maga,
*On the approximation of permutons* (`arXiv:2605.02298v1`), proved under standard Lean axioms:

1. **Uniform rectangular-distance bounds on $\mathrm{Perm}(\pi)$**:
   - `rectDist_mem_permFamily_le` and `rectDist_mem_permFamily_empiricalPermuton_le` prove that any
     two permutons in $\mathrm{Perm}(\pi)$ (and in particular any $\nu \in \mathrm{Perm}(\pi)$ and
     the canonical empirical permuton $\widehat{\pi}$) have rectangular distance at most $4 / n$.
   - `permFamily_real_below_above_eq_zero`, `card_empiricalCell_subset_le_measure`, and
     `card_empiricalCell_subset_le_measureReal` establish exact strip-vanishing and base-square
     mass-counting laws for arbitrary $\nu \in \mathrm{Perm}(\pi)$.
2. **Metrization of weak convergence on `Permuton` and $\mathrm{Perm}(\pi)$ equivalence**:
   - `tendsto_permuton_iff_rectDist_tendsto_zero` proves via the Portmanteau theorem, uniform
     grid equicontinuity, and compactness of `Permuton` that `rectDist` metrizes the weak topology
     on `ProbabilityTheory.Permuton`.
   - `tendsto_permFamily_iff_empiricalPermuton` deduces that along any sequence $n_k \to \infty$,
     convergence of $\nu_k \in \mathrm{Perm}(\pi_k)$ to $\mu$ is equivalent to $\widehat{\pi_k}
     \to \mu$.
3. **Characterization of everywhere-vanishing relaxed error**
   (`forall_relaxedPermApproxError_eq_zero_iff`):
   - Proves that $D_n'(\mu) = 0$ for every $n \ge 1$ if and only if $\mu$ is one of the two
     monotone permutons `Permuton.id` or `Permuton.antiId`.

## Main declarations

* `Papers.«arxiv-2605.02298».rectDist_mem_permFamily_le`,
  `Papers.«arxiv-2605.02298».rectDist_mem_permFamily_empiricalPermuton_le`.
* `Papers.«arxiv-2605.02298».tendsto_permuton_iff_rectDist_tendsto_zero`,
  `Papers.«arxiv-2605.02298».tendsto_permFamily_iff_empiricalPermuton`.
* `Papers.«arxiv-2605.02298».forall_relaxedPermApproxError_eq_zero_iff`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2605_02298

/-! ### 1. Open-Cell Support, Rectangular Distance Bounds, and Strip Mass Laws on `PermFamily` -/

private lemma finset_sum_measure_apply_rel {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]

private def cellAffineMap (n : ℕ) (i j : Fin n) (p : ℝ × ℝ) : ℝ × ℝ :=
  (((i : ℝ) + p.1) / (n : ℝ), ((j : ℝ) + p.2) / (n : ℝ))

private def openCell (n : ℕ) (i j : Fin n) : Set (ℝ × ℝ) :=
  Set.Ioo ((i : ℝ) / (n : ℝ)) (((i : ℝ) + 1) / (n : ℝ)) ×ˢ
    Set.Ioo ((j : ℝ) / (n : ℝ)) (((j : ℝ) + 1) / (n : ℝ))

private lemma measurable_cellAffineMap (n : ℕ) (i j : Fin n) :
    Measurable (cellAffineMap n i j) := by
  unfold cellAffineMap
  fun_prop

private lemma measurableSet_openCell (n : ℕ) (i j : Fin n) :
    MeasurableSet (openCell n i j) :=
  measurableSet_Ioo.prod measurableSet_Ioo

private lemma openCell_subset_empiricalCell (n : ℕ) (i j : Fin n) :
    openCell n i j ⊆ ProbabilityTheory.empiricalCell n i j := by
  rw [ProbabilityTheory.empiricalCell_def]
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  exact ⟨Set.Ioo_subset_Icc_self hx, Set.Ioo_subset_Icc_self hy⟩

private lemma preimage_cellAffineMap_openCell (n : ℕ) [NeZero n] (i j : Fin n) :
    cellAffineMap n i j ⁻¹' openCell n i j = Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  ext ⟨u, v⟩
  simp only [cellAffineMap, openCell, Set.mem_preimage, Set.mem_prod, Set.mem_Ioo,
    div_lt_div_iff_of_pos_right hn_pos]
  constructor
  · rintro ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma map_cellAffineMap_compl_openCell {n : ℕ} [NeZero n] (i j : Fin n)
    (ρ : ProbabilityTheory.Permuton) :
    (ρ.toMeasure.map (cellAffineMap n i j)) (openCell n i j)ᶜ = 0 := by
  rw [Measure.map_apply (measurable_cellAffineMap n i j) (measurableSet_openCell n i j).compl,
    Set.preimage_compl, preimage_cellAffineMap_openCell]
  exact ae_iff.mp ρ.ae_mem_Ioo

private def localCellMeasure (n : ℕ) (i j : Fin n)
    (ρ : ProbabilityTheory.Permuton) : Measure (ℝ × ℝ) :=
  ENNReal.ofReal (n : ℝ)⁻¹ • ρ.toMeasure.map (cellAffineMap n i j)

private lemma localCellMeasure_univ (n : ℕ) (i j : Fin n) (ρ : ProbabilityTheory.Permuton) :
    localCellMeasure n i j ρ Set.univ = ENNReal.ofReal (n : ℝ)⁻¹ := by
  rw [localCellMeasure, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_cellAffineMap n i j) MeasurableSet.univ,
    Set.preimage_univ, measure_univ, mul_one]

private lemma localCellMeasure_le (n : ℕ) (i j : Fin n) (ρ : ProbabilityTheory.Permuton)
    (S : Set (ℝ × ℝ)) :
    localCellMeasure n i j ρ S ≤ ENNReal.ofReal (n : ℝ)⁻¹ :=
  (measure_mono (Set.subset_univ S)).trans_eq (localCellMeasure_univ n i j ρ)

private lemma localCellMeasure_ne_top (n : ℕ) (i j : Fin n) (ρ : ProbabilityTheory.Permuton)
    (S : Set (ℝ × ℝ)) :
    localCellMeasure n i j ρ S ≠ ⊤ :=
  ((localCellMeasure_le n i j ρ S).trans_lt ENNReal.ofReal_lt_top).ne

private lemma localCellMeasure_real_bounds (n : ℕ) (i j : Fin n)
    (ρ : ProbabilityTheory.Permuton) (S : Set (ℝ × ℝ)) :
    0 ≤ (localCellMeasure n i j ρ).real S ∧ (localCellMeasure n i j ρ).real S ≤ (n : ℝ)⁻¹ := by
  refine ⟨measureReal_nonneg, ?_⟩
  rw [measureReal_def, ← ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg n))]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (localCellMeasure_le n i j ρ S)

private lemma localCellMeasure_of_openCell_subset {n : ℕ} [NeZero n] (i j : Fin n)
    (ρ : ProbabilityTheory.Permuton) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hsub : openCell n i j ⊆ S) :
    localCellMeasure n i j ρ S = ENNReal.ofReal (n : ℝ)⁻¹ := by
  have hcompl_zero : localCellMeasure n i j ρ Sᶜ = 0 := by
    refine measure_mono_null (Set.compl_subset_compl.mpr hsub) ?_
    rw [localCellMeasure, smul_apply, smul_eq_mul, map_cellAffineMap_compl_openCell, mul_zero]
  have huniv := measure_add_measure_compl (μ := localCellMeasure n i j ρ) hS
  rw [hcompl_zero, add_zero, localCellMeasure_univ] at huniv
  exact huniv

private lemma localCellMeasure_real_of_openCell_subset {n : ℕ} [NeZero n] (i j : Fin n)
    (ρ : ProbabilityTheory.Permuton) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    (hsub : openCell n i j ⊆ S) :
    (localCellMeasure n i j ρ).real S = (n : ℝ)⁻¹ := by
  rw [measureReal_def, localCellMeasure_of_openCell_subset i j ρ hS hsub,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg n))]

private lemma localCellMeasure_of_disjoint_openCell {n : ℕ} [NeZero n] (i j : Fin n)
    (ρ : ProbabilityTheory.Permuton) {S : Set (ℝ × ℝ)}
    (hdisj : Disjoint (openCell n i j) S) :
    localCellMeasure n i j ρ S = 0 := by
  refine measure_mono_null hdisj.subset_compl_left ?_
  rw [localCellMeasure, smul_apply, smul_eq_mul, map_cellAffineMap_compl_openCell, mul_zero]

private lemma localCellMeasure_real_of_disjoint_openCell {n : ℕ} [NeZero n] (i j : Fin n)
    (ρ : ProbabilityTheory.Permuton) {S : Set (ℝ × ℝ)}
    (hdisj : Disjoint (openCell n i j) S) :
    (localCellMeasure n i j ρ).real S = 0 := by
  rw [measureReal_def, localCellMeasure_of_disjoint_openCell i j ρ hdisj, ENNReal.toReal_zero]

private lemma rescaledPermMeasure_eq_sum_localCellMeasure {n : ℕ} (π : Equiv.Perm (Fin n))
    (loc : Fin n → ProbabilityTheory.Permuton) :
    rescaledPermMeasure π loc = ∑ i : Fin n, localCellMeasure n i (π i) (loc i) := rfl

private lemma rescaledPermMeasure_real_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (loc : Fin n → ProbabilityTheory.Permuton) (S : Set (ℝ × ℝ)) :
    (rescaledPermMeasure π loc).real S =
      ∑ i : Fin n, (localCellMeasure n i (π i) (loc i)).real S := by
  rw [rescaledPermMeasure_eq_sum_localCellMeasure, measureReal_def, finset_sum_measure_apply_rel,
    ENNReal.toReal_sum fun i _ ↦ localCellMeasure_ne_top n i (π i) (loc i) S]
  rfl

/-- Distinct open `1 / n`-grid intervals are disjoint. -/
theorem disjoint_Ioo_grid {n : ℕ} [NeZero n] {i j : Fin n} (hij : i ≠ j) :
    Disjoint (Set.Ioo ((i : ℝ) / (n : ℝ)) (((i : ℝ) + 1) / (n : ℝ)))
      (Set.Ioo ((j : ℝ) / (n : ℝ)) (((j : ℝ) + 1) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hle : ((i : ℝ) + 1) / (n : ℝ) ≤ (j : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hn_pos.le
    linarith [hxi.2, hxj.1]
  · have hle : ((j : ℝ) + 1) / (n : ℝ) ≤ (i : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hn_pos.le
    linarith [hxj.2, hxi.1]

/-- At most one index `i : Fin n` places `t : ℝ` inside `Ioo (f i / n) ((f i + 1) / n)` when `f`
is injective. -/
theorem card_filter_mem_Ioo_grid_le_one {n : ℕ} [NeZero n] (f : Fin n → Fin n)
    (hf : Function.Injective f) (t : ℝ) [DecidablePred fun i : Fin n ↦
      t ∈ Set.Ioo (((f i : ℕ) : ℝ) / (n : ℝ)) ((((f i : ℕ) : ℝ) + 1) / (n : ℝ))] :
    (Finset.univ.filter fun i : Fin n ↦
      t ∈ Set.Ioo (((f i : ℕ) : ℝ) / (n : ℝ)) ((((f i : ℕ) : ℝ) + 1) / (n : ℝ))).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun i hi j hj ↦ ?_
  by_contra hij
  exact Set.disjoint_left.mp (disjoint_Ioo_grid (hf.ne hij))
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

/-- If neither `a` nor `b` lies in `Ioo u v`, then either `Icc u v ⊆ Icc a b` or `Ioo u v` is
disjoint from `Icc a b`. -/
theorem Icc_subset_or_disjoint_Ioo_of_notMem {u v a b : ℝ}
    (ha : a ∉ Set.Ioo u v) (hb : b ∉ Set.Ioo u v) :
    Set.Icc u v ⊆ Set.Icc a b ∨ Disjoint (Set.Ioo u v) (Set.Icc a b) := by
  by_cases h : a ≤ u ∧ v ≤ b
  · exact Or.inl (Set.Icc_subset_Icc h.1 h.2)
  · refine Or.inr (Set.disjoint_left.mpr fun x hx hmem ↦ ?_)
    rcases not_and_or.mp h with hna | hnb
    · have hu_lt : u < a := lt_of_not_ge hna
      have hv_le : v ≤ a := by
        by_contra hva
        exact ha ⟨hu_lt, lt_of_not_ge hva⟩
      linarith [hx.2, hmem.1]
    · have hb_lt : b < v := lt_of_not_ge hnb
      have hb_le : b ≤ u := by
        by_contra hbu
        exact hb ⟨lt_of_not_ge hbu, hb_lt⟩
      linarith [hx.1, hmem.2]

/-- Any two permutons in `PermFamily π` lie at rectangular distance at most `4 / n`. -/
theorem rectDist_mem_permFamily_le {n : ℕ} [NeZero n] {π : Equiv.Perm (Fin n)}
    {ν₁ ν₂ : ProbabilityTheory.Permuton} (hν₁ : ν₁ ∈ PermFamily π) (hν₂ : ν₂ ∈ PermFamily π) :
    rectDist ν₁.toMeasure ν₂.toMeasure ≤ 4 / (n : ℝ) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨loc₁, hloc₁⟩ := hν₁
  obtain ⟨loc₂, hloc₂⟩ := hν₂
  obtain ⟨a, _, b, _, c, _, d, _, _, _, hmax⟩ := exists_rect_eq_rectDist ν₁ ν₂
  rw [← hmax, hloc₁, hloc₂]
  let R : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc c d
  have hR_meas : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  rw [rescaledPermMeasure_real_apply, rescaledPermMeasure_real_apply, ← Finset.sum_sub_distrib]
  let Bxa := Finset.univ.filter fun i : Fin n ↦
    a ∈ Set.Ioo ((i : ℝ) / (n : ℝ)) (((i : ℝ) + 1) / (n : ℝ))
  let Bxb := Finset.univ.filter fun i : Fin n ↦
    b ∈ Set.Ioo ((i : ℝ) / (n : ℝ)) (((i : ℝ) + 1) / (n : ℝ))
  let Byc := Finset.univ.filter fun i : Fin n ↦
    c ∈ Set.Ioo (((π i : ℕ) : ℝ) / (n : ℝ)) ((((π i : ℕ) : ℝ) + 1) / (n : ℝ))
  let Byd := Finset.univ.filter fun i : Fin n ↦
    d ∈ Set.Ioo (((π i : ℕ) : ℝ) / (n : ℝ)) ((((π i : ℕ) : ℝ) + 1) / (n : ℝ))
  let B := (Bxa ∪ Bxb) ∪ (Byc ∪ Byd)
  have hB_card : B.card ≤ 4 := by
    have h1 : Bxa.card ≤ 1 := card_filter_mem_Ioo_grid_le_one _ Function.injective_id a
    have h2 : Bxb.card ≤ 1 := card_filter_mem_Ioo_grid_le_one _ Function.injective_id b
    have h3 : Byc.card ≤ 1 := card_filter_mem_Ioo_grid_le_one π π.injective c
    have h4 : Byd.card ≤ 1 := card_filter_mem_Ioo_grid_le_one π π.injective d
    calc B.card ≤ (Bxa ∪ Bxb).card + (Byc ∪ Byd).card := Finset.card_union_le _ _
      _ ≤ (Bxa.card + Bxb.card) + (Byc.card + Byd.card) :=
          add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
      _ ≤ 4 := by omega
  have hout : ∀ i : Fin n, i ∉ B →
      (localCellMeasure n i (π i) (loc₁ i)).real R -
        (localCellMeasure n i (π i) (loc₂ i)).real R = 0 := by
    intro i hi
    simp only [B, Bxa, Bxb, Byc, Byd, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, not_or] at hi
    rcases Icc_subset_or_disjoint_Ioo_of_notMem hi.1.1 hi.1.2 with hx_sub | hx_disj
    · rcases Icc_subset_or_disjoint_Ioo_of_notMem hi.2.1 hi.2.2 with hy_sub | hy_disj
      · have hcell_sub : openCell n i (π i) ⊆ R :=
          (openCell_subset_empiricalCell n i (π i)).trans
            (by rw [ProbabilityTheory.empiricalCell_def]; exact Set.prod_mono hx_sub hy_sub)
        rw [localCellMeasure_real_of_openCell_subset i (π i) (loc₁ i) hR_meas hcell_sub,
          localCellMeasure_real_of_openCell_subset i (π i) (loc₂ i) hR_meas hcell_sub, sub_self]
      · have hdisj : Disjoint (openCell n i (π i)) R :=
          Set.disjoint_left.mpr fun p hp hpR ↦ Set.disjoint_left.mp hy_disj hp.2 hpR.2
        rw [localCellMeasure_real_of_disjoint_openCell i (π i) (loc₁ i) hdisj,
          localCellMeasure_real_of_disjoint_openCell i (π i) (loc₂ i) hdisj, sub_self]
    · have hdisj : Disjoint (openCell n i (π i)) R :=
        Set.disjoint_left.mpr fun p hp hpR ↦ Set.disjoint_left.mp hx_disj hp.1 hpR.1
      rw [localCellMeasure_real_of_disjoint_openCell i (π i) (loc₁ i) hdisj,
        localCellMeasure_real_of_disjoint_openCell i (π i) (loc₂ i) hdisj, sub_self]
  have hsum_eq :
      (∑ i : Fin n, ((localCellMeasure n i (π i) (loc₁ i)).real R -
        (localCellMeasure n i (π i) (loc₂ i)).real R)) =
      ∑ i ∈ B, ((localCellMeasure n i (π i) (loc₁ i)).real R -
        (localCellMeasure n i (π i) (loc₂ i)).real R) := by
    symm
    exact Finset.sum_subset (Finset.subset_univ B) fun i _ hi ↦ hout i hi
  rw [hsum_eq]
  have hterm_le : ∀ i ∈ B,
      |(localCellMeasure n i (π i) (loc₁ i)).real R -
        (localCellMeasure n i (π i) (loc₂ i)).real R| ≤ (n : ℝ)⁻¹ := fun i _ ↦ by
    have hb₁ := localCellMeasure_real_bounds n i (π i) (loc₁ i) R
    have hb₂ := localCellMeasure_real_bounds n i (π i) (loc₂ i) R
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc |∑ i ∈ B, ((localCellMeasure n i (π i) (loc₁ i)).real R -
          (localCellMeasure n i (π i) (loc₂ i)).real R)|
      ≤ ∑ i ∈ B, |(localCellMeasure n i (π i) (loc₁ i)).real R -
          (localCellMeasure n i (π i) (loc₂ i)).real R| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ B, (n : ℝ)⁻¹ := Finset.sum_le_sum hterm_le
    _ = (B.card : ℝ) * (n : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * (n : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hB_card) (inv_nonneg.mpr hn_pos.le)
    _ = 4 / (n : ℝ) := div_eq_mul_inv 4 (n : ℝ) |>.symm

/-- Rectangular distance bound `d_□(ν, π̂) ≤ 4 / n` for every `ν ∈ PermFamily π`. -/
theorem rectDist_mem_permFamily_empiricalPermuton_le {n : ℕ} [NeZero n]
    {π : Equiv.Perm (Fin n)} {ν : ProbabilityTheory.Permuton} (hν : ν ∈ PermFamily π) :
    rectDist ν.toMeasure (ProbabilityTheory.empiricalPermuton π).toMeasure ≤ 4 / (n : ℝ) :=
  rectDist_mem_permFamily_le hν (empiricalPermuton_mem_permFamily π)

/-- Every `ν ∈ PermFamily π` assigns zero mass to the vertical sub-rectangles strictly below and
above `empiricalCell n i (π i)` over `gridInterval n i`. -/
theorem permFamily_real_below_above_eq_zero {n : ℕ} [NeZero n]
    {π : Equiv.Perm (Fin n)} {ν : ProbabilityTheory.Permuton} (hν : ν ∈ PermFamily π)
    (i : Fin n) :
    ν.toMeasure.real (gridInterval n i ×ˢ Set.Icc (0 : ℝ) (((π i : ℕ) : ℝ) / (n : ℝ))) = 0 ∧
      ν.toMeasure.real (gridInterval n i ×ˢ
        Set.Icc ((((π i : ℕ) : ℝ) + 1) / (n : ℝ)) 1) = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨loc, hloc⟩ := hν
  have hdisj_x : ∀ m : Fin n, m ≠ i →
      Disjoint (Set.Ioo ((m : ℝ) / (n : ℝ)) (((m : ℝ) + 1) / (n : ℝ))) (gridInterval n i) := by
    intro m hmi
    refine Set.disjoint_left.mpr fun u hum hui ↦ ?_
    rw [mem_gridInterval_iff] at hui
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hmi) with hlt | hgt
    · have hle : ((m : ℝ) + 1) / (n : ℝ) ≤ (i : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hn_pos.le
      linarith [hum.2, hui.1]
    · have hle : ((i : ℝ) + 1) / (n : ℝ) ≤ (m : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hn_pos.le
      linarith [hui.2, hum.1]
  rw [hloc, rescaledPermMeasure_real_apply, rescaledPermMeasure_real_apply]
  refine ⟨Finset.sum_eq_zero fun m _ ↦ ?_, Finset.sum_eq_zero fun m _ ↦ ?_⟩
  · refine localCellMeasure_real_of_disjoint_openCell m (π m) (loc m)
      (Set.disjoint_left.mpr fun p hp hpR ↦ ?_)
    rcases eq_or_ne m i with rfl | hmi
    · linarith [hp.2.1, hpR.2.2]
    · exact Set.disjoint_left.mp (hdisj_x m hmi) hp.1 hpR.1
  · refine localCellMeasure_real_of_disjoint_openCell m (π m) (loc m)
      (Set.disjoint_left.mpr fun p hp hpR ↦ ?_)
    rcases eq_or_ne m i with rfl | hmi
    · linarith [hp.2.2, hpR.2.1]
    · exact Set.disjoint_left.mp (hdisj_x m hmi) hp.1 hpR.1

/-- Lower bound on `ν.toMeasure S` from a family `F` of base squares of `π` contained in `S`,
valid for every `ν ∈ PermFamily π`. -/
theorem card_empiricalCell_subset_le_measure {n : ℕ} [NeZero n]
    {π : Equiv.Perm (Fin n)} {ν : ProbabilityTheory.Permuton} (hν : ν ∈ PermFamily π)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (F : Finset (Fin n))
    (hF : ∀ j ∈ F, ProbabilityTheory.empiricalCell n j (π j) ⊆ S) :
    (F.card : ℝ≥0∞) * ENNReal.ofReal (n : ℝ)⁻¹ ≤ ν.toMeasure S := by
  obtain ⟨loc, hloc⟩ := hν
  rw [hloc, rescaledPermMeasure_eq_sum_localCellMeasure, finset_sum_measure_apply_rel]
  have hterm : ∀ j ∈ F,
      ENNReal.ofReal (n : ℝ)⁻¹ ≤ localCellMeasure n j (π j) (loc j) S := fun j hj ↦ by
    rw [localCellMeasure_of_openCell_subset j (π j) (loc j) hS
      ((openCell_subset_empiricalCell n j (π j)).trans (hF j hj))]
  calc (F.card : ℝ≥0∞) * ENNReal.ofReal (n : ℝ)⁻¹
      = ∑ _j ∈ F, ENNReal.ofReal (n : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ F, localCellMeasure n j (π j) (loc j) S := Finset.sum_le_sum hterm
    _ ≤ ∑ j : Fin n, localCellMeasure n j (π j) (loc j) S :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ F)

/-- Real-valued mass lower bound `(F.card : ℝ) * n⁻¹ ≤ ν.toMeasure.real S` from base squares of
`π` contained in `S`. -/
theorem card_empiricalCell_subset_le_measureReal {n : ℕ} [NeZero n]
    {π : Equiv.Perm (Fin n)} {ν : ProbabilityTheory.Permuton} (hν : ν ∈ PermFamily π)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (F : Finset (Fin n))
    (hF : ∀ j ∈ F, ProbabilityTheory.empiricalCell n j (π j) ⊆ S) :
    (F.card : ℝ) * (n : ℝ)⁻¹ ≤ ν.toMeasure.real S := by
  have hle := card_empiricalCell_subset_le_measure hν hS F hF
  have htr := ENNReal.toReal_mono (measure_ne_top ν.toMeasure S) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg n)), ← measureReal_def] at htr

/-! ### 2. Metrization of Weak Convergence on `Permuton` and `PermFamily` Equivalence -/

private lemma permuton_frontier_rect_null (μ : ProbabilityTheory.Permuton) (a b c d : ℝ) :
    μ.toMeasure (frontier (Set.Icc a b ×ˢ Set.Icc c d)) = 0 := by
  have hsub : frontier (Set.Icc a b ×ˢ Set.Icc c d) ⊆
      (({a} ×ˢ Set.univ) ∪ ({b} ×ˢ Set.univ)) ∪
        ((Set.univ ×ˢ {c}) ∪ (Set.univ ×ˢ {d})) := by
    intro p hp
    have hcl : closure (Set.Icc a b ×ˢ Set.Icc c d) = Set.Icc a b ×ˢ Set.Icc c d :=
      (isClosed_Icc.prod isClosed_Icc).closure_eq
    have hp_mem : p ∈ Set.Icc a b ×ˢ Set.Icc c d := hcl ▸ hp.1
    have hp_not_oo : p ∉ Set.Ioo a b ×ˢ Set.Ioo c d := fun hoo ↦
      hp.2 ((isOpen_Ioo.prod isOpen_Ioo).subset_interior_iff.mpr
        (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self) hoo)
    rcases not_and_or.mp hp_not_oo with hnx | hny
    · rcases eq_or_lt_of_le hp_mem.1.1 with rfl | hgt
      · exact Or.inl (Or.inl ⟨rfl, trivial⟩)
      · rcases eq_or_lt_of_le hp_mem.1.2 with rfl | hlt
        · exact Or.inl (Or.inr ⟨rfl, trivial⟩)
        · exact absurd ⟨hgt, hlt⟩ hnx
    · rcases eq_or_lt_of_le hp_mem.2.1 with rfl | hgt
      · exact Or.inr (Or.inl ⟨trivial, rfl⟩)
      · rcases eq_or_lt_of_le hp_mem.2.2 with rfl | hlt
        · exact Or.inr (Or.inr ⟨trivial, rfl⟩)
        · exact absurd ⟨hgt, hlt⟩ hny
  have hfst_zero : ∀ t : ℝ, μ.toMeasure ({t} ×ˢ Set.univ) = 0 := fun t ↦ by
    have hpre : ({t} : Set ℝ) ×ˢ (Set.univ : Set ℝ) = Prod.fst ⁻¹' {t} := by ext q; simp
    rw [hpre, ← Measure.map_apply measurable_fst (measurableSet_singleton t)]
    change μ.toMeasure.fst {t} = 0
    rw [μ.fst_toMeasure, measure_singleton]
  have hsnd_zero : ∀ t : ℝ, μ.toMeasure (Set.univ ×ˢ {t}) = 0 := fun t ↦ by
    have hpre : (Set.univ : Set ℝ) ×ˢ ({t} : Set ℝ) = Prod.snd ⁻¹' {t} := by ext q; simp
    rw [hpre, ← Measure.map_apply measurable_snd (measurableSet_singleton t)]
    change μ.toMeasure.snd {t} = 0
    rw [μ.snd_toMeasure, measure_singleton]
  refine measure_mono_null hsub ?_
  rw [measure_union_null_iff, measure_union_null_iff, measure_union_null_iff]
  exact ⟨⟨hfst_zero a, hfst_zero b⟩, ⟨hsnd_zero c, hsnd_zero d⟩⟩

private lemma abs_permuton_Icc_zero_sub_le (μ : ProbabilityTheory.Permuton)
    {x₁ y₁ x₂ y₂ : ℝ}
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hy₁ : y₁ ∈ Set.Icc (0 : ℝ) 1)
    (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) (hy₂ : y₂ ∈ Set.Icc (0 : ℝ) 1) :
    |μ.toMeasure.real (Set.Icc 0 x₁ ×ˢ Set.Icc 0 y₁) -
        μ.toMeasure.real (Set.Icc 0 x₂ ×ˢ Set.Icc 0 y₂)| ≤
      |x₁ - x₂| + |y₁ - y₂| := by
  have hx_step : ∀ (ν : ProbabilityTheory.Permuton) (u₁ u₂ v : ℝ),
      u₁ ∈ Set.Icc (0 : ℝ) 1 → u₂ ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
      |ν.toMeasure.real (Set.Icc 0 u₁ ×ˢ Set.Icc 0 v) -
        ν.toMeasure.real (Set.Icc 0 u₂ ×ˢ Set.Icc 0 v)| ≤ |u₁ - u₂| := by
    intro ν u₁ u₂ v hu₁ hu₂ hv
    have hle : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a ≤ b →
        0 ≤ ν.toMeasure.real (Set.Icc 0 b ×ˢ Set.Icc 0 v) -
          ν.toMeasure.real (Set.Icc 0 a ×ˢ Set.Icc 0 v) ∧
        ν.toMeasure.real (Set.Icc 0 b ×ˢ Set.Icc 0 v) -
          ν.toMeasure.real (Set.Icc 0 a ×ˢ Set.Icc 0 v) ≤ b - a := by
      intro a b ha hb hab
      have hsub1 : Set.Icc 0 a ×ˢ Set.Icc 0 v ⊆ Set.Icc 0 b ×ˢ Set.Icc 0 v :=
        Set.prod_mono (Set.Icc_subset_Icc_right hab) Subset.rfl
      have hcov : Set.Icc 0 b ×ˢ Set.Icc 0 v ⊆
          (Set.Icc 0 a ×ˢ Set.Icc 0 v) ∪ (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1) := by
        rintro ⟨s, t⟩ ⟨hs, ht⟩
        rcases le_total s a with hsa | has
        · exact Or.inl ⟨⟨hs.1, hsa⟩, ht⟩
        · exact Or.inr ⟨⟨has, hs.2⟩, ⟨ht.1, ht.2.trans hv.2⟩⟩
      have hm1 := measureReal_mono (μ := ν.toMeasure) hsub1
      have hm2 := (measureReal_mono (μ := ν.toMeasure) hcov).trans (measureReal_union_le _ _)
      rw [ν.isPermuton.measureReal_Icc_prod_Icc_fst ha.1 hab hb.2] at hm2
      exact ⟨sub_nonneg.mpr hm1, by linarith⟩
    rcases le_total u₁ u₂ with h12 | h21
    · obtain ⟨h0, hbd⟩ := hle u₁ u₂ hu₁ hu₂ h12
      rw [abs_sub_comm, abs_of_nonneg h0, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]
      exact hbd
    · obtain ⟨h0, hbd⟩ := hle u₂ u₁ hu₂ hu₁ h21
      rw [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.mpr h21)]
      exact hbd
  have hswap : ∀ u v : ℝ,
      μ.toMeasure.real (Set.Icc 0 u ×ˢ Set.Icc 0 v) =
        μ.swap.toMeasure.real (Set.Icc 0 v ×ˢ Set.Icc 0 u) := fun u v ↦ by
    rw [ProbabilityTheory.Permuton.toMeasure_swap, measureReal_def, measureReal_def,
      Measure.map_apply measurable_swap (measurableSet_Icc.prod measurableSet_Icc)]
    have hpre : Prod.swap ⁻¹' (Set.Icc 0 v ×ˢ Set.Icc 0 u) = Set.Icc 0 u ×ˢ Set.Icc 0 v := by
      ext ⟨s, t⟩; simp [and_comm]
    rw [hpre]
  calc |μ.toMeasure.real (Set.Icc 0 x₁ ×ˢ Set.Icc 0 y₁) -
          μ.toMeasure.real (Set.Icc 0 x₂ ×ˢ Set.Icc 0 y₂)|
      ≤ |μ.toMeasure.real (Set.Icc 0 x₁ ×ˢ Set.Icc 0 y₁) -
            μ.toMeasure.real (Set.Icc 0 x₂ ×ˢ Set.Icc 0 y₁)| +
          |μ.toMeasure.real (Set.Icc 0 x₂ ×ˢ Set.Icc 0 y₁) -
            μ.toMeasure.real (Set.Icc 0 x₂ ×ˢ Set.Icc 0 y₂)| := abs_sub_le _ _ _
    _ ≤ |x₁ - x₂| + |y₁ - y₂| := by
        refine add_le_add (hx_step μ x₁ x₂ y₁ hx₁ hx₂ hy₁) ?_
        rw [hswap x₂ y₁, hswap x₂ y₂]
        exact hx_step μ.swap y₁ y₂ x₂ hy₁ hy₂ hx₂

private lemma tendsto_rectDist_zero_of_tendsto_permuton {ι : Type*} {F : Filter ι}
    {μs : ι → ProbabilityTheory.Permuton} {μ : ProbabilityTheory.Permuton}
    (hlim : Tendsto μs F (𝓝 μ)) :
    Tendsto (fun k ↦ rectDist (μs k).toMeasure μ.toMeasure) F (𝓝 0) := by
  have hstar : Tendsto (fun k ↦ starDist (μs k).toMeasure μ.toMeasure) F (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM_gt⟩ := exists_nat_gt (16 / ε)
    have hM_pos : 0 < M := by
      have : (0 : ℝ) < 16 / ε := by positivity
      exact Nat.cast_pos.mp (this.trans hM_gt)
    have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hinv_lt : 1 / (M : ℝ) < ε / 16 := by
      rw [div_lt_div_iff₀ hM_rpos (by norm_num : (0 : ℝ) < 16)]
      have h1 : 16 < ε * (M : ℝ) := by
        have := (div_lt_iff₀ hε).mp hM_gt
        linarith
      linarith
    have hprob_lim : Tendsto (fun k ↦ (μs k).toProbMeasure) F (𝓝 μ.toProbMeasure) :=
      (ProbabilityTheory.Permuton.isClosedEmbedding_toProbMeasure.continuous.tendsto μ).comp hlim
    have hpt : ∀ p : Fin (M + 1) × Fin (M + 1),
        ∀ᶠ k in F,
          |(μs k).toMeasure.real
              (Set.Icc 0 ((p.1 : ℝ) / (M : ℝ)) ×ˢ Set.Icc 0 ((p.2 : ℝ) / (M : ℝ))) -
            μ.toMeasure.real
              (Set.Icc 0 ((p.1 : ℝ) / (M : ℝ)) ×ˢ Set.Icc 0 ((p.2 : ℝ) / (M : ℝ)))| < ε / 4 := by
      intro p
      let S := Set.Icc (0 : ℝ) ((p.1 : ℝ) / (M : ℝ)) ×ˢ Set.Icc (0 : ℝ) ((p.2 : ℝ) / (M : ℝ))
      have hnull : μ.toProbMeasure.toMeasure (frontier S) = 0 := by
        rw [ProbabilityTheory.Permuton.toMeasure_toProbMeasure]
        exact permuton_frontier_rect_null μ _ _ _ _
      have ht_ennreal : Tendsto (fun k ↦ (μs k).toMeasure S) F (𝓝 (μ.toMeasure S)) := by
        simpa only [ProbabilityTheory.Permuton.toMeasure_toProbMeasure] using
          ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hprob_lim hnull
      have ht_real : Tendsto (fun k ↦ (μs k).toMeasure.real S) F (𝓝 (μ.toMeasure.real S)) :=
        (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht_ennreal
      exact (Metric.tendsto_nhds.mp ht_real) (ε / 4) (by positivity)
    have hall : ∀ᶠ k in F, ∀ p : Fin (M + 1) × Fin (M + 1),
        |(μs k).toMeasure.real
            (Set.Icc 0 ((p.1 : ℝ) / (M : ℝ)) ×ˢ Set.Icc 0 ((p.2 : ℝ) / (M : ℝ))) -
          μ.toMeasure.real
            (Set.Icc 0 ((p.1 : ℝ) / (M : ℝ)) ×ˢ Set.Icc 0 ((p.2 : ℝ) / (M : ℝ)))| < ε / 4 :=
      eventually_all.mpr hpt
    filter_upwards [hall] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (starDist_nonneg _ _)]
    have hround : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∃ i : Fin (M + 1), ((i : ℝ) / (M : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ∧
          |t - (i : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := by
      intro t ht
      let idx : Fin (M + 1) := ⟨min M ⌊t * (M : ℝ)⌋₊, by omega⟩
      refine ⟨idx, ⟨by positivity, (div_le_one hM_rpos).mpr ?_⟩, ?_⟩
      · exact_mod_cast (min_le_left M ⌊t * (M : ℝ)⌋₊)
      · rcases lt_or_eq_of_le ht.2 with ht_lt | rfl
        · have hfl_lt : ⌊t * (M : ℝ)⌋₊ < M :=
            (Nat.floor_lt (mul_nonneg ht.1 hM_rpos.le)).mpr (by nlinarith)
          have hmin : (idx : ℕ) = ⌊t * (M : ℝ)⌋₊ := min_eq_right (by omega)
          change |t - ((idx : ℕ) : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ)
          rw [hmin]
          have h1 : (⌊t * (M : ℝ)⌋₊ : ℝ) / (M : ℝ) ≤ t :=
            (div_le_iff₀ hM_rpos).mpr (Nat.floor_le (mul_nonneg ht.1 hM_rpos.le))
          have h2 : t ≤ ((⌊t * (M : ℝ)⌋₊ : ℝ) + 1) / (M : ℝ) :=
            (le_div_iff₀ hM_rpos).mpr (Nat.lt_floor_add_one _).le
          have hsub : ((⌊t * (M : ℝ)⌋₊ : ℝ) + 1) / (M : ℝ) -
              (⌊t * (M : ℝ)⌋₊ : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
            field_simp [hM_rpos.ne']; ring
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        · have hfl : ⌊(1 : ℝ) * (M : ℝ)⌋₊ = M := by rw [one_mul]; exact Nat.floor_natCast M
          have hmin : (idx : ℕ) = M := by dsimp [idx]; rw [hfl, min_self]
          change |1 - ((idx : ℕ) : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ)
          rw [hmin, div_self hM_rpos.ne', sub_self, abs_zero]
          positivity
    have hsup_le : starDist (μs k).toMeasure μ.toMeasure ≤ 3 * ε / 4 := by
      rw [starDist_def]
      refine csSup_le ⟨0, 0, left_mem_Icc.mpr zero_le_one, 0, left_mem_Icc.mpr zero_le_one, ?_⟩ ?_
      · have h0 : ∀ ν : ProbabilityTheory.Permuton,
            ν.toMeasure.real (Set.Icc (0 : ℝ) 0 ×ˢ Set.Icc (0 : ℝ) 0) = 0 := fun ν ↦ by
          have hle := ν.isPermuton.measureReal_Icc_prod_Icc_fst le_rfl le_rfl zero_le_one
          have hm : ν.toMeasure.real (Set.Icc (0 : ℝ) 0 ×ˢ Set.Icc (0 : ℝ) 0) ≤
              ν.toMeasure.real (Set.Icc (0 : ℝ) 0 ×ˢ Set.Icc (0 : ℝ) 1) :=
            measureReal_mono (Set.prod_mono Subset.rfl (Set.Icc_subset_Icc_right zero_le_one))
          exact le_antisymm (hm.trans_eq (by linarith)) measureReal_nonneg
        rw [h0, h0, sub_self, abs_zero]
      · rintro _ ⟨x, hx, y, hy, rfl⟩
        obtain ⟨ix, hix01, hix_err⟩ := hround x hx
        obtain ⟨iy, hiy01, hiy_err⟩ := hround y hy
        have heq1 := abs_permuton_Icc_zero_sub_le (μs k) hx hy hix01 hiy01
        have heq2 := abs_permuton_Icc_zero_sub_le μ hix01 hiy01 hx hy
        rw [abs_sub_comm (ix / _ : ℝ), abs_sub_comm (iy / _ : ℝ)] at heq2
        have hgrid := hk (ix, iy)
        let A := (μs k).toMeasure.real (Set.Icc 0 x ×ˢ Set.Icc 0 y)
        let A' := (μs k).toMeasure.real
          (Set.Icc 0 ((ix : ℝ) / (M : ℝ)) ×ˢ Set.Icc 0 ((iy : ℝ) / (M : ℝ)))
        let B' := μ.toMeasure.real
          (Set.Icc 0 ((ix : ℝ) / (M : ℝ)) ×ˢ Set.Icc 0 ((iy : ℝ) / (M : ℝ)))
        let B := μ.toMeasure.real (Set.Icc 0 x ×ˢ Set.Icc 0 y)
        have htri : |A - B| ≤ |A - A'| + |A' - B'| + |B' - B| := by
          have h1 : A - B = (A - A') + ((A' - B') + (B' - B)) := by ring
          rw [h1]
          exact (abs_add_le _ _).trans (by linarith [abs_add_le (A' - B') (B' - B)])
        change |A - A'| ≤ _ at heq1
        change |B' - B| ≤ _ at heq2
        change |A' - B'| < ε / 4 at hgrid
        linarith
    linarith
  exact squeeze_zero (fun _ ↦ rectDist_nonneg _ _)
    (fun k ↦ rectDist_le_four_mul_starDist (μs k).toMeasure μ.toMeasure)
    (by simpa using hstar.const_mul 4)

/-- `rectDist` metrizes weak convergence on `ProbabilityTheory.Permuton`: a sequence `μs` converges
to `μ` in `Permuton` if and only if `rectDist (μs k).toMeasure μ.toMeasure → 0`. -/
theorem tendsto_permuton_iff_rectDist_tendsto_zero
    {μs : ℕ → ProbabilityTheory.Permuton} {μ : ProbabilityTheory.Permuton} :
    Tendsto μs atTop (𝓝 μ) ↔
      Tendsto (fun k ↦ rectDist (μs k).toMeasure μ.toMeasure) atTop (𝓝 0) := by
  refine ⟨tendsto_rectDist_zero_of_tendsto_permuton, fun hrect ↦ ?_⟩
  have _ : CompactSpace ProbabilityTheory.Permuton := ProbabilityTheory.Permuton.instCompactSpace
  have _ : FirstCountableTopology ProbabilityTheory.Permuton := by
    let _ : TopologicalSpace.PseudoMetrizableSpace ProbabilityTheory.Permuton :=
      ProbabilityTheory.Permuton.isClosedEmbedding_toProbMeasure.isInducing.pseudoMetrizableSpace
    infer_instance
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ν, -, ψ, hψ_mono, hψ_lim⟩ :=
    isCompact_univ.tendsto_subseq (x := fun m ↦ μs (ns m)) (fun _ ↦ Set.mem_univ _)
  have h1 : Tendsto (fun m ↦ rectDist (μs (ns (ψ m))).toMeasure ν.toMeasure) atTop (𝓝 0) :=
    tendsto_rectDist_zero_of_tendsto_permuton hψ_lim
  have h2 : Tendsto (fun m ↦ rectDist (μs (ns (ψ m))).toMeasure μ.toMeasure) atTop (𝓝 0) :=
    hrect.comp (hns.comp hψ_mono.tendsto_atTop)
  have hsum : Tendsto (fun m ↦
      rectDist μ.toMeasure (μs (ns (ψ m))).toMeasure +
        rectDist (μs (ns (ψ m))).toMeasure ν.toMeasure) atTop (𝓝 0) := by
    simpa [rectDist_comm μ.toMeasure] using h2.add h1
  have hle : rectDist μ.toMeasure ν.toMeasure ≤ 0 :=
    ge_of_tendsto hsum (Filter.Eventually.of_forall fun m ↦
      rectDist_triangle μ.toMeasure (μs (ns (ψ m))).toMeasure ν.toMeasure)
  have hzero : rectDist μ.toMeasure ν.toMeasure = 0 :=
    le_antisymm hle (rectDist_nonneg _ _)
  obtain rfl : μ = ν := (rectDist_eq_zero_iff μ ν).mp hzero
  exact ⟨ψ, hψ_lim⟩

/-- Along any sequence of lengths `ns k → ∞` (`1 ≤ ns k`), any choice of rescaled permutons
`ν k ∈ PermFamily (π k)` converges to `μ` in `Permuton` if and only if the standard empirical
permutons `empiricalPermuton (π k)` converge to `μ`. -/
theorem tendsto_permFamily_iff_empiricalPermuton
    {ns : ℕ → ℕ} (hns : ∀ k, 1 ≤ ns k) (hns_top : Tendsto ns atTop atTop)
    (π : ∀ k, Equiv.Perm (Fin (ns k))) (ν : ℕ → ProbabilityTheory.Permuton)
    (hν : ∀ k, ν k ∈ PermFamily (π k))
    (μ : ProbabilityTheory.Permuton) :
    Tendsto ν atTop (𝓝 μ) ↔
      Tendsto (fun k ↦ @ProbabilityTheory.empiricalPermuton (ns k)
        ⟨Nat.ne_zero_of_lt (hns k)⟩ (π k)) atTop (𝓝 μ) := by
  rw [tendsto_permuton_iff_rectDist_tendsto_zero, tendsto_permuton_iff_rectDist_tendsto_zero]
  have herr : Tendsto (fun k ↦ 4 / (ns k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hns_top)
  have hdiff : ∀ k,
      let _ : NeZero (ns k) := ⟨Nat.ne_zero_of_lt (hns k)⟩
      |rectDist (ν k).toMeasure μ.toMeasure -
        rectDist (ProbabilityTheory.empiricalPermuton (π k)).toMeasure μ.toMeasure| ≤
        4 / (ns k : ℝ) := fun k ↦ by
    let _ : NeZero (ns k) := ⟨Nat.ne_zero_of_lt (hns k)⟩
    have hbd := rectDist_mem_permFamily_empiricalPermuton_le (hν k)
    have h1 : rectDist (ν k).toMeasure μ.toMeasure -
        rectDist (ProbabilityTheory.empiricalPermuton (π k)).toMeasure μ.toMeasure ≤
        rectDist (ν k).toMeasure (ProbabilityTheory.empiricalPermuton (π k)).toMeasure := by
      linarith [rectDist_triangle (ν k).toMeasure
        (ProbabilityTheory.empiricalPermuton (π k)).toMeasure μ.toMeasure]
    have h2 : rectDist (ProbabilityTheory.empiricalPermuton (π k)).toMeasure μ.toMeasure -
        rectDist (ν k).toMeasure μ.toMeasure ≤
        rectDist (ν k).toMeasure (ProbabilityTheory.empiricalPermuton (π k)).toMeasure := by
      rw [rectDist_comm (ν k).toMeasure (ProbabilityTheory.empiricalPermuton (π k)).toMeasure]
      linarith [rectDist_triangle (ProbabilityTheory.empiricalPermuton (π k)).toMeasure
        (ν k).toMeasure μ.toMeasure]
    exact (abs_sub_le_iff.mpr ⟨h1, h2⟩).trans hbd
  constructor
  · intro h1
    have hsum := h1.add herr
    rw [add_zero] at hsum
    refine squeeze_zero (fun _ ↦ rectDist_nonneg _ _) (fun k ↦ ?_) hsum
    have hd := abs_sub_le_iff.mp (hdiff k)
    linarith [hd.2]
  · intro h2
    have hsum := h2.add herr
    rw [add_zero] at hsum
    refine squeeze_zero (fun _ ↦ rectDist_nonneg _ _) (fun k ↦ ?_) hsum
    have hd := abs_sub_le_iff.mp (hdiff k)
    linarith [hd.1]

/-! ### 3. Characterization of Monotone Permutons via `relaxedPermApproxError` -/

private lemma exists_perm_zero_strip_of_relaxedPermApproxError_eq_zero
    {n : ℕ} [NeZero n] {μ : ProbabilityTheory.Permuton}
    (h0 : relaxedPermApproxError n μ = 0) :
    ∃ π : Equiv.Perm (Fin n),
      rectDist μ.toMeasure (ProbabilityTheory.empiricalPermuton π).toMeasure ≤ 4 / (n : ℝ) ∧
      ∀ i : Fin n,
        μ.toMeasure (gridInterval n i ×ˢ Set.Icc (0 : ℝ) (((π i : ℕ) : ℝ) / (n : ℝ))) = 0 ∧
        μ.toMeasure (gridInterval n i ×ˢ Set.Icc ((((π i : ℕ) : ℝ) + 1) / (n : ℝ)) 1) = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hmem := Finset.min'_mem
    (Finset.univ.image fun π : Equiv.Perm (Fin n) ↦
      sInf ((fun ν : ProbabilityTheory.Permuton ↦ rectDist μ.toMeasure ν.toMeasure) ''
        PermFamily π))
    (Finset.univ_nonempty.image _)
  obtain ⟨π, -, hπ_min⟩ := Finset.mem_image.mp hmem
  rw [← relaxedPermApproxError_def, h0] at hπ_min
  have hne : (((fun ν : ProbabilityTheory.Permuton ↦ rectDist μ.toMeasure ν.toMeasure) ''
      PermFamily π)).Nonempty :=
    ⟨_, ProbabilityTheory.empiricalPermuton π, empiricalPermuton_mem_permFamily π, rfl⟩
  refine ⟨π, ?_, fun i ↦ ?_⟩
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hlt_eps : sInf ((fun ν : ProbabilityTheory.Permuton ↦
        rectDist μ.toMeasure ν.toMeasure) '' PermFamily π) < ε := hπ_min.trans_lt hε
    obtain ⟨_, ⟨ν, hν, rfl⟩, hν_lt⟩ := exists_lt_of_csInf_lt hne hlt_eps
    have h1 := rectDist_triangle μ.toMeasure ν.toMeasure
      (ProbabilityTheory.empiricalPermuton π).toMeasure
    have h2 := rectDist_mem_permFamily_empiricalPermuton_le hν
    linarith
  · let c₀ : ℝ := ((π i : ℕ) : ℝ) / (n : ℝ)
    let c₁ : ℝ := (((π i : ℕ) : ℝ) + 1) / (n : ℝ)
    let R₁ : Set (ℝ × ℝ) := gridInterval n i ×ˢ Set.Icc 0 c₀
    let R₂ : Set (ℝ × ℝ) := gridInterval n i ×ˢ Set.Icc c₁ 1
    have ha01 : ((i : ℝ) / (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast i.isLt.le)⟩
    have hb01 : (((i : ℝ) + 1) / (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt i.isLt)⟩
    have hc₀01 : c₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast (π i).isLt.le)⟩
    have hc₁01 : c₁ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt (π i).isLt)⟩
    have hab : (i : ℝ) / (n : ℝ) ≤ ((i : ℝ) + 1) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have hR₁_le : μ.toMeasure.real R₁ ≤ 0 := by
      rw [← hπ_min]
      refine le_csInf hne ?_
      rintro _ ⟨ν, hν, rfl⟩
      have hz := (permFamily_real_below_above_eq_zero hν i).1
      have hbd := abs_measureReal_rect_sub_le_rectDist μ.toMeasure ν.toMeasure
        ha01 hb01 ⟨le_rfl, zero_le_one⟩ hc₀01 hab hc₀01.1
      change |μ.toMeasure.real R₁ - ν.toMeasure.real R₁| ≤ _ at hbd
      rw [hz, sub_zero, abs_of_nonneg measureReal_nonneg] at hbd
      exact hbd
    have hR₂_le : μ.toMeasure.real R₂ ≤ 0 := by
      rw [← hπ_min]
      refine le_csInf hne ?_
      rintro _ ⟨ν, hν, rfl⟩
      have hz := (permFamily_real_below_above_eq_zero hν i).2
      have hbd := abs_measureReal_rect_sub_le_rectDist μ.toMeasure ν.toMeasure
        ha01 hb01 hc₁01 ⟨zero_le_one, le_rfl⟩ hab hc₁01.2
      change |μ.toMeasure.real R₂ - ν.toMeasure.real R₂| ≤ _ at hbd
      rw [hz, sub_zero, abs_of_nonneg measureReal_nonneg] at hbd
      exact hbd
    have hR₁_zero : μ.toMeasure.real R₁ = 0 := le_antisymm hR₁_le measureReal_nonneg
    have hR₂_zero : μ.toMeasure.real R₂ = 0 := le_antisymm hR₂_le measureReal_nonneg
    refine ⟨?_, ?_⟩
    · exact ((ENNReal.toReal_eq_zero_iff _).mp hR₁_zero).resolve_right (measure_ne_top _ _)
    · exact ((ENNReal.toReal_eq_zero_iff _).mp hR₂_zero).resolve_right (measure_ne_top _ _)

private lemma overlap_gridInterval_of_strip_null {μ : ProbabilityTheory.Permuton}
    {n m : ℕ} {i : Fin n} {q : Fin m} {a : Fin n} {c : Fin m}
    (hn_null :
      μ.toMeasure (gridInterval n i ×ˢ Set.Icc (0 : ℝ) ((a : ℝ) / (n : ℝ))) = 0 ∧
      μ.toMeasure (gridInterval n i ×ˢ Set.Icc (((a : ℝ) + 1) / (n : ℝ)) 1) = 0)
    (hm_null :
      μ.toMeasure (gridInterval m q ×ˢ Set.Icc (0 : ℝ) ((c : ℝ) / (m : ℝ))) = 0 ∧
      μ.toMeasure (gridInterval m q ×ˢ Set.Icc (((c : ℝ) + 1) / (m : ℝ)) 1) = 0)
    {u v : ℝ} (huv : u < v)
    (hsub_n : Set.Icc u v ⊆ gridInterval n i)
    (hsub_m : Set.Icc u v ⊆ gridInterval m q) :
    ∃ y : ℝ, y ∈ gridInterval n a ∧ y ∈ gridInterval m c := by
  by_contra hnone
  push Not at hnone
  let S : Set (ℝ × ℝ) := Set.Icc u v ×ˢ Set.Icc (0 : ℝ) 1
  have hcov : S ⊆
      ((gridInterval n i ×ˢ Set.Icc (0 : ℝ) ((a : ℝ) / (n : ℝ))) ∪
        (gridInterval n i ×ˢ Set.Icc (((a : ℝ) + 1) / (n : ℝ)) 1)) ∪
      ((gridInterval m q ×ˢ Set.Icc (0 : ℝ) ((c : ℝ) / (m : ℝ))) ∪
        (gridInterval m q ×ˢ Set.Icc (((c : ℝ) + 1) / (m : ℝ)) 1)) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hxi : x ∈ gridInterval n i := hsub_n hx
    have hxq : x ∈ gridInterval m q := hsub_m hx
    by_cases hya : y ∈ gridInterval n a
    · have hy_not_c : y ∉ gridInterval m c := hnone y hya
      rw [mem_gridInterval_iff, not_and_or, not_le, not_le] at hy_not_c
      rcases hy_not_c with hlt | hgt
      · exact Or.inr (Or.inl ⟨hxq, ⟨hy.1, hlt.le⟩⟩)
      · exact Or.inr (Or.inr ⟨hxq, ⟨hgt.le, hy.2⟩⟩)
    · rw [mem_gridInterval_iff, not_and_or, not_le, not_le] at hya
      rcases hya with hlt | hgt
      · exact Or.inl (Or.inl ⟨hxi, ⟨hy.1, hlt.le⟩⟩)
      · exact Or.inl (Or.inr ⟨hxi, ⟨hgt.le, hy.2⟩⟩)
  have hS_null : μ.toMeasure S = 0 := by
    refine measure_mono_null hcov ?_
    rw [measure_union_null_iff, measure_union_null_iff, measure_union_null_iff]
    exact ⟨hn_null, hm_null⟩
  have huv_01 : Set.Icc u v ⊆ Set.Icc (0 : ℝ) 1 :=
    hsub_n.trans (gridInterval_subset_Icc_zero_one n i)
  have hu0 : 0 ≤ u := (huv_01 ⟨le_rfl, huv.le⟩).1
  have hv1 : v ≤ 1 := (huv_01 ⟨huv.le, le_rfl⟩).2
  have hS_pos : μ.toMeasure.real S = v - u :=
    μ.isPermuton.measureReal_Icc_prod_Icc_fst hu0 huv.le hv1
  rw [measureReal_def, hS_null, ENNReal.toReal_zero] at hS_pos
  linarith

private lemma perm_eq_refl_or_revPerm_of_adj_step {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n))
    (hadj : ∀ (i : ℕ) (hi : i + 1 < n),
      (σ ⟨i + 1, hi⟩).1 = (σ ⟨i, Nat.lt_of_succ_lt hi⟩).1 + 1 ∨
        (σ ⟨i, Nat.lt_of_succ_lt hi⟩).1 = (σ ⟨i + 1, hi⟩).1 + 1) :
    σ = Equiv.refl (Fin n) ∨ σ = Fin.revPerm := by
  have h01 : 0 + 1 < n := by omega
  rcases hadj 0 h01 with hinc0 | hdec0
  · left
    have hformula : ∀ (k : ℕ) (hk : k < n),
        (σ ⟨k, hk⟩).1 = (σ ⟨0, by omega⟩).1 + k := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        rcases k with _ | _ | k'
        · simp
        · simpa using hinc0
        · have hk0 := ih k' (by omega) (by omega)
          have hk1 := ih (k' + 1) (by omega) (by omega)
          rcases hadj (k' + 1) hk with hup | hdn
          · omega
          · exfalso
            have heq_val : (σ ⟨k' + 1 + 1, hk⟩).1 = (σ ⟨k', by omega⟩).1 := by omega
            have heq_fin : (⟨k' + 1 + 1, hk⟩ : Fin n) = ⟨k', by omega⟩ :=
              σ.injective (Fin.ext heq_val)
            have : k' + 1 + 1 = k' := congrArg Fin.val heq_fin
            omega
    have hlast := hformula (n - 1) (by omega)
    have hlt_last : (σ ⟨n - 1, by omega⟩).1 < n := (σ ⟨n - 1, by omega⟩).2
    have hzero : (σ ⟨0, by omega⟩).1 = 0 := by omega
    ext x
    have hx := hformula x.1 x.2
    simp [hx, hzero]
  · right
    have hformula : ∀ (k : ℕ) (hk : k < n),
        (σ ⟨0, by omega⟩).1 = (σ ⟨k, hk⟩).1 + k := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        rcases k with _ | _ | k'
        · simp
        · simpa using hdec0
        · have hk0 := ih k' (by omega) (by omega)
          have hk1 := ih (k' + 1) (by omega) (by omega)
          rcases hadj (k' + 1) hk with hup | hdn
          · exfalso
            have heq_val : (σ ⟨k' + 1 + 1, hk⟩).1 = (σ ⟨k', by omega⟩).1 := by omega
            have heq_fin : (⟨k' + 1 + 1, hk⟩ : Fin n) = ⟨k', by omega⟩ :=
              σ.injective (Fin.ext heq_val)
            have : k' + 1 + 1 = k' := congrArg Fin.val heq_fin
            omega
          · omega
    have hlast := hformula (n - 1) (by omega)
    have hlt0 : (σ ⟨0, by omega⟩).1 < n := (σ ⟨0, by omega⟩).2
    have htop : (σ ⟨0, by omega⟩).1 = n - 1 := by omega
    ext x
    have hx : n - 1 = (σ x).1 + x.1 := by simpa [htop] using hformula x.1 x.2
    have hrev : (Fin.revPerm x).1 = n - (x.1 + 1) := Fin.val_rev x
    rw [hrev]
    have hx_lt : x.1 < n := x.2
    omega

/-- **Section 1.2 monotone vanishing characterization**: the relaxed approximation error
`relaxedPermApproxError n μ` ($D_n'(\mu)$) vanishes for every $n \ge 1$ if and only if $\mu$ is
one of the two monotone permutons `Permuton.id` or `Permuton.antiId`. -/
theorem forall_relaxedPermApproxError_eq_zero_iff (μ : ProbabilityTheory.Permuton) :
    (∀ (n : ℕ) [NeZero n], relaxedPermApproxError n μ = 0) ↔
      μ = ProbabilityTheory.Permuton.id ∨ μ = ProbabilityTheory.Permuton.antiId := by
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · have h_eight : ∀ n : ℕ, 2 ≤ n →
        rectDist μ.toMeasure ProbabilityTheory.Permuton.id.toMeasure ≤ 8 / (n : ℝ) ∨
          rectDist μ.toMeasure ProbabilityTheory.Permuton.antiId.toMeasure ≤ 8 / (n : ℝ) := by
      intro n hn
      let _ : NeZero n := ⟨by omega⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      let m := 2 * n + 1
      let _ : NeZero m := ⟨by omega⟩
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      obtain ⟨π_n, hdist_n, hnull_n⟩ :=
        exists_perm_zero_strip_of_relaxedPermApproxError_eq_zero (h0 n)
      obtain ⟨π_m, _, hnull_m⟩ :=
        exists_perm_zero_strip_of_relaxedPermApproxError_eq_zero (h0 m)
      have hadj : ∀ (i : ℕ) (hi : i + 1 < n),
          (π_n ⟨i + 1, hi⟩).1 = (π_n ⟨i, Nat.lt_of_succ_lt hi⟩).1 + 1 ∨
            (π_n ⟨i, Nat.lt_of_succ_lt hi⟩).1 = (π_n ⟨i + 1, hi⟩).1 + 1 := by
        intro i hi
        let i₀ : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
        let i₁ : Fin n := ⟨i + 1, hi⟩
        let q : Fin m := ⟨2 * i + 2, by omega⟩
        have hm_eq : (m : ℝ) = 2 * (n : ℝ) + 1 := by dsimp [m]; push_cast; ring
        have hq_eq : (q : ℝ) = 2 * (i : ℝ) + 2 := by dsimp [q]; push_cast; ring
        have hi_lt : (i : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hi
        have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        have hi1_cast : (i₁ : ℝ) = (i : ℝ) + 1 := by dsimp [i₁]; push_cast; ring
        have h_i_le_q : (i₀ : ℝ) / (n : ℝ) ≤ (q : ℝ) / (m : ℝ) := by
          rw [div_le_div_iff₀ hn_pos hm_pos, hq_eq, hm_eq]
          change (i : ℝ) * (2 * (n : ℝ) + 1) ≤ (2 * (i : ℝ) + 2) * (n : ℝ)
          nlinarith
        have h_q_lt_i1 : (q : ℝ) / (m : ℝ) < ((i₀ : ℝ) + 1) / (n : ℝ) := by
          rw [div_lt_div_iff₀ hm_pos hn_pos, hq_eq, hm_eq]
          change (2 * (i : ℝ) + 2) * (n : ℝ) < ((i : ℝ) + 1) * (2 * (n : ℝ) + 1)
          nlinarith
        have h_i1_lt_q1 : ((i₀ : ℝ) + 1) / (n : ℝ) < ((q : ℝ) + 1) / (m : ℝ) := by
          rw [div_lt_div_iff₀ hn_pos hm_pos, hq_eq, hm_eq]
          change ((i : ℝ) + 1) * (2 * (n : ℝ) + 1) < (2 * (i : ℝ) + 2 + 1) * (n : ℝ)
          nlinarith
        have h_q1_le_i2 : ((q : ℝ) + 1) / (m : ℝ) ≤ ((i₁ : ℝ) + 1) / (n : ℝ) := by
          rw [div_le_div_iff₀ hm_pos hn_pos, hq_eq, hm_eq, hi1_cast]
          nlinarith
        have hi1_eq : (i₁ : ℝ) / (n : ℝ) = ((i₀ : ℝ) + 1) / (n : ℝ) := by
          dsimp [i₀]; rw [hi1_cast]
        obtain ⟨y₁, hy₁_n, hy₁_m⟩ := overlap_gridInterval_of_strip_null
          (hnull_n i₀) (hnull_m q) h_q_lt_i1
          (Set.Icc_subset_Icc h_i_le_q le_rfl)
          (Set.Icc_subset_Icc le_rfl h_i1_lt_q1.le)
        have h_i1_lt_q1' : (i₁ : ℝ) / (n : ℝ) < ((q : ℝ) + 1) / (m : ℝ) := by
          rwa [hi1_eq]
        obtain ⟨y₂, hy₂_n, hy₂_m⟩ := overlap_gridInterval_of_strip_null
          (hnull_n i₁) (hnull_m q) h_i1_lt_q1'
          (Set.Icc_subset_Icc le_rfl h_q1_le_i2)
          (Set.Icc_subset_Icc (by rw [hi1_eq]; exact h_q_lt_i1.le) le_rfl)
        rw [mem_gridInterval_iff] at hy₁_n hy₁_m hy₂_n hy₂_m
        have hsub_m : (((π_m q : ℕ) : ℝ) + 1) / (m : ℝ) - ((π_m q : ℕ) : ℝ) / (m : ℝ) =
            1 / (m : ℝ) := by field_simp [hm_pos.ne']; ring
        have hy_diff : |y₂ - y₁| ≤ 1 / (m : ℝ) :=
          abs_le.mpr ⟨by linarith [hy₂_m.1, hy₁_m.2], by linarith [hy₂_m.2, hy₁_m.1]⟩
        have hinv_lt : 1 / (m : ℝ) < 1 / (n : ℝ) :=
          div_lt_div_of_pos_left zero_lt_one hn_pos (by linarith [hm_eq])
        have hne_ab : (π_n i₀).1 ≠ (π_n i₁).1 := fun h ↦ by
          have : i₀ = i₁ := π_n.injective (Fin.ext h)
          have : i = i + 1 := congrArg Fin.val this
          omega
        have hnot_a2 : ¬ ((π_n i₀).1 + 2 ≤ (π_n i₁).1) := fun hge ↦ by
          have hstep : (((π_n i₀ : ℕ) : ℝ) + 1) / (n : ℝ) + 1 / (n : ℝ) ≤
              ((π_n i₁ : ℕ) : ℝ) / (n : ℝ) := by
            have hcast : ((π_n i₀ : ℕ) + 2 : ℝ) ≤ ((π_n i₁ : ℕ) : ℝ) := by exact_mod_cast hge
            have hsum : (((π_n i₀ : ℕ) : ℝ) + 1) / (n : ℝ) + 1 / (n : ℝ) =
                (((π_n i₀ : ℕ) : ℝ) + 2) / (n : ℝ) := by field_simp [hn_pos.ne']; ring
            rw [hsum]
            exact div_le_div_of_nonneg_right hcast hn_pos.le
          have h1n_le : 1 / (n : ℝ) ≤ y₂ - y₁ := by linarith [hy₁_n.2, hy₂_n.1]
          have hle_abs : y₂ - y₁ ≤ |y₂ - y₁| := le_abs_self _
          linarith
        have hnot_b2 : ¬ ((π_n i₁).1 + 2 ≤ (π_n i₀).1) := fun hge ↦ by
          have hstep : (((π_n i₁ : ℕ) : ℝ) + 1) / (n : ℝ) + 1 / (n : ℝ) ≤
              ((π_n i₀ : ℕ) : ℝ) / (n : ℝ) := by
            have hcast : ((π_n i₁ : ℕ) + 2 : ℝ) ≤ ((π_n i₀ : ℕ) : ℝ) := by exact_mod_cast hge
            have hsum : (((π_n i₁ : ℕ) : ℝ) + 1) / (n : ℝ) + 1 / (n : ℝ) =
                (((π_n i₁ : ℕ) : ℝ) + 2) / (n : ℝ) := by field_simp [hn_pos.ne']; ring
            rw [hsum]
            exact div_le_div_of_nonneg_right hcast hn_pos.le
          have h1n_le : 1 / (n : ℝ) ≤ y₁ - y₂ := by linarith [hy₂_n.2, hy₁_n.1]
          have hle_abs : y₁ - y₂ ≤ |y₂ - y₁| := by rw [abs_sub_comm]; exact le_abs_self _
          linarith
        change (π_n i₁).1 = (π_n i₀).1 + 1 ∨ (π_n i₀).1 = (π_n i₁).1 + 1
        omega
      have h44 : (4 : ℝ) / (n : ℝ) + 4 / (n : ℝ) = 8 / (n : ℝ) := by ring
      rcases perm_eq_refl_or_revPerm_of_adj_step hn π_n hadj with rfl | rfl
      · left
        have hid_emp := rectDist_mem_permFamily_empiricalPermuton_le (id_mem_permFamily_refl n)
        rw [rectDist_comm] at hid_emp
        have htri := rectDist_triangle μ.toMeasure
          (ProbabilityTheory.empiricalPermuton (Equiv.refl (Fin n))).toMeasure
          ProbabilityTheory.Permuton.id.toMeasure
        linarith
      · right
        have hanti_emp :=
          rectDist_mem_permFamily_empiricalPermuton_le (antiId_mem_permFamily_revPerm n)
        rw [rectDist_comm] at hanti_emp
        have htri := rectDist_triangle μ.toMeasure
          (ProbabilityTheory.empiricalPermuton (Fin.revPerm : Equiv.Perm (Fin n))).toMeasure
          ProbabilityTheory.Permuton.antiId.toMeasure
        linarith
    by_contra hnot
    rw [not_or] at hnot
    have hd1_pos : 0 < rectDist μ.toMeasure ProbabilityTheory.Permuton.id.toMeasure :=
      lt_of_le_of_ne (rectDist_nonneg _ _)
        (fun h ↦ hnot.1 ((rectDist_eq_zero_iff _ _).mp h.symm))
    have hd2_pos : 0 < rectDist μ.toMeasure ProbabilityTheory.Permuton.antiId.toMeasure :=
      lt_of_le_of_ne (rectDist_nonneg _ _)
        (fun h ↦ hnot.2 ((rectDist_eq_zero_iff _ _).mp h.symm))
    let δ := min (rectDist μ.toMeasure ProbabilityTheory.Permuton.id.toMeasure)
      (rectDist μ.toMeasure ProbabilityTheory.Permuton.antiId.toMeasure)
    have hδ_pos : 0 < δ := lt_min hd1_pos hd2_pos
    obtain ⟨M, hM⟩ := exists_nat_gt (8 / δ)
    let N := max M 2
    have hN_ge2 : 2 ≤ N := le_max_right M 2
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have h8_lt : 8 / (N : ℝ) < δ := by
      have hgt : 8 / δ < (N : ℝ) := hM.trans_le (by exact_mod_cast le_max_left M 2)
      exact (div_lt_iff₀ hN_pos).mpr (by have := (div_lt_iff₀ hδ_pos).mp hgt; linarith)
    rcases h_eight N hN_ge2 with h1 | h2
    · exact (h1.trans_lt (h8_lt.trans_le (min_le_left _ _))).not_ge le_rfl
    · exact (h2.trans_lt (h8_lt.trans_le (min_le_right _ _))).not_ge le_rfl
  · rintro (rfl | rfl) <;> intro n _ <;> simp

end Papers.arxiv_2605_02298
