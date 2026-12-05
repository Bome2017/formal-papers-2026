module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Maga, "On the approximation of
   permutons", arXiv:2605.02298 (v1), https://arxiv.org/abs/2605.02298. Original paper copyright
   (c) 2026 Balázs Maga, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.Defs
public import PaperLib.Probability.Permuton.Basic
public import PaperLib.Probability.Permuton.Empirical

public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Topology.Compactness.Compact
import Papers.arxiv_2605_02298.PatternMoments
import TauCeti.MeasureTheory.Measure.Real

/-!
# Equivalence Between Weak Convergence and Pattern-Density Convergence

This module establishes the Portmanteau grid discretization and compactness equivalence between weak
convergence in `ProbabilityTheory.Permuton` and pointwise convergence of all sampled
pattern-permutation laws `((μ.sampledPermLaw k hk).real {σ})` (Section 1 of Balázs Maga,
*"On the approximation of permutons"*, `arXiv:2605.02298v1`), proved completely under standard
Lean axioms:

1. **Open grid-cell discretization**:
   - `gridOpenCell M i j` defines the open `(1 / M) × (1 / M)` grid cell in `(0, 1)^2`.
   - `gridOpenCell_frontier_null` shows `μ.toMeasure (frontier (gridOpenCell M i j)) = 0` for
     every permuton `μ`, enabling Portmanteau convergence of cell masses.
   - `inducedPatternPerm_eq_gridCellPattern` proves that any `k`-sample landing in distinct-row
     and distinct-column open grid cells has deterministic pattern `gridCellPattern hk a b hb`.
2. **Weak-to-pattern and pattern-to-weak equivalence**:
   - `tendsto_sampledPermLaw_of_tendsto_permuton` bounds pair-collision mass uniformly by
     `2 * k ^ 2 / M` to transfer weak convergence to pattern-law convergence along arbitrary
     filters.
   - `tendsto_permuton_iff_forall_sampledPermLaw_tendsto` combines compactness of `Permuton` with
     `eq_of_forall_sampledPermLaw_eq` via ultrafilters to establish the converse implication.

## Main declarations

* `Papers.«arxiv-2605.02298».gridOpenCell`, `Papers.«arxiv-2605.02298».gridOpenCell_def`,
  `Papers.«arxiv-2605.02298».measurableSet_gridOpenCell`,
  `Papers.«arxiv-2605.02298».gridOpenCell_frontier_null`,
  `Papers.«arxiv-2605.02298».gridOpenCell_disjoint`.
* `Papers.«arxiv-2605.02298».gridCellPattern`, `Papers.«arxiv-2605.02298».gridCellPattern_def`,
  `Papers.«arxiv-2605.02298».inducedPatternPerm_eq_gridCellPattern`.
* `Papers.«arxiv-2605.02298».tendsto_sampledPermLaw_of_tendsto_permuton`,
  `Papers.«arxiv-2605.02298».tendsto_permuton_iff_forall_sampledPermLaw_tendsto`.

## Source correspondence

* Section 1 (Hoppen et al. 2013 equivalence of weak convergence and pattern-density convergence):
  `tendsto_sampledPermLaw_of_tendsto_permuton`,
  `tendsto_permuton_iff_forall_sampledPermLaw_tendsto`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2605_02298

/-! ### 1. Open Grid Cells and Deterministic Cell-Induced Patterns -/

/-- Open `(1 / M) × (1 / M)` grid cell `(i / M, (i + 1) / M) × (j / M, (j + 1) / M)` in
`(0, 1)^2`. -/
def gridOpenCell (M : ℕ) (i j : Fin M) : Set (ℝ × ℝ) :=
  Set.Ioo ((i : ℝ) / (M : ℝ)) (((i : ℝ) + 1) / (M : ℝ)) ×ˢ
    Set.Ioo ((j : ℝ) / (M : ℝ)) (((j : ℝ) + 1) / (M : ℝ))

/-- Definitional unfolding of `gridOpenCell`. -/
theorem gridOpenCell_def (M : ℕ) (i j : Fin M) :
    gridOpenCell M i j =
      Set.Ioo ((i : ℝ) / (M : ℝ)) (((i : ℝ) + 1) / (M : ℝ)) ×ˢ
        Set.Ioo ((j : ℝ) / (M : ℝ)) (((j : ℝ) + 1) / (M : ℝ)) := by rfl

/-- Every open grid cell `gridOpenCell M i j` is Borel measurable. -/
theorem measurableSet_gridOpenCell (M : ℕ) (i j : Fin M) :
    MeasurableSet (gridOpenCell M i j) := by
  rw [gridOpenCell_def]
  exact measurableSet_Ioo.prod measurableSet_Ioo

/-- Every permuton `μ` assigns measure `0` to the topological frontier of `gridOpenCell M i j`. -/
theorem gridOpenCell_frontier_null (μ : Permuton) (M : ℕ) (i j : Fin M) :
    μ.toMeasure (frontier (gridOpenCell M i j)) = 0 := by
  let a : ℝ := (i : ℝ) / (M : ℝ)
  let b : ℝ := ((i : ℝ) + 1) / (M : ℝ)
  let c : ℝ := (j : ℝ) / (M : ℝ)
  let d : ℝ := ((j : ℝ) + 1) / (M : ℝ)
  have hsub : frontier (gridOpenCell M i j) ⊆
      ({p : ℝ × ℝ | p.1 = a} ∪ {p : ℝ × ℝ | p.1 = b}) ∪
        ({p : ℝ × ℝ | p.2 = c} ∪ {p : ℝ × ℝ | p.2 = d}) := by
    intro p hp
    have hcl : p ∈ closure (gridOpenCell M i j) := hp.1
    have hnint : p ∉ interior (gridOpenCell M i j) := hp.2
    have hcl_sub : closure (gridOpenCell M i j) ⊆ Set.Icc a b ×ˢ Set.Icc c d := by
      rw [gridOpenCell_def]
      exact closure_minimal (Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self)
        (isClosed_Icc.prod isClosed_Icc)
    have hp_cc := hcl_sub hcl
    have hint_eq : interior (gridOpenCell M i j) = gridOpenCell M i j := by
      rw [gridOpenCell_def]
      exact (isOpen_Ioo.prod isOpen_Ioo).interior_eq
    rw [hint_eq, gridOpenCell_def] at hnint
    change ¬ (p.1 ∈ Set.Ioo a b ∧ p.2 ∈ Set.Ioo c d) at hnint
    rw [not_and_or] at hnint
    rcases hnint with hx | hy
    · rcases eq_or_lt_of_le hp_cc.1.1 with ha | ha
      · exact Or.inl (Or.inl ha.symm)
      · rcases eq_or_lt_of_le hp_cc.1.2 with hb | hb
        · exact Or.inl (Or.inr hb)
        · exact absurd ⟨ha, hb⟩ hx
    · rcases eq_or_lt_of_le hp_cc.2.1 with hc | hc
      · exact Or.inr (Or.inl hc.symm)
      · rcases eq_or_lt_of_le hp_cc.2.2 with hd | hd
        · exact Or.inr (Or.inr hd)
        · exact absurd ⟨hc, hd⟩ hy
  have hfst_null (x : ℝ) : μ.toMeasure {p : ℝ × ℝ | p.1 = x} = 0 := by
    have hpre : {p : ℝ × ℝ | p.1 = x} = Prod.fst ⁻¹' {x} := rfl
    rw [hpre, ← Measure.map_apply measurable_fst (MeasurableSet.singleton x), ← Measure.fst,
      μ.fst_toMeasure]
    exact measure_singleton x
  have hsnd_null (y : ℝ) : μ.toMeasure {p : ℝ × ℝ | p.2 = y} = 0 := by
    have hpre : {p : ℝ × ℝ | p.2 = y} = Prod.snd ⁻¹' {y} := rfl
    rw [hpre, ← Measure.map_apply measurable_snd (MeasurableSet.singleton y), ← Measure.snd,
      μ.snd_toMeasure]
    exact measure_singleton y
  refine measure_mono_null hsub ?_
  rw [measure_union_null_iff, measure_union_null_iff, measure_union_null_iff]
  exact ⟨⟨hfst_null a, hfst_null b⟩, ⟨hsnd_null c, hsnd_null d⟩⟩

/-- Distinct index pairs `(i₁, j₁) ≠ (i₂, j₂)` yield disjoint open grid cells. -/
theorem gridOpenCell_disjoint {M : ℕ} {i₁ j₁ i₂ j₂ : Fin M}
    (h : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint (gridOpenCell M i₁ j₁) (gridOpenCell M i₂ j₂) := by
  refine Set.disjoint_left.mpr fun p h1 h2 ↦ h ?_
  rw [gridOpenCell_def] at h1 h2
  have hdisj_Ioo : ∀ {u v : Fin M} {t : ℝ},
      t ∈ Set.Ioo ((u : ℝ) / (M : ℝ)) (((u : ℝ) + 1) / (M : ℝ)) →
      t ∈ Set.Ioo ((v : ℝ) / (M : ℝ)) (((v : ℝ) + 1) / (M : ℝ)) → u = v := by
    intro u v t hu hv
    rcases lt_trichotomy u v with huv | rfl | hvu
    · have hle : ((u : ℝ) + 1) / (M : ℝ) ≤ (v : ℝ) / (M : ℝ) := by
        have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) u.isLt)
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt huv) hM_pos.le
      linarith [hu.2, hv.1]
    · rfl
    · have hle : ((v : ℝ) + 1) / (M : ℝ) ≤ (u : ℝ) / (M : ℝ) := by
        have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) u.isLt)
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hvu) hM_pos.le
      linarith [hv.2, hu.1]
  exact Prod.ext (hdisj_Ioo h1.1 h2.1) (hdisj_Ioo h1.2 h2.2)

private lemma ae_mem_iUnion_gridOpenCell (ν : Permuton) {M : ℕ} (hM : 1 ≤ M) :
    ∀ᵐ p ∂ν.toMeasure, ∃ i j : Fin M, p ∈ gridOpenCell M i j := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hae_bad_x : ∀ᵐ p ∂ν.toMeasure, ∀ r : Fin (M + 1), p.1 ≠ (r : ℝ) / (M : ℝ) := by
    rw [ae_all_iff]; intro r
    rw [ae_iff]
    have hpre : {a : ℝ × ℝ | ¬a.1 ≠ (r : ℝ) / (M : ℝ)} =
        Prod.fst ⁻¹' {(r : ℝ) / (M : ℝ)} := by
      ext a; simp
    rw [hpre, ← Measure.map_apply measurable_fst (MeasurableSet.singleton _), ← Measure.fst,
      ν.fst_toMeasure]
    exact measure_singleton _
  have hae_bad_y : ∀ᵐ p ∂ν.toMeasure, ∀ s : Fin (M + 1), p.2 ≠ (s : ℝ) / (M : ℝ) := by
    rw [ae_all_iff]; intro s
    rw [ae_iff]
    have hpre : {a : ℝ × ℝ | ¬a.2 ≠ (s : ℝ) / (M : ℝ)} =
        Prod.snd ⁻¹' {(s : ℝ) / (M : ℝ)} := by
      ext a; simp
    rw [hpre, ← Measure.map_apply measurable_snd (MeasurableSet.singleton _), ← Measure.snd,
      ν.snd_toMeasure]
    exact measure_singleton _
  have h1d : ∀ (t : ℝ), t ∈ Set.Ioo (0 : ℝ) 1 →
      (∀ r : Fin (M + 1), t ≠ (r : ℝ) / (M : ℝ)) →
      ∃ i : Fin M, t ∈ Set.Ioo ((i : ℝ) / (M : ℝ)) (((i : ℝ) + 1) / (M : ℝ)) := by
    intro t ht hne
    have hlt_M : t * (M : ℝ) < (M : ℝ) := by nlinarith [ht.2, hM_pos]
    have hfl_lt : ⌊t * (M : ℝ)⌋₊ < M :=
      (Nat.floor_lt (mul_nonneg ht.1.le hM_pos.le)).mpr hlt_M
    refine ⟨⟨⌊t * (M : ℝ)⌋₊, hfl_lt⟩, ?_, ?_⟩
    · have hle : ((⌊t * (M : ℝ)⌋₊ : ℕ) : ℝ) / (M : ℝ) ≤ t :=
        (div_le_iff₀ hM_pos).mpr (Nat.floor_le (mul_nonneg ht.1.le hM_pos.le))
      exact lt_of_le_of_ne hle ((hne ⟨⌊t * (M : ℝ)⌋₊, by omega⟩).symm)
    · exact (lt_div_iff₀ hM_pos).mpr (Nat.lt_floor_add_one _)
  filter_upwards [ν.ae_mem_Ioo, hae_bad_x, hae_bad_y] with p hp hbx hby
  obtain ⟨i, hi⟩ := h1d p.1 hp.1 hbx
  obtain ⟨j, hj⟩ := h1d p.2 hp.2 hby
  refine ⟨i, j, ?_⟩
  rw [gridOpenCell_def]
  exact ⟨hi, hj⟩

/-- Pattern permutation induced by injective column and row cell assignments `a, b : Fin k → Fin M`
on an `M × M` grid. -/
def gridCellPattern {k M : ℕ} (hk : 0 < k) (a b : Fin k → Fin M)
    (hb : Function.Injective b) : PatternPerm :=
  let τ : Equiv.Perm (Fin k) := Tuple.sort fun r ↦ (a r : ℕ)
  PatternPerm.ofTuple hk (fun r ↦ (b (τ r) : ℕ))
    (Fin.val_injective.comp (hb.comp τ.injective))

/-- Definitional unfolding of `gridCellPattern`. -/
theorem gridCellPattern_def {k M : ℕ} (hk : 0 < k) (a b : Fin k → Fin M)
    (hb : Function.Injective b) :
    gridCellPattern hk a b hb =
      let τ : Equiv.Perm (Fin k) := Tuple.sort fun r ↦ (a r : ℕ)
      PatternPerm.ofTuple hk (fun r ↦ (b (τ r) : ℕ))
        (Fin.val_injective.comp (hb.comp τ.injective)) := by rfl

/-- When `k` points `z : Fin k → ℝ × ℝ` lie in distinct-column and distinct-row open grid cells
`gridOpenCell M (a r) (b r)`, their induced pattern equals `gridCellPattern hk a b hb`. -/
theorem inducedPatternPerm_eq_gridCellPattern {k M : ℕ} (hk : 0 < k)
    {a b : Fin k → Fin M} (ha : Function.Injective a) (hb : Function.Injective b)
    {z : Fin k → ℝ × ℝ} (hz : ∀ r : Fin k, z r ∈ gridOpenCell M (a r) (b r)) :
    inducedPatternPerm hk z = gridCellPattern hk a b hb := by
  have hz' : ∀ r : Fin k, z r ∈ Set.Ioo ((a r : ℝ) / (M : ℝ)) (((a r : ℝ) + 1) / (M : ℝ)) ×ˢ
      Set.Ioo ((b r : ℝ) / (M : ℝ)) (((b r : ℝ) + 1) / (M : ℝ)) := fun r ↦ by
    simpa only [gridOpenCell_def] using hz r
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    let r : Fin k := ⟨0, hk⟩
    exact Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (a r).isLt)
  have hx_lt (r s : Fin k) : (z r).1 < (z s).1 ↔ a r < a s := by
    constructor
    · intro hlt
      by_contra hle
      rw [not_lt] at hle
      rcases eq_or_lt_of_le hle with heq | hgt
      · have hrs : r = s := ha heq.symm
        subst hrs
        exact lt_irrefl _ hlt
      · have hsep : ((a s : ℝ) + 1) / (M : ℝ) ≤ (a r : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hM_pos.le
        linarith [(hz' r).1.1, (hz' s).1.2]
    · intro hlt
      have hsep : ((a r : ℝ) + 1) / (M : ℝ) ≤ (a s : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hM_pos.le
      linarith [(hz' r).1.2, (hz' s).1.1]
  have hy_lt (r s : Fin k) : (z r).2 < (z s).2 ↔ b r < b s := by
    constructor
    · intro hlt
      by_contra hle
      rw [not_lt] at hle
      rcases eq_or_lt_of_le hle with heq | hgt
      · have hrs : r = s := hb heq.symm
        subst hrs
        exact lt_irrefl _ hlt
      · have hsep : ((b s : ℝ) + 1) / (M : ℝ) ≤ (b r : ℝ) / (M : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hM_pos.le
        linarith [(hz' r).2.1, (hz' s).2.2]
    · intro hlt
      have hsep : ((b r : ℝ) + 1) / (M : ℝ) ≤ (b s : ℝ) / (M : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hM_pos.le
      linarith [(hz' r).2.2, (hz' s).2.1]
  have hzD : IsDistinctCoords z := by
    rw [isDistinctCoords_def]
    refine ⟨fun r s hrs ↦ by_contra fun hne ↦ ?_, fun r s hrs ↦ by_contra fun hne ↦ ?_⟩
    · rcases lt_or_gt_of_ne (fun h ↦ hne (ha h)) with h | h
      · exact ((hx_lt r s).mpr h).ne hrs
      · exact ((hx_lt s r).mpr h).ne hrs.symm
    · rcases lt_or_gt_of_ne (fun h ↦ hne (hb h)) with h | h
      · exact ((hy_lt r s).mpr h).ne hrs
      · exact ((hy_lt s r).mpr h).ne hrs.symm
  let τ : Equiv.Perm (Fin k) := Tuple.sort fun r ↦ (a r : ℕ)
  have hτ_mono : StrictMono (fun r ↦ (z (τ r)).1) := fun r s hrs ↦ by
    rw [hx_lt]
    have hm : (a (τ r) : ℕ) ≤ (a (τ s) : ℕ) :=
      Tuple.monotone_sort (fun r : Fin k ↦ (a r : ℕ)) hrs.le
    exact Fin.lt_def.mpr (lt_of_le_of_ne hm (fun heq ↦ hrs.ne (τ.injective (ha (Fin.ext heq)))))
  rw [gridCellPattern_def]
  refine (inducedPatternPerm_eq_iff_of_isDistinctCoords hk hzD rfl).mpr ⟨τ, hτ_mono, fun r s ↦ ?_⟩
  exact (PatternPerm.isOrderIsomorphic_ofTuple hk (fun i ↦ (b (τ i) : ℕ))
    (Fin.val_injective.comp (hb.comp τ.injective)) r s).trans (by rw [← Fin.lt_def, hy_lt])

/-! ### 2. Weak Convergence and Pattern-Density Equivalence -/

private def gridPatternApproxSum (ν : Permuton) (k M : ℕ) (hk : 0 < k)
    (σ : PatternPerm) : ℝ :=
  ∑ ab : (Fin k → Fin M) × (Fin k → Fin M),
    if h : Function.Injective ab.1 ∧ Function.Injective ab.2 then
      if gridCellPattern hk ab.1 ab.2 h.2 = σ then
        ∏ r : Fin k, ν.toMeasure.real (gridOpenCell M (ab.1 r) (ab.2 r))
      else 0
    else 0

private lemma abs_sampledPermLaw_sub_gridPatternApproxSum_le (ν : Permuton) {k M : ℕ}
    (hk : 0 < k) (hM : 1 ≤ M) (σ : PatternPerm) :
    |(ν.sampledPermLaw k hk).real {σ} - gridPatternApproxSum ν k M hk σ| ≤
      2 * (k : ℝ) ^ 2 / (M : ℝ) := by
  let μpi := Measure.pi fun _ : Fin k ↦ ν.toMeasure
  let A : Set (Fin k → ℝ × ℝ) := inducedPatternPerm hk ⁻¹' {σ}
  have hA_meas : MeasurableSet A := (measurable_inducedPatternPerm hk) (MeasurableSet.singleton σ)
  let Box (ab : (Fin k → Fin M) × (Fin k → Fin M)) : Set (Fin k → ℝ × ℝ) :=
    Set.univ.pi fun r ↦ gridOpenCell M (ab.1 r) (ab.2 r)
  have hBox_meas (ab) : MeasurableSet (Box ab) :=
    MeasurableSet.univ_pi fun r ↦ measurableSet_gridOpenCell M (ab.1 r) (ab.2 r)
  have hBox_disj : Pairwise fun p q : (Fin k → Fin M) × (Fin k → Fin M) ↦
      Disjoint (Box p) (Box q) := by
    intro p q hpq
    refine Set.disjoint_left.mpr fun z hzp hzq ↦ hpq ?_
    have hr : ∀ r : Fin k, (p.1 r, p.2 r) = (q.1 r, q.2 r) := fun r ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (gridOpenCell_disjoint hne) (hzp r trivial) (hzq r trivial)
    exact Prod.ext (funext fun r ↦ congrArg Prod.fst (hr r))
      (funext fun r ↦ congrArg Prod.snd (hr r))
  have hae_cov : (A : Set (Fin k → ℝ × ℝ)) =ᵐ[μpi]
      ⋃ ab : (Fin k → Fin M) × (Fin k → Fin M), Box ab ∩ A := by
    have hae_all : ∀ᵐ z ∂μpi, ∀ r : Fin k, ∃ i j : Fin M, z r ∈ gridOpenCell M i j := by
      dsimp only [μpi]
      exact ae_all_iff.mpr fun r ↦
        (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin k ↦ ν.toMeasure) (i := r)).eventually
          (ae_mem_iUnion_gridOpenCell ν hM)
    filter_upwards [hae_all] with z hz
    refine ⟨fun hzA ↦ ?_, fun hU ↦ ?_⟩
    · choose a b hab using hz
      exact Set.mem_iUnion.mpr ⟨(a, b), fun r _ ↦ hab r, hzA⟩
    · rcases Set.mem_iUnion.mp hU with ⟨_, _, hzA⟩
      exact hzA
  have hlaw : (ν.sampledPermLaw k hk).real {σ} =
      ∑ ab : (Fin k → Fin M) × (Fin k → Fin M), μpi.real (Box ab ∩ A) := by
    rw [Permuton.sampledPermLaw_def,
      map_measureReal_apply (measurable_inducedPatternPerm hk) (MeasurableSet.singleton σ)]
    change μpi.real A = _
    rw [measureReal_congr hae_cov]
    exact measureReal_iUnion_fintype
      (fun p q hpq ↦ (hBox_disj hpq).mono Set.inter_subset_left Set.inter_subset_left)
      (fun ab ↦ (hBox_meas ab).inter hA_meas)
  have hBox_real (ab : (Fin k → Fin M) × (Fin k → Fin M)) :
      μpi.real (Box ab) = ∏ r : Fin k, ν.toMeasure.real (gridOpenCell M (ab.1 r) (ab.2 r)) := by
    dsimp [μpi, Box]
    rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    rfl
  have hdiff_eq : (ν.sampledPermLaw k hk).real {σ} - gridPatternApproxSum ν k M hk σ =
      ∑ ab : (Fin k → Fin M) × (Fin k → Fin M),
        if Function.Injective ab.1 ∧ Function.Injective ab.2 then 0 else μpi.real (Box ab ∩ A) := by
    rw [hlaw, gridPatternApproxSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    split_ifs with hinj hpat
    · have hsub : Box ab ⊆ A := fun z hz ↦
        (inducedPatternPerm_eq_gridCellPattern hk hinj.1 hinj.2 (fun r ↦ hz r trivial)).trans
          hpat
      rw [Set.inter_eq_left.mpr hsub, hBox_real ab, sub_self]
    · have hemp : Box ab ∩ A = ∅ := Set.eq_empty_of_forall_notMem fun z ⟨hzB, hzA⟩ ↦
        hpat ((inducedPatternPerm_eq_gridCellPattern hk hinj.1 hinj.2
          (fun r ↦ hzB r trivial)).symm.trans hzA)
      rw [hemp, measureReal_empty, sub_zero]
    · rw [sub_zero]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hbad_bound :
      (∑ ab : (Fin k → Fin M) × (Fin k → Fin M),
        if Function.Injective ab.1 ∧ Function.Injective ab.2 then 0 else μpi.real (Box ab ∩ A)) ≤
      2 * (k : ℝ) ^ 2 / (M : ℝ) := by
    let Bad := Finset.univ.filter fun ab : (Fin k → Fin M) × (Fin k → Fin M) ↦
      ¬ (Function.Injective ab.1 ∧ Function.Injective ab.2)
    have hsum_bad : (∑ ab : (Fin k → Fin M) × (Fin k → Fin M),
        if Function.Injective ab.1 ∧ Function.Injective ab.2 then 0 else μpi.real (Box ab ∩ A)) ≤
        μpi.real (⋃ ab ∈ Bad, Box ab) := by
      have hite : ∀ ab : (Fin k → Fin M) × (Fin k → Fin M),
          (if Function.Injective ab.1 ∧ Function.Injective ab.2 then 0 else μpi.real (Box ab ∩ A)) =
            if ab ∈ Bad then μpi.real (Box ab ∩ A) else 0 := fun ab ↦ by
        split_ifs with h1 h2 h2
        · exact absurd h1 (Finset.mem_filter.mp h2).2
        · rfl
        · rfl
        · exact absurd ((Finset.mem_filter (a := ab)).mpr ⟨Finset.mem_univ ab, h1⟩) h2
      simp_rw [hite]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← Finset.sum_coe_sort Bad]
      have hle_sum : (∑ ab : Bad, μpi.real (Box ab.1 ∩ A)) ≤ ∑ ab : Bad, μpi.real (Box ab.1) :=
        Finset.sum_le_sum fun _ _ ↦ measureReal_mono Set.inter_subset_left
      refine hle_sum.trans_eq ?_
      rw [Finset.sum_coe_sort Bad (fun ab ↦ μpi.real (Box ab)),
        ← measureReal_biUnion_finset (s := Bad) (fun p _ q _ hne ↦ hBox_disj hne)
          (fun ab _ ↦ hBox_meas ab)]
    let CollX (r s : Fin k) (i : Fin M) : Set (Fin k → ℝ × ℝ) :=
      Set.univ.pi fun t ↦ if t = r ∨ t = s then
        Set.Ioo ((i : ℝ) / (M : ℝ)) (((i : ℝ) + 1) / (M : ℝ)) ×ˢ Set.univ else Set.univ
    let CollY (r s : Fin k) (j : Fin M) : Set (Fin k → ℝ × ℝ) :=
      Set.univ.pi fun t ↦ if t = r ∨ t = s then
        Set.univ ×ˢ Set.Ioo ((j : ℝ) / (M : ℝ)) (((j : ℝ) + 1) / (M : ℝ)) else Set.univ
    have hColl_cov : (⋃ ab ∈ Bad, Box ab) ⊆
        (⋃ p ∈ (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2),
          ⋃ i : Fin M, CollX p.1 p.2 i) ∪
        (⋃ p ∈ (Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2),
          ⋃ j : Fin M, CollY p.1 p.2 j) := by
      intro z hz
      rcases Set.mem_iUnion₂.mp hz with ⟨ab, hab, hzB⟩
      rw [Finset.mem_filter] at hab
      have hnot := hab.2
      rw [not_and_or] at hnot
      rcases hnot with hna | hnb
      · obtain ⟨r, s, heq, hrs⟩ := Function.not_injective_iff.mp hna
        refine Or.inl (Set.mem_iUnion₂.mpr ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs⟩,
          Set.mem_iUnion.mpr ⟨ab.1 r, fun t _ ↦ ?_⟩⟩)
        dsimp only [CollX]
        split_ifs with ht
        · rcases ht with htr | hts
          · have hr : z r ∈ gridOpenCell M (ab.1 r) (ab.2 r) := hzB r trivial
            rw [gridOpenCell_def] at hr
            rw [htr]
            exact ⟨hr.1, trivial⟩
          · have hs : z s ∈ gridOpenCell M (ab.1 s) (ab.2 s) := hzB s trivial
            rw [gridOpenCell_def, ← heq] at hs
            rw [hts]
            exact ⟨hs.1, trivial⟩
        · trivial
      · obtain ⟨r, s, heq, hrs⟩ := Function.not_injective_iff.mp hnb
        refine Or.inr (Set.mem_iUnion₂.mpr ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrs⟩,
          Set.mem_iUnion.mpr ⟨ab.2 r, fun t _ ↦ ?_⟩⟩)
        dsimp only [CollY]
        split_ifs with ht
        · rcases ht with htr | hts
          · have hr : z r ∈ gridOpenCell M (ab.1 r) (ab.2 r) := hzB r trivial
            rw [gridOpenCell_def] at hr
            rw [htr]
            exact ⟨trivial, hr.2⟩
          · have hs : z s ∈ gridOpenCell M (ab.1 s) (ab.2 s) := hzB s trivial
            rw [gridOpenCell_def, ← heq] at hs
            rw [hts]
            exact ⟨trivial, hs.2⟩
        · trivial
    have hCollX_val (r s : Fin k) (hrs : r ≠ s) (i : Fin M) :
        μpi.real (CollX r s i) = (1 / (M : ℝ)) ^ 2 := by
      dsimp [μpi, CollX]
      rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
      have hfst_i : ν.toMeasure.real (Set.Ioo ((i : ℝ) / (M : ℝ)) (((i : ℝ) + 1) / (M : ℝ)) ×ˢ
          Set.univ) = 1 / (M : ℝ) := by
        have hpre : Set.Ioo ((i : ℝ) / (M : ℝ)) (((i : ℝ) + 1) / (M : ℝ)) ×ˢ (Set.univ : Set ℝ) =
            Prod.fst ⁻¹' Set.Ioo ((i : ℝ) / (M : ℝ)) (((i : ℝ) + 1) / (M : ℝ)) := by
          ext ⟨x, y⟩; simp
        rw [hpre, ← map_measureReal_apply measurable_fst measurableSet_Ioo, ← Measure.fst,
          ν.fst_toMeasure, unitUniformMeasure_def, measureReal_def,
          Measure.restrict_apply measurableSet_Ioo]
        have hi1 : (((i : ℝ) + 1) / (M : ℝ)) ≤ 1 := by
          rw [div_le_one hM_pos]; exact_mod_cast Nat.succ_le_of_lt i.isLt
        have hi0 : (0 : ℝ) ≤ (i : ℝ) / (M : ℝ) := by positivity
        have hinter : Set.Ioo ((i : ℝ) / (M : ℝ)) (((i : ℝ) + 1) / (M : ℝ)) ∩ Set.Icc (0 : ℝ) 1 =
            Set.Ioo ((i : ℝ) / (M : ℝ)) (((i : ℝ) + 1) / (M : ℝ)) :=
          Set.inter_eq_left.mpr (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc hi0 hi1))
        rw [hinter, Real.volume_Ioo]
        have hsub : ((i : ℝ) + 1) / (M : ℝ) - (i : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
          field_simp [hM_pos.ne']; ring
        rw [hsub, ENNReal.toReal_ofReal (by positivity)]
      have hterm : ∀ t : Fin k, ν.toMeasure.real (if t = r ∨ t = s then
            Set.Ioo ((i : ℝ) / (M : ℝ)) (((i : ℝ) + 1) / (M : ℝ)) ×ˢ Set.univ else Set.univ) =
            if t = r ∨ t = s then 1 / (M : ℝ) else 1 := fun t ↦ by
        split_ifs
        · exact hfst_i
        · exact probReal_univ
      simp_rw [← measureReal_def, hterm]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      have hcard2 : (Finset.univ.filter fun t : Fin k ↦ t = r ∨ t = s).card = 2 := by
        have heq : (Finset.univ.filter fun t : Fin k ↦ t = r ∨ t = s) =
            ({r, s} : Finset (Fin k)) := by ext t; simp
        rw [heq, Finset.card_pair hrs]
      rw [hcard2]
    have hCollY_val (r s : Fin k) (hrs : r ≠ s) (j : Fin M) :
        μpi.real (CollY r s j) = (1 / (M : ℝ)) ^ 2 := by
      dsimp [μpi, CollY]
      rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
      have hsnd_j : ν.toMeasure.real (Set.univ ×ˢ
          Set.Ioo ((j : ℝ) / (M : ℝ)) (((j : ℝ) + 1) / (M : ℝ))) = 1 / (M : ℝ) := by
        have hpre : (Set.univ : Set ℝ) ×ˢ Set.Ioo ((j : ℝ) / (M : ℝ)) (((j : ℝ) + 1) / (M : ℝ)) =
            Prod.snd ⁻¹' Set.Ioo ((j : ℝ) / (M : ℝ)) (((j : ℝ) + 1) / (M : ℝ)) := by
          ext ⟨x, y⟩; simp
        rw [hpre, ← map_measureReal_apply measurable_snd measurableSet_Ioo, ← Measure.snd,
          ν.snd_toMeasure, unitUniformMeasure_def, measureReal_def,
          Measure.restrict_apply measurableSet_Ioo]
        have hj1 : (((j : ℝ) + 1) / (M : ℝ)) ≤ 1 := by
          rw [div_le_one hM_pos]; exact_mod_cast Nat.succ_le_of_lt j.isLt
        have hj0 : (0 : ℝ) ≤ (j : ℝ) / (M : ℝ) := by positivity
        have hinter : Set.Ioo ((j : ℝ) / (M : ℝ)) (((j : ℝ) + 1) / (M : ℝ)) ∩ Set.Icc (0 : ℝ) 1 =
            Set.Ioo ((j : ℝ) / (M : ℝ)) (((j : ℝ) + 1) / (M : ℝ)) :=
          Set.inter_eq_left.mpr (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc hj0 hj1))
        rw [hinter, Real.volume_Ioo]
        have hsub : ((j : ℝ) + 1) / (M : ℝ) - (j : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by
          field_simp [hM_pos.ne']; ring
        rw [hsub, ENNReal.toReal_ofReal (by positivity)]
      have hterm : ∀ t : Fin k, ν.toMeasure.real (if t = r ∨ t = s then
            Set.univ ×ˢ Set.Ioo ((j : ℝ) / (M : ℝ)) (((j : ℝ) + 1) / (M : ℝ)) else Set.univ) =
            if t = r ∨ t = s then 1 / (M : ℝ) else 1 := fun t ↦ by
        split_ifs
        · exact hsnd_j
        · exact probReal_univ
      simp_rw [← measureReal_def, hterm]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      have hcard2 : (Finset.univ.filter fun t : Fin k ↦ t = r ∨ t = s).card = 2 := by
        have heq : (Finset.univ.filter fun t : Fin k ↦ t = r ∨ t = s) =
            ({r, s} : Finset (Fin k)) := by ext t; simp
        rw [heq, Finset.card_pair hrs]
      rw [hcard2]
    let P_ne := Finset.univ.filter fun p : Fin k × Fin k ↦ p.1 ≠ p.2
    have hP_card : (P_ne.card : ℝ) ≤ (k : ℝ) ^ 2 := by
      have hsub : P_ne.card ≤ Fintype.card (Fin k × Fin k) := Finset.card_le_univ _
      rw [Fintype.card_prod, Fintype.card_fin] at hsub
      exact_mod_cast (by simpa [sq] using hsub : P_ne.card ≤ k ^ 2)
    have hU_le : μpi.real (⋃ ab ∈ Bad, Box ab) ≤ 2 * (k : ℝ) ^ 2 / (M : ℝ) := by
      calc μpi.real (⋃ ab ∈ Bad, Box ab)
          ≤ μpi.real ((⋃ p ∈ P_ne, ⋃ i : Fin M, CollX p.1 p.2 i) ∪
              (⋃ p ∈ P_ne, ⋃ j : Fin M, CollY p.1 p.2 j)) :=
            measureReal_mono hColl_cov
        _ ≤ μpi.real (⋃ p ∈ P_ne, ⋃ i : Fin M, CollX p.1 p.2 i) +
              μpi.real (⋃ p ∈ P_ne, ⋃ j : Fin M, CollY p.1 p.2 j) :=
            measureReal_union_le _ _
        _ ≤ (∑ p ∈ P_ne, μpi.real (⋃ i : Fin M, CollX p.1 p.2 i)) +
              (∑ p ∈ P_ne, μpi.real (⋃ j : Fin M, CollY p.1 p.2 j)) :=
            add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _)
        _ ≤ (∑ p ∈ P_ne, ∑ i : Fin M, μpi.real (CollX p.1 p.2 i)) +
              (∑ p ∈ P_ne, ∑ j : Fin M, μpi.real (CollY p.1 p.2 j)) :=
            add_le_add
              (Finset.sum_le_sum fun p _ ↦ measureReal_iUnion_fintype_le _)
              (Finset.sum_le_sum fun p _ ↦ measureReal_iUnion_fintype_le _)
        _ = (∑ p ∈ P_ne, ∑ _i : Fin M, (1 / (M : ℝ)) ^ 2) +
              (∑ p ∈ P_ne, ∑ _j : Fin M, (1 / (M : ℝ)) ^ 2) := by
            congr 1
            · refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun i _ ↦ ?_
              exact hCollX_val p.1 p.2 (Finset.mem_filter.mp hp).2 i
            · refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              exact hCollY_val p.1 p.2 (Finset.mem_filter.mp hp).2 j
        _ = 2 * (P_ne.card : ℝ) / (M : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hM_pos.ne']; ring
        _ ≤ 2 * (k : ℝ) ^ 2 / (M : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ hM_pos.le
            linarith [hP_card]
    exact hsum_bad.trans hU_le
  have hnonneg : 0 ≤ (ν.sampledPermLaw k hk).real {σ} - gridPatternApproxSum ν k M hk σ := by
    rw [hdiff_eq]
    refine Finset.sum_nonneg fun ab _ ↦ ?_
    split_ifs <;> [exact le_rfl; exact measureReal_nonneg]
  rw [abs_of_nonneg hnonneg, hdiff_eq]
  exact hbad_bound

/-- Weak convergence of permutons `μs i → μ` along any filter `F` implies convergence of every
sampled pattern-permutation probability `((μs i).sampledPermLaw k hk).real {σ}`. -/
theorem tendsto_sampledPermLaw_of_tendsto_permuton {ι : Type*} {F : Filter ι}
    {μs : ι → Permuton} {μ : Permuton} (hlim : Tendsto μs F (𝓝 μ))
    (k : ℕ) (hk : 0 < k) (σ : PatternPerm) :
    Tendsto (fun i ↦ ((μs i).sampledPermLaw k hk).real {σ}) F
      (𝓝 ((μ.sampledPermLaw k hk).real {σ})) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (6 * (k : ℝ) ^ 2 / ε)
  let M' := max M 1
  have hM' : 1 ≤ M' := le_max_right M 1
  have hM'_pos : (0 : ℝ) < (M' : ℝ) := Nat.cast_pos.mpr hM'
  have herr_lt : 2 * (k : ℝ) ^ 2 / (M' : ℝ) < ε / 3 := by
    have hlt : 6 * (k : ℝ) ^ 2 / ε < (M' : ℝ) := hM_gt.trans_le (by exact_mod_cast le_max_left M 1)
    rw [div_lt_iff₀ hM'_pos]
    have hmul := (div_lt_iff₀ hε).mp hlt
    linarith
  have hprob_lim : Tendsto (fun i ↦ (μs i).toProbMeasure) F (𝓝 μ.toProbMeasure) :=
    (Permuton.isClosedEmbedding_toProbMeasure.continuous.tendsto μ).comp hlim
  have hcell_tend : ∀ a b : Fin M',
      Tendsto (fun i ↦ (μs i).toMeasure.real (gridOpenCell M' a b)) F
        (𝓝 (μ.toMeasure.real (gridOpenCell M' a b))) := fun a b ↦ by
    have hnull : μ.toProbMeasure.toMeasure (frontier (gridOpenCell M' a b)) = 0 := by
      rw [Permuton.toMeasure_toProbMeasure]
      exact gridOpenCell_frontier_null μ M' a b
    have ht_enn : Tendsto (fun i ↦ (μs i).toMeasure (gridOpenCell M' a b)) F
        (𝓝 (μ.toMeasure (gridOpenCell M' a b))) := by
      simpa only [Permuton.toMeasure_toProbMeasure] using
        ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hprob_lim hnull
    exact (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht_enn
  have hsum_tend : Tendsto (fun i ↦ gridPatternApproxSum (μs i) k M' hk σ) F
      (𝓝 (gridPatternApproxSum μ k M' hk σ)) := by
    refine tendsto_finsetSum Finset.univ fun ab _ ↦ ?_
    split_ifs
    · exact tendsto_finsetProd Finset.univ fun r _ ↦ hcell_tend (ab.1 r) (ab.2 r)
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  filter_upwards [(Metric.tendsto_nhds.mp hsum_tend) (ε / 3) (by positivity)] with i hi
  have h1 := abs_sampledPermLaw_sub_gridPatternApproxSum_le (μs i) hk hM' σ
  have h2 := abs_sampledPermLaw_sub_gridPatternApproxSum_le μ hk hM' σ
  rw [Real.dist_eq] at hi ⊢
  have htri : |((μs i).sampledPermLaw k hk).real {σ} - (μ.sampledPermLaw k hk).real {σ}| ≤
      |((μs i).sampledPermLaw k hk).real {σ} - gridPatternApproxSum (μs i) k M' hk σ| +
        |gridPatternApproxSum (μs i) k M' hk σ - gridPatternApproxSum μ k M' hk σ| +
        |(μ.sampledPermLaw k hk).real {σ} - gridPatternApproxSum μ k M' hk σ| := by
    have h1_ := abs_add_le
      (((μs i).sampledPermLaw k hk).real {σ} - gridPatternApproxSum (μs i) k M' hk σ)
      ((gridPatternApproxSum (μs i) k M' hk σ - gridPatternApproxSum μ k M' hk σ) +
        (gridPatternApproxSum μ k M' hk σ - (μ.sampledPermLaw k hk).real {σ}))
    have h2_ := abs_add_le
      (gridPatternApproxSum (μs i) k M' hk σ - gridPatternApproxSum μ k M' hk σ)
      (gridPatternApproxSum μ k M' hk σ - (μ.sampledPermLaw k hk).real {σ})
    have heq : ((μs i).sampledPermLaw k hk).real {σ} - (μ.sampledPermLaw k hk).real {σ} =
        (((μs i).sampledPermLaw k hk).real {σ} - gridPatternApproxSum (μs i) k M' hk σ) +
          ((gridPatternApproxSum (μs i) k M' hk σ - gridPatternApproxSum μ k M' hk σ) +
            (gridPatternApproxSum μ k M' hk σ - (μ.sampledPermLaw k hk).real {σ})) := by ring
    rw [heq]
    rw [abs_sub_comm (gridPatternApproxSum μ k M' hk σ)] at h2_
    linarith
  linarith

/-- Equivalence between weak convergence in `Permuton` and pointwise convergence of all sampled
pattern-permutation laws along an arbitrary filter `F`. -/
theorem tendsto_permuton_iff_forall_sampledPermLaw_tendsto {ι : Type*} {F : Filter ι}
    {μs : ι → Permuton} {μ : Permuton} :
    Tendsto μs F (𝓝 μ) ↔
      ∀ (k : ℕ) (hk : 0 < k) (σ : PatternPerm),
        Tendsto (fun i ↦ ((μs i).sampledPermLaw k hk).real {σ}) F
          (𝓝 ((μ.sampledPermLaw k hk).real {σ})) := by
  refine ⟨fun h k hk σ ↦ tendsto_sampledPermLaw_of_tendsto_permuton h k hk σ, fun hpat ↦ ?_⟩
  by_contra hnot
  rw [Filter.tendsto_def] at hnot
  push Not at hnot
  obtain ⟨s, hs_nhds, hs_notMem⟩ := hnot
  let G : Filter ι := F ⊓ 𝓟 (μs ⁻¹' sᶜ)
  have hG_neBot : NeBot G := by
    refine ⟨fun hbot ↦ hs_notMem ?_⟩
    rw [inf_principal_eq_bot] at hbot
    simpa only [Set.preimage_compl, compl_compl] using hbot
  let U : Ultrafilter ι := Ultrafilter.of G
  have hUF : (U : Filter ι) ≤ F := (Ultrafilter.of_le G).trans inf_le_left
  have hUc : μs ⁻¹' sᶜ ∈ (U : Filter ι) :=
    (Ultrafilter.of_le G) (Filter.mem_inf_of_right (mem_principal_self _))
  obtain ⟨ν, -, hUν⟩ := isCompact_univ.ultrafilter_le_nhds (U.map μs) (by simp)
  have hU_tend : Tendsto μs U (𝓝 ν) := hUν
  have hν_eq : ν = μ := by
    refine eq_of_forall_sampledPermLaw_eq fun k hk σ ↦ ?_
    exact tendsto_nhds_unique
      (tendsto_sampledPermLaw_of_tendsto_permuton hU_tend k hk σ)
      ((hpat k hk σ).mono_left hUF)
  subst hν_eq
  have hUs : μs ⁻¹' s ∈ (U : Filter ι) := hU_tend hs_nhds
  exact (U.neBot.ne (empty_mem_iff_bot.mp (by simpa using Filter.inter_mem hUs hUc)))

end Papers.arxiv_2605_02298
