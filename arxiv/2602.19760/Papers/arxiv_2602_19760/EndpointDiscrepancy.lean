module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erich Novak, Friedrich Pillichshammer,
   "Extreme $L_p$ discrepancy, numerical integration and the curse of dimensionality",
   arXiv:2602.19760, https://arxiv.org/abs/2602.19760. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19760.Duality

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Endpoint $p = \infty$ Discrepancy: Pointwise Supremum vs. Essential Supremum

In `tractvscurse_v7.tex` (Section 2), the extreme $L_\infty$ discrepancy is written as the
pointwise supremum $\sup_{(\boldsymbol{a},\boldsymbol{b}) \in \mathbb{D}_d}
|\Delta_{\mathcal{P},\mathcal{A}}([\boldsymbol{a},\boldsymbol{b}))|$, whereas the proof of
Theorem 2 (`thm:main`, Section 3) identifies $e(Q_{\mathcal{P},\mathcal{A}}; F_{d,1})$ with
the $L_\infty(\mathbb{D}_d)$ essential supremum $\|\Delta_{\mathcal{P},\mathcal{A}}\|_{L_\infty}$.

This module proves:
- Agreement `extremeLpDiscrepancy ⊤ = pointwiseLinfExtremeDiscrepancy = worstCaseError d 1`
  whenever all points lie in $(0, 1)^d$ (plus a non-vacuity witness).
- Two explicit counterexamples in $[0, 1)^d$ showing strict failure for boundary points touching
  $x_{k,j} = 0$: a $1$-dimensional weighted rule ($x_0 = 0$, weight $2$) and a $2$-dimensional
  distinct-point QMC rule ($x_0 = (0, 1/2)$, $x_1 = (1/2, 1/2)$, weights $1/2$).

## Source correspondence

- `tractvscurse_v7.tex` (`arXiv:2602.19760`), Section 2 and Section 3 (Theorem 2, `thm:main`).
-/

public section

namespace Papers.arxiv_2602_19760

open MeasureTheory Set
open scoped ENNReal

/-! ### Pointwise $L_\infty$ extreme discrepancy and interior $(0, 1)^d$ agreement -/

/-- The literal pointwise supremum definition of extreme $L_\infty$ discrepancy
$\sup_{(\boldsymbol{a},\boldsymbol{b}) \in \mathbb{D}_d}
|\Delta_{\mathcal{P},\mathcal{A}}([\boldsymbol{a},\boldsymbol{b}))|$
(`tractvscurse_v7.tex`, Section 2). -/
noncomputable def pointwiseLinfExtremeDiscrepancy {d N : ℕ}
    (pts : Fin N → Fin d → ℝ) (weights : Fin N → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ a b, (a, b) ∈ simplexDomain d ∧ r = |localDiscrepancy pts weights a b|}

/-- Unapplied definition lemma for `pointwiseLinfExtremeDiscrepancy`. -/
lemma pointwiseLinfExtremeDiscrepancy_def {d N : ℕ}
    (pts : Fin N → Fin d → ℝ) (weights : Fin N → ℝ) :
    pointwiseLinfExtremeDiscrepancy pts weights =
      sSup {r : ℝ | ∃ a b, (a, b) ∈ simplexDomain d ∧ r = |localDiscrepancy pts weights a b|} := by
  unfold pointwiseLinfExtremeDiscrepancy; rfl

private lemma bddAbove_pointwiseLinf_set {d N : ℕ} (pts : Fin N → Fin d → ℝ)
    (weights : Fin N → ℝ) :
    BddAbove {r : ℝ | ∃ a b, (a, b) ∈ simplexDomain d ∧
      r = |localDiscrepancy pts weights a b|} := by
  refine ⟨(∑ k : Fin N, |weights k|) + 1, ?_⟩
  rintro r ⟨a, b, hab, rfl⟩
  rw [localDiscrepancy_def]
  have h1 : |∑ k : Fin N, weights k * (halfOpenBox a b).indicator (fun _ ↦ (1 : ℝ)) (pts k)| ≤
      ∑ k : Fin N, |weights k| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
      rw [abs_mul]; by_cases hk : pts k ∈ halfOpenBox a b <;> simp [hk])
  have h2 : |∏ j : Fin d, (b j - a j)| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ sub_nonneg.2 (hab.2.2 j))]
    refine Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.2 (hab.2.2 j)) fun j _ ↦ ?_
    have ha := hab.1 j (mem_univ j); have hb := hab.2.1 j (mem_univ j)
    linarith [ha.1, hb.2]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private lemma nonempty_pointwiseLinf_set {d N : ℕ} (pts : Fin N → Fin d → ℝ)
    (weights : Fin N → ℝ) :
    {r : ℝ | ∃ a b, (a, b) ∈ simplexDomain d ∧ r = |localDiscrepancy pts weights a b|}.Nonempty :=
  ⟨|localDiscrepancy pts weights 0 0|, 0, 0,
    ⟨fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ le_rfl⟩, rfl⟩

/-- The essential-supremum $L_\infty$ discrepancy never exceeds the pointwise supremum. -/
theorem extremeLpDiscrepancy_top_le_pointwiseLinf {d N : ℕ}
    (pts : Fin N → Fin d → ℝ) (weights : Fin N → ℝ) :
    extremeLpDiscrepancy ⊤ pts weights ≤ pointwiseLinfExtremeDiscrepancy pts weights :=
  extremeLpDiscrepancy_top_le_sSup pts weights

/-- For interior point sets $\mathcal{P} \subseteq (0, 1)^d$, the essential-supremum and
pointwise-supremum $L_\infty$ discrepancies agree. -/
theorem extremeLpDiscrepancy_top_eq_pointwiseLinf {d N : ℕ} {pts : Fin N → Fin d → ℝ}
    (hpts : ∀ k j, pts k j ∈ Ioo (0 : ℝ) 1) (weights : Fin N → ℝ) :
    extremeLpDiscrepancy ⊤ pts weights = pointwiseLinfExtremeDiscrepancy pts weights :=
  extremeLpDiscrepancy_top_eq_sSup hpts weights

/-- For interior point sets $\mathcal{P} \subseteq (0, 1)^d$, the $F_{d,1}$ worst-case error
equals the literal pointwise $L_\infty$ extreme discrepancy. -/
theorem worstCaseError_one_eq_pointwiseLinf_of_mem_Ioo {d N : ℕ} {pts : Fin N → Fin d → ℝ}
    (hpts : ∀ k j, pts k j ∈ Ioo (0 : ℝ) 1) (weights : Fin N → ℝ) :
    worstCaseError d 1 pts weights = pointwiseLinfExtremeDiscrepancy pts weights := by
  have hcube : ∀ k, pts k ∈ halfOpenUnitCube d :=
    fun k j ↦ ⟨(hpts k j).1.le, (hpts k j).2⟩
  exact (discrepancy_integration_duality ENNReal.HolderConjugate.top_one hcube weights).trans
    (extremeLpDiscrepancy_top_eq_pointwiseLinf hpts weights)

/-- Non-vacuity witness: for every $d, N \in \mathbb{N}$, there exists an interior point set in
$(0, 1)^d \subseteq [0, 1)^d$ where the $F_{d,1}$ worst-case error, $L_\infty$ essential
supremum, and pointwise $L_\infty$ supremum all coincide. -/
theorem exists_interior_pointSet_agreement (d N : ℕ) :
    ∃ pts : Fin N → Fin d → ℝ,
      (∀ k, pts k ∈ halfOpenUnitCube d) ∧
      (∀ k j, pts k j ∈ Ioo (0 : ℝ) 1) ∧
      worstCaseError d 1 pts (qmcWeights N) = extremeLpDiscrepancy ⊤ pts (qmcWeights N) ∧
      extremeLpDiscrepancy ⊤ pts (qmcWeights N) =
        pointwiseLinfExtremeDiscrepancy pts (qmcWeights N) := by
  refine ⟨fun _ _ ↦ 1 / 2, fun _ _ ↦ ⟨by norm_num, by norm_num⟩,
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · exact discrepancy_integration_duality ENNReal.HolderConjugate.top_one
      (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) (qmcWeights N)
  · exact extremeLpDiscrepancy_top_eq_pointwiseLinf
      (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) (qmcWeights N)

/-! ### Measure-theoretic helpers for boundary counterexamples -/

private lemma measurable_boxIndicator_left {d : ℕ} (x : Fin d → ℝ) :
    Measurable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
      (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x) := by
  have hm : MeasurableSet {z : (Fin d → ℝ) × (Fin d → ℝ) | x ∈ halfOpenBox z.1 z.2} := by
    rw [show {z : (Fin d → ℝ) × (Fin d → ℝ) | x ∈ halfOpenBox z.1 z.2} =
        ⋂ j : Fin d, ({z | z.1 j ≤ x j} ∩ {z | x j < z.2 j}) by
      ext z; simp [mem_halfOpenBox]]
    exact MeasurableSet.iInter fun j ↦
      (measurableSet_le ((measurable_pi_apply j).comp measurable_fst) measurable_const).inter
        (measurableSet_lt measurable_const ((measurable_pi_apply j).comp measurable_snd))
  rw [show (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦
        (halfOpenBox z.1 z.2).indicator (fun _ ↦ (1 : ℝ)) x) =
      {z : (Fin d → ℝ) × (Fin d → ℝ) | x ∈ halfOpenBox z.1 z.2}.indicator (fun _ ↦ (1 : ℝ)) by
    ext z; by_cases hx : x ∈ halfOpenBox z.1 z.2 <;>
      simp only [Set.indicator, Set.mem_ofPred_eq, hx, ↓reduceIte]]
  exact measurable_const.indicator hm

private lemma measurable_localDiscrepancy {d N : ℕ} (pts : Fin N → Fin d → ℝ)
    (weights : Fin N → ℝ) :
    Measurable (fun z : (Fin d → ℝ) × (Fin d → ℝ) ↦ localDiscrepancy pts weights z.1 z.2) :=
  (Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_const.mul (measurable_boxIndicator_left (pts k))).sub
    (Finset.measurable_prod Finset.univ fun j _ ↦ ((measurable_pi_apply j).comp measurable_snd).sub
        ((measurable_pi_apply j).comp measurable_fst))

private lemma simplexMeasure_fst_coord_eq_zero {d : ℕ} (j : Fin d) :
    (volume.restrict (simplexDomain d)) {z : (Fin d → ℝ) × (Fin d → ℝ) | z.1 j = 0} = 0 := by
  have hm : MeasurableSet {z : (Fin d → ℝ) × (Fin d → ℝ) | z.1 j = 0} :=
    measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_fst) measurable_const
  rw [Measure.restrict_apply hm]; refine measure_mono_null inter_subset_left ?_
  rw [show {z : (Fin d → ℝ) × (Fin d → ℝ) | z.1 j = 0} =
      Prod.fst ⁻¹' {a : Fin d → ℝ | a j = 0} from rfl, Measure.volume_eq_prod,
    ← Measure.map_apply measurable_fst (measurableSet_eq_fun
      (f := fun a : Fin d → ℝ ↦ a j) (measurable_pi_apply j) measurable_const),
    Measure.map_fst_prod, MeasureTheory.volume_pi]
  simp [Measure.pi_hyperplane (fun _ ↦ (volume : Measure ℝ)) j 0]

private lemma ae_fst_coord_pos {d : ℕ} (j : Fin d) :
    ∀ᵐ z ∂(volume.restrict (simplexDomain d)), 0 < z.1 j := by
  have hae_ne : ∀ᵐ z ∂(volume.restrict (simplexDomain d)), z.1 j ≠ 0 := by
    rw [ae_iff]; simpa using simplexMeasure_fst_coord_eq_zero j
  filter_upwards [ae_restrict_mem (measurableSet_simplexDomain d), hae_ne] with z hsd hne
  exact lt_of_le_of_ne (hsd.1 j (mem_univ j)).1 hne.symm

private lemma volume_pi_Ioo_pos {d : ℕ} {l r : Fin d → ℝ} (hlr : ∀ j, l j < r j) :
    0 < (volume : Measure (Fin d → ℝ)) (Set.pi univ fun j ↦ Ioo (l j) (r j)) := by
  rw [MeasureTheory.volume_pi, Measure.pi_pi]
  exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun j _ ↦ by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (sub_pos.2 (hlr j))).ne')

private lemma extremeLpDiscrepancy_top_le_of_ae {d N : ℕ} {pts : Fin N → Fin d → ℝ}
    {weights : Fin N → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hae : ∀ᵐ z ∂(volume.restrict (simplexDomain d)), |localDiscrepancy pts weights z.1 z.2| ≤ M) :
    extremeLpDiscrepancy ⊤ pts weights ≤ M := by
  rw [extremeLpDiscrepancy_def,
    eLpNorm_exponent_top (measurable_localDiscrepancy pts weights).aestronglyMeasurable]
  have hess : eLpNormEssSup (fun z ↦ localDiscrepancy pts weights z.1 z.2)
      (volume.restrict (simplexDomain d)) ≤ ENNReal.ofReal M :=
    eLpNormEssSup_le_of_ae_bound (hae.mono fun z hz ↦ by simpa [Real.norm_eq_abs] using hz)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hess).trans_eq (ENNReal.toReal_ofReal hM)

private lemma le_extremeLpDiscrepancy_top_of_prod_Ioo {d N : ℕ} {pts : Fin N → Fin d → ℝ}
    {weights : Fin N → ℝ} {c : ℝ} {la ra lb rb : Fin d → ℝ}
    (hla : ∀ j, la j < ra j) (hlb : ∀ j, lb j < rb j)
    (hsub : (Set.pi univ fun j ↦ Ioo (la j) (ra j)) ×ˢ
      (Set.pi univ fun j ↦ Ioo (lb j) (rb j)) ⊆ simplexDomain d)
    (hle : ∀ a ∈ Set.pi univ fun j ↦ Ioo (la j) (ra j),
      ∀ b ∈ Set.pi univ fun j ↦ Ioo (lb j) (rb j),
        c ≤ |localDiscrepancy pts weights a b|) :
    c ≤ extremeLpDiscrepancy ⊤ pts weights := by
  have hc_le : ENNReal.ofReal c ≤ eLpNormEssSup (fun z ↦ localDiscrepancy pts weights z.1 z.2)
      (volume.restrict (simplexDomain d)) := by
    by_contra! hlt
    let U := (Set.pi univ fun j ↦ Ioo (la j) (ra j)) ×ˢ
      (Set.pi univ fun j ↦ Ioo (lb j) (rb j))
    have hUm : MeasurableSet U := (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).prod
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
    have hUpos : 0 < (volume.restrict (simplexDomain d)) U := by
      rw [Measure.restrict_apply hUm, inter_eq_left.2 hsub, Measure.volume_eq_prod,
        Measure.prod_prod]
      exact ENNReal.mul_pos (volume_pi_Ioo_pos hla).ne' (volume_pi_Ioo_pos hlb).ne'
    have hnull := ae_iff.1 (eNorm_ae_le_eLpNormEssSup
      (fun z ↦ localDiscrepancy pts weights z.1 z.2) (volume.restrict (simplexDomain d)))
    exact hUpos.ne' (measure_mono_null (fun z hz ↦ not_le.2 (hlt.trans_le <| by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hle z.1 hz.1 z.2 hz.2))) hnull)
  rw [extremeLpDiscrepancy_def,
    eLpNorm_exponent_top (measurable_localDiscrepancy pts weights).aestronglyMeasurable]
  by_cases htop : eLpNormEssSup (fun z ↦ localDiscrepancy pts weights z.1 z.2)
      (volume.restrict (simplexDomain d)) = ⊤
  · exfalso
    have htop' : eLpNormEssSup (fun z ↦ localDiscrepancy pts weights z.1 z.2)
        (volume.restrict (simplexDomain d)) ≠ ⊤ := by
      let M := sSup {r : ℝ | ∃ a b, (a, b) ∈ simplexDomain d ∧
        r = |localDiscrepancy pts weights a b|}
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M))
        (eLpNormEssSup_le_of_ae_bound (C := M) ?_)
      filter_upwards [ae_restrict_mem (measurableSet_simplexDomain d)] with z hz
      rw [Real.norm_eq_abs]
      exact le_csSup (bddAbove_pointwiseLinf_set pts weights) ⟨z.1, z.2, hz, rfl⟩
    exact htop' htop
  · rcases le_or_gt c 0 with hc0 | hc0
    · exact hc0.trans ENNReal.toReal_nonneg
    · exact (ENNReal.toReal_ofReal hc0.le).symm.trans_le (ENNReal.toReal_mono htop hc_le)

/-! ### Counterexample 1: 1D weighted rule with boundary point $x_0 = 0$ -/

/-- The 1D boundary point $\{0\} \subseteq [0, 1)$. -/
def weightedCounterexamplePts : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0

/-- Weight $c_0 = 2$ (non-negative) producing a jump at $a_0 = 0$. -/
def weightedCounterexampleWeights : Fin 1 → ℝ := fun _ ↦ 2

/-- `weightedCounterexamplePts` lies in $[0, 1)^1$. -/
lemma weightedCounterexamplePts_mem_halfOpenUnitCube (k : Fin 1) :
    weightedCounterexamplePts k ∈ halfOpenUnitCube 1 :=
  fun _ ↦ ⟨le_rfl, zero_lt_one⟩

/-- `weightedCounterexampleWeights` satisfies `NonnegWeights`. -/
lemma nonnegWeights_weightedCounterexampleWeights :
    NonnegWeights weightedCounterexampleWeights :=
  fun _ ↦ by norm_num [weightedCounterexampleWeights]

/-- Exact $L_\infty$ essential-supremum discrepancy $L_{\infty,1}^{\mathrm{ext}} = 1$ for
`weightedCounterexamplePts` and `weightedCounterexampleWeights`. -/
theorem extremeLpDiscrepancy_weightedCounterexample :
    extremeLpDiscrepancy ⊤ weightedCounterexamplePts weightedCounterexampleWeights = 1 := by
  refine le_antisymm ?_ ?_
  · refine extremeLpDiscrepancy_top_le_of_ae zero_le_one ?_
    filter_upwards [ae_restrict_mem (measurableSet_simplexDomain 1), ae_fst_coord_pos 0]
      with z hsd hpos
    have hnot : weightedCounterexamplePts 0 ∉ halfOpenBox z.1 z.2 := fun h ↦ by
      have := (h 0).1; simp [weightedCounterexamplePts] at this; linarith
    rw [localDiscrepancy_def, Fin.sum_univ_one, indicator_of_notMem hnot, mul_zero,
      Fin.prod_univ_one, zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.2 (hsd.2.2 0))]
    linarith [(hsd.1 0 (mem_univ 0)).1, (hsd.2.1 0 (mem_univ 0)).2]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [← sub_le_iff_le_add]
    set δ := min (ε / 4) (1 / 8)
    have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ8 : δ ≤ 1 / 8 := min_le_right _ _
    have hδ_lt : 1 - 3 * δ ≥ 1 - ε := by linarith [min_le_left (ε / 4) (1 / 8)]
    refine hδ_lt.trans (le_extremeLpDiscrepancy_top_of_prod_Ioo
      (la := fun _ ↦ δ) (ra := fun _ ↦ 2 * δ) (lb := fun _ ↦ 1 - δ) (rb := fun _ ↦ 1)
      (fun _ ↦ by linarith) (fun _ ↦ by linarith) ?_ ?_)
    · rintro ⟨a, b⟩ ⟨ha, hb⟩
      have ha0 : a 0 ∈ Ioo δ (2 * δ) := ha 0 (mem_univ 0)
      have hb0 : b 0 ∈ Ioo (1 - δ) 1 := hb 0 (mem_univ 0)
      refine ⟨fun j _ ↦ ?_, fun j _ ↦ ?_, fun j ↦ ?_⟩
      · dsimp only; rw [Fin.eq_zero j]; exact ⟨by linarith [ha0.1], by linarith [ha0.2]⟩
      · dsimp only; rw [Fin.eq_zero j]; exact ⟨by linarith [hb0.1], by linarith [hb0.2]⟩
      · dsimp only; rw [Fin.eq_zero j]; linarith [ha0.2, hb0.1]
    · intro a ha b hb
      have ha0 : a 0 ∈ Ioo δ (2 * δ) := ha 0 (mem_univ 0)
      have hb0 : b 0 ∈ Ioo (1 - δ) 1 := hb 0 (mem_univ 0)
      have hnot : weightedCounterexamplePts 0 ∉ halfOpenBox a b := fun h ↦ by
        have := (h 0).1; simp [weightedCounterexamplePts] at this; linarith [ha0.1]
      rw [localDiscrepancy_def, Fin.sum_univ_one, indicator_of_notMem hnot, mul_zero,
        Fin.prod_univ_one, zero_sub, abs_neg, abs_of_nonneg (by linarith [ha0.2, hb0.1])]
      linarith [ha0.2, hb0.1]

/-- Exact worst-case error $e(Q; F_{1,1}) = 1$ for `weightedCounterexamplePts` and
`weightedCounterexampleWeights`. -/
theorem worstCaseError_weightedCounterexample :
    worstCaseError 1 1 weightedCounterexamplePts weightedCounterexampleWeights = 1 :=
  (discrepancy_integration_duality ENNReal.HolderConjugate.top_one
    weightedCounterexamplePts_mem_halfOpenUnitCube weightedCounterexampleWeights).trans
    extremeLpDiscrepancy_weightedCounterexample

/-- Exact pointwise $L_\infty$ supremum discrepancy equals $2$ for `weightedCounterexamplePts`
and `weightedCounterexampleWeights`. -/
theorem pointwiseLinfExtremeDiscrepancy_weightedCounterexample :
    pointwiseLinfExtremeDiscrepancy weightedCounterexamplePts
      weightedCounterexampleWeights = 2 := by
  refine le_antisymm (csSup_le (nonempty_pointwiseLinf_set _ _) ?_) ?_
  · rintro r ⟨a, b, hab, rfl⟩
    rw [localDiscrepancy_def, Fin.sum_univ_one, Fin.prod_univ_one]
    have hvol : b 0 - a 0 ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 (hab.2.2 0), by linarith [(hab.1 0 (mem_univ 0)).1,
        (hab.2.1 0 (mem_univ 0)).2]⟩
    by_cases hmem : weightedCounterexamplePts 0 ∈ halfOpenBox a b
    · rw [indicator_of_mem hmem, mul_one, show weightedCounterexampleWeights 0 = 2 from rfl,
        abs_le]
      exact ⟨by linarith [hvol.2], by linarith [hvol.1]⟩
    · rw [indicator_of_notMem hmem, mul_zero, zero_sub, abs_neg, abs_of_nonneg hvol.1]
      linarith [hvol.2]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [← sub_le_iff_le_add]
    set η := min ε (1 / 2)
    have hη0 : 0 < η := lt_min hε (by norm_num)
    have hη1 : η ≤ 1 / 2 := min_le_right _ _
    let a : Fin 1 → ℝ := fun _ ↦ 0
    let b : Fin 1 → ℝ := fun _ ↦ η
    have hab : (a, b) ∈ simplexDomain 1 :=
      ⟨fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ ↦ ⟨hη0.le, by linarith⟩, fun _ ↦ hη0.le⟩
    have hmem : weightedCounterexamplePts 0 ∈ halfOpenBox a b :=
      fun _ ↦ ⟨le_rfl, hη0⟩
    have hval : 2 - ε ≤ |localDiscrepancy weightedCounterexamplePts
        weightedCounterexampleWeights a b| := by
      rw [localDiscrepancy_def, Fin.sum_univ_one, indicator_of_mem hmem, mul_one,
        show weightedCounterexampleWeights 0 = 2 from rfl, Fin.prod_univ_one,
        show b 0 - a 0 = η from sub_zero η, abs_of_nonneg (by linarith)]
      linarith [min_le_left ε (1 / 2)]
    exact hval.trans (le_csSup (bddAbove_pointwiseLinf_set _ _) ⟨a, b, hab, rfl⟩)

/-- Strict separation `worstCaseError < pointwiseLinfExtremeDiscrepancy` on the 1D weighted
boundary example. -/
theorem worstCaseError_lt_pointwiseLinf_weightedCounterexample :
    worstCaseError 1 1 weightedCounterexamplePts weightedCounterexampleWeights <
      pointwiseLinfExtremeDiscrepancy weightedCounterexamplePts weightedCounterexampleWeights := by
  rw [worstCaseError_weightedCounterexample, pointwiseLinfExtremeDiscrepancy_weightedCounterexample]
  norm_num

/-- Existential summary of the 1D weighted boundary gap between $F_{1,1}$ worst-case error and
pointwise $\sup_{\mathbb{D}_1} |\Delta|$. -/
theorem exists_weighted_boundary_duality_gap :
    ∃ (pts : Fin 1 → Fin 1 → ℝ) (weights : Fin 1 → ℝ),
      (∀ k, pts k ∈ halfOpenUnitCube 1) ∧ NonnegWeights weights ∧
      worstCaseError 1 1 pts weights < pointwiseLinfExtremeDiscrepancy pts weights :=
  ⟨weightedCounterexamplePts, weightedCounterexampleWeights,
    weightedCounterexamplePts_mem_halfOpenUnitCube,
    nonnegWeights_weightedCounterexampleWeights,
    worstCaseError_lt_pointwiseLinf_weightedCounterexample⟩

/-! ### Counterexample 2: 2D distinct-point QMC rule with $x_0 = (0, 1/2), x_1 = (1/2, 1/2)$ -/

/-- Two distinct points in $[0, 1)^2$: $x_0 = (0, 1/2)$ and $x_1 = (1/2, 1/2)$. -/
noncomputable def qmcCounterexamplePts : Fin 2 → Fin 2 → ℝ :=
  ![ ![0, 1 / 2], ![1 / 2, 1 / 2] ]

/-- `qmcCounterexamplePts` lies in $[0, 1)^2$. -/
lemma qmcCounterexamplePts_mem_halfOpenUnitCube (k : Fin 2) :
    qmcCounterexamplePts k ∈ halfOpenUnitCube 2 := by
  intro j; fin_cases k <;> fin_cases j <;> simp [qmcCounterexamplePts] <;> norm_num

/-- `qmcCounterexamplePts` consists of distinct points (`Function.Injective`). -/
lemma qmcCounterexamplePts_injective : Function.Injective qmcCounterexamplePts := by
  intro i j hij; fin_cases i <;> fin_cases j
  · rfl
  · exfalso
    have h0 := congrFun hij 0
    simp [qmcCounterexamplePts] at h0
  · exfalso
    have h0 := congrFun hij 0
    simp [qmcCounterexamplePts] at h0
  · rfl

/-- Exact $L_\infty$ essential-supremum discrepancy $L_{\infty,2}^{\mathrm{ext}} = 1/2$ for the
distinct-point 2D QMC configuration `qmcCounterexamplePts`. -/
theorem extremeLpDiscrepancy_qmcCounterexample :
    extremeLpDiscrepancy ⊤ qmcCounterexamplePts (qmcWeights 2) = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · refine extremeLpDiscrepancy_top_le_of_ae (by norm_num) ?_
    filter_upwards [ae_restrict_mem (measurableSet_simplexDomain 2), ae_fst_coord_pos 0]
      with z hsd hpos
    have h0 : qmcCounterexamplePts 0 ∉ halfOpenBox z.1 z.2 := fun h ↦ by
      have := (h 0).1; simp [qmcCounterexamplePts] at this; linarith
    have hvol0 : z.2 0 - z.1 0 ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 (hsd.2.2 0), by linarith [(hsd.1 0 (mem_univ 0)).1,
        (hsd.2.1 0 (mem_univ 0)).2]⟩
    have hvol1 : z.2 1 - z.1 1 ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 (hsd.2.2 1), by linarith [(hsd.1 1 (mem_univ 1)).1,
        (hsd.2.1 1 (mem_univ 1)).2]⟩
    have hvol_le : (z.2 0 - z.1 0) * (z.2 1 - z.1 1) ≤ 1 := by
      nlinarith [hvol0.1, hvol0.2, hvol1.1, hvol1.2]
    have hvol_nn : 0 ≤ (z.2 0 - z.1 0) * (z.2 1 - z.1 1) := mul_nonneg hvol0.1 hvol1.1
    rw [localDiscrepancy_def, Fin.sum_univ_two, indicator_of_notMem h0, mul_zero, zero_add,
      Fin.prod_univ_two]
    by_cases h1 : qmcCounterexamplePts 1 ∈ halfOpenBox z.1 z.2
    · rw [indicator_of_mem h1, mul_one, qmcWeights_apply]; norm_num; rw [abs_le]
      exact ⟨by linarith [hvol_nn, hvol_le], by linarith [hvol_nn, hvol_le]⟩
    · rw [indicator_of_notMem h1, mul_zero, zero_sub, abs_neg, abs_of_nonneg hvol_nn]
      simp only [mem_halfOpenBox, not_forall, not_and_or, Fin.exists_fin_two] at h1
      rcases h1 with (hlt | hle) | (hlt | hle)
      · have h0_le : z.2 0 - z.1 0 ≤ 1 / 2 := by
          simp [qmcCounterexamplePts] at hlt
          linarith [(hsd.2.1 0 (mem_univ 0)).2]
        exact (mul_le_of_le_one_right hvol0.1 hvol1.2).trans h0_le
      · have h0_le : z.2 0 - z.1 0 ≤ 1 / 2 := by
          simp [qmcCounterexamplePts] at hle
          linarith [(hsd.1 0 (mem_univ 0)).1]
        exact (mul_le_of_le_one_right hvol0.1 hvol1.2).trans h0_le
      · have h1_le : z.2 1 - z.1 1 ≤ 1 / 2 := by
          simp [qmcCounterexamplePts] at hlt
          linarith [(hsd.2.1 1 (mem_univ 1)).2]
        exact (mul_le_of_le_one_left hvol1.1 hvol0.2).trans h1_le
      · have h1_le : z.2 1 - z.1 1 ≤ 1 / 2 := by
          simp [qmcCounterexamplePts] at hle
          linarith [(hsd.1 1 (mem_univ 1)).1]
        exact (mul_le_of_le_one_left hvol1.1 hvol0.2).trans h1_le
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [← sub_le_iff_le_add]
    set δ := min (ε / 8) (1 / 16)
    have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδ16 : δ ≤ 1 / 16 := min_le_right _ _
    have hbound : 1 / 2 - ε ≤ (1 - 3 * δ) ^ 2 - 1 / 2 := by
      have hsq : (1 - 3 * δ) ^ 2 ≥ 1 - 6 * δ := by nlinarith [sq_nonneg δ]
      linarith [min_le_left (ε / 8) (1 / 16)]
    refine hbound.trans (le_extremeLpDiscrepancy_top_of_prod_Ioo
      (la := fun _ ↦ δ) (ra := fun _ ↦ 2 * δ) (lb := fun _ ↦ 1 - δ) (rb := fun _ ↦ 1)
      (fun _ ↦ by linarith) (fun _ ↦ by linarith) ?_ ?_)
    · rintro ⟨a, b⟩ ⟨ha, hb⟩
      refine ⟨fun j _ ↦ ?_, fun j _ ↦ ?_, fun j ↦ ?_⟩
      · have haj : a j ∈ Ioo δ (2 * δ) := ha j (mem_univ j)
        exact ⟨by linarith [haj.1], by linarith [haj.2]⟩
      · have hbj : b j ∈ Ioo (1 - δ) 1 := hb j (mem_univ j)
        exact ⟨by linarith [hbj.1], by linarith [hbj.2]⟩
      · have haj : a j ∈ Ioo δ (2 * δ) := ha j (mem_univ j)
        have hbj : b j ∈ Ioo (1 - δ) 1 := hb j (mem_univ j)
        linarith [haj.2, hbj.1]
    · intro a ha b hb
      have ha0 : a 0 ∈ Ioo δ (2 * δ) := ha 0 (mem_univ 0)
      have hb0 : b 0 ∈ Ioo (1 - δ) 1 := hb 0 (mem_univ 0)
      have ha1 : a 1 ∈ Ioo δ (2 * δ) := ha 1 (mem_univ 1)
      have hb1 : b 1 ∈ Ioo (1 - δ) 1 := hb 1 (mem_univ 1)
      have h0 : qmcCounterexamplePts 0 ∉ halfOpenBox a b := fun h ↦ by
        have := (h 0).1; simp [qmcCounterexamplePts] at this; linarith [ha0.1]
      have hq10 : qmcCounterexamplePts 1 0 = 1 / 2 := by simp [qmcCounterexamplePts]
      have hq11 : qmcCounterexamplePts 1 1 = 1 / 2 := by simp [qmcCounterexamplePts]
      have h1 : qmcCounterexamplePts 1 ∈ halfOpenBox a b := by
        intro j; fin_cases j
        · change a 0 ≤ qmcCounterexamplePts 1 0 ∧ qmcCounterexamplePts 1 0 < b 0
          rw [hq10]; exact ⟨by linarith [ha0.2], by linarith [hb0.1]⟩
        · change a 1 ≤ qmcCounterexamplePts 1 1 ∧ qmcCounterexamplePts 1 1 < b 1
          rw [hq11]; exact ⟨by linarith [ha1.2], by linarith [hb1.1]⟩
      rw [localDiscrepancy_def, Fin.sum_univ_two, indicator_of_notMem h0, indicator_of_mem h1,
        mul_zero, zero_add, mul_one, qmcWeights_apply, Fin.prod_univ_two]
      have hlen0 : 1 - 3 * δ ≤ b 0 - a 0 := by linarith [ha0.2, hb0.1]
      have hlen1 : 1 - 3 * δ ≤ b 1 - a 1 := by linarith [ha1.2, hb1.1]
      have hprod : (1 - 3 * δ) ^ 2 ≤ (b 0 - a 0) * (b 1 - a 1) := by
        rw [sq]; exact mul_le_mul hlen0 hlen1 (by linarith) (by linarith)
      norm_num; rw [abs_of_nonpos (by nlinarith [sq_nonneg δ])]; linarith

/-- Exact worst-case error $e(Q; F_{2,1}) = 1/2$ for `qmcCounterexamplePts`. -/
theorem worstCaseError_qmcCounterexample :
    worstCaseError 2 1 qmcCounterexamplePts (qmcWeights 2) = 1 / 2 :=
  (discrepancy_integration_duality ENNReal.HolderConjugate.top_one
    qmcCounterexamplePts_mem_halfOpenUnitCube (qmcWeights 2)).trans
    extremeLpDiscrepancy_qmcCounterexample

/-- Exact pointwise $L_\infty$ supremum discrepancy equals $1$ for `qmcCounterexamplePts`. -/
theorem pointwiseLinfExtremeDiscrepancy_qmcCounterexample :
    pointwiseLinfExtremeDiscrepancy qmcCounterexamplePts (qmcWeights 2) = 1 := by
  refine le_antisymm (csSup_le (nonempty_pointwiseLinf_set _ _) ?_) ?_
  · rintro r ⟨a, b, hab, rfl⟩
    rw [localDiscrepancy_def, Fin.sum_univ_two, qmcWeights_apply, qmcWeights_apply,
      Fin.prod_univ_two]
    have hi0 : 0 ≤ (halfOpenBox a b).indicator (fun _ ↦ (1 : ℝ)) (qmcCounterexamplePts 0) ∧
        (halfOpenBox a b).indicator (fun _ ↦ (1 : ℝ)) (qmcCounterexamplePts 0) ≤ 1 := by
      by_cases h : qmcCounterexamplePts 0 ∈ halfOpenBox a b <;> simp [h]
    have hi1 : 0 ≤ (halfOpenBox a b).indicator (fun _ ↦ (1 : ℝ)) (qmcCounterexamplePts 1) ∧
        (halfOpenBox a b).indicator (fun _ ↦ (1 : ℝ)) (qmcCounterexamplePts 1) ≤ 1 := by
      by_cases h : qmcCounterexamplePts 1 ∈ halfOpenBox a b <;> simp [h]
    have hvol0 : b 0 - a 0 ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 (hab.2.2 0), by linarith [(hab.1 0 (mem_univ 0)).1,
        (hab.2.1 0 (mem_univ 0)).2]⟩
    have hvol1 : b 1 - a 1 ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.2 (hab.2.2 1), by linarith [(hab.1 1 (mem_univ 1)).1,
        (hab.2.1 1 (mem_univ 1)).2]⟩
    have hvol : 0 ≤ (b 0 - a 0) * (b 1 - a 1) ∧ (b 0 - a 0) * (b 1 - a 1) ≤ 1 :=
      ⟨mul_nonneg hvol0.1 hvol1.1, by nlinarith [hvol0.1, hvol0.2, hvol1.1, hvol1.2]⟩
    norm_num; rw [abs_le]
    exact ⟨by linarith [hi0.1, hi1.1, hvol.2], by linarith [hi0.2, hi1.2, hvol.1]⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [← sub_le_iff_le_add]
    set η := min ε (1 / 4)
    have hη0 : 0 < η := lt_min hε (by norm_num)
    have hη4 : η ≤ 1 / 4 := min_le_right _ _
    let a : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 1 / 2
    let b : Fin 2 → ℝ := fun j ↦ if j = 0 then 1 else 1 / 2 + η
    have hab : (a, b) ∈ simplexDomain 2 := by
      refine ⟨fun j _ ↦ ?_, fun j _ ↦ ?_, fun j ↦ ?_⟩
      · by_cases hj : j = 0 <;> simp [a, hj]; norm_num
      · by_cases hj : j = 0 <;> simp [b, hj]; constructor <;> linarith
      · by_cases hj : j = 0 <;> simp [a, b, hj]; linarith
    have hq00 : qmcCounterexamplePts 0 0 = 0 := by simp [qmcCounterexamplePts]
    have hq01 : qmcCounterexamplePts 0 1 = 1 / 2 := by simp [qmcCounterexamplePts]
    have hq10 : qmcCounterexamplePts 1 0 = 1 / 2 := by simp [qmcCounterexamplePts]
    have hq11 : qmcCounterexamplePts 1 1 = 1 / 2 := by simp [qmcCounterexamplePts]
    have h0 : qmcCounterexamplePts 0 ∈ halfOpenBox a b := by
      intro j; fin_cases j
      · change a 0 ≤ qmcCounterexamplePts 0 0 ∧ qmcCounterexamplePts 0 0 < b 0
        simp [a, b, hq00]
      · change a 1 ≤ qmcCounterexamplePts 0 1 ∧ qmcCounterexamplePts 0 1 < b 1
        simp [a, b, hq01, hη0]
    have h1 : qmcCounterexamplePts 1 ∈ halfOpenBox a b := by
      intro j; fin_cases j
      · change a 0 ≤ qmcCounterexamplePts 1 0 ∧ qmcCounterexamplePts 1 0 < b 0
        simp [a, b, hq10]; norm_num
      · change a 1 ≤ qmcCounterexamplePts 1 1 ∧ qmcCounterexamplePts 1 1 < b 1
        simp [a, b, hq11, hη0]
    have hval : 1 - ε ≤ |localDiscrepancy qmcCounterexamplePts (qmcWeights 2) a b| := by
      rw [localDiscrepancy_def, Fin.sum_univ_two, indicator_of_mem h0, indicator_of_mem h1,
        mul_one, mul_one, qmcWeights_apply, Fin.prod_univ_two]
      have ha0 : a 0 = 0 := rfl
      have ha1 : a 1 = 1 / 2 := rfl
      have hb0 : b 0 = 1 := rfl
      have hb1 : b 1 = 1 / 2 + η := rfl
      rw [ha0, ha1, hb0, hb1]; norm_num
      rw [abs_of_nonneg (by linarith)]
      linarith [min_le_left ε (1 / 4)]
    exact hval.trans (le_csSup (bddAbove_pointwiseLinf_set _ _) ⟨a, b, hab, rfl⟩)

/-- Strict separation `worstCaseError < pointwiseLinfExtremeDiscrepancy` on the distinct-point
2D QMC boundary example. -/
theorem worstCaseError_lt_pointwiseLinf_qmcCounterexample :
    worstCaseError 2 1 qmcCounterexamplePts (qmcWeights 2) <
      pointwiseLinfExtremeDiscrepancy qmcCounterexamplePts (qmcWeights 2) := by
  rw [worstCaseError_qmcCounterexample, pointwiseLinfExtremeDiscrepancy_qmcCounterexample]
  norm_num

/-- Existential summary of the 2D distinct-point QMC boundary gap between $F_{2,1}$ worst-case
error and pointwise $\sup_{\mathbb{D}_2} |\Delta|$. -/
theorem exists_qmc_boundary_duality_gap :
    ∃ pts : Fin 2 → Fin 2 → ℝ,
      (∀ k, pts k ∈ halfOpenUnitCube 2) ∧ Function.Injective pts ∧
      worstCaseError 2 1 pts (qmcWeights 2) < pointwiseLinfExtremeDiscrepancy pts (qmcWeights 2) :=
  ⟨qmcCounterexamplePts, qmcCounterexamplePts_mem_halfOpenUnitCube,
    qmcCounterexamplePts_injective, worstCaseError_lt_pointwiseLinf_qmcCounterexample⟩

end Papers.arxiv_2602_19760
