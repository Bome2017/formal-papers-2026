module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Bekerman, Anurag Mehta, Rebecca E.
   Hasson, Leah E. Robinson, Dylan S. Small, Colin B. Fogarty, "Powerful Multivariate
   Sensitivity Analysis via Sample Splitting in an Observational Study of the Effects of Poverty
   on Cardiovascular Disease Risk Factors", arXiv:2606.04416 (v1),
   https://arxiv.org/abs/2606.04416. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2606_04416.DesignSensitivity

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Metrizable.Basic

/-!
# Sample Sensitivity Criterion, Measurability, and Regularity Assumptions

Formalization of Borel measurability for Carathéodory extrema and strict antitonicity over compact
metric domains, the sample averages $T_s(\lambda)$, $\mu_{\Gamma, s}(\lambda)$, and
$\nu_{\Gamma, s}^2(\lambda)$, the variance-positivity event $B_s^\nu$, the standardized sample
criterion $\Psi_s(\lambda, \Gamma)$, the root-well-posedness event $E_s$, and Assumptions `(A1)`
and `(A2)` from Section 4.3 and Appendix B of Bekerman, Mehta, Hasson, Robinson, Small, and Fogarty
(`arXiv:2606.04416v1`), proved under standard Lean axioms.

## Main declarations

- **Measurability on compact metric domains** (`measurable_sInf_of_continuousOn`,
  `measurable_sSup_of_continuousOn`, `measurableSet_forall_strictAntiOn`): Borel measurability of
  extrema and universal strict antitonicity for Carathéodory families over compact sets.
- **Sample averages, sample criterion, and high-probability events** (`sampleScoreAvg`,
  `sampleWorstMean`, `sampleWorstVar`, `posVarEvent`, `sampleCriterion`, `goodSampleEvent`,
  `measurableSet_posVarEvent`, `measurable_sampleCriterion`, `continuousOn_sampleCriterion`,
  `measurableSet_goodSampleEvent`): sample-level statistics and Borel measurability of $B_s^\nu$
  and $E_s$.
- **Regularity conditions** (`DesignSensitivityRegularity`, `SampleSensitivityRegularity`):
  faithful records of Assumptions `(A1)(i)–(v)` and `(A2)(i)–(v)`.

## Source correspondence

- `main.tex` (`arXiv:2606.04416v1`), Section 4.3 (lines 476--503)
  and Appendix B (lines 1165--1358, 1670--1717).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_04416

@[expose] public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace

/-! ### 1. Borel Measurability of Extrema and Strict Monotonicity on Compact Domains -/

section CaratheodoryMeasurability

/-- Continuity of a finite sum of real-valued functions. -/
theorem continuous_sum_finset_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity on a set of a finite sum of real-valued functions. -/
theorem continuousOn_sum_finset_real {X ι : Type*} [TopologicalSpace X] {D : Set X} (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) D) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For a Carathéodory family `f : Ω → X → ℝ` on a compact nonempty subset `D` of a pseudometric
space `X`, the samplewise infimum `ω ↦ sInf ((f ω) '' D)` is Borel measurable. -/
theorem measurable_sInf_of_continuousOn {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {D : Set X} (hD : IsCompact D) (hDne : D.Nonempty)
    {f : Ω → X → ℝ} (hf_meas : ∀ x ∈ D, Measurable (fun ω ↦ f ω x))
    (hf_cont : ∀ ω, ContinuousOn (f ω) D) :
    Measurable (fun ω ↦ sInf ((f ω) '' D)) := by
  obtain ⟨Q, hQD, hQcount, hDcl⟩ := hD.exists_countable_dense_subset
  have hIci : ∀ b : ℝ, MeasurableSet {ω | b ≤ sInf ((f ω) '' D)} := by
    intro b
    have heq : {ω | b ≤ sInf ((f ω) '' D)} = ⋂ q ∈ Q, {ω | b ≤ f ω q} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hb q hq
        exact hb.trans (csInf_le (hD.bddBelow_image (hf_cont ω)) ⟨q, hQD hq, rfl⟩)
      · intro hq
        refine le_csInf (hDne.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        by_contra hlt
        push Not at hlt
        set ε : ℝ := (b - f ω x) / 2
        have hε : 0 < ε := by dsimp [ε]; linarith
        obtain ⟨δ, hδ, hcont⟩ := Metric.continuousOn_iff.mp (hf_cont ω) x hx ε hε
        obtain ⟨q, hqQ, hdist⟩ := Metric.mem_closure_iff.mp (hDcl hx) δ hδ
        have hclose : dist (f ω q) (f ω x) < ε :=
          hcont q (hQD hqQ) (by simpa [dist_comm] using hdist)
        rw [Real.dist_eq, abs_lt] at hclose
        have hbq : b ≤ f ω q := hq q hqQ
        dsimp [ε] at hclose
        linarith
    rw [heq]
    exact MeasurableSet.biInter hQcount fun q hq ↦
      measurableSet_le measurable_const (hf_meas q (hQD hq))
  have hneg : Measurable (fun ω ↦ -sInf ((f ω) '' D)) := by
    refine measurable_of_Iic fun c ↦ ?_
    have hpre : (fun ω ↦ -sInf ((f ω) '' D)) ⁻¹' Set.Iic c = {ω | -c ≤ sInf ((f ω) '' D)} := by
      ext ω; simp [neg_le]
    rw [hpre]
    exact hIci (-c)
  have heq_neg : (fun ω ↦ sInf ((f ω) '' D)) = fun ω ↦ -(-sInf ((f ω) '' D)) := by
    ext ω; simp
  rw [heq_neg]
  exact hneg.neg

/-- For a Carathéodory family `f : Ω → X → ℝ` on a compact nonempty subset `D` of a pseudometric
space `X`, the samplewise supremum `ω ↦ sSup ((f ω) '' D)` is Borel measurable. -/
theorem measurable_sSup_of_continuousOn {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    {D : Set X} (hD : IsCompact D) (hDne : D.Nonempty)
    {f : Ω → X → ℝ} (hf_meas : ∀ x ∈ D, Measurable (fun ω ↦ f ω x))
    (hf_cont : ∀ ω, ContinuousOn (f ω) D) :
    Measurable (fun ω ↦ sSup ((f ω) '' D)) := by
  have hmin : Measurable (fun ω ↦ sInf ((fun x ↦ -f ω x) '' D)) :=
    measurable_sInf_of_continuousOn hD hDne (fun x hx ↦ (hf_meas x hx).neg)
      (fun ω ↦ (hf_cont ω).neg)
  have heq : (fun ω ↦ sSup ((f ω) '' D)) = fun ω ↦ -sInf ((fun x ↦ -f ω x) '' D) := by
    ext ω
    obtain ⟨x₀, hx₀, hmax⟩ := hD.exists_isMaxOn hDne (hf_cont ω)
    have hsup : sSup ((f ω) '' D) = f ω x₀ :=
      le_antisymm (csSup_le (hDne.image _) fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hmax hx)
        (le_csSup (hD.bddAbove_image (hf_cont ω)) ⟨x₀, hx₀, rfl⟩)
    have hinf : sInf ((fun x ↦ -f ω x) '' D) = -f ω x₀ :=
      le_antisymm
        (csInf_le (hD.bddBelow_image (hf_cont ω).neg) ⟨x₀, hx₀, rfl⟩)
        (le_csInf (hDne.image _) fun _ ⟨x, hx, hy⟩ ↦ hy ▸ neg_le_neg (hmax hx))
    rw [hsup, hinf, neg_neg]
  rw [heq]
  exact hmin.neg

private lemma exists_mem_dense_Ioo {Γ_L Γ_U : ℝ} {Q : Set ℝ}
    (hDcl : Set.Icc Γ_L Γ_U ⊆ closure Q) {u v : ℝ}
    (hu : Γ_L ≤ u) (hv : v ≤ Γ_U) (huv : u < v) :
    ∃ q ∈ Q, u < q ∧ q < v := by
  set m : ℝ := (u + v) / 2
  set r : ℝ := (v - u) / 2
  have hm : m ∈ Set.Icc Γ_L Γ_U := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hr : 0 < r := by dsimp [r]; linarith
  obtain ⟨q, hqQ, hdist⟩ := Metric.mem_closure_iff.mp (hDcl hm) r hr
  rw [Real.dist_eq, abs_lt] at hdist
  exact ⟨q, hqQ, by dsimp [m, r] at hdist; linarith, by dsimp [m, r] at hdist; linarith⟩

private lemma strictAntiOn_iff_dense_sSup {K : ℕ} (hK : 0 < K) {Γ_L Γ_U : ℝ}
    {Q : Set ℝ} (hQD : Q ⊆ Set.Icc Γ_L Γ_U) (hDcl : Set.Icc Γ_L Γ_U ⊆ closure Q)
    {F : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    (hF_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ F p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U)) :
    (∀ w ∈ probSimplex K, StrictAntiOn (F w) (Set.Icc Γ_L Γ_U)) ↔
      ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ < q₂ →
        sSup ((fun w ↦ F w q₂ - F w q₁) '' probSimplex K) < 0 := by
  constructor
  · intro hanti q₁ hq₁ q₂ hq₂ hlt
    have hg_cont : ContinuousOn (fun w ↦ F w q₂ - F w q₁) (probSimplex K) :=
      (hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun w hw ↦ ⟨hw, hQD hq₂⟩)).sub
      (hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun w hw ↦ ⟨hw, hQD hq₁⟩))
    obtain ⟨w₀, hw₀, hmax⟩ :=
      (isCompact_probSimplex K).exists_isMaxOn (probSimplex_nonempty hK) hg_cont
    have hsup : sSup ((fun w ↦ F w q₂ - F w q₁) '' probSimplex K) = F w₀ q₂ - F w₀ q₁ :=
      le_antisymm (csSup_le ((probSimplex_nonempty hK).image _) fun _ ⟨w, hw, hy⟩ ↦ hy ▸ hmax hw)
        (le_csSup ((isCompact_probSimplex K).bddAbove_image hg_cont) ⟨w₀, hw₀, rfl⟩)
    rw [hsup, sub_neg]
    exact hanti w₀ hw₀ (hQD hq₁) (hQD hq₂) hlt
  · intro hQ
    have hpt : ∀ w ∈ probSimplex K, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ < q₂ → F w q₂ < F w q₁ := by
      intro w hw q₁ hq₁ q₂ hq₂ hlt
      have hg_cont : ContinuousOn (fun u ↦ F u q₂ - F u q₁) (probSimplex K) :=
        (hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun u hu ↦ ⟨hu, hQD hq₂⟩)).sub
        (hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun u hu ↦ ⟨hu, hQD hq₁⟩))
      have hle : F w q₂ - F w q₁ ≤ sSup ((fun u ↦ F u q₂ - F u q₁) '' probSimplex K) :=
        le_csSup ((isCompact_probSimplex K).bddAbove_image hg_cont) ⟨w, hw, rfl⟩
      linarith [hQ q₁ hq₁ q₂ hq₂ hlt]
    have hanti_le : ∀ w ∈ probSimplex K, AntitoneOn (F w) (Set.Icc Γ_L Γ_U) := by
      intro w hw x hx y hy hxy
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · by_contra hgt
        push Not at hgt
        have hFw_cont : ContinuousOn (F w) (Set.Icc Γ_L Γ_U) :=
          hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hw, ht⟩
        set ε : ℝ := (F w y - F w x) / 3
        have hε : 0 < ε := by dsimp [ε]; linarith
        obtain ⟨δ₁, hδ₁, hc₁⟩ := Metric.continuousOn_iff.mp hFw_cont x hx ε hε
        obtain ⟨δ₂, hδ₂, hc₂⟩ := Metric.continuousOn_iff.mp hFw_cont y hy ε hε
        set δ : ℝ := min ((y - x) / 3) (min δ₁ δ₂)
        have hδ : 0 < δ := lt_min (by linarith) (lt_min hδ₁ hδ₂)
        have hδ_yx : δ ≤ (y - x) / 3 := min_le_left _ _
        obtain ⟨q₁, hq₁, hxq₁, hq₁u⟩ :=
          exists_mem_dense_Ioo hDcl hx.1 (by linarith [hy.2]) (by linarith : x < x + δ)
        obtain ⟨q₂, hq₂, hlq₂, hq₂y⟩ :=
          exists_mem_dense_Ioo hDcl (by linarith [hx.1]) hy.2 (by linarith : y - δ < y)
        have hd₁ : dist q₁ x < δ₁ := by
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          exact (by linarith : q₁ - x < δ).trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have hd₂ : dist q₂ y < δ₂ := by
          rw [Real.dist_eq, abs_of_neg (by linarith)]
          have hδ_le : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
          linarith
        have hf₁ := hc₁ q₁ (hQD hq₁) hd₁
        have hf₂ := hc₂ q₂ (hQD hq₂) hd₂
        rw [Real.dist_eq, abs_lt] at hf₁ hf₂
        have hqlt : q₁ < q₂ := by linarith
        have hFlt := hpt w hw q₁ hq₁ q₂ hq₂ hqlt
        dsimp [ε] at hf₁ hf₂
        linarith
    intro w hw a ha b hb hab
    obtain ⟨q₁, hq₁, haq₁, hq₁m⟩ :=
      exists_mem_dense_Ioo hDcl ha.1 (by linarith [hb.2]) (by linarith : a < (a + b) / 2)
    obtain ⟨q₂, hq₂, hmq₂, hq₂b⟩ :=
      exists_mem_dense_Ioo hDcl (by linarith [ha.1]) hb.2 (by linarith : (a + b) / 2 < b)
    calc F w b ≤ F w q₂ := hanti_le w hw (hQD hq₂) hb hq₂b.le
      _ < F w q₁ := hpt w hw q₁ hq₁ q₂ hq₂ (hq₁m.trans hmq₂)
      _ ≤ F w a := hanti_le w hw ha (hQD hq₁) haq₁.le

/-- On any measurable event `B` where `(w, Γ) ↦ F ω w Γ` is continuous on
`probSimplex K ×ˢ Set.Icc Γ_L Γ_U`, the event `{ω ∈ B | ∀ w ∈ probSimplex K,
StrictAntiOn (F ω w) (Set.Icc Γ_L Γ_U)}` is Borel measurable. -/
theorem measurableSet_forall_strictAntiOn {Ω : Type*} [MeasurableSpace Ω]
    {K : ℕ} (hK : 0 < K) {Γ_L Γ_U : ℝ}
    {B : Set Ω} (hB : MeasurableSet B)
    {F : Ω → EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    (hF_meas : ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U, Measurable (fun ω ↦ F ω w Γ))
    (hF_cont : ∀ ω ∈ B, ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ F ω p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U)) :
    MeasurableSet {ω | ω ∈ B ∧ ∀ w ∈ probSimplex K, StrictAntiOn (F ω w) (Set.Icc Γ_L Γ_U)} := by
  classical
  obtain ⟨Q, hQD, hQcount, hDcl⟩ :=
    (isCompact_Icc (a := Γ_L) (b := Γ_U)).exists_countable_dense_subset
  let F' : Ω → EuclideanSpace ℝ (Fin K) → ℝ → ℝ :=
    fun ω w Γ ↦ if ω ∈ B then F ω w Γ else 0
  have hF'_meas : ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U, Measurable (fun ω ↦ F' ω w Γ) :=
    fun w hw Γ hΓm ↦ Measurable.ite hB (hF_meas w hw Γ hΓm) measurable_const
  have hF'_cont : ∀ ω, ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ F' ω p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U) := by
    intro ω
    by_cases hω : ω ∈ B
    · simpa [F', hω] using hF_cont ω hω
    · simpa [F', hω] using continuousOn_const
  have heq : {ω | ω ∈ B ∧ ∀ w ∈ probSimplex K, StrictAntiOn (F ω w) (Set.Icc Γ_L Γ_U)} =
      B ∩ ⋂ q₁ ∈ Q, ⋂ q₂ ∈ Q,
        if q₁ < q₂ then
          {ω | sSup ((fun w ↦ F' ω w q₂ - F' ω w q₁) '' probSimplex K) < 0}
        else Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨hωB, hanti⟩
      refine ⟨hωB, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
      split_ifs with hlt
      · have hanti' : ∀ w ∈ probSimplex K, StrictAntiOn (F' ω w) (Set.Icc Γ_L Γ_U) := by
          simpa [F', hωB] using hanti
        exact (strictAntiOn_iff_dense_sSup hK hQD hDcl (hF'_cont ω)).mp hanti' q₁ hq₁ q₂ hq₂ hlt
      · trivial
    · rintro ⟨hωB, hQ⟩
      refine ⟨hωB, ?_⟩
      have hanti' := (strictAntiOn_iff_dense_sSup hK hQD hDcl (hF'_cont ω)).mpr
        fun q₁ hq₁ q₂ hq₂ hlt ↦ by simpa [hlt] using hQ q₁ hq₁ q₂ hq₂
      simpa [F', hωB] using hanti'
  rw [heq]
  refine hB.inter (MeasurableSet.biInter hQcount fun q₁ hq₁ ↦
    MeasurableSet.biInter hQcount fun q₂ hq₂ ↦ ?_)
  split_ifs with hlt
  · have hsup_meas : Measurable (fun ω ↦
        sSup ((fun w ↦ F' ω w q₂ - F' ω w q₁) '' probSimplex K)) :=
      measurable_sSup_of_continuousOn (isCompact_probSimplex K) (probSimplex_nonempty hK)
        (fun w hw ↦ (hF'_meas w hw q₂ (hQD hq₂)).sub (hF'_meas w hw q₁ (hQD hq₁)))
        (fun ω ↦ ((hF'_cont ω).comp (continuousOn_id.prodMk continuousOn_const)
          (fun w hw ↦ ⟨hw, hQD hq₂⟩)).sub
          ((hF'_cont ω).comp (continuousOn_id.prodMk continuousOn_const)
            (fun w hw ↦ ⟨hw, hQD hq₁⟩)))
    exact measurableSet_lt hsup_meas measurable_const
  · exact MeasurableSet.univ

end CaratheodoryMeasurability

/-! ### 2. Sample Averages, Sample Criterion $\Psi_s$, and Events $B_s^\nu$ and $E_s$ -/

section SampleCriterionAndEvents

/-- Sample linear score average $T_s(\lambda) := \frac{1}{|S_s|} \sum_{i \in S_s}
\langle \lambda, T_i \rangle$. -/
noncomputable def sampleScoreAvg {Ω ι : Type*} (S : ℕ → Finset ι) {K : ℕ}
    (T_i : ι → Ω → EuclideanSpace ℝ (Fin K)) (n : ℕ)
    (w : EuclideanSpace ℝ (Fin K)) (ω : Ω) : ℝ :=
  ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ⟪w, T_i i ω⟫_ℝ

/-- Definitional unfolding of `sampleScoreAvg`. -/
theorem sampleScoreAvg_def {Ω ι : Type*} (S : ℕ → Finset ι) {K : ℕ}
    (T_i : ι → Ω → EuclideanSpace ℝ (Fin K)) (n : ℕ) (w : EuclideanSpace ℝ (Fin K)) (ω : Ω) :
    sampleScoreAvg S T_i n w ω = ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ⟪w, T_i i ω⟫_ℝ := rfl

/-- Evaluation lemma for `sampleScoreAvg`. -/
@[simp, grind =]
theorem sampleScoreAvg_apply {Ω ι : Type*} (S : ℕ → Finset ι) {K : ℕ}
    (T_i : ι → Ω → EuclideanSpace ℝ (Fin K)) (n : ℕ) (w : EuclideanSpace ℝ (Fin K)) (ω : Ω) :
    sampleScoreAvg S T_i n w ω = ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ⟪w, T_i i ω⟫_ℝ := rfl

/-- Sample worst-case mean average $\mu_{\Gamma, s}(\lambda) := \frac{1}{|S_s|} \sum_{i \in S_s}
\mu_{\Gamma, i}(\lambda)$. -/
noncomputable def sampleWorstMean {Ω ι : Type*} (S : ℕ → Finset ι) {K : ℕ}
    (μ_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ) (n : ℕ)
    (w : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) (ω : Ω) : ℝ :=
  ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, μ_i i w Γ ω

/-- Definitional unfolding of `sampleWorstMean`. -/
theorem sampleWorstMean_def {Ω ι : Type*} (S : ℕ → Finset ι) {K : ℕ}
    (μ_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ) (n : ℕ)
    (w : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) (ω : Ω) :
    sampleWorstMean S μ_i n w Γ ω = ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, μ_i i w Γ ω := rfl

/-- Evaluation lemma for `sampleWorstMean`. -/
@[simp, grind =]
theorem sampleWorstMean_apply {Ω ι : Type*} (S : ℕ → Finset ι) {K : ℕ}
    (μ_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ) (n : ℕ)
    (w : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) (ω : Ω) :
    sampleWorstMean S μ_i n w Γ ω = ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, μ_i i w Γ ω := rfl

/-- Sample worst-case variance average $\nu_{\Gamma, s}^2(\lambda) := \frac{1}{|S_s|}
\sum_{i \in S_s} \nu_{\Gamma, i}^2(\lambda)$. -/
noncomputable def sampleWorstVar {Ω ι : Type*} (S : ℕ → Finset ι) {K : ℕ}
    (νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ) (n : ℕ)
    (w : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) (ω : Ω) : ℝ :=
  ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, νSq_i i w Γ ω

/-- Definitional unfolding of `sampleWorstVar`. -/
theorem sampleWorstVar_def {Ω ι : Type*} (S : ℕ → Finset ι) {K : ℕ}
    (νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ) (n : ℕ)
    (w : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) (ω : Ω) :
    sampleWorstVar S νSq_i n w Γ ω = ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, νSq_i i w Γ ω := rfl

/-- Evaluation lemma for `sampleWorstVar`. -/
@[simp, grind =]
theorem sampleWorstVar_apply {Ω ι : Type*} (S : ℕ → Finset ι) {K : ℕ}
    (νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ) (n : ℕ)
    (w : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) (ω : Ω) :
    sampleWorstVar S νSq_i n w Γ ω = ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, νSq_i i w Γ ω := rfl

/-- Sample variance positivity event
$B_s^\nu := \{ \omega \mid \inf_{(\lambda, \Gamma) \in \Delta_+ \times [\Gamma_L, \Gamma_U]}
\nu_{\Gamma, s}^2(\lambda)(\omega) > 0 \}$. -/
def posVarEvent {Ω ι : Type*} (S : ℕ → Finset ι) {K : ℕ} (Γ_L Γ_U : ℝ)
    (νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ) (n : ℕ) : Set Ω :=
  { ω | 0 < sInf ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
    sampleWorstVar S νSq_i n p.1 p.2 ω) '' (probSimplex K ×ˢ Set.Icc Γ_L Γ_U)) }

/-- Definitional unfolding of `posVarEvent`. -/
theorem posVarEvent_def {Ω ι : Type*} (S : ℕ → Finset ι) {K : ℕ} (Γ_L Γ_U : ℝ)
    (νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ) (n : ℕ) :
    posVarEvent S Γ_L Γ_U νSq_i n =
      { ω | 0 < sInf ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
        sampleWorstVar S νSq_i n p.1 p.2 ω) '' (probSimplex K ×ˢ Set.Icc Γ_L Γ_U)) } :=
  rfl

/-- On `posVarEvent`, `sampleWorstVar` is strictly positive at every `(w, Γ) ∈ Δ_+ × [Γ_L, Γ_U]`. -/
theorem sampleWorstVar_pos_of_mem_posVarEvent {Ω ι : Type*} (S : ℕ → Finset ι)
    {K : ℕ} {Γ_L Γ_U : ℝ}
    {νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hν_cont : ∀ i ∈ S n, ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ νSq_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hω : ω ∈ posVarEvent S Γ_L Γ_U νSq_i n)
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K)
    {Γ : ℝ} (hΓ : Γ ∈ Set.Icc Γ_L Γ_U) :
    0 < sampleWorstVar S νSq_i n w Γ ω := by
  have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
      sampleWorstVar S νSq_i n p.1 p.2 ω) (probSimplex K ×ˢ Set.Icc Γ_L Γ_U) := by
    simp_rw [sampleWorstVar_apply]
    exact continuousOn_const.mul (continuousOn_sum_finset_real (S n) fun i hi ↦ hν_cont i hi)
  have hbdd : BddBelow ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
      sampleWorstVar S νSq_i n p.1 p.2 ω) '' (probSimplex K ×ˢ Set.Icc Γ_L Γ_U)) :=
    ((isCompact_probSimplex K).prod isCompact_Icc).bddBelow_image hcont
  exact lt_of_lt_of_le hω (csInf_le hbdd ⟨(w, Γ), ⟨hw, hΓ⟩, rfl⟩)

/-- Borel measurability of `posVarEvent`. -/
theorem measurableSet_posVarEvent {Ω ι : Type*} [MeasurableSpace Ω]
    (S : ℕ → Finset ι) {K : ℕ} (hK : 0 < K) {Γ_L Γ_U : ℝ} (hΓ : Γ_L ≤ Γ_U)
    {νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ} (n : ℕ)
    (hν_meas : ∀ i ∈ S n, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
      Measurable (νSq_i i w Γ))
    (hν_cont : ∀ i ∈ S n, ∀ ω, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ νSq_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U)) :
    MeasurableSet (posVarEvent S Γ_L Γ_U νSq_i n) := by
  have hinf : Measurable (fun ω ↦ sInf ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
      sampleWorstVar S νSq_i n p.1 p.2 ω) '' (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))) := by
    refine measurable_sInf_of_continuousOn ((isCompact_probSimplex K).prod isCompact_Icc)
      ((probSimplex_nonempty hK).prod ⟨Γ_L, left_mem_Icc.mpr hΓ⟩)
      (fun p hp ↦ ?_) (fun ω ↦ ?_)
    · simp_rw [sampleWorstVar_apply]
      exact measurable_const.mul
        (Finset.measurable_sum (S n) fun i hi ↦ hν_meas i hi p.1 hp.1 p.2 hp.2)
    · simp_rw [sampleWorstVar_apply]
      exact continuousOn_const.mul (continuousOn_sum_finset_real (S n) fun i hi ↦ hν_cont i hi ω)
  exact measurableSet_lt measurable_const hinf

/-- Standardized sample sensitivity criterion $\Psi_s(\lambda, \Gamma)$: equals
$\frac{T_s(\lambda) - \mu_{\Gamma, s}(\lambda)}{\sqrt{\nu_{\Gamma, s}^2(\lambda)}} -
\frac{c_s}{\sqrt{|S_s|}}$ on `posVarEvent` and `0` off `posVarEvent`. -/
noncomputable def sampleCriterion {Ω ι : Type*} (S : ℕ → Finset ι) {K : ℕ}
    (Γ_L Γ_U c_crit : ℝ) (T_i : ι → Ω → EuclideanSpace ℝ (Fin K))
    (μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (w : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) : ℝ :=
  @ite ℝ (ω ∈ posVarEvent S Γ_L Γ_U νSq_i n) (Classical.propDecidable _)
    ((sampleScoreAvg S T_i n w ω - sampleWorstMean S μ_i n w Γ ω) /
      √(sampleWorstVar S νSq_i n w Γ ω) - c_crit / √((S n).card : ℝ)) 0

/-- Definitional unfolding of `sampleCriterion`. -/
theorem sampleCriterion_def {Ω ι : Type*} (S : ℕ → Finset ι) {K : ℕ}
    (Γ_L Γ_U c_crit : ℝ) (T_i : ι → Ω → EuclideanSpace ℝ (Fin K))
    (μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ)
    (n : ℕ) (ω : Ω) (w : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) :
    sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w Γ =
      @ite ℝ (ω ∈ posVarEvent S Γ_L Γ_U νSq_i n) (Classical.propDecidable _)
        ((sampleScoreAvg S T_i n w ω - sampleWorstMean S μ_i n w Γ ω) /
          √(sampleWorstVar S νSq_i n w Γ ω) - c_crit / √((S n).card : ℝ)) 0 := rfl

/-- Evaluation of `sampleCriterion` on `posVarEvent`. -/
theorem sampleCriterion_of_mem_posVarEvent {Ω ι : Type*} (S : ℕ → Finset ι) {K : ℕ}
    (Γ_L Γ_U c_crit : ℝ) (T_i : ι → Ω → EuclideanSpace ℝ (Fin K))
    (μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ)
    {n : ℕ} {ω : Ω} (hω : ω ∈ posVarEvent S Γ_L Γ_U νSq_i n)
    (w : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) :
    sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w Γ =
      (sampleScoreAvg S T_i n w ω - sampleWorstMean S μ_i n w Γ ω) /
        √(sampleWorstVar S νSq_i n w Γ ω) - c_crit / √((S n).card : ℝ) := by
  classical
  rw [sampleCriterion_def, ite_eq_left hω]

/-- Centering-around-$\theta_s$ decomposition of `sampleCriterion` on `posVarEvent`. -/
theorem sampleCriterion_of_mem_posVarEvent_split {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S : ℕ → Finset ι) {K : ℕ} (Γ_L Γ_U c_crit : ℝ)
    (T_i : ι → Ω → EuclideanSpace ℝ (Fin K))
    (μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ)
    {n : ℕ} {ω : Ω} (hω : ω ∈ posVarEvent S Γ_L Γ_U νSq_i n)
    (w : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) :
    sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w Γ =
      (sampleScoreAvg S T_i n w ω - detScoreAvg P S T_i n w) /
        √(sampleWorstVar S νSq_i n w Γ ω) +
      (detScoreAvg P S T_i n w - sampleWorstMean S μ_i n w Γ ω) /
        √(sampleWorstVar S νSq_i n w Γ ω) - c_crit / √((S n).card : ℝ) := by
  rw [sampleCriterion_of_mem_posVarEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i hω, ← add_div]
  ring

/-- Evaluation of `sampleCriterion` off `posVarEvent`. -/
theorem sampleCriterion_of_notMem_posVarEvent {Ω ι : Type*} (S : ℕ → Finset ι) {K : ℕ}
    (Γ_L Γ_U c_crit : ℝ) (T_i : ι → Ω → EuclideanSpace ℝ (Fin K))
    (μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ)
    {n : ℕ} {ω : Ω} (hω : ω ∉ posVarEvent S Γ_L Γ_U νSq_i n)
    (w : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) :
    sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w Γ = 0 := by
  classical
  rw [sampleCriterion_def, ite_eq_right hω]

/-- Equivalence between `0 < sampleCriterion` and standardized-deviate rejection on `posVarEvent`
when `(S n).Nonempty`. -/
theorem sampleCriterion_pos_iff_reject {Ω ι : Type*} (S : ℕ → Finset ι) {K : ℕ}
    (Γ_L Γ_U c_crit : ℝ) (T_i : ι → Ω → EuclideanSpace ℝ (Fin K))
    (μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ)
    {n : ℕ} (hSn : (S n).Nonempty) {ω : Ω} (hω : ω ∈ posVarEvent S Γ_L Γ_U νSq_i n)
    (w : EuclideanSpace ℝ (Fin K)) (Γ : ℝ) :
    0 < sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w Γ ↔
      c_crit < √((S n).card : ℝ) * (sampleScoreAvg S T_i n w ω - sampleWorstMean S μ_i n w Γ ω) /
        √(sampleWorstVar S νSq_i n w Γ ω) := by
  have hcard_pos : 0 < ((S n).card : ℝ) := Nat.cast_pos.mpr hSn.card_pos
  have hsqrt_pos : 0 < √((S n).card : ℝ) := Real.sqrt_pos.mpr hcard_pos
  rw [sampleCriterion_of_mem_posVarEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i hω, sub_pos,
    div_lt_iff₀ hsqrt_pos]
  ring_nf

/-- Samplewise continuity of `sampleCriterion` on `probSimplex K ×ˢ Set.Icc Γ_L Γ_U` for every
`ω : Ω`. -/
theorem continuousOn_sampleCriterion {Ω ι : Type*} (S : ℕ → Finset ι) {K : ℕ}
    (Γ_L Γ_U c_crit : ℝ) (T_i : ι → Ω → EuclideanSpace ℝ (Fin K))
    {μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ} {n : ℕ} (ω : Ω)
    (hμ_cont : ∀ i ∈ S n, ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ μ_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hν_cont : ∀ i ∈ S n, ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ νSq_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U)) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
      sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U) := by
  by_cases hω : ω ∈ posVarEvent S Γ_L Γ_U νSq_i n
  · have hT : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
        sampleScoreAvg S T_i n p.1 ω) (probSimplex K ×ˢ Set.Icc Γ_L Γ_U) := by
      simp_rw [sampleScoreAvg_apply]
      exact (continuous_const.mul (continuous_sum_finset_real (S n) fun i _ ↦
        continuous_fst.inner continuous_const)).continuousOn
    have hμ : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
        sampleWorstMean S μ_i n p.1 p.2 ω) (probSimplex K ×ˢ Set.Icc Γ_L Γ_U) := by
      simp_rw [sampleWorstMean_apply]
      exact continuousOn_const.mul (continuousOn_sum_finset_real (S n) fun i hi ↦ hμ_cont i hi)
    have hν : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
        sampleWorstVar S νSq_i n p.1 p.2 ω) (probSimplex K ×ˢ Set.Icc Γ_L Γ_U) := by
      simp_rw [sampleWorstVar_apply]
      exact continuousOn_const.mul (continuousOn_sum_finset_real (S n) fun i hi ↦ hν_cont i hi)
    have hmain : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
        (sampleScoreAvg S T_i n p.1 ω - sampleWorstMean S μ_i n p.1 p.2 ω) /
          √(sampleWorstVar S νSq_i n p.1 p.2 ω) - c_crit / √((S n).card : ℝ))
        (probSimplex K ×ˢ Set.Icc Γ_L Γ_U) :=
      ((hT.sub hμ).div hν.sqrt fun p hp ↦ (Real.sqrt_pos.mpr
        (sampleWorstVar_pos_of_mem_posVarEvent S hν_cont hω hp.1 hp.2)).ne').sub continuousOn_const
    exact hmain.congr fun p _ ↦
      sampleCriterion_of_mem_posVarEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i hω p.1 p.2
  · exact continuousOn_const.congr fun p _ ↦
      sampleCriterion_of_notMem_posVarEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i hω p.1 p.2

/-- Pointwise Borel measurability of `ω ↦ sampleCriterion ... n ω w Γ`. -/
theorem measurable_sampleCriterion {Ω ι : Type*} [MeasurableSpace Ω]
    (S : ℕ → Finset ι) {K : ℕ} (hK : 0 < K) {Γ_L Γ_U : ℝ} (hΓ : Γ_L ≤ Γ_U) (c_crit : ℝ)
    {T_i : ι → Ω → EuclideanSpace ℝ (Fin K)}
    {μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ} (n : ℕ)
    (hT_meas : ∀ i ∈ S n, Measurable (T_i i))
    (hμ_meas : ∀ i ∈ S n, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U, Measurable (μ_i i w Γ))
    (hν_meas : ∀ i ∈ S n, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U, Measurable (νSq_i i w Γ))
    (hν_cont : ∀ i ∈ S n, ∀ ω, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ νSq_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K)
    {Γ : ℝ} (hΓmem : Γ ∈ Set.Icc Γ_L Γ_U) :
    Measurable (fun ω ↦ sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w Γ) := by
  classical
  have hB : MeasurableSet (posVarEvent S Γ_L Γ_U νSq_i n) :=
    measurableSet_posVarEvent S hK hΓ n hν_meas hν_cont
  have hT : Measurable (fun ω ↦ sampleScoreAvg S T_i n w ω) := by
    simp_rw [sampleScoreAvg_apply]
    exact measurable_const.mul (Finset.measurable_sum (S n) fun i hi ↦
      (continuous_const.inner continuous_id).measurable.comp (hT_meas i hi))
  have hμ : Measurable (fun ω ↦ sampleWorstMean S μ_i n w Γ ω) := by
    simp_rw [sampleWorstMean_apply]
    exact measurable_const.mul (Finset.measurable_sum (S n) fun i hi ↦ hμ_meas i hi w hw Γ hΓmem)
  have hν : Measurable (fun ω ↦ sampleWorstVar S νSq_i n w Γ ω) := by
    simp_rw [sampleWorstVar_apply]
    exact measurable_const.mul (Finset.measurable_sum (S n) fun i hi ↦ hν_meas i hi w hw Γ hΓmem)
  exact Measurable.ite hB (((hT.sub hμ).div hν.sqrt).sub measurable_const) measurable_const

/-- High-probability root-well-posedness event $E_s$: the intersection of (a) `posVarEvent`,
(b) strict decreasingness of $\Gamma \mapsto \Psi_s(\lambda, \Gamma)$ on $[\Gamma_L, \Gamma_U]$
for all $\lambda \in \Delta_+$, and (c) strict endpoint sign separation
$\inf_{\Delta_+} \Psi_s(\cdot, \Gamma_L) > 0$ and $\sup_{\Delta_+} \Psi_s(\cdot, \Gamma_U) < 0$. -/
def goodSampleEvent {Ω ι : Type*} (S : ℕ → Finset ι) {K : ℕ} (Γ_L Γ_U c_crit : ℝ)
    (T_i : ι → Ω → EuclideanSpace ℝ (Fin K))
    (μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ) (n : ℕ) : Set Ω :=
  { ω | ω ∈ posVarEvent S Γ_L Γ_U νSq_i n ∧
    (∀ w ∈ probSimplex K,
      StrictAntiOn (sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w) (Set.Icc Γ_L Γ_U)) ∧
    0 < sInf ((fun w ↦ sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w Γ_L) ''
      probSimplex K) ∧
    sSup ((fun w ↦ sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w Γ_U) ''
      probSimplex K) < 0 }

/-- Definitional unfolding of `goodSampleEvent`. -/
theorem goodSampleEvent_def {Ω ι : Type*} (S : ℕ → Finset ι) {K : ℕ} (Γ_L Γ_U c_crit : ℝ)
    (T_i : ι → Ω → EuclideanSpace ℝ (Fin K))
    (μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ) (n : ℕ) :
    goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n =
      { ω | ω ∈ posVarEvent S Γ_L Γ_U νSq_i n ∧
        (∀ w ∈ probSimplex K,
          StrictAntiOn (sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w) (Set.Icc Γ_L Γ_U)) ∧
        0 < sInf ((fun w ↦ sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w Γ_L) ''
          probSimplex K) ∧
        sSup ((fun w ↦ sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w Γ_U) ''
          probSimplex K) < 0 } := rfl

private lemma measurableSet_goodEvent_aux {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (hK : 0 < K)
    {Γ_L Γ_U : ℝ} (hΓ : Γ_L ≤ Γ_U) {B : Set Ω} (hB : MeasurableSet B)
    {Ψ : Ω → EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    (hΨ_meas : ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U, Measurable (fun ω ↦ Ψ ω w Γ))
    (hΨ_cont : ∀ ω, ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ Ψ ω p.1 p.2)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U)) :
    MeasurableSet { ω | ω ∈ B ∧
      (∀ w ∈ probSimplex K, StrictAntiOn (Ψ ω w) (Set.Icc Γ_L Γ_U)) ∧
      0 < sInf ((fun w ↦ Ψ ω w Γ_L) '' probSimplex K) ∧
      sSup ((fun w ↦ Ψ ω w Γ_U) '' probSimplex K) < 0 } := by
  have hanti := measurableSet_forall_strictAntiOn hK hB hΨ_meas fun ω _ ↦ hΨ_cont ω
  have hinfL := measurable_sInf_of_continuousOn (isCompact_probSimplex K) (probSimplex_nonempty hK)
    (fun w hw ↦ hΨ_meas w hw Γ_L (left_mem_Icc.mpr hΓ))
    (fun ω ↦ (hΨ_cont ω).comp (continuousOn_id.prodMk continuousOn_const)
      fun w hw ↦ ⟨hw, left_mem_Icc.mpr hΓ⟩)
  have hsupU := measurable_sSup_of_continuousOn (isCompact_probSimplex K) (probSimplex_nonempty hK)
    (fun w hw ↦ hΨ_meas w hw Γ_U (right_mem_Icc.mpr hΓ))
    (fun ω ↦ (hΨ_cont ω).comp (continuousOn_id.prodMk continuousOn_const)
      fun w hw ↦ ⟨hw, right_mem_Icc.mpr hΓ⟩)
  have heq : { ω | ω ∈ B ∧
      (∀ w ∈ probSimplex K, StrictAntiOn (Ψ ω w) (Set.Icc Γ_L Γ_U)) ∧
      0 < sInf ((fun w ↦ Ψ ω w Γ_L) '' probSimplex K) ∧
      sSup ((fun w ↦ Ψ ω w Γ_U) '' probSimplex K) < 0 } =
      {ω | ω ∈ B ∧ ∀ w ∈ probSimplex K, StrictAntiOn (Ψ ω w) (Set.Icc Γ_L Γ_U)} ∩
      ({ω | 0 < sInf ((fun w ↦ Ψ ω w Γ_L) '' probSimplex K)} ∩
        {ω | sSup ((fun w ↦ Ψ ω w Γ_U) '' probSimplex K) < 0}) :=
    Set.ext fun _ ↦ ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨h1, h2⟩, h3, h4⟩,
      fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩
  rw [heq]
  exact hanti.inter ((measurableSet_lt measurable_const hinfL).inter
    (measurableSet_lt hsupU measurable_const))

/-- Borel measurability of `goodSampleEvent`. -/
theorem measurableSet_goodSampleEvent {Ω ι : Type*} [MeasurableSpace Ω]
    (S : ℕ → Finset ι) {K : ℕ} (hK : 0 < K) {Γ_L Γ_U : ℝ} (hΓ : Γ_L ≤ Γ_U) (c_crit : ℝ)
    {T_i : ι → Ω → EuclideanSpace ℝ (Fin K)}
    {μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ} (n : ℕ)
    (hT_meas : ∀ i ∈ S n, Measurable (T_i i))
    (hμ_meas : ∀ i ∈ S n, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U, Measurable (μ_i i w Γ))
    (hν_meas : ∀ i ∈ S n, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U, Measurable (νSq_i i w Γ))
    (hμ_cont : ∀ i ∈ S n, ∀ ω, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ μ_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hν_cont : ∀ i ∈ S n, ∀ ω, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ νSq_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U)) :
    MeasurableSet (goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n) :=
  measurableSet_goodEvent_aux hK hΓ (measurableSet_posVarEvent S hK hΓ n hν_meas hν_cont)
    (fun _ hw _ hΓm ↦
      measurable_sampleCriterion S hK hΓ c_crit n hT_meas hμ_meas hν_meas hν_cont hw hΓm)
    fun ω ↦ continuousOn_sampleCriterion S Γ_L Γ_U c_crit T_i ω
      (fun i hi ↦ hμ_cont i hi ω) (fun i hi ↦ hν_cont i hi ω)

end SampleCriterionAndEvents

/-! ### 3. Regularity Conditions `(A1)` and `(A2)` -/

section RegularityStructures

/-- **Regularity for population design sensitivity**: standing dimensional and interval bounds
together with deterministic population limit regularity for a subsample sequence
`S : ℕ → Finset ι` with `|S n| → ∞`. -/
structure DesignSensitivityRegularity {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S : ℕ → Finset ι) {K : ℕ} (Γ_L Γ_U : ℝ)
    (T_i : ι → Ω → EuclideanSpace ℝ (Fin K))
    (μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ)
    (θ : EuclideanSpace ℝ (Fin K) → ℝ) (μ νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ) : Prop where
  /-- Positive outcome dimension `0 < K`. -/
  hK : 0 < K
  /-- Sensitivity interval lower bound `1 ≤ Γ_L`. -/
  hΓ_one : 1 ≤ Γ_L
  /-- Nontrivial sensitivity interval `Γ_L < Γ_U`. -/
  hΓ_lt : Γ_L < Γ_U
  /-- Each finite subsample `S n` is nonempty. -/
  hS_ne : ∀ n, (S n).Nonempty
  /-- Subsample size diverges: `(S n).card → ∞`. -/
  hS_card : Tendsto (fun n ↦ (S n).card) atTop atTop
  /-- Pointwise convergence $\theta_s(\lambda) \to \theta(\lambda)$ on $\Delta_+$. -/
  hθ_pt : ∀ w ∈ probSimplex K, Tendsto (fun n ↦ detScoreAvg P S T_i n w) atTop (nhds (θ w))
  /-- Pointwise convergence $\bar{\mu}_{\Gamma, s}(\lambda) \to \mu_\Gamma(\lambda)$. -/
  hμ_pt : ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
    Tendsto (fun n ↦ detWorstMean P S μ_i n w Γ) atTop (nhds (μ w Γ))
  /-- Pointwise convergence $\bar{\nu}_{\Gamma, s}^2(\lambda) \to \nu_\Gamma^2(\lambda)$. -/
  hν_pt : ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
    Tendsto (fun n ↦ detWorstVar P S νSq_i n w Γ) atTop (nhds (νSq w Γ))
  /-- Continuity of $g(\lambda, \Gamma)$ on $\Delta_+ \times [\Gamma_L, \Gamma_U]$. -/
  hgap_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ popGap θ μ p.1 p.2)
    (probSimplex K ×ˢ Set.Icc Γ_L Γ_U)
  /-- Strict antitonicity of $g(\lambda, \cdot)$ on $[\Gamma_L, \Gamma_U]$. -/
  hgap_anti : ∀ w ∈ probSimplex K, StrictAntiOn (popGap θ μ w) (Set.Icc Γ_L Γ_U)
  /-- Strict positive gap at $\Gamma_L$ across $\Delta_+$. -/
  hgap_L : ∀ w ∈ probSimplex K, 0 < popGap θ μ w Γ_L
  /-- Strict negative gap at $\Gamma_U$ across $\Delta_+$. -/
  hgap_U : ∀ w ∈ probSimplex K, popGap θ μ w Γ_U < 0

/-- **Regularity for sample sensitivity values**: mutually independent matched-set random elements
`ξ i` generating `(T_i, μ_i, νSq_i)` together with limiting variance positivity, asymptotic strict
monotonicity of $\Psi_s$, and uniform $(1 + \delta)$-moment envelope and Lipschitz bounds for
$\delta \in (0, 1]$. -/
structure SampleSensitivityRegularity {Ω ι : Type*} [MeasurableSpace Ω]
    {Ξ : ι → Type*} [∀ i, MeasurableSpace (Ξ i)]
    (P : Measure Ω) (S : ℕ → Finset ι) {K : ℕ} (Γ_L Γ_U c_crit : ℝ)
    (ξ : ∀ i : ι, Ω → Ξ i)
    (scoreMap : ∀ i : ι, Ξ i → EuclideanSpace ℝ (Fin K))
    (meanMap varMap : ∀ i : ι, EuclideanSpace ℝ (Fin K) → ℝ → Ξ i → ℝ)
    (νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ) where
  /-- Measurability of each matched-set random element `ξ i`. -/
  hξ_meas : ∀ i, Measurable (ξ i)
  /-- Mutual independence of matched-set random elements across strata. -/
  hξ_indep : iIndepFun ξ P
  /-- Measurability of the per-stratum score map `scoreMap i`. -/
  hscore_meas : ∀ i, Measurable (scoreMap i)
  /-- Measurability of the per-stratum worst-case mean map `meanMap i w Γ`. -/
  hmean_meas : ∀ i w Γ, Measurable (meanMap i w Γ)
  /-- Measurability of the per-stratum worst-case variance map `varMap i w Γ`. -/
  hvar_meas : ∀ i w Γ, Measurable (varMap i w Γ)
  /-- Samplewise continuity of `(w, Γ) ↦ meanMap i w Γ z` on $\Delta_+ \times \mathcal{I}$. -/
  hmean_cont : ∀ i z, ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ meanMap i p.1 p.2 z)
    (probSimplex K ×ˢ Set.Icc Γ_L Γ_U)
  /-- Samplewise continuity of `(w, Γ) ↦ varMap i w Γ z` on $\Delta_+ \times \mathcal{I}$. -/
  hvar_cont : ∀ i z, ContinuousOn
    (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ varMap i p.1 p.2 z)
    (probSimplex K ×ˢ Set.Icc Γ_L Γ_U)
  /-- Moment exponent excess $\delta \in (0, 1]$. -/
  δ : ℝ
  /-- Positivity `0 < δ`. -/
  hδ_pos : 0 < δ
  /-- Upper bound `δ ≤ 1` so `1 < 1 + δ ≤ 2`. -/
  hδ_le_one : δ ≤ 1
  /-- Continuity of $(\lambda, \Gamma) \mapsto \nu_\Gamma^2(\lambda)$ on
  $\Delta_+ \times [\Gamma_L, \Gamma_U]$. -/
  hν_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ νSq p.1 p.2)
    (probSimplex K ×ˢ Set.Icc Γ_L Γ_U)
  /-- Strict positivity $\nu_\Gamma^2(\lambda) > 0$ on
  $\Delta_+ \times [\Gamma_L, \Gamma_U]$. -/
  hν_pos : ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U, 0 < νSq w Γ
  /-- With probability tending to one, $\Gamma \mapsto \Psi_s(\lambda, \Gamma)$ is strictly
  decreasing on $[\Gamma_L, \Gamma_U]$ for all $\lambda \in \Delta_+$. -/
  hΨ_anti_prob : Tendsto (fun n ↦ P.real {ω | ∀ w ∈ probSimplex K,
    StrictAntiOn (sampleCriterion S Γ_L Γ_U c_crit
      (fun i ω' ↦ scoreMap i (ξ i ω'))
      (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
      (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω w) (Set.Icc Γ_L Γ_U)})
    atTop (nhds 1)
  /-- Envelope random variable for `meanMap`. -/
  M_μ : ι → Ω → ℝ
  /-- Envelope random variable for `varMap`. -/
  M_ν : ι → Ω → ℝ
  /-- Lipschitz random variable for `meanMap`. -/
  L_μ : ι → Ω → ℝ
  /-- Lipschitz random variable for `varMap`. -/
  L_ν : ι → Ω → ℝ
  /-- Nonnegativity of `M_μ`. -/
  hMμ_nonneg : ∀ i ω, 0 ≤ M_μ i ω
  /-- Nonnegativity of `M_ν`. -/
  hMν_nonneg : ∀ i ω, 0 ≤ M_ν i ω
  /-- Nonnegativity of `L_μ`. -/
  hLμ_nonneg : ∀ i ω, 0 ≤ L_μ i ω
  /-- Nonnegativity of `L_ν`. -/
  hLν_nonneg : ∀ i ω, 0 ≤ L_ν i ω
  /-- `(1 + δ)`-integrability of `M_μ`. -/
  hMμ_int : ∀ i, Integrable (fun ω ↦ (M_μ i ω) ^ (1 + δ)) P
  /-- `(1 + δ)`-integrability of `M_ν`. -/
  hMν_int : ∀ i, Integrable (fun ω ↦ (M_ν i ω) ^ (1 + δ)) P
  /-- `(1 + δ)`-integrability of `L_μ`. -/
  hLμ_int : ∀ i, Integrable (fun ω ↦ (L_μ i ω) ^ (1 + δ)) P
  /-- `(1 + δ)`-integrability of `L_ν`. -/
  hLν_int : ∀ i, Integrable (fun ω ↦ (L_ν i ω) ^ (1 + δ)) P
  /-- Almost-sure uniform envelope bound on `meanMap`. -/
  hμ_bound : ∀ i, ∀ᵐ ω ∂P, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
    |meanMap i w Γ (ξ i ω)| ≤ M_μ i ω
  /-- Almost-sure uniform envelope bound on `varMap`. -/
  hν_bound : ∀ i, ∀ᵐ ω ∂P, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
    |varMap i w Γ (ξ i ω)| ≤ M_ν i ω
  /-- Almost-sure Lipschitz bound on `meanMap`. -/
  hμ_lip : ∀ i, ∀ᵐ ω ∂P, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
    ∀ w' ∈ probSimplex K, ∀ Γ' ∈ Set.Icc Γ_L Γ_U,
      |meanMap i w Γ (ξ i ω) - meanMap i w' Γ' (ξ i ω)| ≤ L_μ i ω * (‖w - w'‖ + |Γ - Γ'|)
  /-- Almost-sure Lipschitz bound on `varMap`. -/
  hν_lip : ∀ i, ∀ᵐ ω ∂P, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U,
    ∀ w' ∈ probSimplex K, ∀ Γ' ∈ Set.Icc Γ_L Γ_U,
      |varMap i w Γ (ξ i ω) - varMap i w' Γ' (ξ i ω)| ≤ L_ν i ω * (‖w - w'‖ + |Γ - Γ'|)
  /-- Uniform `(1 + δ)`-moment bound for `M_μ`. -/
  hMμ_mom : ∃ C : ℝ, ∀ n, ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, (M_μ i ω) ^ (1 + δ) ∂P ≤ C
  /-- Uniform `(1 + δ)`-moment bound for `M_ν`. -/
  hMν_mom : ∃ C : ℝ, ∀ n, ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, (M_ν i ω) ^ (1 + δ) ∂P ≤ C
  /-- Uniform `(1 + δ)`-moment bound for `L_μ`. -/
  hLμ_mom : ∃ C : ℝ, ∀ n, ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, (L_μ i ω) ^ (1 + δ) ∂P ≤ C
  /-- Uniform `(1 + δ)`-moment bound for `L_ν`. -/
  hLν_mom : ∃ C : ℝ, ∀ n, ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, (L_ν i ω) ^ (1 + δ) ∂P ≤ C
  /-- Integrability of `‖T_i‖ ^ (1 + δ)`. -/
  hT_int : ∀ i, Integrable (fun ω ↦ ‖scoreMap i (ξ i ω)‖ ^ (1 + δ)) P
  /-- Uniform $(1 + \delta)$-moment bound for `‖T_i‖`. -/
  hT_mom : ∃ C : ℝ, ∀ n,
    ((S n).card : ℝ)⁻¹ * ∑ i ∈ S n, ∫ ω, ‖scoreMap i (ξ i ω)‖ ^ (1 + δ) ∂P ≤ C

end RegularityStructures

end

end Papers.arxiv_2606_04416
