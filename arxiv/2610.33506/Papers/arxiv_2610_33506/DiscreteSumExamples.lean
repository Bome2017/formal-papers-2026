module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandeep Kumar, Brij Kishore Tyagi, "On some
   bounds for cardinal invariants of the space of quasicontinuous functions with the topology of
   pointwise convergence", arXiv:2610.33506, https://arxiv.org/abs/2610.33506. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_33506.FlooredInvariants
public import Papers.arxiv_2610_33506.PointwiseBasis

import Mathlib.Analysis.Real.Cardinality

/-!
# Continuum Interval-Indicator Family, $hl/hd/s$ of $Q_p(\mathbb{R}, \mathbb{R})$, and $D \oplus S$

Formalization of Example 4.5, Remark 2, Example 4.8, Example 4.13, and Remark 4 from Section 4 of
Mandeep Kumar and Brij Kishore Tyagi, *On some bounds for cardinal invariants of the space of
quasicontinuous functions with the topology of pointwise convergence* (`arXiv:2610.33506`).

## Main declarations

- `Papers.arxiv_2610_33506.intervalIndicatorQp`,
  `Papers.arxiv_2610_33506.discreteTopology_range_intervalIndicatorQp`,
  `Papers.arxiv_2610_33506.mk_range_intervalIndicatorQp`,
  `Papers.arxiv_2610_33506.lindelofNum_range_intervalIndicatorQp`,
  `Papers.arxiv_2610_33506.continuum_le_spreadCard_pointwiseQuasicontinuousMap_real`,
  `Papers.arxiv_2610_33506.continuum_le_hereditaryDensityCard_pointwiseQuasicontinuousMap_real`,
  `Papers.arxiv_2610_33506.continuum_le_hereditaryLindelofNum_pointwiseQuasicontinuousMap_real`,
  `Papers.arxiv_2610_33506.hereditaryLindelofNum_real_lt_hereditaryDensityCard_qp`,
  `Papers.arxiv_2610_33506.hereditaryDensityCard_real_lt_hereditaryLindelofNum_qp`:
  Example 4.5.
- `Papers.arxiv_2610_33506.hereditaryDensityCard_pointwiseQuasicontinuousMap_real`,
  `Papers.arxiv_2610_33506.hereditaryLindelofNum_pointwiseQuasicontinuousMap_real`:
  Remark 2 (lines 384–386), $hd(Q_p(\mathbb{R}, \mathbb{R})) = hl(Q_p(\mathbb{R}, \mathbb{R})) =
  \mathfrak{c}$.
- `Papers.arxiv_2610_33506.convergentReciprocalSet`,
  `Papers.arxiv_2610_33506.regularSpace_sum_discrete_convergentReciprocalSet`,
  `Papers.arxiv_2610_33506.t1Space_sum_discrete_convergentReciprocalSet`,
  `Papers.arxiv_2610_33506.mk_sum_discrete_convergentReciprocalSet`,

  `lindelofSpace_pointwiseQuasicontinuousMap_sum_discrete_convergentReciprocalSet`,

  `lindelofNum_pointwiseQuasicontinuousMap_sum_discrete_convergentReciprocalSet_lt`,
  `Papers.arxiv_2610_33506.lindelofNum_qp_sum_discrete_real_convergentReciprocalSet`:
  Example 4.8, Lindelöf $Q_p(D \oplus S, \mathrm{Bool})$ over uncountable
  $D \oplus S$.
- `Papers.arxiv_2610_33506.cellularityCard_real_lt_spreadCard_pointwiseQuasicontinuousMap_real`,
  `Papers.arxiv_2610_33506.cellularityCard_real_lt_spreadCard_qp`:
  Example 4.13.
- `Papers.arxiv_2610_33506.spreadCard_pointwiseQuasicontinuousMap_real`:
  Remark 4, $s(Q_p(\mathbb{R}, \mathbb{R})) = \mathfrak{c}$.

## Source correspondence

- `On_some_bounds_for_cardinal_invariants.tex`:
  - Example 4.5 (, lines 371–382).
  - Remark 2 (lines 384–386).
  - Example 4.8 (, lines 406–408).
  - Example 4.13 (, lines 480–482).
  - Remark 4 (, lines 501–503).

## Formalization Notes

None.
-/

public section

open Cardinal Filter Function PaperLib.TopologicalSpace Set TopologicalSpace Topology
open scoped Topology

universe u

namespace Papers.arxiv_2610_33506

/-! ### 1. Discrete continuum family in $Q_p(\mathbb{R}, Y)$ and $hl, hd, s$ on
$Q_p(\mathbb{R}, \mathbb{R})$ -/

section DiscreteIntervalIndicators

/-- For $y_0, y_1 \in Y$ and $a \in \mathbb{R}$, the quasicontinuous step function
$f_a : \mathbb{R} \to Y$ taking value $y_1$ on $[a, a + 1]$ and $y_0$ outside $[a, a + 1]$. -/
@[expose] noncomputable def intervalIndicatorQp {Y : Type u} [TopologicalSpace Y]
    (y₀ y₁ : Y) (a : ℝ) : PointwiseQuasicontinuousMap ℝ Y :=
  PointwiseQuasicontinuousMap.ofQuasicontinuousMap
    ⟨fun t ↦ if t ∈ Set.Icc a (a + 1) then y₁ else y₀, by
      refine sufficient_quasicontinuous fun t ↦ ?_
      by_cases ht : t ∈ Set.Icc a (a + 1)
      · refine ⟨Set.Ioo a (a + 1), isOpen_Ioo, ?_, fun s hs ↦ ?_⟩
        · rw [closure_Ioo (by linarith : a ≠ a + 1)]
          exact ht
        · have hsIcc : s ∈ Set.Icc a (a + 1) := ⟨hs.1.le, hs.2.le⟩
          rw [ite_eq_left hsIcc, ite_eq_left ht]
      · refine ⟨(Set.Icc a (a + 1))ᶜ, isClosed_Icc.isOpen_compl, subset_closure ht,
          fun s hs ↦ ?_⟩
        rw [ite_eq_right hs, ite_eq_right ht]⟩

@[simp, grind =] theorem intervalIndicatorQp_apply {Y : Type u} [TopologicalSpace Y]
    (y₀ y₁ : Y) (a t : ℝ) :
    intervalIndicatorQp y₀ y₁ a t = if t ∈ Set.Icc a (a + 1) then y₁ else y₀ := rfl

/-- Evaluation of `intervalIndicatorQp y₀ y₁ a` inside $[a, a + 1]$. -/
theorem intervalIndicatorQp_apply_of_mem {Y : Type u} [TopologicalSpace Y]
    {y₀ y₁ : Y} {a t : ℝ} (ht : t ∈ Set.Icc a (a + 1)) :
    intervalIndicatorQp y₀ y₁ a t = y₁ := by
  rw [intervalIndicatorQp_apply, ite_eq_left ht]

/-- Evaluation of `intervalIndicatorQp y₀ y₁ a` outside $[a, a + 1]$. -/
theorem intervalIndicatorQp_apply_of_notMem {Y : Type u} [TopologicalSpace Y]
    {y₀ y₁ : Y} {a t : ℝ} (ht : t ∉ Set.Icc a (a + 1)) :
    intervalIndicatorQp y₀ y₁ a t = y₀ := by
  rw [intervalIndicatorQp_apply, ite_eq_right ht]

/-- When $y_0 \ne y_1$, the map $a \mapsto \mathrm{intervalIndicatorQp}\,y_0\,y_1\,a$ is
injective. -/
theorem intervalIndicatorQp_injective {Y : Type u} [TopologicalSpace Y]
    {y₀ y₁ : Y} (hne : y₀ ≠ y₁) :
    Function.Injective (intervalIndicatorQp y₀ y₁) := by
  intro a b hab
  by_contra hne_ab
  rcases lt_or_gt_of_ne hne_ab with hlt | hgt
  · have hfa : intervalIndicatorQp y₀ y₁ a a = y₁ :=
      intervalIndicatorQp_apply_of_mem ⟨le_rfl, by linarith⟩
    have hfb : intervalIndicatorQp y₀ y₁ b a = y₀ :=
      intervalIndicatorQp_apply_of_notMem fun hm ↦ not_le_of_gt hlt hm.1
    have heq : intervalIndicatorQp y₀ y₁ a a = intervalIndicatorQp y₀ y₁ b a :=
      DFunLike.congr_fun hab a
    exact hne (hfb.symm.trans (heq.symm.trans hfa))
  · have hfb : intervalIndicatorQp y₀ y₁ b b = y₁ :=
      intervalIndicatorQp_apply_of_mem ⟨le_rfl, by linarith⟩
    have hfa : intervalIndicatorQp y₀ y₁ a b = y₀ :=
      intervalIndicatorQp_apply_of_notMem fun hm ↦ not_le_of_gt hgt hm.1
    have heq : intervalIndicatorQp y₀ y₁ a b = intervalIndicatorQp y₀ y₁ b b :=
      DFunLike.congr_fun hab b
    exact hne (hfa.symm.trans (heq.trans hfb))

/-- Each point $f_a$ ($a \in \mathbb{R}$) is isolated in the range of
`intervalIndicatorQp y₀ y₁` inside $Q_p(\mathbb{R}, Y)$ whenever $Y$ is $T_1$ and $y_0 \ne y_1$. -/
theorem isolated_intervalIndicatorQp {Y : Type u} [TopologicalSpace Y] [T1Space Y]
    {y₀ y₁ : Y} (hne : y₀ ≠ y₁) (a : ℝ) :
    ∃ N : Set (PointwiseQuasicontinuousMap ℝ Y),
      IsOpen N ∧ intervalIndicatorQp y₀ y₁ a ∈ N ∧
        ∀ b : ℝ, intervalIndicatorQp y₀ y₁ b ∈ N → b = a := by
  let V : Set Y := ({y₀} : Set Y)ᶜ
  have hVo : IsOpen V := isClosed_singleton.isOpen_compl
  have hy₁V : y₁ ∈ V := fun h ↦ hne (Set.mem_singleton_iff.mp h).symm
  let N : Set (PointwiseQuasicontinuousMap ℝ Y) :=
    PointwiseQuasicontinuousMap.subbaseSet a V ∩
      PointwiseQuasicontinuousMap.subbaseSet (a + 1) V
  refine ⟨N, (PointwiseQuasicontinuousMap.isOpen_subbaseSet hVo).inter
      (PointwiseQuasicontinuousMap.isOpen_subbaseSet hVo), ⟨?_, ?_⟩, fun b hb ↦ ?_⟩
  · rw [PointwiseQuasicontinuousMap.mem_subbaseSet,
      intervalIndicatorQp_apply_of_mem ⟨le_rfl, by linarith⟩]
    exact hy₁V
  · rw [PointwiseQuasicontinuousMap.mem_subbaseSet,
      intervalIndicatorQp_apply_of_mem ⟨by linarith, le_rfl⟩]
    exact hy₁V
  · have hba : intervalIndicatorQp y₀ y₁ b a ∈ V :=
      (PointwiseQuasicontinuousMap.mem_subbaseSet).mp hb.1
    have hba1 : intervalIndicatorQp y₀ y₁ b (a + 1) ∈ V :=
      (PointwiseQuasicontinuousMap.mem_subbaseSet).mp hb.2
    have haIcc : a ∈ Set.Icc b (b + 1) := by
      by_contra hnot
      rw [intervalIndicatorQp_apply_of_notMem hnot] at hba
      exact hba (Set.mem_singleton y₀)
    have ha1Icc : a + 1 ∈ Set.Icc b (b + 1) := by
      by_contra hnot
      rw [intervalIndicatorQp_apply_of_notMem hnot] at hba1
      exact hba1 (Set.mem_singleton y₀)
    linarith [haIcc.1, ha1Icc.2]

/-- The family $\{f_a : a \in \mathbb{R}\}$ is a discrete subspace of $Q_p(\mathbb{R}, Y)$ for
every $T_1$ space $Y$ and distinct $y_0, y_1 \in Y$. -/
theorem discreteTopology_range_intervalIndicatorQp {Y : Type u} [TopologicalSpace Y] [T1Space Y]
    {y₀ y₁ : Y} (hne : y₀ ≠ y₁) :
    DiscreteTopology ↥(Set.range (intervalIndicatorQp y₀ y₁)) := by
  rw [discreteTopology_subtype_iff_exists_isOpen]
  rintro ⟨_, a, rfl⟩
  obtain ⟨N, hNo, haN, hisol⟩ := isolated_intervalIndicatorQp hne a
  refine ⟨N, hNo, haN, ?_⟩
  rintro _ ⟨hgN, b, rfl⟩
  rw [hisol b hgN]
  exact Set.mem_singleton _

/-- When $y_0 \ne y_1$, the range of `intervalIndicatorQp y₀ y₁` has cardinality
$\mathrm{lift}\,\mathfrak{c}$. -/
theorem mk_range_intervalIndicatorQp {Y : Type u} [TopologicalSpace Y]
    {y₀ y₁ : Y} (hne : y₀ ≠ y₁) :
    #(Set.range (intervalIndicatorQp y₀ y₁)) = Cardinal.lift.{u} Cardinal.continuum := by
  have he : ℝ ≃ ↥(Set.range (intervalIndicatorQp y₀ y₁)) :=
    Equiv.ofInjective (intervalIndicatorQp y₀ y₁) (intervalIndicatorQp_injective hne)
  have hlift : Cardinal.lift.{u} #ℝ = Cardinal.lift.{0} #(Set.range (intervalIndicatorQp y₀ y₁)) :=
    Cardinal.lift_mk_eq'.mpr ⟨he⟩
  simpa [Cardinal.mk_real] using hlift.symm

/-- For any discrete topological space $X$, the Lindelöf degree $l(X)$ equals $\#X$. -/
theorem lindelofDegree_eq_card_of_discreteTopology (X : Type u) [TopologicalSpace X]
    [DiscreteTopology X] : lindelofDegree X = #X := by
  refine le_antisymm ?_ ?_
  · rw [lindelofDegree_le_iff]
    intro 𝒰 h𝒰
    choose U hU𝒰 hxU using fun x : X ↦ h𝒰.exists_mem x
    refine ⟨Set.range U, by rintro _ ⟨x, rfl⟩; exact hU𝒰 x, Cardinal.mk_range_le, ?_⟩
    ext x
    simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
    exact ⟨x, hxU x⟩
  · let 𝒰 : Set (Set X) := Set.range fun x : X ↦ ({x} : Set X)
    have h𝒰 : 𝒰.IsOpenCover := ⟨by rintro _ ⟨x, rfl⟩; exact isOpen_discrete _, by
      ext x
      simp only [𝒰, Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_singleton_iff,
        Set.mem_univ, iff_true]
      exact ⟨x, rfl⟩⟩
    obtain ⟨𝒱, h𝒱sub, h𝒱card, h𝒱univ⟩ := lindelofDegree_spec h𝒰
    have hmem : ∀ x : X, ({x} : Set X) ∈ 𝒱 := fun x ↦ by
      obtain ⟨V, hV𝒱, hxV⟩ := Set.mem_sUnion.mp (h𝒱univ.symm ▸ Set.mem_univ x)
      obtain ⟨y, rfl⟩ := h𝒱sub hV𝒱
      exact Set.mem_singleton_iff.mp hxV ▸ hV𝒱
    exact (Cardinal.mk_le_of_injective (f := fun x : X ↦ (⟨{x}, hmem x⟩ : ↥𝒱))
      fun _ _ h ↦ Set.singleton_injective (congrArg Subtype.val h)).trans h𝒱card

/-- The discrete subspace $\{f_a : a \in \mathbb{R}\} \subseteq Q_p(\mathbb{R}, Y)$ has
Lindelöf number $\mathrm{lift}\,\mathfrak{c}$. -/
theorem lindelofNum_range_intervalIndicatorQp {Y : Type u} [TopologicalSpace Y] [T1Space Y]
    {y₀ y₁ : Y} (hne : y₀ ≠ y₁) :
    lindelofNum ↥(Set.range (intervalIndicatorQp y₀ y₁)) =
      Cardinal.lift.{u} Cardinal.continuum := by
  have hdisc := discreteTopology_range_intervalIndicatorQp hne
  have hcard := mk_range_intervalIndicatorQp (y₀ := y₀) (y₁ := y₁) hne
  rw [lindelofNum_eq_max, lindelofDegree_eq_card_of_discreteTopology, hcard,
    Cardinal.lift_continuum]
  exact max_eq_right Cardinal.aleph0_le_continuum

/-- For any nontrivial $T_1$ space $Y$, $\mathrm{lift}\,\mathfrak{c} \le s(Q_p(\mathbb{R}, Y))$. -/
theorem continuum_le_spreadCard_pointwiseQuasicontinuousMap_real (Y : Type u)
    [TopologicalSpace Y] [Nontrivial Y] [T1Space Y] :
    Cardinal.lift.{u} Cardinal.continuum ≤ spreadCard (PointwiseQuasicontinuousMap ℝ Y) := by
  obtain ⟨y₀, y₁, hne⟩ := exists_pair_ne Y
  rw [← mk_range_intervalIndicatorQp (y₀ := y₀) (y₁ := y₁) hne, spreadCard_eq_max]
  exact (card_le_topologicalSpread_of_discreteTopology
    (discreteTopology_range_intervalIndicatorQp hne)).trans (le_max_right _ _)

/-- For any nontrivial $T_1$ space $Y$, $\mathrm{lift}\,\mathfrak{c} \le hd(Q_p(\mathbb{R}, Y))$. -/
theorem continuum_le_hereditaryDensityCard_pointwiseQuasicontinuousMap_real (Y : Type u)
    [TopologicalSpace Y] [Nontrivial Y] [T1Space Y] :
    Cardinal.lift.{u} Cardinal.continuum ≤
      hereditaryDensityCard (PointwiseQuasicontinuousMap ℝ Y) :=
  (continuum_le_spreadCard_pointwiseQuasicontinuousMap_real Y).trans
    spreadCard_le_hereditaryDensityCard

/-- For any nontrivial $T_1$ space $Y$, $\mathrm{lift}\,\mathfrak{c} \le hl(Q_p(\mathbb{R}, Y))$. -/
theorem continuum_le_hereditaryLindelofNum_pointwiseQuasicontinuousMap_real (Y : Type u)
    [TopologicalSpace Y] [Nontrivial Y] [T1Space Y] :
    Cardinal.lift.{u} Cardinal.continuum ≤
      hereditaryLindelofNum (PointwiseQuasicontinuousMap ℝ Y) :=
  (continuum_le_spreadCard_pointwiseQuasicontinuousMap_real Y).trans
    spreadCard_le_hereditaryLindelofNum

/-- Strict separation $hl(\mathbb{R}) = \aleph_0 < \mathfrak{c} \le hd(Q_p(\mathbb{R}, Y))$ for
every nontrivial $T_1$ space $Y : \mathrm{Type}$. -/
theorem hereditaryLindelofNum_real_lt_hereditaryDensityCard_qp (Y : Type)
    [TopologicalSpace Y] [Nontrivial Y] [T1Space Y] :
    hereditaryLindelofNum ℝ < hereditaryDensityCard (PointwiseQuasicontinuousMap ℝ Y) := by
  rw [hereditaryLindelofNum_real]
  exact Cardinal.aleph0_lt_continuum.trans_le
    (by simpa using continuum_le_hereditaryDensityCard_pointwiseQuasicontinuousMap_real Y)

/-- Strict separation $hd(\mathbb{R}) = \aleph_0 < \mathfrak{c} \le hl(Q_p(\mathbb{R}, Y))$ for
every nontrivial $T_1$ space $Y : \mathrm{Type}$. -/
theorem hereditaryDensityCard_real_lt_hereditaryLindelofNum_qp (Y : Type)
    [TopologicalSpace Y] [Nontrivial Y] [T1Space Y] :
    hereditaryDensityCard ℝ < hereditaryLindelofNum (PointwiseQuasicontinuousMap ℝ Y) := by
  rw [hereditaryDensityCard_real]
  exact Cardinal.aleph0_lt_continuum.trans_le
    (by simpa using continuum_le_hereditaryLindelofNum_pointwiseQuasicontinuousMap_real Y)

/-- Exact evaluation $s(Q_p(\mathbb{R}, \mathbb{R})) = \mathfrak{c}$. -/
theorem spreadCard_pointwiseQuasicontinuousMap_real :
    spreadCard (PointwiseQuasicontinuousMap ℝ ℝ) = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · exact (spreadCard_le_hereditaryDensityCard.trans
      hereditaryDensityCard_le_weightCard).trans_eq weightCard_pointwiseQuasicontinuousMap_real
  · simpa using continuum_le_spreadCard_pointwiseQuasicontinuousMap_real ℝ

/-- Exact evaluation $hd(Q_p(\mathbb{R}, \mathbb{R})) = \mathfrak{c}$. -/
theorem hereditaryDensityCard_pointwiseQuasicontinuousMap_real :
    hereditaryDensityCard (PointwiseQuasicontinuousMap ℝ ℝ) = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · exact hereditaryDensityCard_le_weightCard.trans_eq weightCard_pointwiseQuasicontinuousMap_real
  · simpa using continuum_le_hereditaryDensityCard_pointwiseQuasicontinuousMap_real ℝ

/-- Exact evaluation $hl(Q_p(\mathbb{R}, \mathbb{R})) = \mathfrak{c}$. -/
theorem hereditaryLindelofNum_pointwiseQuasicontinuousMap_real :
    hereditaryLindelofNum (PointwiseQuasicontinuousMap ℝ ℝ) = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · exact hereditaryLindelofNum_le_weightCard.trans_eq weightCard_pointwiseQuasicontinuousMap_real
  · simpa using continuum_le_hereditaryLindelofNum_pointwiseQuasicontinuousMap_real ℝ

/-- Strict separation $c(\mathbb{R}) = \aleph_0 < \mathfrak{c} = s(Q_p(\mathbb{R}, \mathbb{R}))$. -/
theorem cellularityCard_real_lt_spreadCard_pointwiseQuasicontinuousMap_real :
    cellularityCard ℝ < spreadCard (PointwiseQuasicontinuousMap ℝ ℝ) := by
  rw [cellularityCard_real, spreadCard_pointwiseQuasicontinuousMap_real]
  exact Cardinal.aleph0_lt_continuum

/-- General strict separation $c(\mathbb{R}) < s(Q_p(\mathbb{R}, Y))$ for every nontrivial
$T_1$ space $Y : \mathrm{Type}$. -/
theorem cellularityCard_real_lt_spreadCard_qp (Y : Type) [TopologicalSpace Y]
    [Nontrivial Y] [T1Space Y] :
    cellularityCard ℝ < spreadCard (PointwiseQuasicontinuousMap ℝ Y) := by
  rw [cellularityCard_real]
  exact Cardinal.aleph0_lt_continuum.trans_le
    (by simpa using continuum_le_spreadCard_pointwiseQuasicontinuousMap_real Y)

end DiscreteIntervalIndicators

/-! ### 2. Lindelöf $Q_p(D \oplus S, \{0, 1\})$ over uncountable $D \oplus S$ -/

section ConvergentReciprocalAndSumExample

/-- The convergent sequence subspace
$S = \{0\} \cup \{1 / m \mid m \in \mathbb{N}^+\} \subseteq \mathbb{R}$,
indexed over $m \in \mathbb{N}$ via $m \mapsto 1 / (m + 1)$. -/
@[expose] noncomputable def convergentReciprocalSet : Set ℝ :=
  {0} ∪ Set.range (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1))

theorem convergentReciprocalSet_def :
    convergentReciprocalSet = {0} ∪ Set.range (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) := rfl

@[simp, grind =] theorem mem_convergentReciprocalSet_iff {x : ℝ} :
    x ∈ convergentReciprocalSet ↔ x = 0 ∨ ∃ m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) = x :=
  Iff.rfl

/-- The subset $S = \{0\} \cup \{1/m : m \in \mathbb{N}^+\} \subseteq \mathbb{R}$ is compact. -/
theorem isCompact_convergentReciprocalSet : IsCompact convergentReciprocalSet := by
  classical
  refine isCompact_iff_finite_subcover.mpr fun {ι} U hUo hUcov ↦ ?_
  have h0cov : (0 : ℝ) ∈ ⋃ i : ι, U i := hUcov (Or.inl rfl)
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp h0cov
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ((hUo i₀).mem_nhds hi₀)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  have hterm : ∀ m : ℕ, ∃ i : ι, (1 : ℝ) / ((m : ℝ) + 1) ∈ U i := fun m ↦
    Set.mem_iUnion.mp (hUcov (Or.inr ⟨m, rfl⟩))
  choose g hg using hterm
  refine ⟨insert i₀ ((Finset.range N).image g), ?_⟩
  intro x hx
  rcases mem_convergentReciprocalSet_iff.mp hx with rfl | ⟨m, rfl⟩
  · exact Set.mem_biUnion (Finset.mem_insert_self i₀ _) hi₀
  · by_cases hm : m < N
    · exact Set.mem_biUnion (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g
        (Finset.mem_range.mpr hm))) (hg m)
    · have hmge : N ≤ m := not_lt.mp hm
      have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hle : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hmge)
      have hmemBall : (1 : ℝ) / ((m : ℝ) + 1) ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (one_div_pos.mpr hpos)]
        exact hle.trans_lt hN
      exact Set.mem_biUnion (Finset.mem_insert_self i₀ _) (hball hmemBall)

/-- The subtype $S = \{0\} \cup \{1/m : m \in \mathbb{N}^+\}$ is compact. -/
theorem compactSpace_convergentReciprocalSet : CompactSpace ↥convergentReciprocalSet :=
  isCompact_iff_compactSpace.mp isCompact_convergentReciprocalSet

/-- The subtype $S = \{0\} \cup \{1/m : m \in \mathbb{N}^+\}$ is countable. -/
theorem countable_convergentReciprocalSet : Countable ↥convergentReciprocalSet :=
  ((Set.countable_singleton (0 : ℝ)).union (Set.countable_range _)).to_subtype

/-- The subtype $S = \{0\} \cup \{1/m : m \in \mathbb{N}^+\}$ is infinite. -/
theorem infinite_convergentReciprocalSet : Infinite ↥convergentReciprocalSet := by
  refine Infinite.of_injective
    (fun m : ℕ ↦ (⟨(1 : ℝ) / ((m : ℝ) + 1), Or.inr ⟨m, rfl⟩⟩ : ↥convergentReciprocalSet)) ?_
  intro m₁ m₂ heq
  have hval : (1 : ℝ) / ((m₁ : ℝ) + 1) = 1 / ((m₂ : ℝ) + 1) := congrArg Subtype.val heq
  have hm₁ : (0 : ℝ) < (m₁ : ℝ) + 1 := by positivity
  have hm₂ : (0 : ℝ) < (m₂ : ℝ) + 1 := by positivity
  have hcast : (m₁ : ℝ) + 1 = (m₂ : ℝ) + 1 := by
    field_simp at hval
    linarith
  exact_mod_cast add_right_cancel hcast

/-- The disjoint union $D \oplus S$ of a discrete space $D$ and $S$ is regular. -/
theorem regularSpace_sum_discrete_convergentReciprocalSet (D : Type u)
    [TopologicalSpace D] [DiscreteTopology D] :
    RegularSpace (D ⊕ ↥convergentReciprocalSet) := by
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun x s hs ↦ ?_
  cases x with
  | inl d =>
    have hopen : IsOpen ({Sum.inl d} : Set (D ⊕ ↥convergentReciprocalSet)) := by
      rw [← Set.image_singleton]
      exact isOpenMap_inl {d} (isOpen_discrete _)
    exact ⟨{Sum.inl d}, hopen.mem_nhds rfl, isClosed_singleton,
      Set.singleton_subset_iff.mpr (mem_of_mem_nhds hs)⟩
  | inr y =>
    have hs' : Sum.inr ⁻¹' s ∈ 𝓝 y := continuous_inr.continuousAt hs
    obtain ⟨t, ht, htc, hts⟩ := exists_mem_nhds_isClosed_subset hs'
    refine ⟨Sum.inr '' t, ?_, ?_, Set.image_subset_iff.mpr hts⟩
    · rcases mem_nhds_iff.mp ht with ⟨u, hut, huo, hyu⟩
      exact mem_of_superset ((isOpenMap_inr u huo).mem_nhds ⟨y, hyu, rfl⟩)
        (Set.image_mono hut)
    · rw [← isOpen_compl_iff, isOpen_sum_iff]
      refine ⟨?_, ?_⟩
      · have heq : Sum.inl ⁻¹' (Sum.inr '' t : Set (D ⊕ ↥convergentReciprocalSet))ᶜ =
            Set.univ := by
          ext; simp
        exact heq ▸ isOpen_univ
      · have heq : Sum.inr ⁻¹' (Sum.inr '' t : Set (D ⊕ ↥convergentReciprocalSet))ᶜ =
            tᶜ := by
          ext z; simp
        exact heq ▸ htc.isOpen_compl

/-- The disjoint union $D \oplus S$ of a discrete space $D$ and $S$ is $T_1$. -/
theorem t1Space_sum_discrete_convergentReciprocalSet (D : Type u)
    [TopologicalSpace D] [DiscreteTopology D] :
    T1Space (D ⊕ ↥convergentReciprocalSet) :=
  inferInstance

/-- When $D$ is uncountable, $\#(D \oplus S) = \#D$. -/
theorem mk_sum_discrete_convergentReciprocalSet (D : Type u) [Uncountable D] :
    #(D ⊕ ↥convergentReciprocalSet) = #D := by
  have : Countable ↥convergentReciprocalSet := countable_convergentReciprocalSet
  have hS : Cardinal.lift.{u} #↥convergentReciprocalSet ≤ Cardinal.aleph0 :=
    Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0
  have hD : Cardinal.aleph0 ≤ #D := (Cardinal.aleph0_lt_mk_iff.mpr ‹Uncountable D›).le
  rw [Cardinal.mk_sum, Cardinal.lift_id']
  exact Cardinal.add_eq_left hD (hS.trans hD)

/-- For any discrete space $D$, the function space $Q_p(D \oplus S, \mathrm{Bool})$ is Lindelöf.
-/
theorem lindelofSpace_pointwiseQuasicontinuousMap_sum_discrete_convergentReciprocalSet
    (D : Type u) [TopologicalSpace D] [DiscreteTopology D] :
    LindelofSpace (PointwiseQuasicontinuousMap (D ⊕ ↥convergentReciprocalSet) Bool) := by
  have : CompactSpace (D → Bool) := Pi.compactSpace
  have hK : CompactSpace (PointwiseQuasicontinuousMap D Bool) :=
    (PointwiseQuasicontinuousMap.discreteHomeomorph D Bool).symm.compactSpace
  have : Countable ↥convergentReciprocalSet := countable_convergentReciprocalSet
  have hSw : weightCard (PointwiseQuasicontinuousMap ↥convergentReciprocalSet Bool) ≤
      Cardinal.aleph0 := by
    refine (weightCard_pointwiseQuasicontinuousMap_le ↥convergentReciprocalSet Bool).trans ?_
    simp
  have hSL_num : lindelofNum (PointwiseQuasicontinuousMap ↥convergentReciprocalSet Bool) =
      Cardinal.aleph0 :=
    le_antisymm (lindelofNum_le_weightCard.trans hSw) (aleph0_le_lindelofNum _)
  have hSL : LindelofSpace (PointwiseQuasicontinuousMap ↥convergentReciprocalSet Bool) :=
    (lindelofSpace_iff_lindelofNum_eq_aleph0 _).mpr hSL_num
  have hProd : LindelofSpace
      (PointwiseQuasicontinuousMap D Bool ×
        PointwiseQuasicontinuousMap ↥convergentReciprocalSet Bool) :=
    LindelofSpace.prod_of_compactSpace
  let e := (PointwiseQuasicontinuousMap.sumHomeomorph D ↥convergentReciprocalSet Bool).symm
  exact LindelofSpace.of_continuous_surjective e.continuous e.surjective

/-- For any discrete space $D$, $l(Q_p(D \oplus S, \mathrm{Bool})) = \aleph_0$. -/
theorem lindelofNum_pointwiseQuasicontinuousMap_sum_discrete_convergentReciprocalSet
    (D : Type u) [TopologicalSpace D] [DiscreteTopology D] :
    lindelofNum (PointwiseQuasicontinuousMap (D ⊕ ↥convergentReciprocalSet) Bool) =
      Cardinal.aleph0 :=
  (lindelofSpace_iff_lindelofNum_eq_aleph0 _).mp
    (lindelofSpace_pointwiseQuasicontinuousMap_sum_discrete_convergentReciprocalSet D)

/-- For any uncountable discrete space $D$, $X = D \oplus
S$ is regular $T_1$ with $\#X = \#D$, $Q_p(X, \mathrm{Bool})$ is Lindelöf, and
$l(Q_p(X, \mathrm{Bool})) = \aleph_0 < \#X$. -/
theorem lindelofNum_pointwiseQuasicontinuousMap_sum_discrete_convergentReciprocalSet_lt
    (D : Type u) [TopologicalSpace D] [DiscreteTopology D] [Uncountable D] :
    RegularSpace (D ⊕ ↥convergentReciprocalSet) ∧
      T1Space (D ⊕ ↥convergentReciprocalSet) ∧
      #(D ⊕ ↥convergentReciprocalSet) = #D ∧
      LindelofSpace (PointwiseQuasicontinuousMap (D ⊕ ↥convergentReciprocalSet) Bool) ∧
      lindelofNum (PointwiseQuasicontinuousMap (D ⊕ ↥convergentReciprocalSet) Bool) =
        Cardinal.aleph0 ∧
      lindelofNum (PointwiseQuasicontinuousMap (D ⊕ ↥convergentReciprocalSet) Bool) <
        #(D ⊕ ↥convergentReciprocalSet) := by
  have hl := lindelofNum_pointwiseQuasicontinuousMap_sum_discrete_convergentReciprocalSet D
  have hmk := mk_sum_discrete_convergentReciprocalSet D
  refine ⟨regularSpace_sum_discrete_convergentReciprocalSet D,
    t1Space_sum_discrete_convergentReciprocalSet D, hmk,
    lindelofSpace_pointwiseQuasicontinuousMap_sum_discrete_convergentReciprocalSet D, hl, ?_⟩
  rw [hl, hmk]
  exact Cardinal.aleph0_lt_mk_iff.mpr ‹Uncountable D›

/-- Concrete instantiation on discrete $\mathbb{R}$ (`WithTopology ℝ ⊥`):
$Q_p(\mathbb{R}_{\mathrm{disc}} \oplus S, \mathrm{Bool})$ is Lindelöf with
$l(Q_p(\mathbb{R}_{\mathrm{disc}} \oplus S, \mathrm{Bool})) = \aleph_0 <
\#(\mathbb{R}_{\mathrm{disc}} \oplus S)$. -/
theorem lindelofNum_qp_sum_discrete_real_convergentReciprocalSet :
    RegularSpace (WithTopology ℝ ⊥ ⊕ ↥convergentReciprocalSet) ∧
      T1Space (WithTopology ℝ ⊥ ⊕ ↥convergentReciprocalSet) ∧
      LindelofSpace
        (PointwiseQuasicontinuousMap (WithTopology ℝ ⊥ ⊕ ↥convergentReciprocalSet) Bool) ∧
      lindelofNum
          (PointwiseQuasicontinuousMap (WithTopology ℝ ⊥ ⊕ ↥convergentReciprocalSet) Bool) =
        Cardinal.aleph0 ∧
      lindelofNum
          (PointwiseQuasicontinuousMap (WithTopology ℝ ⊥ ⊕ ↥convergentReciprocalSet) Bool) <
        #(WithTopology ℝ ⊥ ⊕ ↥convergentReciprocalSet) := by
  have hdisc : DiscreteTopology (WithTopology ℝ ⊥) :=
    discreteTopology_iff_isOpen_singleton.mpr fun _ ↦ trivial
  have hunc : Uncountable (WithTopology ℝ ⊥) := by
    rw [← Cardinal.aleph0_lt_mk_iff]
    have hcard : #(WithTopology ℝ ⊥) = #ℝ := Cardinal.mk_congr
      { toFun := WithTopology.ofTopology (t := (⊥ : TopologicalSpace ℝ)),
        invFun := WithTopology.toTopology ⊥,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [hcard, Cardinal.mk_real]
    exact Cardinal.aleph0_lt_continuum
  obtain ⟨hreg, ht1, _, hl_sp, hl, hlt⟩ :=
    lindelofNum_pointwiseQuasicontinuousMap_sum_discrete_convergentReciprocalSet_lt
      (WithTopology ℝ ⊥)
  exact ⟨hreg, ht1, hl_sp, hl, hlt⟩

end ConvergentReciprocalAndSumExample

end Papers.arxiv_2610_33506
