module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jürgen Leiterer, "On continuous unitriangular matrices on R^2", arXiv:2611.22213 (v1),
https://arxiv.org/abs/2611.22213v1. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Papers.arxiv_2611_22213.Circle
public import Papers.arxiv_2611_22213.OmegaPartition

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Tietze

/-!
# Preparation Functions for Pairs $(a, b)$ on $\mathbb{C}$

Lean 4 formalization of Section 9 ("A preparation function for the pair $(a,b)$ on $\C$") of
Jürgen Leiterer, *On continuous unitriangular matrices on $\mathbb{R}^2$*
(`Sept2026.tex`, `arXiv:2611.22213v1`, lines 861–1378).

Given continuous functions $a, b : \mathbb{C} \to \mathbb{C}$ with no common zeros and the
associated $\Omega$-partition $\{t_j\}_{j \in \mathbb{N}}$, we define the partition circles
$\mathbb{T}_j$, the $b$-small subsets $\mathbb{T}_j^b$ and $\mathbb{T}_j^{bb}$, the open and
closed annuli $\mathbb{A}_j$ and $\overline{\mathbb{A}}_j$, the boundary wall $\mathbb{W}$ and
wall function $f_{\mathbb{W}}$, and construct a global preparation function $f : \mathbb{C} \to
\mathbb{C}$ for $(a, b)$ on $\mathbb{C}$.

## Main declarations

* `Complex.circlePart`, `Complex.circleBSet`, `Complex.circleBBSet`, `Complex.annulusOpen`,
  `Complex.annulusClosed`: the partition circles $\mathbb{T}_j$, subsets $\mathbb{T}_j^b$ and
  $\mathbb{T}_j^{bb}$, and open/closed annuli $\mathbb{A}_j$ and $\overline{\mathbb{A}}_j$.
* `Complex.norm_sub_zero_le_of_mem_annulusClosed_zero`,
  `Complex.norm_sub_radialProj_le_of_mem_annulusClosed`,
  `Complex.a_ne_zero_of_radialProj_mem_circleBSet`,
  `Complex.a_ne_zero_on_circleBBSet`,
  `Complex.a_ne_zero_on_annulusClosed_of_circleBSet_eq`,
  `Complex.a_ne_zero_on_circleBSet`,
  `Complex.b_ne_zero_of_radialProj_not_mem_circleBSet`,
  `Complex.b_ne_zero_on_annulusClosed_of_circleBSet_eq_empty`:
  radial oscillation bounds and nonvanishing of $a$ and $b$ on annuli and circles.
* `Complex.exists_continuousOn_annulusClosed_zero`,
  `Complex.exists_continuousOn_circlePart`,
  `Complex.wallSet`, `Complex.exists_wallFun`:
  construction of the continuous wall function $f_{\mathbb{W}}$ on
  $\mathbb{W} = \overline{\mathbb{A}}_0 \cup \bigcup_{j \ge 2} \mathbb{T}_j$.
* `Complex.IsPreparationOnAnnulus`,
  `Complex.add_mul_ne_zero_on_boundary_of_isPreparationOnAnnulus`,
  `Complex.exists_isPreparationOnAnnulus`:
  local preparation functions on $\overline{\mathbb{A}}_j$ extending $f_{\mathbb{W}}$ on
  $\mathbb{T}_j \cup \mathbb{T}_{j+1}$.
* `Complex.IsPreparationOnComplex`, `Complex.exists_isPreparationOnComplex`:
  existence of a global continuous preparation function $f : \mathbb{C} \to \mathbb{C}$ for
  $(a, b)$.

## Source correspondence

Source file: `Sept2026.tex` (`arXiv:2611.22213v1`), Section 9:

* Section 9 sets (lines 868–879): `Complex.circlePart`, `Complex.circleBSet`,
  `Complex.circleBBSet`, `Complex.annulusOpen`, `Complex.annulusClosed`.
* Lemma `\label{20.9.26}`: `Complex.norm_sub_zero_le_of_mem_annulusClosed_zero`.
* Lemma `\label{21.8.26}`: `Complex.norm_sub_radialProj_le_of_mem_annulusClosed`.
* Lemma `\label{10.9.266}`: `Complex.a_ne_zero_of_radialProj_mem_circleBSet`.
* Lemma `\label{9.11.26'}`: `Complex.a_ne_zero_on_circleBBSet`.
* Lemma `\label{10.11.26}`: `Complex.a_ne_zero_on_annulusClosed_of_circleBSet_eq`.
* Lemma `\label{30.9.2612''}`: `Complex.a_ne_zero_on_circleBSet`.
* Lemma `\label{13.7.26-}`: `Complex.b_ne_zero_of_radialProj_not_mem_circleBSet`.
* Corollary `\label{18.7.26*}`: `Complex.b_ne_zero_on_annulusClosed_of_circleBSet_eq_empty`.
* Lemma `\label{17.8.26-}`: `Complex.exists_continuousOn_annulusClosed_zero` (closing the
  case-split gap `3/4 * ε(t₁) < ‖b 0‖ < 3/4 * ε(0)` in the source proof via the threshold
  `5/8 * ε(t₁)`).
* Lemma `\label{8.11.2614}`: `Complex.exists_continuousOn_circlePart`.
* Definition `\label{9.11.26*}`: `Complex.wallSet`, `Complex.exists_wallFun`.
* Definition `\label{14.9.2618}`: `Complex.IsPreparationOnAnnulus`.
* Remark `\label{19.9.26+++}`: `Complex.add_mul_ne_zero_on_boundary_of_isPreparationOnAnnulus`.
* Lemma `\label{9.11.2616}`: `Complex.exists_isPreparationOnAnnulus`.
* Definition `\label{13.11.2616}`: `Complex.IsPreparationOnComplex`.
* Theorem `\label{13.11.2616--}`: `Complex.exists_isPreparationOnComplex`.

## Formalization Notes

None.
-/

public section

open Set Topology

namespace Complex

/-! ### Partition circles and annuli -/

section PartitionSets

/-- The `j`-th partition circle `T_j = {z : ℂ | ‖z‖ = omegaPart a b j}`. -/
noncomputable def circlePart (a b : ℂ → ℂ) (j : ℕ) : Set ℂ :=
  Metric.sphere 0 (omegaPart a b j)

/-- Unfolding lemma for `circlePart`. -/
theorem circlePart_def (a b : ℂ → ℂ) (j : ℕ) :
    circlePart a b j = Metric.sphere 0 (omegaPart a b j) := by
  rfl

@[simp, grind =]
theorem mem_circlePart {a b : ℂ → ℂ} {j : ℕ} {z : ℂ} :
    z ∈ circlePart a b j ↔ ‖z‖ = omegaPart a b j := by
  simp [circlePart_def]

/-- The closed subset `T_j^b = {z ∈ T_j | ‖b z‖ ≤ ε(t_j) / 2}`. -/
noncomputable def circleBSet (a b : ℂ → ℂ) (j : ℕ) : Set ℂ :=
  {z ∈ circlePart a b j | ‖b z‖ ≤ omegaEps a b (omegaPart a b j) / 2}

/-- Unfolding lemma for `circleBSet`. -/
theorem circleBSet_def (a b : ℂ → ℂ) (j : ℕ) :
    circleBSet a b j = {z ∈ circlePart a b j | ‖b z‖ ≤ omegaEps a b (omegaPart a b j) / 2} := by
  rfl

@[simp, grind =]
theorem mem_circleBSet {a b : ℂ → ℂ} {j : ℕ} {z : ℂ} :
    z ∈ circleBSet a b j ↔
      z ∈ circlePart a b j ∧ ‖b z‖ ≤ omegaEps a b (omegaPart a b j) / 2 :=
  Iff.rfl

/-- The subset `T_j^{bb} = {z ∈ T_j | 0 < j ∧ t_{j-1} * (z / ‖z‖) ∈ T_{j-1}^b}`. -/
noncomputable def circleBBSet (a b : ℂ → ℂ) (j : ℕ) : Set ℂ :=
  {z ∈ circlePart a b j |
    0 < j ∧ ((omegaPart a b (j - 1) : ℂ) * (z / (‖z‖ : ℂ))) ∈ circleBSet a b (j - 1)}

/-- Unfolding lemma for `circleBBSet`. -/
theorem circleBBSet_def (a b : ℂ → ℂ) (j : ℕ) :
    circleBBSet a b j = {z ∈ circlePart a b j |
      0 < j ∧ ((omegaPart a b (j - 1) : ℂ) * (z / (‖z‖ : ℂ))) ∈ circleBSet a b (j - 1)} := by
  rfl

@[simp, grind =]
theorem mem_circleBBSet {a b : ℂ → ℂ} {j : ℕ} {z : ℂ} :
    z ∈ circleBBSet a b j ↔ z ∈ circlePart a b j ∧ 0 < j ∧
      ((omegaPart a b (j - 1) : ℂ) * (z / (‖z‖ : ℂ))) ∈ circleBSet a b (j - 1) :=
  Iff.rfl

/-- The `j`-th open annulus `A_j` (`A_0 = B(0, t_1)` and `A_j = {t_j < ‖z‖ < t_{j+1}}` for
`j ≥ 1`). -/
noncomputable def annulusOpen (a b : ℂ → ℂ) : ℕ → Set ℂ
  | 0 => Metric.ball 0 (omegaPart a b 1)
  | j + 1 => {z : ℂ | omegaPart a b (j + 1) < ‖z‖ ∧ ‖z‖ < omegaPart a b (j + 2)}

/-- Unfolding lemma for `annulusOpen`. -/
theorem annulusOpen_def (a b : ℂ → ℂ) :
    annulusOpen a b = fun
      | 0 => Metric.ball 0 (omegaPart a b 1)
      | j + 1 => {z : ℂ | omegaPart a b (j + 1) < ‖z‖ ∧ ‖z‖ < omegaPart a b (j + 2)} := by
  rfl

@[simp, grind =]
theorem mem_annulusOpen_zero {a b : ℂ → ℂ} {z : ℂ} :
    z ∈ annulusOpen a b 0 ↔ ‖z‖ < omegaPart a b 1 := by
  simp [annulusOpen, Metric.mem_ball, dist_zero_right]

@[simp, grind =]
theorem mem_annulusOpen_succ {a b : ℂ → ℂ} {j : ℕ} {z : ℂ} :
    z ∈ annulusOpen a b (j + 1) ↔
      omegaPart a b (j + 1) < ‖z‖ ∧ ‖z‖ < omegaPart a b (j + 2) :=
  Iff.rfl

/-- The `j`-th closed annulus `overline{A}_j` (`overline{A}_0 = closedBall 0 t_1` and
`overline{A}_j = {t_j ≤ ‖z‖ ≤ t_{j+1}}` for `j ≥ 1`). -/
noncomputable def annulusClosed (a b : ℂ → ℂ) : ℕ → Set ℂ
  | 0 => Metric.closedBall 0 (omegaPart a b 1)
  | j + 1 => {z : ℂ | omegaPart a b (j + 1) ≤ ‖z‖ ∧ ‖z‖ ≤ omegaPart a b (j + 2)}

/-- Unfolding lemma for `annulusClosed`. -/
theorem annulusClosed_def (a b : ℂ → ℂ) :
    annulusClosed a b = fun
      | 0 => Metric.closedBall 0 (omegaPart a b 1)
      | j + 1 => {z : ℂ | omegaPart a b (j + 1) ≤ ‖z‖ ∧ ‖z‖ ≤ omegaPart a b (j + 2)} := by
  rfl

@[simp, grind =]
theorem mem_annulusClosed_zero {a b : ℂ → ℂ} {z : ℂ} :
    z ∈ annulusClosed a b 0 ↔ ‖z‖ ≤ omegaPart a b 1 := by
  simp [annulusClosed, Metric.mem_closedBall, dist_zero_right]

@[simp, grind =]
theorem mem_annulusClosed_succ {a b : ℂ → ℂ} {j : ℕ} {z : ℂ} :
    z ∈ annulusClosed a b (j + 1) ↔
      omegaPart a b (j + 1) ≤ ‖z‖ ∧ ‖z‖ ≤ omegaPart a b (j + 2) :=
  Iff.rfl

theorem mem_annulusClosed_of_pos {a b : ℂ → ℂ} {j : ℕ} (hj : 0 < j) {z : ℂ} :
    z ∈ annulusClosed a b j ↔ omegaPart a b j ≤ ‖z‖ ∧ ‖z‖ ≤ omegaPart a b (j + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact mem_annulusClosed_succ

theorem mem_annulusOpen_of_pos {a b : ℂ → ℂ} {j : ℕ} (hj : 0 < j) {z : ℂ} :
    z ∈ annulusOpen a b j ↔ omegaPart a b j < ‖z‖ ∧ ‖z‖ < omegaPart a b (j + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact mem_annulusOpen_succ

theorem isClosed_circlePart (a b : ℂ → ℂ) (j : ℕ) : IsClosed (circlePart a b j) :=
  Metric.isClosed_sphere

theorem circleBSet_subset_circlePart (a b : ℂ → ℂ) (j : ℕ) :
    circleBSet a b j ⊆ circlePart a b j :=
  fun _ hz ↦ hz.1

theorem circleBBSet_subset_circlePart (a b : ℂ → ℂ) (j : ℕ) :
    circleBBSet a b j ⊆ circlePart a b j :=
  fun _ hz ↦ hz.1

@[simp, grind =]
theorem circleBBSet_zero (a b : ℂ → ℂ) : circleBBSet a b 0 = ∅ := by
  ext z
  simp

theorem isClosed_circleBSet (a : ℂ → ℂ) {b : ℂ → ℂ} (hb : Continuous b) (j : ℕ) :
    IsClosed (circleBSet a b j) :=
  (isClosed_circlePart a b j).inter (isClosed_le hb.norm continuous_const)

theorem isClosed_circleBBSet (a : ℂ → ℂ) {b : ℂ → ℂ} (hb : Continuous b) (j : ℕ) :
    IsClosed (circleBBSet a b j) := by
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · by_cases ht : omegaPart a b j = 0
    · have hsub : (circleBBSet a b j).Subsingleton := by
        intro x hx y hy
        have hx0 : x = 0 := by simpa [ht] using hx.1
        have hy0 : y = 0 := by simpa [ht] using hy.1
        rw [hx0, hy0]
      exact hsub.finite.isClosed
    · let proj : ℂ → ℂ := fun z ↦ (omegaPart a b (j - 1) : ℂ) * (z / (‖z‖ : ℂ))
      have hproj : ContinuousOn proj (circlePart a b j) := by
        refine continuousOn_const.mul
          (continuousOn_id.div (continuous_ofReal.comp continuous_norm).continuousOn ?_)
        intro z hz
        have hnz : ‖z‖ = omegaPart a b j := mem_circlePart.mp hz
        exact ofReal_ne_zero.mpr (hnz ▸ ht)
      have hpre : circleBBSet a b j =
          circlePart a b j ∩ {z | proj z ∈ circleBSet a b (j - 1)} := by
        ext z
        simp [mem_circleBBSet, Nat.pos_of_ne_zero hj, proj]
      rw [hpre]
      exact hproj.preimage_isClosed_of_isClosed (isClosed_circlePart a b j)
        (isClosed_circleBSet a hb (j - 1))

theorem isOpen_annulusOpen (a b : ℂ → ℂ) : ∀ j : ℕ, IsOpen (annulusOpen a b j)
  | 0 => Metric.isOpen_ball
  | _ + 1 => (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)

theorem isClosed_annulusClosed (a b : ℂ → ℂ) : ∀ j : ℕ, IsClosed (annulusClosed a b j)
  | 0 => Metric.isClosed_closedBall
  | _ + 1 => (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)

theorem annulusOpen_subset_annulusClosed (a b : ℂ → ℂ) :
    ∀ j : ℕ, annulusOpen a b j ⊆ annulusClosed a b j
  | 0 => Metric.ball_subset_closedBall
  | _ + 1 => fun _ ⟨h₁, h₂⟩ ↦ ⟨h₁.le, h₂.le⟩

theorem monotone_omegaPart (a b : ℂ → ℂ) : Monotone (omegaPart a b) :=
  monotone_nat_of_le_succ fun j ↦ by
    rw [omegaPart_succ]
    exact le_add_of_nonneg_right (omegaStep_nonneg a b _)

theorem annulusOpen_pairwise_disjoint (a b : ℂ → ℂ) :
    Pairwise (fun i j ↦ Disjoint (annulusOpen a b i) (annulusOpen a b j)) := by
  have hlt : ∀ {i j : ℕ}, i < j → Disjoint (annulusOpen a b i) (annulusOpen a b j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hij)
    rw [mem_annulusOpen_succ] at hzj
    rcases i with _ | m
    · rw [mem_annulusOpen_zero] at hzi
      have hle : omegaPart a b 1 ≤ omegaPart a b (k + 1) := monotone_omegaPart a b (by omega)
      linarith
    · rw [mem_annulusOpen_succ] at hzi
      have hle : omegaPart a b (m + 2) ≤ omegaPart a b (k + 1) :=
        monotone_omegaPart a b (by omega)
      linarith
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt h
  · exact (hlt h).symm

theorem circlePart_one_subset_annulusClosed_zero (a b : ℂ → ℂ) :
    circlePart a b 1 ⊆ annulusClosed a b 0 := by
  intro z hz
  rw [mem_circlePart] at hz
  rw [mem_annulusClosed_zero, hz]

theorem circlePart_subset_annulusClosed (a b : ℂ → ℂ) {j : ℕ} (hj : 0 < j) :
    circlePart a b j ⊆ annulusClosed a b j := by
  intro z hz
  rw [mem_circlePart] at hz
  rw [mem_annulusClosed_of_pos hj, hz]
  exact ⟨le_rfl, monotone_omegaPart a b (Nat.le_succ j)⟩

theorem circlePart_succ_subset_annulusClosed (a b : ℂ → ℂ) (j : ℕ) :
    circlePart a b (j + 1) ⊆ annulusClosed a b j := by
  rcases j with _ | k
  · exact circlePart_one_subset_annulusClosed_zero a b
  · intro z hz
    rw [mem_circlePart] at hz
    rw [mem_annulusClosed_succ, hz]
    exact ⟨monotone_omegaPart a b (Nat.le_succ _), le_rfl⟩

theorem annulusClosed_zero_sdiff_circlePart_one (a b : ℂ → ℂ) :
    annulusClosed a b 0 \ circlePart a b 1 = annulusOpen a b 0 := by
  ext z
  simp only [Set.mem_sdiff, mem_annulusClosed_zero, mem_circlePart, mem_annulusOpen_zero]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ lt_of_le_of_ne h₁ h₂, fun h ↦ ⟨h.le, h.ne⟩⟩

theorem annulusClosed_sdiff_circlePart_union {a b : ℂ → ℂ} {j : ℕ} (hj : 0 < j) :
    annulusClosed a b j \ (circlePart a b j ∪ circlePart a b (j + 1)) = annulusOpen a b j := by
  ext z
  simp only [Set.mem_sdiff, Set.mem_union, mem_annulusClosed_of_pos hj, mem_circlePart,
    mem_annulusOpen_of_pos hj, not_or]
  exact ⟨fun ⟨⟨h₁, h₂⟩, hne₁, hne₂⟩ ↦ ⟨lt_of_le_of_ne h₁ (Ne.symm hne₁), lt_of_le_of_ne h₂ hne₂⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨⟨h₁.le, h₂.le⟩, h₁.ne', h₂.ne⟩⟩

theorem iUnion_annulusClosed_eq_univ {a b : ℂ → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅) :
    ⋃ j : ℕ, annulusClosed a b j = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun z ↦ Set.mem_iUnion.mpr ?_
  have htend := (tendsto_omegaPart_atTop ha hb hab).eventually_ge_atTop ‖z‖
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp htend
  let P : ℕ → Prop := fun j ↦ ‖z‖ ≤ omegaPart a b j
  have hex : ∃ j, P j := ⟨N, hN N le_rfl⟩
  classical
  let m : ℕ := Nat.find hex
  have hm : ‖z‖ ≤ omegaPart a b m := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · refine ⟨0, mem_annulusClosed_zero.mpr ?_⟩
    have hz0 : ‖z‖ = 0 := le_antisymm (by simpa [hm0] using hm) (norm_nonneg z)
    rw [hz0]
    exact omegaPart_nonneg a b 1
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hmpos) with hm1 | _
    · have hm1' : m = 1 := hm1.symm
      exact ⟨0, mem_annulusClosed_zero.mpr (hm1' ▸ hm)⟩
    · refine ⟨m - 1, ?_⟩
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - 1 ≠ 0)
      have hk_lt : k + 1 < m := by omega
      have hnot : ¬ ‖z‖ ≤ omegaPart a b (k + 1) := Nat.find_min hex hk_lt
      have hm_eq : m = k + 2 := by omega
      rw [show m - 1 = k + 1 by omega, mem_annulusClosed_succ]
      exact ⟨(lt_of_not_ge hnot).le, hm_eq ▸ hm⟩

theorem locallyFinite_annulusClosed {a b : ℂ → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅) :
    LocallyFinite (annulusClosed a b) := by
  intro z
  have htend := (tendsto_omegaPart_atTop ha hb hab).eventually_gt_atTop (‖z‖ + 1)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp htend
  refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z one_pos, ?_⟩
  refine (Set.finite_Iic N).subset ?_
  intro j hj
  rw [Set.mem_Iic]
  by_contra! hNj
  obtain ⟨w, hwA, hwB⟩ := hj
  have hw_norm : ‖w‖ < ‖z‖ + 1 := by
    have hdist : ‖w - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hwB
    have htri : ‖w‖ ≤ ‖w - z‖ + ‖z‖ := by
      calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
    linarith
  have hj_pos : 0 < j := by omega
  have hle : omegaPart a b j ≤ ‖w‖ := (mem_annulusClosed_of_pos hj_pos).mp hwA |>.1
  have hgt : ‖z‖ + 1 < omegaPart a b j := hN j hNj.le
  linarith

private lemma radialProj_mem_circlePart {a b : ℂ → ℂ} {j : ℕ} (ht : 0 < omegaPart a b j)
    {z : ℂ} (hz : z ≠ 0) :
    ((omegaPart a b j : ℂ) * (z / (‖z‖ : ℂ))) ∈ circlePart a b j := by
  rw [mem_circlePart, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (norm_nonneg z),
    div_self (norm_ne_zero_iff.mpr hz), mul_one]

end PartitionSets

/-! ### Radial oscillation estimates and nonvanishing lemmas (Lemmas 9.1–9.8) -/

section RadialEstimates

/-- Lemma `\label{20.9.26}`: for `z ∈ annulusClosed a b 0`, both `‖a z - a 0‖` and
`‖b z - b 0‖` are at most `omegaEps a b (omegaPart a b 1) / 16`. -/
theorem norm_sub_zero_le_of_mem_annulusClosed_zero {a b : ℂ → ℂ}
    (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅)
    {z : ℂ} (hz : z ∈ annulusClosed a b 0) :
    ‖a z - a 0‖ ≤ omegaEps a b (omegaPart a b 1) / 16 ∧
      ‖b z - b 0‖ ≤ omegaEps a b (omegaPart a b 1) / 16 := by
  have ht1_pos : 0 < omegaPart a b 1 := omegaPart_one_pos ha hb hab
  have ht1_le : omegaPart a b 1 ≤ 1 := omegaPart_one_le_one a b
  have hmem : omegaPart a b 1 ∈ omegaSet a b 1 := by
    simpa [omegaPart_succ, omegaPart_zero] using omegaStep_mem_omegaSet ha hb hab zero_le_one
  have hz1 : z ∈ Metric.closedBall (0 : ℂ) 1 :=
    Metric.closedBall_subset_closedBall ht1_le hz
  have h01 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 :=
    Metric.mem_closedBall_self zero_le_one
  have hnorm : ‖z - 0‖ ≤ omegaPart a b 1 := by
    simpa [mem_annulusClosed_zero] using hz
  have hbound := (mem_omegaSet_iff.mp hmem).2 z hz1 0 h01 hnorm
  have heps : omegaEps a b 1 / 16 ≤ omegaEps a b (omegaPart a b 1) / 16 :=
    div_le_div_of_nonneg_right (omegaEps_antitone a b ht1_pos.le ht1_le) (by norm_num)
  exact ⟨hbound.1.trans heps, hbound.2.trans heps⟩

/-- Lemma `\label{21.8.26}`: for `0 < j` and `z ∈ annulusClosed a b j`, the oscillation of `a`
and `b` between `z` and `t_j * (z / ‖z‖)` is at most `omegaEps a b (omegaPart a b (j + 1)) / 16`. -/
theorem norm_sub_radialProj_le_of_mem_annulusClosed {a b : ℂ → ℂ}
    (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅)
    {j : ℕ} (hj : 0 < j) {z : ℂ} (hz : z ∈ annulusClosed a b j) :
    ‖a z - a ((omegaPart a b j : ℂ) * (z / (‖z‖ : ℂ)))‖ ≤
        omegaEps a b (omegaPart a b (j + 1)) / 16 ∧
      ‖b z - b ((omegaPart a b j : ℂ) * (z / (‖z‖ : ℂ)))‖ ≤
        omegaEps a b (omegaPart a b (j + 1)) / 16 := by
  have htj_pos : 0 < omegaPart a b j := omegaPart_pos_of_pos ha hb hab hj
  have hbounds := (mem_annulusClosed_of_pos hj).mp hz
  have hz_pos : 0 < ‖z‖ := htj_pos.trans_le hbounds.1
  have hR_nonneg : 0 ≤ omegaPart a b j + 1 := by linarith
  have hstep_mem :
      omegaPart a b (j + 1) - omegaPart a b j ∈ omegaSet a b (omegaPart a b j + 1) := by
    simpa [omegaPart_succ] using omegaStep_mem_omegaSet ha hb hab hR_nonneg
  have hzR : z ∈ Metric.closedBall (0 : ℂ) (omegaPart a b j + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hbounds.2.trans (omegaPart_succ_le_add_one a b j)
  let w : ℂ := (omegaPart a b j : ℂ) * (z / (‖z‖ : ℂ))
  have hw_norm : ‖w‖ = omegaPart a b j := by
    have hmem := radialProj_mem_circlePart htj_pos (norm_pos_iff.mp hz_pos)
    simpa [w] using hmem
  have hwR : w ∈ Metric.closedBall (0 : ℂ) (omegaPart a b j + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right, hw_norm]
    linarith
  have hzw_norm : ‖z - w‖ = ‖z‖ - omegaPart a b j := by
    have hnz : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hz_pos.ne'
    have hfac : z - w = ((‖z‖ - omegaPart a b j : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) := by
      calc z - w = ((‖z‖ : ℂ) * (z / (‖z‖ : ℂ))) - (omegaPart a b j : ℂ) * (z / (‖z‖ : ℂ)) := by
            rw [mul_div_cancel₀ _ hnz]
        _ = ((‖z‖ - omegaPart a b j : ℝ) : ℂ) * (z / (‖z‖ : ℂ)) := by
            push_cast; ring
    have hcoeff : 0 ≤ ‖z‖ - omegaPart a b j := sub_nonneg.mpr hbounds.1
    rw [hfac, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hcoeff, Real.norm_of_nonneg hz_pos.le,
      div_self hz_pos.ne', mul_one]
  have hzw_le : ‖z - w‖ ≤ omegaPart a b (j + 1) - omegaPart a b j := by
    rw [hzw_norm]
    exact sub_le_sub_right hbounds.2 _
  have hbound := (mem_omegaSet_iff.mp hstep_mem).2 z hzR w hwR hzw_le
  have ht1_nonneg : 0 ≤ omegaPart a b (j + 1) := omegaPart_nonneg a b (j + 1)
  have heps : omegaEps a b (omegaPart a b j + 1) / 16 ≤
      omegaEps a b (omegaPart a b (j + 1)) / 16 :=
    div_le_div_of_nonneg_right
      (omegaEps_antitone a b ht1_nonneg (omegaPart_succ_le_add_one a b j)) (by norm_num)
  exact ⟨hbound.1.trans heps, hbound.2.trans heps⟩

/-- Lemma `\label{10.9.266}`: if `0 < j`, `z ∈ annulusClosed a b j`, and
`t_j * (z / ‖z‖) ∈ circleBSet a b j`, then `a z ≠ 0`. -/
theorem a_ne_zero_of_radialProj_mem_circleBSet {a b : ℂ → ℂ}
    (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅)
    {j : ℕ} (hj : 0 < j) {z : ℂ} (hz : z ∈ annulusClosed a b j)
    (hw : ((omegaPart a b j : ℂ) * (z / (‖z‖ : ℂ))) ∈ circleBSet a b j) :
    a z ≠ 0 := by
  let w : ℂ := (omegaPart a b j : ℂ) * (z / (‖z‖ : ℂ))
  have hw_ball : w ∈ Metric.closedBall (0 : ℂ) (omegaPart a b j) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (mem_circlePart.mp hw.1).le
  have hsum : omegaEps a b (omegaPart a b j) ≤ ‖a w‖ + ‖b w‖ := omegaEps_le a b hw_ball
  have hbw : ‖b w‖ ≤ omegaEps a b (omegaPart a b j) / 2 := hw.2
  have haw : omegaEps a b (omegaPart a b j) / 2 ≤ ‖a w‖ := by linarith
  have hosc := (norm_sub_radialProj_le_of_mem_annulusClosed ha hb hab hj hz).1
  have heps_mono : omegaEps a b (omegaPart a b (j + 1)) ≤ omegaEps a b (omegaPart a b j) :=
    omegaEps_antitone a b (omegaPart_nonneg a b j) (omegaPart_lt_succ ha hb hab j).le
  have ha_diff : ‖a w‖ - ‖a z‖ ≤ omegaEps a b (omegaPart a b j) / 16 :=
    (norm_sub_norm_le (a w) (a z)).trans
      (by rw [norm_sub_rev]; exact hosc.trans (div_le_div_of_nonneg_right heps_mono (by norm_num)))
  have heps_pos : 0 < omegaEps a b (omegaPart a b j) :=
    omegaEps_pos ha hb hab (omegaPart_nonneg a b j)
  have haz_pos : 0 < ‖a z‖ := by linarith
  exact norm_pos_iff.mp haz_pos

/-- Lemma `\label{9.11.26'}`: for `2 ≤ j`, `a ≠ 0` on `circleBBSet a b j`. -/
theorem a_ne_zero_on_circleBBSet {a b : ℂ → ℂ}
    (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅)
    {j : ℕ} (hj : 2 ≤ j) {z : ℂ} (hz : z ∈ circleBBSet a b j) :
    a z ≠ 0 := by
  have hj1 : 0 < j - 1 := by omega
  have hsub : circlePart a b j ⊆ annulusClosed a b (j - 1) := by
    simpa [show j - 1 + 1 = j by omega] using circlePart_succ_subset_annulusClosed a b (j - 1)
  exact a_ne_zero_of_radialProj_mem_circleBSet ha hb hab hj1 (hsub hz.1) hz.2.2

/-- Lemma `\label{10.11.26}`: if `0 < j` and `circleBSet a b j = circlePart a b j`, then
`a ≠ 0` on `annulusClosed a b j`. -/
theorem a_ne_zero_on_annulusClosed_of_circleBSet_eq {a b : ℂ → ℂ}
    (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅)
    {j : ℕ} (hj : 0 < j) (hT : circleBSet a b j = circlePart a b j)
    {z : ℂ} (hz : z ∈ annulusClosed a b j) :
    a z ≠ 0 := by
  have htj_pos : 0 < omegaPart a b j := omegaPart_pos_of_pos ha hb hab hj
  have hz_ne : z ≠ 0 := by
    have hle : omegaPart a b j ≤ ‖z‖ := ((mem_annulusClosed_of_pos hj).mp hz).1
    exact norm_pos_iff.mp (htj_pos.trans_le hle)
  have hw : ((omegaPart a b j : ℂ) * (z / (‖z‖ : ℂ))) ∈ circleBSet a b j := by
    rw [hT]
    exact radialProj_mem_circlePart htj_pos hz_ne
  exact a_ne_zero_of_radialProj_mem_circleBSet ha hb hab hj hz hw

/-- Lemma `\label{30.9.2612''}`: for every `j : ℕ`, `a ≠ 0` on `circleBSet a b j`. -/
theorem a_ne_zero_on_circleBSet {a b : ℂ → ℂ}
    (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅)
    {j : ℕ} {z : ℂ} (hz : z ∈ circleBSet a b j) :
    a z ≠ 0 := by
  have hz_ball : z ∈ Metric.closedBall (0 : ℂ) (omegaPart a b j) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (mem_circlePart.mp hz.1).le
  have hsum : omegaEps a b (omegaPart a b j) ≤ ‖a z‖ + ‖b z‖ := omegaEps_le a b hz_ball
  have hbz : ‖b z‖ ≤ omegaEps a b (omegaPart a b j) / 2 := hz.2
  have heps_pos : 0 < omegaEps a b (omegaPart a b j) :=
    omegaEps_pos ha hb hab (omegaPart_nonneg a b j)
  have haz_pos : 0 < ‖a z‖ := by linarith
  exact norm_pos_iff.mp haz_pos

/-- Lemma `\label{13.7.26-}`: if `0 < j`, `z ∈ annulusClosed a b j`, and
`t_j * (z / ‖z‖) ∈ circlePart a b j \ circleBSet a b j`, then `b z ≠ 0`. -/
theorem b_ne_zero_of_radialProj_not_mem_circleBSet {a b : ℂ → ℂ}
    (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅)
    {j : ℕ} (hj : 0 < j) {z : ℂ} (hz : z ∈ annulusClosed a b j)
    (hw : ((omegaPart a b j : ℂ) * (z / (‖z‖ : ℂ))) ∈ circlePart a b j \ circleBSet a b j) :
    b z ≠ 0 := by
  let w : ℂ := (omegaPart a b j : ℂ) * (z / (‖z‖ : ℂ))
  have hbw : omegaEps a b (omegaPart a b j) / 2 < ‖b w‖ := by
    by_contra! hle
    exact hw.2 ⟨hw.1, hle⟩
  have hosc := (norm_sub_radialProj_le_of_mem_annulusClosed ha hb hab hj hz).2
  have heps_mono : omegaEps a b (omegaPart a b (j + 1)) ≤ omegaEps a b (omegaPart a b j) :=
    omegaEps_antitone a b (omegaPart_nonneg a b j) (omegaPart_lt_succ ha hb hab j).le
  have hb_diff : ‖b w‖ - ‖b z‖ ≤ omegaEps a b (omegaPart a b j) / 16 :=
    (norm_sub_norm_le (b w) (b z)).trans
      (by rw [norm_sub_rev]; exact hosc.trans (div_le_div_of_nonneg_right heps_mono (by norm_num)))
  have heps_pos : 0 < omegaEps a b (omegaPart a b j) :=
    omegaEps_pos ha hb hab (omegaPart_nonneg a b j)
  have hbz_pos : 0 < ‖b z‖ := by linarith
  exact norm_pos_iff.mp hbz_pos

/-- Corollary `\label{18.7.26*}`: if `0 < j` and `circleBSet a b j = ∅`, then `b ≠ 0` on
`annulusClosed a b j`. -/
theorem b_ne_zero_on_annulusClosed_of_circleBSet_eq_empty {a b : ℂ → ℂ}
    (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅)
    {j : ℕ} (hj : 0 < j) (hT : circleBSet a b j = ∅)
    {z : ℂ} (hz : z ∈ annulusClosed a b j) :
    b z ≠ 0 := by
  have htj_pos : 0 < omegaPart a b j := omegaPart_pos_of_pos ha hb hab hj
  have hz_ne : z ≠ 0 := by
    have hle : omegaPart a b j ≤ ‖z‖ := ((mem_annulusClosed_of_pos hj).mp hz).1
    exact norm_pos_iff.mp (htj_pos.trans_le hle)
  refine b_ne_zero_of_radialProj_not_mem_circleBSet ha hb hab hj hz ?_
  refine ⟨radialProj_mem_circlePart htj_pos hz_ne, ?_⟩
  rw [hT]
  exact Set.notMem_empty _

end RadialEstimates

/-! ### Boundary wall construction -/

section WallFunction

/-- Lemma `\label{17.8.26-}`: there exists a function `f` continuous on `annulusClosed a b 0`
such that `a z + f z * b z ≠ 0` on `annulusClosed a b 0` and `f z = 0` on
`circleBSet a b 1 ∪ circleBBSet a b 1`. -/
theorem exists_continuousOn_annulusClosed_zero {a b : ℂ → ℂ}
    (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅) :
    ∃ f : ℂ → ℂ, ContinuousOn f (annulusClosed a b 0) ∧
      (∀ z ∈ annulusClosed a b 0, a z + f z * b z ≠ 0) ∧
      (∀ z ∈ circleBSet a b 1 ∪ circleBBSet a b 1, f z = 0) := by
  let t₁ : ℝ := omegaPart a b 1
  let ε₀ : ℝ := omegaEps a b 0
  let ε₁ : ℝ := omegaEps a b t₁
  have ht₁_pos : 0 < t₁ := omegaPart_one_pos ha hb hab
  have ht₁_le : t₁ ≤ 1 := omegaPart_one_le_one a b
  have hε₁_pos : 0 < ε₁ := omegaEps_pos ha hb hab ht₁_pos.le
  have hε₁_le_ε₀ : ε₁ ≤ ε₀ := omegaEps_antitone a b le_rfl ht₁_pos.le
  have hstep_le : t₁ - 0 ≤ omegaStep a b t₁ := by
    have ht₁_eq : t₁ = omegaStep a b 1 := by simp [t₁, omegaPart_succ, omegaPart_zero]
    rw [sub_zero, ht₁_eq]
    exact omegaStep_antitone a b (omegaStep_nonneg a b 1) (ht₁_eq ▸ ht₁_le)
  have hε_diff : ε₀ - ε₁ ≤ ε₁ / 8 := omegaEps_sub_le ha hb le_rfl ht₁_pos hstep_le
  by_cases hcase : 5 / 8 * ε₁ ≤ ‖b 0‖
  · have hbb_empty : circleBBSet a b 1 = ∅ := by
      ext z
      simp only [mem_circleBBSet, mem_circleBSet, Nat.sub_self, omegaPart_zero, ofReal_zero,
        zero_mul, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ _ _ hle
      change ‖b 0‖ ≤ ε₀ / 2 at hle
      linarith
    have hbz_lb : ∀ z ∈ annulusClosed a b 0, 9 / 16 * ε₁ ≤ ‖b z‖ := by
      intro z hz
      have hosc := (norm_sub_zero_le_of_mem_annulusClosed_zero ha hb hab hz).2
      have hdiff : ‖b 0‖ - ‖b z‖ ≤ ε₁ / 16 :=
        (norm_sub_norm_le (b 0) (b z)).trans (by rw [norm_sub_rev]; exact hosc)
      linarith
    have hb_ne : ∀ z ∈ annulusClosed a b 0, b z ≠ 0 := fun z hz ↦
      norm_pos_iff.mp (by linarith [hbz_lb z hz])
    have hb_empty : circleBSet a b 1 = ∅ := by
      ext z
      simp only [mem_circleBSet, Set.mem_empty_iff_false, iff_false, not_and]
      intro hz hle
      have hlb := hbz_lb z (circlePart_one_subset_annulusClosed_zero a b hz)
      linarith
    refine ⟨fun z ↦ (1 - a z) / b z, ?_, ?_, ?_⟩
    · exact (continuousOn_const.sub ha.continuousOn).div hb.continuousOn hb_ne
    · intro z hz
      rw [div_mul_cancel₀ _ (hb_ne z hz), add_sub_cancel]
      exact one_ne_zero
    · intro z hz
      rw [hb_empty, hbb_empty, Set.union_self] at hz
      exact (Set.notMem_empty z hz).elim
  · push Not at hcase
    have hε₀_eq : ε₀ = ‖a 0‖ + ‖b 0‖ := omegaEps_zero a b
    have ha0_gt : 3 / 8 * ε₁ < ‖a 0‖ := by linarith
    have haz_ne : ∀ z ∈ annulusClosed a b 0, a z ≠ 0 := by
      intro z hz
      have hosc := (norm_sub_zero_le_of_mem_annulusClosed_zero ha hb hab hz).1
      have hdiff : ‖a 0‖ - ‖a z‖ ≤ ε₁ / 16 :=
        (norm_sub_norm_le (a 0) (a z)).trans (by rw [norm_sub_rev]; exact hosc)
      exact norm_pos_iff.mp (by linarith)
    refine ⟨0, continuousOn_const, fun z hz ↦ ?_, fun _ _ ↦ rfl⟩
    simpa using haz_ne z hz

/-- Lemma `\label{8.11.2614}`: for `2 ≤ j`, there exists a function `f` continuous on
`circlePart a b j` such that `a z + f z * b z ≠ 0` on `circlePart a b j` and `f z = 0` on
`circleBSet a b j ∪ circleBBSet a b j`. -/
theorem exists_continuousOn_circlePart {a b : ℂ → ℂ}
    (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅)
    {j : ℕ} (hj : 2 ≤ j) :
    ∃ f : ℂ → ℂ, ContinuousOn f (circlePart a b j) ∧
      (∀ z ∈ circlePart a b j, a z + f z * b z ≠ 0) ∧
      (∀ z ∈ circleBSet a b j ∪ circleBBSet a b j, f z = 0) := by
  let Γ : Set ℂ := circleBSet a b j ∪ circleBBSet a b j
  by_cases hΓ_full : Γ = circlePart a b j
  · refine ⟨0, continuousOn_const, fun z hz ↦ ?_, fun _ _ ↦ rfl⟩
    rw [← hΓ_full] at hz
    rcases hz with hB | hBB
    · simpa using a_ne_zero_on_circleBSet ha hb hab hB
    · simpa using a_ne_zero_on_circleBBSet ha hb hab hj hBB
  · by_cases hΓ_empty : Γ = ∅
    · have hB_empty : circleBSet a b j = ∅ := by
        ext z
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hz
        have hmem : z ∈ Γ := Or.inl hz
        rw [hΓ_empty] at hmem
        exact hmem
      have hj_pos : 0 < j := by omega
      have hb_ne : ∀ z ∈ circlePart a b j, b z ≠ 0 := fun z hz ↦
        b_ne_zero_on_annulusClosed_of_circleBSet_eq_empty ha hb hab hj_pos hB_empty
          (circlePart_subset_annulusClosed a b hj_pos hz)
      refine ⟨fun z ↦ (1 - a z) / b z, ?_, ?_, ?_⟩
      · exact (continuousOn_const.sub ha.continuousOn).div hb.continuousOn hb_ne
      · intro z hz
        rw [div_mul_cancel₀ _ (hb_ne z hz), add_sub_cancel]
        exact one_ne_zero
      · intro z hz
        change z ∈ Γ at hz
        rw [hΓ_empty] at hz
        exact (Set.notMem_empty z hz).elim
    · have hj_pos : 0 < j := by omega
      have ht_pos : 0 < omegaPart a b j := omegaPart_pos_of_pos ha hb hab hj_pos
      let S := Metric.sphere (0 : ℂ) (omegaPart a b j)
      let aS : C(S, ℂ) := ⟨fun z ↦ a z, ha.comp continuous_subtype_val⟩
      let bS : C(S, ℂ) := ⟨fun z ↦ b z, hb.comp continuous_subtype_val⟩
      have hΓ_sub : Γ ⊆ S :=
        Set.union_subset (circleBSet_subset_circlePart a b j)
          (circleBBSet_subset_circlePart a b j)
      have hΓ_closed : IsClosed Γ :=
        (isClosed_circleBSet a hb j).union (isClosed_circleBBSet a hb j)
      have hb₀ : ∀ z : S, bS z = 0 → (z : ℂ) ∈ Γ := by
        intro z hbz
        left
        refine ⟨z.2, ?_⟩
        change b z = 0 at hbz
        rw [hbz, norm_zero]
        exact div_nonneg (omegaEps_nonneg a b (omegaPart a b j)) (by norm_num)
      have haΓ : ∀ z : S, (z : ℂ) ∈ Γ → aS z ≠ 0 := by
        intro z hz
        rcases hz with hB | hBB
        · exact a_ne_zero_on_circleBSet ha hb hab hB
        · exact a_ne_zero_on_circleBBSet ha hb hab hj hBB
      obtain ⟨fS, hS, heq, hf0⟩ := exists_continuous_add_mul_eq_exp_sphere_of_subset
        ht_pos aS bS hΓ_sub hΓ_closed hΓ_full hb₀ haΓ
      classical
      let f : ℂ → ℂ := fun z ↦ if hz : z ∈ circlePart a b j then fS ⟨z, hz⟩ else 0
      refine ⟨f, ?_, ?_, ?_⟩
      · rw [continuousOn_iff_continuous_domRestrict]
        have hdom : (circlePart a b j).domRestrict f = fS := by
          ext ⟨z, hz⟩
          dsimp [f]
          split_ifs
          rfl
        rw [hdom]
        exact fS.continuous
      · intro z hz
        simp only [f, hz, ↓reduceDIte]
        have heqz := heq ⟨z, hz⟩
        change a z + fS ⟨z, hz⟩ * b z = exp (hS ⟨z, hz⟩) at heqz
        rw [heqz]
        exact exp_ne_zero _
      · intro z hz
        have hzS : z ∈ circlePart a b j := hΓ_sub hz
        simp only [f, hzS, ↓reduceDIte]
        exact hf0 ⟨z, hzS⟩ hz

/-- The boundary wall set `W = annulusClosed a b 0 ∪ ⋃ (j ≥ 2), circlePart a b j`. -/
noncomputable def wallSet (a b : ℂ → ℂ) : Set ℂ :=
  annulusClosed a b 0 ∪ ⋃ j : {j : ℕ // 2 ≤ j}, circlePart a b j.1

/-- Unfolding lemma for `wallSet`. -/
theorem wallSet_def (a b : ℂ → ℂ) :
    wallSet a b = annulusClosed a b 0 ∪ ⋃ j : {j : ℕ // 2 ≤ j}, circlePart a b j.1 := by
  rfl

@[simp, grind =]
theorem mem_wallSet_iff {a b : ℂ → ℂ} {z : ℂ} :
    z ∈ wallSet a b ↔
      z ∈ annulusClosed a b 0 ∨ ∃ j : ℕ, 2 ≤ j ∧ z ∈ circlePart a b j := by
  simp [wallSet_def, Set.mem_iUnion]

theorem annulusClosed_zero_subset_wallSet (a b : ℂ → ℂ) :
    annulusClosed a b 0 ⊆ wallSet a b :=
  Set.subset_union_left

theorem circlePart_subset_wallSet {a b : ℂ → ℂ} {j : ℕ} (hj : 1 ≤ j) :
    circlePart a b j ⊆ wallSet a b := by
  rcases eq_or_lt_of_le hj with rfl | hgt
  · exact (circlePart_one_subset_annulusClosed_zero a b).trans
      (annulusClosed_zero_subset_wallSet a b)
  · intro z hz
    exact mem_wallSet_iff.mpr (Or.inr ⟨j, hgt, hz⟩)

/-- Definition `\label{9.11.26*}`: existence of a continuous wall function `fW : ℂ → ℂ` on
`wallSet a b` with `a + fW * b ≠ 0` on `annulusClosed a b 0` and on every `circlePart a b j`
(`j ≥ 1`), and `fW = 0` on `circleBSet a b j ∪ circleBBSet a b j` (`j ≥ 1`). -/
theorem exists_wallFun {a b : ℂ → ℂ} (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅) :
    ∃ fW : ℂ → ℂ, ContinuousOn fW (wallSet a b) ∧
      (∀ z ∈ annulusClosed a b 0, a z + fW z * b z ≠ 0) ∧
      (∀ j ≥ 1, ∀ z ∈ circlePart a b j, a z + fW z * b z ≠ 0) ∧
      (∀ j ≥ 1, ∀ z ∈ circleBSet a b j ∪ circleBBSet a b j, fW z = 0) := by
  obtain ⟨u₀, hu₀_cont, hu₀_ne, hu₀_zero⟩ := exists_continuousOn_annulusClosed_zero ha hb hab
  have hu_ex : ∀ k : ℕ, ∃ u : ℂ → ℂ, ContinuousOn u (circlePart a b (k + 2)) ∧
      (∀ z ∈ circlePart a b (k + 2), a z + u z * b z ≠ 0) ∧
      (∀ z ∈ circleBSet a b (k + 2) ∪ circleBBSet a b (k + 2), u z = 0) :=
    fun k ↦ exists_continuousOn_circlePart ha hb hab (by omega)
  classical
  let u : ℕ → ℂ → ℂ := fun k ↦ Classical.choose (hu_ex k)
  have hu_spec : ∀ k, ContinuousOn (u k) (circlePart a b (k + 2)) ∧
      (∀ z ∈ circlePart a b (k + 2), a z + u k z * b z ≠ 0) ∧
      (∀ z ∈ circleBSet a b (k + 2) ∪ circleBBSet a b (k + 2), u k z = 0) :=
    fun k ↦ Classical.choose_spec (hu_ex k)
  let K : ℕ → Set ℂ
    | 0 => annulusClosed a b 0
    | k + 1 => circlePart a b (k + 2)
  have hK_closed : ∀ k, IsClosed (K k)
    | 0 => isClosed_annulusClosed a b 0
    | k + 1 => isClosed_circlePart a b (k + 2)
  have hK_iUnion : ⋃ k : ℕ, K k = wallSet a b := by
    ext z
    simp only [Set.mem_iUnion, mem_wallSet_iff]
    constructor
    · rintro ⟨_ | k, hk⟩
      · exact Or.inl hk
      · exact Or.inr ⟨k + 2, by omega, hk⟩
    · rintro (hz | ⟨j, hj, hz⟩)
      · exact ⟨0, hz⟩
      · refine ⟨j - 1, ?_⟩
        simpa [K, show j - 1 - 1 + 2 = j by omega] using by
          cases j with
          | zero => omega
          | succ m =>
            cases m with
            | zero => omega
            | succ n => exact hz
  have hK_sub : ∀ k, K k ⊆ annulusClosed a b k
    | 0 => Set.Subset.rfl
    | k + 1 => circlePart_succ_subset_annulusClosed a b (k + 1)
  have hK_lf : LocallyFinite K :=
    (locallyFinite_annulusClosed ha hb hab).subset hK_sub
  have hstrict := strictMono_omegaPart ha hb hab
  have hK_disj : Pairwise (fun i j ↦ Disjoint (K i) (K j)) := by
    have hlt : ∀ {i j : ℕ}, i < j → Disjoint (K i) (K j) := by
      intro i j hij
      rw [Set.disjoint_left]
      intro z hzi hzj
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [show K (k + 1) = circlePart a b (k + 2) from rfl, mem_circlePart] at hzj
      rcases i with _ | m
      · have hle : ‖z‖ ≤ omegaPart a b 1 := mem_annulusClosed_zero.mp hzi
        have hlt' : omegaPart a b 1 < omegaPart a b (k + 2) := hstrict (by omega)
        linarith
      · have heq : ‖z‖ = omegaPart a b (m + 2) := mem_circlePart.mp hzi
        have hlt' : omegaPart a b (m + 2) < omegaPart a b (k + 2) := hstrict (by omega)
        linarith
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt h
    · exact (hlt h).symm
  let fW : ℂ → ℂ := fun z ↦
    if hz : z ∈ K 0 then u₀ z
    else if hk : ∃ k : ℕ, z ∈ K (k + 1) then u hk.choose z
    else 0
  have hfW_zero : EqOn fW u₀ (K 0) := fun z hz ↦ by simp [fW, hz]
  have hfW_succ : ∀ k : ℕ, EqOn fW (u k) (K (k + 1)) := by
    intro k z hz
    have h0 : z ∉ K 0 := (Set.disjoint_right.mp (hK_disj (by omega : 0 ≠ k + 1))) hz
    have hex : ∃ m : ℕ, z ∈ K (m + 1) := ⟨k, hz⟩
    have hm : hex.choose = k := by
      by_contra hne
      have hdisj := hK_disj (by omega : hex.choose + 1 ≠ k + 1)
      exact (Set.disjoint_left.mp hdisj) hex.choose_spec hz
    simp only [fW, h0, ↓reduceDIte, hex, hm]
  refine ⟨fW, ?_, ?_, ?_, ?_⟩
  · rw [← hK_iUnion]
    refine hK_lf.continuousOn_iUnion hK_closed fun k ↦ ?_
    rcases k with _ | k
    · exact hu₀_cont.congr hfW_zero
    · exact (hu_spec k).1.congr (hfW_succ k)
  · intro z hz
    rw [hfW_zero hz]
    exact hu₀_ne z hz
  · intro j hj z hz
    rcases eq_or_lt_of_le hj with rfl | hgt
    · have hz0 : z ∈ K 0 := circlePart_one_subset_annulusClosed_zero a b hz
      rw [hfW_zero hz0]
      exact hu₀_ne z hz0
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 2 := ⟨j - 2, by omega⟩
      rw [hfW_succ k hz]
      exact (hu_spec k).2.1 z hz
  · intro j hj z hz
    rcases eq_or_lt_of_le hj with rfl | hgt
    · have hzS : z ∈ circlePart a b 1 := by
        rcases hz with hB | hBB
        · exact hB.1
        · exact hBB.1
      have hz0 : z ∈ K 0 := circlePart_one_subset_annulusClosed_zero a b hzS
      rw [hfW_zero hz0]
      exact hu₀_zero z hz
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 2 := ⟨j - 2, by omega⟩
      have hzS : z ∈ K (k + 1) := by
        rcases hz with hB | hBB
        · exact hB.1
        · exact hBB.1
      rw [hfW_succ k hzS]
      exact (hu_spec k).2.2 z hz

end WallFunction

/-! ### Local and global preparation functions -/

section PreparationFunctions

/-- Definition `\label{14.9.2618}`: a function `f : ℂ → ℂ` is a preparation function for
`(a, b)` on `annulusClosed a b j` if it is continuous on `annulusClosed a b j` and either
`a + f * b ≠ 0` everywhere on `annulusClosed a b j`, or the zero set of `a + f * b` on
`annulusClosed a b j` is covered by a pairwise disjoint family of nonempty simply connected open
subsets `X μ ⊆ annulusOpen a b j` on each of which `b` never vanishes. -/
def IsPreparationOnAnnulus (a b : ℂ → ℂ) (j : ℕ) (f : ℂ → ℂ) : Prop :=
  ContinuousOn f (annulusClosed a b j) ∧
    ((∀ z ∈ annulusClosed a b j, a z + f z * b z ≠ 0) ∨
      ∃ (ι : Type) (X : ι → Set ℂ),
        (∀ μ, (X μ).Nonempty ∧ IsOpen (X μ) ∧ X μ ⊆ annulusOpen a b j ∧ IsSimplyConnected (X μ)) ∧
        Pairwise (fun μ ν ↦ Disjoint (X μ) (X ν)) ∧
        (∀ μ, ∀ z ∈ X μ, b z ≠ 0) ∧
        {z ∈ annulusClosed a b j | a z + f z * b z = 0} ⊆ ⋃ μ, X μ)

/-- Unfolding lemma for `IsPreparationOnAnnulus`. -/
theorem isPreparationOnAnnulus_def (a b : ℂ → ℂ) (j : ℕ) (f : ℂ → ℂ) :
    IsPreparationOnAnnulus a b j f ↔
      ContinuousOn f (annulusClosed a b j) ∧
        ((∀ z ∈ annulusClosed a b j, a z + f z * b z ≠ 0) ∨
          ∃ (ι : Type) (X : ι → Set ℂ),
            (∀ μ, (X μ).Nonempty ∧ IsOpen (X μ) ∧ X μ ⊆ annulusOpen a b j ∧
              IsSimplyConnected (X μ)) ∧
            Pairwise (fun μ ν ↦ Disjoint (X μ) (X ν)) ∧
            (∀ μ, ∀ z ∈ X μ, b z ≠ 0) ∧
            {z ∈ annulusClosed a b j | a z + f z * b z = 0} ⊆ ⋃ μ, X μ) :=
  Iff.rfl

/-- Remark `\label{19.9.26+++}`: if `f` is a preparation function for `(a, b)` on
`annulusClosed a b j`, then `a z + f z * b z ≠ 0` on the boundary of `annulusClosed a b j`
(`circlePart a b 1` if `j = 0`, and `circlePart a b j ∪ circlePart a b (j + 1)` if `1 ≤ j`). -/
theorem add_mul_ne_zero_on_boundary_of_isPreparationOnAnnulus {a b : ℂ → ℂ} {j : ℕ} {f : ℂ → ℂ}
    (hf : IsPreparationOnAnnulus a b j f) :
    ∀ z ∈ (if j = 0 then circlePart a b 1 else circlePart a b j ∪ circlePart a b (j + 1)),
      a z + f z * b z ≠ 0 := by
  have hdiff : ∀ z ∈ annulusClosed a b j, z ∉ annulusOpen a b j → a z + f z * b z ≠ 0 := by
    intro z hz hnot hzero
    rcases hf.2 with hne | ⟨ι, X, hX, _, _, hcov⟩
    · exact hne z hz hzero
    · obtain ⟨μ, hμ⟩ := Set.mem_iUnion.mp (hcov ⟨hz, hzero⟩)
      exact hnot ((hX μ).2.2.1 hμ)
  intro z hz
  split_ifs at hz with hj0
  · subst hj0
    refine hdiff z (circlePart_one_subset_annulusClosed_zero a b hz) ?_
    rw [← annulusClosed_zero_sdiff_circlePart_one]
    exact fun h ↦ h.2 hz
  · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
    refine hdiff z ?_ ?_
    · rcases hz with h₁ | h₂
      · exact circlePart_subset_annulusClosed a b hjpos h₁
      · exact circlePart_succ_subset_annulusClosed a b j h₂
    · rw [← annulusClosed_sdiff_circlePart_union hjpos]
      exact fun h ↦ h.2 hz

private lemma exists_continuous_eqOn_union_of_isClosed {S T : Set ℂ} (hS : IsClosed S)
    (hT : IsClosed T) {fS fT : ℂ → ℂ} (hfS : ContinuousOn fS S) (hfT : ContinuousOn fT T)
    (hagree : ∀ z ∈ S ∩ T, fS z = fT z) :
    ∃ f : ℂ → ℂ, Continuous f ∧ EqOn f fS S ∧ EqOn f fT T := by
  classical
  let g : ℂ → ℂ := fun z ↦ if z ∈ S then fS z else fT z
  have hgS : EqOn g fS S := fun z hz ↦ by simp [g, hz]
  have hgT : EqOn g fT T := fun z hz ↦ by
    by_cases hzS : z ∈ S
    · simp [g, hzS, hagree z ⟨hzS, hz⟩]
    · simp [g, hzS]
  have hg_cont : ContinuousOn g (S ∪ T) :=
    (hfS.congr hgS).union_of_isClosed (hfT.congr hgT) hS hT
  let gMap : C(↥(S ∪ T), ℂ) :=
    ⟨(S ∪ T).domRestrict g, continuousOn_iff_continuous_domRestrict.mp hg_cont⟩
  obtain ⟨fMap, hfMap⟩ := gMap.exists_restrict_eq (hS.union hT)
  have hf_eq : ∀ z ∈ S ∪ T, fMap z = g z := fun z hz ↦
    congrArg (fun φ : C(↥(S ∪ T), ℂ) ↦ φ ⟨z, hz⟩) hfMap
  refine ⟨fMap, fMap.continuous, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hf_eq z (Set.subset_union_left hz)]
    exact hgS hz
  · rw [hf_eq z (Set.subset_union_right hz)]
    exact hgT hz

private lemma annulusOpen_sdiff_segment_eq_annulusSector {a b : ℂ → ℂ} {j : ℕ} (hj : 1 ≤ j) :
    annulusOpen a b j \
        {z : ℂ | z.im = 0 ∧ omegaPart a b j ≤ z.re ∧ z.re ≤ omegaPart a b (j + 1)} =
      annulusSector (omegaPart a b j) (omegaPart a b (j + 1)) 0 (2 * Real.pi) := by
  let t₁ := omegaPart a b j
  let t₂ := omegaPart a b (j + 1)
  have ht₁_nonneg : 0 ≤ t₁ := omegaPart_nonneg a b j
  ext z
  simp only [Set.mem_sdiff, mem_annulusOpen_of_pos hj, Set.mem_ofPred_eq, mem_annulusSector,
    not_and]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, hnot⟩
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt ht₁_nonneg h₁)
    have hneg_slit : -z ∈ slitPlane := by
      rw [mem_slitPlane_iff]
      by_contra! hcon
      have him0 : z.im = 0 := by simpa using hcon.2.symm
      have hre0 : 0 ≤ z.re := by simpa using hcon.1
      have hnorm : ‖z‖ = z.re := by
        calc ‖z‖ = ‖(z.re : ℂ)‖ := by rw [← Complex.re_add_im z, him0]; simp
          _ = z.re := by rw [Complex.norm_real, Real.norm_of_nonneg hre0]
      exact hnot him0 (hnorm ▸ h₁.le) (hnorm ▸ h₂.le)
    let θ : ℝ := Real.pi + arg (-z)
    have harg_lt : arg (-z) < Real.pi :=
      lt_of_le_of_ne (arg_le_pi _) (mem_slitPlane_iff_arg.mp hneg_slit).1
    have harg_gt : -Real.pi < arg (-z) := neg_pi_lt_arg _
    refine ⟨h₁, h₂, θ, ⟨by linarith, by linarith⟩, ?_⟩
    have hexp : exp ((θ : ℂ) * I) = -exp (arg (-z) * I) := by
      rw [show (θ : ℂ) * I = Real.pi * I + arg (-z) * I by
        simp only [θ]; push_cast; ring, exp_add, exp_pi_mul_I]
      ring
    calc z = -(-z) := (neg_neg z).symm
      _ = -(‖-z‖ * exp (arg (-z) * I)) := by rw [norm_mul_exp_arg_mul_I]
      _ = ‖z‖ * (-exp (arg (-z) * I)) := by rw [norm_neg]; ring
      _ = ‖z‖ * exp ((θ : ℂ) * I) := by rw [hexp]
  · rintro ⟨h₁, h₂, θ, hθ, hz⟩
    refine ⟨⟨h₁, h₂⟩, fun him hre1 _ ↦ ?_⟩
    have hz_pos : 0 < ‖z‖ := lt_of_le_of_lt ht₁_nonneg h₁
    have hz_real : z = (‖z‖ : ℂ) := by
      have hre_pos : 0 ≤ z.re := ht₁_nonneg.trans hre1
      have hnorm : ‖z‖ = z.re := by
        calc ‖z‖ = ‖(z.re : ℂ)‖ := by rw [← Complex.re_add_im z, him]; simp
          _ = z.re := by rw [Complex.norm_real, Real.norm_of_nonneg hre_pos]
      exact Complex.ext (by simp [hnorm]) (by simp [him])
    have hexp_eq : exp ((θ : ℂ) * I) = 1 := by
      apply mul_left_cancel₀ (ofReal_ne_zero.mpr hz_pos.ne')
      rw [mul_one]
      calc (‖z‖ : ℂ) * exp ((θ : ℂ) * I) = z := hz.symm
        _ = (‖z‖ : ℂ) := hz_real
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_eq
    have him_eq : θ = k * (2 * Real.pi) := by
      have := congrArg Complex.im hk
      simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero, zero_mul,
        intCast_im, zero_add] at this
      simpa [mul_assoc] using this
    rcases le_or_gt k 0 with hk_le | hk_gt
    · have hk_r : (k : ℝ) ≤ 0 := by exact_mod_cast hk_le
      have : θ ≤ 0 := by nlinarith [Real.pi_pos]
      linarith [hθ.1]
    · have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk_gt
      have : 2 * Real.pi ≤ θ := by nlinarith [Real.pi_pos]
      linarith [hθ.2]

/-- Lemma `\label{9.11.2616}`: for `1 ≤ j` and any wall function `fW : ℂ → ℂ` satisfying the
properties of Definition `\label{9.11.26*}`, there exists a preparation function `f` for
`(a, b)` on `annulusClosed a b j` agreeing with `fW` on
`circlePart a b j ∪ circlePart a b (j + 1)`. -/
theorem exists_isPreparationOnAnnulus {a b : ℂ → ℂ}
    (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅)
    {j : ℕ} (hj : 1 ≤ j) {fW : ℂ → ℂ}
    (hfW_cont : ContinuousOn fW (wallSet a b))
    (hfW_ne : ∀ k ≥ 1, ∀ z ∈ circlePart a b k, a z + fW z * b z ≠ 0)
    (hfW_zero : ∀ k ≥ 1, ∀ z ∈ circleBSet a b k ∪ circleBBSet a b k, fW z = 0) :
    ∃ f : ℂ → ℂ, IsPreparationOnAnnulus a b j f ∧
      ∀ z ∈ circlePart a b j ∪ circlePart a b (j + 1), f z = fW z := by
  let t₁ := omegaPart a b j
  let t₂ := omegaPart a b (j + 1)
  have ht₁_pos : 0 < t₁ := omegaPart_pos_of_pos ha hb hab hj
  have ht₁₂ : t₁ < t₂ := omegaPart_lt_succ ha hb hab j
  let S : Set ℂ := circlePart a b j ∪ circlePart a b (j + 1)
  have hS_closed : IsClosed S :=
    (isClosed_circlePart a b j).union (isClosed_circlePart a b (j + 1))
  have hS_sub : S ⊆ wallSet a b :=
    Set.union_subset (circlePart_subset_wallSet hj) (circlePart_subset_wallSet (by omega))
  have hfW_S_cont : ContinuousOn fW S := hfW_cont.mono hS_sub
  have hfW_S_ne : ∀ z ∈ S, a z + fW z * b z ≠ 0 := by
    intro z hz
    rcases hz with hz₁ | hz₂
    · exact hfW_ne j hj z hz₁
    · exact hfW_ne (j + 1) (by omega) z hz₂
  by_cases hfull : circleBSet a b j = circlePart a b j
  · refine ⟨0, ⟨continuousOn_const, Or.inl fun z hz ↦ ?_⟩, fun z hz ↦ ?_⟩
    · simpa using a_ne_zero_on_annulusClosed_of_circleBSet_eq ha hb hab hj hfull hz
    · rcases hz with hz₁ | hz₂
      · have hzB : z ∈ circleBSet a b j := hfull ▸ hz₁
        exact (hfW_zero j hj z (Or.inl hzB)).symm
      · have hz_ne : z ≠ 0 := norm_pos_iff.mp (by
          rw [mem_circlePart.mp hz₂]
          exact ht₁_pos.trans ht₁₂)
        have hproj : ((t₁ : ℂ) * (z / (‖z‖ : ℂ))) ∈ circleBSet a b j :=
          hfull ▸ radialProj_mem_circlePart ht₁_pos hz_ne
        have hzBB : z ∈ circleBBSet a b (j + 1) := ⟨hz₂, Nat.succ_pos j, hproj⟩
        exact (hfW_zero (j + 1) (by omega) z (Or.inr hzBB)).symm
  · by_cases hempty : circleBSet a b j = ∅
    · have hb_ann : ∀ z ∈ annulusClosed a b j, b z ≠ 0 := fun z hz ↦
        b_ne_zero_on_annulusClosed_of_circleBSet_eq_empty ha hb hab hj hempty hz
      let I : Set ℂ := {z : ℂ | z.im = 0 ∧ t₁ ≤ z.re ∧ z.re ≤ t₂}
      have hI_closed : IsClosed I :=
        (isClosed_eq continuous_im continuous_const).inter
          ((isClosed_le continuous_const continuous_re).inter
            (isClosed_le continuous_re continuous_const))
      have hI_sub : I ⊆ annulusClosed a b j := by
        intro z ⟨him, hre1, hre2⟩
        have hnorm : ‖z‖ = z.re := by
          calc ‖z‖ = ‖(z.re : ℂ)‖ := by rw [← Complex.re_add_im z, him]; simp
            _ = z.re := by rw [Complex.norm_real, Real.norm_of_nonneg (ht₁_pos.le.trans hre1)]
        rw [mem_annulusClosed_of_pos hj, hnorm]
        exact ⟨hre1, hre2⟩
      have hSI_eq : S ∩ I = {(t₁ : ℂ), (t₂ : ℂ)} := by
        ext z
        simp only [S, I, Set.mem_inter_iff, Set.mem_union, mem_circlePart, Set.mem_ofPred_eq,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hzS, him, hre1, _⟩
          have hnorm : ‖z‖ = z.re := by
            calc ‖z‖ = ‖(z.re : ℂ)‖ := by rw [← Complex.re_add_im z, him]; simp
              _ = z.re := by rw [Complex.norm_real, Real.norm_of_nonneg (ht₁_pos.le.trans hre1)]
          rcases hzS with h1 | h2
          · left; exact Complex.ext (by rw [← hnorm, h1]; rfl) him
          · right; exact Complex.ext (by rw [← hnorm, h2]; rfl) him
        · rintro (rfl | rfl)
          · refine ⟨Or.inl ?_, rfl, le_rfl, ht₁₂.le⟩
            rw [Complex.norm_real, Real.norm_of_nonneg ht₁_pos.le]
          · refine ⟨Or.inr ?_, rfl, ht₁₂.le, le_rfl⟩
            rw [Complex.norm_real, Real.norm_of_nonneg (ht₁_pos.le.trans ht₁₂.le)]
      let p₀ : ℂ := a (t₁ : ℂ) + fW (t₁ : ℂ) * b (t₁ : ℂ)
      let p₁ : ℂ := a (t₂ : ℂ) + fW (t₂ : ℂ) * b (t₂ : ℂ)
      have hp₀ : p₀ ≠ 0 := by
        refine hfW_S_ne (t₁ : ℂ) (Or.inl ?_)
        rw [mem_circlePart, Complex.norm_real, Real.norm_of_nonneg ht₁_pos.le]
      have hp₁ : p₁ ≠ 0 := by
        refine hfW_S_ne (t₂ : ℂ) (Or.inr ?_)
        rw [mem_circlePart, Complex.norm_real, Real.norm_of_nonneg (ht₁_pos.le.trans ht₁₂.le)]
      obtain ⟨γu⟩ := PathConnectedSpace.joined (Units.mk0 p₀ hp₀) (Units.mk0 p₁ hp₁)
      let γ₀ : Path p₀ p₁ := γu.map (by fun_prop : Continuous fun u : ℂˣ ↦ (u : ℂ))
      let param : ℂ → unitInterval := fun z ↦
        Set.projIcc (0 : ℝ) 1 zero_le_one ((z.re - t₁) / (t₂ - t₁))
      have hparam_cont : Continuous param :=
        continuous_projIcc.comp ((continuous_re.sub continuous_const).div_const _)
      let γ : ℂ → ℂ := fun z ↦ γ₀ (param z)
      have hγ_cont : Continuous γ := γ₀.continuous.comp hparam_cont
      have hγ_ne : ∀ z : ℂ, γ z ≠ 0 := fun z ↦ (γu (param z)).ne_zero
      have hγ_t₁ : γ (t₁ : ℂ) = p₀ := by
        have hp0 : param (t₁ : ℂ) = 0 := by
          ext; simp [param, Set.projIcc_of_le_left]
        simp [γ, hp0]
      have hγ_t₂ : γ (t₂ : ℂ) = p₁ := by
        have hp1 : param (t₂ : ℂ) = 1 := by
          ext
          dsimp [param]
          rw [div_self (sub_ne_zero.mpr ht₁₂.ne')]
          simp
        simp [γ, hp1]
      let fI : ℂ → ℂ := fun z ↦ (γ z - a z) / b z
      have hfI_cont : ContinuousOn fI I :=
        (hγ_cont.continuousOn.sub ha.continuousOn).div hb.continuousOn
          (fun z hz ↦ hb_ann z (hI_sub hz))
      have hagree : ∀ z ∈ S ∩ I, fW z = fI z := by
        intro z hz
        rw [hSI_eq] at hz
        rcases hz with rfl | rfl
        · have hb1 : b (t₁ : ℂ) ≠ 0 := hb_ann (t₁ : ℂ) (hI_sub ⟨rfl, le_rfl, ht₁₂.le⟩)
          simp only [fI, hγ_t₁, p₀, add_sub_cancel_left]
          exact (mul_div_cancel_right₀ _ hb1).symm
        · have hb2 : b (t₂ : ℂ) ≠ 0 := hb_ann (t₂ : ℂ) (hI_sub ⟨rfl, ht₁₂.le, le_rfl⟩)
          simp only [fI, hγ_t₂, p₁, add_sub_cancel_left]
          exact (mul_div_cancel_right₀ _ hb2).symm
      obtain ⟨f, hf_cont, hf_S, hf_I⟩ :=
        exists_continuous_eqOn_union_of_isClosed hS_closed hI_closed hfW_S_cont hfI_cont hagree
      refine ⟨f, ⟨hf_cont.continuousOn, Or.inr ⟨Unit, fun _ ↦ annulusOpen a b j \ I, ?_⟩⟩,
        fun z hz ↦ hf_S hz⟩
      have hX_eq : annulusOpen a b j \ I = annulusSector t₁ t₂ 0 (2 * Real.pi) :=
        annulusOpen_sdiff_segment_eq_annulusSector hj
      refine ⟨fun _ ↦ ⟨?_, ?_, Set.sdiff_subset, ?_⟩,
        fun μ ν hne ↦ (hne (Subsingleton.elim μ ν)).elim,
        fun _ z hz ↦ hb_ann z (annulusOpen_subset_annulusClosed a b j hz.1), ?_⟩
      · refine ⟨-(((t₁ + t₂) / 2 : ℝ) : ℂ), ?_, ?_⟩
        · rw [mem_annulusOpen_of_pos hj, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)]
          exact ⟨by linarith, by linarith⟩
        · simp only [I, Set.mem_ofPred_eq, neg_im, ofReal_im, neg_zero, neg_re, ofReal_re,
            true_and, not_and]
          intro hle
          linarith
      · rw [hX_eq]
        exact isOpen_annulusSector ht₁_pos (by norm_num)
      · rw [hX_eq]
        exact isSimplyConnected_annulusSector ht₁_pos ht₁₂ (by positivity) (by norm_num)
      · intro z ⟨hz_ann, hz_zero⟩
        refine Set.mem_iUnion.mpr ⟨(), ?_⟩
        have hz_not_S : z ∉ S := fun hzS ↦ by
          rw [hf_S hzS] at hz_zero
          exact hfW_S_ne z hzS hz_zero
        have hz_not_I : z ∉ I := fun hzI ↦ by
          have hbz : b z ≠ 0 := hb_ann z hz_ann
          rw [hf_I hzI] at hz_zero
          simp only [fI, div_mul_cancel₀ _ hbz, add_sub_cancel] at hz_zero
          exact hγ_ne z hz_zero
        have hz_open : z ∈ annulusOpen a b j := by
          rw [← annulusClosed_sdiff_circlePart_union hj]
          exact ⟨hz_ann, hz_not_S⟩
        exact ⟨hz_open, hz_not_I⟩
    · have hΓ_ne : (circleBSet a b j).Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
      have hΓ_closed : IsClosed (circleBSet a b j) := isClosed_circleBSet a hb j
      have hΓ_sub : circleBSet a b j ⊆ circlePart a b j := circleBSet_subset_circlePart a b j
      let L : Set ℂ :=
        {z ∈ annulusClosed a b j | ((t₁ : ℂ) * (z / (‖z‖ : ℂ))) ∈ circleBSet a b j}
      have hL_closed : IsClosed L := by
        let proj : ℂ → ℂ := fun z ↦ (t₁ : ℂ) * (z / (‖z‖ : ℂ))
        have hproj : ContinuousOn proj (annulusClosed a b j) := by
          refine continuousOn_const.mul
            (continuousOn_id.div (continuous_ofReal.comp continuous_norm).continuousOn ?_)
          intro z hz
          have hle : t₁ ≤ ‖z‖ := ((mem_annulusClosed_of_pos hj).mp hz).1
          exact ofReal_ne_zero.mpr (ht₁_pos.trans_le hle).ne'
        exact hproj.preimage_isClosed_of_isClosed (isClosed_annulusClosed a b j) hΓ_closed
      have hagree : ∀ z ∈ S ∩ L, fW z = (0 : ℂ) := by
        intro z ⟨hzS, hzL⟩
        rcases hzS with hz₁ | hz₂
        · have hz_norm : ‖z‖ = t₁ := mem_circlePart.mp hz₁
          have hproj_eq : (t₁ : ℂ) * (z / (‖z‖ : ℂ)) = z := by
            rw [hz_norm, mul_div_cancel₀ _ (ofReal_ne_zero.mpr ht₁_pos.ne')]
          have hzB : z ∈ circleBSet a b j := hproj_eq ▸ hzL.2
          exact hfW_zero j hj z (Or.inl hzB)
        · have hzBB : z ∈ circleBBSet a b (j + 1) := ⟨hz₂, Nat.succ_pos j, hzL.2⟩
          exact hfW_zero (j + 1) (by omega) z (Or.inr hzBB)
      obtain ⟨f, hf_cont, hf_S, hf_L⟩ :=
        exists_continuous_eqOn_union_of_isClosed hS_closed hL_closed
          hfW_S_cont continuousOn_const hagree
      obtain ⟨ι, θ₁, θ₂, _, hθ_bd, _, hΛ_disj, hΛ_union⟩ :=
        exists_openCircleArc_partition_sphere_diff ht₁_pos hΓ_sub hΓ_closed hΓ_ne hfull
      let Λ : ι → Set ℂ :=
        fun μ ↦ {z : ℂ | ∃ θ ∈ Set.Ioo (θ₁ μ) (θ₂ μ), z = (t₁ : ℂ) * exp ((θ : ℂ) * I)}
      let X : ι → Set ℂ := fun μ ↦ annulusSector t₁ t₂ (θ₁ μ) (θ₂ μ)
      have hX_eq : ∀ μ,
          X μ = {z ∈ annulusOpen a b j | ((t₁ : ℂ) * (z / (‖z‖ : ℂ))) ∈ Λ μ} := by
        intro μ
        dsimp only [X, Λ]
        rw [← set_radialProj_mem_arc_eq_annulusSector ht₁_pos ht₁_pos]
        ext z
        simp [mem_annulusOpen_of_pos hj, t₁, t₂, and_assoc]
      refine ⟨f, ⟨hf_cont.continuousOn, Or.inr ⟨ι, X, ?_, ?_, ?_, ?_⟩⟩, fun z hz ↦ hf_S hz⟩
      · intro μ
        refine ⟨?_, isOpen_annulusSector ht₁_pos (hθ_bd μ).2, fun z hz ↦ ?_,
          isSimplyConnected_annulusSector ht₁_pos ht₁₂ (hθ_bd μ).1 (hθ_bd μ).2⟩
        · let r₀ : ℝ := (t₁ + t₂) / 2
          let θ₀ : ℝ := (θ₁ μ + θ₂ μ) / 2
          have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
          have hnorm : ‖(r₀ : ℂ) * exp ((θ₀ : ℂ) * I)‖ = r₀ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le,
              norm_exp_ofReal_mul_I, mul_one]
          refine ⟨(r₀ : ℂ) * exp ((θ₀ : ℂ) * I), ?_⟩
          rw [show ((r₀ : ℂ) * exp ((θ₀ : ℂ) * I) ∈ X μ) ↔
            (r₀ : ℂ) * exp ((θ₀ : ℂ) * I) ∈ annulusSector t₁ t₂ (θ₁ μ) (θ₂ μ) from Iff.rfl,
            mem_annulusSector]
          refine ⟨?_, ?_, θ₀, ?_, ?_⟩
          · rw [hnorm]; dsimp [r₀]; linarith
          · rw [hnorm]; dsimp [r₀]; linarith
          · exact ⟨by dsimp [θ₀]; linarith [(hθ_bd μ).1], by dsimp [θ₀]; linarith [(hθ_bd μ).1]⟩
          · rw [hnorm]
        · rw [mem_annulusOpen_of_pos hj]
          rw [show z ∈ X μ ↔ z ∈ annulusSector t₁ t₂ (θ₁ μ) (θ₂ μ) from Iff.rfl,
            mem_annulusSector] at hz
          exact ⟨hz.1, hz.2.1⟩
      · intro μ ν hne
        rw [hX_eq μ, hX_eq ν, Set.disjoint_left]
        intro z hzμ hzν
        exact (Set.disjoint_left.mp (hΛ_disj hne)) hzμ.2 hzν.2
      · intro μ z hz
        rw [hX_eq μ] at hz
        have hz_closed : z ∈ annulusClosed a b j := annulusOpen_subset_annulusClosed a b j hz.1
        have hproj_sdiff : ((t₁ : ℂ) * (z / (‖z‖ : ℂ))) ∈ circlePart a b j \ circleBSet a b j := by
          rw [circlePart_def, hΛ_union]
          exact Set.mem_iUnion.mpr ⟨μ, hz.2⟩
        exact b_ne_zero_of_radialProj_not_mem_circleBSet ha hb hab hj hz_closed hproj_sdiff
      · intro z ⟨hz_ann, hz_zero⟩
        have hz_not_S : z ∉ S := fun hzS ↦ by
          rw [hf_S hzS] at hz_zero
          exact hfW_S_ne z hzS hz_zero
        have hz_not_L : z ∉ L := fun hzL ↦ by
          have ha_ne := a_ne_zero_of_radialProj_mem_circleBSet ha hb hab hj hz_ann hzL.2
          rw [hf_L hzL] at hz_zero
          simp only [zero_mul, add_zero] at hz_zero
          exact ha_ne hz_zero
        have hz_open : z ∈ annulusOpen a b j := by
          rw [← annulusClosed_sdiff_circlePart_union hj]
          exact ⟨hz_ann, hz_not_S⟩
        have hz_ne : z ≠ 0 :=
          norm_pos_iff.mp (ht₁_pos.trans ((mem_annulusOpen_of_pos hj).mp hz_open).1)
        have hproj_sdiff : ((t₁ : ℂ) * (z / (‖z‖ : ℂ))) ∈ circlePart a b j \ circleBSet a b j :=
          ⟨radialProj_mem_circlePart ht₁_pos hz_ne, fun hB ↦ hz_not_L ⟨hz_ann, hB⟩⟩
        rw [circlePart_def, hΛ_union] at hproj_sdiff
        obtain ⟨μ, hμ⟩ := Set.mem_iUnion.mp hproj_sdiff
        refine Set.mem_iUnion.mpr ⟨μ, ?_⟩
        rw [hX_eq μ]
        exact ⟨hz_open, hμ⟩

/-- Definition `\label{13.11.2616}`: a function `f : ℂ → ℂ` is a preparation function for
`(a, b)` on `ℂ` if it is continuous on `ℂ` and either `a z + f z * b z ≠ 0` everywhere on `ℂ`,
or the zero set `{z : ℂ | a z + f z * b z = 0}` is covered by a pairwise disjoint family of
nonempty simply connected open sets `X μ ⊆ ℂ` on each of which `b` never vanishes. -/
def IsPreparationOnComplex (a b f : ℂ → ℂ) : Prop :=
  Continuous f ∧
    ((∀ z : ℂ, a z + f z * b z ≠ 0) ∨
      ∃ (ι : Type) (X : ι → Set ℂ),
        (∀ μ, (X μ).Nonempty ∧ IsOpen (X μ) ∧ IsSimplyConnected (X μ)) ∧
        Pairwise (fun μ ν ↦ Disjoint (X μ) (X ν)) ∧
        (∀ μ, ∀ z ∈ X μ, b z ≠ 0) ∧
        {z : ℂ | a z + f z * b z = 0} ⊆ ⋃ μ, X μ)

/-- Unfolding lemma for `IsPreparationOnComplex`. -/
theorem isPreparationOnComplex_def (a b f : ℂ → ℂ) :
    IsPreparationOnComplex a b f ↔
      Continuous f ∧
        ((∀ z : ℂ, a z + f z * b z ≠ 0) ∨
          ∃ (ι : Type) (X : ι → Set ℂ),
            (∀ μ, (X μ).Nonempty ∧ IsOpen (X μ) ∧ IsSimplyConnected (X μ)) ∧
            Pairwise (fun μ ν ↦ Disjoint (X μ) (X ν)) ∧
            (∀ μ, ∀ z ∈ X μ, b z ≠ 0) ∧
            {z : ℂ | a z + f z * b z = 0} ⊆ ⋃ μ, X μ) :=
  Iff.rfl

/-- Theorem `\label{13.11.2616--}`: for any continuous `a b : ℂ → ℂ` with no common zeros,
there exists a preparation function `f : ℂ → ℂ` for `(a, b)` on `ℂ`. -/
theorem exists_isPreparationOnComplex {a b : ℂ → ℂ}
    (ha : Continuous a) (hb : Continuous b)
    (hab : {z : ℂ | a z = 0} ∩ {z : ℂ | b z = 0} = ∅) :
    ∃ f : ℂ → ℂ, IsPreparationOnComplex a b f := by
  obtain ⟨fW, hfW_cont, hfW_ne0, hfW_ne, hfW_zero⟩ := exists_wallFun ha hb hab
  have hpiece : ∀ k : ℕ, ∃ fk : ℂ → ℂ, IsPreparationOnAnnulus a b (k + 1) fk ∧
      ∀ z ∈ circlePart a b (k + 1) ∪ circlePart a b (k + 2), fk z = fW z :=
    fun k ↦ exists_isPreparationOnAnnulus ha hb hab (Nat.succ_pos k) hfW_cont hfW_ne hfW_zero
  classical
  let F : ℕ → ℂ → ℂ
    | 0 => fW
    | k + 1 => Classical.choose (hpiece k)
  have hF_prep : ∀ k : ℕ, IsPreparationOnAnnulus a b (k + 1) (F (k + 1)) :=
    fun k ↦ (Classical.choose_spec (hpiece k)).1
  have hF_bdry : ∀ k : ℕ, ∀ z ∈ circlePart a b (k + 1) ∪ circlePart a b (k + 2),
      F (k + 1) z = fW z :=
    fun k ↦ (Classical.choose_spec (hpiece k)).2
  have huniv := iUnion_annulusClosed_eq_univ ha hb hab
  have hmem : ∀ z : ℂ, ∃ j : ℕ, z ∈ annulusClosed a b j := fun z ↦
    Set.mem_iUnion.mp (huniv ▸ Set.mem_univ z)
  let f : ℂ → ℂ := fun z ↦ F (Nat.find (hmem z)) z
  have hstrict := strictMono_omegaPart ha hb hab
  have hF_agree : ∀ j : ℕ, EqOn f (F j) (annulusClosed a b j) := by
    intro j z hz
    dsimp only [f]
    set m : ℕ := Nat.find (hmem z)
    have hm_le : m ≤ j := Nat.find_min' (hmem z) hz
    rcases eq_or_lt_of_le hm_le with rfl | hm_lt
    · rfl
    · have hm_mem : z ∈ annulusClosed a b m := Nat.find_spec (hmem z)
      have hj_pos : 0 < j := Nat.zero_lt_of_lt hm_lt
      have hj_lo : omegaPart a b j ≤ ‖z‖ := ((mem_annulusClosed_of_pos hj_pos).mp hz).1
      rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hm_pos
      · have h0_hi : ‖z‖ ≤ omegaPart a b 1 := mem_annulusClosed_zero.mp (hm0 ▸ hm_mem)
        have hj1 : j = 1 := by
          by_contra hne
          have hlt : omegaPart a b 1 < omegaPart a b j := hstrict (by omega)
          linarith
        subst hj1
        have hcirc : z ∈ circlePart a b 1 := mem_circlePart.mpr (le_antisymm h0_hi hj_lo)
        have hm_eq0 : F m z = F 0 z := by rw [← hm0]
        exact hm_eq0.trans (hF_bdry 0 z (Or.inl hcirc)).symm
      · have hm_hi : ‖z‖ ≤ omegaPart a b (m + 1) := ((mem_annulusClosed_of_pos hm_pos).mp hm_mem).2
        have hjm : j = m + 1 := by
          by_contra hne
          have hlt : omegaPart a b (m + 1) < omegaPart a b j := hstrict (by omega)
          linarith
        subst hjm
        have hcirc : z ∈ circlePart a b (m + 1) := mem_circlePart.mpr (le_antisymm hm_hi hj_lo)
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
        have hcirc1 : z ∈ circlePart a b (k + 2) := by
          rw [show k + 2 = m + 1 by omega]
          exact hcirc
        have hcirc2 : z ∈ circlePart a b (k + 1 + 1) := by
          rw [show k + 1 + 1 = m + 1 by omega]
          exact hcirc
        have h1 : F (k + 1) z = fW z := hF_bdry k z (Or.inr hcirc1)
        have h2 : F (k + 2) z = fW z := hF_bdry (k + 1) z (Or.inl hcirc2)
        rw [hk]
        exact h1.trans h2.symm
  have hf_cont : Continuous f := by
    refine (locallyFinite_annulusClosed ha hb hab).continuous huniv
      (isClosed_annulusClosed a b) fun j ↦ ?_
    rcases j with _ | k
    · exact (hfW_cont.mono (annulusClosed_zero_subset_wallSet a b)).congr (hF_agree 0)
    · exact (hF_prep k).1.congr (hF_agree (k + 1))
  refine ⟨f, hf_cont, ?_⟩
  by_cases hall : ∀ j : ℕ, ∀ z ∈ annulusClosed a b j, a z + f z * b z ≠ 0
  · left
    intro z
    obtain ⟨j, hj⟩ := hmem z
    exact hall j z hj
  · right
    push Not at hall
    let J : Type := {j : ℕ // ¬ ∀ z ∈ annulusClosed a b j, a z + f z * b z ≠ 0}
    have hJ_pos : ∀ j : J, 0 < j.1 := by
      intro ⟨j, hj⟩
      by_contra! hj0
      have hjz : j = 0 := Nat.eq_zero_of_le_zero hj0
      subst hjz
      apply hj
      intro z hz
      rw [hF_agree 0 hz]
      exact hfW_ne0 z hz
    have hJ_ex : ∀ j : J, ∃ (ι : Type) (X : ι → Set ℂ),
        (∀ μ, (X μ).Nonempty ∧ IsOpen (X μ) ∧ X μ ⊆ annulusOpen a b j.1 ∧
          IsSimplyConnected (X μ)) ∧
        Pairwise (fun μ ν ↦ Disjoint (X μ) (X ν)) ∧
        (∀ μ, ∀ z ∈ X μ, b z ≠ 0) ∧
        {z ∈ annulusClosed a b j.1 | a z + f z * b z = 0} ⊆ ⋃ μ, X μ := by
      intro j
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (hJ_pos j).ne'
      have hprep : IsPreparationOnAnnulus a b j.1 (F j.1) := hk ▸ hF_prep k
      rcases hprep.2 with hne | ⟨ι, X, hX, hdisj, hbne, hcov⟩
      · exfalso
        apply j.2
        intro z hz
        rw [hF_agree j.1 hz]
        exact hne z hz
      · refine ⟨ι, X, hX, hdisj, hbne, fun z ⟨hz_ann, hz_zero⟩ ↦ ?_⟩
        refine hcov ⟨hz_ann, ?_⟩
        rwa [← hF_agree j.1 hz_ann]
    let ιJ : J → Type := fun j ↦ Classical.choose (hJ_ex j)
    let XJ : ∀ j : J, ιJ j → Set ℂ := fun j ↦ Classical.choose (Classical.choose_spec (hJ_ex j))
    have hXJ_spec : ∀ j : J,
        (∀ μ, (XJ j μ).Nonempty ∧ IsOpen (XJ j μ) ∧ XJ j μ ⊆ annulusOpen a b j.1 ∧
          IsSimplyConnected (XJ j μ)) ∧
        Pairwise (fun μ ν ↦ Disjoint (XJ j μ) (XJ j ν)) ∧
        (∀ μ, ∀ z ∈ XJ j μ, b z ≠ 0) ∧
        {z ∈ annulusClosed a b j.1 | a z + f z * b z = 0} ⊆ ⋃ μ, XJ j μ :=
      fun j ↦ Classical.choose_spec (Classical.choose_spec (hJ_ex j))
    refine ⟨Σ j : J, ιJ j, fun ⟨j, μ⟩ ↦ XJ j μ, ?_, ?_, ?_, ?_⟩
    · rintro ⟨j, μ⟩
      have hspec := (hXJ_spec j).1 μ
      exact ⟨hspec.1, hspec.2.1, hspec.2.2.2⟩
    · rintro ⟨j₁, μ₁⟩ ⟨j₂, μ₂⟩ hne
      by_cases hj : j₁ = j₂
      · subst hj
        have hμ : μ₁ ≠ μ₂ := fun h ↦ hne (congrArg (Sigma.mk j₁) h)
        exact (hXJ_spec j₁).2.1 hμ
      · have hj_val : j₁.1 ≠ j₂.1 := fun h ↦ hj (Subtype.ext h)
        exact (annulusOpen_pairwise_disjoint a b hj_val).mono
          ((hXJ_spec j₁).1 μ₁).2.2.1 ((hXJ_spec j₂).1 μ₂).2.2.1
    · rintro ⟨j, μ⟩ z hz
      exact (hXJ_spec j).2.2.1 μ z hz
    · intro z hz
      obtain ⟨j, hj_mem⟩ := hmem z
      have hjJ : ¬ ∀ w ∈ annulusClosed a b j, a w + f w * b w ≠ 0 := by
        intro hfor
        exact hfor z hj_mem hz
      obtain ⟨μ, hμ⟩ := Set.mem_iUnion.mp ((hXJ_spec ⟨j, hjJ⟩).2.2.2 ⟨hj_mem, hz⟩)
      exact Set.mem_iUnion.mpr ⟨⟨⟨j, hjJ⟩, μ⟩, hμ⟩

end PreparationFunctions

end Complex

end
