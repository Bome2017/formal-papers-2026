module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Matthew Menezes, C. Gregory Plaxton,
   "Moore's Greedy Algorithm for Minimizing the Number of Late Jobs: Structure and
   Implementation", arXiv:2607.16347 (v1), https://arxiv.org/abs/2607.16347. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16347.FlowRank
public import Papers.arxiv_2607_16347.TierMatroid

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contraction to an Equal-Processing-Time Tier and Tierwise Edmonds Greedy

This module formalizes Section 6.2 (`Contraction to an Equal-Processing-Time Tier`,
`main.tex:1279–1438`) of Dean Matthew Menezes and C. Gregory Plaxton, *"Moore's Greedy Algorithm for
Minimizing the Number of Late Jobs: Structure and Implementation"* (`arXiv:2607.16347v1`), under
standard Lean axioms:

* **Contracted rank and tier deadline grid (`\eqref{eq:flow-tier-data}`)**: `contractedRank`,
  `TierDeadlineGrid`, `exists_tierDeadlineGrid`, `tierPrefixSet`, `rawTierCap`, `tierCap`,
  and `level_eq_tierCap`.
* **Contracted threshold formula (Lemma 6.1)**:
  `contractedThresholdFormula`.
* **Tier rank from contracted flow (Theorem 6)**:
  `tierMatroid_eq_nestedMatroid_of_tierGrid`, `tierMatroid_finsetRk_eq_floor_contractedRank`,
  `floor_contractedRank_indep_of_lower_tier`, and `tierMatroid_indep_iff_contractedRank_eq`.
* **SJF as tierwise Edmonds greedy (Corollary 7)**:
  `tierwise_edmonds_greedy`.

## Main declarations

* `contractedRank`, `contractedRank_def`.
* `TierDeadlineGrid`, `exists_tierDeadlineGrid`, `tierPrefixSet`, `rawTierCap`, `tierCap`,
  `level_eq_tierCap`.
* `contractedThresholdFormula`.
* `tierMatroid_eq_nestedMatroid_of_tierGrid`, `tierMatroid_finsetRk_eq_floor_contractedRank`,
  `floor_contractedRank_indep_of_lower_tier`, `tierMatroid_indep_iff_contractedRank_eq`.
* `tierwise_edmonds_greedy`.

## Source correspondence

In `main.tex` (`arXiv:2607.16347v1`, Section 6.2):

* Contracted rank `\rho_{A,p}(Y)`, tier deadline grid `0 = \tau_0 < \tau_1 < \dots < \tau_q`,
  tier data `\eqref{eq:flow-tier-data}`, and `\mathrm{level}(A, \alpha) = b_k`
  (`main.tex:1281–1325`): `contractedRank`, `TierDeadlineGrid`, `exists_tierDeadlineGrid`,
  `tierPrefixSet`, `rawTierCap`, `tierCap`, `level_eq_tierCap`.
* Lemma 6.1 (`\label{lem:contracted-threshold}`, `main.tex:1327–1376`):
  `contractedThresholdFormula`.
* Theorem 6 (`\label{thm:contracted-rank}`, `main.tex:1378–1420`):
  `tierMatroid_eq_nestedMatroid_of_tierGrid`, `tierMatroid_finsetRk_eq_floor_contractedRank`,
  `floor_contractedRank_indep_of_lower_tier`, `tierMatroid_indep_iff_contractedRank_eq`.
* Corollary 7 (`\label{cor:tierwise-edmonds}`, `main.tex:1422–1438`): `tierwise_edmonds_greedy`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2607_16347

private lemma monotone_map_inf' {ι α β : Type*} [LinearOrder α] [LinearOrder β]
    {f : α → β} (hf : Monotone f) (s : Finset ι) (hs : s.Nonempty) (g : ι → α) :
    f (s.inf' hs g) = s.inf' hs (fun i ↦ f (g i)) := by
  refine le_antisymm (Finset.le_inf' _ _ fun i hi ↦ hf (Finset.inf'_le _ hi)) ?_
  obtain ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_inf' hs g
  rw [heq]
  exact Finset.inf'_le (fun i ↦ f (g i)) hi₀

/-! ### 1. Contracted Rank and Tier Deadline Grid -/

/-- Contracted polymatroid rank `\rho_{A, p}(Y) = r(A \cup Y) - r(A)` (`main.tex:1285`). -/
@[expose] noncomputable def contractedRank {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    (C : ℝ) (A Y : Finset Job) : ℝ :=
  flowRank g (A ∪ Y) C - flowRank g A C

/-- Definitional formula for `contractedRank`. -/
theorem contractedRank_def {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    (C : ℝ) (A Y : Finset Job) :
    contractedRank g C A Y = flowRank g (A ∪ Y) C - flowRank g A C := rfl

/-- Sorted distinct deadlines `0 = \tau_0 < \tau_1 < \dots < \tau_q` of `A \cup E`
(`main.tex:1289`). -/
@[ext]
structure TierDeadlineGrid (A E : Finset Job) (q : ℕ) where
  /-- Grid points `\tau_0, \tau_1, \dots, \tau_q`. -/
  τ : Fin (q + 1) → ℝ
  /-- Initial grid point `\tau_0 = 0`. -/
  τ_zero : τ 0 = 0
  /-- Strict monotonicity `\tau_0 < \tau_1 < \dots < \tau_q`. -/
  strictMono : StrictMono τ
  /-- Every job in `A \cup E` has its deadline at some positive grid index `1 \le k \le q`. -/
  mem_range : ∀ α ∈ A ∪ E, ∃ k : Fin (q + 1), 0 < k.val ∧ α.d = τ k
  /-- Every positive grid index `1 \le k \le q` is the deadline of some job in `A \cup E`. -/
  surj : ∀ k : Fin (q + 1), 0 < k.val → ∃ α ∈ A ∪ E, α.d = τ k

/-- Every pair of finite job collections `(A, E)` admits a tier deadline grid. -/
theorem exists_tierDeadlineGrid (A E : Finset Job) :
    ∃ q : ℕ, Nonempty (TierDeadlineGrid A E q) := by
  obtain ⟨q, ⟨g⟩⟩ := exists_deadlineGrid (A ∪ E)
  exact ⟨q, ⟨⟨g.d, g.d_zero, g.strictMono, g.mem_range, g.surj⟩⟩⟩

/-- Deadline prefix set `D_k = \{\alpha \in E : \alpha.d \le \tau_k\}`
(`\eqref{eq:flow-tier-data}`). -/
@[expose] noncomputable def tierPrefixSet {A E : Finset Job} {q : ℕ}
    (tg : TierDeadlineGrid A E q) (k : Fin (q + 1)) : Finset Job :=
  E.filter (fun α ↦ α.d ≤ tg.τ k)

/-- Definitional formula for `tierPrefixSet`. -/
theorem tierPrefixSet_def {A E : Finset Job} {q : ℕ}
    (tg : TierDeadlineGrid A E q) (k : Fin (q + 1)) :
    tierPrefixSet tg k = E.filter (fun α ↦ α.d ≤ tg.τ k) := rfl

@[simp, grind =] theorem mem_tierPrefixSet_iff {A E : Finset Job} {q : ℕ}
    {tg : TierDeadlineGrid A E q} {k : Fin (q + 1)} {α : Job} :
    α ∈ tierPrefixSet tg k ↔ α ∈ E ∧ α.d ≤ tg.τ k :=
  Finset.mem_filter

@[simp] theorem tierPrefixSet_zero {A E : Finset Job} {q : ℕ}
    (tg : TierDeadlineGrid A E q) :
    tierPrefixSet tg 0 = ∅ := by
  rw [tierPrefixSet_def, Finset.filter_eq_empty_iff]
  intro α _ hle
  rw [tg.τ_zero] at hle
  exact not_le.mpr α.hd hle

theorem tierPrefixSet_mono {A E : Finset Job} {q : ℕ}
    (tg : TierDeadlineGrid A E q) :
    Monotone (tierPrefixSet tg) := by
  intro k₁ k₂ hk α hα
  obtain ⟨hαE, hαd⟩ := mem_tierPrefixSet_iff.mp hα
  exact mem_tierPrefixSet_iff.mpr ⟨hαE, hαd.trans (tg.strictMono.monotone hk)⟩

theorem tierPrefixSet_subset {A E : Finset Job} {q : ℕ}
    (tg : TierDeadlineGrid A E q) (k : Fin (q + 1)) :
    tierPrefixSet tg k ⊆ E :=
  Finset.filter_subset _ E

/-- Raw capacity `c_k = \lfloor (\tau_k - \mathrm{work}(A, \tau_k)) / p \rfloor`
(`\eqref{eq:flow-tier-data}`). -/
@[expose] noncomputable def rawTierCap {A E : Finset Job} {q : ℕ}
    (tg : TierDeadlineGrid A E q) (p : ℝ) (k : Fin (q + 1)) : ℤ :=
  ⌊(tg.τ k - workBefore A (tg.τ k)) / p⌋

/-- Definitional formula for `rawTierCap`. -/
theorem rawTierCap_def {A E : Finset Job} {q : ℕ}
    (tg : TierDeadlineGrid A E q) (p : ℝ) (k : Fin (q + 1)) :
    rawTierCap tg p k = ⌊(tg.τ k - workBefore A (tg.τ k)) / p⌋ := rfl

@[simp] theorem rawTierCap_zero {A E : Finset Job} {q : ℕ}
    (tg : TierDeadlineGrid A E q) (p : ℝ) :
    rawTierCap tg p 0 = 0 := by
  rw [rawTierCap_def, tg.τ_zero, workBefore_of_le_zero A le_rfl]
  simp

theorem rawTierCap_nonneg {A E : Finset Job} {q : ℕ}
    (tg : TierDeadlineGrid A E q) (hA : IsFeasible A) {p : ℝ} (hp : 0 < p)
    (k : Fin (q + 1)) :
    0 ≤ rawTierCap tg p k := by
  by_cases hk : 0 < k.val
  · have hτk : 0 < tg.τ k := tg.τ_zero ▸ tg.strictMono hk
    have hgap : 0 ≤ gap A (tg.τ k) := (feasibleGap A).2 hA (tg.τ k) hτk
    rw [rawTierCap_def, ← gap_def]
    exact Int.floor_nonneg.mpr (div_nonneg hgap hp.le)
  · have hk0 : k = 0 := Fin.ext (Nat.eq_zero_of_not_pos hk)
    rw [hk0, rawTierCap_zero]

/-- Suffix-minimum capacity `b_k = \min_{j \ge k} c_j` (`\eqref{eq:flow-tier-data}`). -/
@[expose] noncomputable def tierCap {A E : Finset Job} {q : ℕ}
    (tg : TierDeadlineGrid A E q) (p : ℝ) (k : Fin (q + 1)) : ℤ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun j : {j : Fin (q + 1) // k ≤ j} ↦ rawTierCap tg p j.1)

/-- Definitional formula for `tierCap`. -/
theorem tierCap_def {A E : Finset Job} {q : ℕ}
    (tg : TierDeadlineGrid A E q) (p : ℝ) (k : Fin (q + 1)) :
    tierCap tg p k = Finset.univ.inf' Finset.univ_nonempty
      (fun j : {j : Fin (q + 1) // k ≤ j} ↦ rawTierCap tg p j.1) := rfl

theorem tierCap_le_rawTierCap {A E : Finset Job} {q : ℕ}
    (tg : TierDeadlineGrid A E q) (p : ℝ) (k : Fin (q + 1)) :
    tierCap tg p k ≤ rawTierCap tg p k :=
  Finset.inf'_le _ (Finset.mem_univ (⟨k, le_rfl⟩ : {j : Fin (q + 1) // k ≤ j}))

theorem tierCap_le_of_le {A E : Finset Job} {q : ℕ}
    (tg : TierDeadlineGrid A E q) (p : ℝ) {k j : Fin (q + 1)} (hkj : k ≤ j) :
    tierCap tg p k ≤ rawTierCap tg p j :=
  Finset.inf'_le _ (Finset.mem_univ (⟨j, hkj⟩ : {j : Fin (q + 1) // k ≤ j}))

theorem exists_ge_tierCap_eq {A E : Finset Job} {q : ℕ}
    (tg : TierDeadlineGrid A E q) (p : ℝ) (k : Fin (q + 1)) :
    ∃ j : Fin (q + 1), k ≤ j ∧ tierCap tg p k = rawTierCap tg p j := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j : {j : Fin (q + 1) // k ≤ j} ↦ rawTierCap tg p j.1)
  exact ⟨j.1, j.2, hj⟩

theorem tierCap_mono {A E : Finset Job} {q : ℕ}
    (tg : TierDeadlineGrid A E q) (p : ℝ) :
    Monotone (tierCap tg p) := by
  intro k₁ k₂ hk
  refine Finset.le_inf' _ _ fun j _ ↦ ?_
  exact tierCap_le_of_le tg p (hk.trans j.2)

theorem tierCap_nonneg {A E : Finset Job} {q : ℕ}
    (tg : TierDeadlineGrid A E q) (hA : IsFeasible A) {p : ℝ} (hp : 0 < p)
    (k : Fin (q + 1)) :
    0 ≤ tierCap tg p k :=
  Finset.le_inf' _ _ fun j _ ↦ rawTierCap_nonneg tg hA hp j.1

@[simp] theorem tierCap_zero {A E : Finset Job} {q : ℕ}
    (tg : TierDeadlineGrid A E q) (hA : IsFeasible A) {p : ℝ} (hp : 0 < p) :
    tierCap tg p 0 = 0 :=
  le_antisymm ((tierCap_le_rawTierCap tg p 0).trans_eq (rawTierCap_zero tg p))
    (tierCap_nonneg tg hA hp 0)

private lemma slackAt_eq_inf_gap_tierGrid {A E : Finset Job} {q : ℕ}
    (tg : TierDeadlineGrid A E q) (k : Fin (q + 1)) :
    slackAt A (tg.τ k) =
      Finset.univ.inf' Finset.univ_nonempty
        (fun j : {j : Fin (q + 1) // k ≤ j} ↦ gap A (tg.τ j.1)) := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun j _ ↦ ?_
    let S_le : Finset (Fin (q + 1)) :=
      Finset.univ.filter (fun r : Fin (q + 1) ↦ r ≤ j.1 ∧ (r = k ∨ ∃ β ∈ A, β.d = tg.τ r))
    have hk_mem : k ∈ S_le := Finset.mem_filter.mpr ⟨Finset.mem_univ k, j.2, Or.inl rfl⟩
    let rStar : Fin (q + 1) := S_le.max' ⟨k, hk_mem⟩
    have hrStar_mem := Finset.mem_filter.mp (Finset.max'_mem S_le ⟨k, hk_mem⟩)
    have hrStar_le_j : rStar ≤ j.1 := hrStar_mem.2.1
    have hfilt_eq : A.filter (fun β ↦ β.d ≤ tg.τ j.1) = A.filter (fun β ↦ β.d ≤ tg.τ rStar) := by
      ext β
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hβA, hβj⟩ ↦ ⟨hβA, ?_⟩,
        fun ⟨hβA, hβr⟩ ↦ ⟨hβA, hβr.trans (tg.strictMono.monotone hrStar_le_j)⟩⟩
      obtain ⟨r, _, hβd⟩ := tg.mem_range β (Finset.mem_union_left _ hβA)
      have hrj : r ≤ j.1 := tg.strictMono.le_iff_le.mp (hβd ▸ hβj)
      have hr_mem : r ∈ S_le :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, hrj, Or.inr ⟨β, hβA, hβd⟩⟩
      exact hβd ▸ tg.strictMono.monotone (Finset.le_max' S_le r hr_mem)
    have hgap_le : gap A (tg.τ rStar) ≤ gap A (tg.τ j.1) := by
      rw [gap_def, gap_def, workBefore_def, workBefore_def, hfilt_eq]
      exact sub_le_sub_right (tg.strictMono.monotone hrStar_le_j) _
    rcases hrStar_mem.2.2 with hr_eq | ⟨β, hβA, hβd⟩
    · change rStar = k at hr_eq
      rw [hr_eq] at hgap_le
      exact (slackAt_le_gap A (tg.τ k)).trans hgap_le
    · have hkr : k ≤ rStar := Finset.le_max' S_le k hk_mem
      have hkd : tg.τ k ≤ β.d := hβd ▸ tg.strictMono.monotone hkr
      exact (slackAt_le_gap_of_mem hβA hkd).trans (hβd ▸ hgap_le)
  · rcases exists_eq_slackAt A (tg.τ k) with h | ⟨β, hβA, hkd, h⟩
    · rw [h]
      exact Finset.inf'_le _ (Finset.mem_univ (⟨k, le_rfl⟩ : {j : Fin (q + 1) // k ≤ j}))
    · obtain ⟨j, _, hβd⟩ := tg.mem_range β (Finset.mem_union_left _ hβA)
      have hkj : k ≤ j := tg.strictMono.le_iff_le.mp (hβd ▸ hkd)
      rw [h, hβd]
      exact Finset.inf'_le _ (Finset.mem_univ (⟨j, hkj⟩ : {j : Fin (q + 1) // k ≤ j}))

/-- For `\alpha \in E` with `\alpha.d = \tau_k` and `\alpha.p = p`,
`\mathrm{level}(A, \alpha) = b_k` (`main.tex:1304–1319`). -/
theorem level_eq_tierCap {A E : Finset Job} {q : ℕ}
    (tg : TierDeadlineGrid A E q) {p : ℝ} (hp : 0 < p)
    {α : Job} (_hαE : α ∈ E) {k : Fin (q + 1)} (hαd : α.d = tg.τ k) (hαp : α.p = p) :
    level A α = tierCap tg p k := by
  rw [level_def, hαd, hαp, slackAt_eq_inf_gap_tierGrid tg k]
  have hmono : Monotone (fun x : ℝ ↦ ⌊x / p⌋) :=
    fun x y hxy ↦ Int.floor_mono (div_le_div_of_nonneg_right hxy hp.le)
  rw [monotone_map_inf' hmono]
  simp_rw [gap_def]
  rfl

/-! ### 2. Lemma 6.1: Contracted Threshold Formula -/

private lemma thresholdCutVal_sub_work_eq {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    {p : ℝ} {A Y : Finset Job} (hA : A ⊆ tierLt S p) (hY : Y ⊆ tierEq S p)
    (l : Fin (m + 1)) :
    thresholdCutVal g (A ∪ Y) l - work A =
      gap A (g.d l) + ((Y.filter (fun α ↦ g.d l < α.d)).card : ℝ) * p := by
  have hdisj : Disjoint A Y := Finset.disjoint_left.mpr fun α hαA hαY ↦
    (mem_tierLt_iff.mp (hA hαA)).2.ne (mem_tierEq_iff.mp (hY hαY)).2
  have hfilt : (A ∪ Y).filter (fun α ↦ g.d l < α.d) =
      A.filter (fun α ↦ g.d l < α.d) ∪ Y.filter (fun α ↦ g.d l < α.d) :=
    Finset.filter_union _ A Y
  have hdisj_filt :
      Disjoint (A.filter (fun α ↦ g.d l < α.d)) (Y.filter (fun α ↦ g.d l < α.d)) :=
    hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum_Y : ∑ α ∈ Y.filter (fun α ↦ g.d l < α.d), α.p =
      ((Y.filter (fun α ↦ g.d l < α.d)).card : ℝ) * p := by
    rw [Finset.sum_congr rfl fun α hα ↦
      (mem_tierEq_iff.mp (hY (Finset.mem_filter.mp hα).1)).2, Finset.sum_const, nsmul_eq_mul]
  rw [thresholdCutVal_def, hfilt, Finset.sum_union hdisj_filt, hsum_Y,
    work_eq_workBefore_add_gt A (g.d l), gap_def]
  ring

private lemma inf_deadlineGrid_eq_inf_tierGrid {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    {p : ℝ} {A Y : Finset Job} (hA : A ⊆ tierLt S p) (hY : Y ⊆ tierEq S p)
    {q : ℕ} (tg : TierDeadlineGrid A (tierEq S p) q) :
    Finset.univ.inf' Finset.univ_nonempty
      (fun l : Fin (m + 1) ↦
        gap A (g.d l) + ((Y.filter (fun α ↦ g.d l < α.d)).card : ℝ) * p) =
    Finset.univ.inf' Finset.univ_nonempty
      (fun k : Fin (q + 1) ↦
        gap A (tg.τ k) + ((Y.filter (fun α ↦ tg.τ k < α.d)).card : ℝ) * p) := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun k _ ↦ ?_
    by_cases hk : 0 < k.val
    · obtain ⟨α, hαAE, hαd⟩ := tg.surj k hk
      have hαS : α ∈ S := by
        rcases Finset.mem_union.mp hαAE with hαA | hαE
        · exact tierLt_subset S p (hA hαA)
        · exact tierEq_subset S p hαE
      obtain ⟨l, _, hld⟩ := g.mem_range α hαS
      have hdl_eq : g.d l = tg.τ k := hld.symm.trans hαd
      refine (Finset.inf'_le _ (Finset.mem_univ l)).trans_eq ?_
      rw [hdl_eq]
    · have hk0 : k = 0 := Fin.ext (Nat.eq_zero_of_not_pos hk)
      refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin (m + 1)))).trans_eq ?_
      rw [hk0, g.d_zero, tg.τ_zero]
  · refine Finset.le_inf' _ _ fun l _ ↦ ?_
    let K_le : Finset (Fin (q + 1)) := Finset.univ.filter (fun k : Fin (q + 1) ↦ tg.τ k ≤ g.d l)
    have h0_mem : (0 : Fin (q + 1)) ∈ K_le := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ?_⟩
      rw [tg.τ_zero, ← g.d_zero]
      exact g.strictMono.monotone (Fin.zero_le l)
    let kStar : Fin (q + 1) := K_le.max' ⟨0, h0_mem⟩
    have hkStar_le : tg.τ kStar ≤ g.d l :=
      (Finset.mem_filter.mp (Finset.max'_mem K_le ⟨0, h0_mem⟩)).2
    have hno_between : ∀ β ∈ A ∪ tierEq S p, β.d ≤ g.d l → β.d ≤ tg.τ kStar := by
      intro β hβ hβl
      obtain ⟨k', _, hβd⟩ := tg.mem_range β hβ
      have hk'_mem : k' ∈ K_le := Finset.mem_filter.mpr ⟨Finset.mem_univ k', hβd ▸ hβl⟩
      exact hβd ▸ tg.strictMono.monotone (Finset.le_max' K_le k' hk'_mem)
    have hwb_eq : workBefore A (g.d l) = workBefore A (tg.τ kStar) := by
      rw [workBefore_def, workBefore_def]
      congr 1
      ext β
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hβA, hβl⟩ ↦ ⟨hβA, hno_between β (Finset.mem_union_left _ hβA) hβl⟩,
        fun ⟨hβA, hβk⟩ ↦ ⟨hβA, hβk.trans hkStar_le⟩⟩
    have hgap_le : gap A (tg.τ kStar) ≤ gap A (g.d l) := by
      rw [gap_def, gap_def, hwb_eq]
      exact sub_le_sub_right hkStar_le _
    have hfilt_Y : Y.filter (fun α ↦ tg.τ kStar < α.d) = Y.filter (fun α ↦ g.d l < α.d) := by
      ext α
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hαY, hlt⟩ ↦ ⟨hαY, ?_⟩, fun ⟨hαY, hlt⟩ ↦ ⟨hαY, hkStar_le.trans_lt hlt⟩⟩
      by_contra hle
      exact not_le.mpr hlt (hno_between α (Finset.mem_union_right _ (hY hαY)) (not_lt.mp hle))
    refine (Finset.inf'_le _ (Finset.mem_univ kStar)).trans ?_
    rw [hfilt_Y]
    exact add_le_add hgap_le le_rfl

/-- **Lemma 6.1 (`\label{lem:contracted-threshold}`, `main.tex:1327–1376`)**: for any job-set `S`,
`p > 0`, `A \in \mathrm{greedy}(S^{< p})`, `Y \subseteq S^{= p}`, `C > \mathrm{work}(S)`, and tier
deadline grid `tg` of `A \cup S^{= p}`,
`\lfloor \rho_{A, p}(Y) / p \rfloor = \min_{0 \le k \le q} (b_k + |Y \setminus D_k|)`. -/
theorem contractedThresholdFormula {S : Finset Job} {m : ℕ} (g : DeadlineGrid S m)
    (_hS : IsJobSet S) {p : ℝ} (hp : 0 < p)
    {A Y : Finset Job} (hA : A ∈ greedySets (tierLt S p)) (hY : Y ⊆ tierEq S p)
    {C : ℝ} (hC : work S < C) {q : ℕ} (tg : TierDeadlineGrid A (tierEq S p) q) :
    ⌊contractedRank g C A Y / p⌋ =
      Finset.univ.inf' Finset.univ_nonempty
        (fun k : Fin (q + 1) ↦ tierCap tg p k + ((Y \ tierPrefixSet tg k).card : ℤ)) := by
  have hA_lt : A ⊆ tierLt S p := subset_of_mem_greedySets hA
  have hAS : A ⊆ S := hA_lt.trans (tierLt_subset S p)
  have hYS : Y ⊆ S := hY.trans (tierEq_subset S p)
  have hAYS : A ∪ Y ⊆ S := Finset.union_subset hAS hYS
  have hrA : flowRank g A C = work A :=
    (isFeasible_iff_flowRank_eq_work g hAS hC).mp (isFeasible_of_mem_greedySets hA)
  have hsub_mono : Monotone (fun x : ℝ ↦ x - work A) := fun _ _ hxy ↦ sub_le_sub_right hxy _
  have hfloor_mono : Monotone (fun x : ℝ ↦ ⌊x / p⌋) :=
    fun _ _ hxy ↦ Int.floor_mono (div_le_div_of_nonneg_right hxy hp.le)
  have hcontract_eq :
      contractedRank g C A Y =
        Finset.univ.inf' Finset.univ_nonempty
          (fun k : Fin (q + 1) ↦
            gap A (tg.τ k) + ((Y.filter (fun α ↦ tg.τ k < α.d)).card : ℝ) * p) := by
    rw [contractedRank_def, hrA, thresholdCutFormula g hAYS hC, monotone_map_inf' hsub_mono]
    simp_rw [thresholdCutVal_sub_work_eq g hA_lt hY]
    exact inf_deadlineGrid_eq_inf_tierGrid g hA_lt hY tg
  have hraw_eq :
      ⌊contractedRank g C A Y / p⌋ =
        Finset.univ.inf' Finset.univ_nonempty
          (fun k : Fin (q + 1) ↦ rawTierCap tg p k + ((Y \ tierPrefixSet tg k).card : ℤ)) := by
    rw [hcontract_eq, monotone_map_inf' hfloor_mono]
    congr 1
    ext k
    have hsdiff_eq : Y \ tierPrefixSet tg k = Y.filter (fun α ↦ tg.τ k < α.d) := by
      ext α
      simp only [Finset.mem_sdiff, mem_tierPrefixSet_iff, Finset.mem_filter, not_and, not_le]
      exact ⟨fun ⟨hαY, hnot⟩ ↦ ⟨hαY, hnot (hY hαY)⟩, fun ⟨hαY, hlt⟩ ↦ ⟨hαY, fun _ ↦ hlt⟩⟩
    rw [← hsdiff_eq, gap_def, add_div, mul_div_cancel_right₀ _ hp.ne',
      ← Int.cast_natCast, Int.floor_add_intCast, rawTierCap_def]
  rw [hraw_eq]
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' _ _ fun k _ ↦ ?_
    obtain ⟨j, hkj, hcap_eq⟩ := exists_ge_tierCap_eq tg p k
    have hsdiff_sub : Y \ tierPrefixSet tg j ⊆ Y \ tierPrefixSet tg k :=
      Finset.sdiff_subset_sdiff Finset.Subset.rfl (tierPrefixSet_mono tg hkj)
    have hcard_le : ((Y \ tierPrefixSet tg j).card : ℤ) ≤ ((Y \ tierPrefixSet tg k).card : ℤ) :=
      Int.ofNat_le.mpr (Finset.card_le_card hsdiff_sub)
    refine (Finset.inf'_le _ (Finset.mem_univ j)).trans ?_
    rw [hcap_eq]
    exact add_le_add le_rfl hcard_le
  · refine Finset.le_inf' _ _ fun k _ ↦ ?_
    refine (Finset.inf'_le _ (Finset.mem_univ k)).trans ?_
    exact add_le_add (tierCap_le_rawTierCap tg p k) le_rfl

/-! ### 3. Theorem 6: Tier Rank from Contracted Flow -/

/-- Equivalent nested-matroid representation of `tierMatroid S p` on `S^{= p}` using the deadline
prefix chain `D_k` and capacities `b_k` (`main.tex:1320–1325, 1391–1396`). -/
theorem tierMatroid_eq_nestedMatroid_of_tierGrid {S : Finset Job} (hS : IsJobSet S)
    {p : ℝ} (hp : 0 < p) {A : Finset Job} (hA : A ∈ greedySets (tierLt S p))
    {q : ℕ} (tg : TierDeadlineGrid A (tierEq S p) q)
    (hL : Monotone (fun k : Fin (q + 1) ↦ (tierPrefixSet tg k : Set Job))) :
    tierMatroid S p =
      Matroid.nestedMatroid (tierEq S p : Set Job)
        (fun k : Fin (q + 1) ↦ (tierPrefixSet tg k : Set Job))
        hL (fun k : Fin (q + 1) ↦ (tierCap tg p k).toNat) := by
  classical
  let E := tierEq S p
  let L_lev : Fin (E.card + 1) → Set Job :=
    fun i ↦ {α ∈ (E : Set Job) | level A α ≤ (i.val : ℤ)}
  have hL_lev : Monotone L_lev := fun i j hij α ⟨hαE, hαlev⟩ ↦
    ⟨hαE, hαlev.trans (Int.ofNat_le.mpr (Fin.le_iff_val_le_val.mp hij))⟩
  have hA_feas : IsFeasible A := isFeasible_of_mem_greedySets hA
  rw [tierMatroid_eq_nestedMatroid hS hp hA hL_lev]
  refine Matroid.ext_indep rfl fun I hIE ↦ ?_
  have hIfin : I.Finite := E.finite_toSet.subset hIE
  set X := hIfin.toFinset
  have hXI : (X : Set Job) = I := hIfin.coe_toFinset
  have hXE : X ⊆ E := Finset.coe_subset.mp (hXI.symm ▸ hIE)
  rw [← hXI, Matroid.nestedMatroid_indep_coe_finset_iff_filter (E : Set Job) L_lev hL_lev,
    Matroid.nestedMatroid_indep_coe_finset_iff_filter (E : Set Job) _ hL,
    and_iff_right (Finset.coe_subset.mpr hXE), and_iff_right (Finset.coe_subset.mpr hXE)]
  constructor
  · intro hlev k
    by_cases hcap_le : (tierCap tg p k).toNat ≤ E.card
    · let idx : Fin (E.card + 1) := ⟨(tierCap tg p k).toNat, Nat.lt_succ_of_le hcap_le⟩
      have hsub : X.filter (· ∈ (tierPrefixSet tg k : Set Job)) ⊆ X.filter (· ∈ L_lev idx) := by
        intro α hα
        obtain ⟨hαX, hαD⟩ := Finset.mem_filter.mp hα
        obtain ⟨hαE, hαd⟩ := mem_tierPrefixSet_iff.mp (Finset.mem_coe.mp hαD)
        obtain ⟨k', _, hαd'⟩ := tg.mem_range α (Finset.mem_union_right _ hαE)
        have hk'k : k' ≤ k := tg.strictMono.le_iff_le.mp (hαd' ▸ hαd)
        have hlev_le : level A α ≤ tierCap tg p k := by
          rw [level_eq_tierCap tg hp hαE hαd' (mem_tierEq_iff.mp hαE).2]
          exact tierCap_mono tg p hk'k
        refine Finset.mem_filter.mpr ⟨hαX, Finset.mem_coe.mpr hαE, ?_⟩
        change level A α ≤ ((tierCap tg p k).toNat : ℤ)
        rw [Int.ofNat_toNat, max_eq_left (tierCap_nonneg tg hA_feas hp k)]
        exact hlev_le
      exact (Finset.card_le_card hsub).trans (hlev idx)
    · have hcard_lt : E.card < (tierCap tg p k).toNat := Nat.not_le.mp hcap_le
      exact ((Finset.card_filter_le _ _).trans (Finset.card_le_card hXE)).trans hcard_lt.le
  · intro hcap i
    set F := X.filter (· ∈ L_lev i)
    by_cases hFne : F.Nonempty
    · obtain ⟨αMax, hαMax_F, hαMax_max⟩ := F.exists_max_image Job.d hFne
      obtain ⟨hαMax_X, hαMax_L⟩ := Finset.mem_filter.mp hαMax_F
      have hαMax_E : αMax ∈ E := hXE hαMax_X
      obtain ⟨k, _, hαMax_d⟩ := tg.mem_range αMax (Finset.mem_union_right _ hαMax_E)
      have hcap_le_i : (tierCap tg p k).toNat ≤ i.val := by
        have hlev_eq : level A αMax = tierCap tg p k :=
          level_eq_tierCap tg hp hαMax_E hαMax_d (mem_tierEq_iff.mp hαMax_E).2
        have hlev_le : level A αMax ≤ (i.val : ℤ) := hαMax_L.2
        rw [hlev_eq] at hlev_le
        exact Int.toNat_le.mpr hlev_le
      have hF_sub : F ⊆ X.filter (· ∈ (tierPrefixSet tg k : Set Job)) := by
        intro β hβ
        obtain ⟨hβX, hβL⟩ := Finset.mem_filter.mp hβ
        refine Finset.mem_filter.mpr ⟨hβX, Finset.mem_coe.mpr (mem_tierPrefixSet_iff.mpr ?_)⟩
        exact ⟨hXE hβX, hαMax_d ▸ hαMax_max β hβ⟩
      exact (Finset.card_le_card hF_sub).trans ((hcap k).trans hcap_le_i)
    · rw [Finset.not_nonempty_iff_eq_empty] at hFne
      rw [hFne, Finset.card_empty]
      exact Nat.zero_le _

/-- **Theorem 6 (`\label{thm:contracted-rank}`, part 1, `main.tex:1378–1416`)**: for `p > 0`,
`A \in \mathrm{greedy}(S^{< p})`, `Y \subseteq S^{= p}`, and `C > \mathrm{work}(S)`, the tier
matroid rank of `Y` equals `\lfloor \rho_{A, p}(Y) / p \rfloor`. -/
theorem tierMatroid_finsetRk_eq_floor_contractedRank {S : Finset Job} {m : ℕ}
    (g : DeadlineGrid S m) (hS : IsJobSet S) {p : ℝ} (hp : 0 < p)
    {A Y : Finset Job} (hA : A ∈ greedySets (tierLt S p)) (hY : Y ⊆ tierEq S p)
    {C : ℝ} (hC : work S < C) :
    ((tierMatroid S p).finsetRk Y : ℤ) = ⌊contractedRank g C A Y / p⌋ := by
  obtain ⟨q, ⟨tg⟩⟩ := exists_tierDeadlineGrid A (tierEq S p)
  have hA_feas : IsFeasible A := isFeasible_of_mem_greedySets hA
  let L : Fin (q + 1) → Set Job := fun k ↦ (tierPrefixSet tg k : Set Job)
  have hL : Monotone L := fun k₁ k₂ hk ↦ Finset.coe_subset.mpr (tierPrefixSet_mono tg hk)
  let b : Fin (q + 1) → ℕ := fun k ↦ (tierCap tg p k).toNat
  have hL0 : L 0 = ∅ := by simp [L]
  have hb0 : b 0 = 0 := by simp [b, tierCap_zero tg hA_feas hp]
  rw [tierMatroid_eq_nestedMatroid_of_tierGrid hS hp hA tg hL,
    Matroid.nestedMatroid_finsetRk_eq_inf' (tierEq S p : Set Job) L hL b hL0 hb0
      (Finset.coe_subset.mpr hY),
    monotone_map_inf' (fun _ _ h ↦ Int.ofNat_le.mpr h),
    contractedThresholdFormula g hS hp hA hY hC tg]
  congr 1
  ext k
  have hncard : ((Y : Set Job) \ L k).ncard = (Y \ tierPrefixSet tg k).card := by
    rw [← Finset.coe_sdiff, Set.ncard_coe_finset]
  have hb_cast : (b k : ℤ) = tierCap tg p k :=
    Int.toNat_of_nonneg (tierCap_nonneg tg hA_feas hp k)
  rw [Nat.cast_add, hncard, hb_cast]

/-- **Theorem 6 (`\label{thm:contracted-rank}`, part 2, `main.tex:1386`)**:
`\lfloor \rho_{A, p}(Y) / p \rfloor` is independent of the choice of
`A \in \mathrm{greedy}(S^{< p})`. -/
theorem floor_contractedRank_indep_of_lower_tier {S : Finset Job} {m : ℕ}
    (g : DeadlineGrid S m) (hS : IsJobSet S) {p : ℝ} (hp : 0 < p)
    {A₁ A₂ Y : Finset Job} (hA₁ : A₁ ∈ greedySets (tierLt S p))
    (hA₂ : A₂ ∈ greedySets (tierLt S p)) (hY : Y ⊆ tierEq S p)
    {C : ℝ} (hC : work S < C) :
    ⌊contractedRank g C A₁ Y / p⌋ = ⌊contractedRank g C A₂ Y / p⌋ := by
  rw [← tierMatroid_finsetRk_eq_floor_contractedRank g hS hp hA₁ hY hC,
    ← tierMatroid_finsetRk_eq_floor_contractedRank g hS hp hA₂ hY hC]

/-- **Theorem 6 (`\label{thm:contracted-rank}`, part 3, `main.tex:1386–1388, 1417–1420`)**:
a subset `Y \subseteq S^{= p}` is independent in `\mathcal{M}_{S, p}` if and only if
`\rho_{A, p}(Y) = p |Y|`. -/
theorem tierMatroid_indep_iff_contractedRank_eq {S : Finset Job} {m : ℕ}
    (g : DeadlineGrid S m) (hS : IsJobSet S) {p : ℝ} (hp : 0 < p)
    {A Y : Finset Job} (hA : A ∈ greedySets (tierLt S p)) (hY : Y ⊆ tierEq S p)
    {C : ℝ} (hC : work S < C) :
    (tierMatroid S p).Indep (Y : Set Job) ↔ contractedRank g C A Y = p * (Y.card : ℝ) := by
  have hA_lt : A ⊆ tierLt S p := subset_of_mem_greedySets hA
  have hAS : A ⊆ S := hA_lt.trans (tierLt_subset S p)
  have hYS : Y ⊆ S := hY.trans (tierEq_subset S p)
  have hAYS : A ∪ Y ⊆ S := Finset.union_subset hAS hYS
  have hrA : flowRank g A C = work A :=
    (isFeasible_iff_flowRank_eq_work g hAS hC).mp (isFeasible_of_mem_greedySets hA)
  have hupper : contractedRank g C A Y ≤ p * (Y.card : ℝ) := by
    rw [contractedRank_def, hrA, thresholdCutFormula g hAYS hC]
    have h0 := sub_le_sub_right
      (Finset.inf'_le (thresholdCutVal g (A ∪ Y)) (Finset.mem_univ (0 : Fin (m + 1)))) (work A)
    rw [thresholdCutVal_sub_work_eq g hA_lt hY 0, gap_of_le_zero A (by simp [g.d_zero]),
      g.d_zero, zero_add] at h0
    have hfilt0 : Y.filter (fun α ↦ (0 : ℝ) < α.d) = Y :=
      Finset.filter_true_of_mem fun α _ ↦ α.hd
    rw [hfilt0, mul_comm] at h0
    exact h0
  rw [Matroid.indep_coe_finset_iff_finsetRk_eq_card, ← Int.ofNat_inj,
    tierMatroid_finsetRk_eq_floor_contractedRank g hS hp hA hY hC]
  constructor
  · intro hfloor
    have hle : ((Y.card : ℤ) : ℝ) ≤ contractedRank g C A Y / p :=
      hfloor ▸ Int.floor_le (contractedRank g C A Y / p)
    rw [Int.cast_natCast, le_div_iff₀ hp] at hle
    linarith
  · intro heq
    rw [heq, mul_div_cancel_left₀ _ hp.ne', ← Int.cast_natCast, Int.floor_intCast]

/-! ### 4. Corollary 7: SJF is Tierwise Edmonds Greedy -/

/-- **Corollary 7 (`\label{cor:tierwise-edmonds}`, `main.tex:1422–1438`)**: given an accepted
lower-tier set `A \in \mathrm{greedy}(S^{< p})`, an independent slice `Y \subseteq S^{= p}` of
`\mathcal{M}_{S, p}`, and `\alpha \in S^{= p} \setminus Y`, adjoining `\alpha` to `A \cup Y` is
feasible if and only if `\mathrm{rank}_{\mathcal{M}_{S, p}}(Y \cup \{\alpha\}) =
\mathrm{rank}_{\mathcal{M}_{S, p}}(Y) + 1`. -/
theorem tierwise_edmonds_greedy {S : Finset Job} (hS : IsJobSet S) {p : ℝ} (hp : 0 < p)
    {A Y : Finset Job} (hA : A ∈ greedySets (tierLt S p)) (hY : Y ⊆ tierEq S p)
    (hYind : (tierMatroid S p).Indep (Y : Set Job)) {α : Job} (hα : α ∈ tierEq S p \ Y)
    {C : ℝ} (hC : work S < C) :
    IsFeasible (insert α (A ∪ Y)) ↔
      (tierMatroid S p).finsetRk (insert α Y) = (tierMatroid S p).finsetRk Y + 1 := by
  obtain ⟨m, ⟨g⟩⟩ := exists_deadlineGrid S
  obtain ⟨hαE, hαY⟩ := Finset.mem_sdiff.mp hα
  have hαp : α.p = p := (mem_tierEq_iff.mp hαE).2
  have hαS : α ∈ S := tierEq_subset S p hαE
  have hA_lt : A ⊆ tierLt S p := subset_of_mem_greedySets hA
  have hAS : A ⊆ S := hA_lt.trans (tierLt_subset S p)
  have hYS : Y ⊆ S := hY.trans (tierEq_subset S p)
  have hAYS : A ∪ Y ⊆ S := Finset.union_subset hAS hYS
  have hinsY_sub : insert α Y ⊆ tierEq S p := Finset.insert_subset hαE hY
  have hα_not_AY : α ∉ A ∪ Y := by
    rw [Finset.mem_union, not_or]
    exact ⟨fun hαA ↦ (mem_tierLt_iff.mp (hA_lt hαA)).2.ne hαp, hαY⟩
  have hrA : flowRank g A C = work A :=
    (isFeasible_iff_flowRank_eq_work g hAS hC).mp (isFeasible_of_mem_greedySets hA)
  have hAY_contract : contractedRank g C A Y = p * (Y.card : ℝ) :=
    (tierMatroid_indep_iff_contractedRank_eq g hS hp hA hY hC).mp hYind
  have hdisj_AY : Disjoint A Y := Finset.disjoint_left.mpr fun β hβA hβY ↦
    (mem_tierLt_iff.mp (hA_lt hβA)).2.ne (mem_tierEq_iff.mp (hY hβY)).2
  have hwork_Y : work Y = p * (Y.card : ℝ) := by
    rw [work_def, Finset.sum_congr rfl fun β hβ ↦ (mem_tierEq_iff.mp (hY hβ)).2,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hAY_feas : IsFeasible (A ∪ Y) := by
    rw [isFeasible_iff_flowRank_eq_work g hAYS hC, work_union_of_disjoint hdisj_AY, hwork_Y]
    linarith [contractedRank_def g C A Y]
  have hins_union : insert α (A ∪ Y) = A ∪ insert α Y := by
    ext β
    simp only [Finset.mem_insert, Finset.mem_union]
    tauto
  rw [isFeasible_insert_iff_flowRank_sub g hAYS hAY_feas
      (Finset.mem_sdiff.mpr ⟨hαS, hα_not_AY⟩) hC,
    hins_union, hαp]
  have hmarg_iff :
      flowRank g (A ∪ insert α Y) C - flowRank g (A ∪ Y) C = p ↔
        contractedRank g C A (insert α Y) = p * ((insert α Y).card : ℝ) := by
    rw [contractedRank_def] at hAY_contract
    rw [contractedRank_def, Finset.card_insert_of_notMem hαY, Nat.cast_add, Nat.cast_one]
    constructor <;> intro h <;> linarith
  rw [hmarg_iff, ← tierMatroid_indep_iff_contractedRank_eq g hS hp hA hinsY_sub hC,
    Matroid.indep_coe_finset_iff_finsetRk_eq_card, Finset.card_insert_of_notMem hαY,
    hYind.finsetRk_eq_card]

end Papers.arxiv_2607_16347
