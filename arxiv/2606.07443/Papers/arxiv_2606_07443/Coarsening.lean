module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Ghazi, Jawad Nasser, Flavio Calmon,
   and Ibrahim Issa, "Sort, Partition, Randomize: Optimal Binary Hypothesis Testing under Local
   Differential Privacy", arXiv:2606.07443 (v1), https://arxiv.org/abs/2606.07443v1. Original
   paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2606_07443.Defs
public import Papers.arxiv_2606_07443.Perturbations
public import Papers.arxiv_2606_07443.Reduction
public import Papers.arxiv_2606_07443.StaircaseRefinement

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LR-Contiguous Staircase Refinements and Coarsening of SPR Mechanisms

This module formalizes the singleton $k$-ary randomized response special case of
sort--partition--randomize (SPR) mechanisms, proves that every extreme point of the fixed-output
joint range admits a staircase refinement whose active columns have likelihood-ratio-contiguous
high sets, and establishes that nontrivial deterministic coarsenings of SPR mechanisms never yield
extreme points of the joint range:

1. **Singleton $k$-ary randomized response special case**:
   `Papers.arxiv_2606_07443.LRPartition.singleton`,
   `Papers.arxiv_2606_07443.LRPartition.singleton_def`,
   `Papers.arxiv_2606_07443.LRPartition.singleton_block`, and
   `Papers.arxiv_2606_07443.sprChannel_singleton_apply`.
2. **LR-contiguous staircase refinement of extreme points**:
   `Papers.arxiv_2606_07443.extremePoints_admit_lrContiguous_staircase_refinement`.
3. **Non-extremality of nontrivial SPR coarsenings**:
   `Papers.arxiv_2606_07443.not_mem_extremePoints_of_nontrivial_coarsening` and
   `Papers.arxiv_2606_07443.not_mem_extremePoints_of_nontrivial_coarsening_pos`.

## Main declarations

- `Papers.arxiv_2606_07443.LRPartition.singleton`,
  `Papers.arxiv_2606_07443.LRPartition.singleton_def`,
  `Papers.arxiv_2606_07443.LRPartition.singleton_block`,
  `Papers.arxiv_2606_07443.sprChannel_singleton_apply`:
  singleton partition of $\mathrm{Fin}\,k$ into $k$ singletons and specialization of $Q^\pi$ to
  standard $k$-ary randomized response.
- `Papers.arxiv_2606_07443.extremePoints_admit_lrContiguous_staircase_refinement`:
  every extreme point of $\mathcal{R}_Y(p, q)$ under strict extended likelihood-ratio ordering is
  realized via deterministic post-processing of a staircase $\varepsilon$-LDP channel whose active
  columns have LR-contiguous high sets.
- `Papers.arxiv_2606_07443.not_mem_extremePoints_of_nontrivial_coarsening`,
  `Papers.arxiv_2606_07443.not_mem_extremePoints_of_nontrivial_coarsening_pos`:
  deterministic post-processing $\tau \circ Q^\pi$ with $1 < |\tau([s])| < s$ never produces an
  extreme point of $\mathcal{R}_Y(p, q)$.

## Source correspondence

From `arXiv:2606.07443v1` (`sections/02_setup_and_spr.tex`,
`sections/04_geometry_of_spr_optimality.tex`,
`appendix/A_extreme_refinements/A0_overview.tex`, and
`appendix/C_coarsening_spr.tex`), proved under standard Lean
axioms:
- Section 2, Remark on singleton $k$-ary randomized response (`02_setup_and_spr.tex`):
  `LRPartition.singleton`, `LRPartition.singleton_def`, `LRPartition.singleton_block`,
  `sprChannel_singleton_apply`.
- Section 4 and Appendix A:
  `extremePoints_admit_lrContiguous_staircase_refinement`.
- Section 4 and Appendix C:
  `not_mem_extremePoints_of_nontrivial_coarsening`,
  `not_mem_extremePoints_of_nontrivial_coarsening_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_07443

open scoped BigOperators
open InformationTheory MeasureTheory ProbabilityTheory Set

section SingletonRandomizedResponse

/-- The singleton LR-contiguous partition $\pi = (\{0\}, \dots, \{k-1\})$ of $\mathrm{Fin}\,k$
into $k$ singleton blocks. -/
def LRPartition.singleton (k : ℕ) : LRPartition k k where
  block j := Finset.Icc j j
  nonempty j := ⟨j, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩
  interval j := ⟨j, j, le_rfl, rfl⟩
  ordered j₁ j₂ hlt x hx y hy := by
    rw [Finset.mem_Icc] at hx hy
    have hxj : x = j₁ := le_antisymm hx.2 hx.1
    have hyj : y = j₂ := le_antisymm hy.2 hy.1
    rwa [hxj, hyj]
  cover x := ⟨x, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩

/-- Unfolding formula for `Papers.arxiv_2606_07443.LRPartition.singleton`. -/
lemma LRPartition.singleton_def (k : ℕ) (j : Fin k) :
    (LRPartition.singleton k).block j = Finset.Icc j j := by rfl

/-- Each block of `LRPartition.singleton k` is the singleton `{j}`. -/
@[simp, grind =]
lemma LRPartition.singleton_block (k : ℕ) (j : Fin k) :
    (LRPartition.singleton k).block j = {j} := by
  rw [LRPartition.singleton_def]
  exact Finset.Icc_self j

/-- For the singleton partition `LRPartition.singleton k`, the SPR channel `sprChannel ε`
specializes to standard $k$-ary randomized response: $e^\varepsilon / (e^\varepsilon + k - 1)$ on
the diagonal $x = j$ and $1 / (e^\varepsilon + k - 1)$ off the diagonal. -/
theorem sprChannel_singleton_apply {k : ℕ} (ε : ℝ) (x j : Fin k) :
    sprChannel ε (LRPartition.singleton k) x j =
      (if x = j then Real.exp ε else 1) / (Real.exp ε + (k : ℝ) - 1) := by
  rw [sprChannel_apply, LRPartition.singleton_block]
  simp only [Finset.mem_singleton]

end SingletonRandomizedResponse

section ExtremeStaircaseRefinement

private lemma pushforwardDist_postProcess_eq_of_injOn_support {k m : ℕ} {Y : Type*}
    [DecidableEq Y] {Q₁ Q₂ : Fin k → Fin m → ℝ} {S : Finset (Fin m)} {τ : Fin m → Y}
    (hsupp : ∀ i y, y ∉ S → Q₁ i y = Q₂ i y)
    (hinj : Set.InjOn τ (S : Set (Fin m))) (r : Fin k → ℝ)
    (heq : pushforwardDist (postProcess τ Q₁) r = pushforwardDist (postProcess τ Q₂) r) :
    pushforwardDist Q₁ r = pushforwardDist Q₂ r := by
  ext y₀
  by_cases hy₀ : y₀ ∈ S
  · have hz := congrFun heq (τ y₀)
    rw [pushforwardDist_postProcess, pushforwardDist_postProcess] at hz
    have hsub : ∀ y ∈ Finset.univ.filter (fun y ↦ τ y = τ y₀),
        y ≠ y₀ → pushforwardDist Q₁ r y = pushforwardDist Q₂ r y := by
      intro y hy hne
      have hτ : τ y = τ y₀ := (Finset.mem_filter.mp hy).2
      have hnotS : y ∉ S := fun hyS ↦ hne (hinj hyS hy₀ hτ)
      rw [pushforwardDist_apply, pushforwardDist_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hsupp i y hnotS]
    have hmem : y₀ ∈ Finset.univ.filter (fun y ↦ τ y = τ y₀) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, rfl⟩
    have h1 := (Finset.add_sum_erase _ (fun y ↦ pushforwardDist Q₁ r y) hmem).symm
    have h2 := (Finset.add_sum_erase _ (fun y ↦ pushforwardDist Q₂ r y) hmem).symm
    have herase :
        ∑ y ∈ (Finset.univ.filter (fun y ↦ τ y = τ y₀)).erase y₀, pushforwardDist Q₁ r y =
          ∑ y ∈ (Finset.univ.filter (fun y ↦ τ y = τ y₀)).erase y₀, pushforwardDist Q₂ r y :=
      Finset.sum_congr rfl fun y hy ↦
        hsub y (Finset.mem_erase.mp hy).2 (Finset.mem_erase.mp hy).1
    linarith
  · rw [pushforwardDist_apply, pushforwardDist_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hsupp i y₀ hy₀]

private lemma postProcess_ne_of_injOn_support {k m : ℕ} {Y : Type*} [DecidableEq Y]
    {p q : Fin k → ℝ} {Q₁ Q₂ : Fin k → Fin m → ℝ} {S : Finset (Fin m)} {τ : Fin m → Y}
    (hsupp : ∀ i y, y ∉ S → Q₁ i y = Q₂ i y)
    (hne : (pushforwardDist Q₁ p, pushforwardDist Q₁ q) ≠
      (pushforwardDist Q₂ p, pushforwardDist Q₂ q))
    (hinj : Set.InjOn τ (S : Set (Fin m))) :
    (pushforwardDist (postProcess τ Q₁) p, pushforwardDist (postProcess τ Q₁) q) ≠
      (pushforwardDist (postProcess τ Q₂) p, pushforwardDist (postProcess τ Q₂) q) := by
  intro heq
  rw [Prod.mk.injEq] at heq
  exact hne (Prod.ext
    (pushforwardDist_postProcess_eq_of_injOn_support hsupp hinj p heq.1)
    (pushforwardDist_postProcess_eq_of_injOn_support hsupp hinj q heq.2))

private lemma postProcess_midpoint_pushforward {k m : ℕ} {Y : Type*} [DecidableEq Y]
    {p q : Fin k → ℝ} {Q Q₁ Q₂ : Fin k → Fin m → ℝ} (τ : Fin m → Y)
    (hmid : (pushforwardDist Q p, pushforwardDist Q q) =
      (1 / 2 : ℝ) • (pushforwardDist Q₁ p, pushforwardDist Q₁ q) +
        (1 / 2 : ℝ) • (pushforwardDist Q₂ p, pushforwardDist Q₂ q)) :
    (pushforwardDist (postProcess τ Q) p, pushforwardDist (postProcess τ Q) q) =
      (1 / 2 : ℝ) •
        (pushforwardDist (postProcess τ Q₁) p, pushforwardDist (postProcess τ Q₁) q) +
      (1 / 2 : ℝ) •
        (pushforwardDist (postProcess τ Q₂) p, pushforwardDist (postProcess τ Q₂) q) := by
  rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq] at hmid ⊢
  refine ⟨?_, ?_⟩ <;> ext z <;>
    rw [pushforwardDist_postProcess] <;>
    simp only [Pi.add_apply, Pi.smul_apply, pushforwardDist_postProcess, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib] <;>
    refine Finset.sum_congr rfl fun y _ ↦ ?_
  · have hy := congrFun hmid.1 y
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hy
  · have hy := congrFun hmid.2 y
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hy

/-- **Extreme points admit LR-contiguous staircase refinements**: under strict extended
likelihood-ratio ordering of $p, q$, every extreme point $(u, v)$ of $\mathcal{R}_Y(p, q)$
($\varepsilon > 0$) is realized as $((\tau \circ \widetilde{Q})^\top p,
(\tau \circ \widetilde{Q})^\top q)$ for some $m \ge 1$, staircase $\varepsilon$-LDP channel
$\widetilde{Q} : \mathrm{Fin}\,k \to \mathrm{Fin}\,m \to \mathbb{R}$, and deterministic map
$\tau : \mathrm{Fin}\,m \to Y$ such that every active column of $\widetilde{Q}$ has an
LR-contiguous high set. -/
theorem extremePoints_admit_lrContiguous_staircase_refinement {k : ℕ} (hk : 0 < k)
    {Y : Type*} [Fintype Y] [DecidableEq Y] {ε : ℝ} (hε : 0 < ε)
    {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q) (hlr : IsStrictLROrdered p q)
    {u v : Y → ℝ} (hext : (u, v) ∈ extremePoints ℝ (jointRange ε p q Y)) :
    ∃ (m : ℕ) (_ : 0 < m) (Q_tilde : Fin k → Fin m → ℝ) (τ : Fin m → Y),
      Q_tilde ∈ ldpChannelSet (Fin k) (Fin m) ε ∧
      IsStaircase ε Q_tilde ∧
      (u, v) = (pushforwardDist (postProcess τ Q_tilde) p,
        pushforwardDist (postProcess τ Q_tilde) q) ∧
      ∀ y : Fin m, IsActiveCol Q_tilde y →
        IsLRContiguous (@highSet (Fin k) (Fin m) _ ⟨⟨0, hk⟩⟩ Q_tilde y) := by
  obtain ⟨Q, hQ, hup, hvq⟩ := mem_jointRange_iff.mp (mem_extremePoints.mp hext).1
  obtain ⟨m, hm, Q_tilde, τ, hQ_tilde, hStair, hpost, hnest⟩ :=
    exists_nested_staircase_refinement hk hε hQ
  have huv_eq : (u, v) =
      (pushforwardDist (postProcess τ Q_tilde) p,
        pushforwardDist (postProcess τ Q_tilde) q) := by
    rw [hpost, hup, hvq]
  refine ⟨m, hm, Q_tilde, τ, hQ_tilde, hStair, huv_eq, ?_⟩
  intro y₀ hy₀_act
  by_contra hnot
  rcases not_isLRContiguous_highSet_forces_zigzag_or_3_cycle hk hε hQ_tilde hStair hy₀_act hnot
    with hzz | h3c
  · obtain ⟨j, j', Q', Q'', hj_ne, hj_act, hj'_act, hnonnest, hQ', hQ'', hdiff, hne, hmid⟩ :=
      zigzag_implies_non_extremality hk hε hp hq hlr hQ_tilde hStair hzz
    have hτ_ne : τ j ≠ τ j' := fun hτ ↦ by
      rcases hnest j j' hj_act hj'_act hτ with hsub | hsub
      · exact hnonnest.1 hsub
      · exact hnonnest.2 hsub
    let S : Finset (Fin m) := {j, j'}
    have hinj : Set.InjOn τ (S : Set (Fin m)) := by
      intro x hx y hy hτ
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · exact absurd hτ hτ_ne
      · exact absurd hτ.symm hτ_ne
      · rfl
    have hsupp : ∀ i y, y ∉ S → Q' i y = Q'' i y := by
      intro i y hy
      have hyj : y ≠ j := fun h ↦ hy (by simp [S, h])
      have hyj' : y ≠ j' := fun h ↦ hy (by simp [S, h])
      exact (hdiff i y hyj hyj').1.trans (hdiff i y hyj hyj').2.symm
    have hne_post := postProcess_ne_of_injOn_support hsupp hne hinj
    have hmid_post := postProcess_midpoint_pushforward τ hmid
    rw [← huv_eq] at hmid_post
    exact midpoint_eq_not_extreme
      (mem_jointRange_iff.mpr ⟨postProcess τ Q', postProcess_mem_ldpChannelSet τ hQ', rfl, rfl⟩)
      (mem_jointRange_iff.mpr ⟨postProcess τ Q'', postProcess_mem_ldpChannelSet τ hQ'', rfl, rfl⟩)
      hne_post hmid_post hext
  · obtain ⟨j₁, j₂, j₃, Qp, Qm, ⟨hj₁₂, hj₁₃, hj₂₃⟩, ⟨hj₁_act, hj₂_act, hj₃_act⟩,
        ⟨hnn₁₂, hnn₁₃, hnn₂₃⟩, hQp, hQm, hdiff, hne, hmid⟩ :=
      three_cycle_implies_non_extremality hk hε hp hq hlr hQ_tilde hStair h3c
    have hτ₁₂ : τ j₁ ≠ τ j₂ := fun hτ ↦
      (hnest j₁ j₂ hj₁_act hj₂_act hτ).elim hnn₁₂.1 hnn₁₂.2
    have hτ₁₃ : τ j₁ ≠ τ j₃ := fun hτ ↦
      (hnest j₁ j₃ hj₁_act hj₃_act hτ).elim hnn₁₃.1 hnn₁₃.2
    have hτ₂₃ : τ j₂ ≠ τ j₃ := fun hτ ↦
      (hnest j₂ j₃ hj₂_act hj₃_act hτ).elim hnn₂₃.1 hnn₂₃.2
    let S : Finset (Fin m) := {j₁, j₂, j₃}
    have hinj : Set.InjOn τ (S : Set (Fin m)) := by
      intro x hx y hy hτ
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · rfl
      · exact absurd hτ hτ₁₂
      · exact absurd hτ hτ₁₃
      · exact absurd hτ.symm hτ₁₂
      · rfl
      · exact absurd hτ hτ₂₃
      · exact absurd hτ.symm hτ₁₃
      · exact absurd hτ.symm hτ₂₃
      · rfl
    have hsupp : ∀ i y, y ∉ S → Qp i y = Qm i y := by
      intro i y hy
      have hy₁ : y ≠ j₁ := fun h ↦ hy (by simp [S, h])
      have hy₂ : y ≠ j₂ := fun h ↦ hy (by simp [S, h])
      have hy₃ : y ≠ j₃ := fun h ↦ hy (by simp [S, h])
      exact (hdiff i y hy₁ hy₂ hy₃).1.trans (hdiff i y hy₁ hy₂ hy₃).2.symm
    have hne_post := postProcess_ne_of_injOn_support hsupp hne hinj
    have hmid_post := postProcess_midpoint_pushforward τ hmid
    rw [← huv_eq] at hmid_post
    exact midpoint_eq_not_extreme
      (mem_jointRange_iff.mpr ⟨postProcess τ Qp, postProcess_mem_ldpChannelSet τ hQp, rfl, rfl⟩)
      (mem_jointRange_iff.mpr ⟨postProcess τ Qm, postProcess_mem_ldpChannelSet τ hQm, rfl, rfl⟩)
      hne_post hmid_post hext

end ExtremeStaircaseRefinement

section CoarseningNotExtreme

private lemma const_channel_mem_ldpChannelSet {X Y : Type*} [Fintype Y] {ε : ℝ} (hε : 0 ≤ ε)
    {c : Y → ℝ} (hc : IsProbDist c) :
    (fun _ : X ↦ c) ∈ ldpChannelSet X Y ε := by
  refine mem_ldpChannelSet_iff.mpr ⟨fun _ ↦ hc, isLDPChannel_iff.mpr fun _ _ y ↦ ?_⟩
  exact le_mul_of_one_le_left (hc.nonneg y) (Real.one_le_exp hε)

private lemma pushforwardDist_const_channel {X Y : Type*} [Fintype X] {p : X → ℝ}
    (hp : IsProbDist p) (c : Y → ℝ) :
    pushforwardDist (fun _ : X ↦ c) p = c := by
  ext y
  rw [pushforwardDist_apply, ← Finset.sum_mul, hp.sum_eq_one, one_mul]

private lemma sum_ite_two_zero {Y : Type*} [Fintype Y] [DecidableEq Y] {y₁ y₂ : Y}
    (hne : y₁ ≠ y₂) (η : ℝ) :
    ∑ y : Y, (if y = y₁ then η else if y = y₂ then -η else 0) = 0 := by
  have hpt : ∀ y : Y,
      (if y = y₁ then η else if y = y₂ then -η else 0) =
        (if y = y₁ then η else 0) + (if y = y₂ then -η else 0) := by
    intro y
    by_cases h1 : y = y₁
    · subst h1; simp [hne]
    · by_cases h2 : y = y₂
      · subst h2; simp [hne.symm]
      · simp [h1, h2]
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private lemma diag_not_mem_extremePoints_of_two_pos {X Y : Type*} [Fintype X] [Fintype Y]
    {ε : ℝ} (hε : 0 ≤ ε) {p q : X → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    {c : Y → ℝ} (hc : IsProbDist c) {y₁ y₂ : Y} (hne : y₁ ≠ y₂)
    (hy₁ : 0 < c y₁) (hy₂ : 0 < c y₂) :
    (c, c) ∉ extremePoints ℝ (jointRange ε p q Y) := by
  classical
  let η : ℝ := min (c y₁) (c y₂) / 2
  have hη_pos : 0 < η := half_pos (lt_min hy₁ hy₂)
  have hη_le₁ : η ≤ c y₁ :=
    (half_lt_self (lt_min hy₁ hy₂)).le.trans (min_le_left _ _)
  have hη_le₂ : η ≤ c y₂ :=
    (half_lt_self (lt_min hy₁ hy₂)).le.trans (min_le_right _ _)
  let δ : Y → ℝ := fun y ↦ if y = y₁ then η else if y = y₂ then -η else 0
  let cp : Y → ℝ := fun y ↦ c y + δ y
  let cm : Y → ℝ := fun y ↦ c y - δ y
  have hδ_sum : ∑ y : Y, δ y = 0 := sum_ite_two_zero hne η
  have hcp_prob : IsProbDist cp := by
    rw [isProbDist_iff]
    refine ⟨fun y ↦ ?_, ?_⟩
    · dsimp [cp, δ]
      by_cases h1 : y = y₁
      · subst h1; simp only [↓reduceIte]; linarith
      · by_cases h2 : y = y₂
        · subst h2; simp only [hne.symm, ↓reduceIte]; linarith
        · simp only [h1, h2, ↓reduceIte, add_zero]; exact hc.nonneg y
    · simp only [cp, Finset.sum_add_distrib, hc.sum_eq_one, hδ_sum, add_zero]
  have hcm_prob : IsProbDist cm := by
    rw [isProbDist_iff]
    refine ⟨fun y ↦ ?_, ?_⟩
    · dsimp [cm, δ]
      by_cases h1 : y = y₁
      · subst h1; simp only [↓reduceIte]; linarith
      · by_cases h2 : y = y₂
        · subst h2; simp only [hne.symm, ↓reduceIte]; linarith
        · simp only [h1, h2, ↓reduceIte, sub_zero]; exact hc.nonneg y
    · simp only [cm, Finset.sum_sub_distrib, hc.sum_eq_one, hδ_sum, sub_zero]
  have hcp_mem : (cp, cp) ∈ jointRange ε p q Y :=
    mem_jointRange_iff.mpr ⟨fun _ ↦ cp, const_channel_mem_ldpChannelSet hε hcp_prob,
      pushforwardDist_const_channel hp cp, pushforwardDist_const_channel hq cp⟩
  have hcm_mem : (cm, cm) ∈ jointRange ε p q Y :=
    mem_jointRange_iff.mpr ⟨fun _ ↦ cm, const_channel_mem_ldpChannelSet hε hcm_prob,
      pushforwardDist_const_channel hp cm, pushforwardDist_const_channel hq cm⟩
  have hpm_ne : (cp, cp) ≠ (cm, cm) := by
    intro heq
    have hval := congrFun (congrArg Prod.fst heq) y₁
    dsimp [cp, cm, δ] at hval
    simp only [↓reduceIte] at hval
    linarith
  have hmid : (c, c) = (1 / 2 : ℝ) • (cp, cp) + (1 / 2 : ℝ) • (cm, cm) := by
    rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq]
    refine ⟨?_, ?_⟩ <;> ext y <;> simp [cp, cm] <;> ring
  exact midpoint_eq_not_extreme hcp_mem hcm_mem hpm_ne hmid

private lemma sum_fiber_card_image {s : ℕ} {Y : Type*} [DecidableEq Y] (τ : Fin s → Y) :
    ∑ y ∈ Finset.univ.image τ,
      ((Finset.univ.filter (fun j : Fin s ↦ τ j = y)).card : ℝ) = (s : ℝ) := by
  have hnat : ∑ y ∈ Finset.univ.image τ,
      (Finset.univ.filter (fun j : Fin s ↦ τ j = y)).card = (Finset.univ : Finset (Fin s)).card :=
    Finset.card_eq_sum_card_image τ Finset.univ |>.symm
  rw [Finset.card_univ, Fintype.card_fin] at hnat
  exact_mod_cast hnat

private lemma coarse_rr_mem_ldpChannelSet {k s : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y]
    {ε : ℝ} (hε : 0 ≤ ε) (τ : Fin s → Y)
    (ht_gt : 1 < (Finset.univ.image τ).card)
    (blockOf : Fin k → Fin s) :
    (fun (x : Fin k) (y : Y) ↦
      if y ∈ Finset.univ.image τ then
        (1 + (Real.exp ε - 1) * (if y = τ (blockOf x) then 1 else 0)) /
          (Real.exp ε + ((Finset.univ.image τ).card : ℝ) - 1)
      else 0) ∈ ldpChannelSet (Fin k) Y ε := by
  set A := Finset.univ.image τ
  set t := A.card
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.le_of_lt ht_gt
  have hden : 0 < Real.exp ε + (t : ℝ) - 1 := by linarith [Real.exp_pos ε]
  have hexp_ge : 1 ≤ Real.exp ε := Real.one_le_exp hε
  have hnum_val : ∀ (x : Fin k) (y : Y),
      1 + (Real.exp ε - 1) * (if y = τ (blockOf x) then 1 else 0) =
        if y = τ (blockOf x) then Real.exp ε else 1 := by
    intro x y
    split_ifs <;> ring
  refine mem_ldpChannelSet_iff.mpr ⟨?_, isLDPChannel_iff.mpr fun x x' y ↦ ?_⟩
  · rw [InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · by_cases hyA : y ∈ A
      · simp only [hyA, ↓reduceIte, hnum_val]
        refine div_nonneg ?_ hden.le
        split_ifs
        · exact Real.exp_nonneg ε
        · exact zero_le_one
      · simp [hyA]
    · have hsum_A :
          (∑ y : Y,
            if y ∈ A then
              (1 + (Real.exp ε - 1) * (if y = τ (blockOf x) then 1 else 0)) /
                (Real.exp ε + (t : ℝ) - 1)
            else 0) =
          ∑ y ∈ A, (if y = τ (blockOf x) then Real.exp ε else 1) /
            (Real.exp ε + (t : ℝ) - 1) := by
        simp_rw [hnum_val, ← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun y : Y ↦ y ∈ A) = A := by
          ext y; simp
        rw [hfilt]
      rw [hsum_A, ← Finset.sum_div, div_eq_one_iff_eq hden.ne']
      have hmem_A : τ (blockOf x) ∈ A := Finset.mem_image_of_mem τ (Finset.mem_univ _)
      have hsplit := (Finset.add_sum_erase A
        (fun y : Y ↦ if y = τ (blockOf x) then Real.exp ε else (1 : ℝ)) hmem_A).symm
      have herase : ∑ y ∈ A.erase (τ (blockOf x)),
          (if y = τ (blockOf x) then Real.exp ε else (1 : ℝ)) = ((t - 1 : ℕ) : ℝ) := by
        have hcongr : ∑ y ∈ A.erase (τ (blockOf x)),
            (if y = τ (blockOf x) then Real.exp ε else (1 : ℝ)) =
              ∑ _ ∈ A.erase (τ (blockOf x)), (1 : ℝ) :=
          Finset.sum_congr rfl fun y hy ↦ by simp [(Finset.mem_erase.mp hy).1]
        rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem hmem_A, nsmul_eq_mul, mul_one]
      rw [hsplit, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, herase,
        Nat.cast_sub (Nat.le_of_lt ht_gt), Nat.cast_one]
      ring
  · by_cases hyA : y ∈ A
    · simp only [hyA, ↓reduceIte, hnum_val]
      rw [mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hden.le
      split_ifs
      · exact le_mul_of_one_le_left (Real.exp_nonneg ε) hexp_ge
      · linarith
      · calc
          (1 : ℝ) ≤ Real.exp ε * 1 := by linarith
          _ ≤ Real.exp ε * Real.exp ε := mul_le_mul_of_nonneg_left hexp_ge (Real.exp_nonneg ε)
      · linarith
    · simp [hyA]

private lemma coarse_noise_isProbDist {s : ℕ} {Y : Type*} [Fintype Y] [DecidableEq Y]
    (τ : Fin s → Y) (ht_lt : (Finset.univ.image τ).card < s) :
    IsProbDist (fun y : Y ↦
      if y ∈ Finset.univ.image τ then
        (((Finset.univ.filter (fun j : Fin s ↦ τ j = y)).card : ℝ) - 1) /
          ((s : ℝ) - ((Finset.univ.image τ).card : ℝ))
      else 0) := by
  set A := Finset.univ.image τ
  set t := A.card
  have hst_pos : 0 < (s : ℝ) - (t : ℝ) := sub_pos.mpr (by exact_mod_cast ht_lt)
  rw [isProbDist_iff]
  refine ⟨fun y ↦ ?_, ?_⟩
  · by_cases hyA : y ∈ A
    · simp only [hyA, ↓reduceIte]
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyA
      have hj_mem : j ∈ Finset.univ.filter (fun j' : Fin s ↦ τ j' = τ j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩
      have hcard_pos : 1 ≤ (Finset.univ.filter (fun j' : Fin s ↦ τ j' = τ j)).card :=
        Finset.card_pos.mpr ⟨j, hj_mem⟩
      have hcard_ge :
          (1 : ℝ) ≤ ((Finset.univ.filter (fun j' : Fin s ↦ τ j' = τ j)).card : ℝ) := by
        exact_mod_cast hcard_pos
      exact div_nonneg (sub_nonneg.mpr hcard_ge) hst_pos.le
    · simp [hyA]
  · simp_rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun y : Y ↦ y ∈ A) = A := by ext y; simp
    rw [hfilt, ← Finset.sum_div, div_eq_one_iff_eq hst_pos.ne', Finset.sum_sub_distrib,
      sum_fiber_card_image τ, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Nontrivial coarsenings are not extreme**: for any LR-contiguous partition
$\pi = (B_1, \dots, B_s)$ of $[k]$, any $\varepsilon \ge 0$, any probability distributions
$p, q$ on $\mathrm{Fin}\,k$, and any deterministic merging map $\tau : \mathrm{Fin}\,s \to Y$
whose active image size $t := |\tau([s])|$ satisfies $1 < t < s$, the post-processed SPR pair
$((\tau \circ Q^\pi)^\top p, (\tau \circ Q^\pi)^\top q)$ is not an extreme point of
$\mathcal{R}_Y(p, q)$. -/
theorem not_mem_extremePoints_of_nontrivial_coarsening {k s : ℕ}
    {Y : Type*} [Fintype Y] [DecidableEq Y] {ε : ℝ} (hε : 0 ≤ ε)
    {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (π : LRPartition k s) (τ : Fin s → Y)
    (ht_gt : 1 < (Finset.univ.image τ).card)
    (ht_lt : (Finset.univ.image τ).card < s) :
    (pushforwardDist (postProcess τ (sprChannel ε π)) p,
     pushforwardDist (postProcess τ (sprChannel ε π)) q) ∉
       extremePoints ℝ (jointRange ε p q Y) := by
  set A := Finset.univ.image τ
  set t := A.card
  let n : Y → ℕ := fun y ↦ (Finset.univ.filter (fun j : Fin s ↦ τ j = y)).card
  let blockOf : Fin k → Fin s := fun x ↦ (π.existsUnique_block x).choose
  have hblockOf_mem : ∀ x : Fin k, x ∈ π.block (blockOf x) :=
    fun x ↦ (π.existsUnique_block x).choose_spec.1
  have hblockOf_uniq : ∀ (x : Fin k) (j : Fin s), x ∈ π.block j → j = blockOf x :=
    fun x j hj ↦ (π.existsUnique_block x).choose_spec.2 j hj
  let R : Fin k → Y → ℝ := fun x y ↦
    if y ∈ A then
      (1 + (Real.exp ε - 1) * (if y = τ (blockOf x) then 1 else 0)) /
        (Real.exp ε + (t : ℝ) - 1)
    else 0
  let c : Y → ℝ := fun y ↦
    if y ∈ A then ((n y : ℝ) - 1) / ((s : ℝ) - (t : ℝ)) else 0
  let U : Fin k → Y → ℝ := fun _ y ↦ c y
  have hR_mem : R ∈ ldpChannelSet (Fin k) Y ε :=
    coarse_rr_mem_ldpChannelSet hε τ ht_gt blockOf
  have hc_prob : IsProbDist c := coarse_noise_isProbDist τ ht_lt
  have hU_mem : U ∈ ldpChannelSet (Fin k) Y ε := const_channel_mem_ldpChannelSet hε hc_prob
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast Nat.le_of_lt ht_gt
  have hst_pos : 0 < (s : ℝ) - (t : ℝ) := sub_pos.mpr (by exact_mod_cast ht_lt)
  have hden_t : 0 < Real.exp ε + (t : ℝ) - 1 := by linarith [Real.exp_pos ε]
  have hden_s : 0 < Real.exp ε + (s : ℝ) - 1 := by linarith
  let α : ℝ := (Real.exp ε + (t : ℝ) - 1) / (Real.exp ε + (s : ℝ) - 1)
  have hα_pos : 0 < α := div_pos hden_t hden_s
  have h1_sub_α_pos : 0 < 1 - α := by
    have hα_lt : α < 1 := (div_lt_one hden_s).mpr (by linarith)
    linarith
  have h1_sub_α_eq : 1 - α = ((s : ℝ) - (t : ℝ)) / (Real.exp ε + (s : ℝ) - 1) := by
    dsimp [α]
    field_simp [hden_s.ne']
    ring
  have hpost_decomp : postProcess τ (sprChannel ε π) = α • R + (1 - α) • U := by
    ext x y
    simp only [postProcess_apply, sprChannel_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, U]
    by_cases hyA : y ∈ A
    · have hsum_fib :
          ∑ j ∈ Finset.univ.filter (fun j : Fin s ↦ τ j = y),
            (if x ∈ π.block j then Real.exp ε else 1) / (Real.exp ε + (s : ℝ) - 1) =
          ((n y : ℝ) + (Real.exp ε - 1) * (if y = τ (blockOf x) then 1 else 0)) /
            (Real.exp ε + (s : ℝ) - 1) := by
        rw [← Finset.sum_div]
        congr 1
        have hpt : ∀ j : Fin s,
            (if x ∈ π.block j then Real.exp ε else (1 : ℝ)) =
              1 + (Real.exp ε - 1) * (if j = blockOf x then 1 else 0) := by
          intro j
          by_cases hj : x ∈ π.block j
          · have hjb : j = blockOf x := hblockOf_uniq x j hj
            subst hjb
            simp only [hj, ↓reduceIte]
            ring
          · have hj_ne : j ≠ blockOf x := fun h ↦ hj (h ▸ hblockOf_mem x)
            simp [hj, hj_ne]
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
          mul_one]
        congr 2
        by_cases hyb : y = τ (blockOf x)
        · simp only [hyb, ↓reduceIte]
          have hb_mem : blockOf x ∈ Finset.univ.filter (fun j : Fin s ↦ τ j = τ (blockOf x)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          refine (Finset.sum_eq_single (blockOf x) ?_ ?_).trans (by simp)
          · intro j _ hj_ne
            simp [hj_ne]
          · intro hnot
            exact absurd hb_mem hnot
        · simp only [hyb, ↓reduceIte]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj_ne : j ≠ blockOf x := fun h ↦ hyb ((Finset.mem_filter.mp hj).2.symm.trans
            (congrArg τ h))
          simp [hj_ne]
      rw [hsum_fib]
      dsimp [R, c]
      simp only [hyA, ↓reduceIte]
      have hαR : α * ((1 + (Real.exp ε - 1) * (if y = τ (blockOf x) then 1 else 0)) /
            (Real.exp ε + (t : ℝ) - 1)) =
          (1 + (Real.exp ε - 1) * (if y = τ (blockOf x) then 1 else 0)) /
            (Real.exp ε + (s : ℝ) - 1) := by
        dsimp [α]
        field_simp [hden_t.ne', hden_s.ne']
      have h1U : (1 - α) * (((n y : ℝ) - 1) / ((s : ℝ) - (t : ℝ))) =
          ((n y : ℝ) - 1) / (Real.exp ε + (s : ℝ) - 1) := by
        rw [h1_sub_α_eq]
        field_simp [hst_pos.ne', hden_s.ne']
      rw [hαR, h1U, ← add_div]
      congr 1
      ring
    · have hempty : Finset.univ.filter (fun j : Fin s ↦ τ j = y) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _ hτj
        exact hyA (hτj ▸ Finset.mem_image_of_mem τ (Finset.mem_univ j))
      rw [hempty, Finset.sum_empty]
      dsimp [R, c]
      simp [hyA]
  let M₀ := pushforwardDist (postProcess τ (sprChannel ε π)) p
  let M₁ := pushforwardDist (postProcess τ (sprChannel ε π)) q
  let MR₀ := pushforwardDist R p
  let MR₁ := pushforwardDist R q
  have hUp : pushforwardDist U p = c := pushforwardDist_const_channel hp c
  have hUq : pushforwardDist U q = c := pushforwardDist_const_channel hq c
  have hMR_mem : (MR₀, MR₁) ∈ jointRange ε p q Y :=
    mem_jointRange_iff.mpr ⟨R, hR_mem, rfl, rfl⟩
  have hc_mem : (c, c) ∈ jointRange ε p q Y :=
    mem_jointRange_iff.mpr ⟨U, hU_mem, hUp, hUq⟩
  have hM_eq : (M₀, M₁) = α • (MR₀, MR₁) + (1 - α) • (c, c) := by
    rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk]
    dsimp [M₀, M₁, MR₀, MR₁]
    rw [hpost_decomp, pushforwardDist_add, pushforwardDist_add,
      pushforwardDist_smul, pushforwardDist_smul, pushforwardDist_smul, pushforwardDist_smul,
      hUp, hUq]
  by_cases hne_MR : (MR₀, MR₁) ≠ (c, c)
  · intro hext
    have hseg : (M₀, M₁) ∈ openSegment ℝ (MR₀, MR₁) (c, c) :=
      ⟨α, 1 - α, hα_pos, h1_sub_α_pos, by ring, hM_eq.symm⟩
    obtain ⟨heq₁, heq₂⟩ := (mem_extremePoints.mp hext).2 (MR₀, MR₁) hMR_mem (c, c) hc_mem hseg
    exact hne_MR (heq₁.trans heq₂.symm)
  · push Not at hne_MR
    have hM_cc : (M₀, M₁) = (c, c) := by
      rw [hM_eq, hne_MR, ← add_smul]
      have hsum1 : α + (1 - α) = 1 := by ring
      rw [hsum1, one_smul]
    rw [hM_cc]
    have hMR₀_eq : MR₀ = c := congrArg Prod.fst hne_MR
    have hc_pos_on_A : ∀ y ∈ A, 0 < c y := by
      intro y hyA
      have hR_ge : ∀ x : Fin k, 1 / (Real.exp ε + (t : ℝ) - 1) ≤ R x y := by
        intro x
        dsimp [R]
        simp only [hyA, ↓reduceIte]
        refine div_le_div_of_nonneg_right ?_ hden_t.le
        have hexp_ge1 : 0 ≤ Real.exp ε - 1 := sub_nonneg.mpr (Real.one_le_exp hε)
        have hind_nn : (0 : ℝ) ≤ if y = τ (blockOf x) then 1 else 0 := by
          split_ifs <;> norm_num
        linarith [mul_nonneg hexp_ge1 hind_nn]
      have hMR₀_ge : 1 / (Real.exp ε + (t : ℝ) - 1) ≤ MR₀ y := by
        calc
          1 / (Real.exp ε + (t : ℝ) - 1)
            = (∑ x : Fin k, p x) * (1 / (Real.exp ε + (t : ℝ) - 1)) := by
                rw [hp.sum_eq_one, one_mul]
          _ = ∑ x : Fin k, p x * (1 / (Real.exp ε + (t : ℝ) - 1)) := Finset.sum_mul _ _ _
          _ ≤ ∑ x : Fin k, p x * R x y :=
                Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hR_ge x) (hp.nonneg x)
          _ = MR₀ y := (pushforwardDist_apply R p y).symm
      rw [← hMR₀_eq]
      exact lt_of_lt_of_le (one_div_pos.mpr hden_t) hMR₀_ge
    obtain ⟨y₁, hy₁A, y₂, hy₂A, hy_ne⟩ := Finset.one_lt_card.mp ht_gt
    exact diag_not_mem_extremePoints_of_two_pos hε hp hq hc_prob hy_ne
      (hc_pos_on_A y₁ hy₁A) (hc_pos_on_A y₂ hy₂A)

/-- Specialization of `not_mem_extremePoints_of_nontrivial_coarsening` under strict privacy
parameter $\varepsilon > 0$. -/
theorem not_mem_extremePoints_of_nontrivial_coarsening_pos {k s : ℕ}
    {Y : Type*} [Fintype Y] [DecidableEq Y] {ε : ℝ} (hε : 0 < ε)
    {p q : Fin k → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (π : LRPartition k s) (τ : Fin s → Y)
    (ht_gt : 1 < (Finset.univ.image τ).card)
    (ht_lt : (Finset.univ.image τ).card < s) :
    (pushforwardDist (postProcess τ (sprChannel ε π)) p,
     pushforwardDist (postProcess τ (sprChannel ε π)) q) ∉
       extremePoints ℝ (jointRange ε p q Y) :=
  not_mem_extremePoints_of_nontrivial_coarsening hε.le hp hq π τ ht_gt ht_lt

end CoarseningNotExtreme

end Papers.arxiv_2606_07443
