module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Bai, Yantao Li, Jian Yu, and
   Jingwei Liang, "Formalization of Two Fixed-Point Algorithms in Hilbert Spaces",
   arXiv:2602.17064 (v1, 2026-02-19), https://arxiv.org/abs/2602.17064v1. Original paper
   copyright (c) 2026 Yifan Bai, Yantao Li, Jian Yu, and Jingwei Liang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs formalized and generalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2602_17064.Iterations
public import Papers.arxiv_2602_17064.Nonexpansive

/-!
# Fejér Monotonicity and Krasnosel'skii-Mann Convergence in Hilbert Spaces

This module formalizes Section 4.1 of Yifan Bai, Yantao Li, Jian Yu, and Jingwei Liang,
*Formalization of Two Fixed-Point Algorithms in Hilbert Spaces* (`arXiv:2602.17064v1`,
https://arxiv.org/abs/2602.17064v1), under standard Lean axioms and without `[SeparableSpace H]`
hypotheses:

- Normed Fejér monotonicity `IsFejerMonotone` with its definitional/characterization API,
  equivalence with `Metric.IsFejerMonotone`, antitonicity of anchor distances, norm boundedness,
  existence and uniqueness of anchor-distance limits, uniqueness of weak sequential cluster points
  in the target set, and Opial's weak convergence theorem
  (`existsUnique_mem_tendstoWeakly_of_isFejerMonotone`,
  `exists_mem_tendstoWeakly_of_isFejerMonotone`).
- Series divergence equivalences `not_summable_iff_tendsto_sum_range_atTop` and
  `not_summable_iff_tendsto_sum_range_succ_atTop` for nonnegative real sequences.
- Krasnosel'skii-Mann iteration analysis on convex invariant subsets $D$: the one-step
  squared-norm descent inequality (`krasnoselskiiMann_succ_sub_sq_le`, `KM.norm_succ_sub_sq_le`),
  Fejér monotonicity toward $\mathrm{Fix}(T) \cap D$ (`KM.isFejerMonotone`), antitonicity of
  residual norms (`KM.antitone_norm_sub_apply`), summability of weighted squared residuals
  (`KM.summable_mul_norm_sub_sq`), asymptotic regularity (`KM.tendsto_norm_sub_zero`,
  `KM.tendsto_sub_zero`), and Groetsch's weak convergence theorem (`groetsch_theorem`,
  `groetsch_convergence`).
- Concrete infinite-dimensional joint-satisfiability witness `groetsch_neg_lp_closedBall` on the
  closed unit ball of $\ell^2(\mathbb{N}, \mathbb{R})$ for the reflection $T(x) = -x$, where
  Picard iteration fails while Krasnosel'skii-Mann iteration with $\alpha_n = 1 / 2$ satisfies all
  hypotheses of Groetsch's theorem.

## Main declarations

- `IsFejerMonotone`, `isFejerMonotone_def`, `isFejerMonotone_iff`,
  `isFejerMonotone_iff_metric`, `isFejerMonotone_iff_antitone`,
  `IsFejerMonotone.norm_sub_le_of_le`, `IsFejerMonotone.exists_norm_le`,
  `IsFejerMonotone.existsUnique_tendsto_norm_sub`, `IsFejerMonotone.exists_tendsto_norm_sub`,
  `eq_of_mem_weakSeqClusterSet_of_isFejerMonotone`,
  `existsUnique_mem_tendstoWeakly_of_isFejerMonotone`,
  `exists_mem_tendstoWeakly_of_isFejerMonotone`
- `not_summable_iff_tendsto_sum_range_atTop`, `not_summable_iff_tendsto_sum_range_succ_atTop`
- `krasnoselskiiMann_succ_sub_sq_le`, `KM.norm_succ_sub_sq_le`, `KM.isFejerMonotone`,
  `KM.antitone_norm_sub_apply`, `KM.summable_mul_norm_sub_sq`, `KM.tendsto_norm_sub_zero`,
  `KM.tendsto_sub_zero`, `groetsch_convergence`, `groetsch_theorem`
- `km_neg_lp_closedBall`, `km_neg_lp_closedBall_def`, `groetsch_neg_lp_closedBall`

## Source correspondence

Anchored to `main.tex` (`arXiv:2602.17064v1`), Section 4.1
(`\label{sec:KM_conv}`, lines 649–776):
- Section 4.1.1 (`\label{sec:fejer}`, lines 656–698): `IsFejerMonotone`,
  `IsFejerMonotone.exists_norm_le` (`Fejermono_bounded`),
  `IsFejerMonotone.exists_tendsto_norm_sub` (`Fejermono_convergent`), and
  `existsUnique_mem_tendstoWeakly_of_isFejerMonotone` /
  `exists_mem_tendstoWeakly_of_isFejerMonotone` (`\label{thm:5.5}`, generalized by dropping
  `[SeparableSpace H]`).
- Section 4.1.2 (`\label{sec:KM}`, lines 699–776): `krasnoselskiiMann_succ_sub_sq_le` and
  `KM.norm_succ_sub_sq_le` (`key_inequality`, omitting the unused `hα2` hypothesis),
  `KM.isFejerMonotone` (Claim 1), `KM.antitone_norm_sub_apply`, `KM.summable_mul_norm_sub_sq`,
  `KM.tendsto_norm_sub_zero` and `KM.tendsto_sub_zero` (Claim 2), and `groetsch_theorem` /
  `groetsch_convergence` (`\label{thm:groetsch}`, generalized by dropping `[SeparableSpace H]`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_17064

open Bornology Filter Finset Metric Optimization Set Topology
open scoped InnerProductSpace

/-! ### Fejér Monotonicity and Weak Convergence -/

section FejerMonotone

section Normed

variable {H : Type*} [NormedAddCommGroup H]

/-- A sequence $x : \mathbb{N} \to H$ in a normed additive commutative group is *Fejér monotone*
with respect to a subset $D \subseteq H$ if $\|x_{n+1} - y\| \le \|x_n - y\|$ for every
$y \in D$ and $n \in \mathbb{N}$. -/
@[expose]
def IsFejerMonotone (x : ℕ → H) (D : Set H) : Prop :=
  ∀ y ∈ D, ∀ n : ℕ, ‖x (n + 1) - y‖ ≤ ‖x n - y‖

/-- Definitional equality for `IsFejerMonotone`. -/
theorem isFejerMonotone_def (x : ℕ → H) (D : Set H) :
    IsFejerMonotone x D = (∀ y ∈ D, ∀ n : ℕ, ‖x (n + 1) - y‖ ≤ ‖x n - y‖) :=
  rfl

/-- Pointwise norm characterization of `IsFejerMonotone`. -/
@[simp, grind =]
theorem isFejerMonotone_iff {x : ℕ → H} {D : Set H} :
    IsFejerMonotone x D ↔ ∀ y ∈ D, ∀ n : ℕ, ‖x (n + 1) - y‖ ≤ ‖x n - y‖ :=
  Iff.rfl

/-- Equivalence between `IsFejerMonotone x D` and the metric predicate
`Metric.IsFejerMonotone D x`. -/
theorem isFejerMonotone_iff_metric {x : ℕ → H} {D : Set H} :
    IsFejerMonotone x D ↔ Metric.IsFejerMonotone D x := by
  simp only [isFejerMonotone_iff, Metric.isFejerMonotone_iff, dist_eq_norm]

/-- A sequence $x$ is Fejér monotone with respect to $D$ if and only if $n \mapsto \|x_n - y\|$ is
antitone for every anchor $y \in D$. -/
theorem isFejerMonotone_iff_antitone {x : ℕ → H} {D : Set H} :
    IsFejerMonotone x D ↔ ∀ y ∈ D, Antitone (fun n ↦ ‖x n - y‖) := by
  simp only [isFejerMonotone_iff_metric, Metric.isFejerMonotone_iff_antitone, dist_eq_norm]

/-- Multi-step anchor distance non-expansion for Fejér monotone sequences: if $y \in D$ and
$m \le n$, then $\|x_n - y\| \le \|x_m - y\|$. -/
theorem IsFejerMonotone.norm_sub_le_of_le {x : ℕ → H} {D : Set H} (hx : IsFejerMonotone x D)
    {y : H} (hy : y ∈ D) {m n : ℕ} (hmn : m ≤ n) :
    ‖x n - y‖ ≤ ‖x m - y‖ := by
  simpa only [dist_eq_norm] using (isFejerMonotone_iff_metric.mp hx).dist_le_of_le hy hmn

/-- Every Fejér monotone sequence with respect to a nonempty set $D \subseteq H$ is uniformly
bounded in norm. -/
theorem IsFejerMonotone.exists_norm_le {D : Set H} (hD : D.Nonempty) {x : ℕ → H}
    (hx : IsFejerMonotone x D) :
    ∃ M : ℝ, ∀ n : ℕ, ‖x n‖ ≤ M := by
  have hbdd : Bornology.IsBounded (Set.range x) :=
    (isFejerMonotone_iff_metric.mp hx).isBounded_range hD
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  exact ⟨M, fun n ↦ hM (x n) (Set.mem_range_self n)⟩

/-- For any anchor $a \in D$ of a Fejér monotone sequence $x$, the distance sequence
$n \mapsto \|x_n - a\|$ converges to a unique nonnegative real limit. -/
theorem IsFejerMonotone.existsUnique_tendsto_norm_sub {D : Set H} {x : ℕ → H}
    (hx : IsFejerMonotone x D) {a : H} (ha : a ∈ D) :
    ∃! l : ℝ, 0 ≤ l ∧ Filter.Tendsto (fun n ↦ ‖x n - a‖) Filter.atTop (nhds l) := by
  simpa only [dist_eq_norm] using (isFejerMonotone_iff_metric.mp hx).existsUnique_tendsto_dist ha

/-- For any anchor $a \in D$ of a Fejér monotone sequence $x$, the distance sequence
$n \mapsto \|x_n - a\|$ converges to a nonnegative real limit. -/
theorem IsFejerMonotone.exists_tendsto_norm_sub {D : Set H} {x : ℕ → H}
    (hx : IsFejerMonotone x D) {a : H} (ha : a ∈ D) :
    ∃ l : ℝ, 0 ≤ l ∧ Filter.Tendsto (fun n ↦ ‖x n - a‖) Filter.atTop (nhds l) := by
  simpa only [dist_eq_norm] using (isFejerMonotone_iff_metric.mp hx).exists_tendsto_dist ha

end Normed

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Uniqueness of weak sequential cluster points lying in $D$ for a Fejér monotone sequence in a
real inner product space. -/
theorem eq_of_mem_weakSeqClusterSet_of_isFejerMonotone {D : Set H} {x : ℕ → H}
    (hx : IsFejerMonotone x D) {p q : H} (hpD : p ∈ D) (hqD : q ∈ D)
    (hp : p ∈ Optimization.weakSeqClusterSet x)
    (hq : q ∈ Optimization.weakSeqClusterSet x) :
    p = q := by
  obtain ⟨φ, hφ, hlim₁⟩ := mem_weakSeqClusterSet_iff_tendstoWeakly.mp hp
  obtain ⟨ψ, hψ, hlim₂⟩ := mem_weakSeqClusterSet_iff_tendstoWeakly.mp hq
  exact (isFejerMonotone_iff_metric.mp hx).eq_of_tendsto_subseq_toWeakSpace
    hφ hψ hpD hqD hlim₁ hlim₂

/-- Opial weak convergence theorem for Fejér monotone sequences (unique limit form): in a real
Hilbert space, if $D \subseteq H$ is nonempty, $x$ is Fejér monotone with respect to $D$, and
every weak sequential cluster point of $x$ belongs to $D$, then $x$ converges weakly to a unique
point $p_0 \in D$. -/
theorem existsUnique_mem_tendstoWeakly_of_isFejerMonotone [CompleteSpace H] {D : Set H}
    (hD : D.Nonempty) {x : ℕ → H} (hx : IsFejerMonotone x D)
    (hw : Optimization.weakSeqClusterSet x ⊆ D) :
    ∃! p₀ : H, p₀ ∈ D ∧ TendstoWeakly x p₀ := by
  have hmetric : Metric.IsFejerMonotone D x := isFejerMonotone_iff_metric.mp hx
  obtain ⟨p₀, hp₀, huniq⟩ := hmetric.existsUnique_mem_and_tendsto_toWeakSpace hD
    fun φ hφ z hz ↦ hw (Optimization.mem_weakSeqClusterSet_iff.mpr ⟨φ, hφ, hz⟩)
  exact ⟨p₀, ⟨hp₀.1, tendstoWeakly_iff.mpr hp₀.2⟩,
    fun q ⟨hqD, hqw⟩ ↦ huniq q ⟨hqD, tendstoWeakly_iff.mp hqw⟩⟩

/-- Opial weak convergence theorem for Fejér monotone sequences: in a real Hilbert space, if
$D \subseteq H$ is nonempty, $x$ is Fejér monotone with respect to $D$, and every weak sequential
cluster point of $x$ belongs to $D$, then $x$ converges weakly to some point $p_0 \in D$. -/
theorem exists_mem_tendstoWeakly_of_isFejerMonotone [CompleteSpace H] {D : Set H}
    (hD : D.Nonempty) {x : ℕ → H} (hx : IsFejerMonotone x D)
    (hw : Optimization.weakSeqClusterSet x ⊆ D) :
    ∃ p₀ ∈ D, TendstoWeakly x p₀ := by
  obtain ⟨p₀, hp₀, -⟩ := existsUnique_mem_tendstoWeakly_of_isFejerMonotone hD hx hw
  exact ⟨p₀, hp₀⟩

end InnerProduct

end FejerMonotone

/-! ### Nonnegative Series Divergence Bridges -/

section SeriesDivergence

/-- A nonnegative real sequence $f : \mathbb{N} \to \mathbb{R}$ is non-summable if and only if
its partial sums $\sum_{i=0}^{n-1} f(i)$ diverge to $+\infty$. -/
theorem not_summable_iff_tendsto_sum_range_atTop {f : ℕ → ℝ} (hf : ∀ n : ℕ, 0 ≤ f n) :
    ¬ Summable f ↔
      Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, f i) Filter.atTop Filter.atTop := by
  let s : ℕ → ℝ := fun n ↦ ∑ i ∈ Finset.range n, f i
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun n ↦ by
    dsimp only [s]
    rw [Finset.sum_range_succ]
    linarith [hf n]
  constructor
  · intro hns
    rw [Filter.tendsto_atTop_atTop]
    intro b
    have hnot : ¬ ∀ n : ℕ, s n ≤ b := by
      intro hle
      exact hns (summable_of_sum_range_le hf hle)
    push Not at hnot
    obtain ⟨N, hN⟩ := hnot
    exact ⟨N, fun n hn ↦ hN.le.trans (hs_mono hn)⟩
  · intro hdiv hsum
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp hdiv) (∑' i, f i + 1)
    have hle : s N ≤ ∑' i, f i := hsum.sum_le_tsum (Finset.range N) fun i _ ↦ hf i
    have hge : ∑' i, f i + 1 ≤ s N := hN N le_rfl
    linarith

/-- A nonnegative real sequence $f : \mathbb{N} \to \mathbb{R}$ is non-summable if and only if
its shifted partial sums $\sum_{i=0}^{n} f(i)$ diverge to $+\infty$. -/
theorem not_summable_iff_tendsto_sum_range_succ_atTop {f : ℕ → ℝ} (hf : ∀ n : ℕ, 0 ≤ f n) :
    ¬ Summable f ↔
      Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 1), f i) Filter.atTop Filter.atTop := by
  rw [not_summable_iff_tendsto_sum_range_atTop hf, ← Filter.tendsto_add_atTop_iff_nat 1]

end SeriesDivergence

/-! ### Convergence of Krasnosel'skii-Mann Iteration -/

section KrasnoselskiiMannConvergence

private lemma norm_le_of_sq_le_sq' {H : Type*} [SeminormedAddCommGroup H] {u v : H}
    (h : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2) : ‖u‖ ≤ ‖v‖ := by
  have habs := sq_le_sq.mp h
  rwa [abs_of_nonneg (norm_nonneg u), abs_of_nonneg (norm_nonneg v)] at habs

/-- One-step squared-norm descent inequality for an unbundled Krasnosel'skii-Mann sequence on a
convex invariant subset $D$ of a real inner product space: for every fixed point
$y \in \mathrm{Fix}(T) \cap D$,
$$\|x_{n+1} - y\|^2 \le \|x_n - y\|^2 - \alpha_n (1 - \alpha_n) \|T(x_n) - x_n\|^2.$$ -/
theorem krasnoselskiiMann_succ_sub_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {D : Set H} (hD : Convex ℝ D) {T : H → H}
    (hT_maps : Set.MapsTo T D D) (hT : IsNonexpansiveOn D T) {α : ℕ → ℝ}
    (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1) {x₀ : H} (hx₀ : x₀ ∈ D) {y : H}
    (hy : y ∈ Function.fixedPoints T ∩ D) (n : ℕ) :
    ‖krasnoselskiiMann T α x₀ (n + 1) - y‖ ^ 2 ≤
      ‖krasnoselskiiMann T α x₀ n - y‖ ^ 2 -
        α n * (1 - α n) *
          ‖T (krasnoselskiiMann T α x₀ n) - krasnoselskiiMann T α x₀ n‖ ^ 2 := by
  let xn := krasnoselskiiMann T α x₀ n
  have hxn_mem : xn ∈ D := krasnoselskiiMann_mem hD hT_maps hα hx₀ n
  have hsub : krasnoselskiiMann T α x₀ (n + 1) - y =
      (1 - α n) • (xn - y) + α n • (T xn - y) := by
    simp only [xn, krasnoselskiiMann_succ, sub_smul, one_smul, smul_sub]
    abel
  have hdiff : ‖(xn - y) - (T xn - y)‖ = ‖T xn - xn‖ := by
    have heq : (xn - y) - (T xn - y) = -(T xn - xn) := by abel
    rw [heq, norm_neg]
  have hT_le : ‖T xn - y‖ ^ 2 ≤ ‖xn - y‖ ^ 2 := by
    have hd : ‖T xn - y‖ ≤ ‖xn - y‖ := by
      have hyT : T y = y := hy.1.eq
      nth_rw 1 [← hyT]
      exact hT hxn_mem hy.2
    exact pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hmul : α n * ‖T xn - y‖ ^ 2 ≤ α n * ‖xn - y‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hT_le (hα n).1
  rw [hsub, norm_one_sub_smul_add_smul_sq, hdiff]
  linarith

/-- One-step squared-norm descent inequality for a bundled `KM D T` trajectory toward any fixed
point $y \in \mathrm{Fix}(T) \cap D$:
$$\|x_{n+1} - y\|^2 \le \|x_n - y\|^2 - \alpha_n (1 - \alpha_n) \|T(x_n) - x_n\|^2.$$ -/
theorem KM.norm_succ_sub_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : Set H} (hD : Convex ℝ D) {T : H → H} (hT_maps : Set.MapsTo T D D)
    (hT : IsNonexpansiveOn D T) (km : KM D T) (hα : ∀ n, km.α n ∈ Set.Icc (0 : ℝ) 1)
    {y : H} (hy : y ∈ Function.fixedPoints T ∩ D) (n : ℕ) :
    ‖km.x (n + 1) - y‖ ^ 2 ≤
      ‖km.x n - y‖ ^ 2 - km.α n * (1 - km.α n) * ‖T (km.x n) - km.x n‖ ^ 2 := by
  rw [km.x_eq_krasnoselskiiMann]
  exact krasnoselskiiMann_succ_sub_sq_le hD hT_maps hT hα km.hx₀ hy n

/-- Every `KM D T` trajectory with $\alpha_n \in [0, 1]$ for a nonexpansive self-map $T$ of a
convex set $D$ is Fejér monotone with respect to $\mathrm{Fix}(T) \cap D$. -/
theorem KM.isFejerMonotone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : Set H} (hD : Convex ℝ D) {T : H → H} (hT_maps : Set.MapsTo T D D)
    (hT : IsNonexpansiveOn D T) (km : KM D T) (hα : ∀ n, km.α n ∈ Set.Icc (0 : ℝ) 1) :
    IsFejerMonotone km.x (Function.fixedPoints T ∩ D) := by
  rw [isFejerMonotone_iff]
  intro y hy n
  have hstep := km.norm_succ_sub_sq_le hD hT_maps hT hα hy n
  have hwt : 0 ≤ km.α n * (1 - km.α n) * ‖T (km.x n) - km.x n‖ ^ 2 :=
    mul_nonneg (mul_nonneg (hα n).1 (sub_nonneg.mpr (hα n).2)) (sq_nonneg _)
  exact norm_le_of_sq_le_sq' (by linarith)

/-- Residual norms $\|T(x_n) - x_n\|$ along a `KM D T` trajectory of a nonexpansive self-map $T$
of a convex set $D$ with $\alpha_n \in [0, 1]$ form an antitone sequence. -/
theorem KM.antitone_norm_sub_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {D : Set H} (hD : Convex ℝ D) {T : H → H} (hT_maps : Set.MapsTo T D D)
    (hT : IsNonexpansiveOn D T) (km : KM D T) (hα : ∀ n, km.α n ∈ Set.Icc (0 : ℝ) 1) :
    Antitone (fun n ↦ ‖T (km.x n) - km.x n‖) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hxn_mem : km.x n ∈ D := km.mem hD hT_maps hα n
  have hxn1_mem : km.x (n + 1) ∈ D := km.mem hD hT_maps hα (n + 1)
  have hstep1 : km.x (n + 1) - km.x n = km.α n • (T (km.x n) - km.x n) := by
    rw [km.update n, add_sub_cancel_left]
  have hstep2 : km.x (n + 1) - T (km.x n) = (1 - km.α n) • (km.x n - T (km.x n)) := by
    rw [km.update n]
    module
  have hT_le : ‖T (km.x (n + 1)) - T (km.x n)‖ ≤ ‖km.x (n + 1) - km.x n‖ :=
    hT hxn1_mem hxn_mem
  calc ‖T (km.x (n + 1)) - km.x (n + 1)‖
      = ‖(T (km.x (n + 1)) - T (km.x n)) + (T (km.x n) - km.x (n + 1))‖ := by
          rw [sub_add_sub_cancel]
    _ ≤ ‖T (km.x (n + 1)) - T (km.x n)‖ + ‖T (km.x n) - km.x (n + 1)‖ := norm_add_le _ _
    _ ≤ ‖km.x (n + 1) - km.x n‖ + ‖km.x (n + 1) - T (km.x n)‖ := by
          rw [norm_sub_rev (T (km.x n)) (km.x (n + 1))]
          gcongr
    _ = km.α n * ‖T (km.x n) - km.x n‖ + (1 - km.α n) * ‖T (km.x n) - km.x n‖ := by
          rw [hstep1, hstep2, norm_smul, norm_smul, Real.norm_of_nonneg (hα n).1,
            Real.norm_of_nonneg (sub_nonneg.mpr (hα n).2), norm_sub_rev (km.x n) (T (km.x n))]
    _ = ‖T (km.x n) - km.x n‖ := by ring

/-- Summability of the weighted squared residuals
$\sum_{n=0}^\infty \alpha_n (1 - \alpha_n) \|T(x_n) - x_n\|^2$ along a `KM D T` trajectory when
$\mathrm{Fix}(T) \cap D$ is nonempty and $\alpha_n \in [0, 1]$. -/
theorem KM.summable_mul_norm_sub_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : Set H} (hD : Convex ℝ D) {T : H → H} (hT_maps : Set.MapsTo T D D)
    (hT : IsNonexpansiveOn D T) (km : KM D T)
    (hfix : (Function.fixedPoints T ∩ D).Nonempty)
    (hα : ∀ n, km.α n ∈ Set.Icc (0 : ℝ) 1) :
    Summable (fun n ↦ km.α n * (1 - km.α n) * ‖T (km.x n) - km.x n‖ ^ 2) := by
  obtain ⟨y, hy⟩ := hfix
  refine summable_of_sum_range_le (fun n ↦ ?_) (c := ‖km.x 0 - y‖ ^ 2) (fun N ↦ ?_)
  · exact mul_nonneg (mul_nonneg (hα n).1 (sub_nonneg.mpr (hα n).2)) (sq_nonneg _)
  · have hstep : ∀ n : ℕ,
        km.α n * (1 - km.α n) * ‖T (km.x n) - km.x n‖ ^ 2 ≤
          ‖km.x n - y‖ ^ 2 - ‖km.x (n + 1) - y‖ ^ 2 := fun n ↦ by
      linarith [km.norm_succ_sub_sq_le hD hT_maps hT hα hy n]
    calc ∑ n ∈ Finset.range N, km.α n * (1 - km.α n) * ‖T (km.x n) - km.x n‖ ^ 2
        ≤ ∑ n ∈ Finset.range N, (‖km.x n - y‖ ^ 2 - ‖km.x (n + 1) - y‖ ^ 2) :=
          Finset.sum_le_sum fun n _ ↦ hstep n
      _ = ‖km.x 0 - y‖ ^ 2 - ‖km.x N - y‖ ^ 2 :=
          Finset.sum_range_sub' (fun n ↦ ‖km.x n - y‖ ^ 2) N
      _ ≤ ‖km.x 0 - y‖ ^ 2 := by
          linarith [sq_nonneg ‖km.x N - y‖]

/-- Asymptotic regularity (norm form): if $D$ is convex, $T(D) \subseteq D$, $T$ is nonexpansive
on $D$, $\mathrm{Fix}(T) \cap D$ is nonempty, $\alpha_n \in [0, 1]$, and
$\sum_{n=0}^\infty \alpha_n (1 - \alpha_n) = +\infty$, then $\|T(x_n) - x_n\| \to 0$. -/
theorem KM.tendsto_norm_sub_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : Set H} (hD : Convex ℝ D) {T : H → H} (hT_maps : Set.MapsTo T D D)
    (hT : IsNonexpansiveOn D T) (km : KM D T)
    (hfix : (Function.fixedPoints T ∩ D).Nonempty)
    (hα1 : ∀ n, km.α n ∈ Set.Icc (0 : ℝ) 1)
    (hα2 : Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 1), km.α i * (1 - km.α i))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ ‖T (km.x n) - km.x n‖) Filter.atTop (nhds 0) := by
  have hwt_nn : ∀ n : ℕ, 0 ≤ km.α n * (1 - km.α n) := fun n ↦
    mul_nonneg (hα1 n).1 (sub_nonneg.mpr (hα1 n).2)
  have hdiv : ¬ Summable (fun n ↦ km.α n * (1 - km.α n)) :=
    (not_summable_iff_tendsto_sum_range_succ_atTop hwt_nn).mpr hα2
  let r : ℕ → ℝ := fun n ↦ ‖T (km.x n) - km.x n‖
  have hanti : Antitone r := km.antitone_norm_sub_apply hD hT_maps hT hα1
  have hbdd : BddBelow (Set.range r) := ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩
  have htend : Filter.Tendsto r Filter.atTop (nhds (⨅ n, r n)) :=
    tendsto_atTop_ciInf hanti hbdd
  have hinf_nn : 0 ≤ ⨅ n, r n := le_ciInf fun _ ↦ norm_nonneg _
  have hle_r : ∀ n : ℕ, (⨅ k, r k) ≤ r n := fun n ↦ ciInf_le hbdd n
  have hinf_eq : (⨅ n, r n) = 0 := by
    by_contra hne
    have hpos : 0 < ⨅ n, r n := lt_of_le_of_ne hinf_nn (Ne.symm hne)
    have hsum := km.summable_mul_norm_sub_sq hD hT_maps hT hfix hα1
    have hcomp : Summable (fun n ↦ km.α n * (1 - km.α n) * (⨅ k, r k) ^ 2) := by
      refine Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg (hwt_nn n) (sq_nonneg _))
        (fun n ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hinf_nn (hle_r n) 2) (hwt_nn n))
        hsum
    have hα_sum : Summable (fun n ↦ km.α n * (1 - km.α n)) := by
      have hmul := hcomp.mul_right ((⨅ k, r k) ^ 2)⁻¹
      refine hmul.congr fun n ↦ ?_
      field_simp [hpos.ne']
    exact hdiv hα_sum
  rwa [hinf_eq] at htend

/-- Asymptotic regularity (vector residual form): under the hypotheses of
`KM.tendsto_norm_sub_zero`, the residual sequence $x_n - T(x_n)$ converges strongly to $0$. -/
theorem KM.tendsto_sub_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {D : Set H} (hD : Convex ℝ D) {T : H → H} (hT_maps : Set.MapsTo T D D)
    (hT : IsNonexpansiveOn D T) (km : KM D T)
    (hfix : (Function.fixedPoints T ∩ D).Nonempty)
    (hα1 : ∀ n, km.α n ∈ Set.Icc (0 : ℝ) 1)
    (hα2 : Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 1), km.α i * (1 - km.α i))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun n ↦ km.x n - T (km.x n)) Filter.atTop (nhds 0) := by
  have hnorm : Filter.Tendsto (fun n ↦ ‖km.x n - T (km.x n)‖) Filter.atTop (nhds 0) := by
    simpa only [norm_sub_rev] using km.tendsto_norm_sub_zero hD hT_maps hT hfix hα1 hα2
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- **Groetsch's weak convergence theorem** (unique-limit formulation): in a real Hilbert space,
if $D$ is closed and convex, $T : H \to H$ maps $D$ into $D$ and is nonexpansive on $D$,
$\mathrm{Fix}(T) \cap D$ is nonempty, $\alpha_n \in [0, 1]$, and
$\sum_{n=0}^\infty \alpha_n (1 - \alpha_n) = +\infty$, then every `KM D T` sequence converges
weakly to a unique point $y_0 \in \mathrm{Fix}(T) \cap D$. -/
theorem groetsch_convergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {D : Set H} (hD_conv : Convex ℝ D) (hD_closed : IsClosed D)
    {T : H → H} (hT_maps : Set.MapsTo T D D) (hT : IsNonexpansiveOn D T)
    (km : KM D T) (hfix : (Function.fixedPoints T ∩ D).Nonempty)
    (hα1 : ∀ n, km.α n ∈ Set.Icc (0 : ℝ) 1)
    (hα2 : Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 1), km.α i * (1 - km.α i))
      Filter.atTop Filter.atTop) :
    ∃! y₀ : H, y₀ ∈ Function.fixedPoints T ∩ D ∧ TendstoWeakly km.x y₀ := by
  have hfejer := km.isFejerMonotone hD_conv hT_maps hT hα1
  have hres := km.tendsto_sub_zero hD_conv hT_maps hT hfix hα1 hα2
  have hmem := km.mem hD_conv hT_maps hα1
  have hT_lip : LipschitzOnWith 1 T D := lipschitzOnWith_one_iff_isNonexpansiveOn.mpr hT
  refine existsUnique_mem_tendstoWeakly_of_isFejerMonotone hfix hfejer fun p hp ↦ ?_
  obtain ⟨φ, hφ, hw_sub⟩ := mem_weakSeqClusterSet_iff_tendstoWeakly.mp hp
  exact weakLimit_mem_fixedPoints_inter_of_isClosed_convex hD_closed hD_conv hT_lip
    (fun k ↦ hmem (φ k)) hw_sub (hres.comp hφ.tendsto_atTop)

/-- **Groetsch's convergence theorem** for Krasnosel'skii-Mann iteration in a real Hilbert space:
if $D \subseteq H$ is closed and convex, $T(D) \subseteq D$, $T$ is nonexpansive on $D$,
$\mathrm{Fix}(T) \cap D$ is nonempty, $\alpha_n \in [0, 1]$, and
$\sum_{n=0}^\infty \alpha_n (1 - \alpha_n) = +\infty$, then the iterates $\{x_n\}$ are Fejér
monotone with respect to $\mathrm{Fix}(T) \cap D$, the residuals $T(x_n) - x_n$ converge
strongly to $0$, and $\{x_n\}$ converges weakly to a point $y_0 \in \mathrm{Fix}(T) \cap D$. -/
theorem groetsch_theorem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {D : Set H} (hD_conv : Convex ℝ D) (hD_closed : IsClosed D)
    {T : H → H} (hT_maps : Set.MapsTo T D D) (hT : IsNonexpansiveOn D T)
    (km : KM D T) (hfix : (Function.fixedPoints T ∩ D).Nonempty)
    (hα1 : ∀ n, km.α n ∈ Set.Icc (0 : ℝ) 1)
    (hα2 : Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 1), km.α i * (1 - km.α i))
      Filter.atTop Filter.atTop) :
    IsFejerMonotone km.x (Function.fixedPoints T ∩ D) ∧
      Filter.Tendsto (fun n ↦ ‖T (km.x n) - km.x n‖) Filter.atTop (nhds 0) ∧
      ∃ y₀ ∈ Function.fixedPoints T ∩ D, TendstoWeakly km.x y₀ := by
  obtain ⟨y₀, hy₀, -⟩ :=
    groetsch_convergence hD_conv hD_closed hT_maps hT km hfix hα1 hα2
  exact ⟨km.isFejerMonotone hD_conv hT_maps hT hα1,
    km.tendsto_norm_sub_zero hD_conv hT_maps hT hfix hα1 hα2, ⟨y₀, hy₀⟩⟩

end KrasnoselskiiMannConvergence

/-! ### Infinite-Dimensional Joint-Satisfiability Example -/

section ConcreteExample

/-- Concrete Krasnosel'skii-Mann trajectory on the closed unit ball of
$\ell^2(\mathbb{N}, \mathbb{R})$ for the reflection $T(x) = -x$, initial vector
$x_0 = e_0$, and constant relaxation $\alpha_n = 1 / 2$. -/
@[expose]
noncomputable def km_neg_lp_closedBall :
    KM (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) (fun x ↦ -x) where
  x₀ := lp.single 2 0 (1 : ℝ)
  α := fun _ ↦ (1 / 2 : ℝ)
  x := krasnoselskiiMann (fun x ↦ -x) (fun _ ↦ (1 / 2 : ℝ)) (lp.single 2 0 (1 : ℝ))
  hx₀ := by rw [Metric.mem_closedBall, dist_zero_right, norm_lp_single_one]
  initial_value := krasnoselskiiMann_zero _ _ _
  update := krasnoselskiiMann_succ_eq_add_smul_sub _ _ _

/-- Definitional equality for `km_neg_lp_closedBall`. -/
theorem km_neg_lp_closedBall_def :
    km_neg_lp_closedBall =
      { x₀ := (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)
        α := fun _ ↦ (1 / 2 : ℝ)
        x := krasnoselskiiMann (fun x ↦ -x) (fun _ ↦ (1 / 2 : ℝ)) (lp.single 2 0 (1 : ℝ))
        hx₀ := by rw [Metric.mem_closedBall, dist_zero_right, norm_lp_single_one]
        initial_value := krasnoselskiiMann_zero _ _ _
        update := krasnoselskiiMann_succ_eq_add_smul_sub _ _ _ } :=
  rfl

/-- Joint-satisfiability witness in the infinite-dimensional Hilbert space
$\ell^2(\mathbb{N}, \mathbb{R})$: on $D = \overline{B}(0, 1)$ with $T(x) = -x$,
$x_0 = e_0 \ne 0$, and $\alpha_n = 1 / 2$, every hypothesis of `groetsch_theorem` holds
simultaneously and yields weak convergence to a fixed point in $D$, while Picard iteration of
$T$ from $x_0$ fails to converge. -/
theorem groetsch_neg_lp_closedBall :
    IsFejerMonotone km_neg_lp_closedBall.x
        (Function.fixedPoints (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ -x) ∩
          Metric.closedBall 0 1) ∧
      Filter.Tendsto
        (fun n ↦ ‖-(km_neg_lp_closedBall.x n) - km_neg_lp_closedBall.x n‖)
        Filter.atTop (nhds 0) ∧
      (∃ y₀ ∈ Function.fixedPoints (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ -x) ∩
          Metric.closedBall 0 1, TendstoWeakly km_neg_lp_closedBall.x y₀) ∧
      ¬ ∃ p : lp (fun _ : ℕ ↦ ℝ) 2,
        Filter.Tendsto
          (fun n ↦ (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ -x)^[n] (lp.single 2 0 (1 : ℝ)))
          Filter.atTop (nhds p) := by
  let D : Set (lp (fun _ : ℕ ↦ ℝ) 2) := Metric.closedBall 0 1
  let T : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 := fun x ↦ -x
  have hD_conv : Convex ℝ D := convex_closedBall 0 1
  have hD_closed : IsClosed D := Metric.isClosed_closedBall
  have hT_maps : Set.MapsTo T D D := fun x hx ↦ by
    simpa only [D, T, Metric.mem_closedBall, dist_zero_right, norm_neg] using hx
  have hT : IsNonexpansiveOn D T := fun x _ y _ ↦ by
    simp only [T, neg_sub_neg, norm_sub_rev]
    exact le_rfl
  have hfix : (Function.fixedPoints T ∩ D).Nonempty :=
    ⟨0, neg_zero, Metric.mem_closedBall_self zero_le_one⟩
  have hα1 : ∀ n, km_neg_lp_closedBall.α n ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ by
    change (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1
    norm_num
  have hα2 :
      Filter.Tendsto
        (fun n ↦ ∑ i ∈ Finset.range (n + 1),
          km_neg_lp_closedBall.α i * (1 - km_neg_lp_closedBall.α i))
        Filter.atTop Filter.atTop := by
    have heq :
        (fun n : ℕ ↦ ∑ i ∈ Finset.range (n + 1),
          km_neg_lp_closedBall.α i * (1 - km_neg_lp_closedBall.α i)) =
          fun n : ℕ ↦ ((n : ℝ) + 1) * (1 / 4 : ℝ) := by
      ext n
      change (∑ _i ∈ Finset.range (n + 1), (1 / 2 : ℝ) * (1 - 1 / 2)) =
        ((n : ℝ) + 1) * (1 / 4 : ℝ)
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    rw [heq]
    have hadd : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact hadd.atTop_mul_const (by norm_num)
  have hgroetsch :=
    groetsch_theorem hD_conv hD_closed hT_maps hT km_neg_lp_closedBall hfix hα1 hα2
  have hx0_ne : (lp.single 2 0 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) ≠ 0 := by
    intro h0
    have hnorm : (1 : ℝ) = 0 := by
      have hn := congrArg norm h0
      rwa [norm_lp_single_one, norm_zero] at hn
    exact one_ne_zero hnorm
  exact ⟨hgroetsch.1, hgroetsch.2.1, hgroetsch.2.2, not_exists_tendsto_iterate_neg hx0_ne⟩

end ConcreteExample

end Papers.arxiv_2602_17064
