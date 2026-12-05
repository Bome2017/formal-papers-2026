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

public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive

import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Krasnosel'skii-Mann and Halpern Fixed-Point Iterations

This module formalizes the iterative-scheme foundations, subset invariance properties, Picard
non-convergence witness, and two-trajectory Halpern contraction estimates of Yifan Bai, Yantao Li,
Jian Yu, and Jingwei Liang, *Formalization of Two Fixed-Point Algorithms in Hilbert Spaces*
(`arXiv:2602.17064v1`, https://arxiv.org/abs/2602.17064v1):

- Equivalence bridges between metric `1`-Lipschitz predicates (`LipschitzOnWith 1`,
  `LipschitzWith 1`) and subset/ambient norm nonexpansiveness (`IsNonexpansiveOn`) on normed
  additive commutative groups.
- Picard iteration witnesses: convergence for the identity map `id` (`tendsto_iterate_id`) vs.
  non-convergence for the nonexpansive reflection $T(x) = -x$ at any nonzero vector $v \ne 0$
  (`not_exists_tendsto_iterate_neg`).
- Bundled iterative schemes `KM` and `Halpern` with `@[ext]`, canonical constructors from
  `krasnoselskiiMann` and `halpernIterate`, recurrence uniqueness, convex-subset invariance, and
  concrete non-degenerate instantiations on `[-1, 1] ⊆ ℝ`.
- General-schedule Halpern iteration `halpernIterate` ($x_0$ at $0$ and
  $x_{k+1} = \alpha_k u + (1 - \alpha_k) T(x_k)$), anchor fixed-point stationarity, product and
  exponential two-trajectory contraction bounds
  $\|x_{n+1} - y_{n+1}\| \le \|x_0 - y_0\| \exp(-\sum_{k=0}^n \alpha_k)$, and asymptotic
  trajectory synchronization $\|x_n - y_n\| \to 0$ when $\sum_{k=0}^\infty \alpha_k = +\infty$.

## Main declarations

- `lipschitzOnWith_one_iff_isNonexpansiveOn`, `lipschitzWith_one_iff_isNonexpansiveOn_univ`
- `tendsto_iterate_id`, `not_exists_tendsto_iterate_neg`
- `KM`, `KM.ofKrasnoselskiiMann`, `KM.x_eq_krasnoselskiiMann`, `KM.mem`, `km_neg_Icc`
- `krasnoselskiiMann_succ_eq_add_smul_sub`, `eq_krasnoselskiiMann_of_rec`,
  `krasnoselskiiMann_mem`
- `Halpern`, `Halpern.ofHalpernIterate`, `Halpern.x_eq_halpernIterate`, `Halpern.mem`,
  `halpern_neg_Icc`
- `halpernIterate`, `halpernIterate_def`, `halpernIterate_zero`, `halpernIterate_succ`,
  `halpernIterate_succ_sub_halpernIterate_succ`, `eq_halpernIterate_of_rec`,
  `halpernIterate_mem`, `halpernIterate_eq_of_isFixedPt`
- `tendsto_mul_exp_neg_sum_zero`, `norm_halpernIterate_sub_le_prod`, `halpern_norm_diff_bound`,
  `halpern_prod_norm_diff_tendsto_zero`, `tendsto_sub_halpernIterate_zero`

## Source correspondence

Anchored to `main.tex` (`arXiv:2602.17064v1`):
- Section 1.1 (`\eqref{eq:picard}`, lines 116-121): `tendsto_iterate_id` and
  `not_exists_tendsto_iterate_neg` (paired with `lipschitzWith_one_neg_id`).
- Section 1.1 & Section 3.2 (`\eqref{eq:KM}`, lines 132-136 and
  598-614): `KM`, `KM.ofKrasnoselskiiMann`, `KM.x_eq_krasnoselskiiMann`, `KM.mem`,
  `krasnoselskiiMann_succ_eq_add_smul_sub`, `eq_krasnoselskiiMann_of_rec`,
  `krasnoselskiiMann_mem`.
- Section 1.1 & Section 3.2 (`\eqref{eq:Halpern}`, lines 124-130 and
  621-635): `Halpern`, `Halpern.ofHalpernIterate`, `Halpern.x_eq_halpernIterate`, `Halpern.mem`,
  `halpernIterate`, `halpernIterate_def`, `halpernIterate_zero`, `halpernIterate_succ`,
  `halpernIterate_succ_sub_halpernIterate_succ`, `eq_halpernIterate_of_rec`,
  `halpernIterate_mem`, `halpernIterate_eq_of_isFixedPt`.
- Section 3.1 (`\label{def:nonexp}`, lines 475-488):
  `lipschitzOnWith_one_iff_isNonexpansiveOn`, `lipschitzWith_one_iff_isNonexpansiveOn_univ`.
- Section 4.2 Case 2 (`\label{sec:halpern}`, lines 867-873):
  `tendsto_mul_exp_neg_sum_zero`, `norm_halpernIterate_sub_le_prod`, `halpern_norm_diff_bound`,
  `halpern_prod_norm_diff_tendsto_zero`, `tendsto_sub_halpernIterate_zero`.

## Formalization Notes

In Section 1.1 (`main.tex`, line 120), the motivating example for
non-convergence of Picard iteration among nonexpansive operators is written as $T = \mathrm{Id}$.
However, for $T = \mathrm{Id}$ the Picard orbit is constant and converges for every $x_0$
(`tendsto_iterate_id`), whereas the standard nonexpansive non-convergent counterexample is
$T = -\mathrm{Id}$ (`not_exists_tendsto_iterate_neg`).
-/

public section

namespace Papers.arxiv_2602_17064

open Filter
open scoped NNReal

/-! ### Nonexpansiveness Metric Bridges -/

section NonexpansiveBridge

variable {E : Type*} [NormedAddCommGroup E]

/-- On any subset $D$ of a normed additive commutative group $E$, `1`-Lipschitz continuity
(`LipschitzOnWith 1 T D`) is equivalent to norm nonexpansiveness (`IsNonexpansiveOn D T`). -/
@[simp]
theorem lipschitzOnWith_one_iff_isNonexpansiveOn {D : Set E} {T : E → E} :
    LipschitzOnWith 1 T D ↔ IsNonexpansiveOn D T := by
  rw [lipschitzOnWith_iff_dist_le_mul, isNonexpansiveOn_iff]
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]

/-- Global `1`-Lipschitz continuity (`LipschitzWith 1 T`) on a normed additive commutative group $E$
is equivalent to norm nonexpansiveness on `Set.univ` (`IsNonexpansiveOn Set.univ T`). -/
@[simp]
theorem lipschitzWith_one_iff_isNonexpansiveOn_univ {T : E → E} :
    LipschitzWith 1 T ↔ IsNonexpansiveOn Set.univ T := by
  rw [← lipschitzOnWith_univ, lipschitzOnWith_one_iff_isNonexpansiveOn]

end NonexpansiveBridge

/-! ### Picard Convergence for Identity and Non-Convergence for Negation -/

section PicardNonConvergence

variable {E : Type*} [NormedAddCommGroup E]

/-- For the identity operator `id : E → E`, every Picard iterate equals `x₀` and hence converges
to `x₀`. -/
theorem tendsto_iterate_id (x₀ : E) :
    Filter.Tendsto (fun n ↦ (id : E → E)^[n] x₀) Filter.atTop (nhds x₀) := by
  simp only [Function.iterate_id, id_eq]
  exact tendsto_const_nhds

/-- For any nonzero vector $v \ne 0$ in a real normed space $E$, the Picard orbit $x_n = (-I)^n(v)$
of the nonexpansive reflection $x \mapsto -x$ fails to converge to any limit $p \in E$. -/
theorem not_exists_tendsto_iterate_neg [NormedSpace ℝ E] {v : E} (hv : v ≠ 0) :
    ¬ ∃ p : E, Filter.Tendsto (fun n ↦ ((fun x : E ↦ -x)^[n] v)) Filter.atTop (nhds p) := by
  rintro ⟨p, hp⟩
  set f : E → E := fun x ↦ -x
  have hp_succ : Filter.Tendsto (fun n ↦ f^[n + 1] v) Filter.atTop (nhds p) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hp
  have hp_neg : Filter.Tendsto (fun n ↦ f^[n + 1] v) Filter.atTop (nhds (-p)) := by
    simpa only [Function.iterate_succ_apply', f] using hp.neg
  have hp_eq_neg : p = -p := tendsto_nhds_unique hp_succ hp_neg
  have h2p : (2 : ℝ) • p = 0 := by
    rw [two_smul, ← sub_neg_eq_add, ← hp_eq_neg, sub_self]
  have hp0 : p = 0 := (smul_eq_zero.mp h2p).resolve_left two_ne_zero
  have hnorm_const : ∀ n : ℕ, ‖f^[n] v‖ = ‖v‖ := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', norm_neg, ih]
  have hnorm_lim : Filter.Tendsto (fun _ : ℕ ↦ ‖v‖) Filter.atTop (nhds (0 : ℝ)) := by
    simpa only [hnorm_const, hp0, norm_zero] using hp.norm
  exact hv (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hnorm_lim))

end PicardNonConvergence

/-! ### Krasnosel'skii-Mann Iteration on Subsets -/

section KrasnoselskiiMann

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Residual-step representation of the Krasnosel'skii-Mann update:
$x_{n+1} = x_n + \alpha_n (T(x_n) - x_n)$. -/
theorem krasnoselskiiMann_succ_eq_add_smul_sub (T : E → E) (α : ℕ → ℝ) (x₀ : E) (n : ℕ) :
    krasnoselskiiMann T α x₀ (n + 1) =
      krasnoselskiiMann T α x₀ n +
        α n • (T (krasnoselskiiMann T α x₀ n) - krasnoselskiiMann T α x₀ n) := by
  rw [krasnoselskiiMann_succ, sub_smul, one_smul, smul_sub]
  abel

/-- Any sequence $x : \mathbb{N} \to E$ satisfying $x_0 = x_0$ and
$x_{n+1} = x_n + \alpha_n (T(x_n) - x_n)$ coincides with `krasnoselskiiMann T α x₀`. -/
theorem eq_krasnoselskiiMann_of_rec {T : E → E} {α : ℕ → ℝ} {x₀ : E} {x : ℕ → E}
    (h0 : x 0 = x₀) (hstep : ∀ n, x (n + 1) = x n + α n • (T (x n) - x n)) :
    x = krasnoselskiiMann T α x₀ := by
  funext n
  induction n with
  | zero => rw [h0, krasnoselskiiMann_zero]
  | succ n ih => rw [hstep n, ih, krasnoselskiiMann_succ_eq_add_smul_sub]

/-- Convex-subset invariance of the Krasnosel'skii-Mann iteration: if $D \subseteq E$ is convex,
$T(D) \subseteq D$, $\alpha_n \in [0, 1]$ for all $n$, and $x_0 \in D$, then every iterate
`krasnoselskiiMann T α x₀ n` belongs to $D$. -/
theorem krasnoselskiiMann_mem {D : Set E} (hD : Convex ℝ D) {T : E → E} (hT : Set.MapsTo T D D)
    {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1) {x₀ : E} (hx₀ : x₀ ∈ D) (n : ℕ) :
    krasnoselskiiMann T α x₀ n ∈ D := by
  induction n with
  | zero => rwa [krasnoselskiiMann_zero]
  | succ n ih =>
    rw [krasnoselskiiMann_succ]
    exact hD ih (hT ih) (sub_nonneg.mpr (hα n).2) (hα n).1 (sub_add_cancel 1 (α n))

/-- A Krasnosel'skii-Mann iteration sequence for `T : E → E` starting in `D : Set E`, with
initial point `x₀ ∈ D`, weights `α : ℕ → ℝ`, and trajectory `x : ℕ → E` satisfying
`x (n + 1) = x n + α n • (T (x n) - x n)`. -/
@[ext]
structure KM (D : Set E) (T : E → E) where
  /-- Initial point in `D`. -/
  x₀ : E
  /-- Relaxation parameter sequence. -/
  α : ℕ → ℝ
  /-- Generated iterate sequence. -/
  x : ℕ → E
  /-- Membership of the initial point in `D`. -/
  hx₀ : x₀ ∈ D
  /-- Initial condition `x 0 = x₀`. -/
  initial_value : x 0 = x₀
  /-- Krasnosel'skii-Mann update recurrence. -/
  update : ∀ n : ℕ, x (n + 1) = x n + α n • (T (x n) - x n)

/-- Canonical `KM D T` trajectory built from `krasnoselskiiMann`. -/
def KM.ofKrasnoselskiiMann {D : Set E} {T : E → E} {x₀ : E} (hx₀ : x₀ ∈ D) (α : ℕ → ℝ) :
    KM D T where
  x₀ := x₀
  α := α
  x := krasnoselskiiMann T α x₀
  hx₀ := hx₀
  initial_value := krasnoselskiiMann_zero T α x₀
  update := krasnoselskiiMann_succ_eq_add_smul_sub T α x₀

/-- Every `km : KM D T` trajectory coincides with `krasnoselskiiMann T km.α km.x₀`. -/
theorem KM.x_eq_krasnoselskiiMann {D : Set E} {T : E → E} (km : KM D T) :
    km.x = krasnoselskiiMann T km.α km.x₀ :=
  eq_krasnoselskiiMann_of_rec km.initial_value km.update

/-- Every iterate of `km : KM D T` stays in `D` when `D` is convex, `T(D) ⊆ D`, and
`km.α n ∈ [0, 1]`. -/
theorem KM.mem {D : Set E} (hD : Convex ℝ D) {T : E → E} (hT : Set.MapsTo T D D) (km : KM D T)
    (hα : ∀ n, km.α n ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) : km.x n ∈ D := by
  rw [km.x_eq_krasnoselskiiMann]
  exact krasnoselskiiMann_mem hD hT hα km.hx₀ n

/-- Non-degenerate concrete `KM` instance on `[-1, 1] ⊆ ℝ` for `T(x) = -x` with `α n = 1 / 2`
and `x₀ = 1`. -/
noncomputable def km_neg_Icc : KM (Set.Icc (-1 : ℝ) 1) (fun x ↦ -x) :=
  KM.ofKrasnoselskiiMann (x₀ := (1 : ℝ)) (by norm_num) (fun _ ↦ (1 / 2 : ℝ))

end KrasnoselskiiMann

/-! ### General-Schedule Halpern Iteration & Trajectory Contraction -/

section HalpernModule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- General-schedule Halpern iteration generated by an operator $T : E \to E$, an anchor point
$u \in E$, a weight sequence $\alpha : \mathbb{N} \to \mathbb{R}$, and an initial point
$x_0 \in E$, defined recursively by $x_0$ at $0$ and
$x_{k+1} = \alpha_k u + (1 - \alpha_k) T(x_k)$. -/
@[expose]
def halpernIterate (T : E → E) (u : E) (α : ℕ → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => α k • u + (1 - α k) • T (halpernIterate T u α x₀ k)

/-- Stepwise definitional equation for `halpernIterate`. -/
theorem halpernIterate_def (T : E → E) (u : E) (α : ℕ → ℝ) (x₀ : E) :
    ∀ k : ℕ,
      halpernIterate T u α x₀ k =
        match k with
        | 0 => x₀
        | m + 1 => α m • u + (1 - α m) • T (halpernIterate T u α x₀ m)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value of `halpernIterate` at index `0`. -/
@[simp, grind =]
theorem halpernIterate_zero (T : E → E) (u : E) (α : ℕ → ℝ) (x₀ : E) :
    halpernIterate T u α x₀ 0 = x₀ :=
  rfl

/-- Recursive step of `halpernIterate` at index `k + 1`. -/
@[simp, grind =]
theorem halpernIterate_succ (T : E → E) (u : E) (α : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    halpernIterate T u α x₀ (k + 1) =
      α k • u + (1 - α k) • T (halpernIterate T u α x₀ k) :=
  rfl

/-- Difference of two Halpern trajectories sharing the same operator $T$, anchor $u$, and weight
schedule $\alpha$: the anchor terms cancel, leaving
$x_{k+1} - y_{k+1} = (1 - \alpha_k) (T(x_k) - T(y_k))$. -/
theorem halpernIterate_succ_sub_halpernIterate_succ (T : E → E) (u : E) (α : ℕ → ℝ)
    (x₀ y₀ : E) (k : ℕ) :
    halpernIterate T u α x₀ (k + 1) - halpernIterate T u α y₀ (k + 1) =
      (1 - α k) • (T (halpernIterate T u α x₀ k) - T (halpernIterate T u α y₀ k)) := by
  rw [halpernIterate_succ, halpernIterate_succ, smul_sub]
  abel

/-- Any sequence $x : \mathbb{N} \to E$ satisfying $x_0 = x_0$ and
$x_{k+1} = \alpha_k u + (1 - \alpha_k) T(x_k)$ coincides with `halpernIterate T u α x₀`. -/
theorem eq_halpernIterate_of_rec {T : E → E} {u : E} {α : ℕ → ℝ} {x₀ : E} {x : ℕ → E}
    (h0 : x 0 = x₀) (hstep : ∀ k, x (k + 1) = α k • u + (1 - α k) • T (x k)) :
    x = halpernIterate T u α x₀ := by
  funext k
  induction k with
  | zero => rw [h0, halpernIterate_zero]
  | succ k ih => rw [hstep k, ih, halpernIterate_succ]

/-- Convex-subset invariance of `halpernIterate`: if $D \subseteq E$ is convex, $T(D) \subseteq D$,
$u \in D$, $\alpha_n \in [0, 1]$ for all $n$, and $x_0 \in D$, then every iterate
`halpernIterate T u α x₀ n` belongs to $D$. -/
theorem halpernIterate_mem {D : Set E} (hD : Convex ℝ D) {T : E → E} (hT : Set.MapsTo T D D)
    {u : E} (hu : u ∈ D) {α : ℕ → ℝ} (hα : ∀ n, α n ∈ Set.Icc (0 : ℝ) 1)
    {x₀ : E} (hx₀ : x₀ ∈ D) (n : ℕ) :
    halpernIterate T u α x₀ n ∈ D := by
  induction n with
  | zero => rwa [halpernIterate_zero]
  | succ k ih =>
    rw [halpernIterate_succ]
    exact hD hu (hT ih) (hα k).1 (sub_nonneg.mpr (hα k).2) (add_sub_cancel (α k) 1)

/-- If the anchor $u$ is a fixed point of $T$ and $x_0 = u$, then the Halpern sequence remains
stationary at $u$ for every weight schedule $\alpha$. -/
theorem halpernIterate_eq_of_isFixedPt {T : E → E} {u : E} (hu : Function.IsFixedPt T u)
    (α : ℕ → ℝ) (n : ℕ) :
    halpernIterate T u α u n = u := by
  induction n with
  | zero => exact halpernIterate_zero T u α u
  | succ k ih => rw [halpernIterate_succ, ih, hu.eq, ← add_smul, add_sub_cancel, one_smul]

/-- A Halpern iteration sequence for `T : E → E` with initial point `x₀`, anchor `u`, weight
sequence `α : ℕ → ℝ`, and trajectory `x : ℕ → E` satisfying
`x (k + 1) = α k • u + (1 - α k) • T (x k)`. -/
@[ext]
structure Halpern (T : E → E) where
  /-- Initial point. -/
  x₀ : E
  /-- Anchor point. -/
  u : E
  /-- Generated iterate sequence. -/
  x : ℕ → E
  /-- Anchor weight sequence. -/
  α : ℕ → ℝ
  /-- Initial condition `x 0 = x₀`. -/
  initial_value : x 0 = x₀
  /-- Halpern update recurrence. -/
  update : ∀ k : ℕ, x (k + 1) = α k • u + (1 - α k) • T (x k)

/-- Canonical `Halpern T` trajectory built from `halpernIterate`. -/
def Halpern.ofHalpernIterate {T : E → E} (x₀ u : E) (α : ℕ → ℝ) : Halpern T where
  x₀ := x₀
  u := u
  x := halpernIterate T u α x₀
  α := α
  initial_value := halpernIterate_zero T u α x₀
  update := halpernIterate_succ T u α x₀

/-- Every `alg : Halpern T` trajectory coincides with `halpernIterate T alg.u alg.α alg.x₀`. -/
theorem Halpern.x_eq_halpernIterate {T : E → E} (alg : Halpern T) :
    alg.x = halpernIterate T alg.u alg.α alg.x₀ :=
  eq_halpernIterate_of_rec alg.initial_value alg.update

/-- Every iterate of `alg : Halpern T` stays in `D` when `D` is convex, `T(D) ⊆ D`, `alg.u ∈ D`,
`alg.x₀ ∈ D`, and `alg.α n ∈ [0, 1]`. -/
theorem Halpern.mem {D : Set E} (hD : Convex ℝ D) {T : E → E} (hT : Set.MapsTo T D D)
    (alg : Halpern T) (hu : alg.u ∈ D) (hx₀ : alg.x₀ ∈ D)
    (hα : ∀ n, alg.α n ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) : alg.x n ∈ D := by
  rw [alg.x_eq_halpernIterate]
  exact halpernIterate_mem hD hT hu hα hx₀ n

/-- Non-degenerate concrete `Halpern` instance on `[-1, 1] ⊆ ℝ` for `T(x) = -x` with `x₀ = 1`,
`u = -1`, and `α k = 1 / (k + 2)`. -/
noncomputable def halpern_neg_Icc : Halpern (fun x : ℝ ↦ -x) :=
  Halpern.ofHalpernIterate (1 : ℝ) (-1 : ℝ) (fun k ↦ 1 / ((k : ℝ) + 2))

end HalpernModule

section HalpernScalarDecay

variable {E : Type*} [NormedAddCommGroup E]

/-- If the partial sums $\sum_{k=0}^{N-1} \alpha_k$ diverge to $+\infty$, then for any vectors
$x_0, y_0 \in E$, the exponential upper bound
$\|x_0 - y_0\| \exp(-\sum_{k=0}^n \alpha_k)$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_mul_exp_neg_sum_zero {α : ℕ → ℝ}
    (hα_div : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, α k) Filter.atTop Filter.atTop)
    (x₀ y₀ : E) :
    Filter.Tendsto
      (fun n ↦ ‖x₀ - y₀‖ * Real.exp (-∑ k ∈ Finset.range (n + 1), α k))
      Filter.atTop (nhds 0) := by
  have hsum_succ :
      Filter.Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1), α k) Filter.atTop Filter.atTop :=
    hα_div.comp (Filter.tendsto_add_atTop_nat 1)
  have hexp :
      Filter.Tendsto (fun n ↦ Real.exp (-∑ k ∈ Finset.range (n + 1), α k))
        Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp hsum_succ)
  simpa using hexp.const_mul ‖x₀ - y₀‖

end HalpernScalarDecay

section HalpernContraction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma prod_one_sub_le_exp_neg_sum {α : ℕ → ℝ} (hα : ∀ k, α k ≤ 1) (n : ℕ) :
    ∏ k ∈ Finset.range n, (1 - α k) ≤ Real.exp (-∑ k ∈ Finset.range n, α k) := by
  calc ∏ k ∈ Finset.range n, (1 - α k)
      ≤ ∏ k ∈ Finset.range n, Real.exp (-α k) := by
        gcongr with k
        · intro j _
          exact sub_nonneg.mpr (hα j)
        · linarith [Real.add_one_le_exp (-α k)]
    _ = Real.exp (∑ k ∈ Finset.range n, -α k) :=
        (Real.exp_sum (Finset.range n) (fun k ↦ -α k)).symm
    _ = Real.exp (-∑ k ∈ Finset.range n, α k) := by rw [Finset.sum_neg_distrib]

/-- Product contraction estimate between two Halpern trajectories sharing the same anchor $u \in D$
and weight schedule $\alpha_k \in [0, 1]$ for a map $T$ with $T(D) \subseteq D$ that is
`1`-Lipschitz on a convex set $D$:
$\|x_n - y_n\| \le \|x_0 - y_0\| \prod_{k=0}^{n-1} (1 - \alpha_k)$. -/
theorem norm_halpernIterate_sub_le_prod {D : Set E} (hD : Convex ℝ D) {T : E → E}
    (hT_maps : Set.MapsTo T D D) (hT : LipschitzOnWith 1 T D) {u : E} (hu : u ∈ D)
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1) {x₀ y₀ : E} (hx₀ : x₀ ∈ D) (hy₀ : y₀ ∈ D)
    (n : ℕ) :
    ‖halpernIterate T u α x₀ n - halpernIterate T u α y₀ n‖ ≤
      ‖x₀ - y₀‖ * ∏ k ∈ Finset.range n, (1 - α k) := by
  have hT_ne : IsNonexpansiveOn D T := lipschitzOnWith_one_iff_isNonexpansiveOn.mp hT
  induction n with
  | zero => simp
  | succ k ih =>
    have hxk : halpernIterate T u α x₀ k ∈ D := halpernIterate_mem hD hT_maps hu hα hx₀ k
    have hyk : halpernIterate T u α y₀ k ∈ D := halpernIterate_mem hD hT_maps hu hα hy₀ k
    have h1 : 0 ≤ 1 - α k := sub_nonneg.mpr (hα k).2
    rw [halpernIterate_succ_sub_halpernIterate_succ, norm_smul_of_nonneg h1,
      Finset.prod_range_succ, ← mul_assoc]
    calc (1 - α k) * ‖T (halpernIterate T u α x₀ k) - T (halpernIterate T u α y₀ k)‖
        ≤ (1 - α k) * ‖halpernIterate T u α x₀ k - halpernIterate T u α y₀ k‖ :=
          mul_le_mul_of_nonneg_left (hT_ne hxk hyk) h1
      _ ≤ (1 - α k) * (‖x₀ - y₀‖ * ∏ j ∈ Finset.range k, (1 - α j)) :=
          mul_le_mul_of_nonneg_left ih h1
      _ = ‖x₀ - y₀‖ * (∏ j ∈ Finset.range k, (1 - α j)) * (1 - α k) := by ring

/-- Exponential contraction estimate between two Halpern trajectories sharing the same anchor
$u \in D$ and weight schedule $\alpha_k \in [0, 1]$ for a `1`-Lipschitz self-map $T$ of a convex
set $D$: for every $n \in \mathbb{N}$,
$\|x_{n+1} - y_{n+1}\| \le \|x_0 - y_0\| \exp(-\sum_{k=0}^n \alpha_k)$. -/
theorem halpern_norm_diff_bound {D : Set E} (hD : Convex ℝ D) {T : E → E}
    (hT_maps : Set.MapsTo T D D) (hT : LipschitzOnWith 1 T D) {u : E} (hu : u ∈ D)
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1) {x₀ y₀ : E} (hx₀ : x₀ ∈ D) (hy₀ : y₀ ∈ D)
    (n : ℕ) :
    ‖halpernIterate T u α x₀ (n + 1) - halpernIterate T u α y₀ (n + 1)‖ ≤
      ‖x₀ - y₀‖ * Real.exp (-∑ k ∈ Finset.range (n + 1), α k) :=
  (norm_halpernIterate_sub_le_prod hD hT_maps hT hu hα hx₀ hy₀ (n + 1)).trans
    (mul_le_mul_of_nonneg_left (prod_one_sub_le_exp_neg_sum (fun k ↦ (hα k).2) (n + 1))
      (norm_nonneg _))

/-- Norm synchronization of two Halpern trajectories sharing the same anchor $u \in D$ and weight
schedule $\alpha_k \in [0, 1]$ with $\sum_{k=0}^\infty \alpha_k = +\infty$:
$\|x_n - y_n\| \to 0$ as $n \to \infty$. -/
theorem halpern_prod_norm_diff_tendsto_zero {D : Set E} (hD : Convex ℝ D) {T : E → E}
    (hT_maps : Set.MapsTo T D D) (hT : LipschitzOnWith 1 T D) {u : E} (hu : u ∈ D)
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, α k) Filter.atTop Filter.atTop)
    {x₀ y₀ : E} (hx₀ : x₀ ∈ D) (hy₀ : y₀ ∈ D) :
    Filter.Tendsto
      (fun n ↦ ‖halpernIterate T u α x₀ n - halpernIterate T u α y₀ n‖)
      Filter.atTop (nhds 0) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (halpern_norm_diff_bound hD hT_maps hT hu hα hx₀ hy₀)
    (tendsto_mul_exp_neg_sum_zero hα_div x₀ y₀)

/-- Vector synchronization of two Halpern trajectories sharing the same anchor $u \in D$ and weight
schedule $\alpha_k \in [0, 1]$ with $\sum_{k=0}^\infty \alpha_k = +\infty$:
$x_n - y_n \to 0$ in $E$ as $n \to \infty$. -/
theorem tendsto_sub_halpernIterate_zero {D : Set E} (hD : Convex ℝ D) {T : E → E}
    (hT_maps : Set.MapsTo T D D) (hT : LipschitzOnWith 1 T D) {u : E} (hu : u ∈ D)
    {α : ℕ → ℝ} (hα : ∀ k, α k ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : Filter.Tendsto (fun N ↦ ∑ k ∈ Finset.range N, α k) Filter.atTop Filter.atTop)
    {x₀ y₀ : E} (hx₀ : x₀ ∈ D) (hy₀ : y₀ ∈ D) :
    Filter.Tendsto
      (fun n ↦ halpernIterate T u α x₀ n - halpernIterate T u α y₀ n)
      Filter.atTop (nhds 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr
    (halpern_prod_norm_diff_tendsto_zero hD hT_maps hT hu hα hα_div hx₀ hy₀)

end HalpernContraction

end Papers.arxiv_2602_17064
