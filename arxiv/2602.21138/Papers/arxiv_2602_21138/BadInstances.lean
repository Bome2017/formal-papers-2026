module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimon Fountoulakis, David Martínez-Rubio,
   "Complexity of Classical Acceleration for $\ell_1$-Regularized PageRank",
   arXiv:2602.21138 (v2), https://arxiv.org/abs/2602.21138. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2602_21138.Objective
public import Papers.arxiv_2602_21138.WorkBound

/-!
# Bad Margin Instances for $\ell_1$-Regularized PageRank

This module formalizes under standard Lean axioms the global margin `globalMargin` over the
inactive coordinate set `rpprInactive` (using the degree-normalized strict-complementarity KKT
slack `kktSlack` from `WorkBound`) and two explicit graph families demonstrating that the global
margin can be arbitrarily small or vanish (`globalMargin = 0`) at breakpoints of the
regularization path:

1. **Star graph (seed at the center)**: stated for an arbitrary finite vertex type `V` with
   `Fintype.card V = m + 1` (`1 ≤ m`) and center `c : V` (and specialized to `V = Fin (m + 1)`
   with center `0`) on `SimpleGraph.starGraph c` with unit seed `seedVec c`. For
   `ρ ∈ [starBreakpoint α m, 1 / m)`, the unique minimizer has support `{c}` and the global
   margin is `(2 α / (1 + α)) * (ρ - starBreakpoint α m)`, vanishing at
   `ρ = starBreakpoint α m`.
2. **Path graph (seed at an endpoint)**: on `SimpleGraph.pathGraph (m + 1)` (`2 ≤ m`) with
   `0`-indexed vertices `0, 1, ..., m` (seed endpoint `0` and unique neighbor `⟨1, _⟩`) and unit
   seed `seedVec 0`, for `ρ ∈ [pathBreakpoint α, 1)`, the unique minimizer has support `{0}` and
   the global margin equals the slack at vertex `⟨1, _⟩`, `(α (3 + α) / (2 (1 + α))) *
   (ρ - pathBreakpoint α)`, vanishing at `ρ = pathBreakpoint α`.

## Main declarations

- **Global margin**: `globalMargin`, `globalMargin_def`.
- **Star graph breakpoint**: `starBreakpoint`, `starBreakpoint_def`, `starBreakpoint_mem_Ico`,
  `rpprOpt_starGraph`, `rpprOpt_starGraph_center`, `rpprOpt_starGraph_leaf`,
  `rpprOptSupp_starGraph`, `nonempty_rpprInactive_starGraph`, `kktSlack_starGraph_leaf`,
  `globalMargin_starGraph`, `globalMargin_starGraph_breakpoint`, and `Fin (m + 1)` specializations
  (including `kktSlack_starGraph_fin_leaf`).
- **Path graph degree helpers and breakpoint**: `degree_pathGraph_zero`, `degree_pathGraph_one`,
  `degree_pathGraph_pos`, `pathBreakpoint`, `pathBreakpoint_def`, `pathBreakpoint_mem_Ico`,
  `rpprOpt_pathGraph`, `rpprOpt_pathGraph_zero`, `rpprOpt_pathGraph_of_ne_zero`,
  `rpprOptSupp_pathGraph`, `nonempty_rpprInactive_pathGraph`, `kktSlack_pathGraph_second`,
  `globalMargin_pathGraph`, `globalMargin_pathGraph_breakpoint`.

## Source correspondence

Corresponds to `main.tex` (lines 1193–1455):
-  (lines 1193–1211): `globalMargin` (with `kktSlack` from `WorkBound`).
-  (lines 1230–1338): `starBreakpoint`, `rpprOpt_starGraph`,
  `rpprOptSupp_starGraph`, `kktSlack_starGraph_leaf`, `globalMargin_starGraph`,
  `globalMargin_starGraph_breakpoint`.
-  (lines 1347–1455): `pathBreakpoint`, `rpprOpt_pathGraph`,
  `rpprOptSupp_pathGraph`, `kktSlack_pathGraph_second`, `globalMargin_pathGraph`,
  `globalMargin_pathGraph_breakpoint`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Finset Matrix Set

namespace Papers.arxiv_2602_21138

/-! ### 1. Global Margin -/

section Margin

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Global degree-normalized strict-complementarity margin `min_{i ∈ I*} γ_i` over the
nonempty inactive coordinate finset `rpprInactive G α ρ s`. -/
noncomputable def globalMargin (α ρ : ℝ) (s : EuclideanSpace ℝ V)
    (hI : (rpprInactive G α ρ s).Nonempty) : ℝ :=
  (rpprInactive G α ρ s).inf' hI (kktSlack G α ρ s)

/-- Definitional expansion of `globalMargin`. -/
theorem globalMargin_def (α ρ : ℝ) (s : EuclideanSpace ℝ V)
    (hI : (rpprInactive G α ρ s).Nonempty) :
    globalMargin G α ρ s hI = (rpprInactive G α ρ s).inf' hI (kktSlack G α ρ s) := rfl

end Margin

section Helpers

private lemma pagerankMatrix_mulVec_smul_seedVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α r : ℝ) (v i : V) :
    (pagerankMatrix G α *ᵥ (r • seedVec v).ofLp) i = pagerankMatrix G α i v * r := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single v]
  · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, seedVec_apply_self, mul_one]
  · intro j hj
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, seedVec_apply_of_ne hj, mul_zero]

private lemma pagerankGrad_smul_seedVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α r : ℝ) (v i : V) :
    pagerankGrad G α (seedVec v) (r • seedVec v) i =
      pagerankMatrix G α i v * r - pagerankRhs G α (seedVec v) i := by
  rw [pagerankGrad_apply, pagerankMatrix_mulVec_smul_seedVec]

end Helpers

/-! ### 2. Star Graph Breakpoint (Seed at the Center) -/

section StarGraph

/-- Star-graph regularization breakpoint `(1 - α) / (2 m)`. -/
def starBreakpoint (α : ℝ) (m : ℕ) : ℝ :=
  (1 - α) / (2 * (m : ℝ))

/-- Definitional expansion of `starBreakpoint`. -/
theorem starBreakpoint_def (α : ℝ) (m : ℕ) :
    starBreakpoint α m = (1 - α) / (2 * (m : ℝ)) := rfl

/-- For `1 ≤ m` and `0 < α`, the star breakpoint lies in `[starBreakpoint α m, 1 / m)`. -/
theorem starBreakpoint_mem_Ico {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα0 : 0 < α) :
    starBreakpoint α m ∈ Set.Ico (starBreakpoint α m) (1 / (m : ℝ)) := by
  refine ⟨le_rfl, ?_⟩
  rw [starBreakpoint_def]
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rw [div_lt_div_iff₀ (by positivity) hm0]
  nlinarith

private lemma starBreakpoint_nonneg {m : ℕ} {α : ℝ} (hα1 : α ≤ 1) :
    0 ≤ starBreakpoint α m := by
  rw [starBreakpoint_def]
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  exact div_nonneg (sub_nonneg.mpr hα1) (by linarith)

private lemma pagerankGrad_starGraph_center {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1) (c : V) {α : ℝ} (hα0 : 0 < α) (ρ : ℝ) :
    pagerankGrad (SimpleGraph.starGraph c) α (seedVec c)
        (((2 * α * (1 - ρ * (m : ℝ))) / ((1 + α) * Real.sqrt (m : ℝ))) • seedVec c) c =
      -α * ρ * Real.sqrt ((SimpleGraph.starGraph c).degree c) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdeg_c : (SimpleGraph.starGraph c).degree c = m := by
    rw [SimpleGraph.degree_starGraph_center, hcard, Nat.add_sub_cancel]
  have hdeg_pos : 0 < (SimpleGraph.starGraph c).degree c := by omega
  have hsqrt_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm0).ne'
  have hα_ne : 1 + α ≠ 0 := by linarith
  have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm0.le
  rw [pagerankGrad_smul_seedVec, pagerankMatrix_apply_self_of_degree_pos _ α hdeg_pos,
    pagerankRhs_apply, seedVec_apply_self, hdeg_c]
  field_simp
  rw [hsq]
  ring

private lemma pagerankGrad_starGraph_leaf {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1) (c : V) {α : ℝ} (hα0 : 0 < α) (ρ : ℝ)
    {ℓ : V} (hℓ : ℓ ≠ c) :
    pagerankGrad (SimpleGraph.starGraph c) α (seedVec c)
        (((2 * α * (1 - ρ * (m : ℝ))) / ((1 + α) * Real.sqrt (m : ℝ))) • seedVec c) ℓ =
      -(α * (1 - α) * (1 - ρ * (m : ℝ))) / ((1 + α) * (m : ℝ)) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdeg_c : (SimpleGraph.starGraph c).degree c = m := by
    rw [SimpleGraph.degree_starGraph_center, hcard, Nat.add_sub_cancel]
  have hdeg_l : (SimpleGraph.starGraph c).degree ℓ = 1 :=
    SimpleGraph.degree_starGraph_of_ne_center hℓ
  have hadj : (SimpleGraph.starGraph c).Adj ℓ c := SimpleGraph.starGraph_center_adj' hℓ.symm
  have hsqrt_ne : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm0).ne'
  have hα_ne : 1 + α ≠ 0 := by linarith
  have hsq : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm0.le
  rw [pagerankGrad_smul_seedVec, pagerankMatrix_apply_of_adj _ α hadj, pagerankRhs_apply,
    seedVec_apply_of_ne hℓ, hdeg_l, hdeg_c]
  simp only [Nat.cast_one, one_mul, mul_zero, sub_zero]
  field_simp
  rw [hsq]

/-- Explicit formula for the unique minimizer on `SimpleGraph.starGraph c`
(`Fintype.card V = m + 1`, `1 ≤ m`) with unit seed at center `c` for `0 < α ≤ 1` and
`ρ ∈ [starBreakpoint α m, 1 / m)`. -/
theorem rpprOpt_starGraph {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card V = m + 1) (c : V) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ : ρ ∈ Set.Ico (starBreakpoint α m) (1 / (m : ℝ))) :
    rpprOpt (SimpleGraph.starGraph c) α ρ (seedVec c) =
      ((2 * α * (1 - ρ * (m : ℝ))) / ((1 + α) * Real.sqrt (m : ℝ))) • seedVec c := by
  let G := SimpleGraph.starGraph c
  let r : ℝ := (2 * α * (1 - ρ * (m : ℝ))) / ((1 + α) * Real.sqrt (m : ℝ))
  let x : EuclideanSpace ℝ V := r • seedVec c
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
  have h1sub : 0 < 1 - ρ * (m : ℝ) := by
    have hlt : ρ * (m : ℝ) < 1 := (lt_div_iff₀ hm0).mp hρ.2
    linarith
  have hα_add : 0 < 1 + α := by linarith
  have hr_pos : 0 < r := by positivity
  have hρ0 : 0 ≤ ρ := (starBreakpoint_nonneg hα1).trans hρ.1
  have hx_nonneg : ∀ i : V, 0 ≤ x i := by
    intro i
    change (r • seedVec c) i ≥ 0
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = c
    · subst hi; rw [seedVec_apply_self, mul_one]; exact hr_pos.le
    · rw [seedVec_apply_of_ne hi, mul_zero]
  have hx_pos : ∀ i : V, 0 < x i →
      pagerankGrad G α (seedVec c) x i = -α * ρ * Real.sqrt (G.degree i) := by
    intro i hi
    have hic : i = c := by
      by_contra hne
      have hx0 : x i = 0 := by
        change (r • seedVec c) i = 0
        rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, seedVec_apply_of_ne hne, mul_zero]
      linarith
    rw [hic]
    exact pagerankGrad_starGraph_center hm hcard c hα0 ρ
  have hx_zero : ∀ i : V, x i = 0 →
      -α * ρ * Real.sqrt (G.degree i) ≤ pagerankGrad G α (seedVec c) x i ∧
        pagerankGrad G α (seedVec c) x i ≤ 0 := by
    intro i hi
    have hic : i ≠ c := by
      intro heq
      rw [heq] at hi
      have hxc : x c = r := by
        change (r • seedVec c) c = r
        rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, seedVec_apply_self, mul_one]
      linarith
    have hgrad := pagerankGrad_starGraph_leaf hm hcard c hα0 ρ hic
    have hdeg_i : G.degree i = 1 := SimpleGraph.degree_starGraph_of_ne_center hic
    rw [hgrad, hdeg_i, Nat.cast_one, Real.sqrt_one, mul_one]
    refine ⟨?_, ?_⟩
    · have hbp : (1 - α) / (2 * (m : ℝ)) ≤ ρ := by simpa [starBreakpoint_def] using hρ.1
      have hmul : 1 - α ≤ ρ * (2 * (m : ℝ)) := (div_le_iff₀ (by positivity)).mp hbp
      have hdiff : -(α * (1 - α) * (1 - ρ * (m : ℝ))) / ((1 + α) * (m : ℝ)) - (-α * ρ) =
          (α * (2 * (m : ℝ) * ρ - (1 - α))) / ((1 + α) * (m : ℝ)) := by
        field_simp; ring
      have hnonneg : 0 ≤ (α * (2 * (m : ℝ) * ρ - (1 - α))) / ((1 + α) * (m : ℝ)) :=
        div_nonneg (mul_nonneg hα0.le (by linarith)) (by positivity)
      linarith
    · rw [neg_div, neg_nonpos]
      exact div_nonneg (mul_nonneg (mul_nonneg hα0.le (sub_nonneg.mpr hα1)) h1sub.le)
        (by positivity)
  exact (eq_rpprOpt_of_kkt G hα0 hα1 hρ0 hx_nonneg hx_pos hx_zero).symm

/-- Value of the unique star-graph minimizer at the center `c`. -/
theorem rpprOpt_starGraph_center {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card V = m + 1) (c : V) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ : ρ ∈ Set.Ico (starBreakpoint α m) (1 / (m : ℝ))) :
    rpprOpt (SimpleGraph.starGraph c) α ρ (seedVec c) c =
      (2 * α * (1 - ρ * (m : ℝ))) / ((1 + α) * Real.sqrt (m : ℝ)) := by
  rw [rpprOpt_starGraph hm hcard c hα0 hα1 hρ, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    seedVec_apply_self, mul_one]

/-- Vanishing of the unique star-graph minimizer at every leaf `ℓ ≠ c`. -/
theorem rpprOpt_starGraph_leaf {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card V = m + 1) (c : V) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ : ρ ∈ Set.Ico (starBreakpoint α m) (1 / (m : ℝ))) {ℓ : V} (hℓ : ℓ ≠ c) :
    rpprOpt (SimpleGraph.starGraph c) α ρ (seedVec c) ℓ = 0 := by
  rw [rpprOpt_starGraph hm hcard c hα0 hα1 hρ, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    seedVec_apply_of_ne hℓ, mul_zero]

/-- On `SimpleGraph.starGraph c`, the optimal support for `ρ ∈ [starBreakpoint α m, 1 / m)` is the
singleton `{c}`. -/
theorem rpprOptSupp_starGraph {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card V = m + 1) (c : V) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ : ρ ∈ Set.Ico (starBreakpoint α m) (1 / (m : ℝ))) :
    rpprOptSupp (SimpleGraph.starGraph c) α ρ (seedVec c) = {c} := by
  ext i
  rw [mem_rpprOptSupp_iff, Finset.mem_singleton]
  by_cases hi : i = c
  · subst hi
    rw [rpprOpt_starGraph_center hm hcard i hα0 hα1 hρ]
    have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have h1sub : 0 < 1 - ρ * (m : ℝ) := by
      have hlt : ρ * (m : ℝ) < 1 := (lt_div_iff₀ hm0).mp hρ.2
      linarith
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
    have hα_add : 0 < 1 + α := by linarith
    exact iff_of_true (div_pos (by positivity) (by positivity)).ne' rfl
  · rw [rpprOpt_starGraph_leaf hm hcard c hα0 hα1 hρ hi]
    exact iff_of_false (not_not.mpr rfl) hi

/-- Nonemptiness of the inactive coordinate set `rpprInactive` on `SimpleGraph.starGraph c`
(`Fintype.card V = m + 1`, `1 ≤ m`). -/
theorem nonempty_rpprInactive_starGraph {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1) (c : V) {α ρ : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hρ : ρ ∈ Set.Ico (starBreakpoint α m) (1 / (m : ℝ))) :
    (rpprInactive (SimpleGraph.starGraph c) α ρ (seedVec c)).Nonempty := by
  have hnontriv : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨ℓ, hℓ⟩ := exists_ne c
  exact ⟨ℓ, (mem_rpprInactive_iff _ _ _ _ _).mpr
    (rpprOpt_starGraph_leaf hm hcard c hα0 hα1 hρ hℓ)⟩

/-- Exact formula for the degree-normalized KKT slack at any leaf `ℓ ≠ c` on
`SimpleGraph.starGraph c`. -/
theorem kktSlack_starGraph_leaf {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card V = m + 1) (c : V) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ : ρ ∈ Set.Ico (starBreakpoint α m) (1 / (m : ℝ))) {ℓ : V} (hℓ : ℓ ≠ c) :
    kktSlack (SimpleGraph.starGraph c) α ρ (seedVec c) ℓ =
      (2 * α / (1 + α)) * (ρ - starBreakpoint α m) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1sub : 0 < 1 - ρ * (m : ℝ) := by
    have hlt : ρ * (m : ℝ) < 1 := (lt_div_iff₀ hm0).mp hρ.2
    linarith
  have hdeg_l : (SimpleGraph.starGraph c).degree ℓ = 1 :=
    SimpleGraph.degree_starGraph_of_ne_center hℓ
  have hgrad := pagerankGrad_starGraph_leaf hm hcard c hα0 ρ hℓ
  have hgrad_nonpos :
      pagerankGrad (SimpleGraph.starGraph c) α (seedVec c)
        (rpprOpt (SimpleGraph.starGraph c) α ρ (seedVec c)) ℓ ≤ 0 := by
    rw [rpprOpt_starGraph hm hcard c hα0 hα1 hρ, hgrad, neg_div, neg_nonpos]
    exact div_nonneg (mul_nonneg (mul_nonneg hα0.le (sub_nonneg.mpr hα1)) h1sub.le)
      (by positivity)
  rw [kktSlack_def, hdeg_l, Nat.cast_one, Real.sqrt_one, mul_one, div_one,
    abs_of_nonpos hgrad_nonpos, rpprOpt_starGraph hm hcard c hα0 hα1 hρ, hgrad, neg_div, neg_neg,
    starBreakpoint_def]
  have hα_ne : 1 + α ≠ 0 := by linarith
  have hm_ne : (m : ℝ) ≠ 0 := hm0.ne'
  field_simp
  ring

/-- Global margin on `SimpleGraph.starGraph c` for `ρ ∈ [starBreakpoint α m, 1 / m)`. -/
theorem globalMargin_starGraph {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ} (hm : 1 ≤ m)
    (hcard : Fintype.card V = m + 1) (c : V) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ : ρ ∈ Set.Ico (starBreakpoint α m) (1 / (m : ℝ))) :
    globalMargin (SimpleGraph.starGraph c) α ρ (seedVec c)
        (nonempty_rpprInactive_starGraph hm hcard c hα0 hα1 hρ) =
      (2 * α / (1 + α)) * (ρ - starBreakpoint α m) := by
  rw [globalMargin_def]
  refine le_antisymm ?_ ?_
  · obtain ⟨ℓ, hℓ⟩ := nonempty_rpprInactive_starGraph hm hcard c hα0 hα1 hρ
    have hℓ_ne : ℓ ≠ c := by
      intro heq
      subst heq
      have h0 := (mem_rpprInactive_iff _ _ _ _ _).mp hℓ
      rw [rpprOpt_starGraph_center hm hcard ℓ hα0 hα1 hρ] at h0
      have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have h1sub : 0 < 1 - ρ * (m : ℝ) := by
        have hlt : ρ * (m : ℝ) < 1 := (lt_div_iff₀ hm0).mp hρ.2
        linarith
      have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
      have hα_add : 0 < 1 + α := by linarith
      have hpos : 0 < (2 * α * (1 - ρ * (m : ℝ))) / ((1 + α) * Real.sqrt (m : ℝ)) := by
        positivity
      linarith
    exact (Finset.inf'_le (kktSlack (SimpleGraph.starGraph c) α ρ (seedVec c)) hℓ).trans_eq
      (kktSlack_starGraph_leaf hm hcard c hα0 hα1 hρ hℓ_ne)
  · refine Finset.le_inf' _ _ fun i hi ↦ ?_
    have hi_ne : i ≠ c := by
      intro heq
      subst heq
      have h0 := (mem_rpprInactive_iff _ _ _ _ _).mp hi
      rw [rpprOpt_starGraph_center hm hcard i hα0 hα1 hρ] at h0
      have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have h1sub : 0 < 1 - ρ * (m : ℝ) := by
        have hlt : ρ * (m : ℝ) < 1 := (lt_div_iff₀ hm0).mp hρ.2
        linarith
      have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
      have hα_add : 0 < 1 + α := by linarith
      have hpos : 0 < (2 * α * (1 - ρ * (m : ℝ))) / ((1 + α) * Real.sqrt (m : ℝ)) := by
        positivity
      linarith
    exact (kktSlack_starGraph_leaf hm hcard c hα0 hα1 hρ hi_ne).ge

/-- At the breakpoint `ρ = starBreakpoint α m`, the global margin on `SimpleGraph.starGraph c`
vanishes (`globalMargin = 0`). -/
theorem globalMargin_starGraph_breakpoint {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (hm : 1 ≤ m) (hcard : Fintype.card V = m + 1) (c : V) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    globalMargin (SimpleGraph.starGraph c) α (starBreakpoint α m) (seedVec c)
        (nonempty_rpprInactive_starGraph hm hcard c hα0 hα1
          (starBreakpoint_mem_Ico hm hα0)) = 0 := by
  rw [globalMargin_starGraph hm hcard c hα0 hα1 (starBreakpoint_mem_Ico hm hα0),
    sub_self, mul_zero]

/-- Specialization of `rpprOpt_starGraph` to `V = Fin (m + 1)` with center `0`. -/
theorem rpprOpt_starGraph_fin {m : ℕ} (hm : 1 ≤ m) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ : ρ ∈ Set.Ico (starBreakpoint α m) (1 / (m : ℝ))) :
    rpprOpt (SimpleGraph.starGraph (0 : Fin (m + 1))) α ρ (seedVec 0) =
      ((2 * α * (1 - ρ * (m : ℝ))) / ((1 + α) * Real.sqrt (m : ℝ))) • seedVec 0 :=
  rpprOpt_starGraph hm (Fintype.card_fin (m + 1)) 0 hα0 hα1 hρ

/-- Specialization of `rpprOptSupp_starGraph` to `V = Fin (m + 1)` with center `0`. -/
theorem rpprOptSupp_starGraph_fin {m : ℕ} (hm : 1 ≤ m) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ : ρ ∈ Set.Ico (starBreakpoint α m) (1 / (m : ℝ))) :
    rpprOptSupp (SimpleGraph.starGraph (0 : Fin (m + 1))) α ρ (seedVec 0) = {0} :=
  rpprOptSupp_starGraph hm (Fintype.card_fin (m + 1)) 0 hα0 hα1 hρ

/-- Specialization of `nonempty_rpprInactive_starGraph` to `V = Fin (m + 1)` with center `0`. -/
theorem nonempty_rpprInactive_starGraph_fin {m : ℕ} (hm : 1 ≤ m) {α ρ : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hρ : ρ ∈ Set.Ico (starBreakpoint α m) (1 / (m : ℝ))) :
    (rpprInactive (SimpleGraph.starGraph (0 : Fin (m + 1))) α ρ (seedVec 0)).Nonempty :=
  nonempty_rpprInactive_starGraph hm (Fintype.card_fin (m + 1)) 0 hα0 hα1 hρ

/-- Specialization of `kktSlack_starGraph_leaf` to `V = Fin (m + 1)` with center `0`. -/
theorem kktSlack_starGraph_fin_leaf {m : ℕ} (hm : 1 ≤ m) {α ρ : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hρ : ρ ∈ Set.Ico (starBreakpoint α m) (1 / (m : ℝ)))
    {ℓ : Fin (m + 1)} (hℓ : ℓ ≠ 0) :
    kktSlack (SimpleGraph.starGraph (0 : Fin (m + 1))) α ρ (seedVec 0) ℓ =
      (2 * α / (1 + α)) * (ρ - starBreakpoint α m) :=
  kktSlack_starGraph_leaf hm (Fintype.card_fin (m + 1)) 0 hα0 hα1 hρ hℓ

/-- Specialization of `globalMargin_starGraph` to `V = Fin (m + 1)` with center `0`. -/
theorem globalMargin_starGraph_fin {m : ℕ} (hm : 1 ≤ m) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ : ρ ∈ Set.Ico (starBreakpoint α m) (1 / (m : ℝ))) :
    globalMargin (SimpleGraph.starGraph (0 : Fin (m + 1))) α ρ (seedVec 0)
        (nonempty_rpprInactive_starGraph_fin hm hα0 hα1 hρ) =
      (2 * α / (1 + α)) * (ρ - starBreakpoint α m) :=
  globalMargin_starGraph hm (Fintype.card_fin (m + 1)) 0 hα0 hα1 hρ

/-- Specialization of `globalMargin_starGraph_breakpoint` to `V = Fin (m + 1)` with center `0`. -/
theorem globalMargin_starGraph_fin_breakpoint {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    globalMargin (SimpleGraph.starGraph (0 : Fin (m + 1))) α (starBreakpoint α m) (seedVec 0)
        (nonempty_rpprInactive_starGraph_fin hm hα0 hα1
          (starBreakpoint_mem_Ico hm hα0)) = 0 :=
  globalMargin_starGraph_breakpoint hm (Fintype.card_fin (m + 1)) 0 hα0 hα1

end StarGraph

/-! ### 3. Path Graph Breakpoint (Seed at an Endpoint) -/

section PathGraph

/-- On `SimpleGraph.pathGraph (m + 1)` with `1 ≤ m`, endpoint `0` has degree `1`. -/
theorem degree_pathGraph_zero {m : ℕ} (hm : 1 ≤ m) :
    (SimpleGraph.pathGraph (m + 1)).degree 0 = 1 := by
  rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
  refine ⟨⟨1, by omega⟩, SimpleGraph.pathGraph_adj.mpr (Or.inl rfl), fun j hj ↦ ?_⟩
  dsimp only at hj
  rw [SimpleGraph.pathGraph_adj] at hj
  ext
  change j.val = 1
  dsimp only [Fin.val_zero] at hj
  omega

/-- On `SimpleGraph.pathGraph (m + 1)` with `2 ≤ m`, vertex `⟨1, _⟩` has degree `2`. -/
theorem degree_pathGraph_one {m : ℕ} (hm : 2 ≤ m) :
    (SimpleGraph.pathGraph (m + 1)).degree ⟨1, by omega⟩ = 2 := by
  have hnbr :
      (SimpleGraph.pathGraph (m + 1)).neighborFinset ⟨1, by omega⟩ = {0, ⟨2, by omega⟩} := by
    ext j
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
    dsimp only [Fin.val_zero]
    omega
  have hne : (0 : Fin (m + 1)) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_pair hne]

/-- On `SimpleGraph.pathGraph (m + 1)` with `1 ≤ m`, every vertex has positive degree. -/
theorem degree_pathGraph_pos {m : ℕ} (hm : 1 ≤ m) (i : Fin (m + 1)) :
    0 < (SimpleGraph.pathGraph (m + 1)).degree i := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
  by_cases hi : i.val = 0
  · refine ⟨⟨1, by omega⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_⟩
    rw [SimpleGraph.pathGraph_adj]
    dsimp only
    omega
  · refine ⟨⟨i.val - 1, by omega⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_⟩
    rw [SimpleGraph.pathGraph_adj]
    dsimp only
    omega

/-- Path-graph regularization breakpoint `(1 - α) / (3 + α)`. -/
def pathBreakpoint (α : ℝ) : ℝ :=
  (1 - α) / (3 + α)

/-- Definitional expansion of `pathBreakpoint`. -/
theorem pathBreakpoint_def (α : ℝ) :
    pathBreakpoint α = (1 - α) / (3 + α) := rfl

/-- For `0 < α`, the path breakpoint lies in `[pathBreakpoint α, 1)`. -/
theorem pathBreakpoint_mem_Ico {α : ℝ} (hα0 : 0 < α) :
    pathBreakpoint α ∈ Set.Ico (pathBreakpoint α) 1 := by
  refine ⟨le_rfl, ?_⟩
  rw [pathBreakpoint_def, div_lt_one (by linarith)]
  linarith

private lemma pathBreakpoint_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    0 ≤ pathBreakpoint α := by
  rw [pathBreakpoint_def]
  exact div_nonneg (sub_nonneg.mpr hα1) (by linarith)

private lemma pagerankGrad_pathGraph_zero {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα0 : 0 < α) (ρ : ℝ) :
    pagerankGrad (SimpleGraph.pathGraph (m + 1)) α (seedVec 0)
        (((2 * α * (1 - ρ)) / (1 + α)) • seedVec 0) 0 =
      -α * ρ * Real.sqrt ((SimpleGraph.pathGraph (m + 1)).degree 0) := by
  have hdeg0 : (SimpleGraph.pathGraph (m + 1)).degree 0 = 1 := degree_pathGraph_zero (by omega)
  have hdeg_pos : 0 < (SimpleGraph.pathGraph (m + 1)).degree 0 := by omega
  have hα_ne : 1 + α ≠ 0 := by linarith
  rw [pagerankGrad_smul_seedVec, pagerankMatrix_apply_self_of_degree_pos _ α hdeg_pos,
    pagerankRhs_apply, seedVec_apply_self, hdeg0, Nat.cast_one, Real.sqrt_one, inv_one, mul_one,
    mul_one, mul_one]
  field_simp
  ring

private lemma pagerankGrad_pathGraph_one {m : ℕ} (hm : 2 ≤ m) (α ρ : ℝ) :
    pagerankGrad (SimpleGraph.pathGraph (m + 1)) α (seedVec 0)
        (((2 * α * (1 - ρ)) / (1 + α)) • seedVec 0) ⟨1, by omega⟩ =
      -(α * (1 - α) * (1 - ρ)) / ((1 + α) * Real.sqrt 2) := by
  have hdeg0 : (SimpleGraph.pathGraph (m + 1)).degree 0 = 1 := degree_pathGraph_zero (by omega)
  have hdeg1 : (SimpleGraph.pathGraph (m + 1)).degree ⟨1, by omega⟩ = 2 :=
    degree_pathGraph_one hm
  have hadj : (SimpleGraph.pathGraph (m + 1)).Adj ⟨1, by omega⟩ 0 := by
    rw [SimpleGraph.pathGraph_adj]
    right
    rfl
  have hne : (⟨1, by omega⟩ : Fin (m + 1)) ≠ 0 := by simp [Fin.ext_iff]
  rw [pagerankGrad_smul_seedVec, pagerankMatrix_apply_of_adj _ α hadj, pagerankRhs_apply,
    seedVec_apply_of_ne hne, hdeg1, hdeg0]
  simp only [Nat.cast_ofNat, Nat.cast_one, mul_one, mul_zero, sub_zero, div_eq_mul_inv, mul_inv]
  ring

private lemma pagerankGrad_pathGraph_of_ge_two {m : ℕ} (hm : 2 ≤ m) (α ρ : ℝ)
    {i : Fin (m + 1)} (hi0 : i ≠ 0) (hi1 : i ≠ ⟨1, by omega⟩) :
    pagerankGrad (SimpleGraph.pathGraph (m + 1)) α (seedVec 0)
        (((2 * α * (1 - ρ)) / (1 + α)) • seedVec 0) i = 0 := by
  have hnadj : ¬ (SimpleGraph.pathGraph (m + 1)).Adj i 0 := by
    rw [SimpleGraph.pathGraph_adj]
    intro h
    rcases h with h | h
    · dsimp only [Fin.val_zero] at h; omega
    · apply hi1
      ext
      dsimp only [Fin.val_zero] at h
      dsimp only
      omega
  rw [pagerankGrad_smul_seedVec, pagerankMatrix_apply_of_ne_not_adj _ α hi0 hnadj,
    pagerankRhs_apply, seedVec_apply_of_ne hi0]
  simp

/-- Explicit formula for the unique minimizer on `SimpleGraph.pathGraph (m + 1)` (`2 ≤ m`) with
unit seed at endpoint `0` for `0 < α ≤ 1` and `ρ ∈ [pathBreakpoint α, 1)`. -/
theorem rpprOpt_pathGraph {m : ℕ} (hm : 2 ≤ m) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ : ρ ∈ Set.Ico (pathBreakpoint α) 1) :
    rpprOpt (SimpleGraph.pathGraph (m + 1)) α ρ (seedVec 0) =
      ((2 * α * (1 - ρ)) / (1 + α)) • seedVec 0 := by
  let G := SimpleGraph.pathGraph (m + 1)
  let v₁ : Fin (m + 1) := ⟨1, by omega⟩
  let r : ℝ := (2 * α * (1 - ρ)) / (1 + α)
  let x : EuclideanSpace ℝ (Fin (m + 1)) := r • seedVec 0
  have h1sub : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hα_add : 0 < 1 + α := by linarith
  have hr_pos : 0 < r := by positivity
  have hρ0 : 0 ≤ ρ := (pathBreakpoint_nonneg hα0 hα1).trans hρ.1
  have hx_nonneg : ∀ i : Fin (m + 1), 0 ≤ x i := by
    intro i
    change (r • seedVec 0) i ≥ 0
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = 0
    · subst hi; rw [seedVec_apply_self, mul_one]; exact hr_pos.le
    · rw [seedVec_apply_of_ne hi, mul_zero]
  have hx_pos : ∀ i : Fin (m + 1), 0 < x i →
      pagerankGrad G α (seedVec 0) x i = -α * ρ * Real.sqrt (G.degree i) := by
    intro i hi
    have hi0 : i = 0 := by
      by_contra hne
      have hx0 : x i = 0 := by
        change (r • seedVec 0) i = 0
        rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, seedVec_apply_of_ne hne, mul_zero]
      linarith
    subst hi0
    exact pagerankGrad_pathGraph_zero hm hα0 ρ
  have hx_zero : ∀ i : Fin (m + 1), x i = 0 →
      -α * ρ * Real.sqrt (G.degree i) ≤ pagerankGrad G α (seedVec 0) x i ∧
        pagerankGrad G α (seedVec 0) x i ≤ 0 := by
    intro i hi
    have hi0 : i ≠ 0 := by
      intro heq
      rw [heq] at hi
      have hx0 : x 0 = r := by
        change (r • seedVec 0) 0 = r
        rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, seedVec_apply_self, mul_one]
      linarith
    by_cases hi1 : i = v₁
    · subst hi1
      have hgrad := pagerankGrad_pathGraph_one hm α ρ
      have hdeg1 : G.degree v₁ = 2 := degree_pathGraph_one hm
      rw [hgrad, hdeg1, Nat.cast_ofNat]
      refine ⟨?_, ?_⟩
      · have hbp : (1 - α) / (3 + α) ≤ ρ := by simpa [pathBreakpoint_def] using hρ.1
        have hmul : 1 - α ≤ ρ * (3 + α) := (div_le_iff₀ (by linarith)).mp hbp
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hα_ne : 1 + α ≠ 0 := hα_add.ne'
        have hdiff : -(α * (1 - α) * (1 - ρ)) / ((1 + α) * Real.sqrt 2) - (-α * ρ * Real.sqrt 2) =
            (α * ((3 + α) * ρ - (1 - α))) / ((1 + α) * Real.sqrt 2) := by
          field_simp
          rw [hsq2]
          ring
        have hnonneg : 0 ≤ (α * ((3 + α) * ρ - (1 - α))) / ((1 + α) * Real.sqrt 2) :=
          div_nonneg (mul_nonneg hα0.le (by linarith)) (by positivity)
        linarith
      · rw [neg_div, neg_nonpos]
        exact div_nonneg (mul_nonneg (mul_nonneg hα0.le (sub_nonneg.mpr hα1)) h1sub.le)
          (by positivity)
    · rw [pagerankGrad_pathGraph_of_ge_two hm α ρ hi0 hi1]
      have hnonneg : 0 ≤ α * ρ * Real.sqrt (G.degree i) := by positivity
      exact ⟨by linarith, le_rfl⟩
  exact (eq_rpprOpt_of_kkt G hα0 hα1 hρ0 hx_nonneg hx_pos hx_zero).symm

/-- Value of the unique path-graph minimizer at the seed endpoint `0`. -/
theorem rpprOpt_pathGraph_zero {m : ℕ} (hm : 2 ≤ m) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ : ρ ∈ Set.Ico (pathBreakpoint α) 1) :
    rpprOpt (SimpleGraph.pathGraph (m + 1)) α ρ (seedVec 0) 0 =
      (2 * α * (1 - ρ)) / (1 + α) := by
  rw [rpprOpt_pathGraph hm hα0 hα1 hρ, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    seedVec_apply_self, mul_one]

/-- Vanishing of the unique path-graph minimizer at every coordinate `i ≠ 0`. -/
theorem rpprOpt_pathGraph_of_ne_zero {m : ℕ} (hm : 2 ≤ m) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ : ρ ∈ Set.Ico (pathBreakpoint α) 1) {i : Fin (m + 1)} (hi : i ≠ 0) :
    rpprOpt (SimpleGraph.pathGraph (m + 1)) α ρ (seedVec 0) i = 0 := by
  rw [rpprOpt_pathGraph hm hα0 hα1 hρ, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    seedVec_apply_of_ne hi, mul_zero]

/-- On `SimpleGraph.pathGraph (m + 1)` (`2 ≤ m`), the optimal support for
`ρ ∈ [pathBreakpoint α, 1)` is the singleton `{0}`. -/
theorem rpprOptSupp_pathGraph {m : ℕ} (hm : 2 ≤ m) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ : ρ ∈ Set.Ico (pathBreakpoint α) 1) :
    rpprOptSupp (SimpleGraph.pathGraph (m + 1)) α ρ (seedVec 0) = {0} := by
  ext i
  rw [mem_rpprOptSupp_iff, Finset.mem_singleton]
  by_cases hi : i = 0
  · subst hi
    rw [rpprOpt_pathGraph_zero hm hα0 hα1 hρ]
    have h1sub : 0 < 1 - ρ := sub_pos.mpr hρ.2
    have hα_add : 0 < 1 + α := by linarith
    exact iff_of_true (div_pos (by positivity) (by positivity)).ne' rfl
  · rw [rpprOpt_pathGraph_of_ne_zero hm hα0 hα1 hρ hi]
    exact iff_of_false (not_not.mpr rfl) hi

/-- Nonemptiness of the inactive coordinate set `rpprInactive` on `SimpleGraph.pathGraph (m + 1)`
(`2 ≤ m`), witnessed by vertex `⟨1, _⟩`. -/
theorem nonempty_rpprInactive_pathGraph {m : ℕ} (hm : 2 ≤ m) {α ρ : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hρ : ρ ∈ Set.Ico (pathBreakpoint α) 1) :
    (rpprInactive (SimpleGraph.pathGraph (m + 1)) α ρ (seedVec 0)).Nonempty :=
  ⟨⟨1, by omega⟩, (mem_rpprInactive_iff _ _ _ _ _).mpr
    (rpprOpt_pathGraph_of_ne_zero hm hα0 hα1 hρ (by simp [Fin.ext_iff]))⟩

/-- Exact formula for the degree-normalized KKT slack at vertex `⟨1, _⟩` on
`SimpleGraph.pathGraph (m + 1)` (`2 ≤ m`). -/
theorem kktSlack_pathGraph_second {m : ℕ} (hm : 2 ≤ m) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ : ρ ∈ Set.Ico (pathBreakpoint α) 1) :
    kktSlack (SimpleGraph.pathGraph (m + 1)) α ρ (seedVec 0) ⟨1, by omega⟩ =
      (α * (3 + α) / (2 * (1 + α))) * (ρ - pathBreakpoint α) := by
  have h1sub : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hdeg1 : (SimpleGraph.pathGraph (m + 1)).degree ⟨1, by omega⟩ = 2 :=
    degree_pathGraph_one hm
  have hgrad := pagerankGrad_pathGraph_one hm α ρ
  have hgrad_nonpos :
      pagerankGrad (SimpleGraph.pathGraph (m + 1)) α (seedVec 0)
        (rpprOpt (SimpleGraph.pathGraph (m + 1)) α ρ (seedVec 0)) ⟨1, by omega⟩ ≤ 0 := by
    rw [rpprOpt_pathGraph hm hα0 hα1 hρ, hgrad, neg_div, neg_nonpos]
    exact div_nonneg (mul_nonneg (mul_nonneg hα0.le (sub_nonneg.mpr hα1)) h1sub.le)
      (by positivity)
  rw [kktSlack_def, hdeg1, Nat.cast_ofNat, abs_of_nonpos hgrad_nonpos,
    rpprOpt_pathGraph hm hα0 hα1 hρ, hgrad, neg_div, neg_neg, pathBreakpoint_def]
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hα_ne : 1 + α ≠ 0 := by linarith
  have hα3_ne : 3 + α ≠ 0 := by linarith
  field_simp
  rw [show (Real.sqrt 2) ^ 2 = 2 from Real.sq_sqrt (by norm_num)]
  ring

/-- Global margin on `SimpleGraph.pathGraph (m + 1)` (`2 ≤ m`) for `ρ ∈ [pathBreakpoint α, 1)`. -/
theorem globalMargin_pathGraph {m : ℕ} (hm : 2 ≤ m) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ : ρ ∈ Set.Ico (pathBreakpoint α) 1) :
    globalMargin (SimpleGraph.pathGraph (m + 1)) α ρ (seedVec 0)
        (nonempty_rpprInactive_pathGraph hm hα0 hα1 hρ) =
      (α * (3 + α) / (2 * (1 + α))) * (ρ - pathBreakpoint α) := by
  rw [globalMargin_def]
  refine le_antisymm ?_ ?_
  · have hv1 : (⟨1, by omega⟩ : Fin (m + 1)) ∈
        rpprInactive (SimpleGraph.pathGraph (m + 1)) α ρ (seedVec 0) :=
      (mem_rpprInactive_iff _ _ _ _ _).mpr
        (rpprOpt_pathGraph_of_ne_zero hm hα0 hα1 hρ (by simp [Fin.ext_iff]))
    exact (Finset.inf'_le (kktSlack (SimpleGraph.pathGraph (m + 1)) α ρ (seedVec 0))
      hv1).trans_eq (kktSlack_pathGraph_second hm hα0 hα1 hρ)
  · refine Finset.le_inf' _ _ fun i hi ↦ ?_
    have hi0 : i ≠ 0 := by
      intro heq
      subst heq
      have h0 := (mem_rpprInactive_iff _ _ _ _ _).mp hi
      rw [rpprOpt_pathGraph_zero hm hα0 hα1 hρ] at h0
      have h1sub : 0 < 1 - ρ := sub_pos.mpr hρ.2
      have hα_add : 0 < 1 + α := by linarith
      have hpos : 0 < (2 * α * (1 - ρ)) / (1 + α) := by positivity
      linarith
    by_cases hi1 : i = ⟨1, by omega⟩
    · subst hi1
      exact (kktSlack_pathGraph_second hm hα0 hα1 hρ).ge
    · have hdeg_pos : 0 < (SimpleGraph.pathGraph (m + 1)).degree i :=
        degree_pathGraph_pos (by omega) i
      have hsqrt_ne : Real.sqrt ((SimpleGraph.pathGraph (m + 1)).degree i) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hdeg_pos)).ne'
      have hgrad0 :
          pagerankGrad (SimpleGraph.pathGraph (m + 1)) α (seedVec 0)
            (rpprOpt (SimpleGraph.pathGraph (m + 1)) α ρ (seedVec 0)) i = 0 := by
        rw [rpprOpt_pathGraph hm hα0 hα1 hρ]
        exact pagerankGrad_pathGraph_of_ge_two hm α ρ hi0 hi1
      have hslack_i :
          kktSlack (SimpleGraph.pathGraph (m + 1)) α ρ (seedVec 0) i = α * ρ := by
        rw [kktSlack_def, hgrad0, abs_zero, sub_zero, mul_div_cancel_right₀ _ hsqrt_ne]
      rw [hslack_i, pathBreakpoint_def]
      have h1sub : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ.2.le
      have hdiff : α * ρ - (α * (3 + α) / (2 * (1 + α))) * (ρ - (1 - α) / (3 + α)) =
          (α * (1 - α) * (1 - ρ)) / (2 * (1 + α)) := by
        have hα_ne : 1 + α ≠ 0 := by linarith
        have hα3_ne : 3 + α ≠ 0 := by linarith
        field_simp
        ring
      have hnonneg : 0 ≤ (α * (1 - α) * (1 - ρ)) / (2 * (1 + α)) :=
        div_nonneg (mul_nonneg (mul_nonneg hα0.le (sub_nonneg.mpr hα1)) h1sub) (by linarith)
      linarith

/-- At the breakpoint `ρ = pathBreakpoint α`, the global margin on
`SimpleGraph.pathGraph (m + 1)` (`2 ≤ m`) vanishes (`globalMargin = 0`). -/
theorem globalMargin_pathGraph_breakpoint {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    globalMargin (SimpleGraph.pathGraph (m + 1)) α (pathBreakpoint α) (seedVec 0)
        (nonempty_rpprInactive_pathGraph hm hα0 hα1
          (pathBreakpoint_mem_Ico hα0)) = 0 := by
  rw [globalMargin_pathGraph hm hα0 hα1 (pathBreakpoint_mem_Ico hα0), sub_self, mul_zero]

end PathGraph

end Papers.arxiv_2602_21138

end
