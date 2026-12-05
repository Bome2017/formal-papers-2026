module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Woukeng, "Graph Multivector
   Persistence: A Unified Framework for Dynamic Systems", arXiv:2603.00677,
   https://arxiv.org/abs/2603.00677v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_00677.BottleneckMetric

/-!
# Order-Convex Interval and Ray Sandwich Bounds

This module formalizes the order-convex interval and semi-infinite ray $\varepsilon$-sandwich
theorems on $\mathbb{R}$ and their consequences for diagonal-padded planar $L^\infty$ bottleneck
stability of birth-death persistence diagrams:

1. The threshold-set persistence point `Papers.arxiv_2603_00677.intervalPoint` sending an active
   threshold set $S \subseteq \mathbb{R}$ to $(\sup S, \inf S)$ when nonempty and to the
   diagonal default $(d_0, d_0)$ otherwise, together with its diagonal-distance formulas.
2. The symmetric order-convex interval $\varepsilon$-sandwich dichotomy
   `Papers.arxiv_2603_00677.intervalPoint_dist_or_diag_of_sandwich`, showing that either both
   `intervalPoint` diagrams lie within $\varepsilon$ of `Set.diagonal ℝ` or both parameter sets
   are nonempty and their `intervalPoint` images are within planar $L^\infty$ distance
   $\varepsilon$.
3. Family-level and label-preserving fibered bottleneck stability bounds
   `Papers.arxiv_2603_00677.diagBottleneckDist_intervalPoint_le_of_sandwich` and
   `Papers.arxiv_2603_00677.diagBottleneckDist_intervalPoint_fiber_le_of_sandwich`, along with
   the semi-infinite ray endpoint stability bounds
   `Papers.arxiv_2603_00677.rayUp_sInf_dist_le_of_sandwich` and
   `Papers.arxiv_2603_00677.rayDown_sSup_dist_le_of_sandwich`.
4. A concrete non-vacuous half-open interval witness
   `Papers.arxiv_2603_00677.intervalPoint_sandwich_witness_Ioc` strictly realizing the
   matched-bar branch.

## Main declarations

- `Papers.arxiv_2603_00677.intervalPoint`,
  `Papers.arxiv_2603_00677.intervalPoint_def`,
  `Papers.arxiv_2603_00677.intervalPoint_of_nonempty`,
  `Papers.arxiv_2603_00677.intervalPoint_empty`,
  `Papers.arxiv_2603_00677.intervalPoint_of_not_nonempty`: birth-death threshold-set point
  $(\sup S, \inf S)$ with diagonal fallback $(d_0, d_0)$ and evaluation API.
- `Papers.arxiv_2603_00677.dist_intervalPoint_diagonalProj_of_not_nonempty`,
  `Papers.arxiv_2603_00677.dist_intervalPoint_diagonalProj_of_nonempty`: planar $L^\infty$
  distance from `intervalPoint d₀ S` to `Set.diagonal ℝ`.
- `Papers.arxiv_2603_00677.intervalPoint_dist_or_diag_of_sandwich`: order-convex interval
  $\varepsilon$-sandwich dichotomy on $\mathbb{R}$.
- `Papers.arxiv_2603_00677.diagBottleneckDist_intervalPoint_le_of_sandwich`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_intervalPoint_fiber_le_of_sandwich`: unlabelled
  and label-preserving fibered bottleneck bounds for $\varepsilon$-sandwiched `intervalPoint`
  diagrams.
- `Papers.arxiv_2603_00677.rayUp_sInf_dist_le_of_sandwich`,
  `Papers.arxiv_2603_00677.rayDown_sSup_dist_le_of_sandwich`: upward-infinite and
  downward-infinite ray $\varepsilon$-sandwich endpoint bounds.
- `Papers.arxiv_2603_00677.intervalPoint_sandwich_witness_Ioc`: concrete half-open interval
  witness selecting the matched-bar branch.

## Source correspondence

- Source file: `main.tex` (`arXiv:2603.00677v1`).
- `\label{sec:stability-morse}`,
  `\label{cor:conley_stability}` (interval birth-death stability bounds, lines 2174--2298):
  `Papers.arxiv_2603_00677.intervalPoint`,
  `Papers.arxiv_2603_00677.intervalPoint_dist_or_diag_of_sandwich`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_intervalPoint_le_of_sandwich`,
  `Papers.arxiv_2603_00677.diagBottleneckDist_intervalPoint_fiber_le_of_sandwich`,
  `Papers.arxiv_2603_00677.rayUp_sInf_dist_le_of_sandwich`,
  `Papers.arxiv_2603_00677.rayDown_sSup_dist_le_of_sandwich`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_00677

open AlgebraicTopology

/-! ### Order-convex interval and ray $\varepsilon$-sandwich theorems on $\mathbb{R}$ -/

section ConvexIntervalSandwich

/-- Persistence birth-death point $(\sup S, \inf S) \in \mathbb{R} \times \mathbb{R}$ associated
to an active threshold set $S \subseteq \mathbb{R}$ under descending threshold filtration,
defaulting to the diagonal point $(d_0, d_0)$ when $S$ is empty. -/
noncomputable def intervalPoint (d₀ : ℝ) (S : Set ℝ) : ℝ × ℝ := by
  classical
  exact if S.Nonempty then (sSup S, sInf S) else (d₀, d₀)

/-- Definitional unfolding of `intervalPoint`. -/
lemma intervalPoint_def (d₀ : ℝ) (S : Set ℝ) [Decidable S.Nonempty] :
    intervalPoint d₀ S = if S.Nonempty then (sSup S, sInf S) else (d₀, d₀) :=
  congrArg (fun inst : Decidable S.Nonempty ↦ @ite _ S.Nonempty inst (sSup S, sInf S) (d₀, d₀))
    (Subsingleton.elim _ _)

/-- Evaluation of `intervalPoint` on a nonempty threshold set $S \subseteq \mathbb{R}$. -/
@[simp, grind =]
lemma intervalPoint_of_nonempty {d₀ : ℝ} {S : Set ℝ} (h : S.Nonempty) :
    intervalPoint d₀ S = (sSup S, sInf S) := by
  classical
  rw [intervalPoint_def, ite_eq_left h]

/-- Evaluation of `intervalPoint` on the empty threshold set $\emptyset$. -/
@[simp, grind =]
lemma intervalPoint_empty (d₀ : ℝ) : intervalPoint d₀ ∅ = (d₀, d₀) := by
  classical
  simp [intervalPoint_def]

/-- Evaluation of `intervalPoint` on a threshold set $S \subseteq \mathbb{R}$ that is not
nonempty. -/
lemma intervalPoint_of_not_nonempty {d₀ : ℝ} {S : Set ℝ} (h : ¬ S.Nonempty) :
    intervalPoint d₀ S = (d₀, d₀) := by
  classical
  rw [intervalPoint_def, ite_eq_right h]

/-- When $S \subseteq \mathbb{R}$ is not nonempty, the planar $L^\infty$ distance from
`intervalPoint d₀ S` to `Set.diagonal ℝ` vanishes. -/
lemma dist_intervalPoint_diagonalProj_of_not_nonempty {d₀ : ℝ} {S : Set ℝ} (h : ¬ S.Nonempty) :
    dist (intervalPoint d₀ S) (diagonalProj (intervalPoint d₀ S)) = 0 := by
  rw [intervalPoint_of_not_nonempty h, diagonalProj_eq_self_of_mem_diagonal rfl, dist_self]

/-- On a nonempty bounded subset $S \subseteq \mathbb{R}$, the planar $L^\infty$ distance from
`intervalPoint d₀ S` to `Set.diagonal ℝ` equals $(\sup S - \inf S) / 2$. -/
lemma dist_intervalPoint_diagonalProj_of_nonempty {d₀ : ℝ} {S : Set ℝ}
    (hne : S.Nonempty) (hbL : BddBelow S) (hbU : BddAbove S) :
    dist (intervalPoint d₀ S) (diagonalProj (intervalPoint d₀ S)) = (sSup S - sInf S) / 2 := by
  obtain ⟨x, hx⟩ := hne
  have hle : sInf S ≤ sSup S := (csInf_le hbL hx).trans (le_csSup hbU hx)
  rw [intervalPoint_of_nonempty ⟨x, hx⟩, dist_diagonalProj, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hle)]

private lemma mem_of_ordConnected_of_sInf_lt_of_lt_sSup {S : Set ℝ} {ε μ : ℝ}
    (hne : S.Nonempty) (hconv : S.OrdConnected) (hbL : BddBelow S) (hbU : BddAbove S)
    (hε : 0 ≤ ε) (hL : sInf S < μ - ε) (hU : μ + ε < sSup S) :
    μ - ε ∈ S ∧ μ + ε ∈ S := by
  obtain ⟨x, hxS, hx⟩ := (csInf_lt_iff hbL hne).mp hL
  obtain ⟨y, hyS, hy⟩ := (lt_csSup_iff hbU hne).mp hU
  exact ⟨hconv.out hxS hyS ⟨hx.le, by linarith⟩, hconv.out hxS hyS ⟨by linarith, hy.le⟩⟩

private lemma nonempty_and_endpoint_bounds_of_two_mul_lt {S₁ S₂ : Set ℝ} {ε : ℝ}
    (hne₁ : S₁.Nonempty) (hconv₁ : S₁.OrdConnected) (hbL₁ : BddBelow S₁) (hbU₁ : BddAbove S₁)
    (hbdd₂ : S₂.Nonempty → BddBelow S₂ ∧ BddAbove S₂) (hε : 0 ≤ ε)
    (h₁₂ : ∀ μ : ℝ, μ - ε ∈ S₁ → μ + ε ∈ S₁ → μ ∈ S₂)
    (hspan : 2 * ε < sSup S₁ - sInf S₁) :
    S₂.Nonempty ∧ sInf S₂ ≤ sInf S₁ + ε ∧ sSup S₁ - ε ≤ sSup S₂ := by
  set mid : ℝ := (sInf S₁ + sSup S₁) / 2 with hmid
  have hmid_mem : mid ∈ S₂ := by
    have hm := mem_of_ordConnected_of_sInf_lt_of_lt_sSup hne₁ hconv₁ hbL₁ hbU₁ hε
      (by linarith [hmid] : sInf S₁ < mid - ε) (by linarith [hmid] : mid + ε < sSup S₁)
    exact h₁₂ mid hm.1 hm.2
  have hne₂ : S₂.Nonempty := ⟨mid, hmid_mem⟩
  obtain ⟨hbL₂, hbU₂⟩ := hbdd₂ hne₂
  refine ⟨hne₂, ?_, ?_⟩
  · by_contra! hgt
    set μ : ℝ := min ((sInf S₁ + ε + sInf S₂) / 2) mid with hμ
    have hL' : sInf S₁ + ε < μ :=
      lt_min (by linarith) (by linarith [hmid])
    have hμ_mid : μ ≤ mid := min_le_right _ _
    have hm := mem_of_ordConnected_of_sInf_lt_of_lt_sSup hne₁ hconv₁ hbL₁ hbU₁ hε
      (by linarith [hL']) (by linarith [hmid, hμ_mid])
    have hle : sInf S₂ ≤ μ := csInf_le hbL₂ (h₁₂ μ hm.1 hm.2)
    have hμ_le : μ ≤ (sInf S₁ + ε + sInf S₂) / 2 := min_le_left _ _
    linarith
  · by_contra! hlt
    set μ : ℝ := max ((sSup S₂ + (sSup S₁ - ε)) / 2) mid with hμ
    have hmid_μ : mid ≤ μ := le_max_right _ _
    have hU' : μ < sSup S₁ - ε :=
      max_lt (by linarith) (by linarith [hmid])
    have hm := mem_of_ordConnected_of_sInf_lt_of_lt_sSup hne₁ hconv₁ hbL₁ hbU₁ hε
      (by linarith [hmid, hmid_μ]) (by linarith [hU'])
    have hle : μ ≤ sSup S₂ := le_csSup hbU₂ (h₁₂ μ hm.1 hm.2)
    have hle_μ : (sSup S₂ + (sSup S₁ - ε)) / 2 ≤ μ := le_max_left _ _
    linarith

private lemma nonempty_and_dist_intervalPoint_le_of_not_diag {d₀ ε : ℝ} {S₁ S₂ : Set ℝ}
    (hconv₁ : S₁.OrdConnected) (hconv₂ : S₂.OrdConnected)
    (hbdd₁ : S₁.Nonempty → BddBelow S₁ ∧ BddAbove S₁)
    (hbdd₂ : S₂.Nonempty → BddBelow S₂ ∧ BddAbove S₂)
    (hε : 0 ≤ ε)
    (h₁₂ : ∀ μ : ℝ, μ - ε ∈ S₁ → μ + ε ∈ S₁ → μ ∈ S₂)
    (h₂₁ : ∀ μ : ℝ, μ - ε ∈ S₂ → μ + ε ∈ S₂ → μ ∈ S₁)
    (hnot₁ : ¬ dist (intervalPoint d₀ S₁) (diagonalProj (intervalPoint d₀ S₁)) ≤ ε) :
    S₁.Nonempty ∧ S₂.Nonempty ∧ dist (intervalPoint d₀ S₁) (intervalPoint d₀ S₂) ≤ ε := by
  have hne₁ : S₁.Nonempty := by
    by_contra hemp
    exact hnot₁ ((dist_intervalPoint_diagonalProj_of_not_nonempty hemp).trans_le hε)
  obtain ⟨hbL₁, hbU₁⟩ := hbdd₁ hne₁
  rw [dist_intervalPoint_diagonalProj_of_nonempty hne₁ hbL₁ hbU₁] at hnot₁
  have hspan₁ : 2 * ε < sSup S₁ - sInf S₁ := by linarith
  obtain ⟨hne₂, hinf₁₂, hsup₁₂⟩ :=
    nonempty_and_endpoint_bounds_of_two_mul_lt hne₁ hconv₁ hbL₁ hbU₁ hbdd₂ hε h₁₂ hspan₁
  obtain ⟨hbL₂, hbU₂⟩ := hbdd₂ hne₂
  refine ⟨hne₁, hne₂, ?_⟩
  rw [intervalPoint_of_nonempty hne₁, intervalPoint_of_nonempty hne₂, Prod.dist_eq,
    Real.dist_eq, Real.dist_eq, max_le_iff, abs_sub_le_iff, abs_sub_le_iff]
  by_cases hspan₂ : 2 * ε < sSup S₂ - sInf S₂
  · obtain ⟨-, hinf₂₁, hsup₂₁⟩ :=
      nonempty_and_endpoint_bounds_of_two_mul_lt hne₂ hconv₂ hbL₂ hbU₂ hbdd₁ hε h₂₁ hspan₂
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · push Not at hspan₂
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Order-convex interval $\varepsilon$-sandwich theorem on $\mathbb{R}$: if $S_1, S_2 \subseteq
\mathbb{R}$ are order-connected, bounded whenever nonempty, and satisfy the symmetric
$\varepsilon$-sandwich property ($\mu \pm \varepsilon \in S_1 \Rightarrow \mu \in S_2$ and
$\mu \pm \varepsilon \in S_2 \Rightarrow \mu \in S_1$) with $\varepsilon \ge 0$, then either
both `intervalPoint d₀ S₁` and `intervalPoint d₀ S₂` lie within planar $L^\infty$ distance
$\varepsilon$ of `Set.diagonal ℝ`, or both $S_1$ and $S_2$ are nonempty and
`dist (intervalPoint d₀ S₁) (intervalPoint d₀ S₂) ≤ ε`. -/
theorem intervalPoint_dist_or_diag_of_sandwich {d₀ ε : ℝ} {S₁ S₂ : Set ℝ}
    (hconv₁ : S₁.OrdConnected) (hconv₂ : S₂.OrdConnected)
    (hbdd₁ : S₁.Nonempty → BddBelow S₁ ∧ BddAbove S₁)
    (hbdd₂ : S₂.Nonempty → BddBelow S₂ ∧ BddAbove S₂)
    (hε : 0 ≤ ε)
    (h₁₂ : ∀ μ : ℝ, μ - ε ∈ S₁ → μ + ε ∈ S₁ → μ ∈ S₂)
    (h₂₁ : ∀ μ : ℝ, μ - ε ∈ S₂ → μ + ε ∈ S₂ → μ ∈ S₁) :
    (dist (intervalPoint d₀ S₁) (diagonalProj (intervalPoint d₀ S₁)) ≤ ε ∧
      dist (intervalPoint d₀ S₂) (diagonalProj (intervalPoint d₀ S₂)) ≤ ε) ∨
      (S₁.Nonempty ∧ S₂.Nonempty ∧ dist (intervalPoint d₀ S₁) (intervalPoint d₀ S₂) ≤ ε) := by
  by_cases hd₁ : dist (intervalPoint d₀ S₁) (diagonalProj (intervalPoint d₀ S₁)) ≤ ε
  · by_cases hd₂ : dist (intervalPoint d₀ S₂) (diagonalProj (intervalPoint d₀ S₂)) ≤ ε
    · exact Or.inl ⟨hd₁, hd₂⟩
    · obtain ⟨hne₂, hne₁, hdist⟩ :=
        nonempty_and_dist_intervalPoint_le_of_not_diag hconv₂ hconv₁ hbdd₂ hbdd₁ hε h₂₁ h₁₂ hd₂
      exact Or.inr ⟨hne₁, hne₂, dist_comm (intervalPoint d₀ S₁) (intervalPoint d₀ S₂) ▸ hdist⟩
  · exact Or.inr
      (nonempty_and_dist_intervalPoint_le_of_not_diag hconv₁ hconv₂ hbdd₁ hbdd₂ hε h₁₂ h₂₁ hd₁)

/-- Family-level bottleneck stability bound for `intervalPoint` diagrams generated by
$\varepsilon$-sandwiched order-connected parameter sets. -/
theorem diagBottleneckDist_intervalPoint_le_of_sandwich {ι : Type*} [Fintype ι]
    {d₀ ε : ℝ} {S₁ S₂ : ι → Set ℝ}
    (hconv₁ : ∀ i, (S₁ i).OrdConnected) (hconv₂ : ∀ i, (S₂ i).OrdConnected)
    (hbdd₁ : ∀ i, (S₁ i).Nonempty → BddBelow (S₁ i) ∧ BddAbove (S₁ i))
    (hbdd₂ : ∀ i, (S₂ i).Nonempty → BddBelow (S₂ i) ∧ BddAbove (S₂ i))
    (hε : 0 ≤ ε)
    (h₁₂ : ∀ i (μ : ℝ), μ - ε ∈ S₁ i → μ + ε ∈ S₁ i → μ ∈ S₂ i)
    (h₂₁ : ∀ i (μ : ℝ), μ - ε ∈ S₂ i → μ + ε ∈ S₂ i → μ ∈ S₁ i) :
    diagBottleneckDist (fun i ↦ intervalPoint d₀ (S₁ i))
      (fun i ↦ intervalPoint d₀ (S₂ i)) ≤ ε :=
  diagBottleneckDist_le_of_self_or_diag hε fun i ↦
    (intervalPoint_dist_or_diag_of_sandwich (hconv₁ i) (hconv₂ i) (hbdd₁ i) (hbdd₂ i) hε
      (h₁₂ i) (h₂₁ i)).symm.imp (fun h ↦ h.2.2) id

/-- Fibered label-preserving bottleneck stability bound for `intervalPoint` diagrams generated by
$\varepsilon$-sandwiched order-connected parameter sets whose labels agree whenever both active
sets are nonempty and $\varepsilon$-close. -/
theorem diagBottleneckDist_intervalPoint_fiber_le_of_sandwich {ι α : Type*}
    {d₀ ε : ℝ} {S₁ S₂ : ι → Set ℝ} {L₁ L₂ : ι → α}
    (hconv₁ : ∀ i, (S₁ i).OrdConnected) (hconv₂ : ∀ i, (S₂ i).OrdConnected)
    (hbdd₁ : ∀ i, (S₁ i).Nonempty → BddBelow (S₁ i) ∧ BddAbove (S₁ i))
    (hbdd₂ : ∀ i, (S₂ i).Nonempty → BddBelow (S₂ i) ∧ BddAbove (S₂ i))
    (hε : 0 ≤ ε)
    (h₁₂ : ∀ i (μ : ℝ), μ - ε ∈ S₁ i → μ + ε ∈ S₁ i → μ ∈ S₂ i)
    (h₂₁ : ∀ i (μ : ℝ), μ - ε ∈ S₂ i → μ + ε ∈ S₂ i → μ ∈ S₁ i)
    (hlabel : ∀ i, (S₁ i).Nonempty → (S₂ i).Nonempty →
      dist (intervalPoint d₀ (S₁ i)) (intervalPoint d₀ (S₂ i)) ≤ ε → L₁ i = L₂ i)
    (a : α) [Fintype {i : ι // L₁ i = a}] [Fintype {i : ι // L₂ i = a}] :
    diagBottleneckDist (fun x : {i : ι // L₁ i = a} ↦ intervalPoint d₀ (S₁ x.1))
      (fun y : {i : ι // L₂ i = a} ↦ intervalPoint d₀ (S₂ y.1)) ≤ ε :=
  diagBottleneckDist_fiber_le_of_diag_or_self hε
    (fun i ↦ (intervalPoint_dist_or_diag_of_sandwich (hconv₁ i) (hconv₂ i) (hbdd₁ i) (hbdd₂ i)
      hε (h₁₂ i) (h₂₁ i)).imp id fun ⟨hn₁, hn₂, hd⟩ ↦ ⟨hd, hlabel i hn₁ hn₂ hd⟩) a

private lemma rayUp_sInf_le_add_of_sandwich {S₁ S₂ : Set ℝ} {ε : ℝ}
    (hne₁ : S₁.Nonempty) (hconv₁ : S₁.OrdConnected)
    (hbdd₁ : BddBelow S₁) (hbdd₂ : BddBelow S₂)
    (hunb₁ : ¬ BddAbove S₁) (hε : 0 ≤ ε)
    (h₁₂ : ∀ μ : ℝ, μ - ε ∈ S₁ → μ + ε ∈ S₁ → μ ∈ S₂) :
    sInf S₂ ≤ sInf S₁ + ε := by
  by_contra! hgt
  set μ : ℝ := (sInf S₁ + ε + sInf S₂) / 2 with hμ
  obtain ⟨x, hxS, hx⟩ := (csInf_lt_iff hbdd₁ hne₁).mp (by linarith [hμ] : sInf S₁ < μ - ε)
  obtain ⟨y, hyS, hy⟩ := not_bddAbove_iff.mp hunb₁ (μ + ε)
  have hmem : μ ∈ S₂ :=
    h₁₂ μ (hconv₁.out hxS hyS ⟨hx.le, by linarith⟩) (hconv₁.out hxS hyS ⟨by linarith, hy.le⟩)
  linarith [csInf_le hbdd₂ hmem, hμ]

/-- Upward-infinite ray $\varepsilon$-sandwich theorem on $\mathbb{R}$: for nonempty
order-connected subsets $S_1, S_2 \subseteq \mathbb{R}$ that are bounded below, unbounded above,
and satisfy the symmetric $\varepsilon$-sandwich property with $\varepsilon \ge 0$, their lower
endpoints satisfy $|\inf S_1 - \inf S_2| \le \varepsilon$. -/
theorem rayUp_sInf_dist_le_of_sandwich {S₁ S₂ : Set ℝ} {ε : ℝ}
    (hne₁ : S₁.Nonempty) (hne₂ : S₂.Nonempty)
    (hconv₁ : S₁.OrdConnected) (hconv₂ : S₂.OrdConnected)
    (hbdd₁ : BddBelow S₁) (hbdd₂ : BddBelow S₂)
    (hunb₁ : ¬ BddAbove S₁) (hunb₂ : ¬ BddAbove S₂)
    (hε : 0 ≤ ε)
    (h₁₂ : ∀ μ : ℝ, μ - ε ∈ S₁ → μ + ε ∈ S₁ → μ ∈ S₂)
    (h₂₁ : ∀ μ : ℝ, μ - ε ∈ S₂ → μ + ε ∈ S₂ → μ ∈ S₁) :
    |sInf S₁ - sInf S₂| ≤ ε := by
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr
      (rayUp_sInf_le_add_of_sandwich hne₂ hconv₂ hbdd₂ hbdd₁ hunb₂ hε h₂₁),
    sub_le_iff_le_add'.mpr
      (rayUp_sInf_le_add_of_sandwich hne₁ hconv₁ hbdd₁ hbdd₂ hunb₁ hε h₁₂)⟩

private lemma rayDown_sSup_le_add_of_sandwich {S₁ S₂ : Set ℝ} {ε : ℝ}
    (hne₁ : S₁.Nonempty) (hconv₁ : S₁.OrdConnected)
    (hbdd₁ : BddAbove S₁) (hbdd₂ : BddAbove S₂)
    (hunb₁ : ¬ BddBelow S₁) (hε : 0 ≤ ε)
    (h₁₂ : ∀ μ : ℝ, μ - ε ∈ S₁ → μ + ε ∈ S₁ → μ ∈ S₂) :
    sSup S₁ ≤ sSup S₂ + ε := by
  by_contra! hgt
  set μ : ℝ := (sSup S₂ + (sSup S₁ - ε)) / 2 with hμ
  obtain ⟨y, hyS, hy⟩ := (lt_csSup_iff hbdd₁ hne₁).mp (by linarith [hμ] : μ + ε < sSup S₁)
  obtain ⟨x, hxS, hx⟩ := not_bddBelow_iff.mp hunb₁ (μ - ε)
  have hmem : μ ∈ S₂ :=
    h₁₂ μ (hconv₁.out hxS hyS ⟨hx.le, by linarith⟩) (hconv₁.out hxS hyS ⟨by linarith, hy.le⟩)
  linarith [le_csSup hbdd₂ hmem, hμ]

/-- Downward-infinite ray $\varepsilon$-sandwich theorem on $\mathbb{R}$: for nonempty
order-connected subsets $S_1, S_2 \subseteq \mathbb{R}$ that are bounded above, unbounded below,
and satisfy the symmetric $\varepsilon$-sandwich property with $\varepsilon \ge 0$, their upper
endpoints satisfy $|\sup S_1 - \sup S_2| \le \varepsilon$. -/
theorem rayDown_sSup_dist_le_of_sandwich {S₁ S₂ : Set ℝ} {ε : ℝ}
    (hne₁ : S₁.Nonempty) (hne₂ : S₂.Nonempty)
    (hconv₁ : S₁.OrdConnected) (hconv₂ : S₂.OrdConnected)
    (hbdd₁ : BddAbove S₁) (hbdd₂ : BddAbove S₂)
    (hunb₁ : ¬ BddBelow S₁) (hunb₂ : ¬ BddBelow S₂)
    (hε : 0 ≤ ε)
    (h₁₂ : ∀ μ : ℝ, μ - ε ∈ S₁ → μ + ε ∈ S₁ → μ ∈ S₂)
    (h₂₁ : ∀ μ : ℝ, μ - ε ∈ S₂ → μ + ε ∈ S₂ → μ ∈ S₁) :
    |sSup S₁ - sSup S₂| ≤ ε := by
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add'.mpr
      (rayDown_sSup_le_add_of_sandwich hne₁ hconv₁ hbdd₁ hbdd₂ hunb₁ hε h₁₂),
    sub_le_iff_le_add'.mpr
      (rayDown_sSup_le_add_of_sandwich hne₂ hconv₂ hbdd₂ hbdd₁ hunb₂ hε h₂₁)⟩

end ConvexIntervalSandwich

/-! ### Concrete nontriviality and non-degeneracy witness -/

section SanityWitnesses

/-- Concrete non-vacuous witness for `intervalPoint_dist_or_diag_of_sandwich` on half-open
persistence intervals $S_1 = (1, 5]$ and $S_2 = (5/4, 19/4]$ at perturbation amplitude
$\varepsilon = 1/4$: all hypotheses hold and the matched-bar branch is strictly selected. -/
theorem intervalPoint_sandwich_witness_Ioc :
    let S₁ : Set ℝ := Set.Ioc 1 5
    let S₂ : Set ℝ := Set.Ioc (5 / 4) (19 / 4)
    S₁.OrdConnected ∧ S₂.OrdConnected ∧
      (∀ μ : ℝ, μ - 1 / 4 ∈ S₁ → μ + 1 / 4 ∈ S₁ → μ ∈ S₂) ∧
      (∀ μ : ℝ, μ - 1 / 4 ∈ S₂ → μ + 1 / 4 ∈ S₂ → μ ∈ S₁) ∧
      ¬ dist (intervalPoint 0 S₁) (diagonalProj (intervalPoint 0 S₁)) ≤ 1 / 4 ∧
      dist (intervalPoint 0 S₁) (intervalPoint 0 S₂) = 1 / 4 := by
  intro S₁ S₂
  have hne₁ : S₁.Nonempty := ⟨2, by simp [S₁]; norm_num⟩
  have hne₂ : S₂.Nonempty := ⟨2, by simp [S₂]; norm_num⟩
  have hsup₁ : sSup S₁ = 5 := csSup_Ioc (by norm_num : (1 : ℝ) < 5)
  have hinf₁ : sInf S₁ = 1 := csInf_Ioc (by norm_num : (1 : ℝ) < 5)
  have hsup₂ : sSup S₂ = 19 / 4 := csSup_Ioc (by norm_num : (5 / 4 : ℝ) < 19 / 4)
  have hinf₂ : sInf S₂ = 5 / 4 := csInf_Ioc (by norm_num : (5 / 4 : ℝ) < 19 / 4)
  refine ⟨Set.ordConnected_Ioc, Set.ordConnected_Ioc, ?_, ?_, ?_, ?_⟩
  · intro μ hL hU
    simp only [S₁, S₂, Set.mem_Ioc] at hL hU ⊢
    exact ⟨by linarith, by linarith⟩
  · intro μ hL hU
    simp only [S₁, S₂, Set.mem_Ioc] at hL hU ⊢
    exact ⟨by linarith, by linarith⟩
  · rw [intervalPoint_of_nonempty hne₁, hsup₁, hinf₁, dist_diagonalProj]
    norm_num
  · rw [intervalPoint_of_nonempty hne₁, intervalPoint_of_nonempty hne₂,
      hsup₁, hinf₁, hsup₂, hinf₂, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    norm_num

end SanityWitnesses

end Papers.arxiv_2603_00677
