module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Veronica Bitonti, Emma Hogan, and Tommy Walker
Mackay, "Sharp bounds for covering with large cliques and independent sets", arXiv:2604.20962v1,
https://arxiv.org/abs/2604.20962v1. Original paper copyright (c) 2026 Veronica Bitonti, Emma
Hogan, and Tommy Walker Mackay, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

import PaperLib.Optimization.LinearProgramming.StrongDuality
import PaperLib.Optimization.FirstOrder.SimplexMixture.Basic

/-!
# Probabilistic Minimax Clique Mass, LP Duality Spread, and Multilinear Bounds

This module formalizes the probabilistic and linear-programming duality arguments on clique
families in edge-disjoint simple graphs together with the multilinear unit-cube inequality used to
bound enabling graph orders in Veronica Bitonti, Emma Hogan, and Tommy Walker Mackay,
*Sharp bounds for covering with large cliques and independent sets* (`arXiv:2604.20962v1`).

All two-family probabilistic and linear-programming lemmas are proved for an arbitrary
edge-disjoint pair of simple graphs `Disjoint H₁ H₂` on a finite vertex type `V`, so they apply
directly both to a graph and its complement (`H₁ = G`, `H₂ = Gᶜ`) and to distinct color classes of
an edge-colored graph.

## Main declarations

- `Papers.arxiv_2604_20962.setMass`, `Papers.arxiv_2604_20962.minFamilyMass`,
  `Papers.arxiv_2604_20962.minimaxCliqueMass`: subset mass $\sum_{v \in X} p(v)$, minimum family
  mass $\min_{X \in \mathcal{R}} p(X)$, and minimax clique mass
  $\delta(\mathcal{R}) = \sup_{p \in \mathcal{P}(V)} \min_{X \in \mathcal{R}} p(X)$.
- `Papers.arxiv_2604_20962.le_minimaxCliqueMass_of_isProbDist`,
  `Papers.arxiv_2604_20962.exists_isProbDist_minFamilyMass_eq_minimaxCliqueMass`: upper-bound
  property and compactness attainment of $\delta(\mathcal{R})$ on `{p : V → ℝ | IsProbDist p}`.
- `Papers.arxiv_2604_20962.div_card_le_minimaxCliqueMass`,
  `Papers.arxiv_2604_20962.minimaxCliqueMass_pos`,
  `Papers.arxiv_2604_20962.div_card_le_minimaxCliqueMass_pair`: uniform-distribution lower bound
  $k / |V| \le \delta(\mathcal{R})$ and strict positivity when $k \ge 1$.
- `Papers.arxiv_2604_20962.isClique_support_of_half_lt_minimaxCliqueMass`: if
  $\delta(\mathcal{R}) > 1/2$ for a nonempty family of `H`-cliques, the support of any attaining
  probability distribution is an `H`-clique.
- `Papers.arxiv_2604_20962.minimaxCliqueMass_add_le_one_of_disjoint`: subadditivity
  $\delta_1 + \delta_2 \le 1$ for vertex-covering $k_1$-clique and $k_2$-clique families
  ($k_1, k_2 \ge 2$) in edge-disjoint graphs `H₁` and `H₂`.
- `Papers.arxiv_2604_20962.vertexCliqueLoad`,
  `Papers.arxiv_2604_20962.exists_isProbDist_vertexCliqueLoad_le_minimaxCliqueMass`,
  `Papers.arxiv_2604_20962.exists_pair_isProbDist_vertexCliqueLoad_le`: vertex load
  $\mu(\{X \in \mathcal{R} : v \in X\})$ and strong-LP-duality existence of a probability
  distribution $\mu$ on $\mathcal{R}$ with load at most $\delta(\mathcal{R})$ at every vertex.
- `Papers.arxiv_2604_20962.sum_vertexCliqueLoad_eq`,
  `Papers.arxiv_2604_20962.sum_mul_vertexCliqueLoad_le_one_of_disjoint`,
  `Papers.arxiv_2604_20962.card_ge_of_disjoint_cliqueFamilies`: first- and second-moment
  double-counting identities for vertex loads and the resulting vertex-count lower bound
  $k_1 / \delta_1' + k_2 / \delta_2' - 1 / (\delta_1' \delta_2') \le |V|$.
- `Papers.arxiv_2604_20962.sum_lt_mul_sub_sum_add_one_nonneg`: multilinear unit-cube inequality
  $\sum_{i < j} x_i x_j - \sum_i x_i + 1 \ge 0$ for $x_i \in [0, 1]$.

## Source correspondence

Source file: `main.tex` (`arXiv:2604.20962v1`):

- Section 2 (`\label{sec:main}`, lines 154–171): `Papers.arxiv_2604_20962.setMass`,
  `Papers.arxiv_2604_20962.minFamilyMass`, `Papers.arxiv_2604_20962.minimaxCliqueMass`,
  `Papers.arxiv_2604_20962.le_minimaxCliqueMass_of_isProbDist`,
  `Papers.arxiv_2604_20962.exists_isProbDist_minFamilyMass_eq_minimaxCliqueMass`.
- Observation 2.1 (`\label{rmk:delta_pos}`): `div_card_le_minimaxCliqueMass`,
  `Papers.arxiv_2604_20962.minimaxCliqueMass_pos`,
  `Papers.arxiv_2604_20962.div_card_le_minimaxCliqueMass_pair`.
- Lemma 2.2 (`\label{lem:big_red_clique_2}`):
  `Papers.arxiv_2604_20962.isClique_support_of_half_lt_minimaxCliqueMass`.
- Lemma 2.3 (`\label{lem:delta_sum}`):
  `Papers.arxiv_2604_20962.minimaxCliqueMass_add_le_one_of_disjoint`.
- Lemma 2.4 (`\label{lem:mu_existence}`): `Papers.arxiv_2604_20962.vertexCliqueLoad`,
  `Papers.arxiv_2604_20962.exists_isProbDist_vertexCliqueLoad_le_minimaxCliqueMass`,
  `Papers.arxiv_2604_20962.exists_pair_isProbDist_vertexCliqueLoad_le`.
- Lemma 2.5 (`\label{lem:delta_dep}`): `Papers.arxiv_2604_20962.sum_vertexCliqueLoad_eq`,
  `Papers.arxiv_2604_20962.sum_mul_vertexCliqueLoad_le_one_of_disjoint`,
  `Papers.arxiv_2604_20962.card_ge_of_disjoint_cliqueFamilies`.
- Section 3, Lemma 3.1 (`\label{sec:morecolours}`, `\label{lem:improved}`):
  `Papers.arxiv_2604_20962.sum_lt_mul_sub_sum_add_one_nonneg`.
-/

@[expose] public section

open Finset ProbabilityTheory SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2604_20962

/-! ### 1. Minimax probability functional on finite set families -/

section MinimaxFunctional

/-- Total weight $\sum_{v \in X} p(v)$ assigned to a finite vertex set $X$ by a function
$p : V \to \mathbb{R}$. -/
def setMass {V : Type*} (p : V → ℝ) (X : Finset V) : ℝ := ∑ v ∈ X, p v

/-- Definitional unfolding of `Papers.arxiv_2604_20962.setMass`. -/
lemma setMass_def {V : Type*} (p : V → ℝ) : setMass p = fun X ↦ ∑ v ∈ X, p v := rfl

@[simp, grind =]
lemma setMass_apply {V : Type*} (p : V → ℝ) (X : Finset V) : setMass p X = ∑ v ∈ X, p v := rfl

/-- Nonnegative vertex weights assign nonnegative mass to every finite subset. -/
lemma setMass_nonneg {V : Type*} {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (X : Finset V) :
    0 ≤ setMass p X :=
  Finset.sum_nonneg fun v _ ↦ hp v

/-- Under a probability distribution on a finite vertex type, every subset has mass at most $1$. -/
lemma setMass_le_one {V : Type*} [Fintype V] {p : V → ℝ} (hp : IsProbDist p) (X : Finset V) :
    setMass p X ≤ 1 := by
  rw [setMass_apply, ← hp.sum_eq_one]
  exact Finset.sum_le_univ_sum_of_nonneg hp.nonneg

/-- Minimum subset mass $\min_{X \in \mathcal{R}} \sum_{v \in X} p(v)$ over a nonempty finite
family $\mathcal{R}$ of finite subsets of $V$. -/
def minFamilyMass {V : Type*} (𝓡 : Finset (Finset V)) (h𝓡 : 𝓡.Nonempty) (p : V → ℝ) : ℝ :=
  𝓡.inf' h𝓡 (setMass p)

/-- Definitional unfolding of `Papers.arxiv_2604_20962.minFamilyMass`. -/
lemma minFamilyMass_def {V : Type*} (𝓡 : Finset (Finset V)) (h𝓡 : 𝓡.Nonempty) (p : V → ℝ) :
    minFamilyMass 𝓡 h𝓡 p = 𝓡.inf' h𝓡 (setMass p) := rfl

/-- For every member $X \in \mathcal{R}$, the minimum family mass is at most `setMass p X`. -/
lemma minFamilyMass_le {V : Type*} {𝓡 : Finset (Finset V)} (h𝓡 : 𝓡.Nonempty) (p : V → ℝ)
    {X : Finset V} (hX : X ∈ 𝓡) :
    minFamilyMass 𝓡 h𝓡 p ≤ setMass p X :=
  Finset.inf'_le (setMass p) hX

@[simp, grind =]
lemma le_minFamilyMass_iff {V : Type*} {𝓡 : Finset (Finset V)} {h𝓡 : 𝓡.Nonempty} {p : V → ℝ}
    {c : ℝ} :
    c ≤ minFamilyMass 𝓡 h𝓡 p ↔ ∀ X ∈ 𝓡, c ≤ setMass p X := by
  simp [minFamilyMass_def]

/-- Continuity of `p ↦ minFamilyMass 𝓡 h𝓡 p` on the product space `V → ℝ`. -/
theorem continuous_minFamilyMass {V : Type*} (𝓡 : Finset (Finset V)) (h𝓡 : 𝓡.Nonempty) :
    Continuous (minFamilyMass 𝓡 h𝓡) := by
  classical
  induction h𝓡 using Finset.Nonempty.cons_induction with
  | singleton X =>
    have hfun : minFamilyMass {X} (singleton_nonempty X) = fun p : V → ℝ ↦ ∑ v ∈ X, p v := by
      ext p
      simp [minFamilyMass_def]
    rw [hfun]
    exact continuous_finsetSum X fun v _ ↦ continuous_apply v
  | cons X S hXS hS ih =>
    have hfun : minFamilyMass (cons X S hXS) (cons_nonempty hXS) =
        fun p : V → ℝ ↦ min (∑ v ∈ X, p v) (minFamilyMass S hS p) := by
      ext p
      apply le_antisymm
      · refine le_min ?_ (le_minFamilyMass_iff.mpr fun Y hY ↦ ?_)
        · simpa [setMass_apply] using minFamilyMass_le (cons_nonempty hXS) p (mem_cons_self X S)
        · exact minFamilyMass_le (cons_nonempty hXS) p (mem_cons.mpr (Or.inr hY))
      · rw [le_minFamilyMass_iff]
        intro Y hY
        rcases mem_cons.mp hY with rfl | hYS
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (minFamilyMass_le hS p hYS)
    rw [hfun]
    exact (continuous_finsetSum X fun v _ ↦ continuous_apply v).min ih

/-- Minimax probability mass $\delta(\mathcal{R}) = \sup_{p \in \mathcal{P}(V)} \min_{X \in
\mathcal{R}} p(X)$ of a nonempty finite family $\mathcal{R}$ of subsets of a finite type $V$. -/
noncomputable def minimaxCliqueMass {V : Type*} [Fintype V] (𝓡 : Finset (Finset V))
    (h𝓡 : 𝓡.Nonempty) : ℝ :=
  sSup (minFamilyMass 𝓡 h𝓡 '' {p : V → ℝ | IsProbDist p})

/-- Definitional unfolding of `Papers.arxiv_2604_20962.minimaxCliqueMass`. -/
lemma minimaxCliqueMass_def {V : Type*} [Fintype V] (𝓡 : Finset (Finset V)) (h𝓡 : 𝓡.Nonempty) :
    minimaxCliqueMass 𝓡 h𝓡 = sSup (minFamilyMass 𝓡 h𝓡 '' {p : V → ℝ | IsProbDist p}) := rfl

private lemma bddAbove_image_minFamilyMass {V : Type*} [Fintype V] {𝓡 : Finset (Finset V)}
    (h𝓡 : 𝓡.Nonempty) :
    BddAbove (minFamilyMass 𝓡 h𝓡 '' {p : V → ℝ | IsProbDist p}) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have ⟨X, hX⟩ := h𝓡
  exact (minFamilyMass_le h𝓡 p hX).trans (setMass_le_one hp X)

private lemma isProbDist_uniform {V : Type*} [Fintype V] [Nonempty V] :
    IsProbDist (fun _ : V ↦ (Fintype.card V : ℝ)⁻¹) := by
  rw [isProbDist_iff]
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  exact ⟨fun _ ↦ inv_nonneg.mpr hpos.le, by simp⟩

private lemma isCompact_isProbDist {V : Type*} [Fintype V] :
    IsCompact {p : V → ℝ | IsProbDist p} := by
  have hsub : {p : V → ℝ | IsProbDist p} ⊆ Set.pi Set.univ (fun _ : V ↦ Set.Icc (0 : ℝ) 1) := by
    intro p hp v _
    refine ⟨hp.nonneg v, ?_⟩
    have hv : p v = setMass p {v} := by simp [setMass_apply]
    rw [hv]
    exact setMass_le_one hp {v}
  have heq : {p : V → ℝ | IsProbDist p} =
      (⋂ v : V, {p : V → ℝ | 0 ≤ p v}) ∩ {p : V → ℝ | ∑ v : V, p v = 1} := by
    ext p
    simp [isProbDist_iff]
  have hnonneg : ∀ v : V, IsClosed {p : V → ℝ | 0 ≤ p v} := fun v ↦
    isClosed_le continuous_const (continuous_apply v)
  have hsum : IsClosed {p : V → ℝ | ∑ v : V, p v = 1} :=
    isClosed_eq (continuous_finsetSum Finset.univ fun v _ ↦ continuous_apply v) continuous_const
  have hclosed : IsClosed {p : V → ℝ | IsProbDist p} := by
    rw [heq]
    exact (isClosed_iInter hnonneg).inter hsum
  have hbox : IsCompact (Set.pi Set.univ (fun _ : V ↦ Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hbox.of_isClosed_subset hclosed hsub

/-- Every probability distribution $p$ on $V$ has minimum family mass at most
`minimaxCliqueMass 𝓡 h𝓡`. -/
theorem le_minimaxCliqueMass_of_isProbDist {V : Type*} [Fintype V] {𝓡 : Finset (Finset V)}
    (h𝓡 : 𝓡.Nonempty) {p : V → ℝ} (hp : IsProbDist p) :
    minFamilyMass 𝓡 h𝓡 p ≤ minimaxCliqueMass 𝓡 h𝓡 :=
  le_csSup (bddAbove_image_minFamilyMass h𝓡) ⟨p, hp, rfl⟩

/-- On a nonempty finite vertex type $V$, the supremum `minimaxCliqueMass 𝓡 h𝓡` is attained by a
probability distribution $p$ on $V$. -/
theorem exists_isProbDist_minFamilyMass_eq_minimaxCliqueMass {V : Type*} [Fintype V] [Nonempty V]
    {𝓡 : Finset (Finset V)} (h𝓡 : 𝓡.Nonempty) :
    ∃ p : V → ℝ, IsProbDist p ∧ minFamilyMass 𝓡 h𝓡 p = minimaxCliqueMass 𝓡 h𝓡 := by
  have hne : ({p : V → ℝ | IsProbDist p}).Nonempty :=
    ⟨fun _ ↦ (Fintype.card V : ℝ)⁻¹, isProbDist_uniform⟩
  obtain ⟨p, hp, hmax⟩ := isCompact_isProbDist.exists_isMaxOn hne
    (continuous_minFamilyMass 𝓡 h𝓡).continuousOn
  have hgreat : IsGreatest (minFamilyMass 𝓡 h𝓡 '' {q : V → ℝ | IsProbDist q})
      (minFamilyMass 𝓡 h𝓡 p) := by
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact hmax hq
  exact ⟨p, hp, hgreat.csSup_eq.symm⟩

/-- On a nonempty finite vertex type $V$, `minimaxCliqueMass 𝓡 h𝓡` is nonnegative. -/
theorem minimaxCliqueMass_nonneg {V : Type*} [Fintype V] [Nonempty V] {𝓡 : Finset (Finset V)}
    (h𝓡 : 𝓡.Nonempty) :
    0 ≤ minimaxCliqueMass 𝓡 h𝓡 := by
  have h0 : 0 ≤ minFamilyMass 𝓡 h𝓡 (fun _ : V ↦ (Fintype.card V : ℝ)⁻¹) :=
    le_minFamilyMass_iff.mpr fun X _ ↦ setMass_nonneg isProbDist_uniform.nonneg X
  exact h0.trans (le_minimaxCliqueMass_of_isProbDist h𝓡 isProbDist_uniform)

/-- On a nonempty finite vertex type $V$, `minimaxCliqueMass 𝓡 h𝓡` is at most $1$. -/
theorem minimaxCliqueMass_le_one {V : Type*} [Fintype V] [Nonempty V] {𝓡 : Finset (Finset V)}
    (h𝓡 : 𝓡.Nonempty) :
    minimaxCliqueMass 𝓡 h𝓡 ≤ 1 := by
  obtain ⟨p, hp, hopt⟩ := exists_isProbDist_minFamilyMass_eq_minimaxCliqueMass h𝓡
  have ⟨X, hX⟩ := h𝓡
  rw [← hopt]
  exact (minFamilyMass_le h𝓡 p hX).trans (setMass_le_one hp X)

end MinimaxFunctional

/-! ### 2. Uniform-distribution lower bounds and positivity -/

section UniformBounds

/-- Evaluating at the uniform probability distribution on a nonempty finite vertex type $V$ shows
that $k / |V| \le \delta(\mathcal{R})$ whenever every set in $\mathcal{R}$ has cardinality $k$. -/
theorem div_card_le_minimaxCliqueMass {V : Type*} [Fintype V] [Nonempty V]
    {𝓡 : Finset (Finset V)} (h𝓡 : 𝓡.Nonempty) {k : ℕ} (hk : ∀ X ∈ 𝓡, #X = k) :
    (k : ℝ) / (Fintype.card V : ℝ) ≤ minimaxCliqueMass 𝓡 h𝓡 := by
  have hle : (k : ℝ) / (Fintype.card V : ℝ) ≤
      minFamilyMass 𝓡 h𝓡 (fun _ : V ↦ (Fintype.card V : ℝ)⁻¹) := by
    rw [le_minFamilyMass_iff]
    intro X hX
    simp [hk X hX, div_eq_mul_inv]
  exact hle.trans (le_minimaxCliqueMass_of_isProbDist h𝓡 isProbDist_uniform)

/-- If every set in a nonempty family $\mathcal{R}$ on a nonempty finite vertex type $V$ has
cardinality $k \ge 1$, then `minimaxCliqueMass 𝓡 h𝓡` is strictly positive. -/
theorem minimaxCliqueMass_pos {V : Type*} [Fintype V] [Nonempty V]
    {𝓡 : Finset (Finset V)} (h𝓡 : 𝓡.Nonempty) {k : ℕ} (hk_pos : 1 ≤ k)
    (hk : ∀ X ∈ 𝓡, #X = k) :
    0 < minimaxCliqueMass 𝓡 h𝓡 := by
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  exact (div_pos hk_real hcard).trans_le (div_card_le_minimaxCliqueMass h𝓡 hk)

/-- Paired uniform-distribution lower bounds and strict positivity for two nonempty families
$\mathcal{R}$ and $\mathcal{B}$ of $k_1$-sets and $k_2$-sets with $k_1, k_2 \ge 1$. -/
theorem div_card_le_minimaxCliqueMass_pair {V : Type*} [Fintype V] [Nonempty V]
    {𝓡 𝓑 : Finset (Finset V)} (h𝓡 : 𝓡.Nonempty) (h𝓑 : 𝓑.Nonempty) {k₁ k₂ : ℕ}
    (hk₁_pos : 1 ≤ k₁) (hk₂_pos : 1 ≤ k₂)
    (hk₁ : ∀ X ∈ 𝓡, #X = k₁) (hk₂ : ∀ Y ∈ 𝓑, #Y = k₂) :
    (k₁ : ℝ) / (Fintype.card V : ℝ) ≤ minimaxCliqueMass 𝓡 h𝓡 ∧
      (k₂ : ℝ) / (Fintype.card V : ℝ) ≤ minimaxCliqueMass 𝓑 h𝓑 ∧
      0 < minimaxCliqueMass 𝓡 h𝓡 ∧ 0 < minimaxCliqueMass 𝓑 h𝓑 :=
  ⟨div_card_le_minimaxCliqueMass h𝓡 hk₁, div_card_le_minimaxCliqueMass h𝓑 hk₂,
    minimaxCliqueMass_pos h𝓡 hk₁_pos hk₁, minimaxCliqueMass_pos h𝓑 hk₂_pos hk₂⟩

end UniformBounds

/-! ### 3. Clique support above threshold $1/2$ and subadditivity across disjoint graphs -/

section SupportAndSubadditivity

/-- If a nonempty family $\mathcal{R}$ consists of cliques in $H$ and its minimax clique mass
strictly exceeds $1/2$, then the support of every attaining probability distribution $p$ is a
clique in $H$. -/
theorem isClique_support_of_half_lt_minimaxCliqueMass {V : Type*} [Fintype V]
    {H : SimpleGraph V} {𝓡 : Finset (Finset V)} (h𝓡 : 𝓡.Nonempty)
    (hcliq : ∀ X ∈ 𝓡, H.IsClique X) {p : V → ℝ} (hp : IsProbDist p)
    (hopt : minFamilyMass 𝓡 h𝓡 p = minimaxCliqueMass 𝓡 h𝓡)
    (hhalf : (1 : ℝ) / 2 < minimaxCliqueMass 𝓡 h𝓡) :
    H.IsClique (Function.support p) := by
  classical
  intro x hx y hy hxy
  by_contra hnadj
  have hpx : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm (Function.mem_support.mp hx))
  have hpy : 0 < p y := lt_of_le_of_ne (hp.nonneg y) (Ne.symm (Function.mem_support.mp hy))
  let ℓ : ℝ := min (p x) (p y)
  have hℓ_pos : 0 < ℓ := lt_min hpx hpy
  have hℓ_le_x : ℓ ≤ p x := min_le_left _ _
  have hℓ_le_y : ℓ ≤ p y := min_le_right _ _
  have hnot_both : ∀ X ∈ 𝓡, ¬ (x ∈ X ∧ y ∈ X) := fun X hX ⟨hxX, hyX⟩ ↦
    hnadj (hcliq X hX hxX hyX hxy)
  have htwo_ℓ_lt : 2 * ℓ < 1 := by
    have ⟨X₀, hX₀⟩ := h𝓡
    have hX₀_gt : (1 : ℝ) / 2 < setMass p X₀ := by
      linarith [minFamilyMass_le h𝓡 p hX₀]
    have hX₀_le : setMass p X₀ ≤ 1 - ℓ := by
      by_cases hxX₀ : x ∈ X₀
      · have hyX₀ : y ∉ X₀ := fun hyX₀ ↦ hnot_both X₀ hX₀ ⟨hxX₀, hyX₀⟩
        have hsub : X₀ ⊆ Finset.univ.erase y := fun v hv ↦
          Finset.mem_erase.mpr ⟨fun hvy ↦ hyX₀ (hvy ▸ hv), Finset.mem_univ v⟩
        have hsum_le : setMass p X₀ ≤ ∑ v ∈ Finset.univ.erase y, p v :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦ hp.nonneg v
        have herase : (∑ v ∈ Finset.univ.erase y, p v) + p y = 1 := by
          rw [Finset.sum_erase_add _ _ (Finset.mem_univ y), hp.sum_eq_one]
        linarith
      · have hsub : X₀ ⊆ Finset.univ.erase x := fun v hv ↦
          Finset.mem_erase.mpr ⟨fun hvx ↦ hxX₀ (hvx ▸ hv), Finset.mem_univ v⟩
        have hsum_le : setMass p X₀ ≤ ∑ v ∈ Finset.univ.erase x, p v :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ ↦ hp.nonneg v
        have herase : (∑ v ∈ Finset.univ.erase x, p v) + p x = 1 := by
          rw [Finset.sum_erase_add _ _ (Finset.mem_univ x), hp.sum_eq_one]
        linarith
    linarith
  have hden_pos : 0 < 1 - 2 * ℓ := by linarith
  let α : ℝ := 1 / (1 - 2 * ℓ)
  have hα_pos : 0 < α := one_div_pos.mpr hden_pos
  have hα_mul : α * (1 - 2 * ℓ) = 1 := one_div_mul_cancel hden_pos.ne'
  have hα_sub : α - 1 = 2 * α * ℓ := by
    calc
      α - 1 = α - α * (1 - 2 * ℓ) := by rw [hα_mul]
      _ = 2 * α * ℓ := by ring
  have hα_gt_one : 0 < α - 1 := by
    rw [hα_sub]
    positivity
  let p' : V → ℝ := fun v ↦ if v = x ∨ v = y then α * (p v - ℓ) else α * p v
  have hp'_decomp : ∀ v : V, p' v =
      α * p v - (if v = x then α * ℓ else 0) - (if v = y then α * ℓ else 0) := fun v ↦ by
    by_cases hvx : v = x
    · subst hvx
      simp [p', hxy, mul_sub]
    · by_cases hvy : v = y
      · subst hvy
        simp [p', hvx, mul_sub]
      · simp [p', hvx, hvy]
  have hp'_prob : IsProbDist p' := by
    rw [isProbDist_iff]
    refine ⟨fun v ↦ ?_, ?_⟩
    · dsimp only [p']
      split_ifs with hv
      · rcases hv with rfl | rfl
        · exact mul_nonneg hα_pos.le (sub_nonneg.mpr hℓ_le_x)
        · exact mul_nonneg hα_pos.le (sub_nonneg.mpr hℓ_le_y)
      · exact mul_nonneg hα_pos.le (hp.nonneg v)
    · calc
        (∑ v : V, p' v)
            = ∑ v : V, (α * p v - (if v = x then α * ℓ else 0) -
                (if v = y then α * ℓ else 0)) :=
              Finset.sum_congr rfl fun v _ ↦ hp'_decomp v
        _ = α * (∑ v : V, p v) - α * ℓ - α * ℓ := by
              simp [Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = α * (1 - 2 * ℓ) := by
              rw [hp.sum_eq_one]
              ring
        _ = 1 := hα_mul
  have hstrict : ∀ X ∈ 𝓡, minimaxCliqueMass 𝓡 h𝓡 < setMass p' X := fun X hX ↦ by
    have hX_ge : minimaxCliqueMass 𝓡 h𝓡 ≤ setMass p X := by
      rw [← hopt]
      exact minFamilyMass_le h𝓡 p hX
    have hX_gt_half : (1 : ℝ) / 2 < setMass p X := hhalf.trans_le hX_ge
    have hdiff : setMass p' X - setMass p X =
        (α - 1) * setMass p X - (if x ∈ X then α * ℓ else 0) -
          (if y ∈ X then α * ℓ else 0) := by
      rw [setMass_apply, setMass_apply, ← Finset.sum_sub_distrib]
      calc
        (∑ v ∈ X, (p' v - p v))
            = ∑ v ∈ X, ((α - 1) * p v - (if v = x then α * ℓ else 0) -
                (if v = y then α * ℓ else 0)) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [hp'_decomp v]
              ring
        _ = (α - 1) * setMass p X - (if x ∈ X then α * ℓ else 0) -
              (if y ∈ X then α * ℓ else 0) := by
              simp [setMass_apply, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']
    have hcap : (if x ∈ X then α * ℓ else 0) + (if y ∈ X then α * ℓ else 0) ≤ α * ℓ := by
      by_cases hxX : x ∈ X
      · have hyX : y ∉ X := fun hyX ↦ hnot_both X hX ⟨hxX, hyX⟩
        simp [hxX, hyX]
      · by_cases hyX : y ∈ X
        · simp [hxX, hyX]
        · simp only [hxX, hyX, ↓reduceIte, add_zero]
          positivity
    have hmul_gt : (α - 1) * ((1 : ℝ) / 2) < (α - 1) * setMass p X :=
      mul_lt_mul_of_pos_left hX_gt_half hα_gt_one
    have hpos_diff : 0 < setMass p' X - setMass p X := by
      linarith
    linarith
  have hgt_inf : minimaxCliqueMass 𝓡 h𝓡 < minFamilyMass 𝓡 h𝓡 p' :=
    (Finset.lt_inf'_iff h𝓡).mpr hstrict
  linarith [le_minimaxCliqueMass_of_isProbDist h𝓡 hp'_prob]

private lemma minimaxCliqueMass_add_le_one_of_half_lt {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {H₁ H₂ : SimpleGraph V} (hdisj : Disjoint H₁ H₂) {k₂ : ℕ} (hk₂ : 2 ≤ k₂)
    {R B : V → Finset V} (hR : ∀ v, v ∈ R v ∧ H₁.IsClique (R v))
    (hB : ∀ v, v ∈ B v ∧ H₂.IsNClique k₂ (B v))
    (hhalf : (1 : ℝ) / 2 <
      minimaxCliqueMass (Finset.univ.image R) (Finset.univ_nonempty.image R)) :
    minimaxCliqueMass (Finset.univ.image R) (Finset.univ_nonempty.image R) +
      minimaxCliqueMass (Finset.univ.image B) (Finset.univ_nonempty.image B) ≤ 1 := by
  let 𝓡 : Finset (Finset V) := Finset.univ.image R
  have hR_ne : 𝓡.Nonempty := Finset.univ_nonempty.image R
  let 𝓑 : Finset (Finset V) := Finset.univ.image B
  have hB_ne : 𝓑.Nonempty := Finset.univ_nonempty.image B
  let δ₁ : ℝ := minimaxCliqueMass 𝓡 hR_ne
  let δ₂ : ℝ := minimaxCliqueMass 𝓑 hB_ne
  obtain ⟨p₁, hp₁, hopt₁⟩ := exists_isProbDist_minFamilyMass_eq_minimaxCliqueMass hR_ne
  obtain ⟨p₂, hp₂, hopt₂⟩ := exists_isProbDist_minFamilyMass_eq_minimaxCliqueMass hB_ne
  have hR_cliq : ∀ X ∈ 𝓡, H₁.IsClique X := by
    intro X hX
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hX
    exact (hR v).2
  have hS : H₁.IsClique (Function.support p₁) :=
    isClique_support_of_half_lt_minimaxCliqueMass hR_ne hR_cliq hp₁ hopt₁ hhalf
  let P : ℝ := ∑ s : V, ∑ t : V, p₁ s * p₂ t * (if t ∈ B s then (1 : ℝ) else 0)
  have hlow : δ₂ ≤ P := by
    have hinner : ∀ s : V,
        (∑ t : V, p₁ s * p₂ t * (if t ∈ B s then (1 : ℝ) else 0)) = p₁ s * setMass p₂ (B s) :=
      fun s ↦ by
        calc
          (∑ t : V, p₁ s * p₂ t * (if t ∈ B s then (1 : ℝ) else 0))
              = p₁ s * ∑ t : V, (if t ∈ B s then p₂ t else 0) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                split_ifs <;> ring
          _ = p₁ s * setMass p₂ (B s) := by
                simp [setMass_apply]
    calc
      δ₂ = (∑ s : V, p₁ s) * δ₂ := by rw [hp₁.sum_eq_one, one_mul]
      _ = ∑ s : V, p₁ s * δ₂ := Finset.sum_mul _ _ _
      _ ≤ ∑ s : V, p₁ s * setMass p₂ (B s) := by
            refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (hp₁.nonneg s)
            dsimp only [δ₂]
            rw [← hopt₂]
            exact minFamilyMass_le hB_ne p₂ (Finset.mem_image_of_mem B (Finset.mem_univ s))
      _ = P := Finset.sum_congr rfl fun s _ ↦ (hinner s).symm
  have hcond : ∀ t' : V, (∑ s : V, if t' ∈ B s then p₁ s else 0) ≤ 1 - δ₁ := fun t' ↦ by
    by_cases ht' : t' ∈ Function.support p₁
    · have hdom : ∀ s : V,
          (if t' ∈ B s then p₁ s else 0) ≤ if s = t' then p₁ s else 0 := fun s ↦ by
        by_cases hst : s = t'
        · subst hst
          by_cases hmem : s ∈ B s <;> simp [hmem, hp₁.nonneg s]
        · by_cases hmem : t' ∈ B s
          · by_cases hs0 : p₁ s = 0
            · simp [hst, hmem, hs0]
            · have hs_supp : s ∈ Function.support p₁ := Function.mem_support.mpr hs0
              have hadj₁ : H₁.Adj s t' := hS hs_supp ht' hst
              have hadj₂ : H₂.Adj s t' := (hB s).2.isClique (hB s).1 hmem hst
              exact False.elim (SimpleGraph.disjoint_left.mp hdisj s t' hadj₁ hadj₂)
          · simp [hst, hmem]
      have hle_single : (∑ s : V, if t' ∈ B s then p₁ s else 0) ≤ p₁ t' := by
        calc
          (∑ s : V, if t' ∈ B s then p₁ s else 0)
              ≤ ∑ s : V, if s = t' then p₁ s else 0 := Finset.sum_le_sum fun s _ ↦ hdom s
          _ = p₁ t' := by simp
      have hcard_gt : 1 < #(B t') := by
        rw [(hB t').2.card_eq]
        omega
      obtain ⟨v, hvB, hv_ne⟩ := Finset.exists_mem_ne hcard_gt t'
      have hadj₂ : H₂.Adj v t' := (hB t').2.isClique hvB (hB t').1 hv_ne
      have ht'_notMem : t' ∉ R v := fun ht'R ↦
        SimpleGraph.disjoint_left.mp hdisj v t' ((hR v).2 (hR v).1 ht'R hv_ne) hadj₂
      have hsum_Rv : p₁ t' + setMass p₁ (R v) ≤ 1 := by
        have hsub : insert t' (R v) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ ↦ hp₁.nonneg u
        rw [Finset.sum_insert ht'_notMem, hp₁.sum_eq_one] at hle
        exact hle
      have hδ₁_le : δ₁ ≤ setMass p₁ (R v) := by
        dsimp only [δ₁]
        rw [← hopt₁]
        exact minFamilyMass_le hR_ne p₁ (Finset.mem_image_of_mem R (Finset.mem_univ v))
      linarith
    · have hp₁_t' : p₁ t' = 0 := Function.notMem_support.mp ht'
      have hpt : ∀ s : V,
          (if t' ∈ B s then p₁ s else 0) + (if s ∈ R t' then p₁ s else 0) ≤ p₁ s := fun s ↦ by
        by_cases hst : s = t'
        · subst hst
          simp [hp₁_t']
        · by_cases hBs : t' ∈ B s
          · have hs_notR : s ∉ R t' := fun hsR ↦ by
              have hadj₂ : H₂.Adj s t' := (hB s).2.isClique (hB s).1 hBs hst
              have hadj₁ : H₁.Adj s t' := ((hR t').2 (hR t').1 hsR (Ne.symm hst)).symm
              exact SimpleGraph.disjoint_left.mp hdisj s t' hadj₁ hadj₂
            simp [hBs, hs_notR]
          · split_ifs <;> linarith [hp₁.nonneg s]
      have hsum_le : (∑ s : V, if t' ∈ B s then p₁ s else 0) + setMass p₁ (R t') ≤ 1 := by
        have h1 : (∑ s : V, ((if t' ∈ B s then p₁ s else 0) + (if s ∈ R t' then p₁ s else 0))) ≤
            ∑ s : V, p₁ s := Finset.sum_le_sum fun s _ ↦ hpt s
        rw [Finset.sum_add_distrib, hp₁.sum_eq_one] at h1
        simpa [setMass_apply] using h1
      have hδ₁_le : δ₁ ≤ setMass p₁ (R t') := by
        dsimp only [δ₁]
        rw [← hopt₁]
        exact minFamilyMass_le hR_ne p₁ (Finset.mem_image_of_mem R (Finset.mem_univ t'))
      linarith
  have hhigh : P ≤ 1 - δ₁ := by
    have hswap : P = ∑ t' : V, p₂ t' * (∑ s : V, if t' ∈ B s then p₁ s else 0) := by
      dsimp only [P]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t' _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> ring
    rw [hswap]
    calc
      (∑ t' : V, p₂ t' * (∑ s : V, if t' ∈ B s then p₁ s else 0))
          ≤ ∑ t' : V, p₂ t' * (1 - δ₁) :=
            Finset.sum_le_sum fun t' _ ↦ mul_le_mul_of_nonneg_left (hcond t') (hp₂.nonneg t')
      _ = (∑ t' : V, p₂ t') * (1 - δ₁) := (Finset.sum_mul _ _ _).symm
      _ = 1 - δ₁ := by rw [hp₂.sum_eq_one, one_mul]
  linarith

/-- If `H₁` and `H₂` are edge-disjoint simple graphs on a nonempty finite vertex type $V$ and each
vertex $v \in V$ belongs to an `H₁`-clique $R(v)$ of size $k_1 \ge 2$ and an `H₂`-clique $B(v)$ of
size $k_2 \ge 2$, then the minimax clique masses of $\mathcal{R} = \{R(v) : v \in V\}$ and
$\mathcal{B} = \{B(v) : v \in V\}$ satisfy $\delta_1 + \delta_2 \le 1$. -/
theorem minimaxCliqueMass_add_le_one_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {H₁ H₂ : SimpleGraph V} (hdisj : Disjoint H₁ H₂) {k₁ k₂ : ℕ}
    (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) {R B : V → Finset V}
    (hR : ∀ v, v ∈ R v ∧ H₁.IsNClique k₁ (R v))
    (hB : ∀ v, v ∈ B v ∧ H₂.IsNClique k₂ (B v)) :
    minimaxCliqueMass (Finset.univ.image R) (Finset.univ_nonempty.image R) +
      minimaxCliqueMass (Finset.univ.image B) (Finset.univ_nonempty.image B) ≤ 1 := by
  by_contra! hgt
  by_cases hhalf₁ :
      (1 : ℝ) / 2 < minimaxCliqueMass (Finset.univ.image R) (Finset.univ_nonempty.image R)
  · have hle := minimaxCliqueMass_add_le_one_of_half_lt hdisj hk₂
      (fun v ↦ ⟨(hR v).1, (hR v).2.isClique⟩) hB hhalf₁
    linarith
  · have hhalf₂ :
        (1 : ℝ) / 2 < minimaxCliqueMass (Finset.univ.image B) (Finset.univ_nonempty.image B) := by
      linarith
    have hle := minimaxCliqueMass_add_le_one_of_half_lt hdisj.symm hk₁
      (fun v ↦ ⟨(hB v).1, (hB v).2.isClique⟩) hR hhalf₂
    linarith

end SupportAndSubadditivity

/-! ### 4. Dual clique-family measures via strong linear programming duality -/

section DualCliqueLoad

/-- Total weight $\sum_{X \in \mathcal{R} : v \in X} \mu(X)$ of members of $\mathcal{R}$ covering
a vertex $v \in V$ under $\mu : \mathcal{R} \to \mathbb{R}$. -/
noncomputable def vertexCliqueLoad {V : Type*} {𝓡 : Finset (Finset V)} (μ : 𝓡 → ℝ) (v : V) : ℝ :=
  ∑ X : 𝓡, @ite ℝ (v ∈ X.1) (Classical.propDecidable _) (μ X) 0

/-- Definitional unfolding of `Papers.arxiv_2604_20962.vertexCliqueLoad`. -/
lemma vertexCliqueLoad_def {V : Type*} {𝓡 : Finset (Finset V)} (μ : 𝓡 → ℝ) :
    vertexCliqueLoad μ = fun v ↦
      ∑ X : 𝓡, @ite ℝ (v ∈ X.1) (Classical.propDecidable _) (μ X) 0 := rfl

@[simp, grind =]
lemma vertexCliqueLoad_apply {V : Type*} {𝓡 : Finset (Finset V)} (μ : 𝓡 → ℝ) (v : V) :
    vertexCliqueLoad μ v =
      ∑ X : 𝓡, @ite ℝ (v ∈ X.1) (Classical.propDecidable _) (μ X) 0 := rfl

/-- Nonnegative family weights induce nonnegative vertex loads at every vertex. -/
lemma vertexCliqueLoad_nonneg {V : Type*} {𝓡 : Finset (Finset V)} {μ : 𝓡 → ℝ}
    (hμ : ∀ X, 0 ≤ μ X) (v : V) :
    0 ≤ vertexCliqueLoad μ v := by
  classical
  rw [vertexCliqueLoad_apply]
  refine Finset.sum_nonneg fun X _ ↦ ?_
  split_ifs
  · exact hμ X
  · exact le_rfl

/-- For any nonempty finite family $\mathcal{R}$ of nonempty subsets of a nonempty finite vertex
type $V$, strong linear programming duality yields a probability distribution $\mu$ on
$\mathcal{R}$ whose vertex load at every $v \in V$ is at most `minimaxCliqueMass 𝓡 h𝓡`. -/
theorem exists_isProbDist_vertexCliqueLoad_le_minimaxCliqueMass {V : Type*} [Fintype V]
    [Nonempty V] {𝓡 : Finset (Finset V)} (h𝓡 : 𝓡.Nonempty) (hne : ∀ X ∈ 𝓡, X.Nonempty) :
    ∃ μ : 𝓡 → ℝ, IsProbDist μ ∧ ∀ v : V, vertexCliqueLoad μ v ≤ minimaxCliqueMass 𝓡 h𝓡 := by
  classical
  let δ : ℝ := minimaxCliqueMass 𝓡 h𝓡
  have hδ_nonneg : 0 ≤ δ := minimaxCliqueMass_nonneg h𝓡
  let A : Matrix 𝓡 V ℝ := Matrix.of fun X v ↦ if v ∈ X.1 then (1 : ℝ) else 0
  let b : 𝓡 → ℝ := fun _ ↦ 1
  let c : V → ℝ := fun _ ↦ δ
  have hmulVec : ∀ (x : V → ℝ) (X : 𝓡), (A *ᵥ x) X = setMass x X.1 := fun x X ↦ by
    simp [A, Matrix.mulVec, dotProduct, setMass_apply]
  have htrMulVec : ∀ (y : 𝓡 → ℝ) (v : V), (Aᵀ *ᵥ y) v = vertexCliqueLoad y v := fun y v ↦ by
    rw [Matrix.mulVec, dotProduct, vertexCliqueLoad_apply]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    simp only [A, Matrix.transpose_apply, Matrix.of_apply]
    split_ifs <;> ring
  have hP : ∃ x : V → ℝ, LinearProgramming.IsIneqPrimalFeasible A b x := by
    refine ⟨fun _ ↦ 1, LinearProgramming.isIneqPrimalFeasible_iff.mpr ⟨fun X ↦ ?_, fun _ ↦
      zero_le_one⟩⟩
    rw [hmulVec]
    have hcard_pos : 1 ≤ #X.1 := Finset.card_pos.mpr (hne X.1 X.2)
    simpa [b] using (Nat.cast_le (α := ℝ)).mpr hcard_pos
  have hD : ∃ y : 𝓡 → ℝ, LinearProgramming.IsIneqDualFeasible A c y := by
    refine ⟨0, LinearProgramming.isIneqDualFeasible_iff.mpr ⟨fun v ↦ ?_, fun _ ↦ le_rfl⟩⟩
    simpa [c] using hδ_nonneg
  obtain ⟨x_star, y_star, hx_opt, hy_opt, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP hD
  have hx_feas := hx_opt.isIneqPrimalFeasible
  have hy_feas := hy_opt.isIneqDualFeasible
  let S : ℝ := ∑ v : V, x_star v
  have ⟨X₀, hX₀⟩ := h𝓡
  have hS_ge_one : 1 ≤ S := by
    have h1 : (1 : ℝ) ≤ setMass x_star X₀ := by
      simpa [b, hmulVec] using hx_feas.le_mulVec ⟨X₀, hX₀⟩
    have h2 : setMass x_star X₀ ≤ S :=
      Finset.sum_le_univ_sum_of_nonneg hx_feas.nonneg
    exact h1.trans h2
  have hS_pos : 0 < S := zero_lt_one.trans_le hS_ge_one
  let ν : V → ℝ := fun v ↦ x_star v / S
  have hν_prob : IsProbDist ν := by
    rw [isProbDist_iff]
    refine ⟨fun v ↦ div_nonneg (hx_feas.nonneg v) hS_pos.le, ?_⟩
    dsimp only [ν]
    rw [← Finset.sum_div]
    exact div_self hS_pos.ne'
  have hν_min : 1 / S ≤ minFamilyMass 𝓡 h𝓡 ν := by
    rw [le_minFamilyMass_iff]
    intro X hX
    have hX_ge : (1 : ℝ) ≤ setMass x_star X := by
      simpa [b, hmulVec] using hx_feas.le_mulVec ⟨X, hX⟩
    have hν_X : setMass ν X = setMass x_star X / S := by
      simp [ν, setMass_apply, ← Finset.sum_div]
    rw [hν_X]
    exact div_le_div_of_nonneg_right hX_ge hS_pos.le
  have hinv_le_δ : 1 / S ≤ δ :=
    hν_min.trans (le_minimaxCliqueMass_of_isProbDist h𝓡 hν_prob)
  have hprimal_ge_one : 1 ≤ c ⬝ᵥ x_star := by
    have hmul_ge : 1 ≤ δ * S := (div_le_iff₀ hS_pos).mp hinv_le_δ
    have hc_dot : c ⬝ᵥ x_star = δ * S := by
      simp [c, S, dotProduct, ← Finset.mul_sum]
    rwa [hc_dot]
  let M : ℝ := ∑ X : 𝓡, y_star X
  have hM_eq : b ⬝ᵥ y_star = M := by simp [b, M, dotProduct]
  have hM_ge_one : 1 ≤ M := by linarith
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge_one
  let μ : 𝓡 → ℝ := fun X ↦ y_star X / M
  refine ⟨μ, ?_, fun v ↦ ?_⟩
  · rw [isProbDist_iff]
    refine ⟨fun X ↦ div_nonneg (hy_feas.nonneg X) hM_pos.le, ?_⟩
    dsimp only [μ]
    rw [← Finset.sum_div]
    exact div_self hM_pos.ne'
  · have hload_div : vertexCliqueLoad μ v = vertexCliqueLoad y_star v / M := by
      rw [vertexCliqueLoad_apply, vertexCliqueLoad_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      split_ifs <;> simp [μ]
    have hstar_le : vertexCliqueLoad y_star v ≤ δ := by
      simpa [c, htrMulVec] using hy_feas.le v
    rw [hload_div, div_le_iff₀ hM_pos]
    calc
      vertexCliqueLoad y_star v ≤ δ := hstar_le
      _ = δ * 1 := (mul_one δ).symm
      _ ≤ δ * M := mul_le_mul_of_nonneg_left hM_ge_one hδ_nonneg

/-- Paired version of `exists_isProbDist_vertexCliqueLoad_le_minimaxCliqueMass` producing dual
probability distributions $\mu_1$ on $\mathcal{R}$ and $\mu_2$ on $\mathcal{B}$ bounded in vertex
load by $\delta(\mathcal{R})$ and $\delta(\mathcal{B})$. -/
theorem exists_pair_isProbDist_vertexCliqueLoad_le {V : Type*} [Fintype V] [Nonempty V]
    {𝓡 𝓑 : Finset (Finset V)} (h𝓡 : 𝓡.Nonempty) (h𝓑 : 𝓑.Nonempty)
    (hne₁ : ∀ X ∈ 𝓡, X.Nonempty) (hne₂ : ∀ Y ∈ 𝓑, Y.Nonempty) :
    ∃ (μ₁ : 𝓡 → ℝ) (μ₂ : 𝓑 → ℝ),
      IsProbDist μ₁ ∧ IsProbDist μ₂ ∧
      (∀ v : V, vertexCliqueLoad μ₁ v ≤ minimaxCliqueMass 𝓡 h𝓡) ∧
      (∀ v : V, vertexCliqueLoad μ₂ v ≤ minimaxCliqueMass 𝓑 h𝓑) := by
  obtain ⟨μ₁, hμ₁, hload₁⟩ := exists_isProbDist_vertexCliqueLoad_le_minimaxCliqueMass h𝓡 hne₁
  obtain ⟨μ₂, hμ₂, hload₂⟩ := exists_isProbDist_vertexCliqueLoad_le_minimaxCliqueMass h𝓑 hne₂
  exact ⟨μ₁, μ₂, hμ₁, hμ₂, hload₁, hload₂⟩

/-! ### 5. Double-counting moments and the two-family vertex-count bound -/

/-- If $\mu$ is a probability distribution on a family $\mathcal{R}$ of $k$-element subsets of a
finite vertex type $V$, then the sum of vertex loads over $V$ equals $k$. -/
theorem sum_vertexCliqueLoad_eq {V : Type*} [Fintype V] {𝓡 : Finset (Finset V)}
    {μ : 𝓡 → ℝ} (hμ : IsProbDist μ) {k : ℕ} (hk : ∀ X ∈ 𝓡, #X = k) :
    ∑ v : V, vertexCliqueLoad μ v = k := by
  classical
  calc
    (∑ v : V, vertexCliqueLoad μ v)
        = ∑ X : 𝓡, ∑ v : V, (if v ∈ X.1 then μ X else 0) := by
          simp_rw [vertexCliqueLoad_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs <;> rfl
    _ = ∑ X : 𝓡, (#X.1 : ℝ) * μ X := by
          refine Finset.sum_congr rfl fun X _ ↦ ?_
          simp
    _ = ∑ X : 𝓡, (k : ℝ) * μ X := by
          refine Finset.sum_congr rfl fun X _ ↦ ?_
          rw [hk X.1 X.2]
    _ = (k : ℝ) * ∑ X : 𝓡, μ X := (Finset.mul_sum _ _ _).symm
    _ = k := by rw [hμ.sum_eq_one, mul_one]

/-- For probability distributions $\mu_1$ on a family $\mathcal{R}$ of `H₁`-cliques and $\mu_2$ on
a family $\mathcal{B}$ of `H₂`-cliques in edge-disjoint simple graphs `H₁` and `H₂`, the inner
product of vertex loads over $V$ is at most $1$. -/
theorem sum_mul_vertexCliqueLoad_le_one_of_disjoint {V : Type*} [Fintype V]
    {H₁ H₂ : SimpleGraph V} (hdisj : Disjoint H₁ H₂) {𝓡 𝓑 : Finset (Finset V)}
    (hcliq₁ : ∀ X ∈ 𝓡, H₁.IsClique X) (hcliq₂ : ∀ Y ∈ 𝓑, H₂.IsClique Y)
    {μ₁ : 𝓡 → ℝ} {μ₂ : 𝓑 → ℝ} (hμ₁ : IsProbDist μ₁) (hμ₂ : IsProbDist μ₂) :
    ∑ v : V, vertexCliqueLoad μ₁ v * vertexCliqueLoad μ₂ v ≤ 1 := by
  classical
  have hinter_le : ∀ (X : 𝓡) (Y : 𝓑), (#(X.1 ∩ Y.1) : ℝ) ≤ 1 := fun X Y ↦ by
    have hcard : #(X.1 ∩ Y.1) ≤ 1 := Finset.card_le_one.mpr fun u hu w hw ↦ by
      by_contra huw
      obtain ⟨huX, huY⟩ := Finset.mem_inter.mp hu
      obtain ⟨hwX, hwY⟩ := Finset.mem_inter.mp hw
      have hadj₁ := hcliq₁ X.1 X.2 huX hwX huw
      have hadj₂ := hcliq₂ Y.1 Y.2 huY hwY huw
      exact SimpleGraph.disjoint_left.mp hdisj u w hadj₁ hadj₂
    exact_mod_cast hcard
  have hexpand : (∑ v : V, vertexCliqueLoad μ₁ v * vertexCliqueLoad μ₂ v) =
      ∑ X : 𝓡, ∑ Y : 𝓑, μ₁ X * μ₂ Y * (#(X.1 ∩ Y.1) : ℝ) := by
    calc
      (∑ v : V, vertexCliqueLoad μ₁ v * vertexCliqueLoad μ₂ v)
          = ∑ v : V, ∑ X : 𝓡, ∑ Y : 𝓑,
              (if v ∈ X.1 then μ₁ X else 0) * (if v ∈ Y.1 then μ₂ Y else 0) := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [vertexCliqueLoad_apply, vertexCliqueLoad_apply, Finset.sum_mul]
            refine Finset.sum_congr rfl fun X _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun Y _ ↦ ?_
            split_ifs <;> rfl
      _ = ∑ X : 𝓡, ∑ v : V, ∑ Y : 𝓑,
            (if v ∈ X.1 then μ₁ X else 0) * (if v ∈ Y.1 then μ₂ Y else 0) := by
            rw [Finset.sum_comm]
      _ = ∑ X : 𝓡, ∑ Y : 𝓑, ∑ v : V,
            (if v ∈ X.1 then μ₁ X else 0) * (if v ∈ Y.1 then μ₂ Y else 0) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ X : 𝓡, ∑ Y : 𝓑, μ₁ X * μ₂ Y * (#(X.1 ∩ Y.1) : ℝ) := by
            refine Finset.sum_congr rfl fun X _ ↦ Finset.sum_congr rfl fun Y _ ↦ ?_
            let Z : Finset V := X.1 ∩ Y.1
            have hterm : ∀ v : V,
                (if v ∈ X.1 then μ₁ X else 0) * (if v ∈ Y.1 then μ₂ Y else 0) =
                  if v ∈ Z then μ₁ X * μ₂ Y else 0 := fun v ↦ by
              by_cases hvX : v ∈ X.1 <;> by_cases hvY : v ∈ Y.1 <;> simp [Z, hvX, hvY]
            calc
              (∑ v : V, (if v ∈ X.1 then μ₁ X else 0) * (if v ∈ Y.1 then μ₂ Y else 0))
                  = ∑ v : V, if v ∈ Z then μ₁ X * μ₂ Y else 0 :=
                    Finset.sum_congr rfl fun v _ ↦ hterm v
              _ = (#Z : ℝ) * (μ₁ X * μ₂ Y) := by simp
              _ = μ₁ X * μ₂ Y * (#(X.1 ∩ Y.1) : ℝ) := mul_comm _ _
  rw [hexpand]
  calc
    (∑ X : 𝓡, ∑ Y : 𝓑, μ₁ X * μ₂ Y * (#(X.1 ∩ Y.1) : ℝ))
        ≤ ∑ X : 𝓡, ∑ Y : 𝓑, μ₁ X * μ₂ Y * 1 :=
          Finset.sum_le_sum fun X _ ↦ Finset.sum_le_sum fun Y _ ↦
            mul_le_mul_of_nonneg_left (hinter_le X Y)
              (mul_nonneg (hμ₁.nonneg X) (hμ₂.nonneg Y))
    _ = (∑ X : 𝓡, μ₁ X) * ∑ Y : 𝓑, μ₂ Y := by
          simp_rw [mul_one, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = 1 := by rw [hμ₁.sum_eq_one, hμ₂.sum_eq_one, one_mul]

/-- Lower bound on the vertex count $|V|$ in terms of upper bounds $\delta_1' \ge \delta_1$ and
$\delta_2' \ge \delta_2$ on the minimax clique masses of vertex-covering $k_1$-clique and
$k_2$-clique families ($k_1, k_2 \ge 1$) in edge-disjoint simple graphs `H₁` and `H₂`. -/
theorem card_ge_of_disjoint_cliqueFamilies {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {H₁ H₂ : SimpleGraph V} (hdisj : Disjoint H₁ H₂) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) {R B : V → Finset V}
    (hR : ∀ v, v ∈ R v ∧ H₁.IsNClique k₁ (R v))
    (hB : ∀ v, v ∈ B v ∧ H₂.IsNClique k₂ (B v)) {δ₁' δ₂' : ℝ}
    (hδ₁ : minimaxCliqueMass (Finset.univ.image R) (Finset.univ_nonempty.image R) ≤ δ₁')
    (hδ₂ : minimaxCliqueMass (Finset.univ.image B) (Finset.univ_nonempty.image B) ≤ δ₂') :
    (k₁ : ℝ) / δ₁' + (k₂ : ℝ) / δ₂' - 1 / (δ₁' * δ₂') ≤ (Fintype.card V : ℝ) := by
  let 𝓡 : Finset (Finset V) := Finset.univ.image R
  have hR_fam : 𝓡.Nonempty := Finset.univ_nonempty.image R
  let 𝓑 : Finset (Finset V) := Finset.univ.image B
  have hB_fam : 𝓑.Nonempty := Finset.univ_nonempty.image B
  have hR_card : ∀ X ∈ 𝓡, #X = k₁ := fun X hX ↦ by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hX; exact (hR v).2.card_eq
  have hB_card : ∀ Y ∈ 𝓑, #Y = k₂ := fun Y hY ↦ by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hY; exact (hB v).2.card_eq
  have hR_ne : ∀ X ∈ 𝓡, X.Nonempty := fun X hX ↦
    Finset.card_pos.mp (by rw [hR_card X hX]; omega)
  have hB_ne : ∀ Y ∈ 𝓑, Y.Nonempty := fun Y hY ↦
    Finset.card_pos.mp (by rw [hB_card Y hY]; omega)
  have hR_cliq : ∀ X ∈ 𝓡, H₁.IsClique X := fun X hX ↦ by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hX; exact (hR v).2.isClique
  have hB_cliq : ∀ Y ∈ 𝓑, H₂.IsClique Y := fun Y hY ↦ by
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hY; exact (hB v).2.isClique
  have hδ₁'_pos : 0 < δ₁' := (minimaxCliqueMass_pos hR_fam hk₁ hR_card).trans_le hδ₁
  have hδ₂'_pos : 0 < δ₂' := (minimaxCliqueMass_pos hB_fam hk₂ hB_card).trans_le hδ₂
  obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hload₁, hload₂⟩ :=
    exists_pair_isProbDist_vertexCliqueLoad_le hR_fam hB_fam hR_ne hB_ne
  let α₁ : ℝ := 1 / δ₁'
  let α₂ : ℝ := 1 / δ₂'
  have hα₁_pos : 0 < α₁ := one_div_pos.mpr hδ₁'_pos
  have hα₂_pos : 0 < α₂ := one_div_pos.mpr hδ₂'_pos
  have hprod_nonneg :
      0 ≤ ∑ v : V, (1 - α₁ * vertexCliqueLoad μ₁ v) * (1 - α₂ * vertexCliqueLoad μ₂ v) := by
    refine Finset.sum_nonneg fun v _ ↦ mul_nonneg ?_ ?_
    · have hv₁ : vertexCliqueLoad μ₁ v ≤ δ₁' := (hload₁ v).trans hδ₁
      have hle₁ : α₁ * vertexCliqueLoad μ₁ v ≤ 1 := by
        calc
          α₁ * vertexCliqueLoad μ₁ v ≤ α₁ * δ₁' := mul_le_mul_of_nonneg_left hv₁ hα₁_pos.le
          _ = 1 := one_div_mul_cancel hδ₁'_pos.ne'
      linarith
    · have hv₂ : vertexCliqueLoad μ₂ v ≤ δ₂' := (hload₂ v).trans hδ₂
      have hle₂ : α₂ * vertexCliqueLoad μ₂ v ≤ 1 := by
        calc
          α₂ * vertexCliqueLoad μ₂ v ≤ α₂ * δ₂' := mul_le_mul_of_nonneg_left hv₂ hα₂_pos.le
          _ = 1 := one_div_mul_cancel hδ₂'_pos.ne'
      linarith
  have hexpand :
      (∑ v : V, (1 - α₁ * vertexCliqueLoad μ₁ v) * (1 - α₂ * vertexCliqueLoad μ₂ v)) =
        (Fintype.card V : ℝ) - α₁ * (∑ v : V, vertexCliqueLoad μ₁ v) -
          α₂ * (∑ v : V, vertexCliqueLoad μ₂ v) +
          α₁ * α₂ * ∑ v : V, vertexCliqueLoad μ₁ v * vertexCliqueLoad μ₂ v := by
    have hpt : ∀ v : V,
        (1 - α₁ * vertexCliqueLoad μ₁ v) * (1 - α₂ * vertexCliqueLoad μ₂ v) =
          (1 : ℝ) - α₁ * vertexCliqueLoad μ₁ v - α₂ * vertexCliqueLoad μ₂ v +
            α₁ * α₂ * (vertexCliqueLoad μ₁ v * vertexCliqueLoad μ₂ v) := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
  rw [hexpand, sum_vertexCliqueLoad_eq hμ₁ hR_card, sum_vertexCliqueLoad_eq hμ₂ hB_card]
    at hprod_nonneg
  have hcross : α₁ * α₂ * (∑ v : V, vertexCliqueLoad μ₁ v * vertexCliqueLoad μ₂ v) ≤ α₁ * α₂ := by
    calc
      α₁ * α₂ * (∑ v : V, vertexCliqueLoad μ₁ v * vertexCliqueLoad μ₂ v)
          ≤ α₁ * α₂ * 1 :=
            mul_le_mul_of_nonneg_left
              (sum_mul_vertexCliqueLoad_le_one_of_disjoint hdisj hR_cliq hB_cliq hμ₁ hμ₂)
              (mul_nonneg hα₁_pos.le hα₂_pos.le)
      _ = α₁ * α₂ := mul_one _
  have hgoal_eq :
      (k₁ : ℝ) / δ₁' + (k₂ : ℝ) / δ₂' - 1 / (δ₁' * δ₂') =
        α₁ * k₁ + α₂ * k₂ - α₁ * α₂ := by
    dsimp only [α₁, α₂]
    ring
  rw [hgoal_eq]
  linarith

end DualCliqueLoad

/-! ### 6. Multilinear unit-cube inequality -/

section MultilinearBound

private def multilinearPairExpr {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2), x p.1 * x p.2) -
    (∑ i : Fin m, x i) + 1

private lemma multilinearPairExpr_update {m : ℕ} (x : Fin m → ℝ) (i₀ : Fin m) (t : ℝ) :
    multilinearPairExpr (Function.update x i₀ t) =
      (1 - t) * multilinearPairExpr (Function.update x i₀ 0) +
        t * multilinearPairExpr (Function.update x i₀ 1) := by
  have hpair : ∀ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2),
      Function.update x i₀ t p.1 * Function.update x i₀ t p.2 =
        (1 - t) * (Function.update x i₀ 0 p.1 * Function.update x i₀ 0 p.2) +
          t * (Function.update x i₀ 1 p.1 * Function.update x i₀ 1 p.2) := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : p.1 ≠ p.2 := hlt.ne
    by_cases hp1 : p.1 = i₀
    · have hp2 : p.2 ≠ i₀ := hp1 ▸ hne.symm
      simp [hp1, hp2]
    · by_cases hp2 : p.2 = i₀
      · simp [hp1, hp2]
        ring
      · simp [hp1, hp2]
        ring
  have hlin : ∀ i : Fin m,
      Function.update x i₀ t i =
        (1 - t) * Function.update x i₀ 0 i + t * Function.update x i₀ 1 i := fun i ↦ by
    by_cases hi : i = i₀
    · simp [hi]
    · simp [hi]
      ring
  dsimp only [multilinearPairExpr]
  rw [Finset.sum_congr rfl hpair, Finset.sum_congr rfl fun i _ ↦ hlin i,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  ring

private lemma multilinearPairExpr_nonneg_of_zero_or_one {m : ℕ} {x : Fin m → ℝ}
    (h01 : ∀ i, x i = 0 ∨ x i = 1) :
    0 ≤ multilinearPairExpr x := by
  let S : Finset (Fin m) := Finset.univ.filter (fun i ↦ x i = 1)
  let s : ℕ := #S
  have hx_sq : ∀ i : Fin m, x i * x i = x i := fun i ↦ by
    rcases h01 i with h0 | h1
    · simp [h0]
    · simp [h1]
  have hsum_x : (∑ i : Fin m, x i) = s := by
    have hx_ite : ∀ i : Fin m, x i = if i ∈ S then (1 : ℝ) else 0 := fun i ↦ by
      rcases h01 i with h0 | h1
      · simp [S, h0]
      · simp [S, h1]
    calc
      (∑ i : Fin m, x i) = ∑ i : Fin m, if i ∈ S then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ hx_ite i
      _ = s := by simp [s]
  have hswap :
      (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.2 < p.1), x p.1 * x p.2) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2), x p.1 * x p.2 := by
    refine Finset.sum_equiv (Equiv.prodComm (Fin m) (Fin m)) (fun p ↦ by simp) fun p _ ↦ ?_
    exact mul_comm (x p.1) (x p.2)
  have hsq_decomp :
      (∑ i : Fin m, x i) ^ 2 =
        2 * (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2), x p.1 * x p.2) +
          ∑ i : Fin m, x i := by
    have hprod_sum :
        (∑ i : Fin m, x i) ^ 2 = ∑ p : Fin m × Fin m, x p.1 * x p.2 := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      rfl
    have hsplit : ∀ p : Fin m × Fin m,
        x p.1 * x p.2 =
          (if p.1 < p.2 then x p.1 * x p.2 else 0) +
            (if p.2 < p.1 then x p.1 * x p.2 else 0) +
            (if p.1 = p.2 then x p.1 * x p.2 else 0) := fun p ↦ by
      rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
      · simp [hlt, hlt.ne, asymm hlt]
      · simp [heq]
      · simp [hgt, hgt.ne', asymm hgt]
    have hdiag : (∑ p : Fin m × Fin m, if p.1 = p.2 then x p.1 * x p.2 else 0) =
        ∑ i : Fin m, x i := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [hx_sq i]
    rw [hprod_sum, Finset.sum_congr rfl fun p _ ↦ hsplit p, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, hswap, hdiag]
    ring
  have htwo_expr : 2 * multilinearPairExpr x = ((s : ℝ) - 1) * ((s : ℝ) - 2) := by
    dsimp only [multilinearPairExpr]
    rw [hsum_x] at hsq_decomp ⊢
    linarith
  have hprod_nonneg : 0 ≤ ((s : ℝ) - 1) * ((s : ℝ) - 2) := by
    rcases s with _ | _ | s'
    · norm_num
    · norm_num
    · push_cast
      have hs' : (0 : ℝ) ≤ s' := Nat.cast_nonneg s'
      nlinarith
  linarith

private lemma multilinearPairExpr_nonneg_aux {m : ℕ} :
    ∀ (c : ℕ) {x : Fin m → ℝ},
      #(Finset.univ.filter (fun i : Fin m ↦ x i ≠ 0 ∧ x i ≠ 1)) = c →
      (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) →
      0 ≤ multilinearPairExpr x
  | 0, x, hc, _ => by
    apply multilinearPairExpr_nonneg_of_zero_or_one
    intro i
    have hempty : Finset.univ.filter (fun j : Fin m ↦ x j ≠ 0 ∧ x j ≠ 1) = ∅ :=
      Finset.card_eq_zero.mp hc
    have hnot : ¬ (x i ≠ 0 ∧ x i ≠ 1) := fun h ↦ by
      have hmem : i ∈ Finset.univ.filter (fun j : Fin m ↦ x j ≠ 0 ∧ x j ≠ 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty i hmem
    tauto
  | c + 1, x, hc, hx => by
    have hne : (Finset.univ.filter (fun j : Fin m ↦ x j ≠ 0 ∧ x j ≠ 1)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀⟩ := hne
    have hfilt : ∀ (b : ℝ), (b = 0 ∨ b = 1) →
        Finset.univ.filter (fun j : Fin m ↦
          Function.update x i₀ b j ≠ 0 ∧ Function.update x i₀ b j ≠ 1) =
          (Finset.univ.filter (fun j : Fin m ↦ x j ≠ 0 ∧ x j ≠ 1)).erase i₀ := fun b hb ↦ by
      ext j
      by_cases hj : j = i₀
      · subst hj; rcases hb with rfl | rfl <;> simp
      · simp [hj]
    have hmem : ∀ (b : ℝ), b ∈ Set.Icc (0 : ℝ) 1 → ∀ j,
        Function.update x i₀ b j ∈ Set.Icc (0 : ℝ) 1 := fun b hb j ↦ by
      by_cases hj : j = i₀
      · subst hj; simpa using hb
      · simpa [hj] using hx j
    have hcard₀ : #(Finset.univ.filter (fun j : Fin m ↦
        Function.update x i₀ 0 j ≠ 0 ∧ Function.update x i₀ 0 j ≠ 1)) = c := by
      rw [hfilt 0 (Or.inl rfl), Finset.card_erase_of_mem hi₀, hc]; rfl
    have hcard₁ : #(Finset.univ.filter (fun j : Fin m ↦
        Function.update x i₀ 1 j ≠ 0 ∧ Function.update x i₀ 1 j ≠ 1)) = c := by
      rw [hfilt 1 (Or.inr rfl), Finset.card_erase_of_mem hi₀, hc]; rfl
    have h0_nn := multilinearPairExpr_nonneg_aux c hcard₀ (hmem 0 ⟨le_rfl, zero_le_one⟩)
    have h1_nn := multilinearPairExpr_nonneg_aux c hcard₁ (hmem 1 ⟨zero_le_one, le_rfl⟩)
    have hupd := multilinearPairExpr_update x i₀ (x i₀)
    rw [Function.update_eq_self] at hupd
    rw [hupd]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hx i₀).2) h0_nn)
      (mul_nonneg (hx i₀).1 h1_nn)

/-- For any tuple $x : \mathrm{Fin}\,m \to [0, 1]$, the quadratic symmetric expression
$\sum_{i < j} x_i x_j - \sum_i x_i + 1$ is nonnegative. -/
theorem sum_lt_mul_sub_sum_add_one_nonneg {m : ℕ} {x : Fin m → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 < p.2), x p.1 * x p.2) -
      (∑ i : Fin m, x i) + 1 :=
  multilinearPairExpr_nonneg_aux _ rfl hx

end MultilinearBound

end Papers.arxiv_2604_20962
