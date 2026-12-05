module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyun-Young Park, Si-Hyeon Lee, "Optimal
   Regret Exponents for Bayesian Statistical Decision Problems", arXiv:2606.08895 (v1),
   https://arxiv.org/abs/2606.08895, DOI: https://doi.org/10.1109/LSP.2026.3715442. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Bottleneck
public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2606_08895.Defs

import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Regret Support Hypergraph, $\ell$-Incompatible Subsets, and Bottleneck Reduction

This module formalizes Section III-D (Hypergraph Transversals and the Bottleneck Theorem), the
combinatorial and hypergraph definitions and remarks of Section IV (Main Result, Recovery of
Previous Results, and Application to List Hypothesis Testing), and the pointwise bottleneck
reduction steps of Section V of Hyun-Young Park and Si-Hyeon Lee, *"Optimal Regret Exponents for
Bayesian Statistical Decision Problems"* (`arXiv:2606.08895v1`).

## Main declarations

- `Papers.arxiv_2606_08895.bottleneck_theorem`:
  Theorem 1 (, `main.tex:179–185`), Edmonds–Fulkerson bottleneck
  duality on finite hypergraphs.
- `Papers.arxiv_2606_08895.IsIncompatible`, `Papers.arxiv_2606_08895.IsMinIncompatible`,
  `Papers.arxiv_2606_08895.incompatibleFinsets`,
  `Papers.arxiv_2606_08895.minIncompatibleFinsets`:
  Definition 3 (`main.tex:193–195`), $\ell$-incompatible subsets $T \subseteq \mathcal{H}$,
  $\tilde{\mathcal{T}}_\ell$, and minimal $\ell$-incompatible subsets $\mathcal{T}_\ell$.
- `Papers.arxiv_2606_08895.regretSupport`, `Papers.arxiv_2606_08895.regretSupportFinset`,
  `Papers.arxiv_2606_08895.regretSupportCollection`,
  `Papers.arxiv_2606_08895.regretHypergraph`:
  Equations (9)–(11) (, ,
  `main.tex:202–210`), regret support $S_\ell(a)$, collection $\mathcal{S}_\ell$, and hypergraph
  $G_\ell = (\mathcal{H}, \mathcal{S}_\ell)$.
- `Papers.arxiv_2606_08895.isIncompatible_iff_isVertexCover_regretHypergraph`,
  `Papers.arxiv_2606_08895.isMinIncompatible_iff_isMinimalVertexCover_regretHypergraph`,
  `Papers.arxiv_2606_08895.incompatibleFinsets_eq_vertexCoversFinset`,
  `Papers.arxiv_2606_08895.minIncompatibleFinsets_eq_minimalVertexCoversFinset`:
  Equation (12) (`main.tex:214`), $\tilde{\mathcal{T}}_\ell = \tilde{\mathcal{T}}(G_\ell)$ and
  $\mathcal{T}_\ell = \mathcal{T}(G_\ell)$.
- `Papers.arxiv_2606_08895.exists_optimal_action_of_not_isIncompatible_univ`,
  `Papers.arxiv_2606_08895.optBayesRisk_regretLoss_eq_zero_of_not_isIncompatible_univ`,
  `Papers.arxiv_2606_08895.not_isIncompatible_singleton`,
  `Papers.arxiv_2606_08895.two_le_card_of_mem_minIncompatibleFinsets`:
  Remark 1 (`main.tex:220–224`) and Remark 2 (`main.tex:225–227`).
- `Papers.arxiv_2606_08895.minIncompatibleFinsets_htLoss`,
  `Papers.arxiv_2606_08895.minIncompatibleFinsets_heLoss`,
  `Papers.arxiv_2606_08895.ListAction`, `Papers.arxiv_2606_08895.listHtLoss`,
  `Papers.arxiv_2606_08895.minIncompatibleFinsets_listHtLoss`:
  Sections IV-A & IV-B (`main.tex:240–257`), minimal incompatible families for hypothesis testing,
  hypothesis exclusion, and list hypothesis testing.
- `Papers.arxiv_2606_08895.minPosRegret`, `Papers.arxiv_2606_08895.maxPosRegret`,
  `Papers.arxiv_2606_08895.sInf_sSup_regretSupport_eq_sSup_sInf_minIncompatibleFinsets`:
  Section V (`main.tex:290–320`), positive regret bounds $0 < m \le M$ and pointwise bottleneck
  duality on $G_\ell$.
-/

@[expose] public section

namespace Papers.arxiv_2606_08895

open MeasureTheory Real Set
open scoped ENNReal NNReal BigOperators Hypergraph

/-! ### Section III-D: Hypergraph Transversals and the Bottleneck Theorem -/

section BottleneckTheorem

variable {V : Type*}

/-- **Bottleneck Theorem (Theorem 1, , `main.tex:179–185`;
Edmonds and Fulkerson 1970).** Let $G = (\mathcal{V}, \mathcal{E})$ be a hypergraph on a finite
vertex set $\mathcal{V}$ with $\mathcal{E} \subset 2^{\mathcal{V}} \setminus \{\emptyset\}$ and
$\mathcal{E} \neq \emptyset$. Then for every function $f : \mathcal{V} \to \mathbb{R}$,
$\min_{E \in \mathcal{E}} \max_{v \in E} f(v) = \max_{T \in \mathcal{T}(G)} \min_{v \in T} f(v)$. -/
theorem bottleneck_theorem [Fintype V] (G : Hypergraph V)
    (hne : G.HasNonemptyEdges) (hE : E(G).Nonempty) (f : V → ℝ) :
    sInf ((fun E : Set V ↦ sSup (f '' E)) '' E(G)) =
      sSup ((fun T : Finset V ↦ sInf (f '' (T : Set V))) ''
        (G.minimalVertexCoversFinset : Set (Finset V))) :=
  G.sInf_sSup_edgeSet_eq_sSup_sInf_minimalVertexCoversFinset hne hE f

end BottleneckTheorem

/-! ### Section IV: $\ell$-Incompatible Subsets and the Regret Support Hypergraph -/

section IncompatibleAndRegretHypergraph

variable {H A X : Type*}

/-- **$\ell$-incompatible subset of states (Definition 3, `main.tex:193–195`).** A subset
$T \subseteq \mathcal{H}$ is *$\ell$-incompatible* if no action $a \in \mathcal{A}$ simultaneously
attains the minimum loss $\ell^*(h)$ for all states $h \in T$. -/
def IsIncompatible (ℓ : H → A → ℝ) (T : Set H) : Prop :=
  ∀ a : A, ¬ ∀ h ∈ T, ℓ h a = minLoss ℓ h

lemma isIncompatible_def (ℓ : H → A → ℝ) (T : Set H) :
    IsIncompatible ℓ T ↔ ∀ a : A, ¬ ∀ h ∈ T, ℓ h a = minLoss ℓ h := Iff.rfl

/-- Characterization of `IsIncompatible` via existence of a state $h \in T$ with
$\ell(h, a) \neq \ell^*(h)$ for each action $a \in \mathcal{A}$. -/
@[grind =]
theorem isIncompatible_iff_forall_exists_ne_minLoss {ℓ : H → A → ℝ} {T : Set H} :
    IsIncompatible ℓ T ↔ ∀ a : A, ∃ h ∈ T, ℓ h a ≠ minLoss ℓ h := by
  rw [isIncompatible_def]
  exact forall_congr' fun a ↦ by push Not; rfl

/-- **Zero-regret characterization of $\ell$-incompatibility (`main.tex:196`).** On a finite action
space $\mathcal{A}$, a subset $T \subseteq \mathcal{H}$ is $\ell$-incompatible if and only if every
action $a \in \mathcal{A}$ incurs strictly positive regret $\ell^{\mathrm{reg}}(h, a) > 0$ on at
least one state $h \in T$. -/
theorem isIncompatible_iff_forall_exists_regretLoss_pos [Finite A] {ℓ : H → A → ℝ} {T : Set H} :
    IsIncompatible ℓ T ↔ ∀ a : A, ∃ h ∈ T, 0 < regretLoss ℓ h a := by
  rw [isIncompatible_iff_forall_exists_ne_minLoss]
  exact forall_congr' fun a ↦ exists_congr fun h ↦
    and_congr_right fun _ ↦ (regretLoss_pos_iff ℓ h a).symm

/-- Upward closure of $\ell$-incompatibility under set inclusion. -/
theorem IsIncompatible.mono {ℓ : H → A → ℝ} {T₁ T₂ : Set H}
    (hT₁ : IsIncompatible ℓ T₁) (hsub : T₁ ⊆ T₂) : IsIncompatible ℓ T₂ := by
  rw [isIncompatible_iff_forall_exists_ne_minLoss] at hT₁ ⊢
  intro a
  obtain ⟨h, hhT₁, hne⟩ := hT₁ a
  exact ⟨h, hsub hhT₁, hne⟩

/-- An *inclusion-minimal $\ell$-incompatible subset* of states ($T \in \mathcal{T}_\ell =
\mathrm{Min}(\tilde{\mathcal{T}}_\ell)$, Definition 3, `main.tex:195`). -/
def IsMinIncompatible (ℓ : H → A → ℝ) (T : Set H) : Prop :=
  Minimal (IsIncompatible ℓ) T

lemma isMinIncompatible_def (ℓ : H → A → ℝ) (T : Set H) :
    IsMinIncompatible ℓ T ↔ Minimal (IsIncompatible ℓ) T := Iff.rfl

theorem isMinIncompatible_iff {ℓ : H → A → ℝ} {T : Set H} :
    IsMinIncompatible ℓ T ↔
      IsIncompatible ℓ T ∧ ∀ ⦃T'⦄, IsIncompatible ℓ T' → T' ⊆ T → T = T' :=
  minimal_subset_iff

/-- The finite collection $\tilde{\mathcal{T}}_\ell$ of all $\ell$-incompatible subsets of a finite
state space $\mathcal{H}$ (Definition 3, `main.tex:195`). -/
noncomputable def incompatibleFinsets [Fintype H] (ℓ : H → A → ℝ) : Finset (Finset H) :=
  @Finset.filter (Finset H) (fun T ↦ IsIncompatible ℓ (T : Set H))
    (Classical.decPred _) Finset.univ

lemma incompatibleFinsets_def [Fintype H] (ℓ : H → A → ℝ) :
    incompatibleFinsets ℓ =
      @Finset.filter (Finset H) (fun T ↦ IsIncompatible ℓ (T : Set H))
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_incompatibleFinsets_iff [Fintype H] {ℓ : H → A → ℝ} {T : Finset H} :
    T ∈ incompatibleFinsets ℓ ↔ IsIncompatible ℓ (T : Set H) := by
  simp [incompatibleFinsets_def, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- The finite collection $\mathcal{T}_\ell := \mathrm{Min}(\tilde{\mathcal{T}}_\ell)$ of all
inclusion-minimal $\ell$-incompatible subsets of a finite state space $\mathcal{H}$
(Definition 3, `main.tex:195`). -/
noncomputable def minIncompatibleFinsets [Fintype H] (ℓ : H → A → ℝ) : Finset (Finset H) :=
  @Finset.filter (Finset H) (fun T ↦ IsMinIncompatible ℓ (T : Set H))
    (Classical.decPred _) Finset.univ

lemma minIncompatibleFinsets_def [Fintype H] (ℓ : H → A → ℝ) :
    minIncompatibleFinsets ℓ =
      @Finset.filter (Finset H) (fun T ↦ IsMinIncompatible ℓ (T : Set H))
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_minIncompatibleFinsets_iff [Fintype H] {ℓ : H → A → ℝ} {T : Finset H} :
    T ∈ minIncompatibleFinsets ℓ ↔ IsMinIncompatible ℓ (T : Set H) := by
  simp [minIncompatibleFinsets_def, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- **Regret support of an action (Equation (9), , `main.tex:202`).**
$S_\ell(a) := \{h \in \mathcal{H} : \ell^{\mathrm{reg}}(h, a) > 0\}$. -/
def regretSupport (ℓ : H → A → ℝ) (a : A) : Set H :=
  {h : H | 0 < regretLoss ℓ h a}

lemma regretSupport_def (ℓ : H → A → ℝ) (a : A) :
    regretSupport ℓ a = {h : H | 0 < regretLoss ℓ h a} := rfl

@[simp, grind =]
theorem mem_regretSupport_iff {ℓ : H → A → ℝ} {a : A} {h : H} :
    h ∈ regretSupport ℓ a ↔ 0 < regretLoss ℓ h a := Iff.rfl

/-- The regret support $S_\ell(a)$ as a `Finset H` on a finite state space $\mathcal{H}$. -/
noncomputable def regretSupportFinset [Fintype H] (ℓ : H → A → ℝ) (a : A) : Finset H :=
  @Finset.filter H (fun h ↦ 0 < regretLoss ℓ h a) (Classical.decPred _) Finset.univ

lemma regretSupportFinset_def [Fintype H] (ℓ : H → A → ℝ) (a : A) :
    regretSupportFinset ℓ a =
      @Finset.filter H (fun h ↦ 0 < regretLoss ℓ h a) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
theorem mem_regretSupportFinset_iff [Fintype H] {ℓ : H → A → ℝ} {a : A} {h : H} :
    h ∈ regretSupportFinset ℓ a ↔ 0 < regretLoss ℓ h a := by
  simp [regretSupportFinset_def, @Finset.mem_filter _ _ (Classical.decPred _)]

@[simp]
theorem coe_regretSupportFinset [Fintype H] (ℓ : H → A → ℝ) (a : A) :
    (regretSupportFinset ℓ a : Set H) = regretSupport ℓ a := by
  ext h
  simp

/-- **Collection of regret supports (Equation (10), ,
`main.tex:206`).** $\mathcal{S}_\ell := \{S_\ell(a) : a \in \mathcal{A}\}$. -/
def regretSupportCollection (ℓ : H → A → ℝ) : Set (Set H) :=
  regretSupport ℓ '' Set.univ

lemma regretSupportCollection_def (ℓ : H → A → ℝ) :
    regretSupportCollection ℓ = regretSupport ℓ '' Set.univ := rfl

@[simp, grind =]
theorem mem_regretSupportCollection_iff {ℓ : H → A → ℝ} {S : Set H} :
    S ∈ regretSupportCollection ℓ ↔ ∃ a : A, regretSupport ℓ a = S := by
  simp [regretSupportCollection_def]

/-- **Regret support hypergraph (Equation (11), `main.tex:210`).**
$G_\ell := (\mathcal{H}, \mathcal{S}_\ell)$. -/
def regretHypergraph (ℓ : H → A → ℝ) : Hypergraph H where
  vertexSet := Set.univ
  edgeSet := regretSupportCollection ℓ
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

@[simp]
theorem regretHypergraph_vertexSet (ℓ : H → A → ℝ) :
    V(regretHypergraph ℓ) = Set.univ := rfl

@[simp]
theorem regretHypergraph_edgeSet (ℓ : H → A → ℝ) :
    E(regretHypergraph ℓ) = regretSupportCollection ℓ := rfl

/-- **Transversal characterization of $\ell$-incompatible sets (Equation (12),
`main.tex:212–215`).** A subset $T \subseteq \mathcal{H}$ is $\ell$-incompatible if and only if
$T$ is a transversal (vertex cover) of the regret support hypergraph $G_\ell$. -/
theorem isIncompatible_iff_isVertexCover_regretHypergraph [Finite A]
    {ℓ : H → A → ℝ} {T : Set H} :
    IsIncompatible ℓ T ↔ (regretHypergraph ℓ).IsVertexCover T := by
  rw [isIncompatible_iff_forall_exists_regretLoss_pos, Hypergraph.isVertexCover_iff,
    regretHypergraph_edgeSet]
  constructor
  · rintro hT _ ⟨a, -, rfl⟩
    obtain ⟨h, hhT, hpos⟩ := hT a
    exact ⟨h, hpos, hhT⟩
  · intro hcov a
    obtain ⟨h, hpos, hhT⟩ := hcov (regretSupport ℓ a) ⟨a, Set.mem_univ a, rfl⟩
    exact ⟨h, hhT, hpos⟩

/-- **Minimal-transversal characterization of minimal $\ell$-incompatible sets (Equation (12),
`main.tex:214`).** A subset $T \subseteq \mathcal{H}$ is an inclusion-minimal $\ell$-incompatible
subset if and only if $T$ is an inclusion-minimal transversal of $G_\ell$. -/
theorem isMinIncompatible_iff_isMinimalVertexCover_regretHypergraph [Finite A]
    {ℓ : H → A → ℝ} {T : Set H} :
    IsMinIncompatible ℓ T ↔ (regretHypergraph ℓ).IsMinimalVertexCover T := by
  simp only [isMinIncompatible_iff, Hypergraph.isMinimalVertexCover_iff,
    isIncompatible_iff_isVertexCover_regretHypergraph]

/-- **Equality of transversal families $\tilde{\mathcal{T}}_\ell = \tilde{\mathcal{T}}(G_\ell)$
(Equation (12), `main.tex:214`).** -/
theorem incompatibleFinsets_eq_vertexCoversFinset [Fintype H] [Finite A] (ℓ : H → A → ℝ) :
    incompatibleFinsets ℓ = (regretHypergraph ℓ).vertexCoversFinset := by
  ext T
  simp [isIncompatible_iff_isVertexCover_regretHypergraph]

/-- **Equality of minimal-transversal families $\mathcal{T}_\ell = \mathcal{T}(G_\ell)$
(Equation (12), `main.tex:214`).** -/
theorem minIncompatibleFinsets_eq_minimalVertexCoversFinset [Fintype H] [Finite A]
    (ℓ : H → A → ℝ) :
    minIncompatibleFinsets ℓ = (regretHypergraph ℓ).minimalVertexCoversFinset := by
  ext T
  simp [isMinIncompatible_iff_isMinimalVertexCover_regretHypergraph]

/-- **Remark 1 (`main.tex:220–224`, existence of a globally optimal action).** If $\mathcal{H}$
itself is not $\ell$-incompatible, then there exists an action $a^* \in \mathcal{A}$ such that
$\ell(h, a^*) = \ell^*(h)$ (equivalently $\ell^{\mathrm{reg}}(h, a^*) = 0$) for every
$h \in \mathcal{H}$. -/
theorem exists_optimal_action_of_not_isIncompatible_univ {ℓ : H → A → ℝ}
    (hnot : ¬ IsIncompatible ℓ Set.univ) :
    ∃ aStar : A, ∀ h : H, ℓ h aStar = minLoss ℓ h ∧ regretLoss ℓ h aStar = 0 := by
  rw [isIncompatible_def] at hnot
  push Not at hnot
  obtain ⟨aStar, haStar⟩ := hnot
  exact ⟨aStar, fun h ↦ ⟨haStar h (Set.mem_univ h),
    (regretLoss_eq_zero_iff ℓ h aStar).mpr (haStar h (Set.mem_univ h))⟩⟩

/-- **Remark 1 (`main.tex:221–224`, zero regret of the constant decision rule $f \equiv a^*$).**
If $\ell(h, a^*) = \ell^*(h)$ for every $h \in \mathcal{H}$, then the constant decision rule
$f \equiv a^*$ achieves zero Bayes regret $\mathbb{E}[\ell^{\mathrm{reg}}(H, f(X^n))] = 0$. -/
theorem bayesRisk_regretLoss_const_eq_zero [Fintype H] [MeasurableSpace X]
    (P : H → Measure X) (η : H → ℝ) (ℓ : H → A → ℝ) (n : ℕ)
    {aStar : A} (haStar : ∀ h : H, ℓ h aStar = minLoss ℓ h) :
    bayesRisk P η (regretLoss ℓ) n (fun _ : Fin n → X ↦ aStar) = 0 := by
  rw [bayesRisk_def]
  have hzero (h : H) : regretLoss ℓ h aStar = 0 :=
    (regretLoss_eq_zero_iff ℓ h aStar).mpr (haStar h)
  simp [hzero]

/-- **Remark 1 (`main.tex:221–224`, vanishing optimal Bayes regret when $\mathcal{H}$ is not
$\ell$-incompatible).** If $\mathcal{H}$ itself is not $\ell$-incompatible, then for every
$P$, $\eta \ge 0$, and $n \in \mathbb{N}$, the optimal Bayes regret satisfies
$R_n(P, \eta, \ell^{\mathrm{reg}}) = 0$. -/
theorem optBayesRisk_regretLoss_eq_zero_of_not_isIncompatible_univ
    [Fintype H] [Finite A] [Nonempty A] [MeasurableSpace X]
    (P : H → Measure X) [∀ h, IsProbabilityMeasure (P h)]
    {η : H → ℝ} (hη : ∀ h, 0 ≤ η h) {ℓ : H → A → ℝ}
    (hnot : ¬ IsIncompatible ℓ Set.univ) (n : ℕ) :
    optBayesRisk P η (regretLoss ℓ) n = 0 := by
  obtain ⟨aStar, haStar⟩ := exists_optimal_action_of_not_isIncompatible_univ hnot
  refine le_antisymm ?_ (optBayesRisk_regretLoss_nonneg P hη ℓ n)
  rw [optBayesRisk_def]
  let fConst : (Fin n → X) → A := fun _ ↦ aStar
  have hbdd : BddBelow (bayesRisk P η (regretLoss ℓ) n '' {f | IsDecisionRule n f}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    let μ := domMeasure P Finset.univ
    have hdom : ∀ h : H, P h ≪ μ := fun h ↦ absolutelyContinuous_domMeasure P (Finset.mem_univ h)
    rw [bayesRisk_eq_integral_sum_jointDensity P μ hdom η (regretLoss ℓ) n hf]
    exact integral_nonneg fun x ↦ Finset.sum_nonneg fun h _ ↦
      mul_nonneg (jointDensity_nonneg P μ (hη h) n x) (regretLoss_nonneg ℓ h (f x))
  calc
    sInf (bayesRisk P η (regretLoss ℓ) n '' {f | IsDecisionRule n f}) ≤
        bayesRisk P η (regretLoss ℓ) n fConst :=
      csInf_le hbdd ⟨fConst, isDecisionRule_const n aStar, rfl⟩
    _ = 0 := bayesRisk_regretLoss_const_eq_zero P η ℓ n fun h ↦ (haStar h).1

/-- The empty set $\emptyset$ is never $\ell$-incompatible on a nonempty action space. -/
theorem not_isIncompatible_empty [Nonempty A] (ℓ : H → A → ℝ) :
    ¬ IsIncompatible ℓ ∅ := by
  rw [isIncompatible_iff_forall_exists_ne_minLoss]
  push Not
  exact ⟨Classical.arbitrary A, fun h hh ↦ False.elim (Set.notMem_empty h hh)⟩

/-- **Remark 2 (`main.tex:225–227`).** No singleton subset $\{h\} \subseteq \mathcal{H}$ is
$\ell$-incompatible. -/
theorem not_isIncompatible_singleton [Finite A] [Nonempty A] (ℓ : H → A → ℝ) (h : H) :
    ¬ IsIncompatible ℓ {h} := by
  rw [isIncompatible_iff_forall_exists_ne_minLoss]
  push Not
  obtain ⟨a, ha⟩ := exists_eq_minLoss ℓ h
  refine ⟨a, fun h' hh' ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hh']
  exact ha

/-- Every $\ell$-incompatible finite subset $T \subseteq \mathcal{H}$ has cardinality at least
$2$. -/
theorem two_le_card_of_isIncompatible [Finite A] [Nonempty A] {ℓ : H → A → ℝ} {T : Finset H}
    (hT : IsIncompatible ℓ (T : Set H)) :
    2 ≤ T.card := by
  by_contra hlt
  interval_cases hcard : T.card
  · rw [Finset.card_eq_zero] at hcard
    subst hcard
    exact not_isIncompatible_empty ℓ (by simpa using hT)
  · obtain ⟨h, rfl⟩ := Finset.card_eq_one.mp hcard
    exact not_isIncompatible_singleton ℓ h (by simpa using hT)

/-- Every minimal $\ell$-incompatible subset $T \in \mathcal{T}_\ell$ has cardinality at least $2$
(and is in particular nonempty). -/
theorem two_le_card_of_mem_minIncompatibleFinsets [Fintype H] [Finite A] [Nonempty A]
    {ℓ : H → A → ℝ} {T : Finset H} (hT : T ∈ minIncompatibleFinsets ℓ) :
    2 ≤ T.card :=
  two_le_card_of_isIncompatible (mem_minIncompatibleFinsets_iff.mp hT).prop

theorem nonempty_of_mem_minIncompatibleFinsets [Fintype H] [Finite A] [Nonempty A]
    {ℓ : H → A → ℝ} {T : Finset H} (hT : T ∈ minIncompatibleFinsets ℓ) :
    T.Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le (by norm_num : 0 < 2)
    (two_le_card_of_mem_minIncompatibleFinsets hT))

end IncompatibleAndRegretHypergraph

/-! ### Section IV-A & IV-B: Incompatible Sets for Hypothesis Testing, Hypothesis Exclusion,
and List Hypothesis Testing -/

section SpecialDecisionProblems

variable {H : Type*}

/-- For symmetric multiple hypothesis testing $\ell_{\mathrm{HT}(\mathcal{H})}$, the regret support
of action $a \in \mathcal{H}$ is
$S_{\ell_{\mathrm{HT}}}(a) = \{h \in \mathcal{H} \mid h \neq a\}$. -/
@[simp]
theorem regretSupport_htLoss [Finite H] [DecidableEq H] (a : H) :
    regretSupport (htLoss (H := H)) a = {h : H | h ≠ a} := by
  ext h
  simp only [mem_regretSupport_iff, regretLoss_htLoss, htLoss_def]
  split_ifs with hne <;> simp [hne]

/-- **Incompatible sets for hypothesis testing (`main.tex:242`).** A finite subset
$T \subseteq \mathcal{H}$ is $\ell_{\mathrm{HT}(\mathcal{H})}$-incompatible if and only if
$|T| \ge 2$. -/
theorem isIncompatible_htLoss_iff [Finite H] [Nonempty H] [DecidableEq H] {T : Finset H} :
    IsIncompatible (htLoss (H := H)) (T : Set H) ↔ 2 ≤ T.card := by
  refine ⟨two_le_card_of_isIncompatible, fun hcard ↦ ?_⟩
  rw [isIncompatible_iff_forall_exists_regretLoss_pos]
  intro a
  have h1 : 1 < T.card := lt_of_lt_of_le (by norm_num) hcard
  obtain ⟨h, hhT, hne⟩ := Finset.exists_mem_ne h1 a
  refine ⟨h, hhT, ?_⟩
  rw [regretLoss_htLoss, htLoss_of_ne hne]
  exact zero_lt_one

/-- **Minimal incompatible sets for hypothesis testing (`main.tex:243`).**
$\mathcal{T}_{\ell_{\mathrm{HT}(\mathcal{H})}} = \binom{\mathcal{H}}{2}$. -/
theorem minIncompatibleFinsets_htLoss [Fintype H] [Nonempty H] [DecidableEq H] :
    minIncompatibleFinsets (htLoss (H := H)) = (Finset.univ : Finset H).powersetCard 2 := by
  ext T
  rw [mem_minIncompatibleFinsets_iff, Finset.mem_powersetCard, isMinIncompatible_iff]
  simp only [Finset.subset_univ, true_and]
  constructor
  · rintro ⟨hinc, hmin⟩
    have h2 : 2 ≤ T.card := isIncompatible_htLoss_iff.mp hinc
    obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq h2
    have hT'inc : IsIncompatible (htLoss (H := H)) (T' : Set H) :=
      isIncompatible_htLoss_iff.mpr (hT'card.symm ▸ le_rfl)
    have heq : (T : Set H) = (T' : Set H) := hmin hT'inc (Finset.coe_subset.mpr hT'sub)
    rw [Finset.coe_inj.mp heq, hT'card]
  · intro hcard
    refine ⟨isIncompatible_htLoss_iff.mpr (hcard ▸ le_rfl), fun T' hT'inc hT'sub ↦ ?_⟩
    let T'₀ : Finset H := (Set.toFinite T').toFinset
    have hT'₀ : (T'₀ : Set H) = T' := Set.Finite.coe_toFinset _
    have h2 : 2 ≤ T'₀.card := isIncompatible_htLoss_iff.mp (hT'₀.symm ▸ hT'inc)
    have hsub : T'₀ ⊆ T := Finset.coe_subset.mp (hT'₀.symm ▸ hT'sub)
    have heq_fin : T'₀ = T := Finset.eq_of_subset_of_card_le hsub (hcard ▸ h2)
    rw [← hT'₀, heq_fin]

/-- For hypothesis exclusion $\ell_{\mathrm{HE}(\mathcal{H})}$ on a state space with at least two
states, the regret support of action $a \in \mathcal{H}$ is the singleton
$S_{\ell_{\mathrm{HE}}}(a) = \{a\}$. -/
@[simp]
theorem regretSupport_heLoss [Finite H] [Nontrivial H] [DecidableEq H] (a : H) :
    regretSupport (heLoss (H := H)) a = {a} := by
  ext h
  simp only [mem_regretSupport_iff, regretLoss_heLoss, heLoss_def, Set.mem_singleton_iff]
  split_ifs with heq <;> simp [heq]

/-- **Incompatible sets for hypothesis exclusion (`main.tex:244`).** On a state space with at least
two states, $\mathcal{H}$ is the unique $\ell_{\mathrm{HE}(\mathcal{H})}$-incompatible subset. -/
theorem isIncompatible_heLoss_iff [Fintype H] [Nontrivial H] [DecidableEq H] {T : Finset H} :
    IsIncompatible (heLoss (H := H)) (T : Set H) ↔ T = Finset.univ := by
  rw [isIncompatible_iff_forall_exists_regretLoss_pos]
  constructor
  · intro hinc
    ext a
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨h, hhT, hpos⟩ := hinc a
    have hmem : h ∈ regretSupport (heLoss (H := H)) a := hpos
    rw [regretSupport_heLoss, Set.mem_singleton_iff] at hmem
    exact hmem ▸ hhT
  · rintro rfl a
    refine ⟨a, Finset.mem_univ a, ?_⟩
    rw [regretLoss_heLoss, heLoss_self]
    exact zero_lt_one

/-- **Minimal incompatible sets for hypothesis exclusion (`main.tex:244`).**
$\mathcal{T}_{\ell_{\mathrm{HE}(\mathcal{H})}} = \{\mathcal{H}\}$. -/
theorem minIncompatibleFinsets_heLoss [Fintype H] [Nontrivial H] [DecidableEq H] :
    minIncompatibleFinsets (heLoss (H := H)) = {Finset.univ} := by
  ext T
  rw [mem_minIncompatibleFinsets_iff, Finset.mem_singleton, isMinIncompatible_iff]
  constructor
  · rintro ⟨hinc, -⟩
    exact isIncompatible_heLoss_iff.mp hinc
  · rintro rfl
    refine ⟨isIncompatible_heLoss_iff.mpr rfl, fun T' hT'inc hT'sub ↦ ?_⟩
    let T'₀ : Finset H := (Set.toFinite T').toFinset
    have hT'₀ : (T'₀ : Set H) = T' := Set.Finite.coe_toFinset _
    have hT'₀_eq : T'₀ = Finset.univ := isIncompatible_heLoss_iff.mp (hT'₀.symm ▸ hT'inc)
    rw [← hT'₀, hT'₀_eq]

/-- The action space $\mathcal{A} = \binom{\mathcal{H}}{m}$ of candidate lists of size $m$ in list
hypothesis testing (Equation (14), `main.tex:251`). -/
abbrev ListAction (H : Type*) [Fintype H] (m : ℕ) : Type _ :=
  {a : Finset H // a ∈ (Finset.univ : Finset H).powersetCard m}

theorem nonempty_listAction [Fintype H] {m : ℕ} (hm : m ≤ Fintype.card H) :
    Nonempty (ListAction H m) := by
  obtain ⟨a, _, ha_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset H)) hm
  exact ⟨⟨a, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ a, ha_card⟩⟩⟩

/-- **List hypothesis testing loss function (Equation (14), `main.tex:251`).**
$\ell(h, a) := \mathbbm{1}(h \notin a)$ for $h \in \mathcal{H}$ and
$a \in \binom{\mathcal{H}}{m}$. -/
def listHtLoss [Fintype H] [DecidableEq H] (m : ℕ) (h : H) (a : ListAction H m) : ℝ :=
  if h ∉ a.1 then 1 else 0

lemma listHtLoss_def [Fintype H] [DecidableEq H] (m : ℕ) (h : H) (a : ListAction H m) :
    listHtLoss m h a = if h ∉ a.1 then 1 else 0 := rfl

theorem listHtLoss_nonneg [Fintype H] [DecidableEq H] (m : ℕ) (h : H) (a : ListAction H m) :
    0 ≤ listHtLoss m h a := by
  rw [listHtLoss_def]
  split_ifs <;> norm_num

/-- In list hypothesis testing with $1 \le m \le |\mathcal{H}|$, $\ell^*(h) = 0$ for every
$h \in \mathcal{H}$ (`main.tex:253`). -/
@[simp]
theorem minLoss_listHtLoss [Fintype H] [DecidableEq H] {m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m ≤ Fintype.card H) (h : H) :
    minLoss (listHtLoss (H := H) m) h = 0 := by
  have hsub : m - 1 ≤ ((Finset.univ : Finset H).erase h).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ h), Finset.card_univ]
    omega
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hsub
  have hh_notMem : h ∉ s := fun hmem ↦ Finset.notMem_erase h Finset.univ (hs_sub hmem)
  let a : ListAction H m := ⟨insert h s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
    rw [Finset.card_insert_of_notMem hh_notMem, hs_card]
    omega⟩⟩
  have hzero : listHtLoss m h a = 0 := by
    simp [listHtLoss_def, a]
  refine le_antisymm ?_ ?_
  · calc
      minLoss (listHtLoss (H := H) m) h ≤ listHtLoss m h a := minLoss_le (listHtLoss m) h a
      _ = 0 := hzero
  · refine le_csInf ⟨listHtLoss m h a, a, Set.mem_univ a, rfl⟩ ?_
    rintro _ ⟨b, -, rfl⟩
    exact listHtLoss_nonneg m h b

/-- In list hypothesis testing with $1 \le m \le |\mathcal{H}|$, $\ell^{\mathrm{reg}} = \ell$
(`main.tex:253`). -/
@[simp]
theorem regretLoss_listHtLoss [Fintype H] [DecidableEq H] {m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m ≤ Fintype.card H) :
    regretLoss (listHtLoss (H := H) m) = listHtLoss m := by
  ext h a
  rw [regretLoss_def, minLoss_listHtLoss hm1 hm2 h, sub_zero]

/-- **Characterization of $\ell$-incompatible subsets in list hypothesis testing
(`main.tex:256`).** For $1 \le m < |\mathcal{H}|$, a subset $T \subseteq \mathcal{H}$ is
$\ell$-incompatible if and only if $|T| \ge m + 1$. -/
theorem isIncompatible_listHtLoss_iff [Fintype H] [DecidableEq H] {m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m < Fintype.card H) {T : Finset H} :
    IsIncompatible (listHtLoss (H := H) m) (T : Set H) ↔ m + 1 ≤ T.card := by
  rw [isIncompatible_iff_forall_exists_regretLoss_pos, regretLoss_listHtLoss hm1 hm2.le]
  constructor
  · intro hinc
    by_contra hlt
    have hle : T.card ≤ m := by omega
    have hrem : m - T.card ≤ (Finset.univ \ T).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ]
      omega
    obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq hrem
    have hdisj : Disjoint T R :=
      Finset.disjoint_left.mpr fun x hxT hxR ↦ (Finset.mem_sdiff.mp (hR_sub hxR)).2 hxT
    let a : ListAction H m := ⟨T ∪ R, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_union_of_disjoint hdisj, hR_card]
      omega⟩⟩
    obtain ⟨h, hhT, hpos⟩ := hinc a
    have hzero : listHtLoss m h a = 0 := by
      have hmem : h ∈ (T ∪ R : Finset H) := Finset.mem_union_left R hhT
      simp [listHtLoss_def, a, hmem]
    linarith
  · intro hcard a
    have ha_card : a.1.card = m := (Finset.mem_powersetCard.mp a.2).2
    have hnot_sub : ¬ T ⊆ a.1 := by
      intro hsub
      have := Finset.card_le_card hsub
      omega
    obtain ⟨h, hhT, hh_notMem⟩ := Finset.not_subset.mp hnot_sub
    refine ⟨h, hhT, ?_⟩
    simp [listHtLoss_def, hh_notMem]

/-- **Minimal $\ell$-incompatible subsets in list hypothesis testing (`main.tex:256`).**
For $1 \le m < |\mathcal{H}|$, $\mathcal{T}_\ell = \binom{\mathcal{H}}{m + 1}$. -/
theorem minIncompatibleFinsets_listHtLoss [Fintype H] [DecidableEq H] {m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m < Fintype.card H) :
    minIncompatibleFinsets (listHtLoss (H := H) m) =
      (Finset.univ : Finset H).powersetCard (m + 1) := by
  ext T
  rw [mem_minIncompatibleFinsets_iff, Finset.mem_powersetCard, isMinIncompatible_iff]
  simp only [Finset.subset_univ, true_and]
  constructor
  · rintro ⟨hinc, hmin⟩
    have hm_le : m + 1 ≤ T.card := (isIncompatible_listHtLoss_iff hm1 hm2).mp hinc
    obtain ⟨T', hT'sub, hT'card⟩ := Finset.exists_subset_card_eq hm_le
    have hT'inc : IsIncompatible (listHtLoss (H := H) m) (T' : Set H) :=
      (isIncompatible_listHtLoss_iff hm1 hm2).mpr (hT'card.symm ▸ le_rfl)
    have heq : (T : Set H) = (T' : Set H) := hmin hT'inc (Finset.coe_subset.mpr hT'sub)
    rw [Finset.coe_inj.mp heq, hT'card]
  · intro hcard
    refine ⟨(isIncompatible_listHtLoss_iff hm1 hm2).mpr (hcard ▸ le_rfl),
      fun T' hT'inc hT'sub ↦ ?_⟩
    let T'₀ : Finset H := (Set.toFinite T').toFinset
    have hT'₀ : (T'₀ : Set H) = T' := Set.Finite.coe_toFinset _
    have hm_le : m + 1 ≤ T'₀.card :=
      (isIncompatible_listHtLoss_iff hm1 hm2).mp (hT'₀.symm ▸ hT'inc)
    have hsub : T'₀ ⊆ T := Finset.coe_subset.mp (hT'₀.symm ▸ hT'sub)
    have heq_fin : T'₀ = T := Finset.eq_of_subset_of_card_le hsub (hcard ▸ hm_le)
    rw [← hT'₀, heq_fin]

/-- Reindexing the action space by a bijection preserves the optimal Bayes risk. -/
theorem optBayesRisk_comp_equiv {H A B X : Type*} [Fintype H] [MeasurableSpace X]
    (e : A ≃ B) (P : H → Measure X) (η : H → ℝ) (ℓ : H → B → ℝ) (n : ℕ) :
    optBayesRisk P η (fun h a ↦ ℓ h (e a)) n = optBayesRisk P η ℓ n := by
  rw [optBayesRisk_def, optBayesRisk_def]
  congr 1
  ext r
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨e ∘ f, fun b ↦ ?_, rfl⟩
    have hpre : (e ∘ f) ⁻¹' {b} = f ⁻¹' {e.symm b} := by
      ext x; simp [Function.comp_apply, ← e.eq_symm_apply]
    rw [hpre]
    exact hf (e.symm b)
  · rintro ⟨g, hg, rfl⟩
    refine ⟨e.symm ∘ g, fun a ↦ ?_, ?_⟩
    · have hpre : (e.symm ∘ g) ⁻¹' {a} = g ⁻¹' {e a} := by
        ext x; simp [Function.comp_apply, e.symm_apply_eq]
      rw [hpre]
      exact hg (e a)
    · simp [bayesRisk_def]

/-- Bijection between singleton lists $\binom{\mathcal{H}}{1}$ and $\mathcal{H}$
(`main.tex:253`). -/
noncomputable def listActionOneEquiv [Fintype H] : ListAction H 1 ≃ H where
  toFun a := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp a.2).2).choose
  invFun h := ⟨{h}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_singleton h⟩⟩
  left_inv a := by
    ext x
    have hspec := (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp a.2).2).choose_spec
    simp [← hspec]
  right_inv h := by
    have hspec := (Finset.card_eq_one.mp
      (Finset.mem_powersetCard.mp (Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ {h}, Finset.card_singleton h⟩)).2).choose_spec
    exact Finset.singleton_injective hspec.symm

/-- **List hypothesis testing at $m = 1$ coincides with hypothesis testing (`main.tex:253`).** -/
theorem listHtLoss_one_eq_htLoss [Fintype H] [DecidableEq H] (h : H) (a : ListAction H 1) :
    listHtLoss 1 h a = htLoss h (listActionOneEquiv a) := by
  have hspec : a.1 = {listActionOneEquiv a} :=
    (Finset.card_eq_one.mp (Finset.mem_powersetCard.mp a.2).2).choose_spec
  change (if h ∉ a.1 then (1 : ℝ) else 0) = if h ≠ listActionOneEquiv a then 1 else 0
  exact if_congr (by rw [hspec, Finset.mem_singleton]) rfl rfl

theorem optBayesRisk_listHtLoss_one [Fintype H] [DecidableEq H] {X : Type*} [MeasurableSpace X]
    (P : H → Measure X) (η : H → ℝ) (n : ℕ) :
    optBayesRisk P η (listHtLoss (H := H) 1) n = optBayesRisk P η (htLoss (H := H)) n := by
  have hloss : listHtLoss (H := H) 1 = fun h a ↦ htLoss h (listActionOneEquiv a) := by
    ext h a; exact listHtLoss_one_eq_htLoss h a
  rw [hloss, optBayesRisk_comp_equiv]

/-- Bijection between $(|\mathcal{H}|-1)$-element lists $\binom{\mathcal{H}}{|\mathcal{H}|-1}$ and
$\mathcal{H}$ sending each list to its unique excluded state (`main.tex:253`). -/
noncomputable def listActionComplEquiv [Fintype H] [DecidableEq H] [Nonempty H] :
    ListAction H (Fintype.card H - 1) ≃ H where
  toFun a :=
    (Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ a.1), Finset.card_univ,
        (Finset.mem_powersetCard.mp a.2).2]
      have hpos : 0 < Fintype.card H := Fintype.card_pos
      omega : (Finset.univ \ a.1).card = 1)).choose
  invFun h := ⟨Finset.univ.erase h, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
    rw [Finset.card_erase_of_mem (Finset.mem_univ h), Finset.card_univ]⟩⟩
  left_inv a := by
    apply Subtype.ext
    have hcard : (Finset.univ \ a.1).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ a.1), Finset.card_univ,
        (Finset.mem_powersetCard.mp a.2).2]
      have hpos : 0 < Fintype.card H := Fintype.card_pos
      omega
    have hspec := (Finset.card_eq_one.mp hcard).choose_spec
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hne
      by_contra hnot
      have hmem : x ∈ Finset.univ \ a.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩
      rw [hspec, Finset.mem_singleton] at hmem
      exact hne hmem
    · intro hxa hEq
      have hmem : x ∈ Finset.univ \ a.1 := by rw [hspec, Finset.mem_singleton]; exact hEq
      exact (Finset.mem_sdiff.mp hmem).2 hxa
  right_inv h := by
    have hcard : (Finset.univ \ Finset.univ.erase h).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_erase_of_mem (Finset.mem_univ h), Finset.card_univ]
      have hpos : 0 < Fintype.card H := Fintype.card_pos
      omega
    have hspec := (Finset.card_eq_one.mp hcard).choose_spec
    have hsdiff : Finset.univ \ Finset.univ.erase h = {h} := by
      ext x; simp
    exact Finset.singleton_injective (hspec.symm.trans hsdiff)

/-- **List hypothesis testing at $m = |\mathcal{H}| - 1$ coincides with hypothesis exclusion
(`main.tex:253`).** -/
theorem listHtLoss_card_sub_one_eq_heLoss [Fintype H] [DecidableEq H] [Nonempty H]
    (h : H) (a : ListAction H (Fintype.card H - 1)) :
    listHtLoss (Fintype.card H - 1) h a = heLoss h (listActionComplEquiv a) := by
  have hcard : (Finset.univ \ a.1).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ a.1), Finset.card_univ,
      (Finset.mem_powersetCard.mp a.2).2]
    have hpos : 0 < Fintype.card H := Fintype.card_pos
    omega
  have hspec : Finset.univ \ a.1 = {listActionComplEquiv a} :=
    (Finset.card_eq_one.mp hcard).choose_spec
  change (if h ∉ a.1 then (1 : ℝ) else 0) = if h = listActionComplEquiv a then 1 else 0
  have hiff : h ∉ a.1 ↔ h = listActionComplEquiv a := by
    rw [← Finset.mem_singleton, ← hspec, Finset.mem_sdiff]
    simp
  exact if_congr hiff rfl rfl

theorem optBayesRisk_listHtLoss_card_sub_one [Fintype H] [DecidableEq H] [Nonempty H]
    {X : Type*} [MeasurableSpace X] (P : H → Measure X) (η : H → ℝ) (n : ℕ) :
    optBayesRisk P η (listHtLoss (H := H) (Fintype.card H - 1)) n =
      optBayesRisk P η (heLoss (H := H)) n := by
  have hloss : listHtLoss (H := H) (Fintype.card H - 1) =
      fun h a ↦ heLoss h (listActionComplEquiv a) := by
    ext h a; exact listHtLoss_card_sub_one_eq_heLoss h a
  rw [hloss, optBayesRisk_comp_equiv]

end SpecialDecisionProblems

/-! ### Section V: Positive Regret Constants and Pointwise Bottleneck Reduction -/

section PointwiseBottleneckReduction

variable {H A : Type*}

/-- The set of all positive regret values $\{\ell^{\mathrm{reg}}(h, a) : a \in \mathcal{A},
h \in S_\ell(a)\}$ (`main.tex:291–292`). -/
def posRegretSet (ℓ : H → A → ℝ) : Set ℝ :=
  {r : ℝ | ∃ a : A, ∃ h ∈ regretSupport ℓ a, r = regretLoss ℓ h a}

/-- The minimum positive regret $m := \min\{\ell^{\mathrm{reg}}(h, a) : a \in \mathcal{A},
h \in S_\ell(a)\}$ (`main.tex:291`). -/
noncomputable def minPosRegret (ℓ : H → A → ℝ) : ℝ :=
  sInf (posRegretSet ℓ)

lemma minPosRegret_def (ℓ : H → A → ℝ) :
    minPosRegret ℓ = sInf (posRegretSet ℓ) := rfl

/-- The maximum positive regret $M := \max\{\ell^{\mathrm{reg}}(h, a) : a \in \mathcal{A},
h \in S_\ell(a)\}$ (`main.tex:292`). -/
noncomputable def maxPosRegret (ℓ : H → A → ℝ) : ℝ :=
  sSup (posRegretSet ℓ)

lemma maxPosRegret_def (ℓ : H → A → ℝ) :
    maxPosRegret ℓ = sSup (posRegretSet ℓ) := rfl

/-- When $\mathcal{H}$ is $\ell$-incompatible, every action $a \in \mathcal{A}$ has a nonempty
regret support $S_\ell(a) \neq \emptyset$ (`main.tex:294`). -/
theorem regretSupport_nonempty [Finite A] {ℓ : H → A → ℝ}
    (hinc : IsIncompatible ℓ Set.univ) (a : A) :
    (regretSupport ℓ a).Nonempty := by
  rw [isIncompatible_iff_forall_exists_regretLoss_pos] at hinc
  obtain ⟨h, -, hpos⟩ := hinc a
  exact ⟨h, hpos⟩

theorem regretSupportFinset_nonempty [Fintype H] [Finite A] {ℓ : H → A → ℝ}
    (hinc : IsIncompatible ℓ Set.univ) (a : A) :
    (regretSupportFinset ℓ a).Nonempty := by
  obtain ⟨h, hh⟩ := regretSupport_nonempty hinc a
  exact ⟨h, mem_regretSupportFinset_iff.mpr hh⟩

/-- When $\mathcal{H}$ is $\ell$-incompatible, the regret support hypergraph $G_\ell$ has nonempty
hyperedges (`main.tex:294`). -/
theorem hasNonemptyEdges_regretHypergraph [Finite A] {ℓ : H → A → ℝ}
    (hinc : IsIncompatible ℓ Set.univ) :
    (regretHypergraph ℓ).HasNonemptyEdges := by
  rw [Hypergraph.hasNonemptyEdges_def, regretHypergraph_edgeSet]
  rintro _ ⟨a, -, rfl⟩
  exact regretSupport_nonempty hinc a

/-- On a nonempty action space $\mathcal{A}$, the hyperedge family $\mathcal{S}_\ell$ of $G_\ell$
is nonempty. -/
theorem edgeSet_regretHypergraph_nonempty [Nonempty A] (ℓ : H → A → ℝ) :
    E(regretHypergraph ℓ).Nonempty :=
  ⟨regretSupport ℓ (Classical.arbitrary A), Classical.arbitrary A, Set.mem_univ _, rfl⟩

/-- When $\mathcal{H}$ is $\ell$-incompatible, the collection $\mathcal{T}_\ell$ of minimal
$\ell$-incompatible subsets is nonempty. -/
theorem minIncompatibleFinsets_nonempty [Fintype H] [Finite A] {ℓ : H → A → ℝ}
    (hinc : IsIncompatible ℓ Set.univ) :
    (minIncompatibleFinsets ℓ).Nonempty := by
  rw [minIncompatibleFinsets_eq_minimalVertexCoversFinset,
    Hypergraph.minimalVertexCoversFinset_nonempty_iff_hasNonemptyEdges]
  exact hasNonemptyEdges_regretHypergraph hinc

private lemma posRegretSet_finite [Finite H] [Finite A] (ℓ : H → A → ℝ) :
    (posRegretSet ℓ).Finite := by
  refine ((Set.toFinite (Set.univ : Set (H × A))).image
    (fun p : H × A ↦ regretLoss ℓ p.1 p.2)).subset ?_
  rintro _ ⟨a, h, -, rfl⟩
  exact ⟨(h, a), Set.mem_univ _, rfl⟩

private lemma posRegretSet_nonempty [Finite A] [Nonempty A] {ℓ : H → A → ℝ}
    (hinc : IsIncompatible ℓ Set.univ) :
    (posRegretSet ℓ).Nonempty := by
  let a₀ : A := Classical.arbitrary A
  obtain ⟨h₀, hh₀⟩ := regretSupport_nonempty hinc a₀
  exact ⟨regretLoss ℓ h₀ a₀, a₀, h₀, hh₀, rfl⟩

/-- For every $a \in \mathcal{A}$ and $h \in S_\ell(a)$,
$m \le \ell^{\mathrm{reg}}(h, a) \le M$. -/
theorem minPosRegret_le_regretLoss [Finite H] [Finite A] (ℓ : H → A → ℝ)
    {a : A} {h : H} (hh : h ∈ regretSupport ℓ a) :
    minPosRegret ℓ ≤ regretLoss ℓ h a :=
  csInf_le (posRegretSet_finite ℓ).bddBelow ⟨a, h, hh, rfl⟩

theorem regretLoss_le_maxPosRegret [Finite H] [Finite A] (ℓ : H → A → ℝ)
    {a : A} {h : H} (hh : h ∈ regretSupport ℓ a) :
    regretLoss ℓ h a ≤ maxPosRegret ℓ :=
  le_csSup (posRegretSet_finite ℓ).bddAbove ⟨a, h, hh, rfl⟩

/-- When $\mathcal{H}$ is $\ell$-incompatible, $m > 0$ and $m \le M$ (`main.tex:294`). -/
theorem minPosRegret_pos [Finite H] [Finite A] [Nonempty A] {ℓ : H → A → ℝ}
    (hinc : IsIncompatible ℓ Set.univ) :
    0 < minPosRegret ℓ := by
  have hmem : sInf (posRegretSet ℓ) ∈ posRegretSet ℓ :=
    Set.Nonempty.csInf_mem (posRegretSet_nonempty hinc) (posRegretSet_finite ℓ)
  rcases hmem with ⟨a, h, hh, heq⟩
  rw [minPosRegret_def, heq]
  exact hh

theorem minPosRegret_le_maxPosRegret [Finite H] [Finite A] [Nonempty A] {ℓ : H → A → ℝ}
    (hinc : IsIncompatible ℓ Set.univ) :
    minPosRegret ℓ ≤ maxPosRegret ℓ := by
  obtain ⟨r, hr⟩ := posRegretSet_nonempty hinc
  calc
    minPosRegret ℓ ≤ r := csInf_le (posRegretSet_finite ℓ).bddBelow hr
    _ ≤ maxPosRegret ℓ := le_csSup (posRegretSet_finite ℓ).bddAbove hr

/-- For every action $a \in \mathcal{A}$ and weight function $p : \mathcal{H} \to \mathbb{R}$,
$\sum_{h \in \mathcal{H}} p(h) \ell^{\mathrm{reg}}(h, a) =
\sum_{h \in S_\ell(a)} p(h) \ell^{\mathrm{reg}}(h, a)$. -/
theorem sum_mul_regretLoss_eq_sum_regretSupportFinset [Fintype H] [Finite A]
    (ℓ : H → A → ℝ) (p : H → ℝ) (a : A) :
    (∑ h : H, p h * regretLoss ℓ h a) =
      ∑ h ∈ regretSupportFinset ℓ a, p h * regretLoss ℓ h a := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun h _ hnot ↦ ?_
  rw [mem_regretSupportFinset_iff] at hnot
  have hzero : regretLoss ℓ h a = 0 :=
    le_antisymm (not_lt.mp hnot) (regretLoss_nonneg ℓ h a)
  rw [hzero, mul_zero]

/-- For any nonnegative weight $p : \mathcal{H} \to [0, \infty)$ and action $a \in \mathcal{A}$,
$m \sum_{h \in S_\ell(a)} p(h) \le \sum_{h \in \mathcal{H}} p(h) \ell^{\mathrm{reg}}(h, a) \le
M \sum_{h \in S_\ell(a)} p(h)$ (`main.tex:296–302`). -/
theorem minPosRegret_mul_sum_le_sum_mul_regretLoss [Fintype H] [Finite A]
    (ℓ : H → A → ℝ) {p : H → ℝ} (hp : ∀ h, 0 ≤ p h) (a : A) :
    minPosRegret ℓ * (∑ h ∈ regretSupportFinset ℓ a, p h) ≤
      ∑ h : H, p h * regretLoss ℓ h a := by
  rw [sum_mul_regretLoss_eq_sum_regretSupportFinset, Finset.mul_sum]
  refine Finset.sum_le_sum fun h hh ↦ ?_
  rw [mul_comm (minPosRegret ℓ)]
  exact mul_le_mul_of_nonneg_left
    (minPosRegret_le_regretLoss ℓ (mem_regretSupportFinset_iff.mp hh)) (hp h)

theorem sum_mul_regretLoss_le_maxPosRegret_mul_sum [Fintype H] [Finite A]
    (ℓ : H → A → ℝ) {p : H → ℝ} (hp : ∀ h, 0 ≤ p h) (a : A) :
    (∑ h : H, p h * regretLoss ℓ h a) ≤
      maxPosRegret ℓ * (∑ h ∈ regretSupportFinset ℓ a, p h) := by
  rw [sum_mul_regretLoss_eq_sum_regretSupportFinset, Finset.mul_sum]
  refine Finset.sum_le_sum fun h hh ↦ ?_
  rw [mul_comm (maxPosRegret ℓ)]
  exact mul_le_mul_of_nonneg_left
    (regretLoss_le_maxPosRegret ℓ (mem_regretSupportFinset_iff.mp hh)) (hp h)

/-- For any nonnegative weight $p : \mathcal{H} \to [0, \infty)$ and action $a \in \mathcal{A}$
with $S_\ell(a) \neq \emptyset$,
$\max_{h \in S_\ell(a)} p(h) \le \sum_{h \in S_\ell(a)} p(h) \le
|\mathcal{H}| \max_{h \in S_\ell(a)} p(h)$ (`main.tex:305–306`). -/
theorem sSup_regretSupport_le_sum [Fintype H] [Finite A] {ℓ : H → A → ℝ}
    (hinc : IsIncompatible ℓ Set.univ) {p : H → ℝ} (hp : ∀ h, 0 ≤ p h) (a : A) :
    sSup (p '' regretSupport ℓ a) ≤ ∑ h ∈ regretSupportFinset ℓ a, p h := by
  have hne : (p '' regretSupport ℓ a).Nonempty := (regretSupport_nonempty hinc a).image p
  refine csSup_le hne ?_
  rintro _ ⟨h, hh, rfl⟩
  exact Finset.single_le_sum (fun h' _ ↦ hp h') (mem_regretSupportFinset_iff.mpr hh)

theorem sum_regretSupport_le_card_mul_sSup [Fintype H] {ℓ : H → A → ℝ}
    {p : H → ℝ} (hp : ∀ h, 0 ≤ p h) (a : A) :
    (∑ h ∈ regretSupportFinset ℓ a, p h) ≤
      (Fintype.card H : ℝ) * sSup (p '' regretSupport ℓ a) := by
  have hsup_nn : 0 ≤ sSup (p '' regretSupport ℓ a) :=
    Real.sSup_nonneg (by rintro _ ⟨h, -, rfl⟩; exact hp h)
  calc
    (∑ h ∈ regretSupportFinset ℓ a, p h) ≤
        ∑ _h ∈ regretSupportFinset ℓ a, sSup (p '' regretSupport ℓ a) :=
      Finset.sum_le_sum fun h hh ↦
        le_csSup (Set.toFinite _).bddAbove ⟨h, mem_regretSupportFinset_iff.mp hh, rfl⟩
    _ = ((regretSupportFinset ℓ a).card : ℝ) * sSup (p '' regretSupport ℓ a) := by
      simp
    _ ≤ (Fintype.card H : ℝ) * sSup (p '' regretSupport ℓ a) :=
      mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_univ (regretSupportFinset ℓ a))) hsup_nn

/-- **Pointwise bottleneck reduction on the regret support hypergraph (Equation (28),
`main.tex:316–319`).** When $\mathcal{H}$ is $\ell$-incompatible, for every function
$p : \mathcal{H} \to \mathbb{R}$, $\min_{a \in \mathcal{A}} \max_{h \in S_\ell(a)} p(h) =
\max_{T \in \mathcal{T}_\ell} \min_{h \in T} p(h)$. -/
theorem sInf_sSup_regretSupport_eq_sSup_sInf_minIncompatibleFinsets
    [Fintype H] [Finite A] [Nonempty A] {ℓ : H → A → ℝ}
    (hinc : IsIncompatible ℓ Set.univ) (p : H → ℝ) :
    sInf ((fun a : A ↦ sSup (p '' regretSupport ℓ a)) '' Set.univ) =
      sSup ((fun T : Finset H ↦ sInf (p '' (T : Set H))) ''
        (minIncompatibleFinsets ℓ : Set (Finset H))) := by
  have himg : (fun a : A ↦ sSup (p '' regretSupport ℓ a)) '' Set.univ =
      (fun E : Set H ↦ sSup (p '' E)) '' E(regretHypergraph ℓ) := by
    rw [regretHypergraph_edgeSet, regretSupportCollection_def, Set.image_image]
  rw [himg, minIncompatibleFinsets_eq_minimalVertexCoversFinset]
  exact bottleneck_theorem (regretHypergraph ℓ)
    (hasNonemptyEdges_regretHypergraph hinc) (edgeSet_regretHypergraph_nonempty ℓ) p

end PointwiseBottleneckReduction

end Papers.arxiv_2606_08895
