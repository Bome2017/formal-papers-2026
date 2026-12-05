module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Guo, Tao Hu, Quanyu Tang, "The
   number of Laplacian eigenvalues of trees less than one", arXiv:2610.06899,
   https://arxiv.org/abs/2610.06899v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Domination.Tree
public import PaperLib.Combinatorics.Domination.Unique
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import PaperLib.Combinatorics.SimpleGraph.UnlabeledAsymptotics
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2610_06899.GraphOps

/-!
# Definitions for `arXiv:2610.06899v1`

This module formalizes the definitions and structural classes from Jiaxin Guo, Tao Hu, and Quanyu
Tang, *"The number of Laplacian eigenvalues of trees less than one"* (`arXiv:2610.06899v1`), under
standard Lean axioms:

1. **Laplacian spectral counts**: `lapCountIn` ($m_G I$), `lapCountLtOne` ($m_G[0,1)$),
   `lapMultOne` ($m_G(1)$), and `lapCountGtOne` ($m_G(1,\infty)$), together with isomorphism
   invariance and spectrum-partition identities.
2. **Nonzero vertices, diametral paths, and admissible sets**: `IsNonzeroEigenvalueOneVertex`,
   `IsDiametralPath`, `ceilDivThree` ($\lceil(d+1)/3\rceil$), `admissibleSetD1` ($V_s$), and
   `modThreeLabel` ($\ell(i)$), using canonical `IsPendant` and
   `SimpleGraph.IsMinDominatingSet`.
3. **Distance-2 property, forbidden subtrees, and extremal classes**: `distToSet`,
   `HasMaxDistFromPathTwo`, `IsClassOneExtremalTree` (Class (i)), `IsClassTwoExtremalTree`
   (Class (ii)), `IsExtremalLapTree` ($m_T[0,1) = \lceil(d(T)+1)/3\rceil$), `treeT6` ($T_6$),
   and the unlabeled tree families `IsUnlabeledTree` ($\mathcal{T}_n$),
   `IsUnlabeledExtremalTree` ($\mathcal{T}_n^*$), `unlabeledTreeCount` ($|\mathcal{T}_n|$), and
   `unlabeledExtremalTreeCount` ($|\mathcal{T}_n^*|$).
-/

public section

namespace Papers.arxiv_2610_06899

open SimpleGraph Matrix Finset

variable {V : Type*} [Fintype V]

/-! ### 1. Laplacian Eigenvalue Multiplicity Counts -/

/-- For a finite simple graph `G` and a subset `I ⊆ ℝ`, `lapCountIn G I` ($m_G I$) is the number of
Laplacian eigenvalues $\mu_1(G) \le \cdots \le \mu_n(G)$ of `G` lying in `I`. -/
noncomputable def lapCountIn (G : SimpleGraph V) (I : Set ℝ) : ℕ :=
  by
    classical
    exact #{i : Fin (Fintype.card V) | ascLapEigenvalue G i ∈ I}

/-- Definitional unfolding of `lapCountIn`. -/
theorem lapCountIn_def {I : Set ℝ} [DecidablePred (· ∈ I)] (G : SimpleGraph V) :
    lapCountIn G I = #{i : Fin (Fintype.card V) | ascLapEigenvalue G i ∈ I} := by
  unfold lapCountIn
  congr

/-- `lapCountLtOne G` ($m_G[0,1)$) is the number of Laplacian eigenvalues of `G` strictly less
than `1`. -/
noncomputable def lapCountLtOne (G : SimpleGraph V) : ℕ :=
  by
    classical
    exact #{i : Fin (Fintype.card V) | ascLapEigenvalue G i < 1}

/-- Definitional unfolding of `lapCountLtOne`. -/
theorem lapCountLtOne_def (G : SimpleGraph V) :
    lapCountLtOne G =
      @Finset.card (Fin (Fintype.card V))
        (@Finset.filter (Fin (Fintype.card V)) (fun i ↦ ascLapEigenvalue G i < 1)
          (Classical.decPred _) Finset.univ) := by
  rfl

/-- Filter characterization of `lapCountLtOne` under any decidable predicate instance. -/
theorem lapCountLtOne_eq_filter (G : SimpleGraph V)
    [DecidablePred fun i : Fin (Fintype.card V) ↦ ascLapEigenvalue G i < 1] :
    lapCountLtOne G = #{i : Fin (Fintype.card V) | ascLapEigenvalue G i < 1} := by
  unfold lapCountLtOne
  congr

/-- Because all Laplacian eigenvalues are nonnegative, $m_G[0,1)$ coincides with
`lapCountIn G (Set.Ico 0 1)`. -/
@[simp]
theorem lapCountIn_Ico_zero_one (G : SimpleGraph V) :
    lapCountIn G (Set.Ico 0 1) = lapCountLtOne G := by
  classical
  unfold lapCountIn lapCountLtOne
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ico]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨ascLapEigenvalue_nonneg G i, h⟩⟩

/-- `lapMultOne G` ($m_G(1)$) is the multiplicity of `1` as a Laplacian eigenvalue of `G`. -/
noncomputable def lapMultOne (G : SimpleGraph V) : ℕ :=
  by
    classical
    exact #{i : Fin (Fintype.card V) | ascLapEigenvalue G i = 1}

/-- Definitional unfolding of `lapMultOne`. -/
theorem lapMultOne_def (G : SimpleGraph V) :
    lapMultOne G =
      @Finset.card (Fin (Fintype.card V))
        (@Finset.filter (Fin (Fintype.card V)) (fun i ↦ ascLapEigenvalue G i = 1)
          (Classical.decPred _) Finset.univ) := by
  rfl

/-- Filter characterization of `lapMultOne` under any decidable equality instance. -/
theorem lapMultOne_eq_filter (G : SimpleGraph V)
    [DecidablePred fun i : Fin (Fintype.card V) ↦ ascLapEigenvalue G i = 1] :
    lapMultOne G = #{i : Fin (Fintype.card V) | ascLapEigenvalue G i = 1} := by
  unfold lapMultOne
  congr

/-- Because `lapCountIn G {1}` counts indices with `ascLapEigenvalue i = 1`, it equals
`lapMultOne G`. -/
@[simp]
theorem lapCountIn_singleton_one (G : SimpleGraph V) :
    lapCountIn G {1} = lapMultOne G := by
  classical
  unfold lapCountIn lapMultOne
  congr 1

/-- `lapCountGtOne G` ($m_G(1,\infty)$) is the number of Laplacian eigenvalues of `G` strictly
greater than `1`. -/
noncomputable def lapCountGtOne (G : SimpleGraph V) : ℕ :=
  by
    classical
    exact #{i : Fin (Fintype.card V) | 1 < ascLapEigenvalue G i}

/-- Definitional unfolding of `lapCountGtOne`. -/
theorem lapCountGtOne_def (G : SimpleGraph V) :
    lapCountGtOne G =
      @Finset.card (Fin (Fintype.card V))
        (@Finset.filter (Fin (Fintype.card V)) (fun i ↦ 1 < ascLapEigenvalue G i)
          (Classical.decPred _) Finset.univ) := by
  rfl

/-- Filter characterization of `lapCountGtOne` under any decidable predicate instance. -/
theorem lapCountGtOne_eq_filter (G : SimpleGraph V)
    [DecidablePred fun i : Fin (Fintype.card V) ↦ 1 < ascLapEigenvalue G i] :
    lapCountGtOne G = #{i : Fin (Fintype.card V) | 1 < ascLapEigenvalue G i} := by
  unfold lapCountGtOne
  congr

/-- The counts of Laplacian eigenvalues `< 1`, `= 1`, and `> 1` partition the `|V|` eigenvalues of
`G`. -/
theorem lapCountLtOne_add_lapMultOne_add_lapCountGtOne (G : SimpleGraph V) :
    lapCountLtOne G + lapMultOne G + lapCountGtOne G = Fintype.card V := by
  classical
  unfold lapCountLtOne lapMultOne lapCountGtOne
  have h1 :
      Disjoint
        (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ ascLapEigenvalue G i < 1)
        (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ ascLapEigenvalue G i = 1) := by
    rw [Finset.disjoint_filter]
    intro i _ hlt heq
    linarith
  have h2 :
      Disjoint
        ((Finset.univ.filter fun i : Fin (Fintype.card V) ↦ ascLapEigenvalue G i < 1) ∪
          (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ ascLapEigenvalue G i = 1))
        (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 1 < ascLapEigenvalue G i) := by
    rw [Finset.disjoint_left]
    intro i hi hgt
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi hgt
    rcases hi with hlt | heq <;> linarith
  rw [← Finset.card_union_of_disjoint h1, ← Finset.card_union_of_disjoint h2]
  have huniv :
      ((Finset.univ.filter fun i : Fin (Fintype.card V) ↦ ascLapEigenvalue G i < 1) ∪
          (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ ascLapEigenvalue G i = 1)) ∪
        (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 1 < ascLapEigenvalue G i) =
      Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy (ascLapEigenvalue G i) 1 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inl (Or.inr heq)
    · exact Or.inr hgt
  rw [huniv, Finset.card_univ, Fintype.card_fin]

/-! ### 2. Nonzero Vertices for Eigenvalue `1` and Graph Parameters -/

/-- A vertex `v` of `G` is a *nonzero vertex for the eigenvalue `1`* (Section 2, line 284) if there
is a vector `z : V → ℝ` such that $L(G) z = z$ and $z_v \ne 0$. -/
def IsNonzeroEigenvalueOneVertex [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : Prop :=
  ∃ z : V → ℝ, G.lapMatrix ℝ *ᵥ z = z ∧ z v ≠ 0

/-- Definitional unfolding of `IsNonzeroEigenvalueOneVertex`. -/
theorem isNonzeroEigenvalueOneVertex_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    IsNonzeroEigenvalueOneVertex G v = (∃ z : V → ℝ, G.lapMatrix ℝ *ᵥ z = z ∧ z v ≠ 0) := by
  rfl

/-- Characterization of `IsNonzeroEigenvalueOneVertex`. -/
@[simp]
theorem isNonzeroEigenvalueOneVertex_iff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) :
    IsNonzeroEigenvalueOneVertex G v ↔ ∃ z : V → ℝ, G.lapMatrix ℝ *ᵥ z = z ∧ z v ≠ 0 := by
  rfl

/-- A walk `p` in `G` is a *diametral path* (Section 1, line 96) if it is a path of length
`G.diam` realizing the distance between its endpoints. -/
def IsDiametralPath {U : Type*} (G : SimpleGraph U) {u v : U} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ p.length = G.diam ∧ G.dist u v = G.diam

/-- Definitional unfolding of `IsDiametralPath`. -/
theorem isDiametralPath_def {U : Type*} (G : SimpleGraph U) {u v : U} (p : G.Walk u v) :
    IsDiametralPath G p = (p.IsPath ∧ p.length = G.diam ∧ G.dist u v = G.diam) := by
  rfl

/-- Characterization of `IsDiametralPath`. -/
@[simp]
theorem isDiametralPath_iff {U : Type*} (G : SimpleGraph U) {u v : U} (p : G.Walk u v) :
    IsDiametralPath G p ↔ p.IsPath ∧ p.length = G.diam ∧ G.dist u v = G.diam := by
  rfl

/-- `ceilDivThree d` represents $\lceil(d+1)/3\rceil = \lfloor(d+3)/3\rfloor$ for a diameter
$d \in \mathbb{N}$. -/
def ceilDivThree (d : ℕ) : ℕ :=
  (d + 3) / 3

/-- Definitional unfolding of `ceilDivThree`. -/
theorem ceilDivThree_def (d : ℕ) : ceilDivThree d = (d + 3) / 3 := by
  rfl

/-- Evaluation of `ceilDivThree` at `3 * k`. -/
@[simp]
theorem ceilDivThree_three_mul (k : ℕ) : ceilDivThree (3 * k) = k + 1 := by
  unfold ceilDivThree
  omega

/-- Evaluation of `ceilDivThree` at `3 * k + 1`. -/
@[simp]
theorem ceilDivThree_three_mul_add_one (k : ℕ) : ceilDivThree (3 * k + 1) = k + 1 := by
  unfold ceilDivThree
  omega

/-- Evaluation of `ceilDivThree` at `3 * k + 2`. -/
@[simp]
theorem ceilDivThree_three_mul_add_two (k : ℕ) : ceilDivThree (3 * k + 2) = k + 1 := by
  unfold ceilDivThree
  omega

/-- The admissible minimum dominating set $V_s \subseteq V(P_{3k+2})$ for $d = 3k + 1$ and
$1 \le s \le k$ (Section 3.1, line 484):
$V_s = \{v_1, v_4, \ldots, v_{3s-2}\} \cup \{v_{3s}, v_{3s+3}, \ldots, v_{3k}\}$. -/
def admissibleSetD1 (k s : ℕ) : Finset (Fin (3 * k + 2)) :=
  Finset.univ.filter fun i : Fin (3 * k + 2) ↦
    (1 ≤ i.val ∧ i.val ≤ 3 * s - 2 ∧ i.val % 3 = 1) ∨
      (3 * s ≤ i.val ∧ i.val ≤ 3 * k ∧ i.val % 3 = 0)

/-- Definitional unfolding of `admissibleSetD1`. -/
theorem admissibleSetD1_def (k s : ℕ) :
    admissibleSetD1 k s =
      Finset.univ.filter fun i : Fin (3 * k + 2) ↦
        (1 ≤ i.val ∧ i.val ≤ 3 * s - 2 ∧ i.val % 3 = 1) ∨
          (3 * s ≤ i.val ∧ i.val ≤ 3 * k ∧ i.val % 3 = 0) := by
  rfl

/-- Membership in `admissibleSetD1 k s`. -/
@[simp]
theorem mem_admissibleSetD1 (k s : ℕ) (i : Fin (3 * k + 2)) :
    i ∈ admissibleSetD1 k s ↔
      (1 ≤ i.val ∧ i.val ≤ 3 * s - 2 ∧ i.val % 3 = 1) ∨
        (3 * s ≤ i.val ∧ i.val ≤ 3 * k ∧ i.val % 3 = 0) := by
  simp [admissibleSetD1]

/-- For `1 ≤ s`, membership in `admissibleSetD1 k s` never experiences `ℕ`-subtraction underflow on
`3 * s - 2`. -/
theorem mem_admissibleSetD1_iff_of_one_le {k s : ℕ} (hs : 1 ≤ s) (i : Fin (3 * k + 2)) :
    i ∈ admissibleSetD1 k s ↔
      (1 ≤ i.val ∧ i.val + 2 ≤ 3 * s ∧ i.val % 3 = 1) ∨
        (3 * s ≤ i.val ∧ i.val ≤ 3 * k ∧ i.val % 3 = 0) := by
  rw [mem_admissibleSetD1]
  have : i.val ≤ 3 * s - 2 ↔ i.val + 2 ≤ 3 * s := by omega
  rw [this]

/-- The residue label $\ell(i) \in \{0, 1, 2\}$ for internal path positions in the case
$d = 3k$ (Section 3.2, line 576): $\ell(i) = 0$ if $i \equiv 1 \pmod 3$, $\ell(i) = 1$ if
$i \equiv 0 \pmod 3$, and $\ell(i) = 2$ if $i \equiv 2 \pmod 3$. -/
def modThreeLabel (i : ℕ) : ℕ :=
  if i % 3 = 1 then 0 else if i % 3 = 0 then 1 else 2

/-- Definitional unfolding of `modThreeLabel`. -/
theorem modThreeLabel_def (i : ℕ) :
    modThreeLabel i = if i % 3 = 1 then 0 else if i % 3 = 0 then 1 else 2 := by
  rfl

/-! ### 3. Structural Classes (i) and (ii), Extremal Trees, and Distance-2 Condition -/

/-- `distToSet G S w` is the shortest graph distance from vertex `w` to a nonempty set `S`,
formalized as `sInf {G.dist w x | x ∈ S}` (Section 2, line 336). -/
noncomputable def distToSet {U : Type*} (G : SimpleGraph U) (S : Set U) (w : U) : ℕ :=
  sInf {m : ℕ | ∃ x ∈ S, G.dist w x = m}

/-- Definitional unfolding of `distToSet`. -/
theorem distToSet_def {U : Type*} (G : SimpleGraph U) (S : Set U) (w : U) :
    distToSet G S w = sInf {m : ℕ | ∃ x ∈ S, G.dist w x = m} := by
  rfl

/-- Characterization of `distToSet G S w ≤ k` for a nonempty set `S`. -/
theorem distToSet_le_iff {U : Type*} (G : SimpleGraph U) {S : Set U} (hS : S.Nonempty)
    (w : U) (k : ℕ) :
    distToSet G S w ≤ k ↔ ∃ x ∈ S, G.dist w x ≤ k := by
  rw [distToSet_def]
  constructor
  · intro h
    have hne : {m : ℕ | ∃ x ∈ S, G.dist w x = m}.Nonempty := by
      obtain ⟨x, hx⟩ := hS
      exact ⟨G.dist w x, x, hx, rfl⟩
    have hmem := Nat.sInf_mem hne
    obtain ⟨x, hx, hdx⟩ := hmem
    exact ⟨x, hx, hdx ▸ h⟩
  · rintro ⟨x, hx, hdx⟩
    exact le_trans (Nat.sInf_le ⟨x, hx, rfl⟩) hdx

/-- Characterization of `k ≤ distToSet G S w` for a nonempty set `S`. -/
theorem le_distToSet_iff {U : Type*} (G : SimpleGraph U) {S : Set U} (hS : S.Nonempty)
    (w : U) (k : ℕ) :
    k ≤ distToSet G S w ↔ ∀ x ∈ S, k ≤ G.dist w x := by
  rw [distToSet_def]
  constructor
  · intro h x hx
    exact le_trans h (Nat.sInf_le ⟨x, hx, rfl⟩)
  · intro h
    have hne : {m : ℕ | ∃ x ∈ S, G.dist w x = m}.Nonempty := by
      obtain ⟨x, hx⟩ := hS
      exact ⟨G.dist w x, x, hx, rfl⟩
    obtain ⟨x, hx, hdx⟩ := Nat.sInf_mem hne
    exact hdx ▸ h x hx

/-- Every vertex of `T` has distance at most `2` from the path `p` (Corollary 2.8, line 372). -/
def HasMaxDistFromPathTwo {U : Type*} (T : SimpleGraph U) {u v : U} (p : T.Walk u v) : Prop :=
  ∀ w : U, ∃ x ∈ p.support, T.dist w x ≤ 2

/-- Definitional unfolding of `HasMaxDistFromPathTwo`. -/
theorem hasMaxDistFromPathTwo_def {U : Type*} (T : SimpleGraph U) {u v : U} (p : T.Walk u v) :
    HasMaxDistFromPathTwo T p = ∀ w : U, ∃ x ∈ p.support, T.dist w x ≤ 2 := by
  rfl

/-- Characterization of `HasMaxDistFromPathTwo`. -/
@[simp]
theorem hasMaxDistFromPathTwo_iff {U : Type*} (T : SimpleGraph U) {u v : U} (p : T.Walk u v) :
    HasMaxDistFromPathTwo T p ↔ ∀ w : U, ∃ x ∈ p.support, T.dist w x ≤ 2 := by
  rfl

/-- **Class (i): Caterpillars** (Theorem 1.4(i), lines 164–166): `T` has a diametral path
`P = v₀ v₁ ⋯ v_d` (`pathGraph (d + 1)`) and a minimum dominating set `D` of `P` such that `T`
is obtained from `P` by attaching zero or more pendant leaves (`attachPendants`) only at internal
vertices of `P` belonging to `D` (i.e., `0 < i.val`, `i.val < d`, and `i ∈ D`, modulo isomorphism).
Explicitly, `T ≃g attachPendants (pathGraph (T.diam + 1)) mult` where `mult i ≠ 0` implies
`i ∈ D` and `1 ≤ i.val` and `i.val + 1 ≤ T.diam`. -/
def IsClassOneExtremalTree {U : Type*} (T : SimpleGraph U) : Prop :=
  ∃ (D : Finset (Fin (T.diam + 1))) (mult : Fin (T.diam + 1) → ℕ),
    (pathGraph (T.diam + 1)).IsMinDominatingSet D ∧
      (∀ i : Fin (T.diam + 1), mult i ≠ 0 → i ∈ D ∧ 1 ≤ i.val ∧ i.val + 1 ≤ T.diam) ∧
      Nonempty (T ≃g attachPendants (pathGraph (T.diam + 1)) mult)

/-- Definitional unfolding of `IsClassOneExtremalTree`. -/
theorem isClassOneExtremalTree_def {U : Type*} (T : SimpleGraph U) :
    IsClassOneExtremalTree T ↔
      ∃ (D : Finset (Fin (T.diam + 1))) (mult : Fin (T.diam + 1) → ℕ),
        (pathGraph (T.diam + 1)).IsMinDominatingSet D ∧
          (∀ i : Fin (T.diam + 1), mult i ≠ 0 → i ∈ D ∧ 1 ≤ i.val ∧ i.val + 1 ≤ T.diam) ∧
          Nonempty (T ≃g attachPendants (pathGraph (T.diam + 1)) mult) := by
  rfl

/-- Concrete base graph for **Class (ii): Trees with one attached star** (Theorem 1.4(ii),
lines 170–177): for `d = 3 * k` (`k ≥ 2`), `1 ≤ r ≤ k - 1`, `t ≥ 1`, and pendant leaf counts
`mult : Fin (3 * k + 1) → ℕ`, take the caterpillar `attachPendants (pathGraph (3 * k + 1)) mult`
and join a star `starGraph (none : Option (Fin t))` (`K_{1,t}` with `t` leaves `some j` and center
`none`) via a bridge edge between `Sum.inl ⟨3 * r, _⟩` and `none`. -/
@[expose] def classTwoStarTree (k r t : ℕ) (hr : 3 * r < 3 * k + 1)
    (mult : Fin (3 * k + 1) → ℕ) :
    SimpleGraph ((Fin (3 * k + 1) ⊕ Σ i : Fin (3 * k + 1), Fin (mult i)) ⊕ Option (Fin t)) :=
  bridgeJoin (attachPendants (pathGraph (3 * k + 1)) mult)
    (starGraph (none : Option (Fin t)))
    (Sum.inl ⟨3 * r, hr⟩) none

/-- A tree `T` belongs to **Class (ii): Trees with one attached star** (Theorem 1.4(ii),
lines 170–177) if `T.diam = 3 * k` with `k ≥ 2`, and there exist `1 ≤ r ≤ k - 1`, `t ≥ 1`, and
pendant multiplicities `mult` supported only on
`{v₁, v₄, …, v_{3r-2}} ∪ {v_{3r+2}, v_{3r+5}, …, v_{3k-1}}` such that `T` is isomorphic to
`classTwoStarTree k r t _ mult`. -/
def IsClassTwoExtremalTree {U : Type*} (T : SimpleGraph U) : Prop :=
  ∃ (k r t : ℕ) (_hk : 2 ≤ k) (_hrk : r ≤ k - 1) (mult : Fin (3 * k + 1) → ℕ),
    1 ≤ r ∧ 1 ≤ t ∧ T.diam = 3 * k ∧
      (∀ i : Fin (3 * k + 1), mult i ≠ 0 →
        (1 ≤ i.val ∧ i.val ≤ 3 * r - 2 ∧ i.val % 3 = 1) ∨
          (3 * r + 2 ≤ i.val ∧ i.val ≤ 3 * k - 1 ∧ i.val % 3 = 2)) ∧
      Nonempty (T ≃g classTwoStarTree k r t (by omega) mult)

/-- Definitional unfolding of `IsClassTwoExtremalTree`. -/
theorem isClassTwoExtremalTree_def {U : Type*} (T : SimpleGraph U) :
    IsClassTwoExtremalTree T ↔
      ∃ (k r t : ℕ) (_hk : 2 ≤ k) (_hrk : r ≤ k - 1) (mult : Fin (3 * k + 1) → ℕ),
        1 ≤ r ∧ 1 ≤ t ∧ T.diam = 3 * k ∧
          (∀ i : Fin (3 * k + 1), mult i ≠ 0 →
            (1 ≤ i.val ∧ i.val ≤ 3 * r - 2 ∧ i.val % 3 = 1) ∨
              (3 * r + 2 ≤ i.val ∧ i.val ≤ 3 * k - 1 ∧ i.val % 3 = 2)) ∧
          Nonempty (T ≃g classTwoStarTree k r t (by omega) mult) := by
  rfl

/-- The forbidden subtree pattern **(F1)** for `d = 3 * k + 1` (Section 3.1, line 491):
`pathGraph (3 * k + 2)` with one pendant vertex attached to `v_{3a - 1}`, `1 ≤ a ≤ k`. -/
@[expose] def forbiddenF1 (k a : ℕ) (ha : 3 * a - 1 < 3 * k + 2) :
    SimpleGraph (Option (Fin (3 * k + 2))) :=
  (pathGraph (3 * k + 2)).adjoinLeaf ⟨3 * a - 1, ha⟩

/-- The forbidden subtree pattern **(F2)** for `d = 3 * k + 1` (Section 3.1, line 492):
`pathGraph (3 * k + 2)` with one pendant vertex attached to `v_{3a}` and one to `v_{3b + 1}`,
`1 ≤ a ≤ b ≤ k - 1`. -/
@[expose] def forbiddenF2 (k a b : ℕ) (ha : 3 * a < 3 * k + 2) (hb : 3 * b + 1 < 3 * k + 2) :
    SimpleGraph (Option (Option (Fin (3 * k + 2)))) :=
  ((pathGraph (3 * k + 2)).adjoinLeaf ⟨3 * a, ha⟩).adjoinLeaf (some ⟨3 * b + 1, hb⟩)

/-- The forbidden subtree pattern **(F3)** for `d = 3 * k + 1` (Section 3.1, line 493):
`pathGraph (3 * k + 2)` with a pendant path of length `2` attached at `v_{3a + 1}`,
`1 ≤ a ≤ k - 1`. -/
@[expose] def forbiddenF3 (k a : ℕ) (ha : 3 * a + 1 < 3 * k + 2) :
    SimpleGraph (Fin (3 * k + 2) ⊕ Fin 2) :=
  bridgeJoin (pathGraph (3 * k + 2)) (pathGraph 2) ⟨3 * a + 1, ha⟩ 0

/-- The forbidden subtree pattern **(F4)** for `d = 3 * k + 1` (Section 3.1, line 494):
`pathGraph (3 * k + 2)` with a pendant path of length `2` attached at `v_{3a}`,
`1 ≤ a ≤ k - 1`. -/
@[expose] def forbiddenF4 (k a : ℕ) (ha : 3 * a < 3 * k + 2) :
    SimpleGraph (Fin (3 * k + 2) ⊕ Fin 2) :=
  bridgeJoin (pathGraph (3 * k + 2)) (pathGraph 2) ⟨3 * a, ha⟩ 0

/-- The forbidden subtree pattern **(C1)** for `d = 3 * k` (`k ≥ 2`, Section 3.2, line 582):
`pathGraph (3 * k + 1)` with pendant vertices attached to `v_i` and `v_j` where `1 ≤ i < j ≤ 3k - 1`
and `modThreeLabel j < modThreeLabel i`. -/
@[expose] def forbiddenC1 (k i j : ℕ) (hi : i < 3 * k + 1) (hj : j < 3 * k + 1) :
    SimpleGraph (Option (Option (Fin (3 * k + 1)))) :=
  ((pathGraph (3 * k + 1)).adjoinLeaf ⟨i, hi⟩).adjoinLeaf (some ⟨j, hj⟩)

/-- The forbidden subtree pattern **(C2)** for `d = 3 * k` (`k ≥ 2`, Section 3.2, line 583):
`pathGraph (3 * k + 1)` with a pendant path of length `2` attached at `v_i`, where
`2 ≤ i ≤ 3k - 2` and `¬ 3 ∣ i`. -/
@[expose] def forbiddenC2 (k i : ℕ) (hi : i < 3 * k + 1) :
    SimpleGraph (Fin (3 * k + 1) ⊕ Fin 2) :=
  bridgeJoin (pathGraph (3 * k + 1)) (pathGraph 2) ⟨i, hi⟩ 0

/-- The forbidden subtree pattern **(C3)** for `d = 3 * k` (`k ≥ 2`, Section 3.2, line 584):
`pathGraph (3 * k + 1)` with a pendant path of length `2` attached at `v_{3a}` and an additional
pendant vertex attached at `v_{3b}`, where `1 ≤ a ≤ b ≤ k - 1`. -/
@[expose] def forbiddenC3 (k a b : ℕ) (ha : 3 * a < 3 * k + 1) (hb : 3 * b < 3 * k + 1) :
    SimpleGraph (Option (Fin (3 * k + 1) ⊕ Fin 2)) :=
  (bridgeJoin (pathGraph (3 * k + 1)) (pathGraph 2) ⟨3 * a, ha⟩ 0).adjoinLeaf (.inl ⟨3 * b, hb⟩)

/-- A graph `G` is an *extremal Laplacian tree* ($T \in \mathcal{T}_n^*$) if `G` is a tree and
$m_G[0,1) = \lceil(d(G)+1)/3\rceil$. -/
def IsExtremalLapTree (G : SimpleGraph V) : Prop :=
  G.IsTree ∧ lapCountLtOne G = ceilDivThree G.diam

/-- Definitional unfolding of `IsExtremalLapTree`. -/
theorem isExtremalLapTree_def (G : SimpleGraph V) :
    IsExtremalLapTree G = (G.IsTree ∧ lapCountLtOne G = ceilDivThree G.diam) := by
  rfl

/-- Characterization of `IsExtremalLapTree`. -/
@[simp]
theorem isExtremalLapTree_iff (G : SimpleGraph V) :
    IsExtremalLapTree G ↔ G.IsTree ∧ lapCountLtOne G = ceilDivThree G.diam := by
  rfl

/-! ### 4. The Six-Vertex Tree $T_6$ and Unlabeled Tree Sets $\mathcal{T}_n, \mathcal{T}_n^*$ -/

/-- The six-vertex tree $T_6$ (Figure 4, line 473), obtained from the path $v_0 v_1 v_2 v_3 v_4$
on `0, 1, 2, 3, 4 : Fin 6` by attaching the pendant leaf `5 : Fin 6` to the middle vertex `2`. -/
@[expose] def treeT6 : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun u v : Fin 6 ↦
    (u.val < 5 ∧ v.val < 5 ∧ u.val + 1 = v.val) ∨ (u.val = 2 ∧ v.val = 5)

instance instDecidableRelTreeT6Adj : DecidableRel treeT6.Adj := by
  unfold treeT6
  infer_instance

/-- An unlabeled graph class `C : UnlabeledGraph n` belongs to $\mathcal{T}_n$ (`IsUnlabeledTree`)
if its representatives are trees. -/
def IsUnlabeledTree {n : ℕ} (C : UnlabeledGraph n) : Prop :=
  liftUnlabeled (fun G ↦ G.IsTree) C

/-- Definitional unfolding of `IsUnlabeledTree`. -/
theorem isUnlabeledTree_def {n : ℕ} (C : UnlabeledGraph n) :
    IsUnlabeledTree C = liftUnlabeled (fun G ↦ G.IsTree) C := by
  rfl

/-- Characterization of `IsUnlabeledTree`. -/
@[simp]
theorem isUnlabeledTree_iff {n : ℕ} (C : UnlabeledGraph n) :
    IsUnlabeledTree C ↔ liftUnlabeled (fun G ↦ G.IsTree) C := by
  rfl

/-- `unlabeledTreeCount n` ($|\mathcal{T}_n|$) is the number of unlabeled trees of order `n`. -/
noncomputable def unlabeledTreeCount (n : ℕ) : ℕ :=
  unlabeledCount IsUnlabeledTree n

/-- Definitional unfolding of `unlabeledTreeCount`. -/
theorem unlabeledTreeCount_def (n : ℕ) :
    unlabeledTreeCount n = unlabeledCount IsUnlabeledTree n := by
  rfl

/-- An unlabeled graph class `C : UnlabeledGraph n` belongs to $\mathcal{T}_n^*$
(`IsUnlabeledExtremalTree`, line 144) if its representatives are trees `T` satisfying
$m_T[0,1) = \lceil(d(T)+1)/3\rceil$. -/
def IsUnlabeledExtremalTree {n : ℕ} (C : UnlabeledGraph n) : Prop :=
  liftUnlabeled (fun G ↦ IsExtremalLapTree G) C

/-- Definitional unfolding of `IsUnlabeledExtremalTree`. -/
theorem isUnlabeledExtremalTree_def {n : ℕ} (C : UnlabeledGraph n) :
    IsUnlabeledExtremalTree C = liftUnlabeled (fun G ↦ IsExtremalLapTree G) C := by
  rfl

/-- Characterization of `IsUnlabeledExtremalTree`. -/
@[simp]
theorem isUnlabeledExtremalTree_iff {n : ℕ} (C : UnlabeledGraph n) :
    IsUnlabeledExtremalTree C ↔ liftUnlabeled (fun G ↦ IsExtremalLapTree G) C := by
  rfl

/-- `unlabeledExtremalTreeCount n` ($|\mathcal{T}_n^*|$) is the number of unlabeled trees of order
`n` attaining $m_T[0,1) = \lceil(d(T)+1)/3\rceil$. -/
noncomputable def unlabeledExtremalTreeCount (n : ℕ) : ℕ :=
  unlabeledCount IsUnlabeledExtremalTree n

/-- Definitional unfolding of `unlabeledExtremalTreeCount`. -/
theorem unlabeledExtremalTreeCount_def (n : ℕ) :
    unlabeledExtremalTreeCount n = unlabeledCount IsUnlabeledExtremalTree n := by
  rfl

end Papers.arxiv_2610_06899
