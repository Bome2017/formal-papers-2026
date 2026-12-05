module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Castillo, Â. Macedo, "On a
   measure-theoretic reading of $\beta$-Gr\"uss-type inequalities", arXiv:2607.06439,
   https://arxiv.org/abs/2607.06439, DOI: https://doi.org/10.1007/s40324-026-00441-y. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.06439/README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# $\beta$-Grid Structure, Orbit Dynamics, and Affine Specializations

This module formalizes the standing $\beta$-grid setup from Section 3 of
`beta_revised.tex`: an interval $I \subseteq \mathbb{R}$, a
strictly increasing continuous self-map $\beta : I \to I$ with unique fixed point $s_0 \in I$
satisfying the contractive sign condition $(t - s_0)(\beta(t) - t) \le 0$, and endpoints
$a, b \in I$ with $a < b$ and $a \le s_0 \le b$.

## Main declarations

- `Papers.«arxiv-2607.06439».BetaGrid`: bundled $\beta$-grid $[a, b]_\beta$ together with its
  standing interval, monotonicity, continuity, unique fixed-point, and contractive sign hypotheses.
- `Papers.«arxiv-2607.06439».BetaGrid.rightNode`, `Papers.«arxiv-2607.06439».BetaGrid.leftNode`,
  `Papers.«arxiv-2607.06439».BetaGrid.rightWeight`, `Papers.«arxiv-2607.06439».BetaGrid.leftWeight`,
  `Papers.«arxiv-2607.06439».BetaGrid.gridSet`: orbit sequences $x_{b,k} = \beta^k(b)$,
  $x_{a,k} = \beta^k(a)$, forward-difference weights $w_{b,k}, w_{a,k}$, and the countable
  $\beta$-grid $[a, b]_\beta$.
- `Papers.«arxiv-2607.06439».BetaGrid.tendsto_iterate_s₀`,
  `Papers.«arxiv-2607.06439».BetaGrid.hasSum_rightWeight`,
  `Papers.«arxiv-2607.06439».BetaGrid.hasSum_leftWeight`: monotone orbit convergence
  $\lim_{k \to \infty} \beta^k(t) = s_0$ and telescoping series $\sum_k w_{b,k} = b - s_0$,
  $\sum_k w_{a,k} = s_0 - a$.
- `Papers.«arxiv-2607.06439».BetaGrid.affine`, `Papers.«arxiv-2607.06439».BetaGrid.jackson`:
  affine Hahn and Jackson $\beta$-grids with explicit geometric node and weight evaluations.

## Source correspondence

Source file: `beta_revised.tex` (Section 3, lines 633--735, and
Remark at lines 866--885).
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2607_06439

/-- Standing $\beta$-grid configuration $[a, b]_\beta$ on an interval $I \subseteq \mathbb{R}$
for a strictly increasing continuous map $\beta : I \to I$ with unique fixed point $s_0 \in I$
satisfying $(t - s_0)(\beta(t) - t) \le 0$ and $a \le s_0 \le b$, $a < b$. -/
@[ext]
structure BetaGrid where
  /-- Ambient interval $I \subseteq \mathbb{R}$. -/
  I : Set ℝ
  /-- Orbit-generating map $\beta : \mathbb{R} \to \mathbb{R}$ preserving $I$. -/
  β : ℝ → ℝ
  /-- Unique fixed point $s_0 \in I$ of $\beta$. -/
  s₀ : ℝ
  /-- Left grid endpoint $a \in I$. -/
  a : ℝ
  /-- Right grid endpoint $b \in I$. -/
  b : ℝ
  /-- Order-connectedness (interval property) of $I \subseteq \mathbb{R}$. -/
  ordConnected_I : I.OrdConnected
  /-- Invariance of $I$ under $\beta$. -/
  mapsTo_β : MapsTo β I I
  /-- Strict monotonicity of $\beta$ on $I$. -/
  strictMonoOn_β : StrictMonoOn β I
  /-- Continuity of $\beta$ on $I$. -/
  continuousOn_β : ContinuousOn β I
  /-- Membership $s_0 \in I$. -/
  s₀_mem : s₀ ∈ I
  /-- Fixed-point equation $\beta(s_0) = s_0$. -/
  fix_s₀ : β s₀ = s₀
  /-- Uniqueness of the fixed point $s_0$ in $I$. -/
  unique_fix : ∀ t ∈ I, β t = t → t = s₀
  /-- Contractive sign condition $(t - s_0)(\beta(t) - t) \le 0$ on $I$. -/
  contractive_sign : ∀ t ∈ I, (t - s₀) * (β t - t) ≤ 0
  /-- Membership $a \in I$. -/
  a_mem : a ∈ I
  /-- Membership $b \in I$. -/
  b_mem : b ∈ I
  /-- Non-degeneracy $a < b$. -/
  a_lt_b : a < b
  /-- Ordering $a \le s_0$. -/
  a_le_s₀ : a ≤ s₀
  /-- Ordering $s_0 \le b$. -/
  s₀_le_b : s₀ ≤ b

namespace BetaGrid

variable (G : BetaGrid)

/-- Right-orbit node $x_{b,k} := \beta^k(b)$. -/
def rightNode (k : ℕ) : ℝ := G.β^[k] G.b

/-- Left-orbit node $x_{a,k} := \beta^k(a)$. -/
def leftNode (k : ℕ) : ℝ := G.β^[k] G.a

/-- Right-orbit atomic weight $w_{b,k} := \beta^k(b) - \beta^{k+1}(b)$. -/
def rightWeight (k : ℕ) : ℝ := G.rightNode k - G.rightNode (k + 1)

/-- Left-orbit atomic weight $w_{a,k} := \beta^{k+1}(a) - \beta^k(a)$. -/
def leftWeight (k : ℕ) : ℝ := G.leftNode (k + 1) - G.leftNode k

/-- The countable $\beta$-grid $[a, b]_\beta := \{\beta^k(b) : k \in \mathbb{N}\} \cup
\{\beta^k(a) : k \in \mathbb{N}\} \cup \{s_0\}$. -/
def gridSet : Set ℝ := range G.rightNode ∪ range G.leftNode ∪ {G.s₀}

/-- Positive-weight right-orbit indices $I_b := \{k \in \mathbb{N} : w_{b,k} > 0\}$. -/
def rightActiveIdx : Set ℕ := {k : ℕ | 0 < G.rightWeight k}

/-- Positive-weight left-orbit indices $I_a := \{k \in \mathbb{N} : w_{a,k} > 0\}$. -/
def leftActiveIdx : Set ℕ := {k : ℕ | 0 < G.leftWeight k}

theorem rightNode_def (k : ℕ) : G.rightNode k = G.β^[k] G.b := rfl

theorem leftNode_def (k : ℕ) : G.leftNode k = G.β^[k] G.a := rfl

theorem rightWeight_def (k : ℕ) :
    G.rightWeight k = G.rightNode k - G.rightNode (k + 1) := rfl

theorem leftWeight_def (k : ℕ) :
    G.leftWeight k = G.leftNode (k + 1) - G.leftNode k := rfl

theorem gridSet_def : G.gridSet = range G.rightNode ∪ range G.leftNode ∪ {G.s₀} := rfl

@[simp]
theorem rightNode_zero : G.rightNode 0 = G.b := rfl

@[simp]
theorem leftNode_zero : G.leftNode 0 = G.a := rfl

@[simp]
theorem rightNode_succ (k : ℕ) : G.rightNode (k + 1) = G.β (G.rightNode k) :=
  Function.iterate_succ_apply' G.β k G.b

@[simp]
theorem leftNode_succ (k : ℕ) : G.leftNode (k + 1) = G.β (G.leftNode k) :=
  Function.iterate_succ_apply' G.β k G.a

@[simp]
theorem mem_rightActiveIdx_iff {k : ℕ} : k ∈ G.rightActiveIdx ↔ 0 < G.rightWeight k := Iff.rfl

@[simp]
theorem mem_leftActiveIdx_iff {k : ℕ} : k ∈ G.leftActiveIdx ↔ 0 < G.leftWeight k := Iff.rfl

theorem iterate_s₀ (k : ℕ) : G.β^[k] G.s₀ = G.s₀ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, G.fix_s₀]

theorem iterate_mem_I {t : ℝ} (ht : t ∈ G.I) (k : ℕ) : G.β^[k] t ∈ G.I :=
  G.mapsTo_β.iterate k ht

theorem rightNode_mem_I (k : ℕ) : G.rightNode k ∈ G.I :=
  G.iterate_mem_I G.b_mem k

theorem leftNode_mem_I (k : ℕ) : G.leftNode k ∈ G.I :=
  G.iterate_mem_I G.a_mem k

theorem s₀_le_beta_of_le {t : ℝ} (ht : t ∈ G.I) (hst : G.s₀ ≤ t) : G.s₀ ≤ G.β t := by
  rw [← G.fix_s₀]
  exact G.strictMonoOn_β.monotoneOn G.s₀_mem ht hst

theorem beta_le_of_le {t : ℝ} (ht : t ∈ G.I) (hst : G.s₀ ≤ t) : G.β t ≤ t := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · rw [G.fix_s₀]
  · have hsign := G.contractive_sign t ht
    have hpos : 0 < t - G.s₀ := sub_pos.mpr hlt
    nlinarith

theorem beta_le_s₀_of_le {t : ℝ} (ht : t ∈ G.I) (hts : t ≤ G.s₀) : G.β t ≤ G.s₀ := by
  rw [← G.fix_s₀]
  exact G.strictMonoOn_β.monotoneOn ht G.s₀_mem hts

theorem le_beta_of_le {t : ℝ} (ht : t ∈ G.I) (hts : t ≤ G.s₀) : t ≤ G.β t := by
  rcases eq_or_lt_of_le hts with rfl | hlt
  · rw [G.fix_s₀]
  · have hsign := G.contractive_sign t ht
    have hneg : t - G.s₀ < 0 := sub_neg.mpr hlt
    nlinarith

theorem s₀_le_rightNode (k : ℕ) : G.s₀ ≤ G.rightNode k := by
  induction k with
  | zero => exact G.s₀_le_b
  | succ k ih =>
      rw [rightNode_succ]
      exact G.s₀_le_beta_of_le (G.rightNode_mem_I k) ih

theorem leftNode_le_s₀ (k : ℕ) : G.leftNode k ≤ G.s₀ := by
  induction k with
  | zero => exact G.a_le_s₀
  | succ k ih =>
      rw [leftNode_succ]
      exact G.beta_le_s₀_of_le (G.leftNode_mem_I k) ih

theorem rightNode_succ_le (k : ℕ) : G.rightNode (k + 1) ≤ G.rightNode k := by
  rw [rightNode_succ]
  exact G.beta_le_of_le (G.rightNode_mem_I k) (G.s₀_le_rightNode k)

theorem leftNode_le_succ (k : ℕ) : G.leftNode k ≤ G.leftNode (k + 1) := by
  rw [leftNode_succ]
  exact G.le_beta_of_le (G.leftNode_mem_I k) (G.leftNode_le_s₀ k)

theorem antitone_rightNode : Antitone G.rightNode :=
  antitone_nat_of_succ_le G.rightNode_succ_le

theorem monotone_leftNode : Monotone G.leftNode :=
  monotone_nat_of_le_succ G.leftNode_le_succ

theorem rightWeight_nonneg (k : ℕ) : 0 ≤ G.rightWeight k :=
  sub_nonneg.mpr (G.rightNode_succ_le k)

theorem leftWeight_nonneg (k : ℕ) : 0 ≤ G.leftWeight k :=
  sub_nonneg.mpr (G.leftNode_le_succ k)

theorem rightNode_mem_Icc (k : ℕ) : G.rightNode k ∈ Icc G.s₀ G.b :=
  ⟨G.s₀_le_rightNode k, G.antitone_rightNode (Nat.zero_le k)⟩

theorem leftNode_mem_Icc (k : ℕ) : G.leftNode k ∈ Icc G.a G.s₀ :=
  ⟨G.monotone_leftNode (Nat.zero_le k), G.leftNode_le_s₀ k⟩

theorem gridSet_subset_Icc : G.gridSet ⊆ Icc G.a G.b := by
  rintro x ((⟨k, rfl⟩ | ⟨k, rfl⟩) | hx)
  · exact ⟨G.a_le_s₀.trans (G.s₀_le_rightNode k), (G.rightNode_mem_Icc k).2⟩
  · exact ⟨(G.leftNode_mem_Icc k).1, (G.leftNode_le_s₀ k).trans G.s₀_le_b⟩
  · rw [mem_singleton_iff.mp hx]
    exact ⟨G.a_le_s₀, G.s₀_le_b⟩

theorem rightNode_mem_gridSet (k : ℕ) : G.rightNode k ∈ G.gridSet :=
  Or.inl (Or.inl ⟨k, rfl⟩)

theorem leftNode_mem_gridSet (k : ℕ) : G.leftNode k ∈ G.gridSet :=
  Or.inl (Or.inr ⟨k, rfl⟩)

theorem s₀_mem_gridSet : G.s₀ ∈ G.gridSet :=
  Or.inr (mem_singleton G.s₀)

theorem mapsTo_beta_gridSet : MapsTo G.β G.gridSet G.gridSet := by
  rintro x ((⟨k, rfl⟩ | ⟨k, rfl⟩) | hx)
  · rw [← rightNode_succ]; exact G.rightNode_mem_gridSet (k + 1)
  · rw [← leftNode_succ]; exact G.leftNode_mem_gridSet (k + 1)
  · rw [mem_singleton_iff.mp hx, G.fix_s₀]; exact G.s₀_mem_gridSet

private theorem tendsto_iterate_of_s₀_le {t : ℝ} (ht : t ∈ G.I) (hst : G.s₀ ≤ t) :
    Tendsto (fun k ↦ G.β^[k] t) atTop (𝓝 G.s₀) := by
  have hmem : ∀ k, G.β^[k] t ∈ G.I := G.iterate_mem_I ht
  have hsle : ∀ k, G.s₀ ≤ G.β^[k] t := by
    intro k
    induction k with
    | zero => exact hst
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact G.s₀_le_beta_of_le (hmem k) ih
  have hanti : Antitone (fun k ↦ G.β^[k] t) := antitone_nat_of_succ_le fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact G.beta_le_of_le (hmem k) (hsle k)
  have hbdd : BddBelow (range fun k ↦ G.β^[k] t) := ⟨G.s₀, by rintro _ ⟨k, rfl⟩; exact hsle k⟩
  set L := ⨅ k, G.β^[k] t
  have hlim : Tendsto (fun k ↦ G.β^[k] t) atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
  have hsL : G.s₀ ≤ L := le_ciInf hsle
  have hLt : L ≤ t := ciInf_le hbdd 0
  have hLI : L ∈ G.I := G.ordConnected_I.out G.s₀_mem ht ⟨hsL, hLt⟩
  have hlim_shift : Tendsto (fun k ↦ G.β^[k + 1] t) atTop (𝓝 L) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hlim_beta : Tendsto (fun k ↦ G.β^[k + 1] t) atTop (𝓝 (G.β L)) := by
    have hcomp : (fun k ↦ G.β^[k + 1] t) = fun k ↦ G.β (G.β^[k] t) := by
      ext k; exact Function.iterate_succ_apply' G.β k t
    rw [hcomp]
    exact Filter.Tendsto.comp (G.continuousOn_β L hLI)
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim (.of_forall hmem))
  have hfixL : G.β L = L := tendsto_nhds_unique hlim_beta hlim_shift
  rwa [G.unique_fix L hLI hfixL] at hlim

private theorem tendsto_iterate_of_le_s₀ {t : ℝ} (ht : t ∈ G.I) (hts : t ≤ G.s₀) :
    Tendsto (fun k ↦ G.β^[k] t) atTop (𝓝 G.s₀) := by
  have hmem : ∀ k, G.β^[k] t ∈ G.I := G.iterate_mem_I ht
  have hles : ∀ k, G.β^[k] t ≤ G.s₀ := by
    intro k
    induction k with
    | zero => exact hts
    | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact G.beta_le_s₀_of_le (hmem k) ih
  have hmono : Monotone (fun k ↦ G.β^[k] t) := monotone_nat_of_le_succ fun k ↦ by
    rw [Function.iterate_succ_apply']
    exact G.le_beta_of_le (hmem k) (hles k)
  have hbdd : BddAbove (range fun k ↦ G.β^[k] t) := ⟨G.s₀, by rintro _ ⟨k, rfl⟩; exact hles k⟩
  set L := ⨆ k, G.β^[k] t
  have hlim : Tendsto (fun k ↦ G.β^[k] t) atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
  have htL : t ≤ L := le_ciSup hbdd 0
  have hLs : L ≤ G.s₀ := ciSup_le hles
  have hLI : L ∈ G.I := G.ordConnected_I.out ht G.s₀_mem ⟨htL, hLs⟩
  have hlim_shift : Tendsto (fun k ↦ G.β^[k + 1] t) atTop (𝓝 L) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hlim_beta : Tendsto (fun k ↦ G.β^[k + 1] t) atTop (𝓝 (G.β L)) := by
    have hcomp : (fun k ↦ G.β^[k + 1] t) = fun k ↦ G.β (G.β^[k] t) := by
      ext k; exact Function.iterate_succ_apply' G.β k t
    rw [hcomp]
    exact Filter.Tendsto.comp (G.continuousOn_β L hLI)
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim (.of_forall hmem))
  have hfixL : G.β L = L := tendsto_nhds_unique hlim_beta hlim_shift
  rwa [G.unique_fix L hLI hfixL] at hlim

/-- Global convergence $\lim_{k \to \infty} \beta^k(t) = s_0$ for every $t \in I$. -/
theorem tendsto_iterate_s₀ {t : ℝ} (ht : t ∈ G.I) :
    Tendsto (fun k ↦ G.β^[k] t) atTop (𝓝 G.s₀) := by
  rcases le_total G.s₀ t with hst | hts
  · exact G.tendsto_iterate_of_s₀_le ht hst
  · exact G.tendsto_iterate_of_le_s₀ ht hts

/-- Right-orbit convergence $\lim_{k \to \infty} \beta^k(b) = s_0$. -/
theorem tendsto_rightNode : Tendsto G.rightNode atTop (𝓝 G.s₀) :=
  G.tendsto_iterate_s₀ G.b_mem

/-- Left-orbit convergence $\lim_{k \to \infty} \beta^k(a) = s_0$. -/
theorem tendsto_leftNode : Tendsto G.leftNode atTop (𝓝 G.s₀) :=
  G.tendsto_iterate_s₀ G.a_mem

/-- Partial sum of right-orbit weights $\sum_{k=0}^{N-1} w_{b,k} = b - \beta^N(b)$. -/
theorem sum_rightWeight_range (N : ℕ) :
    ∑ k ∈ Finset.range N, G.rightWeight k = G.b - G.rightNode N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, rightWeight_def]
      ring

/-- Partial sum of left-orbit weights $\sum_{k=0}^{N-1} w_{a,k} = \beta^N(a) - a$. -/
theorem sum_leftWeight_range (N : ℕ) :
    ∑ k ∈ Finset.range N, G.leftWeight k = G.leftNode N - G.a := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih, leftWeight_def]
      ring

/-- Telescoping right-orbit weight series $\sum_{k=0}^\infty w_{b,k} = b - s_0$. -/
theorem hasSum_rightWeight : HasSum G.rightWeight (G.b - G.s₀) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg G.rightWeight_nonneg]
  have hlim : Tendsto (fun N ↦ G.b - G.rightNode N) atTop (𝓝 (G.b - G.s₀)) :=
    tendsto_const_nhds.sub G.tendsto_rightNode
  simpa only [G.sum_rightWeight_range] using hlim

/-- Telescoping left-orbit weight series $\sum_{k=0}^\infty w_{a,k} = s_0 - a$. -/
theorem hasSum_leftWeight : HasSum G.leftWeight (G.s₀ - G.a) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg G.leftWeight_nonneg]
  have hlim : Tendsto (fun N ↦ G.leftNode N - G.a) atTop (𝓝 (G.s₀ - G.a)) :=
    G.tendsto_leftNode.sub tendsto_const_nhds
  simpa only [G.sum_leftWeight_range] using hlim

theorem summable_rightWeight : Summable G.rightWeight := G.hasSum_rightWeight.summable

theorem summable_leftWeight : Summable G.leftWeight := G.hasSum_leftWeight.summable

theorem tsum_rightWeight : ∑' k, G.rightWeight k = G.b - G.s₀ := G.hasSum_rightWeight.tsum_eq

theorem tsum_leftWeight : ∑' k, G.leftWeight k = G.s₀ - G.a := G.hasSum_leftWeight.tsum_eq

theorem s₀_lt_rightNode_of_lt (h : G.s₀ < G.b) (k : ℕ) : G.s₀ < G.rightNode k := by
  induction k with
  | zero => exact h
  | succ k ih =>
      rw [rightNode_succ, ← G.fix_s₀]
      exact G.strictMonoOn_β G.s₀_mem (G.rightNode_mem_I k) ih

theorem leftNode_lt_s₀_of_lt (h : G.a < G.s₀) (k : ℕ) : G.leftNode k < G.s₀ := by
  induction k with
  | zero => exact h
  | succ k ih =>
      rw [leftNode_succ, ← G.fix_s₀]
      exact G.strictMonoOn_β (G.leftNode_mem_I k) G.s₀_mem ih

theorem rightWeight_pos_iff (k : ℕ) : 0 < G.rightWeight k ↔ G.s₀ < G.b := by
  constructor
  · intro hw
    by_contra hle
    have hbeq : G.b = G.s₀ := le_antisymm (not_lt.mp hle) G.s₀_le_b
    have hconst : ∀ n, G.rightNode n = G.s₀ := fun n ↦ by
      rw [rightNode_def, hbeq, G.iterate_s₀]
    rw [rightWeight_def, hconst k, hconst (k + 1), sub_self] at hw
    exact lt_irrefl 0 hw
  · intro hsb
    rw [rightWeight_def, sub_pos, rightNode_succ]
    refine lt_of_le_of_ne (G.beta_le_of_le (G.rightNode_mem_I k) (G.s₀_le_rightNode k)) ?_
    intro heq
    have hfix := G.unique_fix (G.rightNode k) (G.rightNode_mem_I k) heq
    exact (G.s₀_lt_rightNode_of_lt hsb k).ne' hfix

theorem leftWeight_pos_iff (k : ℕ) : 0 < G.leftWeight k ↔ G.a < G.s₀ := by
  constructor
  · intro hw
    by_contra hle
    have haeq : G.a = G.s₀ := le_antisymm G.a_le_s₀ (not_lt.mp hle)
    have hconst : ∀ n, G.leftNode n = G.s₀ := fun n ↦ by
      rw [leftNode_def, haeq, G.iterate_s₀]
    rw [leftWeight_def, hconst (k + 1), hconst k, sub_self] at hw
    exact lt_irrefl 0 hw
  · intro has
    rw [leftWeight_def, sub_pos, leftNode_succ]
    refine lt_of_le_of_ne (G.le_beta_of_le (G.leftNode_mem_I k) (G.leftNode_le_s₀ k)) ?_
    intro heq
    have hfix := G.unique_fix (G.leftNode k) (G.leftNode_mem_I k) heq.symm
    exact (G.leftNode_lt_s₀_of_lt has k).ne hfix

theorem strictAnti_rightNode_of_lt (h : G.s₀ < G.b) : StrictAnti G.rightNode :=
  strictAnti_nat_of_succ_lt fun k ↦ sub_pos.mp ((G.rightWeight_pos_iff k).mpr h)

theorem strictMono_leftNode_of_lt (h : G.a < G.s₀) : StrictMono G.leftNode :=
  strictMono_nat_of_lt_succ fun k ↦ sub_pos.mp ((G.leftWeight_pos_iff k).mpr h)

theorem rightNode_ne_leftNode_of_active {j k : ℕ}
    (hj : j ∈ G.rightActiveIdx) (hk : k ∈ G.leftActiveIdx) :
    G.rightNode j ≠ G.leftNode k := by
  have h1 := G.s₀_lt_rightNode_of_lt ((G.rightWeight_pos_iff j).mp hj) j
  have h2 := G.leftNode_lt_s₀_of_lt ((G.leftWeight_pos_iff k).mp hk) k
  linarith

theorem rightNode_ne_s₀_of_active {k : ℕ} (hk : k ∈ G.rightActiveIdx) :
    G.rightNode k ≠ G.s₀ :=
  (G.s₀_lt_rightNode_of_lt ((G.rightWeight_pos_iff k).mp hk) k).ne'

theorem leftNode_ne_s₀_of_active {k : ℕ} (hk : k ∈ G.leftActiveIdx) :
    G.leftNode k ≠ G.s₀ :=
  (G.leftNode_lt_s₀_of_lt ((G.leftWeight_pos_iff k).mp hk) k).ne

theorem countable_gridSet : G.gridSet.Countable :=
  ((countable_range G.rightNode).union (countable_range G.leftNode)).union (countable_singleton _)

theorem measurableSet_gridSet : MeasurableSet G.gridSet :=
  G.countable_gridSet.measurableSet

theorem measurableSet_of_subset_gridSet {s : Set ℝ} (hs : s ⊆ G.gridSet) : MeasurableSet s :=
  (G.countable_gridSet.mono hs).measurableSet

/-- Affine Hahn $\beta$-grid $\beta(t) = s_0 + q(t - s_0)$ on $[a, b]$ with $0 < q < 1$ and
$a \le s_0 \le b$, $a < b$. -/
def affine (q s₀ a b : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hab : a < b) (has : a ≤ s₀) (hsb : s₀ ≤ b) : BetaGrid where
  I := Icc a b
  β t := s₀ + q * (t - s₀)
  s₀ := s₀
  a := a
  b := b
  ordConnected_I := ordConnected_Icc
  mapsTo_β := by
    rintro t ⟨hat, htb⟩
    refine ⟨?_, ?_⟩
    · nlinarith
    · nlinarith
  strictMonoOn_β := fun x _ y _ hxy ↦ by nlinarith
  continuousOn_β := by fun_prop
  s₀_mem := ⟨has, hsb⟩
  fix_s₀ := by ring
  unique_fix := fun t _ hfix ↦ by
    have : (1 - q) * (t - s₀) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · linarith
    · linarith
  contractive_sign := fun t _ ↦ by
    have hfac : (t - s₀) * (s₀ + q * (t - s₀) - t) = -(1 - q) * (t - s₀) ^ 2 := by ring
    rw [hfac]
    have hsq : 0 ≤ (t - s₀) ^ 2 := sq_nonneg _
    nlinarith
  a_mem := left_mem_Icc.mpr hab.le
  b_mem := right_mem_Icc.mpr hab.le
  a_lt_b := hab
  a_le_s₀ := has
  s₀_le_b := hsb

@[simp]
theorem affine_β (q s₀ a b : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hab : a < b) (has : a ≤ s₀) (hsb : s₀ ≤ b) (t : ℝ) :
    (affine q s₀ a b hq0 hq1 hab has hsb).β t = s₀ + q * (t - s₀) := rfl

@[simp]
theorem affine_s₀ (q s₀ a b : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hab : a < b) (has : a ≤ s₀) (hsb : s₀ ≤ b) :
    (affine q s₀ a b hq0 hq1 hab has hsb).s₀ = s₀ := rfl

@[simp]
theorem affine_a (q s₀ a b : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hab : a < b) (has : a ≤ s₀) (hsb : s₀ ≤ b) :
    (affine q s₀ a b hq0 hq1 hab has hsb).a = a := rfl

@[simp]
theorem affine_b (q s₀ a b : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hab : a < b) (has : a ≤ s₀) (hsb : s₀ ≤ b) :
    (affine q s₀ a b hq0 hq1 hab has hsb).b = b := rfl

theorem affine_iterate (q s₀ a b : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hab : a < b) (has : a ≤ s₀) (hsb : s₀ ≤ b) (k : ℕ) (t : ℝ) :
    (affine q s₀ a b hq0 hq1 hab has hsb).β^[k] t = s₀ + q ^ k * (t - s₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, affine_β]
      ring

@[simp]
theorem affine_rightNode (q s₀ a b : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hab : a < b) (has : a ≤ s₀) (hsb : s₀ ≤ b) (k : ℕ) :
    (affine q s₀ a b hq0 hq1 hab has hsb).rightNode k = s₀ + q ^ k * (b - s₀) :=
  affine_iterate q s₀ a b hq0 hq1 hab has hsb k b

@[simp]
theorem affine_leftNode (q s₀ a b : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hab : a < b) (has : a ≤ s₀) (hsb : s₀ ≤ b) (k : ℕ) :
    (affine q s₀ a b hq0 hq1 hab has hsb).leftNode k = s₀ - q ^ k * (s₀ - a) := by
  rw [leftNode_def, affine_iterate, affine_a]
  ring

@[simp]
theorem affine_rightWeight (q s₀ a b : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hab : a < b) (has : a ≤ s₀) (hsb : s₀ ≤ b) (k : ℕ) :
    (affine q s₀ a b hq0 hq1 hab has hsb).rightWeight k = (1 - q) * (b - s₀) * q ^ k := by
  rw [rightWeight_def, affine_rightNode, affine_rightNode, pow_succ]
  ring

@[simp]
theorem affine_leftWeight (q s₀ a b : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hab : a < b) (has : a ≤ s₀) (hsb : s₀ ≤ b) (k : ℕ) :
    (affine q s₀ a b hq0 hq1 hab has hsb).leftWeight k = (1 - q) * (s₀ - a) * q ^ k := by
  rw [leftWeight_def, affine_leftNode, affine_leftNode, pow_succ]
  ring

/-- Jackson $\beta$-grid $\beta(t) = q t$ on $[a, b]$ with $0 < q < 1$ and
$a \le 0 \le b$, $a < b$. -/
def jackson (q a b : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hab : a < b) (ha0 : a ≤ 0) (hb0 : 0 ≤ b) : BetaGrid :=
  affine q 0 a b hq0 hq1 hab ha0 hb0

@[simp]
theorem jackson_rightNode (q a b : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hab : a < b) (ha0 : a ≤ 0) (hb0 : 0 ≤ b) (k : ℕ) :
    (jackson q a b hq0 hq1 hab ha0 hb0).rightNode k = b * q ^ k := by
  simp [jackson, mul_comm]

@[simp]
theorem jackson_leftNode (q a b : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hab : a < b) (ha0 : a ≤ 0) (hb0 : 0 ≤ b) (k : ℕ) :
    (jackson q a b hq0 hq1 hab ha0 hb0).leftNode k = a * q ^ k := by
  simp [jackson]; ring

@[simp]
theorem jackson_rightWeight (q a b : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hab : a < b) (ha0 : a ≤ 0) (hb0 : 0 ≤ b) (k : ℕ) :
    (jackson q a b hq0 hq1 hab ha0 hb0).rightWeight k = (1 - q) * b * q ^ k := by
  simp [jackson]

@[simp]
theorem jackson_leftWeight (q a b : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hab : a < b) (ha0 : a ≤ 0) (hb0 : 0 ≤ b) (k : ℕ) :
    (jackson q a b hq0 hq1 hab ha0 hb0).leftWeight k = (1 - q) * (-a) * q ^ k := by
  simp [jackson]

end BetaGrid

end Papers.arxiv_2607_06439
