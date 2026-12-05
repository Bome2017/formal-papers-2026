module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismat Beg, Muhammad Aslam Javed, "Nadler
   Theorem on Generalized Metric Spaces with Weighted Graphs", arXiv:2610.32240,
   https://arxiv.org/abs/2610.32240. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32240.AdaptiveAndTradeoff

/-!
# Finite Weighted Networks, Level-Cut Diameters, and Infinite-Space Boundary

This module formalizes Remark `\label{rem:Nalpha}` and both finite weighted graph networks in
Beg and Javed (`arXiv:2610.32240`):

1. **Infinite-space boundary for $N(\alpha) < \infty$**:
   `exists_levelCutDiam_lt_top_not_hasPropertyA` constructs a weighted digraph on $K = [0, 1]$
   whose symmetrized level cut $\widetilde{G}_1$ has finite diameter $N(1) \le 2 < \infty$, yet
   property $(A_1)$ fails along $x_n = 1/(n+1) \to 0$.
2. **First finite weighted network (`\label{ex:finite}`, Table `\label{tab:example}`)**:
   $K = \{0, 1, 3, 9\} \subseteq \mathbb{R}$, exact excess table values (`2, 1, 0`),
   contraction and small-slack ($\gamma \in (0, 1)$) grade-compatibility verification, level-cut
   diameters $N(1/2) = 3 < \infty$ ($1/2 \in A$) vs $N(1) = \infty$ ($1 \notin A$), and exact
   orbit $9 \to 3 \to 1 \to 0$ with adaptive bound $0$ vs single-threshold bound $3/4$.
3. **Second finite directed network (`Beg.tex:645-729`, Table `\label{tab:digraph}`)**:
   $K = \{0, 1, 2, 3, 6\} \subseteq \mathbb{R}$, exact excess table values (`2, 3, 1, 0, 0`),
   $A = (0, 0.3]$ with $N(\alpha) = 2$ on $A$, branch $6 \to 3 \to 1 \to 0$ with adaptive bound $0$
   vs single-threshold bound $1.536$, and branch $6 \to 2 \to 0$.

## Main declarations

- `exists_levelCutDiam_lt_top_not_hasPropertyA`
- `finiteNet1Set`, `finiteNet1Digraph`, `finiteNet1Map`, `finiteNet1Rate`, `finiteNet1_table`,
  `finiteNet1_contraction_and_small_slack_compat`, `finiteNet1_not_global_gradeCompatible`,
  `finiteNet1_levelCutDiam`, `finiteNet1_orbit_adaptive`
- `finiteNet2Set`, `finiteNet2Digraph`, `finiteNet2Map`, `finiteNet2Rate`, `finiteNet2_table`,
  `finiteNet2_isGradedContraction`, `finiteNet2_connectedThresholds`,
  `finiteNet2_branch1_orbit`, `finiteNet2_branch2_orbit`

## Source correspondence

- `Beg.tex`:
  - `\label{rem:Nalpha}`: `exists_levelCutDiam_lt_top_not_hasPropertyA`.
  - `\label{ex:finite}`, `\label{tab:example}`: `finiteNet1_table`,
    `finiteNet1_contraction_and_small_slack_compat`, `finiteNet1_not_global_gradeCompatible`,
    `finiteNet1_levelCutDiam`, `finiteNet1_orbit_adaptive`.
  - Section `\label{sec:applications}` finite network (`Beg.tex:645-729`):
    `finiteNet2_table`, `finiteNet2_isGradedContraction`, `finiteNet2_connectedThresholds`,
    `finiteNet2_branch1_orbit`, `finiteNet2_branch2_orbit`.

## Formalization Notes

- In `Beg.tex` (line 156), the remark states
  that finiteness $N(\alpha) < \infty$ of the symmetrized level-cut diameter is a global
  sufficient condition guaranteeing property $(A_\alpha)$ on all of $K$. While this holds
  whenever $K$ is finite (`hasPropertyA_of_finite`), on an infinite compact set $K = [0, 1]$ a
  weighted digraph can have $N(1) = 2 < \infty$ yet violate property $(A_1)$
  (`exists_levelCutDiam_lt_top_not_hasPropertyA`).
- In `Beg.tex` (line 508), grade-compatibility
  is asserted for `finiteNet1Map` (`F(9) = {1, 3}`, `F(3) = {0, 1}`, `F(1) = {0}`, `F(0) = {0}`) on
  the network without the edge $(3, 0)$. Because $H(F9, F3) = 2$ and $d(3, 0) = 3$, this holds for
  all slacks $\gamma \in (0, 1)$ (`finiteNet1_contraction_and_small_slack_compat`), whereas for
  $\gamma \ge 1$ the candidate $v = 0 \in F(3)$ satisfies $d(3, 0) \le H(F9, F3) + \gamma$ with
  $(3, 0) \notin E(G)$ (`finiteNet1_not_global_gradeCompatible`).
-/

public section

open Filter Function Set
open scoped Topology Uniformity

namespace Papers.arxiv_2610_32240

/-! ### Helper Lemmas for Finite-Set Excess Computations -/

section FiniteHelpers

private lemma ptSetDist_real_eq_sInf (a : ℝ) (B : Set ℝ) :
    BMetric.ptSetDist (dist : ℝ → ℝ → ℝ) a B = sInf ((fun b ↦ |a - b|) '' B) := by
  rw [BMetric.ptSetDist_def]
  simp only [Real.dist_eq]

private lemma excess_real_eq_sSup (A B : Set ℝ) :
    excess (dist : ℝ → ℝ → ℝ) A B =
      sSup ((fun a ↦ sInf ((fun b ↦ |a - b|) '' B)) '' A) := by
  rw [excess_def]
  simp only [ptSetDist_real_eq_sInf]

private lemma isClosedBoundedSub_finite_real {K A : Set ℝ} (hAK : A ⊆ K) (hAne : A.Nonempty)
    (hAfin : A.Finite) : IsClosedBoundedSub (dist : ℝ → ℝ → ℝ) K A := by
  refine ⟨hAK, hAne, hAfin.isClosed, ?_⟩
  rw [BMetric.isBoundedSet_iff]
  rcases ((hAfin.prod hAfin).image (fun p : ℝ × ℝ ↦ dist p.1 p.2)).bddAbove with ⟨C, hC⟩
  rcases hAne with ⟨a₀, ha₀⟩
  have hC0 : 0 ≤ C := dist_nonneg.trans (hC ⟨(a₀, a₀), ⟨ha₀, ha₀⟩, rfl⟩)
  exact ⟨C, hC0, fun a ha b hb ↦ hC ⟨(a, b), ⟨ha, hb⟩, rfl⟩⟩

private lemma edist_eq_top_of_isolated {G : WeightedDigraph ℝ} {K : Set ℝ} {α : ℝ}
    {u v : K} (huv : u ≠ v)
    (hiso : ∀ w : K, ((G.symmLevelCut α).induce K).Adj u w → w = u) :
    G.levelCutDiam K α = ⊤ := by
  rw [WeightedDigraph.levelCutDiam_def, eq_top_iff]
  refine le_trans ?_ (Digraph.edist_le_ediam (u := u) (v := v))
  rw [Digraph.edist_def]
  refine le_iInf fun p ↦ ?_
  exfalso
  have hstay : ∀ {z : K} (q : TauCeti.ArrowWalk (((G.symmLevelCut α).induce K).AdjHom) u z),
      z = u := by
    intro z q
    induction q with
    | nil => rfl
    | @cons a b q' e ih =>
      subst ih
      exact hiso b e.down
  exact huv (hstay p).symm

end FiniteHelpers

/-! ### Remark `rem:Nalpha`: Infinite-Space Boundary for $N(\alpha) < \infty$ -/

section RemarkNalpha

private noncomputable def hubInfDigraph : WeightedDigraph ℝ :=
  WeightedDigraph.ofGrade
    ⟨fun x y ↦ x = y ∨ x = 1 ∨ ∃ n : ℕ, x = 1 / ((n : ℝ) + 1) ∧ y = 1 / ((n : ℝ) + 2)⟩
    (fun _ ↦ Or.inl rfl)
    (fun _ _ ↦ 1)
    (fun _ _ _ ↦ ⟨zero_lt_one, le_rfl⟩)

private lemma hubInfDigraph_adj (x y : ℝ) :
    hubInfDigraph.Adj x y ↔
      x = y ∨ x = 1 ∨ ∃ n : ℕ, x = 1 / ((n : ℝ) + 1) ∧ y = 1 / ((n : ℝ) + 2) :=
  WeightedDigraph.ofGrade_adj _ _ _ _ x y

private lemma hubInfDigraph_grade_of_adj {x y : ℝ} (h : hubInfDigraph.Adj x y) :
    hubInfDigraph.grade x y = 1 :=
  WeightedDigraph.ofGrade_grade_of_adj _ _ _ _ ((hubInfDigraph_adj x y).mp h)

/-- **Infinite-space boundary for $N(\alpha) < \infty$ (Remark `\label{rem:Nalpha}`)**: on the
compact interval $K = [0, 1] \subseteq \mathbb{R}$, there exists a weighted digraph $(G, w)$ whose
symmetrized $1$-level cut $\widetilde{G}_1$ has finite diameter $N(1) \le 2 < \infty$, yet $(G, w)$
does not have property $(A_1)$ on $K$. -/
theorem exists_levelCutDiam_lt_top_not_hasPropertyA :
    ∃ (G : WeightedDigraph ℝ) (K : Set ℝ),
      IsCompact K ∧ G.levelCutDiam K 1 ≤ 2 ∧ 1 ∈ G.connectedThresholds K ∧
      ¬ HasPropertyA G K 1 := by
  let K : Set ℝ := Set.Icc 0 1
  have h1K : (1 : ℝ) ∈ K := ⟨zero_le_one, le_rfl⟩
  have hdiam : hubInfDigraph.levelCutDiam K 1 ≤ 2 := by
    rw [WeightedDigraph.levelCutDiam_def, Digraph.ediam_le_iff]
    intro u v
    have h1u : ((hubInfDigraph.symmLevelCut 1).induce K).Adj ⟨1, h1K⟩ u := by
      rw [Digraph.induce_adj, WeightedDigraph.symmLevelCut_adj, WeightedDigraph.levelCut_adj]
      refine Or.inl ⟨(hubInfDigraph_adj 1 u.1).mpr (Or.inr (Or.inl rfl)), ?_⟩
      exact (hubInfDigraph_grade_of_adj ((hubInfDigraph_adj 1 u.1).mpr (Or.inr (Or.inl rfl)))).ge
    have hu1 : ((hubInfDigraph.symmLevelCut 1).induce K).Adj u ⟨1, h1K⟩ :=
      Digraph.induce_adj.mpr (hubInfDigraph.symmLevelCut_symm 1 (Digraph.induce_adj.mp h1u))
    have h1v : ((hubInfDigraph.symmLevelCut 1).induce K).Adj ⟨1, h1K⟩ v := by
      rw [Digraph.induce_adj, WeightedDigraph.symmLevelCut_adj, WeightedDigraph.levelCut_adj]
      refine Or.inl ⟨(hubInfDigraph_adj 1 v.1).mpr (Or.inr (Or.inl rfl)), ?_⟩
      exact (hubInfDigraph_grade_of_adj ((hubInfDigraph_adj 1 v.1).mpr (Or.inr (Or.inl rfl)))).ge
    calc
      ((hubInfDigraph.symmLevelCut 1).induce K).edist u v ≤
          ((hubInfDigraph.symmLevelCut 1).induce K).edist u ⟨1, h1K⟩ +
            ((hubInfDigraph.symmLevelCut 1).induce K).edist ⟨1, h1K⟩ v :=
        Digraph.edist_triangle ((hubInfDigraph.symmLevelCut 1).induce K) u ⟨1, h1K⟩ v
      _ ≤ 1 + 1 := add_le_add (Digraph.edist_le_of_adj hu1) (Digraph.edist_le_of_adj h1v)
      _ = 2 := by norm_num
  refine ⟨hubInfDigraph, K, isCompact_Icc, hdiam,
    ⟨⟨zero_lt_one, le_rfl⟩, hdiam.trans_lt (WithTop.coe_lt_top 2)⟩, fun hA ↦ ?_⟩
  let x : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hxK : ∀ n, x n ∈ K := fun n ↦ ⟨by positivity, by
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact div_le_one_of_le₀ h1 (by positivity)⟩
  have hadj : ∀ n, (hubInfDigraph.levelCut 1).Adj (x n) (x (n + 1)) := fun n ↦ by
    rw [WeightedDigraph.levelCut_adj]
    have h1 : hubInfDigraph.Adj (x n) (x (n + 1)) :=
      (hubInfDigraph_adj (x n) (x (n + 1))).mpr
        (Or.inr (Or.inr ⟨n, rfl, by simp only [x, Nat.cast_add, Nat.cast_one]; ring⟩))
    exact ⟨h1, (hubInfDigraph_grade_of_adj h1).ge⟩
  have htend : Tendsto x atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  rcases hA hxK ⟨le_rfl, zero_le_one⟩ hadj htend with ⟨φ, hφ_mono, hφ0⟩
  have h1_adj : hubInfDigraph.Adj (x (φ 1)) 0 :=
    ((WeightedDigraph.levelCut_adj hubInfDigraph 1 _ _).mp (hφ0 1)).1
  rw [hubInfDigraph_adj] at h1_adj
  have hφ1_pos : 1 ≤ φ 1 := by
    have hlt01 : φ 0 < φ 1 := hφ_mono zero_lt_one
    omega
  rcases h1_adj with ha | hb | ⟨m', _, hm2'⟩
  · have hpos : (0 : ℝ) < x (φ 1) := by dsimp [x]; positivity
    linarith
  · dsimp [x] at hb
    have hge2 : (2 : ℝ) ≤ (φ 1 : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (φ 1 : ℝ) := by exact_mod_cast hφ1_pos
      linarith
    have hlt1 : (1 : ℝ) / ((φ 1 : ℝ) + 1) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  · have hpos : (0 : ℝ) < 1 / ((m' : ℝ) + 2) := by positivity
    linarith

end RemarkNalpha

/-! ### Example `ex:finite` and Table `tab:example` -/

section ExampleFinite

/-- Vertex set $K = \{0, 1, 3, 9\} \subseteq \mathbb{R}$ in Example `\label{ex:finite}`. -/
def finiteNet1Set : Set ℝ := {0, 1, 3, 9}

private def finiteNet1Adj (x y : ℝ) : Prop :=
  x = y ∨ (x = 9 ∧ y = 3) ∨ (x = 3 ∧ y = 9) ∨
    (x = 3 ∧ y = 1) ∨ (x = 1 ∧ y = 3) ∨
    (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1)

private noncomputable def finiteNet1Grade (x y : ℝ) : ℝ := by
  classical
  exact if (x = 9 ∧ y = 3) ∨ (x = 3 ∧ y = 9) ∨ (x = 3 ∧ y = 1) ∨ (x = 1 ∧ y = 3) then
    1 / 2
  else 1

/-- Weighted digraph on $K = \{0, 1, 3, 9\}$ in Example `\label{ex:finite}`. -/
noncomputable def finiteNet1Digraph : WeightedDigraph ℝ :=
  WeightedDigraph.ofGrade ⟨finiteNet1Adj⟩ (fun _ ↦ Or.inl rfl) finiteNet1Grade
    (fun _ _ _ ↦ by
      dsimp only [finiteNet1Grade]
      split_ifs <;> constructor <;> norm_num)

private lemma finiteNet1Digraph_adj (x y : ℝ) :
    finiteNet1Digraph.Adj x y ↔ finiteNet1Adj x y :=
  WeightedDigraph.ofGrade_adj _ _ _ _ x y

private lemma finiteNet1Digraph_grade_of_adj {x y : ℝ} (h : finiteNet1Digraph.Adj x y) :
    finiteNet1Digraph.grade x y = finiteNet1Grade x y :=
  WeightedDigraph.ofGrade_grade_of_adj _ _ _ _ ((finiteNet1Digraph_adj x y).mp h)

/-- Set-valued mapping $F$ on $K = \{0, 1, 3, 9\}$ in Example `\label{ex:finite}`. -/
noncomputable def finiteNet1Map (x : ℝ) : Set ℝ := by
  classical
  exact if x = 9 then ({1, 3} : Set ℝ)
    else if x = 3 then ({0, 1} : Set ℝ)
    else ({0} : Set ℝ)

private lemma finiteNet1Map_nine : finiteNet1Map 9 = ({1, 3} : Set ℝ) := by
  dsimp only [finiteNet1Map]; split_ifs <;> norm_num at *

private lemma finiteNet1Map_three : finiteNet1Map 3 = ({0, 1} : Set ℝ) := by
  dsimp only [finiteNet1Map]; split_ifs <;> norm_num at *

private lemma finiteNet1Map_one : finiteNet1Map 1 = ({0} : Set ℝ) := by
  dsimp only [finiteNet1Map]; split_ifs <;> norm_num at *

private lemma finiteNet1Map_zero : finiteNet1Map 0 = ({0} : Set ℝ) := by
  dsimp only [finiteNet1Map]; split_ifs <;> norm_num at *

/-- Contraction rate profile $\lambda_\alpha$ in Example `\label{ex:finite}`. -/
noncomputable def finiteNet1Rate (α : ℝ) : ℝ := by
  classical exact if α ≤ 1 / 2 then 1 / 2 else 0

private lemma finiteNet1Rate_half : finiteNet1Rate (1 / 2) = 1 / 2 := by
  dsimp only [finiteNet1Rate]; split_ifs <;> norm_num at *

private lemma finiteNet1Rate_one : finiteNet1Rate 1 = 0 := by
  dsimp only [finiteNet1Rate]; split_ifs <;> norm_num at *

/-- **Table `\label{tab:example}` excess values** for Example `\label{ex:finite}`:
$H(F9, F3) = 2$, $H(F3, F1) = 1$, and $H(F1, F0) = 0$. -/
theorem finiteNet1_table :
    excess (dist : ℝ → ℝ → ℝ) (finiteNet1Map 9) (finiteNet1Map 3) = 2 ∧
    excess (dist : ℝ → ℝ → ℝ) (finiteNet1Map 3) (finiteNet1Map 1) = 1 ∧
    excess (dist : ℝ → ℝ → ℝ) (finiteNet1Map 1) (finiteNet1Map 0) = 0 := by
  rw [finiteNet1Map_nine, finiteNet1Map_three, finiteNet1Map_one, finiteNet1Map_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [excess_real_eq_sSup]
    simp only [Set.image_insert_eq, Set.image_singleton]
    norm_num [csSup_pair]
  · rw [excess_real_eq_sSup]
    simp only [Set.image_insert_eq, Set.image_singleton]
    norm_num [csSup_pair]
  · rw [excess_singleton]
    exact dist_self 0

/-- **Example `\label{ex:finite}` contractive bound and small-slack grade-compatibility**:
`finiteNet1Map` maps $K = \{0, 1, 3, 9\}$ into $CB(K)$, obeys
$H(Fx, Fy) \le \lambda_{w(x,y)} |x - y|$ on every edge of `finiteNet1Digraph` (including the
reversed edges), and satisfies grade-compatibility for every slack $\gamma \in (0, 1)$. -/
theorem finiteNet1_contraction_and_small_slack_compat :
    IsClosedBoundedMapOn (dist : ℝ → ℝ → ℝ) finiteNet1Set finiteNet1Map ∧
    IsRateProfile finiteNet1Rate ∧
    (∀ ⦃x y : ℝ⦄, x ∈ finiteNet1Set → y ∈ finiteNet1Set → finiteNet1Digraph.Adj x y →
      excess (dist : ℝ → ℝ → ℝ) (finiteNet1Map x) (finiteNet1Map y) ≤
        finiteNet1Rate (finiteNet1Digraph.grade x y) * dist x y) ∧
    (∀ ⦃x y : ℝ⦄, x ∈ finiteNet1Set → y ∈ finiteNet1Set → finiteNet1Digraph.Adj x y →
      y ∈ finiteNet1Map x → ∀ ⦃γ : ℝ⦄, γ ∈ Set.Ioo 0 1 → ∀ ⦃v : ℝ⦄, v ∈ finiteNet1Map y →
        dist y v ≤ excess (dist : ℝ → ℝ → ℝ) (finiteNet1Map x) (finiteNet1Map y) + γ →
        finiteNet1Digraph.Adj y v ∧
          finiteNet1Digraph.grade x y ≤ finiteNet1Digraph.grade y v) := by
  have hcb : IsClosedBoundedMapOn (dist : ℝ → ℝ → ℝ) finiteNet1Set finiteNet1Map := by
    intro x hx
    simp only [finiteNet1Set, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [finiteNet1Map_zero]
      exact isClosedBoundedSub_singleton dist_self (by simp [finiteNet1Set])
    · rw [finiteNet1Map_one]
      exact isClosedBoundedSub_singleton dist_self (by simp [finiteNet1Set])
    · rw [finiteNet1Map_three]
      exact isClosedBoundedSub_finite_real
        (fun z hz ↦ by simp only [finiteNet1Set, mem_insert_iff, mem_singleton_iff] at hz ⊢; tauto)
        ⟨0, by simp⟩ ((Set.finite_singleton (1 : ℝ)).insert 0)
    · rw [finiteNet1Map_nine]
      exact isClosedBoundedSub_finite_real
        (fun z hz ↦ by simp only [finiteNet1Set, mem_insert_iff, mem_singleton_iff] at hz ⊢; tauto)
        ⟨1, by simp⟩ ((Set.finite_singleton (3 : ℝ)).insert 1)
  have hrate : IsRateProfile finiteNet1Rate := by
    refine ⟨fun α _ ↦ ?_, fun α _ β _ hαβ ↦ ?_⟩
    · dsimp only [finiteNet1Rate]; split_ifs <;> constructor <;> norm_num
    · dsimp only [finiteNet1Rate]; split_ifs <;> linarith
  refine ⟨hcb, hrate, ?_, ?_⟩
  · intro x y hx hy hadj
    have hgr := finiteNet1Digraph_grade_of_adj hadj
    rw [finiteNet1Digraph_adj] at hadj
    rw [hgr]
    rcases hadj with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [dist_self, mul_zero]
      exact (excess_self_eq_zero (d := (dist : ℝ → ℝ → ℝ)) (fun _ _ ↦ dist_nonneg) dist_self
        isRelaxedTriangleWith_one_dist (hcb hx).nonempty (hcb hx).isBoundedSet).le
    · rw [finiteNet1_table.1]
      have hg : finiteNet1Grade 9 3 = 1 / 2 := by
        dsimp [finiteNet1Grade]; split_ifs <;> norm_num at *
      rw [hg, finiteNet1Rate_half, Real.dist_eq]; norm_num
    · rw [finiteNet1Map_three, finiteNet1Map_nine, excess_real_eq_sSup]
      simp only [Set.image_insert_eq, Set.image_singleton]
      have hg : finiteNet1Grade 3 9 = 1 / 2 := by
        dsimp [finiteNet1Grade]; split_ifs <;> norm_num at *
      rw [hg, finiteNet1Rate_half, Real.dist_eq]; norm_num [csSup_pair]
    · rw [finiteNet1_table.2.1]
      have hg : finiteNet1Grade 3 1 = 1 / 2 := by
        dsimp [finiteNet1Grade]; split_ifs <;> norm_num at *
      rw [hg, finiteNet1Rate_half, Real.dist_eq]; norm_num
    · rw [finiteNet1Map_one, finiteNet1Map_three, excess_singleton_left, ptSetDist_real_eq_sInf]
      simp only [Set.image_insert_eq, Set.image_singleton]
      have hg : finiteNet1Grade 1 3 = 1 / 2 := by
        dsimp [finiteNet1Grade]; split_ifs <;> norm_num at *
      rw [hg, finiteNet1Rate_half, Real.dist_eq]; norm_num
    · rw [finiteNet1_table.2.2]
      have hg : finiteNet1Grade 1 0 = 1 := by
        dsimp [finiteNet1Grade]; split_ifs <;> norm_num at *
      rw [hg, finiteNet1Rate_one, Real.dist_eq]; norm_num
    · rw [finiteNet1Map_zero, finiteNet1Map_one, excess_singleton]
      have hg : finiteNet1Grade 0 1 = 1 := by
        dsimp [finiteNet1Grade]; split_ifs <;> norm_num at *
      rw [hg, finiteNet1Rate_one, Real.dist_eq]; norm_num
  · intro x y hx hy hadj hyF γ hγ v hv hdist
    have hgr := finiteNet1Digraph_grade_of_adj hadj
    rw [finiteNet1Digraph_adj] at hadj
    rcases hadj with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [finiteNet1Set, mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · rw [finiteNet1Map_zero, mem_singleton_iff] at hv; subst hv
        have h00 : finiteNet1Digraph.Adj 0 0 := (finiteNet1Digraph_adj 0 0).mpr (Or.inl rfl)
        exact ⟨h00, by rw [hgr]⟩
      · exfalso; rw [finiteNet1Map_one, mem_singleton_iff] at hyF; norm_num at hyF
      · exfalso; rw [finiteNet1Map_three, mem_insert_iff, mem_singleton_iff] at hyF; norm_num at hyF
      · exfalso; rw [finiteNet1Map_nine, mem_insert_iff, mem_singleton_iff] at hyF; norm_num at hyF
    · rw [finiteNet1Map_three, mem_insert_iff, mem_singleton_iff] at hv
      rcases hv with rfl | rfl
      · exfalso
        rw [finiteNet1_table.1, Real.dist_eq] at hdist
        norm_num at hdist
        linarith [hγ.2]
      · have h31 : finiteNet1Digraph.Adj 3 1 :=
          (finiteNet1Digraph_adj 3 1).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
        refine ⟨h31, ?_⟩
        rw [hgr, finiteNet1Digraph_grade_of_adj h31]
        dsimp [finiteNet1Grade]; split_ifs <;> norm_num at *
    · exfalso; rw [finiteNet1Map_three, mem_insert_iff, mem_singleton_iff] at hyF; norm_num at hyF
    · rw [finiteNet1Map_one, mem_singleton_iff] at hv; subst hv
      have h10 : finiteNet1Digraph.Adj 1 0 :=
        (finiteNet1Digraph_adj 1 0).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
      refine ⟨h10, ?_⟩
      rw [hgr, finiteNet1Digraph_grade_of_adj h10]
      dsimp [finiteNet1Grade]; split_ifs <;> norm_num at *
    · exfalso; rw [finiteNet1Map_one, mem_singleton_iff] at hyF; norm_num at hyF
    · rw [finiteNet1Map_zero, mem_singleton_iff] at hv; subst hv
      have h00 : finiteNet1Digraph.Adj 0 0 := (finiteNet1Digraph_adj 0 0).mpr (Or.inl rfl)
      refine ⟨h00, ?_⟩
      rw [hgr, finiteNet1Digraph_grade_of_adj h00]
      dsimp [finiteNet1Grade]; split_ifs <;> norm_num at *
    · exfalso; rw [finiteNet1Map_zero, mem_singleton_iff] at hyF; norm_num at hyF

/-- **Slack threshold $\gamma = 1$ in Example `\label{ex:finite}`**: for $\gamma = 1$,
$v = 0 \in F(3)$ obeys $d(3, 0) = 3 \le H(F9, F3) + 1$, whereas $(3, 0)$ is not an edge of
`finiteNet1Digraph`. -/
theorem finiteNet1_not_global_gradeCompatible :
    ¬ IsGradeCompatible (dist : ℝ → ℝ → ℝ) finiteNet1Digraph finiteNet1Set finiteNet1Map := by
  intro hcompat
  have h9 : (9 : ℝ) ∈ finiteNet1Set := by simp [finiteNet1Set]
  have h3 : (3 : ℝ) ∈ finiteNet1Set := by simp [finiteNet1Set]
  have hadj93 : finiteNet1Digraph.Adj 9 3 :=
    (finiteNet1Digraph_adj 9 3).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  have h3F9 : (3 : ℝ) ∈ finiteNet1Map 9 := by rw [finiteNet1Map_nine]; simp
  have h0F3 : (0 : ℝ) ∈ finiteNet1Map 3 := by rw [finiteNet1Map_three]; simp
  have hdist : dist (3 : ℝ) 0 ≤
      excess (dist : ℝ → ℝ → ℝ) (finiteNet1Map 9) (finiteNet1Map 3) + 1 := by
    rw [finiteNet1_table.1, Real.dist_eq]; norm_num
  have h30 := (hcompat.adj_and_grade_le h9 h3 hadj93 h3F9 zero_lt_one h0F3 hdist).1
  rw [finiteNet1Digraph_adj] at h30
  simp [finiteNet1Adj] at h30

/-- **Level-cut diameters in Example `\label{ex:finite}`**: $N(1/2) = 3$ so $1/2 \in A$, whereas
$N(1) = \infty$ so $1 \notin A$. -/
theorem finiteNet1_levelCutDiam :
    finiteNet1Digraph.levelCutDiam finiteNet1Set (1 / 2) = 3 ∧
    (1 / 2 : ℝ) ∈ finiteNet1Digraph.connectedThresholds finiteNet1Set ∧
    finiteNet1Digraph.levelCutDiam finiteNet1Set 1 = ⊤ ∧
    (1 : ℝ) ∉ finiteNet1Digraph.connectedThresholds finiteNet1Set := by
  have h9K : (9 : ℝ) ∈ finiteNet1Set := by simp [finiteNet1Set]
  have h3K : (3 : ℝ) ∈ finiteNet1Set := by simp [finiteNet1Set]
  have h1K : (1 : ℝ) ∈ finiteNet1Set := by simp [finiteNet1Set]
  have h0K : (0 : ℝ) ∈ finiteNet1Set := by simp [finiteNet1Set]
  let D := (finiteNet1Digraph.symmLevelCut (1 / 2)).induce finiteNet1Set
  have e93 : D.Adj ⟨9, h9K⟩ ⟨3, h3K⟩ := by
    rw [Digraph.induce_adj, WeightedDigraph.symmLevelCut_adj, WeightedDigraph.levelCut_adj]
    have h1 : finiteNet1Digraph.Adj 9 3 :=
      (finiteNet1Digraph_adj 9 3).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    refine Or.inl ⟨h1, ?_⟩
    rw [finiteNet1Digraph_grade_of_adj h1]
    dsimp [finiteNet1Grade]; split_ifs <;> norm_num at *
  have e31 : D.Adj ⟨3, h3K⟩ ⟨1, h1K⟩ := by
    rw [Digraph.induce_adj, WeightedDigraph.symmLevelCut_adj, WeightedDigraph.levelCut_adj]
    have h1 : finiteNet1Digraph.Adj 3 1 :=
      (finiteNet1Digraph_adj 3 1).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    refine Or.inl ⟨h1, ?_⟩
    rw [finiteNet1Digraph_grade_of_adj h1]
    dsimp [finiteNet1Grade]; split_ifs <;> norm_num at *
  have e10 : D.Adj ⟨1, h1K⟩ ⟨0, h0K⟩ := by
    rw [Digraph.induce_adj, WeightedDigraph.symmLevelCut_adj, WeightedDigraph.levelCut_adj]
    have h1 : finiteNet1Digraph.Adj 1 0 :=
      (finiteNet1Digraph_adj 1 0).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
    refine Or.inl ⟨h1, ?_⟩
    rw [finiteNet1Digraph_grade_of_adj h1]
    dsimp [finiteNet1Grade]; split_ifs <;> norm_num at *
  have hle3 : finiteNet1Digraph.levelCutDiam finiteNet1Set (1 / 2) ≤ 3 := by
    rw [WeightedDigraph.levelCutDiam_def, Digraph.ediam_le_iff]
    change ∀ u v : finiteNet1Set, D.edist u v ≤ 3
    have e39 : D.Adj ⟨3, h3K⟩ ⟨9, h9K⟩ :=
      Digraph.induce_adj.mpr (finiteNet1Digraph.symmLevelCut_symm _ (Digraph.induce_adj.mp e93))
    have e13 : D.Adj ⟨1, h1K⟩ ⟨3, h3K⟩ :=
      Digraph.induce_adj.mpr (finiteNet1Digraph.symmLevelCut_symm _ (Digraph.induce_adj.mp e31))
    have e01 : D.Adj ⟨0, h0K⟩ ⟨1, h1K⟩ :=
      Digraph.induce_adj.mpr (finiteNet1Digraph.symmLevelCut_symm _ (Digraph.induce_adj.mp e10))
    have d91 : D.edist ⟨9, h9K⟩ ⟨1, h1K⟩ ≤ 2 :=
      calc D.edist ⟨9, h9K⟩ ⟨1, h1K⟩ ≤ D.edist ⟨9, h9K⟩ ⟨3, h3K⟩ + D.edist ⟨3, h3K⟩ ⟨1, h1K⟩ :=
            Digraph.edist_triangle D ⟨9, h9K⟩ ⟨3, h3K⟩ ⟨1, h1K⟩
        _ ≤ 1 + 1 := add_le_add (Digraph.edist_le_of_adj e93) (Digraph.edist_le_of_adj e31)
        _ = 2 := by norm_num
    have d90 : D.edist ⟨9, h9K⟩ ⟨0, h0K⟩ ≤ 3 :=
      calc D.edist ⟨9, h9K⟩ ⟨0, h0K⟩ ≤ D.edist ⟨9, h9K⟩ ⟨1, h1K⟩ + D.edist ⟨1, h1K⟩ ⟨0, h0K⟩ :=
            Digraph.edist_triangle D ⟨9, h9K⟩ ⟨1, h1K⟩ ⟨0, h0K⟩
        _ ≤ 2 + 1 := add_le_add d91 (Digraph.edist_le_of_adj e10)
        _ = 3 := by norm_num
    have d30 : D.edist ⟨3, h3K⟩ ⟨0, h0K⟩ ≤ 2 :=
      calc D.edist ⟨3, h3K⟩ ⟨0, h0K⟩ ≤ D.edist ⟨3, h3K⟩ ⟨1, h1K⟩ + D.edist ⟨1, h1K⟩ ⟨0, h0K⟩ :=
            Digraph.edist_triangle D ⟨3, h3K⟩ ⟨1, h1K⟩ ⟨0, h0K⟩
        _ ≤ 1 + 1 := add_le_add (Digraph.edist_le_of_adj e31) (Digraph.edist_le_of_adj e10)
        _ = 2 := by norm_num
    have d19 : D.edist ⟨1, h1K⟩ ⟨9, h9K⟩ ≤ 2 :=
      calc D.edist ⟨1, h1K⟩ ⟨9, h9K⟩ ≤ D.edist ⟨1, h1K⟩ ⟨3, h3K⟩ + D.edist ⟨3, h3K⟩ ⟨9, h9K⟩ :=
            Digraph.edist_triangle D ⟨1, h1K⟩ ⟨3, h3K⟩ ⟨9, h9K⟩
        _ ≤ 1 + 1 := add_le_add (Digraph.edist_le_of_adj e13) (Digraph.edist_le_of_adj e39)
        _ = 2 := by norm_num
    have d03 : D.edist ⟨0, h0K⟩ ⟨3, h3K⟩ ≤ 2 :=
      calc D.edist ⟨0, h0K⟩ ⟨3, h3K⟩ ≤ D.edist ⟨0, h0K⟩ ⟨1, h1K⟩ + D.edist ⟨1, h1K⟩ ⟨3, h3K⟩ :=
            Digraph.edist_triangle D ⟨0, h0K⟩ ⟨1, h1K⟩ ⟨3, h3K⟩
        _ ≤ 1 + 1 := add_le_add (Digraph.edist_le_of_adj e01) (Digraph.edist_le_of_adj e13)
        _ = 2 := by norm_num
    have d09 : D.edist ⟨0, h0K⟩ ⟨9, h9K⟩ ≤ 3 :=
      calc D.edist ⟨0, h0K⟩ ⟨9, h9K⟩ ≤ D.edist ⟨0, h0K⟩ ⟨3, h3K⟩ + D.edist ⟨3, h3K⟩ ⟨9, h9K⟩ :=
            Digraph.edist_triangle D ⟨0, h0K⟩ ⟨3, h3K⟩ ⟨9, h9K⟩
        _ ≤ 2 + 1 := add_le_add d03 (Digraph.edist_le_of_adj e39)
        _ = 3 := by norm_num
    intro u v
    have hu := u.2; have hv := v.2
    simp only [finiteNet1Set, mem_insert_iff, mem_singleton_iff] at hu hv
    rcases hu with hu0 | hu1 | hu3 | hu9 <;> rcases hv with hv0 | hv1 | hv3 | hv9
    · have huv : u = v := Subtype.ext (hu0.trans hv0.symm); subst huv; simp
    · have hu' : u = ⟨0, h0K⟩ := Subtype.ext hu0; have hv' : v = ⟨1, h1K⟩ := Subtype.ext hv1
      subst hu' hv'; exact (Digraph.edist_le_of_adj e01).trans (by norm_num)
    · have hu' : u = ⟨0, h0K⟩ := Subtype.ext hu0; have hv' : v = ⟨3, h3K⟩ := Subtype.ext hv3
      subst hu' hv'; exact d03.trans (by norm_num)
    · have hu' : u = ⟨0, h0K⟩ := Subtype.ext hu0; have hv' : v = ⟨9, h9K⟩ := Subtype.ext hv9
      subst hu' hv'; exact d09
    · have hu' : u = ⟨1, h1K⟩ := Subtype.ext hu1; have hv' : v = ⟨0, h0K⟩ := Subtype.ext hv0
      subst hu' hv'; exact (Digraph.edist_le_of_adj e10).trans (by norm_num)
    · have huv : u = v := Subtype.ext (hu1.trans hv1.symm); subst huv; simp
    · have hu' : u = ⟨1, h1K⟩ := Subtype.ext hu1; have hv' : v = ⟨3, h3K⟩ := Subtype.ext hv3
      subst hu' hv'; exact (Digraph.edist_le_of_adj e13).trans (by norm_num)
    · have hu' : u = ⟨1, h1K⟩ := Subtype.ext hu1; have hv' : v = ⟨9, h9K⟩ := Subtype.ext hv9
      subst hu' hv'; exact d19.trans (by norm_num)
    · have hu' : u = ⟨3, h3K⟩ := Subtype.ext hu3; have hv' : v = ⟨0, h0K⟩ := Subtype.ext hv0
      subst hu' hv'; exact d30.trans (by norm_num)
    · have hu' : u = ⟨3, h3K⟩ := Subtype.ext hu3; have hv' : v = ⟨1, h1K⟩ := Subtype.ext hv1
      subst hu' hv'; exact (Digraph.edist_le_of_adj e31).trans (by norm_num)
    · have huv : u = v := Subtype.ext (hu3.trans hv3.symm); subst huv; simp
    · have hu' : u = ⟨3, h3K⟩ := Subtype.ext hu3; have hv' : v = ⟨9, h9K⟩ := Subtype.ext hv9
      subst hu' hv'; exact (Digraph.edist_le_of_adj e39).trans (by norm_num)
    · have hu' : u = ⟨9, h9K⟩ := Subtype.ext hu9; have hv' : v = ⟨0, h0K⟩ := Subtype.ext hv0
      subst hu' hv'; exact d90
    · have hu' : u = ⟨9, h9K⟩ := Subtype.ext hu9; have hv' : v = ⟨1, h1K⟩ := Subtype.ext hv1
      subst hu' hv'; exact d91.trans (by norm_num)
    · have hu' : u = ⟨9, h9K⟩ := Subtype.ext hu9; have hv' : v = ⟨3, h3K⟩ := Subtype.ext hv3
      subst hu' hv'; exact (Digraph.edist_le_of_adj e93).trans (by norm_num)
    · have huv : u = v := Subtype.ext (hu9.trans hv9.symm); subst huv; simp
  have hge3 : (3 : ℕ∞) ≤ finiteNet1Digraph.levelCutDiam finiteNet1Set (1 / 2) := by
    rw [WeightedDigraph.levelCutDiam_def]
    refine le_trans ?_ (Digraph.edist_le_ediam (u := ⟨9, h9K⟩) (v := ⟨0, h0K⟩))
    by_contra hlt
    push Not at hlt
    rw [Digraph.edist_def] at hlt
    have hex : ∃ p : TauCeti.ArrowWalk
        (((finiteNet1Digraph.symmLevelCut (1 / 2)).induce finiteNet1Set).AdjHom)
        ⟨9, h9K⟩ ⟨0, h0K⟩, (p.length : ℕ∞) < 3 := by
      by_contra hno
      push Not at hno
      exact not_le_of_gt hlt (le_iInf hno)
    rcases hex with ⟨p, hp⟩
    have hp_nat : p.length < 3 := Nat.cast_lt.mp hp
    generalize hu : (⟨9, h9K⟩ : finiteNet1Set) = u at p
    generalize hv : (⟨0, h0K⟩ : finiteNet1Set) = v at p
    cases p with
    | nil =>
      rw [← hu] at hv
      norm_num [Subtype.ext_iff] at hv
    | cons p1 e1 =>
      cases p1 with
      | nil =>
        have hadj1 := Digraph.induce_adj.mp e1.down
        rw [← hu, ← hv, WeightedDigraph.symmLevelCut_adj, WeightedDigraph.levelCut_adj,
          WeightedDigraph.levelCut_adj, finiteNet1Digraph_adj, finiteNet1Digraph_adj] at hadj1
        simp [finiteNet1Adj] at hadj1
      | cons p2 e2 =>
        cases p2 with
        | nil =>
          have hadj1 := Digraph.induce_adj.mp e1.down
          have hadj2 := Digraph.induce_adj.mp e2.down
          rw [← hv, WeightedDigraph.symmLevelCut_adj, WeightedDigraph.levelCut_adj,
            WeightedDigraph.levelCut_adj, finiteNet1Digraph_adj, finiteNet1Digraph_adj] at hadj1
          rw [← hu, WeightedDigraph.symmLevelCut_adj, WeightedDigraph.levelCut_adj,
            WeightedDigraph.levelCut_adj, finiteNet1Digraph_adj, finiteNet1Digraph_adj] at hadj2
          simp only [finiteNet1Adj] at hadj1 hadj2
          norm_num at hadj1 hadj2
          rcases hadj1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hadj2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
        | cons _ _ =>
          simp [TauCeti.ArrowWalk.length] at hp_nat
          omega
  have h1_top : finiteNet1Digraph.levelCutDiam finiteNet1Set 1 = ⊤ := by
    refine edist_eq_top_of_isolated (u := ⟨9, h9K⟩) (v := ⟨0, h0K⟩)
      (fun h ↦ by norm_num [Subtype.ext_iff] at h) fun w hw ↦ ?_
    have hadj := Digraph.induce_adj.mp hw
    rw [WeightedDigraph.symmLevelCut_adj, WeightedDigraph.levelCut_adj,
      WeightedDigraph.levelCut_adj] at hadj
    rcases hadj with ⟨h9w, hgr⟩ | ⟨hw9, hgr⟩
    · rw [finiteNet1Digraph_grade_of_adj h9w] at hgr
      rw [finiteNet1Digraph_adj] at h9w
      rcases h9w with h9 | ⟨_, hw3⟩ | ⟨h3, _⟩ | ⟨h3, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h0, _⟩
      · exact Subtype.ext h9.symm
      · rw [hw3] at hgr; dsimp [finiteNet1Grade] at hgr; split_ifs at hgr <;> norm_num at *
      · norm_num at h3
      · norm_num at h3
      · norm_num at h1
      · norm_num at h1
      · norm_num at h0
    · rw [finiteNet1Digraph_grade_of_adj hw9] at hgr
      rw [finiteNet1Digraph_adj] at hw9
      rcases hw9 with hw9' | ⟨_, h3⟩ | ⟨hw3, _⟩ | ⟨_, h1⟩ | ⟨_, h3⟩ | ⟨_, h0⟩ | ⟨_, h1⟩
      · exact Subtype.ext hw9'
      · norm_num at h3
      · rw [hw3] at hgr; dsimp [finiteNet1Grade] at hgr; split_ifs at hgr <;> norm_num at *
      · norm_num at h1
      · norm_num at h3
      · norm_num at h0
      · norm_num at h1
  refine ⟨le_antisymm hle3 hge3, ?_, h1_top, ?_⟩
  · rw [WeightedDigraph.mem_connectedThresholds_iff, le_antisymm hle3 hge3]
    exact ⟨⟨by norm_num, by norm_num⟩, WithTop.coe_lt_top 3⟩
  · rw [WeightedDigraph.mem_connectedThresholds_iff, h1_top]
    simp

/-- **Orbit $9 \to 3 \to 1 \to 0$ and grade-adaptive bound in Example `\label{ex:finite}`**:
along the exact-selection orbit $9 \to 3 \to 1 \to 0 \to 0 \to \cdots$, the edge grades are
$(1/2, 1/2, 1)$ and the adaptive bound gives $0$ at step $3$, whereas the single-threshold bound
gives $3/4$. -/
theorem finiteNet1_orbit_adaptive :
    let x : ℕ → ℝ := fun | 0 => 9 | 1 => 3 | 2 => 1 | _ + 3 => 0
    (∀ n, x n ∈ finiteNet1Set) ∧
    (∀ n, x (n + 1) ∈ finiteNet1Map (x n)) ∧
    (∀ n, (finiteNet1Digraph.levelCut (1 / 2)).Adj (x n) (x (n + 1))) ∧
    finiteNet1Digraph.grade (x 0) (x 1) = 1 / 2 ∧
    finiteNet1Digraph.grade (x 1) (x 2) = 1 / 2 ∧
    finiteNet1Digraph.grade (x 2) (x 3) = 1 ∧
    (∏ k ∈ Finset.Icc 1 3, finiteNet1Rate (finiteNet1Digraph.grade (x (k - 1)) (x k))) *
      dist (x 0) (x 1) = 0 ∧
    finiteNet1Rate (1 / 2) ^ 3 * dist (x 0) (x 1) = 3 / 4 := by
  dsimp only
  let x : ℕ → ℝ := fun | 0 => 9 | 1 => 3 | 2 => 1 | _ + 3 => 0
  have hxK : ∀ n, x n ∈ finiteNet1Set := by
    intro n; rcases n with _ | _ | _ | k <;> simp [x, finiteNet1Set]
  have hxF : ∀ n, x (n + 1) ∈ finiteNet1Map (x n) := by
    intro n; rcases n with _ | _ | _ | k
    · simp only [x]; rw [finiteNet1Map_nine]; simp
    · simp only [x]; rw [finiteNet1Map_three]; simp
    · simp only [x]; rw [finiteNet1Map_one]; simp
    · simp only [x]; rw [finiteNet1Map_zero]; simp
  have hadj : ∀ n, (finiteNet1Digraph.levelCut (1 / 2)).Adj (x n) (x (n + 1)) := by
    intro n; rw [WeightedDigraph.levelCut_adj]
    rcases n with _ | _ | _ | k
    · have h1 : finiteNet1Digraph.Adj 9 3 :=
        (finiteNet1Digraph_adj 9 3).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      refine ⟨h1, ?_⟩; rw [finiteNet1Digraph_grade_of_adj h1]
      dsimp [finiteNet1Grade]; split_ifs <;> norm_num at *
    · have h1 : finiteNet1Digraph.Adj 3 1 :=
        (finiteNet1Digraph_adj 3 1).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      refine ⟨h1, ?_⟩; rw [finiteNet1Digraph_grade_of_adj h1]
      dsimp [finiteNet1Grade]; split_ifs <;> norm_num at *
    · have h1 : finiteNet1Digraph.Adj 1 0 :=
        (finiteNet1Digraph_adj 1 0).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
      refine ⟨h1, ?_⟩; rw [finiteNet1Digraph_grade_of_adj h1]
      dsimp [finiteNet1Grade]; split_ifs <;> norm_num at *
    · have h1 : finiteNet1Digraph.Adj 0 0 := (finiteNet1Digraph_adj 0 0).mpr (Or.inl rfl)
      refine ⟨h1, ?_⟩; rw [finiteNet1Digraph_grade_of_adj h1]
      dsimp [finiteNet1Grade]; split_ifs <;> norm_num at *
  have hg1 : finiteNet1Digraph.grade (x 0) (x 1) = 1 / 2 := by
    have h1 := ((WeightedDigraph.levelCut_adj _ _ _ _).mp (hadj 0)).1
    rw [finiteNet1Digraph_grade_of_adj h1]; dsimp [x, finiteNet1Grade]; split_ifs <;> norm_num at *
  have hg2 : finiteNet1Digraph.grade (x 1) (x 2) = 1 / 2 := by
    have h1 := ((WeightedDigraph.levelCut_adj _ _ _ _).mp (hadj 1)).1
    rw [finiteNet1Digraph_grade_of_adj h1]; dsimp [x, finiteNet1Grade]; split_ifs <;> norm_num at *
  have hg3 : finiteNet1Digraph.grade (x 2) (x 3) = 1 := by
    have h1 := ((WeightedDigraph.levelCut_adj _ _ _ _).mp (hadj 2)).1
    rw [finiteNet1Digraph_grade_of_adj h1]; dsimp [x, finiteNet1Grade]; split_ifs <;> norm_num at *
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  refine ⟨hxK, hxF, hadj, hg1, hg2, hg3, ?_, ?_⟩
  · rw [hIcc3]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
    change finiteNet1Rate (finiteNet1Digraph.grade (x 0) (x 1)) *
      (finiteNet1Rate (finiteNet1Digraph.grade (x 1) (x 2)) *
        finiteNet1Rate (finiteNet1Digraph.grade (x 2) (x 3))) * dist (x 0) (x 1) = 0
    rw [hg1, hg2, hg3, finiteNet1Rate_half, finiteNet1Rate_one]
    ring
  · rw [finiteNet1Rate_half]
    norm_num [Real.dist_eq]

end ExampleFinite

/-! ### Section 4 Finite Directed Network and Table `tab:digraph` -/

section ExampleNetwork2

/-- Vertex set $K = \{0, 1, 2, 3, 6\} \subseteq \mathbb{R}$ in
Section `\label{sec:applications}`. -/
def finiteNet2Set : Set ℝ := {0, 1, 2, 3, 6}

private def finiteNet2Adj (x y : ℝ) : Prop :=
  x = y ∨ (x = 6 ∧ y = 3) ∨ (x = 3 ∧ y = 6) ∨
    (x = 6 ∧ y = 2) ∨ (x = 2 ∧ y = 6) ∨
    (x = 3 ∧ y = 1) ∨ (x = 1 ∧ y = 3) ∨
    (x = 2 ∧ y = 0) ∨ (x = 0 ∧ y = 2) ∨
    (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1)

private noncomputable def finiteNet2Grade (x y : ℝ) : ℝ := by
  classical
  exact if (x = 6 ∧ y = 3) ∨ (x = 3 ∧ y = 6) ∨ (x = 6 ∧ y = 2) ∨ (x = 2 ∧ y = 6) then
    3 / 10
  else if (x = 3 ∧ y = 1) ∨ (x = 1 ∧ y = 3) ∨ (x = 2 ∧ y = 0) ∨ (x = 0 ∧ y = 2) then
    3 / 5
  else 1

/-- Weighted digraph on $K = \{0, 1, 2, 3, 6\}$ in Section `\label{sec:applications}`. -/
noncomputable def finiteNet2Digraph : WeightedDigraph ℝ :=
  WeightedDigraph.ofGrade ⟨finiteNet2Adj⟩ (fun _ ↦ Or.inl rfl) finiteNet2Grade
    (fun _ _ _ ↦ by
      dsimp only [finiteNet2Grade]
      split_ifs <;> constructor <;> norm_num)

private lemma finiteNet2Digraph_adj (x y : ℝ) :
    finiteNet2Digraph.Adj x y ↔ finiteNet2Adj x y :=
  WeightedDigraph.ofGrade_adj _ _ _ _ x y

private lemma finiteNet2Digraph_grade_of_adj {x y : ℝ} (h : finiteNet2Digraph.Adj x y) :
    finiteNet2Digraph.grade x y = finiteNet2Grade x y :=
  WeightedDigraph.ofGrade_grade_of_adj _ _ _ _ ((finiteNet2Digraph_adj x y).mp h)

/-- Set-valued mapping $F$ on $K = \{0, 1, 2, 3, 6\}$ in Section `\label{sec:applications}`. -/
noncomputable def finiteNet2Map (x : ℝ) : Set ℝ := by
  classical
  exact if x = 6 then ({2, 3} : Set ℝ)
    else if x = 3 then ({1} : Set ℝ)
    else ({0} : Set ℝ)

private lemma finiteNet2Map_six : finiteNet2Map 6 = ({2, 3} : Set ℝ) := by
  dsimp only [finiteNet2Map]; split_ifs <;> norm_num at *

private lemma finiteNet2Map_three : finiteNet2Map 3 = ({1} : Set ℝ) := by
  dsimp only [finiteNet2Map]; split_ifs <;> norm_num at *

private lemma finiteNet2Map_two : finiteNet2Map 2 = ({0} : Set ℝ) := by
  dsimp only [finiteNet2Map]; split_ifs <;> norm_num at *

private lemma finiteNet2Map_one : finiteNet2Map 1 = ({0} : Set ℝ) := by
  dsimp only [finiteNet2Map]; split_ifs <;> norm_num at *

private lemma finiteNet2Map_zero : finiteNet2Map 0 = ({0} : Set ℝ) := by
  dsimp only [finiteNet2Map]; split_ifs <;> norm_num at *

/-- Contraction rate profile $\lambda_\alpha$ in Section `\label{sec:applications}`. -/
noncomputable def finiteNet2Rate (α : ℝ) : ℝ := by
  classical
  exact if α ≤ 3 / 10 then 4 / 5 else if α ≤ 3 / 5 then 1 / 2 else 0

private lemma finiteNet2Rate_three_tenths : finiteNet2Rate (3 / 10) = 4 / 5 := by
  dsimp only [finiteNet2Rate]; split_ifs <;> norm_num at *

private lemma finiteNet2Rate_three_fifths : finiteNet2Rate (3 / 5) = 1 / 2 := by
  dsimp only [finiteNet2Rate]; split_ifs <;> norm_num at *

private lemma finiteNet2Rate_one : finiteNet2Rate 1 = 0 := by
  dsimp only [finiteNet2Rate]; split_ifs <;> norm_num at *

/-- **Table `\label{tab:digraph}` excess values** for the Section `\label{sec:applications}`
finite directed network: $H(F6, F3) = 2$, $H(F6, F2) = 3$, $H(F3, F1) = 1$, $H(F2, F0) = 0$, and
$H(F1, F0) = 0$. -/
theorem finiteNet2_table :
    excess (dist : ℝ → ℝ → ℝ) (finiteNet2Map 6) (finiteNet2Map 3) = 2 ∧
    excess (dist : ℝ → ℝ → ℝ) (finiteNet2Map 6) (finiteNet2Map 2) = 3 ∧
    excess (dist : ℝ → ℝ → ℝ) (finiteNet2Map 3) (finiteNet2Map 1) = 1 ∧
    excess (dist : ℝ → ℝ → ℝ) (finiteNet2Map 2) (finiteNet2Map 0) = 0 ∧
    excess (dist : ℝ → ℝ → ℝ) (finiteNet2Map 1) (finiteNet2Map 0) = 0 := by
  rw [finiteNet2Map_six, finiteNet2Map_three, finiteNet2Map_two, finiteNet2Map_one,
    finiteNet2Map_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [excess_real_eq_sSup]
    simp only [Set.image_insert_eq, Set.image_singleton]
    norm_num [csSup_pair]
  · rw [excess_real_eq_sSup]
    simp only [Set.image_insert_eq, Set.image_singleton]
    norm_num [csSup_pair]
  · rw [excess_singleton]; norm_num [Real.dist_eq]
  · rw [excess_singleton]; exact dist_self 0
  · rw [excess_singleton]; exact dist_self 0

/-- **Section `\label{sec:applications}` network contraction verification**: `finiteNet2Map` is a
graded set-valued contraction on $K = \{0, 1, 2, 3, 6\}$ with respect to `finiteNet2Digraph` and
`finiteNet2Rate`. -/
theorem finiteNet2_isGradedContraction :
    IsGradedContraction (dist : ℝ → ℝ → ℝ) finiteNet2Digraph finiteNet2Set
      finiteNet2Rate finiteNet2Map := by
  have hcb : IsClosedBoundedMapOn (dist : ℝ → ℝ → ℝ) finiteNet2Set finiteNet2Map := by
    intro x hx
    simp only [finiteNet2Set, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [finiteNet2Map_zero]
      exact isClosedBoundedSub_singleton dist_self (by simp [finiteNet2Set])
    · rw [finiteNet2Map_one]
      exact isClosedBoundedSub_singleton dist_self (by simp [finiteNet2Set])
    · rw [finiteNet2Map_two]
      exact isClosedBoundedSub_singleton dist_self (by simp [finiteNet2Set])
    · rw [finiteNet2Map_three]
      exact isClosedBoundedSub_singleton dist_self (by simp [finiteNet2Set])
    · rw [finiteNet2Map_six]
      exact isClosedBoundedSub_finite_real
        (fun z hz ↦ by
          simp only [finiteNet2Set, mem_insert_iff, mem_singleton_iff] at hz ⊢; tauto)
        ⟨2, by simp⟩
        ((Set.finite_singleton (3 : ℝ)).insert 2)
  have hrate : IsRateProfile finiteNet2Rate := by
    refine ⟨fun α _ ↦ ?_, fun α _ β _ hαβ ↦ ?_⟩
    · dsimp only [finiteNet2Rate]; split_ifs <;> constructor <;> norm_num
    · dsimp only [finiteNet2Rate]; split_ifs <;> linarith
  refine ⟨⟨hcb, fun x y hx hy hadj hyF γ hγ v hv hdist ↦ ?_⟩, hrate, fun x y hx hy hadj ↦ ?_⟩
  · have hgr := finiteNet2Digraph_grade_of_adj hadj
    rw [finiteNet2Digraph_adj] at hadj
    rcases hadj with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [finiteNet2Set, mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rw [finiteNet2Map_zero, mem_singleton_iff] at hv; subst hv
        have h00 : finiteNet2Digraph.Adj 0 0 := (finiteNet2Digraph_adj 0 0).mpr (Or.inl rfl)
        exact ⟨h00, by rw [hgr]⟩
      · exfalso; rw [finiteNet2Map_one, mem_singleton_iff] at hyF; norm_num at hyF
      · exfalso; rw [finiteNet2Map_two, mem_singleton_iff] at hyF; norm_num at hyF
      · exfalso; rw [finiteNet2Map_three, mem_singleton_iff] at hyF; norm_num at hyF
      · exfalso; rw [finiteNet2Map_six, mem_insert_iff, mem_singleton_iff] at hyF; norm_num at hyF
    · rw [finiteNet2Map_three, mem_singleton_iff] at hv; subst hv
      have h31 : finiteNet2Digraph.Adj 3 1 :=
        (finiteNet2Digraph_adj 3 1).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
      refine ⟨h31, ?_⟩
      rw [hgr, finiteNet2Digraph_grade_of_adj h31]
      dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
    · exfalso; rw [finiteNet2Map_three, mem_singleton_iff] at hyF; norm_num at hyF
    · rw [finiteNet2Map_two, mem_singleton_iff] at hv; subst hv
      have h20 : finiteNet2Digraph.Adj 2 0 :=
        (finiteNet2Digraph_adj 2 0).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
      refine ⟨h20, ?_⟩
      rw [hgr, finiteNet2Digraph_grade_of_adj h20]
      dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
    · exfalso; rw [finiteNet2Map_two, mem_singleton_iff] at hyF; norm_num at hyF
    · rw [finiteNet2Map_one, mem_singleton_iff] at hv; subst hv
      have h10 : finiteNet2Digraph.Adj 1 0 :=
        (finiteNet2Digraph_adj 1 0).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨rfl, rfl⟩))))))))))
      refine ⟨h10, ?_⟩
      rw [hgr, finiteNet2Digraph_grade_of_adj h10]
      dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
    · exfalso; rw [finiteNet2Map_one, mem_singleton_iff] at hyF; norm_num at hyF
    · rw [finiteNet2Map_zero, mem_singleton_iff] at hv; subst hv
      have h00 : finiteNet2Digraph.Adj 0 0 := (finiteNet2Digraph_adj 0 0).mpr (Or.inl rfl)
      refine ⟨h00, ?_⟩
      rw [hgr, finiteNet2Digraph_grade_of_adj h00]
      dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
    · exfalso; rw [finiteNet2Map_zero, mem_singleton_iff] at hyF; norm_num at hyF
    · rw [finiteNet2Map_zero, mem_singleton_iff] at hv; subst hv
      have h00 : finiteNet2Digraph.Adj 0 0 := (finiteNet2Digraph_adj 0 0).mpr (Or.inl rfl)
      refine ⟨h00, ?_⟩
      rw [hgr, finiteNet2Digraph_grade_of_adj h00]
      dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
    · exfalso; rw [finiteNet2Map_zero, mem_singleton_iff] at hyF; norm_num at hyF
  · have hgr := finiteNet2Digraph_grade_of_adj hadj
    rw [finiteNet2Digraph_adj] at hadj
    rw [hgr]
    rcases hadj with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [dist_self, mul_zero]
      exact (excess_self_eq_zero (d := (dist : ℝ → ℝ → ℝ)) (fun _ _ ↦ dist_nonneg) dist_self
        isRelaxedTriangleWith_one_dist (hcb hx).nonempty (hcb hx).isBoundedSet).le
    · rw [finiteNet2_table.1]
      have hg : finiteNet2Grade 6 3 = 3 / 10 := by
        dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
      rw [hg, finiteNet2Rate_three_tenths, Real.dist_eq]; norm_num
    · rw [finiteNet2Map_three, finiteNet2Map_six, excess_singleton_left, ptSetDist_real_eq_sInf]
      simp only [Set.image_insert_eq, Set.image_singleton]
      have hg : finiteNet2Grade 3 6 = 3 / 10 := by
        dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
      rw [hg, finiteNet2Rate_three_tenths, Real.dist_eq]; norm_num
    · rw [finiteNet2_table.2.1]
      have hg : finiteNet2Grade 6 2 = 3 / 10 := by
        dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
      rw [hg, finiteNet2Rate_three_tenths, Real.dist_eq]; norm_num
    · rw [finiteNet2Map_two, finiteNet2Map_six, excess_singleton_left, ptSetDist_real_eq_sInf]
      simp only [Set.image_insert_eq, Set.image_singleton]
      have hg : finiteNet2Grade 2 6 = 3 / 10 := by
        dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
      rw [hg, finiteNet2Rate_three_tenths, Real.dist_eq]; norm_num
    · rw [finiteNet2_table.2.2.1]
      have hg : finiteNet2Grade 3 1 = 3 / 5 := by
        dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
      rw [hg, finiteNet2Rate_three_fifths, Real.dist_eq]; norm_num
    · rw [finiteNet2Map_one, finiteNet2Map_three, excess_singleton]
      have hg : finiteNet2Grade 1 3 = 3 / 5 := by
        dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
      rw [hg, finiteNet2Rate_three_fifths]
      norm_num [Real.dist_eq]
    · rw [finiteNet2_table.2.2.2.1]
      have hg : finiteNet2Grade 2 0 = 3 / 5 := by
        dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
      rw [hg, finiteNet2Rate_three_fifths, Real.dist_eq]; norm_num
    · rw [finiteNet2Map_zero, finiteNet2Map_two, excess_singleton]
      have hg : finiteNet2Grade 0 2 = 3 / 5 := by
        dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
      rw [hg, finiteNet2Rate_three_fifths, Real.dist_eq]; norm_num
    · rw [finiteNet2_table.2.2.2.2]
      have hg : finiteNet2Grade 1 0 = 1 := by
        dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
      rw [hg, finiteNet2Rate_one, Real.dist_eq]; norm_num
    · rw [finiteNet2Map_zero, finiteNet2Map_one, excess_singleton]
      have hg : finiteNet2Grade 0 1 = 1 := by
        dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
      rw [hg, finiteNet2Rate_one, Real.dist_eq]; norm_num

/-- **Admissible threshold set $A = (0, 0.3]$ and diameter $N(\alpha) = 2$** on $A$ for the
Section `\label{sec:applications}` network (`Beg.tex:715-718`). -/
theorem finiteNet2_connectedThresholds :
    finiteNet2Digraph.connectedThresholds finiteNet2Set = Set.Ioc 0 (3 / 10) ∧
    ∀ α ∈ Set.Ioc (0 : ℝ) (3 / 10), finiteNet2Digraph.levelCutDiam finiteNet2Set α = 2 := by
  have h6K : (6 : ℝ) ∈ finiteNet2Set := by simp [finiteNet2Set]
  have h3K : (3 : ℝ) ∈ finiteNet2Set := by simp [finiteNet2Set]
  have h2K : (2 : ℝ) ∈ finiteNet2Set := by simp [finiteNet2Set]
  have h1K : (1 : ℝ) ∈ finiteNet2Set := by simp [finiteNet2Set]
  have h0K : (0 : ℝ) ∈ finiteNet2Set := by simp [finiteNet2Set]
  let D := (finiteNet2Digraph.symmLevelCut (3 / 10)).induce finiteNet2Set
  have e63 : D.Adj ⟨6, h6K⟩ ⟨3, h3K⟩ := by
    rw [Digraph.induce_adj, WeightedDigraph.symmLevelCut_adj, WeightedDigraph.levelCut_adj]
    have h1 : finiteNet2Digraph.Adj 6 3 :=
      (finiteNet2Digraph_adj 6 3).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    refine Or.inl ⟨h1, ?_⟩
    rw [finiteNet2Digraph_grade_of_adj h1]; dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
  have e62 : D.Adj ⟨6, h6K⟩ ⟨2, h2K⟩ := by
    rw [Digraph.induce_adj, WeightedDigraph.symmLevelCut_adj, WeightedDigraph.levelCut_adj]
    have h1 : finiteNet2Digraph.Adj 6 2 :=
      (finiteNet2Digraph_adj 6 2).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    refine Or.inl ⟨h1, ?_⟩
    rw [finiteNet2Digraph_grade_of_adj h1]; dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
  have e31 : D.Adj ⟨3, h3K⟩ ⟨1, h1K⟩ := by
    rw [Digraph.induce_adj, WeightedDigraph.symmLevelCut_adj, WeightedDigraph.levelCut_adj]
    have h1 : finiteNet2Digraph.Adj 3 1 :=
      (finiteNet2Digraph_adj 3 1).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
    refine Or.inl ⟨h1, ?_⟩
    rw [finiteNet2Digraph_grade_of_adj h1]; dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
  have e20 : D.Adj ⟨2, h2K⟩ ⟨0, h0K⟩ := by
    rw [Digraph.induce_adj, WeightedDigraph.symmLevelCut_adj, WeightedDigraph.levelCut_adj]
    have h1 : finiteNet2Digraph.Adj 2 0 :=
      (finiteNet2Digraph_adj 2 0).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
    refine Or.inl ⟨h1, ?_⟩
    rw [finiteNet2Digraph_grade_of_adj h1]; dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
  have e10 : D.Adj ⟨1, h1K⟩ ⟨0, h0K⟩ := by
    rw [Digraph.induce_adj, WeightedDigraph.symmLevelCut_adj, WeightedDigraph.levelCut_adj]
    have h1 : finiteNet2Digraph.Adj 1 0 :=
      (finiteNet2Digraph_adj 1 0).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨rfl, rfl⟩))))))))))
    refine Or.inl ⟨h1, ?_⟩
    rw [finiteNet2Digraph_grade_of_adj h1]; dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
  have hdiam_le2 : finiteNet2Digraph.levelCutDiam finiteNet2Set (3 / 10) ≤ 2 := by
    rw [WeightedDigraph.levelCutDiam_def, Digraph.ediam_le_iff]
    change ∀ u v : finiteNet2Set, D.edist u v ≤ 2
    have e36 : D.Adj ⟨3, h3K⟩ ⟨6, h6K⟩ :=
      Digraph.induce_adj.mpr (finiteNet2Digraph.symmLevelCut_symm _ (Digraph.induce_adj.mp e63))
    have e26 : D.Adj ⟨2, h2K⟩ ⟨6, h6K⟩ :=
      Digraph.induce_adj.mpr (finiteNet2Digraph.symmLevelCut_symm _ (Digraph.induce_adj.mp e62))
    have e13 : D.Adj ⟨1, h1K⟩ ⟨3, h3K⟩ :=
      Digraph.induce_adj.mpr (finiteNet2Digraph.symmLevelCut_symm _ (Digraph.induce_adj.mp e31))
    have e02 : D.Adj ⟨0, h0K⟩ ⟨2, h2K⟩ :=
      Digraph.induce_adj.mpr (finiteNet2Digraph.symmLevelCut_symm _ (Digraph.induce_adj.mp e20))
    have e01 : D.Adj ⟨0, h0K⟩ ⟨1, h1K⟩ :=
      Digraph.induce_adj.mpr (finiteNet2Digraph.symmLevelCut_symm _ (Digraph.induce_adj.mp e10))
    have d61 : D.edist ⟨6, h6K⟩ ⟨1, h1K⟩ ≤ 2 :=
      calc D.edist ⟨6, h6K⟩ ⟨1, h1K⟩ ≤ D.edist ⟨6, h6K⟩ ⟨3, h3K⟩ + D.edist ⟨3, h3K⟩ ⟨1, h1K⟩ :=
            Digraph.edist_triangle D ⟨6, h6K⟩ ⟨3, h3K⟩ ⟨1, h1K⟩
        _ ≤ 1 + 1 := add_le_add (Digraph.edist_le_of_adj e63) (Digraph.edist_le_of_adj e31)
        _ = 2 := by norm_num
    have d60 : D.edist ⟨6, h6K⟩ ⟨0, h0K⟩ ≤ 2 :=
      calc D.edist ⟨6, h6K⟩ ⟨0, h0K⟩ ≤ D.edist ⟨6, h6K⟩ ⟨2, h2K⟩ + D.edist ⟨2, h2K⟩ ⟨0, h0K⟩ :=
            Digraph.edist_triangle D ⟨6, h6K⟩ ⟨2, h2K⟩ ⟨0, h0K⟩
        _ ≤ 1 + 1 := add_le_add (Digraph.edist_le_of_adj e62) (Digraph.edist_le_of_adj e20)
        _ = 2 := by norm_num
    have d32 : D.edist ⟨3, h3K⟩ ⟨2, h2K⟩ ≤ 2 :=
      calc D.edist ⟨3, h3K⟩ ⟨2, h2K⟩ ≤ D.edist ⟨3, h3K⟩ ⟨6, h6K⟩ + D.edist ⟨6, h6K⟩ ⟨2, h2K⟩ :=
            Digraph.edist_triangle D ⟨3, h3K⟩ ⟨6, h6K⟩ ⟨2, h2K⟩
        _ ≤ 1 + 1 := add_le_add (Digraph.edist_le_of_adj e36) (Digraph.edist_le_of_adj e62)
        _ = 2 := by norm_num
    have d30 : D.edist ⟨3, h3K⟩ ⟨0, h0K⟩ ≤ 2 :=
      calc D.edist ⟨3, h3K⟩ ⟨0, h0K⟩ ≤ D.edist ⟨3, h3K⟩ ⟨1, h1K⟩ + D.edist ⟨1, h1K⟩ ⟨0, h0K⟩ :=
            Digraph.edist_triangle D ⟨3, h3K⟩ ⟨1, h1K⟩ ⟨0, h0K⟩
        _ ≤ 1 + 1 := add_le_add (Digraph.edist_le_of_adj e31) (Digraph.edist_le_of_adj e10)
        _ = 2 := by norm_num
    have d23 : D.edist ⟨2, h2K⟩ ⟨3, h3K⟩ ≤ 2 :=
      calc D.edist ⟨2, h2K⟩ ⟨3, h3K⟩ ≤ D.edist ⟨2, h2K⟩ ⟨6, h6K⟩ + D.edist ⟨6, h6K⟩ ⟨3, h3K⟩ :=
            Digraph.edist_triangle D ⟨2, h2K⟩ ⟨6, h6K⟩ ⟨3, h3K⟩
        _ ≤ 1 + 1 := add_le_add (Digraph.edist_le_of_adj e26) (Digraph.edist_le_of_adj e63)
        _ = 2 := by norm_num
    have d21 : D.edist ⟨2, h2K⟩ ⟨1, h1K⟩ ≤ 2 :=
      calc D.edist ⟨2, h2K⟩ ⟨1, h1K⟩ ≤ D.edist ⟨2, h2K⟩ ⟨0, h0K⟩ + D.edist ⟨0, h0K⟩ ⟨1, h1K⟩ :=
            Digraph.edist_triangle D ⟨2, h2K⟩ ⟨0, h0K⟩ ⟨1, h1K⟩
        _ ≤ 1 + 1 := add_le_add (Digraph.edist_le_of_adj e20) (Digraph.edist_le_of_adj e01)
        _ = 2 := by norm_num
    have d16 : D.edist ⟨1, h1K⟩ ⟨6, h6K⟩ ≤ 2 :=
      calc D.edist ⟨1, h1K⟩ ⟨6, h6K⟩ ≤ D.edist ⟨1, h1K⟩ ⟨3, h3K⟩ + D.edist ⟨3, h3K⟩ ⟨6, h6K⟩ :=
            Digraph.edist_triangle D ⟨1, h1K⟩ ⟨3, h3K⟩ ⟨6, h6K⟩
        _ ≤ 1 + 1 := add_le_add (Digraph.edist_le_of_adj e13) (Digraph.edist_le_of_adj e36)
        _ = 2 := by norm_num
    have d12 : D.edist ⟨1, h1K⟩ ⟨2, h2K⟩ ≤ 2 :=
      calc D.edist ⟨1, h1K⟩ ⟨2, h2K⟩ ≤ D.edist ⟨1, h1K⟩ ⟨0, h0K⟩ + D.edist ⟨0, h0K⟩ ⟨2, h2K⟩ :=
            Digraph.edist_triangle D ⟨1, h1K⟩ ⟨0, h0K⟩ ⟨2, h2K⟩
        _ ≤ 1 + 1 := add_le_add (Digraph.edist_le_of_adj e10) (Digraph.edist_le_of_adj e02)
        _ = 2 := by norm_num
    have d06 : D.edist ⟨0, h0K⟩ ⟨6, h6K⟩ ≤ 2 :=
      calc D.edist ⟨0, h0K⟩ ⟨6, h6K⟩ ≤ D.edist ⟨0, h0K⟩ ⟨2, h2K⟩ + D.edist ⟨2, h2K⟩ ⟨6, h6K⟩ :=
            Digraph.edist_triangle D ⟨0, h0K⟩ ⟨2, h2K⟩ ⟨6, h6K⟩
        _ ≤ 1 + 1 := add_le_add (Digraph.edist_le_of_adj e02) (Digraph.edist_le_of_adj e26)
        _ = 2 := by norm_num
    have d03 : D.edist ⟨0, h0K⟩ ⟨3, h3K⟩ ≤ 2 :=
      calc D.edist ⟨0, h0K⟩ ⟨3, h3K⟩ ≤ D.edist ⟨0, h0K⟩ ⟨1, h1K⟩ + D.edist ⟨1, h1K⟩ ⟨3, h3K⟩ :=
            Digraph.edist_triangle D ⟨0, h0K⟩ ⟨1, h1K⟩ ⟨3, h3K⟩
        _ ≤ 1 + 1 := add_le_add (Digraph.edist_le_of_adj e01) (Digraph.edist_le_of_adj e13)
        _ = 2 := by norm_num
    intro u v
    have hu := u.2; have hv := v.2
    simp only [finiteNet2Set, mem_insert_iff, mem_singleton_iff] at hu hv
    rcases hu with hu0 | hu1 | hu2 | hu3 | hu6 <;>
      rcases hv with hv0 | hv1 | hv2 | hv3 | hv6
    · have huv : u = v := Subtype.ext (hu0.trans hv0.symm); subst huv; simp
    · have hu' : u = ⟨0, h0K⟩ := Subtype.ext hu0; have hv' : v = ⟨1, h1K⟩ := Subtype.ext hv1
      subst hu' hv'; exact (Digraph.edist_le_of_adj e01).trans (by norm_num)
    · have hu' : u = ⟨0, h0K⟩ := Subtype.ext hu0; have hv' : v = ⟨2, h2K⟩ := Subtype.ext hv2
      subst hu' hv'; exact (Digraph.edist_le_of_adj e02).trans (by norm_num)
    · have hu' : u = ⟨0, h0K⟩ := Subtype.ext hu0; have hv' : v = ⟨3, h3K⟩ := Subtype.ext hv3
      subst hu' hv'; exact d03
    · have hu' : u = ⟨0, h0K⟩ := Subtype.ext hu0; have hv' : v = ⟨6, h6K⟩ := Subtype.ext hv6
      subst hu' hv'; exact d06
    · have hu' : u = ⟨1, h1K⟩ := Subtype.ext hu1; have hv' : v = ⟨0, h0K⟩ := Subtype.ext hv0
      subst hu' hv'; exact (Digraph.edist_le_of_adj e10).trans (by norm_num)
    · have huv : u = v := Subtype.ext (hu1.trans hv1.symm); subst huv; simp
    · have hu' : u = ⟨1, h1K⟩ := Subtype.ext hu1; have hv' : v = ⟨2, h2K⟩ := Subtype.ext hv2
      subst hu' hv'; exact d12
    · have hu' : u = ⟨1, h1K⟩ := Subtype.ext hu1; have hv' : v = ⟨3, h3K⟩ := Subtype.ext hv3
      subst hu' hv'; exact (Digraph.edist_le_of_adj e13).trans (by norm_num)
    · have hu' : u = ⟨1, h1K⟩ := Subtype.ext hu1; have hv' : v = ⟨6, h6K⟩ := Subtype.ext hv6
      subst hu' hv'; exact d16
    · have hu' : u = ⟨2, h2K⟩ := Subtype.ext hu2; have hv' : v = ⟨0, h0K⟩ := Subtype.ext hv0
      subst hu' hv'; exact (Digraph.edist_le_of_adj e20).trans (by norm_num)
    · have hu' : u = ⟨2, h2K⟩ := Subtype.ext hu2; have hv' : v = ⟨1, h1K⟩ := Subtype.ext hv1
      subst hu' hv'; exact d21
    · have huv : u = v := Subtype.ext (hu2.trans hv2.symm); subst huv; simp
    · have hu' : u = ⟨2, h2K⟩ := Subtype.ext hu2; have hv' : v = ⟨3, h3K⟩ := Subtype.ext hv3
      subst hu' hv'; exact d23
    · have hu' : u = ⟨2, h2K⟩ := Subtype.ext hu2; have hv' : v = ⟨6, h6K⟩ := Subtype.ext hv6
      subst hu' hv'; exact (Digraph.edist_le_of_adj e26).trans (by norm_num)
    · have hu' : u = ⟨3, h3K⟩ := Subtype.ext hu3; have hv' : v = ⟨0, h0K⟩ := Subtype.ext hv0
      subst hu' hv'; exact d30
    · have hu' : u = ⟨3, h3K⟩ := Subtype.ext hu3; have hv' : v = ⟨1, h1K⟩ := Subtype.ext hv1
      subst hu' hv'; exact (Digraph.edist_le_of_adj e31).trans (by norm_num)
    · have hu' : u = ⟨3, h3K⟩ := Subtype.ext hu3; have hv' : v = ⟨2, h2K⟩ := Subtype.ext hv2
      subst hu' hv'; exact d32
    · have huv : u = v := Subtype.ext (hu3.trans hv3.symm); subst huv; simp
    · have hu' : u = ⟨3, h3K⟩ := Subtype.ext hu3; have hv' : v = ⟨6, h6K⟩ := Subtype.ext hv6
      subst hu' hv'; exact (Digraph.edist_le_of_adj e36).trans (by norm_num)
    · have hu' : u = ⟨6, h6K⟩ := Subtype.ext hu6; have hv' : v = ⟨0, h0K⟩ := Subtype.ext hv0
      subst hu' hv'; exact d60
    · have hu' : u = ⟨6, h6K⟩ := Subtype.ext hu6; have hv' : v = ⟨1, h1K⟩ := Subtype.ext hv1
      subst hu' hv'; exact d61
    · have hu' : u = ⟨6, h6K⟩ := Subtype.ext hu6; have hv' : v = ⟨2, h2K⟩ := Subtype.ext hv2
      subst hu' hv'; exact (Digraph.edist_le_of_adj e62).trans (by norm_num)
    · have hu' : u = ⟨6, h6K⟩ := Subtype.ext hu6; have hv' : v = ⟨3, h3K⟩ := Subtype.ext hv3
      subst hu' hv'; exact (Digraph.edist_le_of_adj e63).trans (by norm_num)
    · have huv : u = v := Subtype.ext (hu6.trans hv6.symm); subst huv; simp
  have hdiam_ge2 : ∀ α : ℝ, (2 : ℕ∞) ≤ finiteNet2Digraph.levelCutDiam finiteNet2Set α := by
    intro α
    rw [WeightedDigraph.levelCutDiam_def]
    refine le_trans ?_ (Digraph.edist_le_ediam (u := ⟨6, h6K⟩) (v := ⟨0, h0K⟩))
    by_contra hlt
    push Not at hlt
    rw [Digraph.edist_def] at hlt
    have hex : ∃ p : TauCeti.ArrowWalk
        (((finiteNet2Digraph.symmLevelCut α).induce finiteNet2Set).AdjHom)
        ⟨6, h6K⟩ ⟨0, h0K⟩, (p.length : ℕ∞) < 2 := by
      by_contra hno
      push Not at hno
      exact not_le_of_gt hlt (le_iInf hno)
    rcases hex with ⟨p, hp⟩
    have hp_nat : p.length < 2 := Nat.cast_lt.mp hp
    generalize hu : (⟨6, h6K⟩ : finiteNet2Set) = u at p
    generalize hv : (⟨0, h0K⟩ : finiteNet2Set) = v at p
    cases p with
    | nil =>
      rw [← hu] at hv
      norm_num [Subtype.ext_iff] at hv
    | cons p1 e1 =>
      cases p1 with
      | nil =>
        have hadj1 := Digraph.induce_adj.mp e1.down
        rw [← hu, ← hv, WeightedDigraph.symmLevelCut_adj, WeightedDigraph.levelCut_adj,
          WeightedDigraph.levelCut_adj, finiteNet2Digraph_adj, finiteNet2Digraph_adj] at hadj1
        simp [finiteNet2Adj] at hadj1
      | cons _ _ =>
        simp [TauCeti.ArrowWalk.length] at hp_nat
  have hdiam_eq2 : ∀ α ∈ Set.Ioc (0 : ℝ) (3 / 10),
      finiteNet2Digraph.levelCutDiam finiteNet2Set α = 2 := fun α hα ↦
    le_antisymm ((finiteNet2Digraph.levelCutDiam_mono finiteNet2Set hα.2).trans hdiam_le2)
      (hdiam_ge2 α)
  have hdiam_top : ∀ α : ℝ, 3 / 10 < α →
      finiteNet2Digraph.levelCutDiam finiteNet2Set α = ⊤ := by
    intro α hα
    refine edist_eq_top_of_isolated (u := ⟨6, h6K⟩) (v := ⟨0, h0K⟩)
      (fun h ↦ by norm_num [Subtype.ext_iff] at h) fun w hw ↦ ?_
    have hadj := Digraph.induce_adj.mp hw
    rw [WeightedDigraph.symmLevelCut_adj, WeightedDigraph.levelCut_adj,
      WeightedDigraph.levelCut_adj] at hadj
    rcases hadj with ⟨h6w, hgr⟩ | ⟨hw6, hgr⟩
    · rw [finiteNet2Digraph_grade_of_adj h6w] at hgr
      rw [finiteNet2Digraph_adj] at h6w
      rcases h6w with h6 | ⟨_, hw3⟩ | ⟨h3, _⟩ | ⟨_, hw2⟩ | ⟨h2, _⟩ |
          ⟨h3, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h0, _⟩
      · exact Subtype.ext h6.symm
      · rw [hw3] at hgr; dsimp [finiteNet2Grade] at hgr
        split_ifs at hgr <;> norm_num at *; linarith
      · norm_num at h3
      · rw [hw2] at hgr; dsimp [finiteNet2Grade] at hgr
        split_ifs at hgr <;> norm_num at *; linarith
      · norm_num at h2
      · norm_num at h3
      · norm_num at h1
      · norm_num at h2
      · norm_num at h0
      · norm_num at h1
      · norm_num at h0
    · rw [finiteNet2Digraph_grade_of_adj hw6] at hgr
      rw [finiteNet2Digraph_adj] at hw6
      rcases hw6 with hw6' | ⟨_, h3⟩ | ⟨hw3, _⟩ | ⟨_, h2⟩ | ⟨hw2, _⟩ |
          ⟨_, h1⟩ | ⟨_, h3⟩ | ⟨_, h0⟩ | ⟨_, h2⟩ | ⟨_, h0⟩ | ⟨_, h1⟩
      · exact Subtype.ext hw6'
      · norm_num at h3
      · rw [hw3] at hgr; dsimp [finiteNet2Grade] at hgr
        split_ifs at hgr <;> norm_num at *; linarith
      · norm_num at h2
      · rw [hw2] at hgr; dsimp [finiteNet2Grade] at hgr
        split_ifs at hgr <;> norm_num at *; linarith
      · norm_num at h1
      · norm_num at h3
      · norm_num at h0
      · norm_num at h2
      · norm_num at h0
      · norm_num at h1
  refine ⟨?_, hdiam_eq2⟩
  ext α
  rw [WeightedDigraph.mem_connectedThresholds_iff, Set.mem_Ioc]
  refine ⟨fun ⟨⟨hα0, _⟩, hfin⟩ ↦ ⟨hα0, ?_⟩, fun hα ↦ ⟨⟨hα.1, hα.2.trans (by norm_num)⟩, ?_⟩⟩
  · by_contra hgt
    push Not at hgt
    rw [hdiam_top α hgt] at hfin
    exact lt_irrefl _ hfin
  · rw [hdiam_eq2 α hα]
    exact WithTop.coe_lt_top 2

/-- **First orbit $6 \to 3 \to 1 \to 0$ in the Section `\label{sec:applications}` network**:
with grades $(0.3, 0.6, 1)$ and gaps $(3, 2, 1)$, the grade-adaptive bound certifies exact
termination at step $3$ ($a_4 \le 0$), whereas the single-threshold bound at $\alpha = 0.3$ gives
$0.8^3 \cdot 3 = 192/125 = 1.536$. -/
theorem finiteNet2_branch1_orbit :
    let x : ℕ → ℝ := fun | 0 => 6 | 1 => 3 | 2 => 1 | _ + 3 => 0
    (∀ n, x n ∈ finiteNet2Set) ∧
    (∀ n, x (n + 1) ∈ finiteNet2Map (x n)) ∧
    (∀ n, (finiteNet2Digraph.levelCut (3 / 10)).Adj (x n) (x (n + 1))) ∧
    finiteNet2Digraph.grade (x 0) (x 1) = 3 / 10 ∧
    finiteNet2Digraph.grade (x 1) (x 2) = 3 / 5 ∧
    finiteNet2Digraph.grade (x 2) (x 3) = 1 ∧
    dist (x 0) (x 1) = 3 ∧ dist (x 1) (x 2) = 2 ∧ dist (x 2) (x 3) = 1 ∧
    (∏ k ∈ Finset.Icc 1 3, finiteNet2Rate (finiteNet2Digraph.grade (x (k - 1)) (x k))) *
      dist (x 0) (x 1) = 0 ∧
    finiteNet2Rate (3 / 10) ^ 3 * dist (x 0) (x 1) = 192 / 125 := by
  dsimp only
  let x : ℕ → ℝ := fun | 0 => 6 | 1 => 3 | 2 => 1 | _ + 3 => 0
  have hxK : ∀ n, x n ∈ finiteNet2Set := by
    intro n; rcases n with _ | _ | _ | k <;> simp [x, finiteNet2Set]
  have hxF : ∀ n, x (n + 1) ∈ finiteNet2Map (x n) := by
    intro n; rcases n with _ | _ | _ | k
    · simp only [x]; rw [finiteNet2Map_six]; simp
    · simp only [x]; rw [finiteNet2Map_three]; simp
    · simp only [x]; rw [finiteNet2Map_one]; simp
    · simp only [x]; rw [finiteNet2Map_zero]; simp
  have hadj : ∀ n, (finiteNet2Digraph.levelCut (3 / 10)).Adj (x n) (x (n + 1)) := by
    intro n; rw [WeightedDigraph.levelCut_adj]
    rcases n with _ | _ | _ | k
    · have h1 : finiteNet2Digraph.Adj 6 3 :=
        (finiteNet2Digraph_adj 6 3).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      refine ⟨h1, ?_⟩; rw [finiteNet2Digraph_grade_of_adj h1]
      dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
    · have h1 : finiteNet2Digraph.Adj 3 1 :=
        (finiteNet2Digraph_adj 3 1).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))
      refine ⟨h1, ?_⟩; rw [finiteNet2Digraph_grade_of_adj h1]
      dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
    · have h1 : finiteNet2Digraph.Adj 1 0 :=
        (finiteNet2Digraph_adj 1 0).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨rfl, rfl⟩))))))))))
      refine ⟨h1, ?_⟩; rw [finiteNet2Digraph_grade_of_adj h1]
      dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
    · have h1 : finiteNet2Digraph.Adj 0 0 := (finiteNet2Digraph_adj 0 0).mpr (Or.inl rfl)
      refine ⟨h1, ?_⟩; rw [finiteNet2Digraph_grade_of_adj h1]
      dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
  have hg1 : finiteNet2Digraph.grade (x 0) (x 1) = 3 / 10 := by
    have h1 := ((WeightedDigraph.levelCut_adj _ _ _ _).mp (hadj 0)).1
    rw [finiteNet2Digraph_grade_of_adj h1]; dsimp [x, finiteNet2Grade]; split_ifs <;> norm_num at *
  have hg2 : finiteNet2Digraph.grade (x 1) (x 2) = 3 / 5 := by
    have h1 := ((WeightedDigraph.levelCut_adj _ _ _ _).mp (hadj 1)).1
    rw [finiteNet2Digraph_grade_of_adj h1]; dsimp [x, finiteNet2Grade]; split_ifs <;> norm_num at *
  have hg3 : finiteNet2Digraph.grade (x 2) (x 3) = 1 := by
    have h1 := ((WeightedDigraph.levelCut_adj _ _ _ _).mp (hadj 2)).1
    rw [finiteNet2Digraph_grade_of_adj h1]; dsimp [x, finiteNet2Grade]; split_ifs <;> norm_num at *
  have hIcc3 : Finset.Icc 1 3 = {1, 2, 3} := by decide
  refine ⟨hxK, hxF, hadj, hg1, hg2, hg3,
    by norm_num [Real.dist_eq],
    by norm_num [Real.dist_eq],
    by norm_num [Real.dist_eq], ?_, ?_⟩
  · rw [hIcc3]
    simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
    change finiteNet2Rate (finiteNet2Digraph.grade (x 0) (x 1)) *
      (finiteNet2Rate (finiteNet2Digraph.grade (x 1) (x 2)) *
        finiteNet2Rate (finiteNet2Digraph.grade (x 2) (x 3))) * dist (x 0) (x 1) = 0
    rw [hg1, hg2, hg3, finiteNet2Rate_three_tenths, finiteNet2Rate_three_fifths, finiteNet2Rate_one]
    ring
  · rw [finiteNet2Rate_three_tenths]
    norm_num [Real.dist_eq]

/-- **Second orbit $6 \to 2 \to 0$ in the Section `\label{sec:applications}` network**:
selecting $x_1 = 2 \in F(6)$ yields the two-step branch $6 \to 2 \to 0 \to 0 \to \cdots$ with
edge grades $(0.3, 0.6)$ reaching the fixed point $0$ at step $2$. -/
theorem finiteNet2_branch2_orbit :
    let x : ℕ → ℝ := fun | 0 => 6 | 1 => 2 | _ + 2 => 0
    (∀ n, x n ∈ finiteNet2Set) ∧
    (∀ n, x (n + 1) ∈ finiteNet2Map (x n)) ∧
    (∀ n, (finiteNet2Digraph.levelCut (3 / 10)).Adj (x n) (x (n + 1))) ∧
    finiteNet2Digraph.grade (x 0) (x 1) = 3 / 10 ∧
    finiteNet2Digraph.grade (x 1) (x 2) = 3 / 5 ∧
    x 2 ∈ finiteNet2Map (x 2) := by
  dsimp only
  let x : ℕ → ℝ := fun | 0 => 6 | 1 => 2 | _ + 2 => 0
  have hxK : ∀ n, x n ∈ finiteNet2Set := by
    intro n; rcases n with _ | _ | k <;> simp [x, finiteNet2Set]
  have hxF : ∀ n, x (n + 1) ∈ finiteNet2Map (x n) := by
    intro n; rcases n with _ | _ | k
    · simp only [x]; rw [finiteNet2Map_six]; simp
    · simp only [x]; rw [finiteNet2Map_two]; simp
    · simp only [x]; rw [finiteNet2Map_zero]; simp
  have hadj : ∀ n, (finiteNet2Digraph.levelCut (3 / 10)).Adj (x n) (x (n + 1)) := by
    intro n; rw [WeightedDigraph.levelCut_adj]
    rcases n with _ | _ | k
    · have h1 : finiteNet2Digraph.Adj 6 2 :=
        (finiteNet2Digraph_adj 6 2).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      refine ⟨h1, ?_⟩; rw [finiteNet2Digraph_grade_of_adj h1]
      dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
    · have h1 : finiteNet2Digraph.Adj 2 0 :=
        (finiteNet2Digraph_adj 2 0).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))))
      refine ⟨h1, ?_⟩; rw [finiteNet2Digraph_grade_of_adj h1]
      dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
    · have h1 : finiteNet2Digraph.Adj 0 0 := (finiteNet2Digraph_adj 0 0).mpr (Or.inl rfl)
      refine ⟨h1, ?_⟩; rw [finiteNet2Digraph_grade_of_adj h1]
      dsimp [finiteNet2Grade]; split_ifs <;> norm_num at *
  have hg1 : finiteNet2Digraph.grade (x 0) (x 1) = 3 / 10 := by
    have h1 := ((WeightedDigraph.levelCut_adj _ _ _ _).mp (hadj 0)).1
    rw [finiteNet2Digraph_grade_of_adj h1]; dsimp [x, finiteNet2Grade]; split_ifs <;> norm_num at *
  have hg2 : finiteNet2Digraph.grade (x 1) (x 2) = 3 / 5 := by
    have h1 := ((WeightedDigraph.levelCut_adj _ _ _ _).mp (hadj 1)).1
    rw [finiteNet2Digraph_grade_of_adj h1]; dsimp [x, finiteNet2Grade]; split_ifs <;> norm_num at *
  refine ⟨hxK, hxF, hadj, hg1, hg2, ?_⟩
  rw [finiteNet2Map_zero]
  exact mem_singleton 0

end ExampleNetwork2

end Papers.arxiv_2610_32240
