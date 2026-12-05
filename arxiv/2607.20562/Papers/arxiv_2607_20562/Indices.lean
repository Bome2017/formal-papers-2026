module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meysam Taheri-Dehkordi, Amir Hossein
   Nokhodkar, Gholam Hossein Fath-Tabar, "Sharp Bounds on Diminished Sombor Index",
   arXiv:2607.20562 (v1), https://arxiv.org/abs/2607.20562. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.HyperZagreb
public import PaperLib.Combinatorics.TopologicalIndex.Irregularity
public import PaperLib.Combinatorics.TopologicalIndex.Parametric
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diminished Sombor, Harmonic, Total Irregularity Indices, and Graph Characterizations

This module builds on the canonical topological-index carriers in
`PaperLib.Combinatorics.TopologicalIndex` (`firstZagrebIndex`, `secondZagrebIndex`,
`forgottenIndex`, `somborIndex`, `randicIndex`, `degreeTopologicalIndex`, `gaWeight`,
`albertsonIrregularity`, `sigmaIrregularity`, `sigmaTotalIrregularity`, `firstHyperZagrebIndex`,
`isiIndex`, `IsRegular`, `IsBiregularOfDegrees`) and defines the remaining invariants of
Taheri-Dehkordi, Nokhodkar, and Fath-Tabar, *Sharp Bounds on Diminished Sombor Index*
(`arXiv:2607.20562v1`):

1. `diminishedSomborIndex` ($DSO(G) = \sum_{uv \in E(G)} \frac{\sqrt{d_u^2 + d_v^2}}{d_u + d_v}$),
2. `harmonicIndex` ($H(G) = \sum_{uv \in E(G)} \frac{2}{d_u + d_v}$),
3. `totalIrregularityIndex` ($irr_t(G) = \sum_{\{u, v\} \subseteq V(G)} |d_u - d_v|$).

It also establishes exact evaluations on regular and semiregular bipartite graphs, the Zagreb
identities $\sigma(G) = F(G) - 2 M_2(G)$ and $\sigma_t(G) = |V|\,M_1(G) - 4|E|^2$,
Lemma `\ref{const}` characterizing connected graphs with constant $d_u^2 + d_v^2$ on edges, and
concrete non-vacuity witnesses on $K_2$, $K_3$, and $K_{1, 3}$.

## Main declarations

- **Index definitions**:
  `Papers.arxiv_2607_20562.diminishedSomborWeight`,
  `Papers.arxiv_2607_20562.diminishedSomborIndex`,
  `Papers.arxiv_2607_20562.harmonicIndex`,
  `Papers.arxiv_2607_20562.totalIrregularityIndex`.
- **Algebraic identities and regular/bipartite evaluations**:
  `Papers.arxiv_2607_20562.sigmaIrregularity_eq_forgotten_sub_two_secondZagreb`,
  `Papers.arxiv_2607_20562.sigmaTotalIrregularity_eq_card_mul_firstZagreb_sub_four_sq`,
  `Papers.arxiv_2607_20562.albertsonIrregularity_add_compl_eq_totalIrregularityIndex`,
  `Papers.arxiv_2607_20562.diminishedSomborIndex_of_isRegularOfDegree`,
  `Papers.arxiv_2607_20562.diminishedSomborIndex_of_isBiregularOfDegrees`,
  `Papers.arxiv_2607_20562.geometricArithmeticIndex_of_isBiregularOfDegrees`.
- **Structural characterizations**:
  `Papers.arxiv_2607_20562.isRegular_or_isBiregularOfDegrees_of_edge_sq_add_sq_const`,
  `Papers.arxiv_2607_20562.edge_deg_pair_max_min_iff`,
  `Papers.arxiv_2607_20562.forall_adj_degree_eq_one_iff_iso_K2`.

## Source correspondence

Corresponds to `22_1_.tex` (`arXiv:2607.20562v1`):
- Section 1 (definitions of $H(G)$, $irr_t(G)$, and $DSO(G)$):
  `harmonicIndex`, `totalIrregularityIndex`, `diminishedSomborIndex`.
- : `isRegular_or_isBiregularOfDegrees_of_edge_sq_add_sq_const`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20562

open Finset SimpleGraph

/-! ### 0. Private Helpers -/

section Helpers

private lemma one_le_degree_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩

private lemma degree_pos_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) :
    0 < (G.degree u : ℝ) ∧ 0 < (G.degree v : ℝ) :=
  ⟨Nat.cast_pos.mpr (one_le_degree_of_adj h), Nat.cast_pos.mpr (one_le_degree_of_adj h.symm)⟩

private lemma edgeDegreeSum_pos_of_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {w : ℕ → ℕ → ℝ} (hw : ∀ x y, w x y = w y x)
    (hne : G.edgeFinset.Nonempty)
    (hpos : ∀ u v, G.Adj u v → 0 < w (G.degree u) (G.degree v)) :
    0 < G.edgeDegreeSum w hw := by
  rw [edgeDegreeSum_def, edgeWeightSum_def]
  refine Finset.sum_pos (fun e he ↦ ?_) hne
  induction e using Sym2.ind with
  | _ u v => exact hpos u v (G.mem_edgeFinset.mp he)

end Helpers

/-! ### 1. Diminished Sombor, Geometric-Arithmetic, Harmonic, and Total Irregularity Indices -/

section IndexDefinitions

variable {V : Type*}

/-- The diminished Sombor edge weight $\phi_{DSO}(x, y) = \frac{\sqrt{x^2 + y^2}}{x + y}$. -/
noncomputable def diminishedSomborWeight (x y : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + y ^ 2) / (x + y)

/-- Definitional unfolding of `diminishedSomborWeight`. -/
theorem diminishedSomborWeight_def (x y : ℝ) :
    diminishedSomborWeight x y = Real.sqrt (x ^ 2 + y ^ 2) / (x + y) :=
  rfl

/-- Symmetry of `diminishedSomborWeight`. -/
theorem diminishedSomborWeight_comm (x y : ℝ) :
    diminishedSomborWeight x y = diminishedSomborWeight y x := by
  rw [diminishedSomborWeight_def, diminishedSomborWeight_def, add_comm (x ^ 2), add_comm x]

/-- Diagonal evaluation $\phi_{DSO}(d, d) = \frac{1}{\sqrt{2}}$ for `0 < d`. -/
theorem diminishedSomborWeight_self {d : ℝ} (hd : 0 < d) :
    diminishedSomborWeight d d = 1 / Real.sqrt 2 := by
  rw [diminishedSomborWeight_def, show d ^ 2 + d ^ 2 = 2 * d ^ 2 by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hd.le, show d + d = 2 * d by ring]
  have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc Real.sqrt 2 * d / (2 * d)
      = Real.sqrt 2 * d / (Real.sqrt 2 * Real.sqrt 2 * d) := by rw [hsq]
    _ = 1 / Real.sqrt 2 := by field_simp [h2, hd.ne']

/-- Nonnegativity of `diminishedSomborWeight` when `0 ≤ x + y`. -/
theorem diminishedSomborWeight_nonneg {x y : ℝ} (hxy : 0 ≤ x + y) :
    0 ≤ diminishedSomborWeight x y :=
  div_nonneg (Real.sqrt_nonneg _) hxy

/-- Strict positivity of `diminishedSomborWeight` when `0 < x` and `0 < y`. -/
theorem diminishedSomborWeight_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < diminishedSomborWeight x y :=
  div_pos (Real.sqrt_pos.mpr (by positivity)) (by linarith)

/-- The **Diminished Sombor index**
$DSO(G) = \sum_{uv \in E(G)} \frac{\sqrt{d_u^2 + d_v^2}}{d_u + d_v}$ of a finite simple graph. -/
noncomputable def diminishedSomborIndex [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  G.edgeDegreeSum (fun x y ↦ diminishedSomborWeight (x : ℝ) (y : ℝ))
    (fun _ _ ↦ diminishedSomborWeight_comm _ _)

/-- Definitional unfolding of `diminishedSomborIndex`. -/
theorem diminishedSomborIndex_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    diminishedSomborIndex G =
      G.edgeDegreeSum (fun x y ↦ diminishedSomborWeight (x : ℝ) (y : ℝ))
        (fun _ _ ↦ diminishedSomborWeight_comm _ _) :=
  rfl

/-- Nonnegativity of `diminishedSomborIndex`. -/
theorem diminishedSomborIndex_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ diminishedSomborIndex G :=
  G.edgeDegreeSum_nonneg _ fun _ _ _ ↦ diminishedSomborWeight_nonneg (by positivity)

/-- Strict positivity of `diminishedSomborIndex` when `G` has at least one edge. -/
theorem diminishedSomborIndex_pos [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : G.edgeFinset.Nonempty) : 0 < diminishedSomborIndex G :=
  edgeDegreeSum_pos_of_adj G _ hne fun _ _ h ↦ by
    obtain ⟨hu, hv⟩ := degree_pos_of_adj h
    exact diminishedSomborWeight_pos hu hv

/-- The **Harmonic index** $H(G) = \sum_{uv \in E(G)} \frac{2}{d_u + d_v}$ of a finite simple
graph. -/
noncomputable def harmonicIndex [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  G.edgeDegreeSum (fun x y ↦ 2 / ((x : ℝ) + (y : ℝ))) (fun _ _ ↦ by rw [add_comm])

/-- Definitional unfolding of `harmonicIndex`. -/
theorem harmonicIndex_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    harmonicIndex G =
      G.edgeDegreeSum (fun x y ↦ 2 / ((x : ℝ) + (y : ℝ))) (fun _ _ ↦ by rw [add_comm]) :=
  rfl

/-- Nonnegativity of `harmonicIndex`. -/
theorem harmonicIndex_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ harmonicIndex G :=
  G.edgeDegreeSum_nonneg _ fun _ _ _ ↦ by positivity

/-- Strict positivity of `harmonicIndex` when `G` has at least one edge. -/
theorem harmonicIndex_pos [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hne : G.edgeFinset.Nonempty) : 0 < harmonicIndex G :=
  edgeDegreeSum_pos_of_adj G _ hne fun _ _ h ↦ by
    obtain ⟨hu, hv⟩ := degree_pos_of_adj h
    positivity

/-- The **total irregularity index**
$irr_t(G) = \sum_{\{u, v\} \subseteq V(G)} |d_u - d_v|$ of a finite simple graph. -/
noncomputable def totalIrregularityIndex [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  (∑ u : V, ∑ v : V, |(G.degree u : ℝ) - (G.degree v : ℝ)|) / 2

/-- Definitional unfolding of `totalIrregularityIndex`. -/
theorem totalIrregularityIndex_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    totalIrregularityIndex G =
      (∑ u : V, ∑ v : V, |(G.degree u : ℝ) - (G.degree v : ℝ)|) / 2 :=
  rfl

/-- Nonnegativity of `totalIrregularityIndex`. -/
theorem totalIrregularityIndex_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ totalIrregularityIndex G := by
  rw [totalIrregularityIndex_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    zero_le_two

/-- Unordered-pair edge-sum representation of `totalIrregularityIndex` over `(⊤ : SimpleGraph V)`.
-/
theorem totalIrregularityIndex_eq_sum_top_edgeFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    totalIrregularityIndex G =
      (⊤ : SimpleGraph V).edgeWeightSum
        (fun u v ↦ |(G.degree u : ℝ) - (G.degree v : ℝ)|) (fun _ _ ↦ abs_sub_comm _ _) := by
  classical
  have hpair :
      2 * (⊤ : SimpleGraph V).edgeWeightSum
        (fun u v ↦ |(G.degree u : ℝ) - (G.degree v : ℝ)|) (fun _ _ ↦ abs_sub_comm _ _) =
      ∑ u : V, ∑ v : V, if (⊤ : SimpleGraph V).Adj u v then
        |(G.degree u : ℝ) - (G.degree v : ℝ)| else 0 := by
    let w : V → V → ℝ := fun u v ↦ |(G.degree u : ℝ) - (G.degree v : ℝ)|
    have hw : ∀ u v, w u v = w v u := fun _ _ ↦ abs_sub_comm _ _
    let f : Sym2 V → ℝ := Sym2.lift ⟨w, hw⟩
    have hdouble :
        ∑ u : V, ∑ v : V, (if (⊤ : SimpleGraph V).Adj u v then w u v else 0) =
        ∑ d : (⊤ : SimpleGraph V).Dart, f d.edge := by
      rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
      exact Finset.sum_bij
        (fun p hp ↦ (⟨p, (Finset.mem_filter.mp hp).2⟩ : (⊤ : SimpleGraph V).Dart))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Dart.toProd h)
        (fun d _ ↦ ⟨d.toProd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩, rfl⟩)
        fun _ _ ↦ rfl
    have hfiber : ∑ d : (⊤ : SimpleGraph V).Dart, f d.edge =
        2 * (⊤ : SimpleGraph V).edgeWeightSum w hw := by
      rw [edgeWeightSum_def, ← Finset.sum_fiberwise_of_maps_to (g := Dart.edge)
        (t := (⊤ : SimpleGraph V).edgeFinset)
        (fun d _ ↦ (⊤ : SimpleGraph V).mem_edgeFinset.mpr d.edge_mem), Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Finset.sum_congr rfl (g := fun _ ↦ f e) (fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]),
        Finset.sum_const, (⊤ : SimpleGraph V).dart_edge_fiber_card e
          ((⊤ : SimpleGraph V).mem_edgeFinset.mp he),
        nsmul_eq_mul, Nat.cast_ofNat]
    exact hfiber.symm.trans hdouble.symm
  have hdiag :
      (∑ u : V, ∑ v : V, if (⊤ : SimpleGraph V).Adj u v then
        |(G.degree u : ℝ) - (G.degree v : ℝ)| else 0) =
      ∑ u : V, ∑ v : V, |(G.degree u : ℝ) - (G.degree v : ℝ)| := by
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : u = v
    · subst huv; simp
    · simp [top_adj, huv]
  rw [totalIrregularityIndex_def]
  linarith

end IndexDefinitions

/-! ### 2. Algebraic Identities and Regular / Biregular Evaluations -/

section IdentitiesAndEvaluations

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Identity $\sigma(G) = F(G) - 2 M_2(G)$ relating $\sigma$-irregularity to the forgotten and
second Zagreb indices. -/
theorem sigmaIrregularity_eq_forgotten_sub_two_secondZagreb :
    G.sigmaIrregularity = G.forgottenIndex - 2 * G.secondZagrebIndex := by
  rw [sigmaIrregularity_def, forgottenIndex_def, secondZagrebIndex_def, edgeDegreeSum_def,
    edgeDegreeSum_def, edgeDegreeSum_def, edgeWeightSum_def, edgeWeightSum_def, edgeWeightSum_def,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Sym2.lift_mk]
    ring

/-- Identity $\sigma_t(G) = |V|\,M_1(G) - 4|E(G)|^2$ for the total $\sigma$-irregularity. -/
theorem sigmaTotalIrregularity_eq_card_mul_firstZagreb_sub_four_sq :
    G.sigmaTotalIrregularity =
      (Fintype.card V : ℝ) * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) ^ 2 := by
  have h2 := G.two_mul_sigmaTotalIrregularity_eq_sum_pairs
  have hM1 : ∑ u : V, (G.degree u : ℝ) ^ 2 = G.firstZagrebIndex :=
    G.firstZagrebIndex_eq_sum_degree_sq.symm
  have hdeg : ∑ u : V, (G.degree u : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hexp :
      ∑ u : V, ∑ v : V, ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2 =
        2 * ((Fintype.card V : ℝ) * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) ^ 2) := by
    calc ∑ u : V, ∑ v : V, ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2
        = ∑ u : V, ∑ v : V,
            ((G.degree u : ℝ) ^ 2 - 2 * (G.degree u : ℝ) * (G.degree v : ℝ) +
              (G.degree v : ℝ) ^ 2) := by
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
      _ = (∑ u : V, ∑ _v : V, (G.degree u : ℝ) ^ 2) -
            (∑ u : V, ∑ v : V, 2 * (G.degree u : ℝ) * (G.degree v : ℝ)) +
            (∑ _u : V, ∑ v : V, (G.degree v : ℝ) ^ 2) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (Fintype.card V : ℝ) * (∑ u : V, (G.degree u : ℝ) ^ 2) -
            2 * (∑ u : V, (G.degree u : ℝ)) * (∑ v : V, (G.degree v : ℝ)) +
            (Fintype.card V : ℝ) * (∑ v : V, (G.degree v : ℝ) ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
            ← Finset.sum_mul, mul_assoc]
      _ = 2 * ((Fintype.card V : ℝ) * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) ^ 2) := by
          rw [hM1, hdeg]
          ring
  linarith

/-- Decomposition $irr_t(G) = Alb(G) + \sum_{\{u, v\} \notin E(G)} |d_u - d_v|$ over edges and
non-edges of `G`. -/
theorem albertsonIrregularity_add_compl_eq_totalIrregularityIndex [DecidableEq V] :
    G.albertsonIrregularity +
      Gᶜ.edgeWeightSum (fun u v ↦ |(G.degree u : ℝ) - (G.degree v : ℝ)|)
        (fun _ _ ↦ abs_sub_comm _ _) =
      totalIrregularityIndex G := by
  classical
  rw [totalIrregularityIndex_eq_sum_top_edgeFinset, albertsonIrregularity_def, edgeDegreeSum_def,
    edgeWeightSum_def, edgeWeightSum_def, edgeWeightSum_def]
  have hmem : ∀ e : Sym2 V, e ∈ (⊤ : SimpleGraph V).edgeFinset ↔
      e ∈ G.edgeFinset ∨ e ∈ Gᶜ.edgeFinset := by
    intro e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_edgeFinset]
      by_cases hadj : G.Adj u v
      · exact ⟨fun _ ↦ Or.inl hadj, fun _ ↦ G.ne_of_adj hadj⟩
      · exact ⟨fun hne ↦ Or.inr ⟨hne, hadj⟩,
          fun h ↦ h.elim (fun h1 ↦ absurd h1 hadj) (fun h2 ↦ h2.1)⟩
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    rw [Finset.mem_union, hmem]
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e heG heGc
    rw [mem_edgeFinset] at heG heGc
    induction e using Sym2.ind with
    | _ u v => exact heGc.2 heG
  rw [← hunion, Finset.sum_union hdisj]

/-- On an `(r, s)`-biregular graph, any symmetric degree-based sum evaluates to
`|E(G)| * w r s`. -/
theorem edgeDegreeSum_eq_of_isBiregularOfDegrees {r s : ℕ}
    (hb : G.IsBiregularOfDegrees r s) (w : ℕ → ℕ → ℝ) (hw : ∀ x y, w x y = w y x) :
    G.edgeDegreeSum w hw = (#G.edgeFinset : ℝ) * w r s := by
  refine (G.edgeDegreeSum_congr hw (fun _ _ ↦ rfl) fun u v huv ↦ ?_).trans
    (G.edgeDegreeSum_const (w r s))
  rcases hb.2 huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [hu, hv]
  · rw [hu, hv, hw]

/-- Exact evaluation of `diminishedSomborIndex` on an `r`-regular graph (`0 < r`):
$DSO(G) = \frac{|E(G)|}{\sqrt{2}}$. -/
theorem diminishedSomborIndex_of_isRegularOfDegree {r : ℕ} (hr : 0 < r)
    (hreg : G.IsRegularOfDegree r) :
    diminishedSomborIndex G = (#G.edgeFinset : ℝ) / Real.sqrt 2 := by
  rw [diminishedSomborIndex_def, hreg.edgeDegreeSum_eq,
    diminishedSomborWeight_self (Nat.cast_pos.mpr hr), mul_one_div]

/-- Exact evaluation of `diminishedSomborIndex` on an `(r, s)`-biregular graph:
$DSO(G) = |E(G)| \frac{\sqrt{r^2 + s^2}}{r + s}$. -/
theorem diminishedSomborIndex_of_isBiregularOfDegrees {r s : ℕ}
    (hb : G.IsBiregularOfDegrees r s) :
    diminishedSomborIndex G =
      (#G.edgeFinset : ℝ) * (Real.sqrt ((r : ℝ) ^ 2 + (s : ℝ) ^ 2) / ((r : ℝ) + (s : ℝ))) := by
  rw [diminishedSomborIndex_def, edgeDegreeSum_eq_of_isBiregularOfDegrees G hb,
    diminishedSomborWeight_def]

/-- Exact evaluation of the geometric-arithmetic index `G.degreeTopologicalIndex gaWeight` on
an `(r, s)`-biregular graph: $GA(G) = |E(G)| \frac{2\sqrt{rs}}{r + s}$. -/
theorem geometricArithmeticIndex_of_isBiregularOfDegrees {r s : ℕ}
    (hb : G.IsBiregularOfDegrees r s) :
    G.degreeTopologicalIndex gaWeight =
      (#G.edgeFinset : ℝ) * (2 * Real.sqrt ((r : ℝ) * (s : ℝ)) / ((r : ℝ) + (s : ℝ))) := by
  rw [G.degreeTopologicalIndex_eq_edgeDegreeSum gaWeight gaWeight_comm,
    edgeDegreeSum_eq_of_isBiregularOfDegrees G hb, gaWeight_def]

/-- Exact evaluation of `harmonicIndex` on an `r`-regular graph (`0 < r`):
$H(G) = \frac{|E(G)|}{r}$. -/
theorem harmonicIndex_of_isRegularOfDegree {r : ℕ} (hr : 0 < r) (hreg : G.IsRegularOfDegree r) :
    harmonicIndex G = (#G.edgeFinset : ℝ) / (r : ℝ) := by
  rw [harmonicIndex_def, hreg.edgeDegreeSum_eq]
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  rw [show (r : ℝ) + (r : ℝ) = 2 * (r : ℝ) by ring]
  field_simp [hr']

/-- Exact evaluation of `harmonicIndex` on an `(r, s)`-biregular graph:
$H(G) = \frac{2|E(G)|}{r + s}$. -/
theorem harmonicIndex_of_isBiregularOfDegrees {r s : ℕ}
    (hb : G.IsBiregularOfDegrees r s) :
    harmonicIndex G = (#G.edgeFinset : ℝ) * (2 / ((r : ℝ) + (s : ℝ))) := by
  rw [harmonicIndex_def, edgeDegreeSum_eq_of_isBiregularOfDegrees G hb]

/-- Exact evaluation of `isiIndex` on an `r`-regular graph:
$ISI(G) = \frac{|E(G)| \cdot r}{2}$. -/
theorem isiIndex_of_isRegularOfDegree {r : ℕ} (hreg : G.IsRegularOfDegree r) :
    G.isiIndex = (#G.edgeFinset : ℝ) * (r : ℝ) / 2 := by
  rw [← G.generalInverseSumIndegIndex_one, hreg.generalInverseSumIndegIndex_eq, Real.rpow_one]
  ring

/-- Exact evaluation of `isiIndex` on an `(r, s)`-biregular graph:
$ISI(G) = |E(G)| \frac{rs}{r + s}$. -/
theorem isiIndex_of_isBiregularOfDegrees {r s : ℕ} (hb : G.IsBiregularOfDegrees r s) :
    G.isiIndex = (#G.edgeFinset : ℝ) * (((r : ℝ) * (s : ℝ)) / ((r : ℝ) + (s : ℝ))) := by
  rw [G.isiIndex_eq_edgeDegreeSum, edgeDegreeSum_eq_of_isBiregularOfDegrees G hb, isiWeight_def]

/-- Exact evaluation of `firstZagrebIndex` on an `(r, s)`-biregular graph:
$M_1(G) = |E(G)|(r + s)$. -/
theorem firstZagrebIndex_of_isBiregularOfDegrees {r s : ℕ} (hb : G.IsBiregularOfDegrees r s) :
    G.firstZagrebIndex = (#G.edgeFinset : ℝ) * ((r : ℝ) + (s : ℝ)) := by
  rw [firstZagrebIndex_def, edgeDegreeSum_eq_of_isBiregularOfDegrees G hb]

end IdentitiesAndEvaluations

/-! ### 3. Structural Extremal Characterizations (Lemma `\ref{const}` and Rigid Cases) -/

section Characterizations

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On a connected graph with at least one edge, every edge has endpoint degrees `(r, r)` if and
only if `G` is `r`-regular. -/
theorem forall_adj_degree_eq_iff_isRegularOfDegree (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) (r : ℕ) :
    (∀ u v, G.Adj u v → G.degree u = r ∧ G.degree v = r) ↔ G.IsRegularOfDegree r := by
  refine ⟨fun h u ↦ ?_, fun hreg u v _ ↦ ⟨hreg u, hreg v⟩⟩
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ u₀ v₀ =>
    have hadj₀ : G.Adj u₀ v₀ := G.mem_edgeFinset.mp he
    have hu₀ : G.degree u₀ = r := (h u₀ v₀ hadj₀).1
    obtain ⟨w⟩ := hconn u u₀
    induction w with
    | nil => exact hu₀
    | cons hadj _ _ => exact (h _ _ hadj).1

private lemma walk_mem_pair_of_degree_one (hreg : G.IsRegularOfDegree 1) (u v : V) {x : V}
    (hadj : G.Adj u v) (w : G.Walk x u) : x = u ∨ x = v := by
  have huniq : ∀ a b y : V, G.Adj a b → G.Adj a y → y = b := fun a b y hab hay ↦ by
    have hcard1 : (G.neighborFinset a).card = 1 :=
      (G.card_neighborFinset_eq_degree a).trans (hreg a)
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
    have hyz : y = z := Finset.mem_singleton.mp (hz ▸ (G.mem_neighborFinset a y).mpr hay)
    have hbz : b = z := Finset.mem_singleton.mp (hz ▸ (G.mem_neighborFinset a b).mpr hab)
    exact hyz.trans hbz.symm
  refine SimpleGraph.Walk.rec (motive := fun {x y} _ ↦ y = u → (x = u ∨ x = v))
    (fun h ↦ Or.inl h)
    (fun {a b c} hab _ ih hcu ↦ ?_) w rfl
  rcases ih hcu with hc | hc
  · rw [hc] at hab; exact Or.inr (huniq u v a hadj hab.symm)
  · rw [hc] at hab; exact Or.inl (huniq v u a hadj.symm hab.symm)

/-- On a connected graph with at least one edge, every edge has endpoint degrees `(1, 1)` if and
only if `G` is isomorphic to $K_2$ (`completeGraph (Fin 2)`). -/
theorem forall_adj_degree_eq_one_iff_iso_K2 (hconn : G.Connected)
    (hne : G.edgeFinset.Nonempty) :
    (∀ u v, G.Adj u v → G.degree u = 1 ∧ G.degree v = 1) ↔
      Nonempty (G ≃g completeGraph (Fin 2)) := by
  classical
  constructor
  · intro h
    have hreg : G.IsRegularOfDegree 1 :=
      (forall_adj_degree_eq_iff_isRegularOfDegree hconn hne 1).mp h
    obtain ⟨e, he⟩ := hne
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := G.mem_edgeFinset.mp he
      have huv : u ≠ v := G.ne_of_adj hadj
      have htwo : ∀ x : V, x = u ∨ x = v := fun x ↦ by
        obtain ⟨w⟩ := hconn x u
        exact walk_mem_pair_of_degree_one hreg u v hadj w
      let φ : V ≃ Fin 2 :=
        { toFun := fun x ↦ if x = u then 0 else 1
          invFun := fun i ↦ if i = 0 then u else v
          left_inv := fun x ↦ by
            rcases htwo x with rfl | rfl
            · simp
            · simp [huv.symm]
          right_inv := fun i ↦ by fin_cases i <;> simp [Ne.symm huv] }
      refine ⟨{ toEquiv := φ, map_rel_iff' := fun {x y} ↦ ?_ }⟩
      rcases htwo x with rfl | rfl <;> rcases htwo y with rfl | rfl <;>
        simp [φ, huv.symm, hadj, hadj.symm]
  · rintro ⟨φ⟩ u v _
    have hdeg_u : G.degree u = (completeGraph (Fin 2)).degree (φ u) := (φ.degree_eq u).symm
    have hdeg_v : G.degree v = (completeGraph (Fin 2)).degree (φ v) := (φ.degree_eq v).symm
    have h1 : ∀ i : Fin 2, (completeGraph (Fin 2)).degree i = 1 := fun i ↦ by
      fin_cases i <;> decide
    exact ⟨hdeg_u.trans (h1 (φ u)), hdeg_v.trans (h1 (φ v))⟩

private lemma walk_edge_deg_pair_of_sq_const {c : ℝ}
    (hc : ∀ u v, G.Adj u v → (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 = c)
    {u₀ v₀ x : V} (hadj₀ : G.Adj u₀ v₀) (w : G.Walk x u₀) :
    (G.degree x = G.degree u₀ ∨ G.degree x = G.degree v₀) ∧
      ∀ z, G.Adj x z →
        (G.degree x = G.degree u₀ ∧ G.degree z = G.degree v₀) ∨
          (G.degree x = G.degree v₀ ∧ G.degree z = G.degree u₀) := by
  refine SimpleGraph.Walk.rec
    (motive := fun {x y} _ ↦ y = u₀ →
      (G.degree x = G.degree u₀ ∨ G.degree x = G.degree v₀) ∧
        ∀ z, G.Adj x z →
          (G.degree x = G.degree u₀ ∧ G.degree z = G.degree v₀) ∨
            (G.degree x = G.degree v₀ ∧ G.degree z = G.degree u₀))
    (fun h ↦ by
      rw [h]
      refine ⟨Or.inl rfl, fun z hxz ↦ Or.inl ⟨rfl, ?_⟩⟩
      have hxz' : (G.degree u₀ : ℝ) ^ 2 + (G.degree z : ℝ) ^ 2 =
          (G.degree u₀ : ℝ) ^ 2 + (G.degree v₀ : ℝ) ^ 2 :=
        (hc u₀ z hxz).trans (hc u₀ v₀ hadj₀).symm
      have heq : (G.degree z : ℝ) = (G.degree v₀ : ℝ) :=
        (sq_eq_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp (by linarith)
      exact Nat.cast_injective heq)
    (fun {a b _} hab _ ih hcu ↦ ?_) w rfl
  obtain ⟨_, hall⟩ := ih hcu
  have ha_deg : G.degree a = G.degree u₀ ∨ G.degree a = G.degree v₀ := by
    rcases hall a hab.symm with ⟨_, ha⟩ | ⟨_, ha⟩
    · exact Or.inr ha
    · exact Or.inl ha
  refine ⟨ha_deg, fun z haz ↦ ?_⟩
  rcases ha_deg with har | has
  · refine Or.inl ⟨har, ?_⟩
    have haz' : (G.degree a : ℝ) ^ 2 + (G.degree z : ℝ) ^ 2 =
        (G.degree u₀ : ℝ) ^ 2 + (G.degree v₀ : ℝ) ^ 2 :=
      (hc a z haz).trans (hc u₀ v₀ hadj₀).symm
    rw [har] at haz'
    have heq : (G.degree z : ℝ) = (G.degree v₀ : ℝ) :=
      (sq_eq_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp (by linarith)
    exact Nat.cast_injective heq
  · refine Or.inr ⟨has, ?_⟩
    have haz' : (G.degree a : ℝ) ^ 2 + (G.degree z : ℝ) ^ 2 =
        (G.degree u₀ : ℝ) ^ 2 + (G.degree v₀ : ℝ) ^ 2 :=
      (hc a z haz).trans (hc u₀ v₀ hadj₀).symm
    rw [has] at haz'
    have heq : (G.degree z : ℝ) = (G.degree u₀ : ℝ) :=
      (sq_eq_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp (by linarith)
    exact Nat.cast_injective heq

/-- **Lemma `\ref{const}`**: Let $G$ be a connected finite simple graph. If $d_u^2 + d_v^2$ is
constant across all edges $uv \in E(G)$, then $G$ is either regular or `(r, s)`-biregular (hence
bipartite semiregular when `r ≠ s`) for some `r, s : ℕ`. -/
theorem isRegular_or_isBiregularOfDegrees_of_edge_sq_add_sq_const (hconn : G.Connected)
    (hconst : ∃ c : ℝ, ∀ u v, G.Adj u v → (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 = c) :
    G.IsRegular ∨ ∃ r s : ℕ, G.IsBiregularOfDegrees r s := by
  rcases G.edgeFinset.eq_empty_or_nonempty with hemp | ⟨e, he⟩
  · left
    rw [SimpleGraph.edgeFinset_eq_empty] at hemp
    exact ⟨0, fun v ↦ by simp [hemp]⟩
  · obtain ⟨c, hc⟩ := hconst
    induction e using Sym2.ind with
    | _ u₀ v₀ =>
      have hadj₀ : G.Adj u₀ v₀ := G.mem_edgeFinset.mp he
      have hdeg_step : ∀ x y, G.Adj x y →
          ((G.degree x = G.degree u₀ ∧ G.degree y = G.degree v₀) ∨
            (G.degree x = G.degree v₀ ∧ G.degree y = G.degree u₀)) := by
        intro x y hadj
        obtain ⟨w⟩ := hconn x u₀
        exact (walk_edge_deg_pair_of_sq_const hc hadj₀ w).2 y hadj
      by_cases hrs : G.degree u₀ = G.degree v₀
      · left
        refine ⟨G.degree u₀,
          (forall_adj_degree_eq_iff_isRegularOfDegree hconn ⟨s(u₀, v₀), he⟩ (G.degree u₀)).mp ?_⟩
        intro x y hadj
        rcases hdeg_step x y hadj with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact ⟨hx, hy.trans hrs.symm⟩
        · exact ⟨hx.trans hrs.symm, hy⟩
      · right
        refine ⟨G.degree u₀, G.degree v₀, fun x ↦ ?_, fun x y hadj ↦ hdeg_step x y hadj⟩
        obtain ⟨w⟩ := hconn x u₀
        exact (walk_edge_deg_pair_of_sq_const hc hadj₀ w).1

/-- On a connected finite simple graph with at least one edge, every edge joins a vertex of degree
`G.maxDegree` to a vertex of degree `G.minDegree` if and only if `G` is regular or
`(G.maxDegree, G.minDegree)`-biregular (bipartite semiregular when `G.maxDegree ≠ G.minDegree`). -/
theorem edge_deg_pair_max_min_iff (hconn : G.Connected) (hne : G.edgeFinset.Nonempty) :
    (∀ u v, G.Adj u v →
        (G.degree u = G.maxDegree ∧ G.degree v = G.minDegree) ∨
          (G.degree u = G.minDegree ∧ G.degree v = G.maxDegree)) ↔
      G.IsRegular ∨ G.IsBiregularOfDegrees G.maxDegree G.minDegree := by
  constructor
  · intro h
    by_cases hreg : G.minDegree = G.maxDegree
    · exact Or.inl ((G.isRegular_iff_minDegree_eq_maxDegree).mpr hreg)
    · right
      refine ⟨fun x ↦ ?_, fun x y hadj ↦ h x y hadj⟩
      have hx_deg : 0 < G.degree x := by
        obtain ⟨e, he⟩ := hne
        induction e using Sym2.ind with
        | _ u₀ v₀ =>
          have hadj₀ : G.Adj u₀ v₀ := G.mem_edgeFinset.mp he
          obtain ⟨w⟩ := hconn x u₀
          cases w with
          | nil => exact one_le_degree_of_adj hadj₀
          | @cons _ b _ hxb _ => exact one_le_degree_of_adj hxb
      obtain ⟨y, hxy⟩ := Finset.card_pos.mp (G.card_neighborFinset_eq_degree x ▸ hx_deg)
      rw [mem_neighborFinset] at hxy
      rcases h x y hxy with ⟨hx, _⟩ | ⟨hx, _⟩
      · exact Or.inl hx
      · exact Or.inr hx
  · rintro (hreg | hb) u v hadj
    · obtain ⟨d, hd⟩ := hreg
      have : Nonempty V := ⟨u⟩
      rw [hd.maxDegree_eq, hd.minDegree_eq]
      exact Or.inl ⟨hd u, hd v⟩
    · exact hb.2 hadj

end Characterizations

/-! ### 4. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- $K_2$ (`completeGraph (Fin 2)`) is connected, `1`-regular, has 1 edge, and satisfies
$DSO(K_2) = 1 / \sqrt{2}$. -/
theorem diminishedSomborIndex_completeGraph_fin_two :
    diminishedSomborIndex (completeGraph (Fin 2)) = 1 / Real.sqrt 2 := by
  have hreg : (completeGraph (Fin 2)).IsRegularOfDegree 1 := IsRegularOfDegree.top
  rw [diminishedSomborIndex_of_isRegularOfDegree _ Nat.one_pos hreg,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  norm_num

/-- $K_3$ (`completeGraph (Fin 3)`) is connected, `2`-regular, has 3 edges, and satisfies
$DSO(K_3) = 3 / \sqrt{2}$. -/
theorem diminishedSomborIndex_completeGraph_fin_three :
    diminishedSomborIndex (completeGraph (Fin 3)) = 3 / Real.sqrt 2 := by
  have hreg : (completeGraph (Fin 3)).IsRegularOfDegree 2 := IsRegularOfDegree.top
  rw [diminishedSomborIndex_of_isRegularOfDegree _ (by decide) hreg,
    card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  norm_num

/-- The star $K_{1, 3}$ (`completeBipartiteGraph (Fin 1) (Fin 3)`) is `(1, 3)`-biregular
bipartite with 3 edges and $DSO(K_{1, 3}) = \frac{3\sqrt{10}}{4}$. -/
theorem diminishedSomborIndex_completeBipartiteGraph_one_three :
    @diminishedSomborIndex _ _ (completeBipartiteGraph (Fin 1) (Fin 3))
      (Classical.decRel _) = 3 * Real.sqrt 10 / 4 := by
  classical
  have hb : (completeBipartiteGraph (Fin 1) (Fin 3)).IsBiregularOfDegrees 1 3 :=
    isBiregularOfDegrees_completeBipartiteGraph 1 3
  convert diminishedSomborIndex_of_isBiregularOfDegrees _ hb using 2
  rw [card_edgeFinset_completeBipartiteGraph]
  norm_num
  ring

end Witnesses

end Papers.arxiv_2607_20562
