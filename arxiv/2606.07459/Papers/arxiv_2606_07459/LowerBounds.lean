module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Steier, "Adjacency Spectral Radius
   Under Laplacian Sparsification: Deterministic and Probabilistic Bounds", arXiv:2606.07459,
   https://arxiv.org/abs/2606.07459. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07459.DeterministicBounds
public import Papers.arxiv_2606_07459.GraphSpectra

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Tightness Lower Bounds, Spectral Gaps, Star-Graph Distortion, and Edge-Deletion Open Problem

Tightness lower bounds (`\label{sec:lower}`: `\label{prop:tight-regular}`), the edge-deletion
open problem (`\label{op:genuine}` in `\label{sec:discussion}`), and expected
Spielman–Srivastava distortion on the star graph of Joshua Steier,
*Adjacency Spectral Radius Under Laplacian Sparsification: Deterministic and Probabilistic Bounds*
(`arXiv:2606.07459`), formalized in Lean under standard Lean axioms.

## Main declarations
- **Regular tightness & general lower bounds**: `maxDegreeNat_of_isRegularOfDegree`,
  `exists_isReweightingSparsifier_regular_tight`, `laplacianSparsifierSet`,
  `reweightingSparsifierSet`, `mul_adjSpectralRadius_le_sSup_laplacianSparsifierSet`,
  `sSup_abs_adjSpectralRadius_sub_reweightingSparsifierSet`.
- **Star characterization, gap & open question**:
  `laplacianSparsifierSet_starGraph_eq_reweightingSparsifierSet`,
  `adjSpectralRadius_starGraph_le_and_eq_iff`, `abs_adjSpectralRadius_sub_starGraph_eq_iff`,
  `sSup_abs_adjSpectralRadius_sub_starGraph`, `deterministic_to_lower_bound_ratio`,
  `deterministic_to_lower_bound_ratio_of_isRegularOfDegree`,
  `deterministic_to_lower_bound_ratio_starGraph`, `EdgeDeletionSuperlinearQuestion`,
  `not_isReweighting_and_not_isTree_of_gt_mul_adjSpectralRadius`.
- **Expected SS star distortion**: `integral_sq_ssSampleCount`,
  `integral_sq_adjSpectralRadius_ssSparsifier_starGraph`,
  `expected_ssSparsifier_adjSpectralRadius_starGraph_bounds_of_pos`,
  `expected_ssSparsifier_adjSpectralRadius_starGraph_bounds_of_budget_le`,
  `expected_ssSparsifier_adjSpectralRadius_starGraph_bounds`.

## Source correspondence
- `\label{sec:lower}`, `\label{prop:tight-regular}`: `maxDegreeNat_of_isRegularOfDegree`,
  `exists_isReweightingSparsifier_regular_tight`.
- `\label{prop:star-tight}`: `laplacianSparsifierSet_starGraph_eq_reweightingSparsifierSet`,
  `adjSpectralRadius_starGraph_le_and_eq_iff`, `abs_adjSpectralRadius_sub_starGraph_eq_iff`,
  `sSup_abs_adjSpectralRadius_sub_starGraph`.
- `\label{thm:general-lower}`: `laplacianSparsifierSet`, `reweightingSparsifierSet`,
  `bddAbove_image_abs_adjSpectralRadius_sub_laplacianSparsifierSet`,
  `abs_scale_resistorNetwork_one_add_adjSpectralRadius_sub`,
  `abs_scale_resistorNetwork_one_sub_adjSpectralRadius_sub`,
  `mul_adjSpectralRadius_le_sSup_laplacianSparsifierSet`,
  `sSup_abs_adjSpectralRadius_sub_reweightingSparsifierSet`.
- `\label{cor:gap}`: `deterministic_to_lower_bound_ratio`,
  `deterministic_to_lower_bound_ratio_of_isRegularOfDegree`,
  `deterministic_to_lower_bound_ratio_starGraph`.
- `\label{op:genuine}`: `EdgeDeletionSuperlinearQuestion`, `edgeDeletionSuperlinearQuestion_def`,
  `not_isReweighting_and_not_isTree_of_gt_mul_adjSpectralRadius`.
- `\label{prop:star-ss}`: `integral_sq_ssSampleCount`,
  `integral_sq_adjSpectralRadius_ssSparsifier_starGraph`,
  `expected_ssSparsifier_adjSpectralRadius_starGraph_bounds_of_pos`,
  `expected_ssSparsifier_adjSpectralRadius_starGraph_bounds_of_budget_le`,
  `expected_ssSparsifier_adjSpectralRadius_starGraph_bounds`.

## Formalization Notes
None in `\label{sec:lower}`, or `\label{op:genuine}`.
-/

public section

open ElectricalNetwork Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2606_07459

/-! ### 1. Tightness for Regular Graphs and General Reweighting Lower Bounds -/

section LowerBounds

variable {V : Type*} [Fintype V]

/-- On any nonempty finite vertex set, a $d$-regular simple graph has maximum degree $d$. -/
theorem maxDegreeNat_of_isRegularOfDegree [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) : maxDegreeNat G = d := by
  rw [maxDegreeNat_eq]
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex; obtain ⟨v₀⟩ := ‹Nonempty V›
  exact le_antisymm (hv.symm ▸ hreg.degree_eq v ▸ le_rfl)
    ((hreg.degree_eq v₀).symm.trans_le (G.degree_le_maxDegree v₀))

/-- **Tightness of the deterministic bound on regular graphs**: for any connected $d$-regular
graph `G` on at least two vertices and any $\varepsilon \ge 0$, uniform scaling by
$1 + \varepsilon$ yields a $(1 \pm \varepsilon)$-reweighting (and Laplacian) sparsifier `H`
achieving $|\lambda_1(A_H) - \lambda_1(A_G)| = \varepsilon d =
\varepsilon (2 \Delta(G) - \lambda_1(A_G))$. -/
theorem exists_isReweightingSparsifier_regular_tight [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {d : ℕ} (hreg : G.IsRegularOfDegree d) {ε : ℝ}
    (hε0 : 0 ≤ ε) :
    ∃ H : ResistorNetwork V, IsReweightingSparsifier G H ε ∧ IsLaplacianSparsifier G H ε ∧
      |networkAdjSpectralRadius H - G.adjSpectralRadius| = ε * (d : ℝ) ∧
      ε * (d : ℝ) = ε * (2 * (maxDegreeNat G : ℝ) - G.adjSpectralRadius) := by
  have : Nonempty V := hG.nonempty
  have hc : 0 ≤ 1 + ε := by linarith
  have hrew : IsReweightingSparsifier G ((G.resistorNetwork 1).scale (1 + ε) hc) ε :=
    isReweightingSparsifier_scale_resistorNetwork_one G hc (by linarith) le_rfl
  have hradG : G.adjSpectralRadius = (d : ℝ) :=
    (eigenvectorDegreeGamma_of_isRegularOfDegree hG hreg).2.2.1
  refine ⟨_, hrew, ((isReweightingSparsifier_iff G _ ε).mp hrew).1, ?_, ?_⟩
  · rw [scale_resistorNetwork_one_networkAdjSpectralRadius (1 + ε) hc G, hradG,
      show (1 + ε) * (d : ℝ) - (d : ℝ) = ε * (d : ℝ) by ring,
      abs_of_nonneg (mul_nonneg hε0 (Nat.cast_nonneg d))]
  · rw [maxDegreeNat_of_isRegularOfDegree hreg, hradG]; ring

/-- The set $\mathcal{S}_\varepsilon(G)$ of all $(1 \pm \varepsilon)$-Laplacian sparsifiers of a
finite simple graph `G`. -/
def laplacianSparsifierSet (G : SimpleGraph V) (ε : ℝ) : Set (ResistorNetwork V) :=
  {H | IsLaplacianSparsifier G H ε}

theorem laplacianSparsifierSet_def (G : SimpleGraph V) (ε : ℝ) :
    laplacianSparsifierSet G ε = {H | IsLaplacianSparsifier G H ε} := by rfl

@[simp, grind =] theorem mem_laplacianSparsifierSet {G : SimpleGraph V} {ε : ℝ}
    {H : ResistorNetwork V} :
    H ∈ laplacianSparsifierSet G ε ↔ IsLaplacianSparsifier G H ε := by rfl

/-- The set of all $(1 \pm \varepsilon)$-reweighting sparsifiers of a finite simple graph `G`. -/
def reweightingSparsifierSet (G : SimpleGraph V) (ε : ℝ) : Set (ResistorNetwork V) :=
  {H | IsReweightingSparsifier G H ε}

theorem reweightingSparsifierSet_def (G : SimpleGraph V) (ε : ℝ) :
    reweightingSparsifierSet G ε = {H | IsReweightingSparsifier G H ε} := by rfl

@[simp, grind =] theorem mem_reweightingSparsifierSet {G : SimpleGraph V} {ε : ℝ}
    {H : ResistorNetwork V} :
    H ∈ reweightingSparsifierSet G ε ↔ IsReweightingSparsifier G H ε := by rfl

/-- Inclusion of `reweightingSparsifierSet G ε` into `laplacianSparsifierSet G ε`. -/
theorem reweightingSparsifierSet_subset_laplacianSparsifierSet (G : SimpleGraph V) (ε : ℝ) :
    reweightingSparsifierSet G ε ⊆ laplacianSparsifierSet G ε :=
  fun _ hH ↦ ((isReweightingSparsifier_iff G _ ε).mp hH).1

/-- For $\varepsilon \ge 0$, `reweightingSparsifierSet G ε` is nonempty. -/
theorem nonempty_reweightingSparsifierSet (G : SimpleGraph V) {ε : ℝ} (hε0 : 0 ≤ ε) :
    (reweightingSparsifierSet G ε).Nonempty :=
  ⟨(G.resistorNetwork 1).scale (1 + ε) (by linarith),
    isReweightingSparsifier_scale_resistorNetwork_one G (by linarith) (by linarith) le_rfl⟩

/-- For $\varepsilon \ge 0$, `laplacianSparsifierSet G ε` is nonempty. -/
theorem nonempty_laplacianSparsifierSet (G : SimpleGraph V) {ε : ℝ} (hε0 : 0 ≤ ε) :
    (laplacianSparsifierSet G ε).Nonempty :=
  (nonempty_reweightingSparsifierSet G hε0).mono
    (reweightingSparsifierSet_subset_laplacianSparsifierSet G ε)

/-- For any connected graph `G`, $\{|\lambda_1(A_H) - \lambda_1(A_G)| :
H \in \mathcal{S}_\varepsilon(G)\}$ is bounded above by $2 \varepsilon \Delta(G)$. -/
theorem bddAbove_image_abs_adjSpectralRadius_sub_laplacianSparsifierSet {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (ε : ℝ) :
    BddAbove ((fun H : ResistorNetwork V ↦ |networkAdjSpectralRadius H - G.adjSpectralRadius|) ''
      laplacianSparsifierSet G ε) :=
  ⟨2 * ε * (maxDegreeNat G : ℝ), by
    rintro _ ⟨H, hH, rfl⟩; exact abs_adjSpectralRadius_sub_le_two_maxDegree hG hH⟩

/-- For any connected `G`, distortions on `reweightingSparsifierSet G ε` are bounded above by
$\varepsilon \lambda_1(A_G)$. -/
theorem bddAbove_image_abs_adjSpectralRadius_sub_reweightingSparsifierSet {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (ε : ℝ) :
    BddAbove ((fun H : ResistorNetwork V ↦ |networkAdjSpectralRadius H - G.adjSpectralRadius|) ''
      reweightingSparsifierSet G ε) :=
  ⟨ε * G.adjSpectralRadius, by
    rintro _ ⟨H, hH, rfl⟩; exact abs_adjSpectralRadius_sub_le_of_isReweightingSparsifier hG hH⟩

/-- Exact distortion of $H_+ = (1 + \varepsilon) \cdot G$ for $\varepsilon \ge 0$. -/
theorem abs_scale_resistorNetwork_one_add_adjSpectralRadius_sub (G : SimpleGraph V)
    [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 ≤ ε) :
    |networkAdjSpectralRadius ((G.resistorNetwork 1).scale (1 + ε) (by linarith)) -
        G.adjSpectralRadius| = ε * G.adjSpectralRadius := by
  rw [scale_resistorNetwork_one_networkAdjSpectralRadius (1 + ε) (by linarith) G,
    show (1 + ε) * G.adjSpectralRadius - G.adjSpectralRadius = ε * G.adjSpectralRadius by ring,
    abs_of_nonneg (mul_nonneg hε0 G.adjSpectralRadius_nonneg)]

/-- Exact spectral-radius distortion of $H_- = (1 - \varepsilon) \cdot G$ for
$\varepsilon \in [0, 1]$. -/
theorem abs_scale_resistorNetwork_one_sub_adjSpectralRadius_sub (G : SimpleGraph V)
    [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    |networkAdjSpectralRadius ((G.resistorNetwork 1).scale (1 - ε) (by linarith)) -
        G.adjSpectralRadius| = ε * G.adjSpectralRadius := by
  rw [scale_resistorNetwork_one_networkAdjSpectralRadius (1 - ε) (by linarith) G,
    show (1 - ε) * G.adjSpectralRadius - G.adjSpectralRadius = -(ε * G.adjSpectralRadius) by ring,
    abs_neg, abs_of_nonneg (mul_nonneg hε0 G.adjSpectralRadius_nonneg)]

/-- **General lower bound on worst-case Laplacian-sparsifier distortion**: for any connected graph
`G` and $\varepsilon \ge 0$, $\sup_{H \in \mathcal{S}_\varepsilon(G)}
|\lambda_1(A_H) - \lambda_1(A_G)| \ge \varepsilon \lambda_1(A_G)$, achieved by $H_+$. -/
theorem mul_adjSpectralRadius_le_sSup_laplacianSparsifierSet {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {ε : ℝ} (hε0 : 0 ≤ ε) :
    ε * G.adjSpectralRadius ≤ sSup ((fun H : ResistorNetwork V ↦
      |networkAdjSpectralRadius H - G.adjSpectralRadius|) '' laplacianSparsifierSet G ε) :=
  le_csSup (bddAbove_image_abs_adjSpectralRadius_sub_laplacianSparsifierSet hG ε)
    ⟨(G.resistorNetwork 1).scale (1 + ε) (by linarith),
      isLaplacianSparsifier_scale_resistorNetwork_one G (by linarith) (by linarith) le_rfl,
      abs_scale_resistorNetwork_one_add_adjSpectralRadius_sub G hε0⟩

/-- Exact worst-case distortion over $(1 \pm \varepsilon)$-reweighting sparsifiers of a connected
graph `G`: for $\varepsilon \ge 0$, the supremum equals $\varepsilon \lambda_1(A_G)$. -/
theorem sSup_abs_adjSpectralRadius_sub_reweightingSparsifierSet {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {ε : ℝ} (hε0 : 0 ≤ ε) :
    sSup ((fun H : ResistorNetwork V ↦ |networkAdjSpectralRadius H - G.adjSpectralRadius|) ''
        reweightingSparsifierSet G ε) = ε * G.adjSpectralRadius := by
  have hmem : ε * G.adjSpectralRadius ∈ (fun H : ResistorNetwork V ↦
      |networkAdjSpectralRadius H - G.adjSpectralRadius|) '' reweightingSparsifierSet G ε :=
    ⟨(G.resistorNetwork 1).scale (1 + ε) (by linarith),
      isReweightingSparsifier_scale_resistorNetwork_one G (by linarith) (by linarith) le_rfl,
      abs_scale_resistorNetwork_one_add_adjSpectralRadius_sub G hε0⟩
  exact le_antisymm (csSup_le ⟨_, hmem⟩ fun _ ⟨_, hH, hEq⟩ ↦
      hEq ▸ abs_adjSpectralRadius_sub_le_of_isReweightingSparsifier hG hH)
    (le_csSup (bddAbove_image_abs_adjSpectralRadius_sub_reweightingSparsifierSet hG ε) hmem)

end LowerBounds

/-! ### 2. Star Characterization, Tightness Gap, and the Edge-Deletion Open Question -/

section StarAndGap

variable {V : Type*} [Fintype V]

/-- On `SimpleGraph.starGraph r`, the set of $(1 \pm \varepsilon)$-Laplacian sparsifiers coincides
with the set of $(1 \pm \varepsilon)$-reweighting sparsifiers. -/
theorem laplacianSparsifierSet_starGraph_eq_reweightingSparsifierSet (r : V) (ε : ℝ) :
    laplacianSparsifierSet (SimpleGraph.starGraph r) ε =
      reweightingSparsifierSet (SimpleGraph.starGraph r) ε := by
  ext H; rw [mem_laplacianSparsifierSet, mem_reweightingSparsifierSet]
  exact isTree_isLaplacianSparsifier_iff_isReweightingSparsifier (SimpleGraph.isTree_starGraph r)

/-- **Unique maximizer of $\lambda_1(A_H)$ over $(1 \pm \varepsilon)$-Laplacian sparsifiers of the
star**: on at least two vertices with $\varepsilon \ge 0$, every
$H \in \mathcal{S}_\varepsilon(K_{1, n-1})$ satisfies
$\lambda_1(A_H) \le (1 + \varepsilon) \sqrt{|V| - 1}$, with equality if and only if
$H = (1 + \varepsilon) \cdot K_{1, n-1}$. -/
private lemma eq_scale_starGraph_of_leaf_eq {V : Type*} (r : V) {c : ℝ} (hc : 0 ≤ c)
    {H : ResistorNetwork V}
    (hsupp : ∀ u v, ¬ (SimpleGraph.starGraph r).Adj u v → H.conductance u v = 0)
    (hleaf : ∀ v : V, v ≠ r → H.conductance r v = c) :
    H = ((SimpleGraph.starGraph r).resistorNetwork 1).scale c hc := by
  ext u v; by_cases hadj : (SimpleGraph.starGraph r).Adj u v
  · rw [scale_resistorNetwork_one_conductance_of_adj hc hadj]
    rcases SimpleGraph.starGraph_adj.mp hadj with ⟨huv, rfl | rfl⟩
    · exact hleaf v huv.symm
    · rw [H.conductance_symm]; exact hleaf u huv
  · rw [hsupp u v hadj, scale_resistorNetwork_one_conductance_of_not_adj hc hadj]

theorem adjSpectralRadius_starGraph_le_and_eq_iff [Nontrivial V] (r : V) {ε : ℝ} (hε0 : 0 ≤ ε)
    {H : ResistorNetwork V} (hH : H ∈ laplacianSparsifierSet (SimpleGraph.starGraph r) ε) :
    networkAdjSpectralRadius H ≤ (1 + ε) * Real.sqrt ((Fintype.card V : ℝ) - 1) ∧
      (networkAdjSpectralRadius H = (1 + ε) * Real.sqrt ((Fintype.card V : ℝ) - 1) ↔
        H = ((SimpleGraph.starGraph r).resistorNetwork 1).scale (1 + ε) (by linarith)) := by
  classical
  have hc : 0 ≤ 1 + ε := by linarith
  have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hn1_pos : 0 < (Fintype.card V : ℝ) - 1 := by linarith
  have hH_sp := mem_laplacianSparsifierSet.mp hH
  have hrew := (isTree_isLaplacianSparsifier_iff_isReweightingSparsifier
    (SimpleGraph.isTree_starGraph r)).mp hH_sp
  have hsupp := ((isLaplacianSparsifier_iff (SimpleGraph.starGraph r) H ε).mp hH_sp).1
  have hradH : networkAdjSpectralRadius H =
      Real.sqrt (∑ v ∈ Finset.univ.erase r, (H.conductance r v) ^ 2) := by
    rw [networkAdjSpectralRadius_of_starGraph_support r hsupp,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), H.conductance_self,
      zero_pow two_ne_zero, zero_add]
  have hcard_er : ((Finset.univ.erase r).card : ℝ) = (Fintype.card V : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hw_le : ∀ v ∈ Finset.univ.erase r, (H.conductance r v) ^ 2 ≤ (1 + ε) ^ 2 := fun v hv ↦
    pow_le_pow_left₀ (H.conductance_nonneg r v)
      (((isReweightingSparsifier_iff _ _ _).mp hrew).2 r v
        (SimpleGraph.starGraph_center_adj (Finset.ne_of_mem_erase hv).symm)).2 2
  have hsum_ub : ∑ v ∈ Finset.univ.erase r, (H.conductance r v) ^ 2 ≤
      (1 + ε) ^ 2 * ((Fintype.card V : ℝ) - 1) :=
    (Finset.sum_le_sum hw_le).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, hcard_er, mul_comm])
  have hrhs_eq : (1 + ε) * Real.sqrt ((Fintype.card V : ℝ) - 1) =
      Real.sqrt ((1 + ε) ^ 2 * ((Fintype.card V : ℝ) - 1)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
  refine ⟨by rw [hradH, hrhs_eq]; exact Real.sqrt_le_sqrt hsum_ub, ⟨fun heq ↦ ?_, fun hEq ↦ ?_⟩⟩
  · rw [hradH, hrhs_eq] at heq
    have hsq_eq : ∑ v ∈ Finset.univ.erase r, (H.conductance r v) ^ 2 =
        (1 + ε) ^ 2 * ((Fintype.card V : ℝ) - 1) := by
      have h1 := congrArg (fun x : ℝ ↦ x ^ 2) heq
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (mul_nonneg (sq_nonneg _) hn1_pos.le)] at h1
    have hdiff0 : ∑ v ∈ Finset.univ.erase r, ((1 + ε) ^ 2 - (H.conductance r v) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_er, mul_comm, hsq_eq,
        sub_self]
    refine eq_scale_starGraph_of_leaf_eq r hc hsupp fun v hvr ↦ ?_
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦ sub_nonneg.mpr (hw_le u hu)).mp
      hdiff0 v (Finset.mem_erase.mpr ⟨hvr, Finset.mem_univ v⟩)
    nlinarith [H.conductance_nonneg r v, hc]
  · rw [hEq, scale_resistorNetwork_one_networkAdjSpectralRadius (1 + ε) hc,
      adjSpectralRadius_starGraph r]

/-- **Maximizers of $|\lambda_1(A_H) - \lambda_1(A_{K_{1, n-1}})|$ on the star graph**: for
$\varepsilon \in [0, 1]$ on at least two vertices, $H \in \mathcal{S}_\varepsilon(K_{1, n-1})$
attains $|\lambda_1(A_H) - \lambda_1(A_{K_{1, n-1}})| = \varepsilon \sqrt{|V| - 1}$ if and only if
$H = (1 + \varepsilon) \cdot K_{1, n-1}$ or $H = (1 - \varepsilon) \cdot K_{1, n-1}$. -/
theorem abs_adjSpectralRadius_sub_starGraph_eq_iff [Nontrivial V] (r : V)
    [DecidableRel (SimpleGraph.starGraph r).Adj] {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {H : ResistorNetwork V} (hH : H ∈ laplacianSparsifierSet (SimpleGraph.starGraph r) ε) :
    |networkAdjSpectralRadius H - (SimpleGraph.starGraph r).adjSpectralRadius| =
        ε * Real.sqrt ((Fintype.card V : ℝ) - 1) ↔
      H = ((SimpleGraph.starGraph r).resistorNetwork 1).scale (1 + ε) (by linarith) ∨
        H = ((SimpleGraph.starGraph r).resistorNetwork 1).scale (1 - ε) (by linarith) := by
  classical
  have hc_sub : 0 ≤ 1 - ε := by linarith
  have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hn1_pos : 0 < (Fintype.card V : ℝ) - 1 := by linarith
  have hH_sp := mem_laplacianSparsifierSet.mp hH
  have hrew := (isTree_isLaplacianSparsifier_iff_isReweightingSparsifier
    (SimpleGraph.isTree_starGraph r)).mp hH_sp
  have hsupp := ((isLaplacianSparsifier_iff (SimpleGraph.starGraph r) H ε).mp hH_sp).1
  have hmin_iff : networkAdjSpectralRadius H = (1 - ε) * Real.sqrt ((Fintype.card V : ℝ) - 1) ↔
      H = ((SimpleGraph.starGraph r).resistorNetwork 1).scale (1 - ε) hc_sub := by
    refine ⟨fun heq ↦ ?_, fun hEq ↦ by
      rw [hEq, scale_resistorNetwork_one_networkAdjSpectralRadius (1 - ε) hc_sub,
        adjSpectralRadius_starGraph r]⟩
    rw [networkAdjSpectralRadius_of_starGraph_support r hsupp,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), H.conductance_self,
      zero_pow two_ne_zero, zero_add] at heq
    have hw_ge : ∀ v ∈ Finset.univ.erase r, (1 - ε) ^ 2 ≤ (H.conductance r v) ^ 2 := fun v hv ↦
      pow_le_pow_left₀ hc_sub (((isReweightingSparsifier_iff _ _ _).mp hrew).2 r v
        (SimpleGraph.starGraph_center_adj (Finset.ne_of_mem_erase hv).symm)).1 2
    have hsq_eq : ∑ v ∈ Finset.univ.erase r, (H.conductance r v) ^ 2 =
        (1 - ε) ^ 2 * ((Fintype.card V : ℝ) - 1) := by
      have h1 := congrArg (fun x : ℝ ↦ x ^ 2) heq
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow,
        Real.sq_sqrt hn1_pos.le] at h1
    have hdiff0 : ∑ v ∈ Finset.univ.erase r, ((H.conductance r v) ^ 2 - (1 - ε) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, hsq_eq, Finset.sum_const, nsmul_eq_mul,
        Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one, mul_comm, sub_self]
    refine eq_scale_starGraph_of_leaf_eq r hc_sub hsupp fun v hvr ↦ ?_
    exact (sq_eq_sq₀ (H.conductance_nonneg r v) hc_sub).mp <| sub_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun u hu ↦ sub_nonneg.mpr (hw_ge u hu)).mp hdiff0 v
        (Finset.mem_erase.mpr ⟨hvr, Finset.mem_univ v⟩)
  rw [adjSpectralRadius_starGraph r, abs_eq (mul_nonneg hε0 (Real.sqrt_nonneg _)),
    ← (adjSpectralRadius_starGraph_le_and_eq_iff r hε0 hH).2, ← hmin_iff]
  exact or_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Tight characterization of worst-case distortion on the star graph**: for
`SimpleGraph.starGraph r` and $\varepsilon \ge 0$, the supremum of
$|\lambda_1(A_H) - \lambda_1(A_{K_{1, n-1}})|$ over $(1 \pm \varepsilon)$-Laplacian sparsifiers
equals $\varepsilon \sqrt{|V| - 1} = \varepsilon \sqrt{\Delta(K_{1, n-1})}$. -/
theorem sSup_abs_adjSpectralRadius_sub_starGraph (r : V)
    [DecidableRel (SimpleGraph.starGraph r).Adj] {ε : ℝ} (hε0 : 0 ≤ ε) :
    sSup ((fun H : ResistorNetwork V ↦
        |networkAdjSpectralRadius H - (SimpleGraph.starGraph r).adjSpectralRadius|) ''
          laplacianSparsifierSet (SimpleGraph.starGraph r) ε) =
      ε * Real.sqrt ((Fintype.card V : ℝ) - 1) ∧
    ε * Real.sqrt ((Fintype.card V : ℝ) - 1) =
      ε * Real.sqrt (maxDegreeNat (SimpleGraph.starGraph r) : ℝ) := by
  have : Nonempty V := ⟨r⟩
  rw [laplacianSparsifierSet_starGraph_eq_reweightingSparsifierSet,
    sSup_abs_adjSpectralRadius_sub_reweightingSparsifierSet
      (SimpleGraph.connected_starGraph r) hε0, adjSpectralRadius_starGraph r]
  exact ⟨rfl, by rw [maxDegreeNat_starGraph r, Nat.cast_sub Fintype.card_pos, Nat.cast_one]⟩

/-- **Tightness-gap ratio**: for any connected graph `G` on at least two vertices and
$\varepsilon \neq 0$, the ratio of the deterministic upper bound
$\varepsilon (2 \Delta(G) - \lambda_1(A_G))$ to the uniform-reweighting lower bound
$\varepsilon \lambda_1(A_G)$ equals $2 \Delta(G) / \lambda_1(A_G) - 1$. -/
theorem deterministic_to_lower_bound_ratio [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {ε : ℝ} (hε : ε ≠ 0) :
    (ε * (2 * (maxDegreeNat G : ℝ) - G.adjSpectralRadius)) / (ε * G.adjSpectralRadius) =
      2 * (maxDegreeNat G : ℝ) / G.adjSpectralRadius - 1 := by
  have hpos : 0 < G.adjSpectralRadius := adjSpectralRadius_pos hG
  field_simp [hε, hpos.ne']

/-- For any connected $d$-regular graph on at least two vertices and $\varepsilon \neq 0$, the
tightness-gap ratio equals $1$. -/
theorem deterministic_to_lower_bound_ratio_of_isRegularOfDegree [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {d : ℕ} (hreg : G.IsRegularOfDegree d) {ε : ℝ}
    (hε : ε ≠ 0) :
    (ε * (2 * (maxDegreeNat G : ℝ) - G.adjSpectralRadius)) / (ε * G.adjSpectralRadius) = 1 := by
  have : Nonempty V := hG.nonempty
  have hrad : G.adjSpectralRadius = (d : ℝ) :=
    (eigenvectorDegreeGamma_of_isRegularOfDegree hG hreg).2.2.1
  have hd_pos : 0 < (d : ℝ) := hrad ▸ adjSpectralRadius_pos hG
  rw [deterministic_to_lower_bound_ratio hG hε, maxDegreeNat_of_isRegularOfDegree hreg, hrad]
  field_simp [hd_pos.ne']; ring

/-- For `SimpleGraph.starGraph r` on at least two vertices and $\varepsilon \neq 0$, the
tightness-gap ratio equals $2 \sqrt{\Delta} - 1 \in [\sqrt{\Delta}, 2 \sqrt{\Delta}]$. -/
theorem deterministic_to_lower_bound_ratio_starGraph [Nontrivial V] (r : V)
    [DecidableRel (SimpleGraph.starGraph r).Adj] {ε : ℝ} (hε : ε ≠ 0) :
    (ε * (2 * (maxDegreeNat (SimpleGraph.starGraph r) : ℝ) -
        (SimpleGraph.starGraph r).adjSpectralRadius)) /
      (ε * (SimpleGraph.starGraph r).adjSpectralRadius) =
        2 * Real.sqrt (maxDegreeNat (SimpleGraph.starGraph r) : ℝ) - 1 ∧
      Real.sqrt (maxDegreeNat (SimpleGraph.starGraph r) : ℝ) ≤
        2 * Real.sqrt (maxDegreeNat (SimpleGraph.starGraph r) : ℝ) - 1 ∧
      2 * Real.sqrt (maxDegreeNat (SimpleGraph.starGraph r) : ℝ) - 1 ≤
        2 * Real.sqrt (maxDegreeNat (SimpleGraph.starGraph r) : ℝ) := by
  set Δ : ℝ := (maxDegreeNat (SimpleGraph.starGraph r) : ℝ)
  have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hΔ_eq : Δ = (Fintype.card V : ℝ) - 1 := by
    dsimp [Δ]; rw [maxDegreeNat_starGraph r, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr (by linarith)
  have hsqrt1 : 1 ≤ Real.sqrt Δ := by
    rw [← Real.sqrt_one, Real.sqrt_le_sqrt_iff (by linarith)]; linarith
  rw [deterministic_to_lower_bound_ratio (SimpleGraph.connected_starGraph r) hε,
    adjSpectralRadius_starGraph r, ← hΔ_eq]
  refine ⟨?_, by linarith, by linarith⟩
  change 2 * Δ / Real.sqrt Δ - 1 = 2 * Real.sqrt Δ - 1
  rw [show 2 * Δ / Real.sqrt Δ = 2 * Real.sqrt Δ by
    rw [div_eq_iff hsqrt_pos.ne', mul_assoc, Real.mul_self_sqrt (by linarith)]]

/-- Statement of the open edge-deletion superlinear distortion question: whether for every
$C > 0$, there exist $n \ge 2$, a connected graph $G$ on `Fin n`, $\varepsilon \in (0, 1)$, and a
$(1 \pm \varepsilon)$-Laplacian sparsifier $H$ of $G$ deleting at least one edge of $G$ such that
$|\lambda_1(A_H) - \lambda_1(A_G)| > C \varepsilon \lambda_1(A_G)$. -/
def EdgeDeletionSuperlinearQuestion : Prop :=
  ∀ C : ℝ, 0 < C → ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (ε : ℝ) (H : ResistorNetwork (Fin n)),
    2 ≤ n ∧ G.Connected ∧ 0 < ε ∧ ε < 1 ∧ IsLaplacianSparsifier G H ε ∧
    (∃ u v : Fin n, G.Adj u v ∧ H.conductance u v = 0) ∧
    C * ε * (let _ := Classical.decRel G.Adj; G.adjSpectralRadius) <
      |networkAdjSpectralRadius H - (let _ := Classical.decRel G.Adj; G.adjSpectralRadius)|

theorem edgeDeletionSuperlinearQuestion_def :
    EdgeDeletionSuperlinearQuestion ↔
      ∀ C : ℝ, 0 < C →
        ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (ε : ℝ) (H : ResistorNetwork (Fin n)),
          2 ≤ n ∧ G.Connected ∧ 0 < ε ∧ ε < 1 ∧ IsLaplacianSparsifier G H ε ∧
          (∃ u v : Fin n, G.Adj u v ∧ H.conductance u v = 0) ∧
          C * ε * (let _ := Classical.decRel G.Adj; G.adjSpectralRadius) <
            |networkAdjSpectralRadius H -
              (let _ := Classical.decRel G.Adj; G.adjSpectralRadius)| := by rfl

/-- Structural obstructions for superlinear distortion: if $H \in \mathcal{S}_\varepsilon(G)$
satisfies $|\lambda_1(A_H) - \lambda_1(A_G)| > C \varepsilon \lambda_1(A_G)$ with $C \ge 1$ and
$\varepsilon > 0$ on a connected nontrivial graph `G`, then `H` is not a reweighting sparsifier,
`G` cannot be a tree or a regular graph, and $C < 2 \Delta(G) / \lambda_1(A_G) - 1$. -/
theorem not_isReweighting_and_not_isTree_of_gt_mul_adjSpectralRadius [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {H : ResistorNetwork V} {ε C : ℝ}
    (hε0 : 0 < ε) (hC : 1 ≤ C) (hsp : IsLaplacianSparsifier G H ε)
    (hgt : C * ε * G.adjSpectralRadius < |networkAdjSpectralRadius H - G.adjSpectralRadius|) :
    ¬ IsReweightingSparsifier G H ε ∧ ¬ G.IsTree ∧
      (∀ d : ℕ, ¬ G.IsRegularOfDegree d) ∧
      C < 2 * (maxDegreeNat G : ℝ) / G.adjSpectralRadius - 1 := by
  have hpos : 0 < G.adjSpectralRadius := adjSpectralRadius_pos hG
  have hgt1 : ε * G.adjSpectralRadius < |networkAdjSpectralRadius H - G.adjSpectralRadius| := by
    nlinarith [mul_pos hε0 hpos]
  have hdet := abs_adjSpectralRadius_sub_le_two_maxDegree_sub hG hsp
  have hC_lt : C < 2 * (maxDegreeNat G : ℝ) / G.adjSpectralRadius - 1 := lt_sub_iff_add_lt.mpr <|
    (lt_div_iff₀ hpos).mpr <| lt_of_mul_lt_mul_right (by linarith :
      (C + 1) * G.adjSpectralRadius * ε < 2 * (maxDegreeNat G : ℝ) * ε) hε0.le
  refine ⟨fun hrew ↦ (not_le_of_gt hgt1) (abs_adjSpectralRadius_sub_le_of_isReweightingSparsifier
      hG hrew),
    fun hT ↦ (not_le_of_gt hgt1) (abs_adjSpectralRadius_sub_le_of_isTree hT hsp),
    fun d hreg ↦ ?_, hC_lt⟩
  have : Nonempty V := hG.nonempty
  have hrad : G.adjSpectralRadius = (d : ℝ) :=
    (eigenvectorDegreeGamma_of_isRegularOfDegree hG hreg).2.2.1
  have hd_pos : 0 < (d : ℝ) := hrad ▸ hpos
  rw [maxDegreeNat_of_isRegularOfDegree hreg, hrad,
    show 2 * (d : ℝ) / (d : ℝ) - 1 = 1 by field_simp [hd_pos.ne']; ring] at hC_lt; linarith

end StarAndGap

/-! ### 3. Expected Spielman–Srivastava Distortion on the Star Graph -/

section StarSSDistortion

variable {V : Type*} [Fintype V]

/-- Exact binomial second moment $\mathbb{E}[N_e(\omega)^2] = q p_e (1 - p_e) + (q p_e)^2$ of the
Spielman–Srivastava edge sample multiplicity for any edge $e$ of a connected graph `G`. -/
theorem integral_sq_ssSampleCount [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) (q : ℕ)
    (e : GraphEdge G) :
    ∫ ω, (ssSampleCount ω e.val : ℝ) ^ 2 ∂(ssSampleMeasure hG q) =
      (q : ℝ) * ssEdgeProb G e.val * (1 - ssEdgeProb G e.val) +
        ((q : ℝ) * ssEdgeProb G e.val) ^ 2 := by
  classical
  set μ := ssSampleMeasure hG q; set p : ℝ := ssEdgeProb G e.val
  let ind : GraphEdge G → ℝ := fun x ↦ if x = e then 1 else 0
  let I : Fin q → (Fin q → GraphEdge G) → ℝ := fun k ω ↦ ind (ω k)
  have hsq : ∀ ω : Fin q → GraphEdge G,
      (ssSampleCount ω e.val : ℝ) ^ 2 = ∑ k : Fin q, ∑ l : Fin q, I k ω * I l ω := fun ω ↦ by
    have hc : (ssSampleCount ω e.val : ℝ) = ∑ k : Fin q, I k ω := by
      rw [ssSampleCount_def, Finset.sum_boole]; simp only [GraphEdge.ext_iff]
    rw [hc, sq, Finset.sum_mul_sum]
  have hmean : ∀ k : Fin q, ∫ ω, I k ω ∂μ = p := fun k ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin q ↦ (ssEdgePMF hG).toMeasure) k
    have heval : ∫ ω, I k ω ∂μ = ∫ x, ind x ∂(ssEdgePMF hG).toMeasure := by
      dsimp only [μ, I]; rw [← hmp.map_eq, ssSampleMeasure_def]
      exact (integral_map (measurable_pi_apply k).aemeasurable
        (measurable_of_finite ind).aestronglyMeasurable).symm
    rw [heval, PMF.integral_eq_sum]
    simp only [ind, ssEdgePMF_toReal, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, p]
  have hIndep : iIndepFun I μ := by
    dsimp only [μ, I]; rw [ssSampleMeasure_def]
    exact (iIndepFun_pi fun _ ↦ aemeasurable_id).comp (fun _ ↦ ind)
      (fun _ ↦ measurable_of_finite _)
  have hpair : ∀ k l : Fin q,
      ∫ ω, I k ω * I l ω ∂μ = (if l = k then p - p ^ 2 else 0) + p ^ 2 := fun k l ↦ by
    by_cases hlk : l = k
    · subst hlk
      have hidem : (fun ω ↦ I l ω * I l ω) = I l := by
        ext ω; dsimp [I, ind]; split_ifs <;> ring
      rw [hidem, hmean l, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; ring
    · have hind := (hIndep.indepFun (Ne.symm hlk)).integral_fun_mul_eq_mul_integral
        (measurable_of_finite _).aestronglyMeasurable
        (measurable_of_finite _).aestronglyMeasurable
      rw [hind, hmean k, hmean l, ite_eq_right_iff.mpr fun h ↦ absurd h hlk]; ring
  simp_rw [hsq]; rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  have hrow : ∀ k : Fin q,
      ∫ ω, (∑ l : Fin q, I k ω * I l ω) ∂μ = (p - p ^ 2) + (q : ℝ) * p ^ 2 := fun k ↦ by
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]; simp_rw [hpair k]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; simp
  simp_rw [hrow]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Exact second moment of $\lambda_1(A_H)$ on the star under Spielman–Srivastava sampling**:
for `SimpleGraph.starGraph r` on $n = |V| \ge 2$ vertices and $q > 0$,
$\mathbb{E}[\lambda_1(A_H)^2] = (n - 1) (1 + (n - 2) / q)$. -/
theorem integral_sq_adjSpectralRadius_ssSparsifier_starGraph [Nontrivial V] (r : V) {q : ℕ}
    (hq : 0 < q) :
    ∫ ω, (networkAdjSpectralRadius (ssSparsifier (SimpleGraph.connected_starGraph r) ω)) ^ 2
        ∂(ssSampleMeasure (SimpleGraph.connected_starGraph r) q) =
      ((Fintype.card V : ℝ) - 1) * (1 + ((Fintype.card V : ℝ) - 2) / (q : ℝ)) := by
  classical
  set hconn := SimpleGraph.connected_starGraph r
  have hn1_pos : 0 < (Fintype.card V : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast Fintype.one_lt_card)
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hsq_rad : ∀ ω : Fin q → GraphEdge (SimpleGraph.starGraph r),
      (networkAdjSpectralRadius (ssSparsifier hconn ω)) ^ 2 =
        (((Fintype.card V : ℝ) - 1) / (q : ℝ)) ^ 2 *
          ∑ v ∈ Finset.univ.erase r, (ssSampleCount ω s(r, v) : ℝ) ^ 2 := fun ω ↦ by
    rw [networkAdjSpectralRadius_of_starGraph_support r
        (fun u v hnadj ↦ ssSparsifier_conductance_of_not_adj hconn ω hnadj),
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
      (ssSparsifier hconn ω).conductance_self, zero_pow two_ne_zero, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvr : v ≠ r := (Finset.mem_erase.mp hv).1
    rw [ssSparsifier_conductance_of_adj hconn ω (SimpleGraph.starGraph_center_adj hvr.symm),
      ssEdgeProb_starGraph r hvr]; field_simp [hq_pos.ne', hn1_pos.ne']
  simp_rw [hsq_rad]
  rw [integral_const_mul, integral_finsetSum (Finset.univ.erase r) fun _ _ ↦ Integrable.of_finite]
  have hleaf : ∀ v ∈ Finset.univ.erase r,
      ∫ ω, (ssSampleCount ω s(r, v) : ℝ) ^ 2 ∂(ssSampleMeasure hconn q) =
        (q : ℝ) * ((q : ℝ) + (Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) ^ 2 :=
    fun v hv ↦ by
      have hvr : v ≠ r := (Finset.mem_erase.mp hv).1
      rw [show ∫ ω, (ssSampleCount ω s(r, v) : ℝ) ^ 2 ∂(ssSampleMeasure hconn q) = _ from
          integral_sq_ssSampleCount hconn q
            ⟨s(r, v), mem_edgeFinsetClassical.mpr (SimpleGraph.starGraph_center_adj hvr.symm)⟩,
        ssEdgeProb_starGraph r hvr]; field_simp [hn1_pos.ne']; ring
  rw [Finset.sum_congr rfl hleaf, Finset.sum_const, nsmul_eq_mul,
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]; field_simp [hq_pos.ne', hn1_pos.ne']; ring

private lemma integral_le_sqrt_integral_sq_of_nonneg {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf_nn : ∀ ω, 0 ≤ f ω) : ∫ ω, f ω ∂μ ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) := by
  set m : ℝ := ∫ ω, f ω ∂μ
  have hvar_nn : 0 ≤ ∫ ω, (f ω - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  simp_rw [show ∀ ω : Ω, (f ω - m) ^ 2 = (f ω) ^ 2 - 2 * m * f ω + m ^ 2 from fun _ ↦ by ring]
    at hvar_nn
  rw [integral_add Integrable.of_finite (integrable_const _),
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul, integral_const,
    probReal_univ, one_smul] at hvar_nn
  exact (Real.sqrt_sq (integral_nonneg hf_nn)).symm.trans_le
    (Real.sqrt_le_sqrt (by dsimp [m] at hvar_nn ⊢; nlinarith))

/-- **Two-sided expected Spielman–Srivastava distortion bound on the star (general $q > 0$)**:
$0 \le \mathbb{E}[\lambda_1(A_H)] - \lambda_1(A_{K_{1, n-1}}) \le
\sqrt{n - 1} \, (n - 2) / (2 q)$. -/
theorem expected_ssSparsifier_adjSpectralRadius_starGraph_bounds_of_pos [Nontrivial V] (r : V)
    [DecidableRel (SimpleGraph.starGraph r).Adj] {q : ℕ} (hq : 0 < q) :
    0 ≤ (∫ ω, networkAdjSpectralRadius (ssSparsifier (SimpleGraph.connected_starGraph r) ω)
          ∂(ssSampleMeasure (SimpleGraph.connected_starGraph r) q)) -
        (SimpleGraph.starGraph r).adjSpectralRadius ∧
      (∫ ω, networkAdjSpectralRadius (ssSparsifier (SimpleGraph.connected_starGraph r) ω)
          ∂(ssSampleMeasure (SimpleGraph.connected_starGraph r) q)) -
        (SimpleGraph.starGraph r).adjSpectralRadius ≤
        Real.sqrt ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) / (2 * (q : ℝ)) := by
  set hconn := SimpleGraph.connected_starGraph r; set n : ℝ := (Fintype.card V : ℝ)
  have hq_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  refine ⟨sub_nonneg.mpr (adjSpectralRadius_le_integral_ssSparsifier hconn hq), ?_⟩
  have hcs := integral_le_sqrt_integral_sq_of_nonneg (ssSampleMeasure hconn q)
    (fun ω ↦ networkAdjSpectralRadius_nonneg (ssSparsifier hconn ω))
  rw [integral_sq_adjSpectralRadius_ssSparsifier_starGraph r hq,
    Real.sqrt_mul (sub_nonneg.mpr (Nat.one_le_cast.mpr Fintype.card_pos))] at hcs
  have hsqrt_le : Real.sqrt (1 + (n - 2) / (q : ℝ)) ≤ 1 + (n - 2) / (2 * (q : ℝ)) := by
    have hn2' : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [show (1 + (n - 2) / (2 * (q : ℝ))) ^ 2 =
      1 + (n - 2) / (q : ℝ) + ((n - 2) / (2 * (q : ℝ))) ^ 2 by field_simp [hq_pos.ne']; ring]
    linarith [sq_nonneg ((n - 2) / (2 * (q : ℝ)))]
  have hub := hcs.trans (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _))
  rw [adjSpectralRadius_starGraph r]
  linarith [show Real.sqrt (n - 1) * (1 + (n - 2) / (2 * (q : ℝ))) - Real.sqrt (n - 1) =
    Real.sqrt (n - 1) * (n - 2) / (2 * (q : ℝ)) by field_simp [hq_pos.ne']; ring]

/-- **Expected Spielman–Srivastava distortion on the star for sample budgets
$q \ge c n \log n / \varepsilon^2$**: both the sharp $(n - 2) / n = 1 - 2 / n$ finite-$n$ bound
and the uniform $\varepsilon^2 \sqrt{\Delta} / (2 c \log n)$ upper bound hold. -/
theorem expected_ssSparsifier_adjSpectralRadius_starGraph_bounds_of_budget_le [Nontrivial V]
    (r : V) [DecidableRel (SimpleGraph.starGraph r).Adj] {c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε)
    {q : ℕ}
    (hq : c * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) / ε ^ 2 ≤ (q : ℝ)) :
    0 ≤ (∫ ω, networkAdjSpectralRadius (ssSparsifier (SimpleGraph.connected_starGraph r) ω)
          ∂(ssSampleMeasure (SimpleGraph.connected_starGraph r) q)) -
        (SimpleGraph.starGraph r).adjSpectralRadius ∧
      (∫ ω, networkAdjSpectralRadius (ssSparsifier (SimpleGraph.connected_starGraph r) ω)
          ∂(ssSampleMeasure (SimpleGraph.connected_starGraph r) q)) -
        (SimpleGraph.starGraph r).adjSpectralRadius ≤
        ε ^ 2 * Real.sqrt ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) /
          (2 * c * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) ∧
      ε ^ 2 * Real.sqrt ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) /
          (2 * c * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) ≤
        ε ^ 2 * Real.sqrt (maxDegreeNat (SimpleGraph.starGraph r) : ℝ) /
          (2 * c * Real.log (Fintype.card V : ℝ)) := by
  set n : ℝ := (Fintype.card V : ℝ)
  have hn2 : 2 ≤ n := Nat.ofNat_le_cast.mpr Fintype.one_lt_card
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hq_rpos : 0 < (q : ℝ) := lt_of_lt_of_le (by positivity) hq
  obtain ⟨hlo, hhi⟩ :=
    expected_ssSparsifier_adjSpectralRadius_starGraph_bounds_of_pos r (Nat.cast_pos.mp hq_rpos)
  have hinv_q : 1 / (q : ℝ) ≤ ε ^ 2 / (c * n * Real.log n) := by
    rw [div_le_div_iff₀ hq_rpos (by positivity), one_mul]
    linarith [(div_le_iff₀ (sq_pos_of_pos hε0)).mp hq]
  have hmid : Real.sqrt (n - 1) * (n - 2) / (2 * (q : ℝ)) ≤
      ε ^ 2 * Real.sqrt (n - 1) * (n - 2) / (2 * c * n * Real.log n) := by
    rw [show Real.sqrt (n - 1) * (n - 2) / (2 * (q : ℝ)) =
        Real.sqrt (n - 1) * (n - 2) / 2 * (1 / (q : ℝ)) by ring,
      show ε ^ 2 * Real.sqrt (n - 1) * (n - 2) / (2 * c * n * Real.log n) =
        Real.sqrt (n - 1) * (n - 2) / 2 * (ε ^ 2 / (c * n * Real.log n)) by ring]
    exact mul_le_mul_of_nonneg_left hinv_q
      (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by linarith : 0 ≤ n - 2)) zero_le_two)
  have hmax : (maxDegreeNat (SimpleGraph.starGraph r) : ℝ) = n - 1 := by
    dsimp [n]; rw [maxDegreeNat_starGraph r, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  refine ⟨hlo, hhi.trans hmid, ?_⟩
  rw [hmax, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [show 0 ≤ ε ^ 2 * Real.sqrt (n - 1) * (2 * c * Real.log n) by positivity]

/-- **Expected Spielman–Srivastava distortion on the star at canonical budget
$q = \lceil c n \log n / \varepsilon^2 \rceil$**. -/
theorem expected_ssSparsifier_adjSpectralRadius_starGraph_bounds [Nontrivial V] (r : V)
    [DecidableRel (SimpleGraph.starGraph r).Adj] {c ε : ℝ} (hc : 0 < c) (hε0 : 0 < ε) :
    let q := ssSampleBudget c (Fintype.card V) ε
    0 ≤ (∫ ω, networkAdjSpectralRadius (ssSparsifier (SimpleGraph.connected_starGraph r) ω)
          ∂(ssSampleMeasure (SimpleGraph.connected_starGraph r) q)) -
        (SimpleGraph.starGraph r).adjSpectralRadius ∧
      (∫ ω, networkAdjSpectralRadius (ssSparsifier (SimpleGraph.connected_starGraph r) ω)
          ∂(ssSampleMeasure (SimpleGraph.connected_starGraph r) q)) -
        (SimpleGraph.starGraph r).adjSpectralRadius ≤
        ε ^ 2 * Real.sqrt ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) /
          (2 * c * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) ∧
      ε ^ 2 * Real.sqrt ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) /
          (2 * c * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) ≤
        ε ^ 2 * Real.sqrt (maxDegreeNat (SimpleGraph.starGraph r) : ℝ) /
          (2 * c * Real.log (Fintype.card V : ℝ)) :=
  expected_ssSparsifier_adjSpectralRadius_starGraph_bounds_of_budget_le r hc hε0
    (le_ssSampleBudget c (Fintype.card V) ε)

end StarSSDistortion

end Papers.arxiv_2606_07459
