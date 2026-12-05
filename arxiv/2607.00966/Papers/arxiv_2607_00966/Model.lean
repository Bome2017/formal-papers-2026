module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Kraizberg, "Dynamic Averaging on
   Regular Graphs", arXiv:2607.00966, https://arxiv.org/abs/2607.00966. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import PaperLib.Probability.GenericChaining.Defs
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import TauCeti.Probability.Distributions.Uniform.Finite
public import TauCeti.Probability.ProductMeasure

import PaperLib.Combinatorics.ElectricalNetwork.VoltageBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Probability.Independence.InfinitePi

/-!
# Dynamic Averaging on Regular Graphs: Model, Electrical Parameters, and MGF Recursion

Foundational definitions and structural identities for Dean Kraizberg's paper
*Dynamic Averaging on Regular Graphs* (`arXiv:2607.00966`), covering:

1. **Scoped measurable space on edges**: discrete measurable structure on `Sym2 V`.
2. **Electrical parameters and Laplacian bridge**: maximum effective resistance `rMax`, scaled
   maximum edge effective resistance `reParam`, resistance metric `resistanceMetric` (as a
   `1`-quasimetric with diameter `√(d * rMax)`), equality of the graph Laplacian `G.lapMatrix ℝ`
   with `(G.resistorNetwork 1).laplacianMatrix`, the bound `reParam G d ≤ d`, and the exact
   formula `reParam G d = 2 * (n - 1) / n` when all edges have equal effective resistance (in
   particular for edge-transitive regular graphs).
3. **Averaging matrices and edge vectors**: edge-averaging matrices `averagingMatrix e`, midpoint
   injection vectors `edgeMidVec e`, centered injection vectors `edgeCenteredVec e`, symmetry,
   `ℓ¹`-contraction, quadratic-norm drop, and inner-product identities.
4. **Probability space, dynamic averaging process, and MGF recursion**: uniform edge measure
   `uniformEdgeMeasure G`, infinite product law `processMeasure G`, load vector `loadVec`, centered
   load vector `centeredLoadVec`, discrepancy `gap`, measurability and integrability via finite
   prefix factoring, the one-step conditional expectation formula `integral_step_centeredLoadVec`,
   and the moment generating function `mgf` with its one-step recursion `mgf_succ`.

## Main declarations

- `Papers.arxiv_2607_00966.rMax`, `Papers.arxiv_2607_00966.reParam`,
  `Papers.arxiv_2607_00966.resistanceMetric`,
  `Papers.arxiv_2607_00966.isPseudoQuasiMetric_resistanceMetric`,
  `Papers.arxiv_2607_00966.quasiDiam_resistanceMetric_univ`,
  `Papers.arxiv_2607_00966.resistorNetwork_one_laplacianMatrix_eq`,
  `Papers.arxiv_2607_00966.reParam_le_deg`,
  `Papers.arxiv_2607_00966.reParam_eq_of_const_effectiveResistance`,
  `Papers.arxiv_2607_00966.reParam_eq_of_isEdgeTransitive`.
- `Papers.arxiv_2607_00966.averagingMatrix`, `Papers.arxiv_2607_00966.edgeMidVec`,
  `Papers.arxiv_2607_00966.edgeCenteredVec`.
- `Papers.arxiv_2607_00966.uniformEdgeMeasure`, `Papers.arxiv_2607_00966.processMeasure`,
  `Papers.arxiv_2607_00966.loadVec`, `Papers.arxiv_2607_00966.centeredLoadVec`,
  `Papers.arxiv_2607_00966.gap`, `Papers.arxiv_2607_00966.integral_step_centeredLoadVec`,
  `Papers.arxiv_2607_00966.mgf`, `Papers.arxiv_2607_00966.mgf_zero`,
  `Papers.arxiv_2607_00966.mgf_succ`.

## Source correspondence

Corresponds to `mainReg.tex`, Section 2 (lines 81--175, including
`rem:sameER`) and Section 3.1 (lines 354--437, including `lem:mgf-recursion`).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory SimpleGraph ElectricalNetwork
open scoped BigOperators Matrix

namespace Papers.arxiv_2607_00966

/-! ### 1. Scoped Measurable Space on Edge Pairs -/

/-- Discrete measurable space on unordered pairs `Sym2 V`. -/
scoped instance instMeasurableSpaceSym2 {V : Type*} : MeasurableSpace (Sym2 V) := ⊤

/-- Singletons in `Sym2 V` are measurable under the discrete measurable space. -/
scoped instance instMeasurableSingletonClassSym2 {V : Type*} :
    MeasurableSingletonClass (Sym2 V) := ⟨fun _ ↦ trivial⟩

/-! ### 2. Electrical Parameters, Resistance Metric, and Laplacian Bridge -/

section ElectricalParameters

variable {V : Type*} [Fintype V]

/-- Maximum effective resistance `R_max(G)` across all pairs of vertices in `G`. -/
noncomputable def rMax (G : SimpleGraph V) : ℝ :=
  sSup { r : ℝ | ∃ u v : V, r = G.effectiveResistance 1 u v }

theorem rMax_def (G : SimpleGraph V) :
    rMax G = sSup { r : ℝ | ∃ u v : V, r = G.effectiveResistance 1 u v } := by rfl

private lemma bddAbove_effectiveResistance_set (G : SimpleGraph V) :
    BddAbove { r : ℝ | ∃ u v : V, r = G.effectiveResistance 1 u v } := by
  have hsub : { r : ℝ | ∃ u v : V, r = G.effectiveResistance 1 u v } ⊆
      Set.range (fun p : V × V ↦ G.effectiveResistance 1 p.1 p.2) := by
    rintro r ⟨u, v, rfl⟩
    exact ⟨(u, v), rfl⟩
  exact (Set.finite_range _).bddAbove.mono hsub

/-- `rMax G` is always nonnegative. -/
theorem rMax_nonneg (G : SimpleGraph V) : 0 ≤ rMax G := by
  rw [rMax_def]
  rcases isEmpty_or_nonempty V with hE | hNE
  · have hEmpty : { r : ℝ | ∃ u v : V, r = G.effectiveResistance 1 u v } = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨u, _, _⟩; exact hE.false u
    rw [hEmpty, Real.sSup_empty]
  · obtain ⟨v₀⟩ := hNE
    refine le_csSup (bddAbove_effectiveResistance_set G) ⟨v₀, v₀, ?_⟩
    exact (ResistorNetwork.effectiveResistance_self _ v₀).symm

/-- Every pairwise effective resistance is bounded above by `rMax G`. -/
theorem effectiveResistance_le_rMax (G : SimpleGraph V) (u v : V) :
    G.effectiveResistance 1 u v ≤ rMax G :=
  le_csSup (bddAbove_effectiveResistance_set G) ⟨u, v, rfl⟩

/-- Scaled largest effective resistance of an edge, `Re_G = d * max_{u ~ v} R_eff(u, v)`. -/
noncomputable def reParam (G : SimpleGraph V) (d : ℕ) : ℝ :=
  (d : ℝ) * sSup { r : ℝ | ∃ u v : V, G.Adj u v ∧ r = G.effectiveResistance 1 u v }

theorem reParam_def (G : SimpleGraph V) (d : ℕ) :
    reParam G d =
      (d : ℝ) * sSup { r : ℝ | ∃ u v : V, G.Adj u v ∧ r = G.effectiveResistance 1 u v } := by
  rfl

private lemma bddAbove_adj_effectiveResistance_set (G : SimpleGraph V) :
    BddAbove { r : ℝ | ∃ u v : V, G.Adj u v ∧ r = G.effectiveResistance 1 u v } :=
  (bddAbove_effectiveResistance_set G).mono fun _ hr ↦ by
    rcases hr with ⟨u, v, _, h⟩; exact ⟨u, v, h⟩

/-- `reParam G d` is always nonnegative. -/
theorem reParam_nonneg (G : SimpleGraph V) (d : ℕ) : 0 ≤ reParam G d := by
  rw [reParam_def]
  refine mul_nonneg (Nat.cast_nonneg d) (Real.sSup_nonneg fun r hr ↦ ?_)
  rcases hr with ⟨u, v, _, rfl⟩
  exact ResistorNetwork.effectiveResistance_nonneg _ u v

/-- For every edge `{u, v}` of `G`, `d * R_eff(u, v) ≤ reParam G d`. -/
theorem mul_effectiveResistance_le_reParam (G : SimpleGraph V) (d : ℕ) {u v : V}
    (hadj : G.Adj u v) : (d : ℝ) * G.effectiveResistance 1 u v ≤ reParam G d := by
  rw [reParam_def]
  exact mul_le_mul_of_nonneg_left
    (le_csSup (bddAbove_adj_effectiveResistance_set G) ⟨u, v, hadj, rfl⟩) (Nat.cast_nonneg d)

/-- Resistance metric `ρ(u, v) = √(d * R_eff(u, v))`. -/
noncomputable def resistanceMetric (G : SimpleGraph V) (d : ℕ) (u v : V) : ℝ :=
  Real.sqrt ((d : ℝ) * G.effectiveResistance 1 u v)

theorem resistanceMetric_def (G : SimpleGraph V) (d : ℕ) (u v : V) :
    resistanceMetric G d u v = Real.sqrt ((d : ℝ) * G.effectiveResistance 1 u v) := by rfl

/-- `resistanceMetric` is nonnegative. -/
theorem resistanceMetric_nonneg (G : SimpleGraph V) (d : ℕ) (u v : V) :
    0 ≤ resistanceMetric G d u v :=
  Real.sqrt_nonneg _

/-- `resistanceMetric` vanishes on the diagonal. -/
@[simp, grind =]
theorem resistanceMetric_self (G : SimpleGraph V) (d : ℕ) (u : V) :
    resistanceMetric G d u u = 0 := by
  simp [resistanceMetric_def, SimpleGraph.effectiveResistance_def]

/-- `resistanceMetric` is symmetric. -/
theorem resistanceMetric_symm (G : SimpleGraph V) (d : ℕ) (u v : V) :
    resistanceMetric G d u v = resistanceMetric G d v u := by
  rw [resistanceMetric_def, resistanceMetric_def, SimpleGraph.effectiveResistance_def,
    ResistorNetwork.effectiveResistance_symm, ← SimpleGraph.effectiveResistance_def]

/-- On a connected graph, `resistanceMetric G d` is a pseudo-`1`-quasimetric. -/
theorem isPseudoQuasiMetric_resistanceMetric {G : SimpleGraph V} (hconn : G.Connected) (d : ℕ) :
    ProbabilityTheory.IsPseudoQuasiMetric (resistanceMetric G d) 1 := by
  classical
  have hNconn : (G.resistorNetwork 1).Connected :=
    (G.resistorNetwork_connected_iff_of_pos one_pos).mpr hconn
  refine ⟨le_rfl, resistanceMetric_nonneg G d, resistanceMetric_self G d,
    resistanceMetric_symm G d, fun x y z ↦ ?_⟩
  rw [one_mul, resistanceMetric_def, resistanceMetric_def, resistanceMetric_def]
  have hmp : ∀ a b : V,
      G.effectiveResistance 1 a b = (G.resistorNetwork 1).mpEffectiveResistance a b :=
    fun a b ↦ (ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance_of_connected
      hNconn a b).symm
  simp_rw [hmp, Real.sqrt_mul (Nat.cast_nonneg d)]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    ((G.resistorNetwork 1).mpEffectiveResistance_sqrt_triangle x y z) (Real.sqrt_nonneg _)

/-- On a connected graph, the diameter of `V` in `resistanceMetric G d` is `√(d * rMax G)`. -/
theorem quasiDiam_resistanceMetric_univ {G : SimpleGraph V} (hconn : G.Connected) (d : ℕ) :
    ProbabilityTheory.quasiDiam (resistanceMetric G d) Set.univ =
      Real.sqrt ((d : ℝ) * rMax G) := by
  have hneV : Nonempty V := hconn.nonempty
  obtain ⟨v₀⟩ := hneV
  have hle : ProbabilityTheory.quasiDiam (resistanceMetric G d) Set.univ ≤
      Real.sqrt ((d : ℝ) * rMax G) := by
    refine ProbabilityTheory.quasiDiam_le_of_forall (Real.sqrt_nonneg _) fun u _ v _ ↦ ?_
    rw [resistanceMetric_def]
    exact Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (effectiveResistance_le_rMax G u v) (Nat.cast_nonneg d))
  obtain ⟨⟨u, v⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (V × V))
    (fun p ↦ G.effectiveResistance 1 p.1 p.2) ⟨(v₀, v₀), Finset.mem_univ _⟩
  have hrMax_le : rMax G ≤ G.effectiveResistance 1 u v := by
    rw [rMax_def]
    refine csSup_le ⟨G.effectiveResistance 1 v₀ v₀, v₀, v₀, rfl⟩ ?_
    rintro r ⟨a, b, rfl⟩
    exact hmax (a, b) (Finset.mem_univ _)
  have hrMax : rMax G = G.effectiveResistance 1 u v :=
    le_antisymm hrMax_le (effectiveResistance_le_rMax G u v)
  have hge : Real.sqrt ((d : ℝ) * rMax G) ≤
      ProbabilityTheory.quasiDiam (resistanceMetric G d) Set.univ := by
    rw [hrMax, ← resistanceMetric_def, ProbabilityTheory.quasiDiam_def]
    have hfin : ProbabilityTheory.quasiEDiam (resistanceMetric G d) Set.univ ≠ ⊤ :=
      (ProbabilityTheory.quasiEDiam_lt_top_of_finite Set.finite_univ).ne
    simpa [ENNReal.toReal_ofReal (resistanceMetric_nonneg G d u v)] using
      ENNReal.toReal_mono hfin
        (ProbabilityTheory.ofReal_le_quasiEDiam (Set.mem_univ u) (Set.mem_univ v))
  exact le_antisymm hle hge

section LaplacianBridge

/-- The Laplacian matrix of the unit-resistance network `G.resistorNetwork 1` coincides with
Mathlib's combinatorial Laplacian `G.lapMatrix ℝ`. -/
theorem resistorNetwork_one_laplacianMatrix_eq [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : (G.resistorNetwork 1).laplacianMatrix = G.lapMatrix ℝ := by
  ext i j
  rw [ResistorNetwork.laplacianMatrix_apply, SimpleGraph.lapMatrix, Matrix.sub_apply,
    SimpleGraph.degMatrix, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  have hcond : ∀ a b : V, (G.resistorNetwork 1).conductance a b = if G.Adj a b then 1 else 0 := by
    intro a b
    by_cases hab : G.Adj a b
    · simp [hab]
    · simp [hab]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, hcond, SimpleGraph.degree_eq_sum_if_adj, G.loopless.irrefl, sub_zero]
  · simp only [hij, ↓reduceIte, hcond, zero_sub]

private lemma exists_adj_of_connected_two_le {G : SimpleGraph V} (hconn : G.Connected)
    (h2 : 2 ≤ Fintype.card V) : ∃ u v : V, G.Adj u v := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨w⟩ := hconn.preconnected u v
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ z _ hadj _ => exact ⟨u, z, hadj⟩

/-- `reParam G d ≤ d` for every finite connected `d`-regular graph. -/
theorem reParam_le_deg {G : SimpleGraph V} {d : ℕ} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree d) : reParam G d ≤ (d : ℝ) := by
  by_cases h2 : 2 ≤ Fintype.card V
  · obtain ⟨u₀, v₀, hadj₀⟩ := exists_adj_of_connected_two_le hconn h2
    rw [reParam_def]
    have hsup : sSup { r : ℝ | ∃ u v : V, G.Adj u v ∧ r = G.effectiveResistance 1 u v } ≤ 1 := by
      refine csSup_le ⟨G.effectiveResistance 1 u₀ v₀, u₀, v₀, hadj₀, rfl⟩ ?_
      rintro r ⟨u, v, hadj, rfl⟩
      exact SimpleGraph.effectiveResistance_adj_le hadj
    have hd : (d : ℝ) * sSup { r : ℝ | ∃ u v : V, G.Adj u v ∧ r = G.effectiveResistance 1 u v } ≤
        (d : ℝ) * 1 := mul_le_mul_of_nonneg_left hsup (Nat.cast_nonneg d)
    simpa only [mul_one] using hd
  · have hle1 : Fintype.card V ≤ 1 := by omega
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle1
    obtain ⟨v₀⟩ := hconn.nonempty
    have hd0 : d = 0 := by
      rw [← hreg.degree_eq v₀]
      exact SimpleGraph.degree_eq_zero_of_subsingleton v₀
    subst hd0
    simp [reParam_def]

/-- Exact formula for `reParam G d` when all edges of `G` have equal effective resistance:
`reParam G d = 2 * (n - 1) / n`. -/
theorem reParam_eq_of_const_effectiveResistance {G : SimpleGraph V} {d : ℕ}
    [DecidableRel G.Adj] (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V)
    (hreg : G.IsRegularOfDegree d)
    (hconst : ∃ r : ℝ, ∀ u v : V, G.Adj u v → G.effectiveResistance 1 u v = r) :
    reParam G d = 2 * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := by
  classical
  obtain ⟨r, hr⟩ := hconst
  obtain ⟨u₀, v₀, hadj₀⟩ := exists_adj_of_connected_two_le hconn h2
  have hS_eq : { x : ℝ | ∃ u v : V, G.Adj u v ∧ x = G.effectiveResistance 1 u v } = {r} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨u, v, huv, hx⟩ ↦ hx.trans (hr u v huv),
      fun hx ↦ ⟨u₀, v₀, hadj₀, hx.trans (hr u₀ v₀ hadj₀).symm⟩⟩
  have hre : reParam G d = (d : ℝ) * r := by
    rw [reParam_def, hS_eq, csSup_singleton]
  let N := G.resistorNetwork 1
  have hNconn : N.Connected := (G.resistorNetwork_connected_iff_of_pos one_pos).mpr hconn
  have hfoster := ResistorNetwork.foster_sum_sym2_of_connected hNconn
  have hterm : ∀ e : Sym2 V,
      N.conductanceSym2 e * N.mpEffectiveResistanceSym2 e =
        if e ∈ G.edgeFinset then r else 0 := fun e ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      rw [ResistorNetwork.conductanceSym2_mk, ResistorNetwork.mpEffectiveResistanceSym2_mk,
        ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance_of_connected hNconn]
      split_ifs with hmem
      · have huv : G.Adj u v := by simpa only [SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet] using hmem
        simp only [N, SimpleGraph.resistorNetwork_conductance_of_adj one_pos huv, inv_one, one_mul]
        exact hr u v huv
      · have hnadj : ¬ G.Adj u v := by simpa only [SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet] using hmem
        simp [N, hnadj]
  have hsum : ∑ e : Sym2 V, N.conductanceSym2 e * N.mpEffectiveResistanceSym2 e =
      (G.edgeFinset.card : ℝ) * r := by
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have hdegsum := G.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : V, G.degree v = Fintype.card V * d := by
    simp [hreg.degree_eq]
  have hcardE : (G.edgeFinset.card : ℝ) * 2 = (Fintype.card V : ℝ) * (d : ℝ) := by
    exact_mod_cast (by linarith : G.edgeFinset.card * 2 = Fintype.card V * d)
  have hcardV_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrel : (Fintype.card V : ℝ) * ((d : ℝ) * r) = 2 * ((Fintype.card V : ℝ) - 1) := by
    calc (Fintype.card V : ℝ) * ((d : ℝ) * r)
        = ((G.edgeFinset.card : ℝ) * 2) * r := by rw [← mul_assoc, ← hcardE]
      _ = 2 * ((G.edgeFinset.card : ℝ) * r) := by ring
      _ = 2 * ((Fintype.card V : ℝ) - 1) := by rw [← hsum, hfoster]
  rw [hre]
  exact eq_div_of_mul_eq hcardV_ne (by linarith)

/-- Exact formula for `reParam G d` when `G` is connected, `d`-regular, and edge-transitive. -/
theorem reParam_eq_of_isEdgeTransitive {G : SimpleGraph V} {d : ℕ} [DecidableRel G.Adj]
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) (het : G.IsEdgeTransitive)
    (hreg : G.IsRegularOfDegree d) :
    reParam G d = 2 * ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) := by
  refine reParam_eq_of_const_effectiveResistance hconn h2 hreg ?_
  refine ⟨2 * ((Fintype.card V : ℝ) - 1) / ((Fintype.card V : ℝ) * (d : ℝ)) * 1,
    fun u v huv ↦ ?_⟩
  exact het.effectiveResistance_eq_of_isRegularOfDegree hconn hreg one_pos huv

end LaplacianBridge

end ElectricalParameters

/-! ### 3. Averaging Matrices and Edge Update Vectors -/

section AveragingOperators

variable {V : Type*}

/-- Averaging matrix `A_e = I - (1 / 2) * (e_u - e_v)(e_u - e_v)ᵀ` for `e = s(u, v)`. -/
noncomputable def averagingMatrix [DecidableEq V] (e : Sym2 V) : Matrix V V ℝ :=
  1 - (1 / 2 : ℝ) • ElectricalNetwork.rankOnePairSym2 e

theorem averagingMatrix_def [DecidableEq V] (e : Sym2 V) :
    averagingMatrix e = 1 - (1 / 2 : ℝ) • ElectricalNetwork.rankOnePairSym2 e := by rfl

theorem averagingMatrix_mk [DecidableEq V] (u v : V) :
    averagingMatrix s(u, v) = 1 - (1 / 2 : ℝ) • ElectricalNetwork.rankOnePair u v := by rfl

@[simp, grind =]
theorem averagingMatrix_apply [DecidableEq V] (e : Sym2 V) (i j : V) :
    averagingMatrix e i j =
      (if i = j then (1 : ℝ) else 0) - (1 / 2 : ℝ) * ElectricalNetwork.rankOnePairSym2 e i j := by
  simp [averagingMatrix_def, Matrix.one_apply]

/-- Every averaging matrix `A_e` is symmetric (Hermitian). -/
theorem isHermitian_averagingMatrix [DecidableEq V] (e : Sym2 V) :
    (averagingMatrix e).IsHermitian := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [averagingMatrix_mk]
    refine Matrix.isHermitian_one.sub ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
      (isHermitian_rankOnePair u v).eq]

/-- `A_e *ᵥ θ = θ - ((θ u - θ v) / 2) • δ_{u, v}` for `e = s(u, v)`. -/
theorem averagingMatrix_mulVec_sub_self [Fintype V] [DecidableEq V] (u v : V) (θ : V → ℝ) :
    averagingMatrix s(u, v) *ᵥ θ =
      θ - ((θ u - θ v) / 2) • ElectricalNetwork.unitDemand u v := by
  rw [averagingMatrix_mk, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  congr 1
  rw [rankOnePair_eq_vecMulVec_unitDemand]
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
  have hdot : ∑ j : V, unitDemand u v j * θ j = θ u - θ v := by
    simpa [mul_comm] using sum_mul_unitDemand θ u v
  calc (1 / 2 : ℝ) * ∑ j : V, unitDemand u v i * unitDemand u v j * θ j
      = (1 / 2 : ℝ) * (unitDemand u v i * ∑ j : V, unitDemand u v j * θ j) := by
        congr 1; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    _ = ((θ u - θ v) / 2) * unitDemand u v i := by rw [hdot]; ring

/-- On `u` (and `v`), `A_{s(u, v)} *ᵥ θ` evaluates to `(θ u + θ v) / 2`. -/
theorem averagingMatrix_mulVec_apply_left [Fintype V] [DecidableEq V] (u v : V) (θ : V → ℝ) :
    (averagingMatrix s(u, v) *ᵥ θ) u = (θ u + θ v) / 2 := by
  rw [averagingMatrix_mulVec_sub_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv; simp
  · rw [unitDemand_apply_left huv]; ring

/-- On `v`, `A_{s(u, v)} *ᵥ θ` evaluates to `(θ u + θ v) / 2`. -/
theorem averagingMatrix_mulVec_apply_right [Fintype V] [DecidableEq V] (u v : V) (θ : V → ℝ) :
    (averagingMatrix s(u, v) *ᵥ θ) v = (θ u + θ v) / 2 := by
  rw [averagingMatrix_mulVec_sub_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv; simp
  · rw [unitDemand_apply_right huv]; ring

/-- Outside `{u, v}`, `A_{s(u, v)} *ᵥ θ` leaves coordinates unchanged. -/
theorem averagingMatrix_mulVec_apply_of_ne [Fintype V] [DecidableEq V] {u v i : V}
    (hiu : i ≠ u) (hiv : i ≠ v) (θ : V → ℝ) :
    (averagingMatrix s(u, v) *ᵥ θ) i = θ i := by
  rw [averagingMatrix_mulVec_sub_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    unitDemand_apply_of_ne hiu hiv, mul_zero, sub_zero]

/-- Constant vectors are fixed by `A_e`. -/
@[simp]
theorem averagingMatrix_mulVec_const [Fintype V] [DecidableEq V] (e : Sym2 V) (c : ℝ) :
    averagingMatrix e *ᵥ (fun _ ↦ c) = fun _ ↦ c := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [averagingMatrix_mulVec_sub_self, sub_self, zero_div, zero_smul, sub_zero]

/-- Averaging preserves the sum of coordinates. -/
@[simp, grind =]
theorem sum_averagingMatrix_mulVec [Fintype V] [DecidableEq V] (e : Sym2 V) (θ : V → ℝ) :
    ∑ i : V, (averagingMatrix e *ᵥ θ) i = ∑ i : V, θ i := by
  induction e using Sym2.ind with
  | _ u v =>
    simp_rw [averagingMatrix_mulVec_sub_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, sum_unitDemand, mul_zero, sub_zero]

/-- `A_e` is a contraction for the `ℓ¹`-norm. -/
theorem l1_norm_averagingMatrix_mulVec_le [Fintype V] [DecidableEq V] (e : Sym2 V) (θ : V → ℝ) :
    ∑ i : V, |(averagingMatrix e *ᵥ θ) i| ≤ ∑ i : V, |θ i| := by
  induction e using Sym2.ind with
  | _ u v =>
    by_cases huv : u = v
    · subst huv
      have hId : averagingMatrix s(u, u) *ᵥ θ = θ := by
        rw [averagingMatrix_mulVec_sub_self]; simp
      rw [hId]
    · have hv_mem : v ∈ Finset.univ.erase u :=
        Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
      have hsplit : ∀ f : V → ℝ, ∑ i : V, f i =
          f u + f v + ∑ i ∈ (Finset.univ.erase u).erase v, f i := fun f ↦ by
        rw [← Finset.add_sum_erase _ f (Finset.mem_univ u),
          ← Finset.add_sum_erase _ f hv_mem, add_assoc]
      rw [hsplit (fun i ↦ |(averagingMatrix s(u, v) *ᵥ θ) i|), hsplit (fun i ↦ |θ i|)]
      have hrest : ∑ i ∈ (Finset.univ.erase u).erase v, |(averagingMatrix s(u, v) *ᵥ θ) i| =
          ∑ i ∈ (Finset.univ.erase u).erase v, |θ i| := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
        have hiu : i ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        rw [averagingMatrix_mulVec_apply_of_ne hiu hiv]
      rw [hrest, averagingMatrix_mulVec_apply_left, averagingMatrix_mulVec_apply_right]
      have hpair : |(θ u + θ v) / 2| + |(θ u + θ v) / 2| ≤ |θ u| + |θ v| := by
        have h2 : |(θ u + θ v) / 2| + |(θ u + θ v) / 2| = |θ u + θ v| := by
          rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; ring
        rw [h2]
        exact abs_add_le _ _
      linarith

/-- Quadratic norm drop identity: `‖A_{s(u, v)} θ‖₂² - ‖θ‖₂² = -(1 / 2) * (θ u - θ v)²`. -/
theorem norm_sq_averagingMatrix_mulVec_sub [Fintype V] [DecidableEq V] (u v : V) (θ : V → ℝ) :
    ∑ i : V, (averagingMatrix s(u, v) *ᵥ θ) i ^ 2 - ∑ i : V, θ i ^ 2 =
      -(1 / 2 : ℝ) * (θ u - θ v) ^ 2 := by
  have hexp : ∀ i : V, (averagingMatrix s(u, v) *ᵥ θ) i ^ 2 =
      θ i ^ 2 - (θ u - θ v) * (θ i * unitDemand u v i) +
        ((θ u - θ v) ^ 2 / 4) * (unitDemand u v i) ^ 2 := fun i ↦ by
    rw [averagingMatrix_mulVec_sub_self, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hunit_sq : ∑ i : V, (unitDemand u v i) ^ 2 = if u = v then 0 else 2 := by
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ↓reduceIte]
      have hv_mem : v ∈ Finset.univ.erase u :=
        Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), ← Finset.add_sum_erase _ _ hv_mem]
      have h0 : ∑ i ∈ (Finset.univ.erase u).erase v, (unitDemand u v i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hiv : i ≠ v := (Finset.mem_erase.mp hi).1
          have hiu : i ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          rw [unitDemand_apply_of_ne hiu hiv, zero_pow two_ne_zero]
      rw [h0, unitDemand_apply_left huv, unitDemand_apply_right huv]
      norm_num
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_mul_unitDemand, hunit_sq]
  by_cases huv : u = v
  · subst huv; simp
  · simp only [huv, ↓reduceIte]; ring

/-- Edge midpoint injection vector `(1 / 2) • (e_u + e_v)` for `e = s(u, v)`. -/
noncomputable def edgeMidVec [DecidableEq V] (e : Sym2 V) : V → ℝ :=
  Sym2.lift ⟨fun u v ↦ (1 / 2 : ℝ) • (Pi.single u (1 : ℝ) + Pi.single v (1 : ℝ)),
    fun u v ↦ by dsimp only; rw [add_comm]⟩ e

theorem edgeMidVec_def [DecidableEq V] (e : Sym2 V) :
    edgeMidVec e = Sym2.lift ⟨fun u v ↦ (1 / 2 : ℝ) • (Pi.single u (1 : ℝ) + Pi.single v (1 : ℝ)),
      fun u v ↦ by dsimp only; rw [add_comm]⟩ e := by rfl

@[simp, grind =]
theorem edgeMidVec_mk [DecidableEq V] (u v : V) :
    edgeMidVec s(u, v) = (1 / 2 : ℝ) • (Pi.single u (1 : ℝ) + Pi.single v (1 : ℝ)) := by rfl

/-- Explicit entrywise formula for `edgeMidVec s(u, v)`. -/
theorem edgeMidVec_mk_apply [DecidableEq V] (u v i : V) :
    edgeMidVec s(u, v) i =
      (1 / 2 : ℝ) * ((if i = u then (1 : ℝ) else 0) + if i = v then 1 else 0) := by
  simp [edgeMidVec_mk, Pi.single_apply]

/-- Every entry of `edgeMidVec e` is nonnegative. -/
theorem edgeMidVec_nonneg [DecidableEq V] (e : Sym2 V) (i : V) : 0 ≤ edgeMidVec e i := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [edgeMidVec_mk_apply]
    positivity

/-- The entries of `edgeMidVec e` sum to `1`. -/
@[simp, grind =]
theorem sum_edgeMidVec [Fintype V] [DecidableEq V] (e : Sym2 V) :
    ∑ i : V, edgeMidVec e i = 1 := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [edgeMidVec_mk, Pi.smul_apply, Pi.add_apply, smul_eq_mul, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
    norm_num

/-- Centered edge injection vector `c_e = (1 / 2) (e_u + e_v) - (1 / |V|) 1`. -/
noncomputable def edgeCenteredVec [Fintype V] [DecidableEq V] (e : Sym2 V) : V → ℝ :=
  fun i ↦ edgeMidVec e i - (Fintype.card V : ℝ)⁻¹

theorem edgeCenteredVec_def [Fintype V] [DecidableEq V] (e : Sym2 V) :
    edgeCenteredVec e = fun i ↦ edgeMidVec e i - (Fintype.card V : ℝ)⁻¹ := by rfl

@[simp, grind =]
theorem edgeCenteredVec_apply [Fintype V] [DecidableEq V] (e : Sym2 V) (i : V) :
    edgeCenteredVec e i = edgeMidVec e i - (Fintype.card V : ℝ)⁻¹ := by rfl

/-- The centered edge vector has coordinate sum zero. -/
theorem sum_edgeCenteredVec [Fintype V] [DecidableEq V] (e : Sym2 V) :
    ∑ i : V, edgeCenteredVec e i = 0 := by
  have hneV : Nonempty V := by
    induction e using Sym2.ind with | _ u _ => exact ⟨u⟩
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [edgeCenteredVec_apply, Finset.sum_sub_distrib, sum_edgeMidVec, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hne, sub_self]

/-- Pairing a zero-sum vector `θ` with `edgeCenteredVec s(u, v)` yields `(θ u + θ v) / 2`. -/
theorem dotProduct_edgeCenteredVec_of_sum_zero [Fintype V] [DecidableEq V] {θ : V → ℝ}
    (hθ : ∑ i : V, θ i = 0) (u v : V) :
    θ ⬝ᵥ edgeCenteredVec s(u, v) = (θ u + θ v) / 2 := by
  simp only [dotProduct, edgeCenteredVec_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hθ, zero_mul, sub_zero, edgeMidVec_mk_apply]
  have hterm : ∀ i : V,
      θ i * ((1 / 2 : ℝ) * ((if i = u then (1 : ℝ) else 0) + if i = v then 1 else 0)) =
        (if i = u then θ i / 2 else 0) + (if i = v then θ i / 2 else 0) := fun i ↦ by
    split_ifs <;> ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

end AveragingOperators

/-! ### 4. Probability Space, Dynamic Averaging Process, and MGF Recursion -/

section ProcessAndMGF

variable {V : Type*}

/-- Uniform probability measure on the edge set `G.edgeSet`. -/
noncomputable def uniformEdgeMeasure (G : SimpleGraph V) : Measure G.edgeSet :=
  ProbabilityTheory.uniformOn (Set.univ : Set G.edgeSet)

theorem uniformEdgeMeasure_def (G : SimpleGraph V) :
    uniformEdgeMeasure G = ProbabilityTheory.uniformOn (Set.univ : Set G.edgeSet) := by rfl

/-- Infinite i.i.d. product measure on edge-selection sequences `ℕ → G.edgeSet`. -/
noncomputable def processMeasure (G : SimpleGraph V) : Measure (ℕ → G.edgeSet) :=
  MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ uniformEdgeMeasure G)

theorem processMeasure_def (G : SimpleGraph V) :
    processMeasure G = MeasureTheory.Measure.infinitePi (fun _ : ℕ ↦ uniformEdgeMeasure G) := by
  rfl

private lemma edgeSet_nonempty_of_connected [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) : Nonempty G.edgeSet := by
  obtain ⟨u, v, huv⟩ := exists_adj_of_connected_two_le hconn h2
  exact ⟨⟨s(u, v), huv⟩⟩

/-- `uniformEdgeMeasure G` is a probability measure whenever `G` is finite, connected, and has at
least two vertices. -/
theorem isProbabilityMeasure_uniformEdgeMeasure [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) :
    IsProbabilityMeasure (uniformEdgeMeasure G) := by
  have hne : Nonempty G.edgeSet := edgeSet_nonempty_of_connected hconn h2
  rw [uniformEdgeMeasure_def]
  infer_instance

/-- `processMeasure G` is a probability measure whenever `G` is finite, connected, and has at
least two vertices. -/
theorem isProbabilityMeasure_processMeasure [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) :
    IsProbabilityMeasure (processMeasure G) := by
  have hprob : IsProbabilityMeasure (uniformEdgeMeasure G) :=
    isProbabilityMeasure_uniformEdgeMeasure hconn h2
  rw [processMeasure_def]
  infer_instance

private lemma measurable_prefixProj (G : SimpleGraph V) (t : ℕ) :
    Measurable (fun ω : ℕ → G.edgeSet ↦ fun s : Fin t ↦ ω s.val) :=
  Measurable.of_eval fun s ↦ measurable_pi_apply s.val

section LoadProcess

variable [Fintype V] [DecidableEq V]

/-- Load vector `x(t)` at time `t` for arrival sequence `w` and edge sequence `ω`. -/
noncomputable def loadVec (G : SimpleGraph V) (w : ℕ → ℝ) : ℕ → (ℕ → G.edgeSet) → (V → ℝ)
  | 0, _ => 0
  | t + 1, ω => averagingMatrix (ω t).1 *ᵥ loadVec G w t ω + w t • edgeMidVec (ω t).1

@[simp, grind =]
theorem loadVec_zero (G : SimpleGraph V) (w : ℕ → ℝ) (ω : ℕ → G.edgeSet) :
    loadVec G w 0 ω = 0 := by rfl

@[simp, grind =]
theorem loadVec_succ (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ) (ω : ℕ → G.edgeSet) :
    loadVec G w (t + 1) ω =
      averagingMatrix (ω t).1 *ᵥ loadVec G w t ω + w t • edgeMidVec (ω t).1 := by rfl

/-- If `w t ≥ 0` for all `t`, then `loadVec G w t ω i ≥ 0` everywhere. -/
theorem loadVec_nonneg (G : SimpleGraph V) {w : ℕ → ℝ} (hw : ∀ s, 0 ≤ w s)
    (t : ℕ) (ω : ℕ → G.edgeSet) (i : V) : 0 ≤ loadVec G w t ω i := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rw [loadVec_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have havg : 0 ≤ (averagingMatrix (ω t).1 *ᵥ loadVec G w t ω) i := by
      have hex : ∀ e : Sym2 V, ∃ u v : V, e = s(u, v) := Sym2.ind fun u v ↦ ⟨u, v, rfl⟩
      obtain ⟨u, v, huv⟩ := hex (ω t).1
      rw [huv]
      by_cases hiu : i = u
      · subst hiu
        rw [averagingMatrix_mulVec_apply_left]
        linarith [ih i, ih v]
      · by_cases hiv : i = v
        · subst hiv
          rw [averagingMatrix_mulVec_apply_right]
          linarith [ih u, ih i]
        · rw [averagingMatrix_mulVec_apply_of_ne hiu hiv]
          exact ih i
    exact add_nonneg havg (mul_nonneg (hw t) (edgeMidVec_nonneg (ω t).1 i))

/-- Total load across all vertices equals `∑ s < t, w s`. -/
theorem sum_loadVec_eq (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ)
    (ω : ℕ → G.edgeSet) : ∑ i : V, loadVec G w t ω i = ∑ s ∈ Finset.range t, w s := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [loadVec_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      sum_averagingMatrix_mulVec, ← Finset.mul_sum, sum_edgeMidVec, mul_one, ih,
      Finset.sum_range_succ]

/-- Centered load vector `X_i(t) = x_i(t) - (1 / |V|) * ∑ s < t, w s`. -/
noncomputable def centeredLoadVec (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ)
    (ω : ℕ → G.edgeSet) (i : V) : ℝ :=
  loadVec G w t ω i - (∑ s ∈ Finset.range t, w s) / (Fintype.card V : ℝ)

theorem centeredLoadVec_def (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ) (ω : ℕ → G.edgeSet)
    (i : V) :
    centeredLoadVec G w t ω i =
      loadVec G w t ω i - (∑ s ∈ Finset.range t, w s) / (Fintype.card V : ℝ) := by rfl

@[simp, grind =]
theorem centeredLoadVec_apply (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ) (ω : ℕ → G.edgeSet)
    (i : V) :
    centeredLoadVec G w t ω i =
      loadVec G w t ω i - (∑ s ∈ Finset.range t, w s) / (Fintype.card V : ℝ) := by rfl

@[simp, grind =]
theorem centeredLoadVec_zero (G : SimpleGraph V) (w : ℕ → ℝ) (ω : ℕ → G.edgeSet) :
    centeredLoadVec G w 0 ω = 0 := by
  ext i
  simp [centeredLoadVec_apply]

/-- One-step affine update for the centered load vector:
`X(t + 1) = A_{e_t} X(t) + w_t c_{e_t}`. -/
theorem centeredLoadVec_succ (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ) (ω : ℕ → G.edgeSet) :
    centeredLoadVec G w (t + 1) ω =
      averagingMatrix (ω t).1 *ᵥ centeredLoadVec G w t ω + w t • edgeCenteredVec (ω t).1 := by
  ext i
  let m : ℝ := (∑ s ∈ Finset.range t, w s) / (Fintype.card V : ℝ)
  have hdecomp : loadVec G w t ω = centeredLoadVec G w t ω + fun _ ↦ m := by
    ext j; simp [centeredLoadVec_apply, m]
  rw [centeredLoadVec_apply, loadVec_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hdecomp, Matrix.mulVec_add, averagingMatrix_mulVec_const, Pi.add_apply,
    Finset.sum_range_succ, add_div, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    edgeCenteredVec_apply, div_eq_mul_inv]
  ring

/-- The centered load vector has zero coordinate sum. -/
theorem sum_centeredLoadVec [Nonempty V] (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ)
    (ω : ℕ → G.edgeSet) : ∑ i : V, centeredLoadVec G w t ω i = 0 := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [centeredLoadVec_apply, Finset.sum_sub_distrib, sum_loadVec_eq, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hne, sub_self]

/-- Load discrepancy `Gap(t) = max_i X_i(t) - min_i X_i(t)`. -/
noncomputable def gap [Nonempty V] (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ)
    (ω : ℕ → G.edgeSet) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (centeredLoadVec G w t ω) -
    Finset.univ.inf' Finset.univ_nonempty (centeredLoadVec G w t ω)

theorem gap_def [Nonempty V] (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ) (ω : ℕ → G.edgeSet) :
    gap G w t ω =
      Finset.univ.sup' Finset.univ_nonempty (centeredLoadVec G w t ω) -
        Finset.univ.inf' Finset.univ_nonempty (centeredLoadVec G w t ω) := by rfl

/-- `Gap(t)` coincides with `max_i x_i(t) - min_i x_i(t)`. -/
theorem gap_eq_loadVec [Nonempty V] (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ)
    (ω : ℕ → G.edgeSet) :
    gap G w t ω =
      Finset.univ.sup' Finset.univ_nonempty (loadVec G w t ω) -
        Finset.univ.inf' Finset.univ_nonempty (loadVec G w t ω) := by
  let c : ℝ := (∑ s ∈ Finset.range t, w s) / (Fintype.card V : ℝ)
  have hsup : Finset.univ.sup' Finset.univ_nonempty (centeredLoadVec G w t ω) =
      Finset.univ.sup' Finset.univ_nonempty (loadVec G w t ω) - c := by
    refine le_antisymm
      (Finset.sup'_le _ _ fun i hi ↦
        sub_le_sub_right (Finset.le_sup' (loadVec G w t ω) hi) c) ?_
    obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (loadVec G w t ω)
    rw [hmax]
    exact Finset.le_sup' (centeredLoadVec G w t ω) hi₀
  have hinf : Finset.univ.inf' Finset.univ_nonempty (centeredLoadVec G w t ω) =
      Finset.univ.inf' Finset.univ_nonempty (loadVec G w t ω) - c := by
    refine le_antisymm ?_
      (Finset.le_inf' _ _ fun i hi ↦
        sub_le_sub_right (Finset.inf'_le (loadVec G w t ω) hi) c)
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (loadVec G w t ω)
    rw [hmin]
    exact Finset.inf'_le (centeredLoadVec G w t ω) hi₀
  rw [gap_def, hsup, hinf]
  ring

/-- At `t = 0`, `gap G w 0 ω = 0`. -/
@[simp, grind =]
theorem gap_zero [Nonempty V] (G : SimpleGraph V) (w : ℕ → ℝ) (ω : ℕ → G.edgeSet) :
    gap G w 0 ω = 0 := by
  simp [gap_def]

/-- `gap G w t ω ≥ 0` for all `t, ω`. -/
theorem gap_nonneg [Nonempty V] (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ) (ω : ℕ → G.edgeSet) :
    0 ≤ gap G w t ω := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have h1 : Finset.univ.inf' Finset.univ_nonempty (centeredLoadVec G w t ω) ≤
      centeredLoadVec G w t ω v₀ := Finset.inf'_le _ (Finset.mem_univ v₀)
  have h2 : centeredLoadVec G w t ω v₀ ≤
      Finset.univ.sup' Finset.univ_nonempty (centeredLoadVec G w t ω) :=
    Finset.le_sup' _ (Finset.mem_univ v₀)
  rw [gap_def]
  linarith

/-- Every pairwise difference `|X_u(t) - X_v(t)|` is bounded by `Gap(t)`. -/
theorem abs_sub_le_gap [Nonempty V] (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ)
    (ω : ℕ → G.edgeSet) (u v : V) :
    |centeredLoadVec G w t ω u - centeredLoadVec G w t ω v| ≤ gap G w t ω := by
  have hu_le : centeredLoadVec G w t ω u ≤
      Finset.univ.sup' Finset.univ_nonempty (centeredLoadVec G w t ω) :=
    Finset.le_sup' _ (Finset.mem_univ u)
  have hu_ge : Finset.univ.inf' Finset.univ_nonempty (centeredLoadVec G w t ω) ≤
      centeredLoadVec G w t ω u := Finset.inf'_le _ (Finset.mem_univ u)
  have hv_le : centeredLoadVec G w t ω v ≤
      Finset.univ.sup' Finset.univ_nonempty (centeredLoadVec G w t ω) :=
    Finset.le_sup' _ (Finset.mem_univ v)
  have hv_ge : Finset.univ.inf' Finset.univ_nonempty (centeredLoadVec G w t ω) ≤
      centeredLoadVec G w t ω v := Finset.inf'_le _ (Finset.mem_univ v)
  rw [gap_def, abs_le]
  constructor <;> linarith

/-- `Gap(t) ≤ 2 * max_v |X_v(t) - X_o(t)|` for any reference vertex `o : V`. -/
theorem gap_le_two_mul_sup_abs_sub [Nonempty V] (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ)
    (ω : ℕ → G.edgeSet) (o : V) :
    gap G w t ω ≤ 2 * Finset.univ.sup' Finset.univ_nonempty
      (fun v ↦ |centeredLoadVec G w t ω v - centeredLoadVec G w t ω o|) := by
  obtain ⟨u, hu, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (centeredLoadVec G w t ω)
  obtain ⟨v, hv, hmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (centeredLoadVec G w t ω)
  have h1 : |centeredLoadVec G w t ω u - centeredLoadVec G w t ω o| ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun x ↦ |centeredLoadVec G w t ω x - centeredLoadVec G w t ω o|) :=
    Finset.le_sup' (fun x ↦ |centeredLoadVec G w t ω x - centeredLoadVec G w t ω o|) hu
  have h2 : |centeredLoadVec G w t ω v - centeredLoadVec G w t ω o| ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun x ↦ |centeredLoadVec G w t ω x - centeredLoadVec G w t ω o|) :=
    Finset.le_sup' (fun x ↦ |centeredLoadVec G w t ω x - centeredLoadVec G w t ω o|) hv
  rw [gap_def, hmax, hmin]
  have htri : centeredLoadVec G w t ω u - centeredLoadVec G w t ω v ≤
      |centeredLoadVec G w t ω u - centeredLoadVec G w t ω o| +
        |centeredLoadVec G w t ω v - centeredLoadVec G w t ω o| := by
    rcases abs_cases (centeredLoadVec G w t ω u - centeredLoadVec G w t ω o) with ⟨hu1, _⟩ |
      ⟨hu1, _⟩ <;>
    rcases abs_cases (centeredLoadVec G w t ω v - centeredLoadVec G w t ω o) with ⟨hv1, _⟩ |
      ⟨hv1, _⟩ <;> linarith
  linarith

/-! #### Finite-Prefix Factoring, Measurability, Integrability, and One-Step Expectation -/

private noncomputable def loadVecFin (G : SimpleGraph V) (w : ℕ → ℝ) :
    (t : ℕ) → (Fin t → G.edgeSet) → (V → ℝ)
  | 0, _ => 0
  | t + 1, η =>
    averagingMatrix (η (Fin.last t)).1 *ᵥ loadVecFin G w t (fun s ↦ η s.castSucc) +
      w t • edgeMidVec (η (Fin.last t)).1

private lemma loadVec_eq_loadVecFin (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ)
    (ω : ℕ → G.edgeSet) : loadVec G w t ω = loadVecFin G w t (fun s : Fin t ↦ ω s.val) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [loadVec_succ, loadVecFin, ih]
    simp only [Fin.val_last, Fin.val_castSucc]

private noncomputable def centeredLoadVecFin (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ)
    (η : Fin t → G.edgeSet) (i : V) : ℝ :=
  loadVecFin G w t η i - (∑ s ∈ Finset.range t, w s) / (Fintype.card V : ℝ)

private lemma centeredLoadVec_eq_centeredLoadVecFin (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ)
    (ω : ℕ → G.edgeSet) :
    centeredLoadVec G w t ω = centeredLoadVecFin G w t (fun s : Fin t ↦ ω s.val) := by
  ext i
  rw [centeredLoadVec_apply, centeredLoadVecFin, loadVec_eq_loadVecFin]

/-- `loadVec G w t` is measurable on `ℕ → G.edgeSet`. -/
theorem measurable_loadVec (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ) :
    Measurable (loadVec G w t) := by
  have hfac : loadVec G w t =
      (loadVecFin G w t) ∘ (fun ω : ℕ → G.edgeSet ↦ fun s : Fin t ↦ ω s.val) :=
    funext (loadVec_eq_loadVecFin G w t)
  rw [hfac]
  exact (measurable_of_finite _).comp (measurable_prefixProj G t)

/-- `centeredLoadVec G w t` is measurable on `ℕ → G.edgeSet`. -/
theorem measurable_centeredLoadVec (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ) :
    Measurable (centeredLoadVec G w t) := by
  have hfac : centeredLoadVec G w t =
      (centeredLoadVecFin G w t) ∘ (fun ω : ℕ → G.edgeSet ↦ fun s : Fin t ↦ ω s.val) :=
    funext (centeredLoadVec_eq_centeredLoadVecFin G w t)
  rw [hfac]
  exact (measurable_of_finite _).comp (measurable_prefixProj G t)

/-- Every coordinate `ω ↦ centeredLoadVec G w t ω v` is measurable. -/
theorem measurable_centeredLoadVec_apply (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ) (v : V) :
    Measurable (fun ω ↦ centeredLoadVec G w t ω v) :=
  (measurable_pi_apply v).comp (measurable_centeredLoadVec G w t)

/-- `gap G w t` is measurable on `ℕ → G.edgeSet`. -/
theorem measurable_gap [Nonempty V] (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ) :
    Measurable (gap G w t) := by
  let gapFin : (Fin t → G.edgeSet) → ℝ := fun η ↦
    Finset.univ.sup' Finset.univ_nonempty (centeredLoadVecFin G w t η) -
      Finset.univ.inf' Finset.univ_nonempty (centeredLoadVecFin G w t η)
  have hfac : gap G w t =
      gapFin ∘ (fun ω : ℕ → G.edgeSet ↦ fun s : Fin t ↦ ω s.val) := by
    ext ω
    simp only [Function.comp_apply, gapFin, gap_def]
    rw [centeredLoadVec_eq_centeredLoadVecFin]
  rw [hfac]
  exact (measurable_of_finite _).comp (measurable_prefixProj G t)

/-- Any real-valued function of `centeredLoadVec G w t` is integrable under `processMeasure G`. -/
theorem integrable_comp_centeredLoadVec {G : SimpleGraph V} (hconn : G.Connected)
    (h2 : 2 ≤ Fintype.card V) (w : ℕ → ℝ) (t : ℕ) (f : (V → ℝ) → ℝ) :
    Integrable (fun ω ↦ f (centeredLoadVec G w t ω)) (processMeasure G) := by
  classical
  have hProb : IsProbabilityMeasure (processMeasure G) :=
    isProbabilityMeasure_processMeasure hconn h2
  have hne : Nonempty G.edgeSet := edgeSet_nonempty_of_connected hconn h2
  let instFin : Fintype (Fin t → G.edgeSet) := Fintype.ofFinite (Fin t → G.edgeSet)
  let g : (Fin t → G.edgeSet) → ℝ := fun η ↦ f (centeredLoadVecFin G w t η)
  have hfac : (fun ω ↦ f (centeredLoadVec G w t ω)) =
      g ∘ (fun ω : ℕ → G.edgeSet ↦ fun s : Fin t ↦ ω s.val) := by
    ext ω
    simp [g, centeredLoadVec_eq_centeredLoadVecFin]
  have hmeas : AEStronglyMeasurable (fun ω ↦ f (centeredLoadVec G w t ω)) (processMeasure G) := by
    rw [hfac]
    exact ((measurable_of_finite g).comp (measurable_prefixProj G t)).aestronglyMeasurable
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun η ↦ ‖g η‖)
  refine Integrable.of_bound hmeas C (ae_of_all _ fun ω ↦ ?_)
  change ‖f (centeredLoadVec G w t ω)‖ ≤ C
  rw [centeredLoadVec_eq_centeredLoadVecFin]
  exact Finset.le_sup' (fun η ↦ ‖g η‖) (Finset.mem_univ _)

/-- `gap G w t` is integrable under `processMeasure G`. -/
theorem integrable_gap [Nonempty V] {G : SimpleGraph V} (hconn : G.Connected)
    (h2 : 2 ≤ Fintype.card V) (w : ℕ → ℝ) (t : ℕ) :
    Integrable (gap G w t) (processMeasure G) := by
  have hfun : gap G w t = fun ω ↦
      Finset.univ.sup' Finset.univ_nonempty (centeredLoadVec G w t ω) -
        Finset.univ.inf' Finset.univ_nonempty (centeredLoadVec G w t ω) :=
    funext (gap_def G w t)
  rw [hfun]
  exact integrable_comp_centeredLoadVec hconn h2 w t (fun x ↦
    Finset.univ.sup' Finset.univ_nonempty x - Finset.univ.inf' Finset.univ_nonempty x)

/-- `ω ↦ Real.exp (θ ⬝ᵥ centeredLoadVec G w t ω)` is integrable under `processMeasure G`. -/
theorem integrable_exp_dotProduct_centeredLoadVec {G : SimpleGraph V} (hconn : G.Connected)
    (h2 : 2 ≤ Fintype.card V) (w : ℕ → ℝ) (t : ℕ) (θ : V → ℝ) :
    Integrable (fun ω ↦ Real.exp (θ ⬝ᵥ centeredLoadVec G w t ω)) (processMeasure G) :=
  integrable_comp_centeredLoadVec hconn h2 w t (fun x ↦ Real.exp (θ ⬝ᵥ x))

/-- **One-step conditional expectation identity** for `centeredLoadVec`: integrating any function
`f` of `centeredLoadVec G w (t + 1)` averages over the uniform choice of `e_t ∈ G.edgeSet` and
integrates over the past history `t`. -/
theorem integral_step_centeredLoadVec {G : SimpleGraph V} [Fintype G.edgeSet]
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) (w : ℕ → ℝ) (t : ℕ) (f : (V → ℝ) → ℝ) :
    ∫ ω, f (centeredLoadVec G w (t + 1) ω) ∂processMeasure G =
      (Fintype.card G.edgeSet : ℝ)⁻¹ * ∑ e : G.edgeSet,
        ∫ ω, f (averagingMatrix e.1 *ᵥ centeredLoadVec G w t ω + w t • edgeCenteredVec e.1)
          ∂processMeasure G := by
  have hProbEdge : IsProbabilityMeasure (uniformEdgeMeasure G) :=
    isProbabilityMeasure_uniformEdgeMeasure hconn h2
  have hProbProc : IsProbabilityMeasure (processMeasure G) :=
    isProbabilityMeasure_processMeasure hconn h2
  let eIdx : Fin t → ℕ := Fin.val
  let gIdx : Unit → ℕ := fun _ ↦ t
  have hgInj : Function.Injective gIdx := fun a b _ ↦ Subsingleton.elim a b
  have hdisj : Disjoint (Set.range eIdx) (Set.range gIdx) := by
    rw [Set.disjoint_left]
    rintro k ⟨s, rfl⟩ ⟨_, h⟩
    exact (Nat.ne_of_lt s.isLt) h.symm
  let Φ : (Fin t → G.edgeSet) × (Unit → G.edgeSet) → ℝ := fun p ↦
    f (averagingMatrix (p.2 ()).1 *ᵥ centeredLoadVecFin G w t p.1 +
      w t • edgeCenteredVec (p.2 ()).1)
  have hΦ_eq : ∀ ω : ℕ → G.edgeSet,
      f (centeredLoadVec G w (t + 1) ω) =
        Φ (fun s ↦ ω (eIdx s), fun b ↦ ω (gIdx b)) := fun ω ↦ by
    simp only [Φ, centeredLoadVec_succ, centeredLoadVec_eq_centeredLoadVecFin, eIdx, gIdx]
  let π : (ℕ → G.edgeSet) → (Fin t → G.edgeSet) × (Unit → G.edgeSet) :=
    fun ω ↦ (fun s ↦ ω (eIdx s), fun b ↦ ω (gIdx b))
  have hπ_meas : Measurable π :=
    (Measurable.of_eval fun s ↦ measurable_pi_apply _).prodMk
      (Measurable.of_eval fun b ↦ measurable_pi_apply _)
  have hΦ_meas : Measurable Φ := measurable_of_finite Φ
  have hlaw : (processMeasure G).map π =
      ((processMeasure G).map (fun ω s ↦ ω (eIdx s))).prod
        (Measure.infinitePi (fun _ : Unit ↦ uniformEdgeMeasure G)) := by
    simpa only [processMeasure_def, π] using
      TauCeti.Probability.infinitePi_map_pair_comp
        (fun _ : ℕ ↦ uniformEdgeMeasure G) hgInj hdisj
  have hIntProd : Integrable Φ
      (((processMeasure G).map (fun ω s ↦ ω (eIdx s))).prod
        (Measure.infinitePi (fun _ : Unit ↦ uniformEdgeMeasure G))) := by
    rw [← hlaw]
    have hmapProb : IsProbabilityMeasure ((processMeasure G).map π) :=
      ⟨by rw [Measure.map_apply hπ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hfinProd : Finite ((Fin t → G.edgeSet) × (Unit → G.edgeSet)) := inferInstance
    let instFinProd : Fintype ((Fin t → G.edgeSet) × (Unit → G.edgeSet)) :=
      Fintype.ofFinite ((Fin t → G.edgeSet) × (Unit → G.edgeSet))
    have hne : Nonempty ((Fin t → G.edgeSet) × (Unit → G.edgeSet)) :=
      ⟨(fun _ ↦ (edgeSet_nonempty_of_connected hconn h2).some,
        fun _ ↦ (edgeSet_nonempty_of_connected hconn h2).some)⟩
    let C : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p ↦ ‖Φ p‖)
    exact Integrable.of_bound hΦ_meas.aestronglyMeasurable C
      (ae_of_all _ fun p ↦ Finset.le_sup' (fun q ↦ ‖Φ q‖) (Finset.mem_univ p))
  have hstep1 : ∫ ω, f (centeredLoadVec G w (t + 1) ω) ∂processMeasure G =
      ∫ p, Φ p ∂((processMeasure G).map π) := by
    simp_rw [hΦ_eq]
    exact (integral_map hπ_meas.aemeasurable hΦ_meas.aestronglyMeasurable).symm
  rw [hstep1, hlaw, integral_prod_symm _ hIntProd]
  have hinner : ∀ ξ : Unit → G.edgeSet,
      (∫ η, Φ (η, ξ) ∂((processMeasure G).map (fun ω s ↦ ω (eIdx s)))) =
        ∫ ω, f (averagingMatrix (ξ ()).1 *ᵥ centeredLoadVec G w t ω +
          w t • edgeCenteredVec (ξ ()).1) ∂processMeasure G := fun ξ ↦ by
    have hmeasη : Measurable (fun η : Fin t → G.edgeSet ↦ Φ (η, ξ)) :=
      measurable_of_finite _
    rw [integral_map (measurable_prefixProj G t).aemeasurable hmeasη.aestronglyMeasurable]
    simp only [Φ, centeredLoadVec_eq_centeredLoadVecFin]
  simp_rw [hinner]
  let F : G.edgeSet → ℝ := fun e ↦
    ∫ ω, f (averagingMatrix e.1 *ᵥ centeredLoadVec G w t ω + w t • edgeCenteredVec e.1)
      ∂processMeasure G
  have hmeasEval : Measurable (fun ξ : Unit → G.edgeSet ↦ ξ ()) := measurable_pi_apply ()
  have hmeasF : Measurable F := measurable_of_finite F
  have houter : (∫ ξ : Unit → G.edgeSet, F (ξ ())
      ∂Measure.infinitePi (fun _ : Unit ↦ uniformEdgeMeasure G)) =
      ∫ e : G.edgeSet, F e ∂uniformEdgeMeasure G := by
    rw [← integral_map hmeasEval.aemeasurable hmeasF.aestronglyMeasurable,
      Measure.infinitePi_map_eval]
  rw [houter, uniformEdgeMeasure_def, TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul]

/-- Moment generating function `M_t(θ) = E[exp ⟨θ, X(t)⟩]`. -/
noncomputable def mgf (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ) (θ : V → ℝ) : ℝ :=
  ∫ ω, Real.exp (θ ⬝ᵥ centeredLoadVec G w t ω) ∂processMeasure G

theorem mgf_def (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ) (θ : V → ℝ) :
    mgf G w t θ = ∫ ω, Real.exp (θ ⬝ᵥ centeredLoadVec G w t ω) ∂processMeasure G := by rfl

/-- `mgf G w t θ` is always nonnegative. -/
theorem mgf_nonneg (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ) (θ : V → ℝ) :
    0 ≤ mgf G w t θ :=
  integral_nonneg fun _ ↦ (Real.exp_pos _).le

/-- Adding a constant vector does not change `mgf G w t θ`, since `X(t)` has sum zero. -/
theorem mgf_add_const [Nonempty V] (G : SimpleGraph V) (w : ℕ → ℝ) (t : ℕ)
    (θ : V → ℝ) (c : ℝ) : mgf G w t (fun i ↦ θ i + c) = mgf G w t θ := by
  rw [mgf_def, mgf_def]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  have hdot : (fun i ↦ θ i + c) ⬝ᵥ centeredLoadVec G w t ω = θ ⬝ᵥ centeredLoadVec G w t ω := by
    simp only [dotProduct, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_centeredLoadVec, mul_zero, add_zero]
  dsimp only
  rw [hdot]

/-- At `t = 0`, `M_0(θ) = 1`. -/
@[simp, grind =]
theorem mgf_zero {G : SimpleGraph V} (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V)
    (w : ℕ → ℝ) (θ : V → ℝ) : mgf G w 0 θ = 1 := by
  have hProb : IsProbabilityMeasure (processMeasure G) :=
    isProbabilityMeasure_processMeasure hconn h2
  simp [mgf_def]

/-- **One-step MGF recursion**:
`M_{t+1}(θ) = |E|⁻¹ ∑_{e ∈ E} exp(w_t * ⟨θ, c_e⟩) * M_t(A_e θ)`. -/
theorem mgf_succ {G : SimpleGraph V} [Fintype G.edgeSet] (hconn : G.Connected)
    (h2 : 2 ≤ Fintype.card V) (w : ℕ → ℝ) (t : ℕ) (θ : V → ℝ) :
    mgf G w (t + 1) θ =
      (Fintype.card G.edgeSet : ℝ)⁻¹ * ∑ e : G.edgeSet,
        Real.exp (w t * (θ ⬝ᵥ edgeCenteredVec e.1)) * mgf G w t (averagingMatrix e.1 *ᵥ θ) := by
  rw [mgf_def, integral_step_centeredLoadVec hconn h2 w t (fun x ↦ Real.exp (θ ⬝ᵥ x))]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hexp : ∀ ω : ℕ → G.edgeSet,
      Real.exp (θ ⬝ᵥ (averagingMatrix e.1 *ᵥ centeredLoadVec G w t ω +
        w t • edgeCenteredVec e.1)) =
        Real.exp (w t * (θ ⬝ᵥ edgeCenteredVec e.1)) *
          Real.exp ((averagingMatrix e.1 *ᵥ θ) ⬝ᵥ centeredLoadVec G w t ω) := fun ω ↦ by
    have hsym : (averagingMatrix e.1)ᵀ = averagingMatrix e.1 := by
      have hH := isHermitian_averagingMatrix e.1
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hH
    have h1 : θ ⬝ᵥ (averagingMatrix e.1 *ᵥ centeredLoadVec G w t ω) =
        (averagingMatrix e.1 *ᵥ θ) ⬝ᵥ centeredLoadVec G w t ω := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym]
    rw [dotProduct_add, h1, dotProduct_smul, smul_eq_mul, add_comm, Real.exp_add]
  simp_rw [hexp, integral_const_mul, ← mgf_def]

end LoadProcess

end ProcessAndMGF

end Papers.arxiv_2607_00966

end
