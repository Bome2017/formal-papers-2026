module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinghua Deng, Jianfeng Hou, "Fixed-density
   profiles for the semi-induced 4-vertex star", arXiv:2606.23351,
   https://arxiv.org/abs/2606.23351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FlagAlgebra.SemiInducibility
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shared Definitions for Fixed-Density Profiles of the Semi-Induced 4-Vertex Star

Core definitions, profile functionals, switching constants, chosen extremal graph predicates, and
staircase pattern functionals for `arXiv:2606.23351` (*Fixed-density profiles for the semi-induced
4-vertex star* by Jinghua Deng and Jianfeng Hou).

## Main declarations

* `Papers.arxiv_2606_23351.s21Star`, `s21Count`, `s21Density`, `upperProfile`, `lowerProfile`:
  the 4-vertex red-blue star $S_{2,1}$, its copy count $N(S_{2,1}, G)$, normalized density
  $p(S_{2,1}, G)$, and fixed-density profiles $I(S_{2,1}, \beta)$ and $i(S_{2,1}, \beta)$.
* `Papers.arxiv_2606_23351.phiNat`, `phiInt`, `mInt`, `degreeSqSum`, `sigmaNorm`:
  discrete degree cubic $\Phi_n(k) = k(k-1)(n-1-k)$, first difference
  $M_n(k) = \Phi_n(k+1) - \Phi_n(k) = -3k^2 + (2n-3)k$, squared-degree sum $\|G\|_2$, and
  normalized second moment $\sigma(G)$.
* `Papers.arxiv_2606_23351.IsChosenUpperExtremal`, `IsChosenLowerExtremal`,
  `exists_isChosenUpperExtremal`, `exists_isChosenLowerExtremal`: chosen upper- and lower-extremal
  graphs with $\|G\|_2$ tie-breaking.
* `Papers.arxiv_2606_23351.psi`, `secantA`, `quasiCliqueProfile`, `quasiStarProfile`, `splitObj`,
  `splitFeasibleSet`, `splitProfile`: analytic profile building blocks $\psi(t)$, $A(a, b)$,
  $c(\beta)$, $\mathrm{cc}(\beta)$, and $s(\beta)$.
* `Papers.arxiv_2606_23351.switchingPoly`, `existsUnique_switchingPoly_root`, `tStar`, `betaStar`:
  the switching quintic $Q(t) = 6t^5 - 384t^4 + 338t^3 - 89t^2 - 4t + 2$, its unique root
  $t_* \in (0, 1/3)$, and transition density $\beta_* = t_*^2$.
* `Papers.arxiv_2606_23351.jBeta`, `hBeta`, `cBeta`, `mBeta`, `sigmaStar`: lower-profile parameter
  interval $J_\beta$, class parameter $h_\beta(z)$, three-class objective $C_\beta(z)$, minimum
  profile $M(\beta)$, and Cauchy threshold $\sigma_*(\beta)$.
* `Papers.arxiv_2606_23351.IsWeakStaircase`, `IsStrictStaircase`, `staircaseBeta`, `staircaseF`:
  weak and strict closed staircase patterns and their asymptotic density functionals $\beta_r$ and
  $F_r$.

## Source correspondence

* `main.tex`:
  * Section 1 (`\label{introduction}`, `\eqref{EQ:number-S2,1-degree}`,
    `\eqref{eq:switching-equation}`, `\eqref{eq:Jbeta-hbeta}`, `\eqref{eq:Cbeta}`):
    `s21Star`, `s21Count`, `s21Density`, `upperProfile`, `lowerProfile`, `splitProfile`,
    `switchingPoly`, `tStar`, `betaStar`, `jBeta`, `hBeta`, `cBeta`, `mBeta`.
  * Section 2 (`\label{sec:prep}`, `\eqref{eq:Mndef}`, `\eqref{EQ:number-S2,1-Phi-degree}`):
    `quasiCliqueProfile`, `quasiStarProfile`, `phiNat`, `phiInt`, `mInt`, `degreeSqSum`.
  * Section 3: `IsChosenUpperExtremal`, `exists_isChosenUpperExtremal`.
  * Section 4 (`\label{sec:lower}`, `\eqref{eq:sigma-star}`): `IsChosenLowerExtremal`,
    `exists_isChosenLowerExtremal`, `sigmaNorm`, `sigmaStar`, `psi`, `secantA`, `IsWeakStaircase`,
    `IsStrictStaircase`, `staircaseBeta`, `staircaseF`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23351

/-! ### 1. Red-Blue 4-Vertex Star $S_{2,1}$ and Fixed-Density Profiles -/

/-- The 4-vertex red-blue star $S_{2,1}$ with one distinguished center, two red leaves, and one
blue leaf (`SimpleGraph.semiInducedStar21`). -/
abbrev s21Star : SimpleGraph.RedBlueGraph (Unit ⊕ Fin 2 ⊕ Fin 1) :=
  SimpleGraph.semiInducedStar21

/-- Number of injective semi-induced labeled copies $N(S_{2,1}, G)$ of $S_{2,1}$ in a finite simple
graph $G$. -/
noncomputable def s21Count {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  SimpleGraph.semiInducedCount s21Star G

theorem s21Count_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    s21Count G = SimpleGraph.semiInducedCount s21Star G := by rfl

@[simp, grind =]
theorem s21Count_eq_semiInducedCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    s21Count G = SimpleGraph.semiInducedCount SimpleGraph.semiInducedStar21 G := by rfl

/-- Normalized semi-induced $S_{2,1}$-density $p(S_{2,1}, G) = N(S_{2,1}, G) / |V|^4$. -/
noncomputable def s21Density {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  SimpleGraph.semiInducedDensity s21Star G

theorem s21Density_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    s21Density G = SimpleGraph.semiInducedDensity s21Star G := by rfl

@[simp, grind =]
theorem s21Density_eq_div {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    s21Density G = (s21Count G : ℝ) / ((Fintype.card V : ℝ) ^ 4) := by
  have hcard : Fintype.card (Unit ⊕ Fin 2 ⊕ Fin 1) = 4 := by decide
  rw [s21Density, SimpleGraph.semiInducedDensity_def, hcard, ← s21Count_def]

/-- Upper fixed-density semi-inducibility profile $I(S_{2,1}, \beta)$. -/
noncomputable def upperProfile (β : ℝ) : ℝ :=
  SimpleGraph.upperSemiInducibility s21Star β

theorem upperProfile_def (β : ℝ) :
    upperProfile β = SimpleGraph.upperSemiInducibility s21Star β := by rfl

/-- Lower fixed-density semi-inducibility profile $i(S_{2,1}, \beta)$. -/
noncomputable def lowerProfile (β : ℝ) : ℝ :=
  SimpleGraph.lowerSemiInducibility s21Star β

theorem lowerProfile_def (β : ℝ) :
    lowerProfile β = SimpleGraph.lowerSemiInducibility s21Star β := by rfl

/-! ### 2. Discrete Degree Polynomials $\Phi_n$, $M_n$, and Squared-Degree Sums -/

/-- Discrete degree cubic $\Phi_n(k) = k(k - 1)(n - 1 - k)$ on natural numbers. -/
def phiNat (n k : ℕ) : ℕ :=
  k * (k - 1) * (n - 1 - k)

theorem phiNat_def (n k : ℕ) : phiNat n k = k * (k - 1) * (n - 1 - k) := by rfl

@[simp, grind =]
theorem phiNat_apply (n k : ℕ) : phiNat n k = k * (k - 1) * (n - 1 - k) := by rfl

/-- Discrete degree cubic $\Phi_n(k) = k(k - 1)(n - 1 - k)$ over $\mathbb{Z}$. -/
def phiInt (n k : ℤ) : ℤ :=
  k * (k - 1) * (n - 1 - k)

theorem phiInt_def (n k : ℤ) : phiInt n k = k * (k - 1) * (n - 1 - k) := by rfl

@[simp, grind =]
theorem phiInt_apply (n k : ℤ) : phiInt n k = k * (k - 1) * (n - 1 - k) := by rfl

/-- First forward difference $M_n(k) = -3k^2 + (2n - 3)k$ of $\Phi_n$ over $\mathbb{Z}$. -/
def mInt (n k : ℤ) : ℤ :=
  -3 * k ^ 2 + (2 * n - 3) * k

theorem mInt_def (n k : ℤ) : mInt n k = -3 * k ^ 2 + (2 * n - 3) * k := by rfl

@[simp, grind =]
theorem mInt_apply (n k : ℤ) : mInt n k = -3 * k ^ 2 + (2 * n - 3) * k := by rfl

/-- Forward difference identity $\Phi_n(k + 1) - \Phi_n(k) = M_n(k)$ (`\eqref{eq:Mndef}`). -/
theorem phiInt_add_one_sub (n k : ℤ) : phiInt n (k + 1) - phiInt n k = mInt n k := by
  simp only [phiInt_apply, mInt_apply]
  ring

/-- Exact vertex-degree sum formula $N(S_{2,1}, G) = \sum_{v \in V} \Phi_{|V|}(d(v))$
(`\eqref{EQ:number-S2,1-degree}`, `\eqref{EQ:number-S2,1-Phi-degree}`). -/
theorem s21Count_eq_sum_phiNat {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    s21Count G = ∑ v : V, phiNat (Fintype.card V) (G.degree v) := by
  rw [s21Count_eq_semiInducedCount, SimpleGraph.semiInducedCount_star21_eq_sum]
  rfl

/-- Integer-cast vertex-degree sum formula $N(S_{2,1}, G) = \sum_{v \in V} \Phi_{|V|}(d(v))$ over
$\mathbb{Z}$. -/
theorem s21Count_eq_sum_phiInt {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (s21Count G : ℤ) = ∑ v : V, phiInt (Fintype.card V : ℤ) (G.degree v : ℤ) := by
  rw [s21Count_eq_semiInducedCount, SimpleGraph.semiInducedCount_star21_eq_sum_int]
  rfl

/-- Sum of squared vertex degrees $\|G\|_2 = \sum_{v \in V} d(v)^2$. -/
def degreeSqSum {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  ∑ v : V, G.degree v ^ 2

theorem degreeSqSum_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    degreeSqSum G = ∑ v : V, G.degree v ^ 2 := by rfl

@[simp, grind =]
theorem degreeSqSum_apply {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    degreeSqSum G = ∑ v : V, G.degree v ^ 2 := by rfl

/-- Normalized degree-square sum $\sigma(G) = \frac{1}{n} \sum_{v \in V} (d(v) / n)^2$. -/
noncomputable def sigmaNorm {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  (1 / (Fintype.card V : ℝ)) * ∑ v : V, ((G.degree v : ℝ) / (Fintype.card V : ℝ)) ^ 2

theorem sigmaNorm_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    sigmaNorm G =
      (1 / (Fintype.card V : ℝ)) * ∑ v : V, ((G.degree v : ℝ) / (Fintype.card V : ℝ)) ^ 2 := by
  rfl

@[simp, grind =]
theorem sigmaNorm_apply {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    sigmaNorm G =
      (1 / (Fintype.card V : ℝ)) * ∑ v : V, ((G.degree v : ℝ) / (Fintype.card V : ℝ)) ^ 2 := by
  rfl

/-! ### 3. Chosen Upper-Extremal and Lower-Extremal Graphs -/

private lemma edgeFinset_card_congr_inst {V : Type*} (G : SimpleGraph V)
    (i₁ i₂ : Fintype G.edgeSet) :
    (@SimpleGraph.edgeFinset V G i₁).card = (@SimpleGraph.edgeFinset V G i₂).card := by
  obtain rfl : i₁ = i₂ := Subsingleton.elim i₁ i₂
  rfl

private lemma s21Count_congr_inst {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i₁ i₂ : DecidableRel G.Adj) :
    @s21Count V _ G i₁ = @s21Count V _ G i₂ := by
  obtain rfl : i₁ = i₂ := Subsingleton.elim i₁ i₂
  rfl

private lemma degreeSqSum_congr_inst {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i₁ i₂ : DecidableRel G.Adj) :
    @degreeSqSum V _ G i₁ = @degreeSqSum V _ G i₂ := by
  obtain rfl : i₁ = i₂ := Subsingleton.elim i₁ i₂
  rfl

/-- A finite graph $G$ is a *chosen upper-extremal graph* if among all graphs on $V$ with the same
number of edges, $G$ maximizes $N(S_{2,1}, G)$, and among those maximizers, $G$ maximizes
$\|G\|_2 = \sum_v d(v)^2$. -/
def IsChosenUpperExtremal {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  (∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
    G'.edgeFinset.card = G.edgeFinset.card → s21Count G' ≤ s21Count G) ∧
  (∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
    G'.edgeFinset.card = G.edgeFinset.card → s21Count G' = s21Count G →
      degreeSqSum G' ≤ degreeSqSum G)

@[simp, grind =]
theorem isChosenUpperExtremal_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsChosenUpperExtremal G ↔
      (∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
        G'.edgeFinset.card = G.edgeFinset.card → s21Count G' ≤ s21Count G) ∧
      (∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
        G'.edgeFinset.card = G.edgeFinset.card → s21Count G' = s21Count G →
          degreeSqSum G' ≤ degreeSqSum G) := Iff.rfl

/-- Every finite graph $G_0$ can be replaced by a chosen upper-extremal graph $G^*$ on the same
vertex set with the same edge count and $N(S_{2,1}, G_0) \le N(S_{2,1}, G^*)$. -/
theorem exists_isChosenUpperExtremal {V : Type*} [Fintype V]
    (G₀ : SimpleGraph V) [i₀ : DecidableRel G₀.Adj] :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.edgeFinset.card = G₀.edgeFinset.card ∧
      s21Count G₀ ≤ s21Count G ∧
      IsChosenUpperExtremal G := by
  let m₀ : ℕ := G₀.edgeFinset.card
  classical
  let S₁ : Finset (SimpleGraph V) := Finset.univ.filter fun H ↦ H.edgeFinset.card = m₀
  have hG₀_S₁ : G₀ ∈ S₁ := by
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, m₀]
    exact edgeFinset_card_congr_inst G₀ _ _
  obtain ⟨G₁, hG₁_S₁, hG₁_max⟩ := Finset.exists_max_image S₁ (fun H ↦ s21Count H) ⟨G₀, hG₀_S₁⟩
  let S₂ : Finset (SimpleGraph V) := S₁.filter fun H ↦ s21Count H = s21Count G₁
  have hG₁_S₂ : G₁ ∈ S₂ := Finset.mem_filter.mpr ⟨hG₁_S₁, rfl⟩
  obtain ⟨G, hG_S₂, hG_max⟩ := Finset.exists_max_image S₂ (fun H ↦ degreeSqSum H) ⟨G₁, hG₁_S₂⟩
  have hG_S₁ : G ∈ S₁ := (Finset.mem_filter.mp hG_S₂).1
  have hG_cnt : s21Count G = s21Count G₁ := (Finset.mem_filter.mp hG_S₂).2
  have hG_edges : G.edgeFinset.card = m₀ := (Finset.mem_filter.mp hG_S₁).2
  refine ⟨G, inferInstance, hG_edges, ?_, ⟨?_, ?_⟩⟩
  · rw [s21Count_congr_inst G₀ i₀ _, hG_cnt]
    exact hG₁_max G₀ hG₀_S₁
  · intro G' i' hcard
    have hG'_S₁ : G' ∈ S₁ := by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [edgeFinset_card_congr_inst G' _ _, hcard, hG_edges]
    rw [s21Count_congr_inst G' i' _, hG_cnt]
    exact hG₁_max G' hG'_S₁
  · intro G' i' hcard hcnt
    have hG'_S₂ : G' ∈ S₂ := by
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [edgeFinset_card_congr_inst G' _ _, hcard, hG_edges]
      · rw [s21Count_congr_inst G' _ i', hcnt, hG_cnt]
    rw [degreeSqSum_congr_inst G' i' _]
    exact hG_max G' hG'_S₂

/-- A finite graph $G$ is a *chosen lower-extremal graph* if among all graphs on $V$ with the same
number of edges, $G$ minimizes $N(S_{2,1}, G)$, and among those minimizers, $G$ maximizes
$\|G\|_2 = \sum_v d(v)^2$. -/
def IsChosenLowerExtremal {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  (∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
    G'.edgeFinset.card = G.edgeFinset.card → s21Count G ≤ s21Count G') ∧
  (∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
    G'.edgeFinset.card = G.edgeFinset.card → s21Count G' = s21Count G →
      degreeSqSum G' ≤ degreeSqSum G)

@[simp, grind =]
theorem isChosenLowerExtremal_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsChosenLowerExtremal G ↔
      (∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
        G'.edgeFinset.card = G.edgeFinset.card → s21Count G ≤ s21Count G') ∧
      (∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
        G'.edgeFinset.card = G.edgeFinset.card → s21Count G' = s21Count G →
          degreeSqSum G' ≤ degreeSqSum G) := Iff.rfl

/-- Every finite graph $G_0$ can be replaced by a chosen lower-extremal graph $G^*$ on the same
vertex set with the same edge count and $N(S_{2,1}, G^*) \le N(S_{2,1}, G_0)$. -/
theorem exists_isChosenLowerExtremal {V : Type*} [Fintype V]
    (G₀ : SimpleGraph V) [i₀ : DecidableRel G₀.Adj] :
    ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.edgeFinset.card = G₀.edgeFinset.card ∧
      s21Count G ≤ s21Count G₀ ∧
      IsChosenLowerExtremal G := by
  let m₀ : ℕ := G₀.edgeFinset.card
  classical
  let S₁ : Finset (SimpleGraph V) := Finset.univ.filter fun H ↦ H.edgeFinset.card = m₀
  have hG₀_S₁ : G₀ ∈ S₁ := by
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, m₀]
    exact edgeFinset_card_congr_inst G₀ _ _
  obtain ⟨G₁, hG₁_S₁, hG₁_min⟩ := Finset.exists_min_image S₁ (fun H ↦ s21Count H) ⟨G₀, hG₀_S₁⟩
  let S₂ : Finset (SimpleGraph V) := S₁.filter fun H ↦ s21Count H = s21Count G₁
  have hG₁_S₂ : G₁ ∈ S₂ := Finset.mem_filter.mpr ⟨hG₁_S₁, rfl⟩
  obtain ⟨G, hG_S₂, hG_max⟩ := Finset.exists_max_image S₂ (fun H ↦ degreeSqSum H) ⟨G₁, hG₁_S₂⟩
  have hG_S₁ : G ∈ S₁ := (Finset.mem_filter.mp hG_S₂).1
  have hG_cnt : s21Count G = s21Count G₁ := (Finset.mem_filter.mp hG_S₂).2
  have hG_edges : G.edgeFinset.card = m₀ := (Finset.mem_filter.mp hG_S₁).2
  refine ⟨G, inferInstance, hG_edges, ?_, ⟨?_, ?_⟩⟩
  · rw [s21Count_congr_inst G₀ i₀ _, hG_cnt]
    exact hG₁_min G₀ hG₀_S₁
  · intro G' i' hcard
    have hG'_S₁ : G' ∈ S₁ := by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [edgeFinset_card_congr_inst G' _ _, hcard, hG_edges]
    rw [s21Count_congr_inst G' i' _, hG_cnt]
    exact hG₁_min G' hG'_S₁
  · intro G' i' hcard hcnt
    have hG'_S₂ : G' ∈ S₂ := by
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [edgeFinset_card_congr_inst G' _ _, hcard, hG_edges]
      · rw [s21Count_congr_inst G' _ i', hcnt, hG_cnt]
    rw [degreeSqSum_congr_inst G' i' _]
    exact hG_max G' hG'_S₂

/-! ### 4. Analytic Profile Functions and Switching Constant $t_*$ -/

/-- Degree-level cubic $\psi(t) = t^2(1 - t)$. -/
def psi (t : ℝ) : ℝ :=
  t ^ 2 * (1 - t)

theorem psi_def (t : ℝ) : psi t = t ^ 2 * (1 - t) := by rfl

@[simp, grind =]
theorem psi_apply (t : ℝ) : psi t = t ^ 2 * (1 - t) := by rfl

/-- Divided-difference polynomial $A(a, b) = a + b - a^2 - ab - b^2$ of $\psi$. -/
def secantA (a b : ℝ) : ℝ :=
  a + b - a ^ 2 - a * b - b ^ 2

theorem secantA_def (a b : ℝ) : secantA a b = a + b - a ^ 2 - a * b - b ^ 2 := by rfl

@[simp, grind =]
theorem secantA_apply (a b : ℝ) : secantA a b = a + b - a ^ 2 - a * b - b ^ 2 := by rfl

/-- Exact polynomial factorization $\psi(b) - \psi(a) = (b - a) A(a, b)$. -/
theorem psi_sub_psi (a b : ℝ) : psi b - psi a = (b - a) * secantA a b := by
  simp only [psi_apply, secantA_apply]
  ring

/-- Quasi-clique profile
$c(\beta) = \beta^{3/2}(1 - \sqrt{\beta}) = (\sqrt{\beta})^3(1 - \sqrt{\beta})$. -/
noncomputable def quasiCliqueProfile (β : ℝ) : ℝ :=
  (√β) ^ 3 * (1 - √β)

theorem quasiCliqueProfile_def (β : ℝ) :
    quasiCliqueProfile β = (√β) ^ 3 * (1 - √β) := by rfl

@[simp, grind =]
theorem quasiCliqueProfile_apply (β : ℝ) :
    quasiCliqueProfile β = (√β) ^ 3 * (1 - √β) := by rfl

/-- Equivalence of `quasiCliqueProfile β` with $\beta^{3/2}(1 - \sqrt{\beta})$ for $\beta \ge 0$. -/
theorem quasiCliqueProfile_eq_rpow {β : ℝ} (hβ : 0 ≤ β) :
    quasiCliqueProfile β = β ^ (3 / 2 : ℝ) * (1 - √β) := by
  rw [quasiCliqueProfile_apply, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul hβ]
  norm_num

/-- Quasi-star profile $\mathrm{cc}(\beta) = (1 - \beta)(1 - \sqrt{1 - \beta})^2$. -/
noncomputable def quasiStarProfile (β : ℝ) : ℝ :=
  (1 - β) * (1 - √(1 - β)) ^ 2

theorem quasiStarProfile_def (β : ℝ) :
    quasiStarProfile β = (1 - β) * (1 - √(1 - β)) ^ 2 := by rfl

@[simp, grind =]
theorem quasiStarProfile_apply (β : ℝ) :
    quasiStarProfile β = (1 - β) * (1 - √(1 - β)) ^ 2 := by rfl

/-- Two-variable split-graph $S_{2,1}$-density objective
$\Phi(x, y) = x y^2(1 - y) + y(x + y)^2(1 - x - y)$. -/
def splitObj (x y : ℝ) : ℝ :=
  x * y ^ 2 * (1 - y) + y * (x + y) ^ 2 * (1 - x - y)

theorem splitObj_def (x y : ℝ) :
    splitObj x y = x * y ^ 2 * (1 - y) + y * (x + y) ^ 2 * (1 - x - y) := by rfl

@[simp, grind =]
theorem splitObj_apply (x y : ℝ) :
    splitObj x y = x * y ^ 2 * (1 - y) + y * (x + y) ^ 2 * (1 - x - y) := by rfl

/-- Feasible parameter set
$\{(x, y) \in \mathbb{R}^2 : x, y \ge 0,\ x + y \le 1,\ 2xy + y^2 = \beta\}$
for split constructions at edge density $\beta$. -/
def splitFeasibleSet (β : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 ∧ 2 * p.1 * p.2 + p.2 ^ 2 = β}

theorem splitFeasibleSet_def (β : ℝ) :
    splitFeasibleSet β =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 ∧ 2 * p.1 * p.2 + p.2 ^ 2 = β} := by
  rfl

@[simp, grind =]
theorem mem_splitFeasibleSet_iff {β : ℝ} {p : ℝ × ℝ} :
    p ∈ splitFeasibleSet β ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 ∧ 2 * p.1 * p.2 + p.2 ^ 2 = β := Iff.rfl

/-- Split-graph upper profile
$s(\beta) = \sup_{(x, y) \in \mathrm{splitFeasibleSet}(\beta)} \Phi(x, y)$. -/
noncomputable def splitProfile (β : ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ splitObj p.1 p.2) '' splitFeasibleSet β)

theorem splitProfile_def (β : ℝ) :
    splitProfile β = sSup ((fun p : ℝ × ℝ ↦ splitObj p.1 p.2) '' splitFeasibleSet β) := by
  rfl

/-- Switching quintic polynomial $Q(t) = 6t^5 - 384t^4 + 338t^3 - 89t^2 - 4t + 2$
(`\eqref{eq:switching-equation}`). -/
def switchingPoly (t : ℝ) : ℝ :=
  6 * t ^ 5 - 384 * t ^ 4 + 338 * t ^ 3 - 89 * t ^ 2 - 4 * t + 2

theorem switchingPoly_def (t : ℝ) :
    switchingPoly t = 6 * t ^ 5 - 384 * t ^ 4 + 338 * t ^ 3 - 89 * t ^ 2 - 4 * t + 2 := by
  rfl

@[simp, grind =]
theorem switchingPoly_apply (t : ℝ) :
    switchingPoly t = 6 * t ^ 5 - 384 * t ^ 4 + 338 * t ^ 3 - 89 * t ^ 2 - 4 * t + 2 := by
  rfl

/-- Strict monotonicity of `switchingPoly` on $[0, 1/3]$. -/
theorem switchingPoly_strictAntiOn : StrictAntiOn switchingPoly (Set.Icc 0 (1 / 3)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 3)) ?_ ?_
  · unfold switchingPoly
    fun_prop
  · intro t ht
    rw [interior_Icc] at ht
    obtain ⟨ht0, ht1⟩ := ht
    have hd : HasDerivAt switchingPoly
        (30 * t ^ 4 - 1536 * t ^ 3 + 1014 * t ^ 2 - 178 * t - 4) t := by
      unfold switchingPoly
      have h5 : HasDerivAt (fun x : ℝ ↦ 6 * x ^ 5) (6 * (5 * t ^ 4)) t :=
        (hasDerivAt_pow 5 t).const_mul 6
      have h4 : HasDerivAt (fun x : ℝ ↦ 384 * x ^ 4) (384 * (4 * t ^ 3)) t :=
        (hasDerivAt_pow 4 t).const_mul 384
      have h3 : HasDerivAt (fun x : ℝ ↦ 338 * x ^ 3) (338 * (3 * t ^ 2)) t :=
        (hasDerivAt_pow 3 t).const_mul 338
      have h2 : HasDerivAt (fun x : ℝ ↦ 89 * x ^ 2) (89 * (2 * t ^ 1)) t :=
        (hasDerivAt_pow 2 t).const_mul 89
      have h1 : HasDerivAt (fun x : ℝ ↦ 4 * x) (4 * 1) t :=
        (hasDerivAt_id t).const_mul 4
      convert (((((h5.sub h4).add h3).sub h2).sub h1).add (hasDerivAt_const t 2)) using 1
      ring
    rw [hd.deriv]
    have h_id : 30 * t ^ 4 - 1536 * t ^ 3 + 1014 * t ^ 2 - 178 * t - 4 =
        -4 * (1 - 3 * t) ^ 4 - 226 * t * (1 - 3 * t) ^ 3 -
          804 * t ^ 2 * (1 - 3 * t) ^ 2 - 690 * t ^ 3 * (1 - 3 * t) - 582 * t ^ 4 := by
      ring
    rw [h_id]
    have hu : 0 < 1 - 3 * t := by linarith
    have hp1 : 0 < 4 * (1 - 3 * t) ^ 4 := by positivity
    have hp2 : 0 ≤ 226 * t * (1 - 3 * t) ^ 3 := by positivity
    have hp3 : 0 ≤ 804 * t ^ 2 * (1 - 3 * t) ^ 2 := by positivity
    have hp4 : 0 ≤ 690 * t ^ 3 * (1 - 3 * t) := by positivity
    have hp5 : 0 ≤ 582 * t ^ 4 := by positivity
    linarith

/-- The switching quintic $Q(t)$ has a unique root $t_* \in (0, 1/3)$
(`\eqref{eq:switching-equation}`). -/
theorem existsUnique_switchingPoly_root :
    ∃! t : ℝ, t ∈ Set.Ioo 0 (1 / 3) ∧ switchingPoly t = 0 := by
  have hcont : ContinuousOn switchingPoly (Set.Icc 0 (1 / 3)) := by
    unfold switchingPoly; fun_prop
  have h0 : switchingPoly 0 = 2 := by simp [switchingPoly_apply]
  have h1 : switchingPoly (1 / 3) = -115 / 81 := by
    simp [switchingPoly_apply]; norm_num
  have hivt : (0 : ℝ) ∈ switchingPoly '' Set.Icc 0 (1 / 3) :=
    intermediate_value_Icc' (by norm_num) hcont ⟨by linarith, by linarith⟩
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := hivt
  have ht₀_ne0 : t₀ ≠ 0 := fun h ↦ by subst h; linarith
  have ht₀_ne1 : t₀ ≠ 1 / 3 := fun h ↦ by subst h; linarith
  have ht₀_ioo : t₀ ∈ Set.Ioo 0 (1 / 3) :=
    ⟨lt_of_le_of_ne ht₀_mem.1 ht₀_ne0.symm, lt_of_le_of_ne ht₀_mem.2 ht₀_ne1⟩
  refine ⟨t₀, ⟨ht₀_ioo, ht₀_eq⟩, fun t ⟨ht_ioo, ht_eq⟩ ↦ ?_⟩
  exact switchingPoly_strictAntiOn.injOn (Set.Ioo_subset_Icc_self ht_ioo) ht₀_mem
    (ht_eq.trans ht₀_eq.symm)

/-- The unique switching root $t_* \in (0, 1/3)$ of $Q(t) = 0$. -/
noncomputable def tStar : ℝ :=
  existsUnique_switchingPoly_root.choose

/-- Membership $t_* \in (0, 1/3)$. -/
theorem tStar_mem_Ioo : tStar ∈ Set.Ioo 0 (1 / 3) :=
  existsUnique_switchingPoly_root.choose_spec.1.1

/-- Strict positivity $0 < t_*$. -/
theorem tStar_pos : 0 < tStar := tStar_mem_Ioo.1

/-- Upper bound $t_* < 1/3$. -/
theorem tStar_lt_one_third : tStar < 1 / 3 := tStar_mem_Ioo.2

/-- Defining root equation $Q(t_*) = 0$. -/
@[grind =]
theorem switchingPoly_tStar : switchingPoly tStar = 0 :=
  existsUnique_switchingPoly_root.choose_spec.1.2

/-- Uniqueness characterization of $t_*$ as a root of `switchingPoly` in $(0, 1/3)$. -/
theorem eq_tStar_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo 0 (1 / 3)) (hQ : switchingPoly t = 0) :
    t = tStar :=
  existsUnique_switchingPoly_root.choose_spec.2 t ⟨ht, hQ⟩

/-- Transition edge density $\beta_* = t_*^2 \in (0, 1/9) \subset (0, 1/4)$. -/
noncomputable def betaStar : ℝ :=
  tStar ^ 2

theorem betaStar_def : betaStar = tStar ^ 2 := by rfl

@[simp, grind =]
theorem betaStar_eq_sq : betaStar = tStar ^ 2 := by rfl

/-! ### 5. Lower Profile Functionals $J_\beta$, $h_\beta$, $C_\beta$, $M(\beta)$, $\sigma_*$ -/

/-- Admissible class-size interval $J_\beta = [1 - \sqrt{1 - \beta}, \sqrt{\beta}]$
(`\eqref{eq:Jbeta-hbeta}`; equals $\{1\}$ at $\beta = 1$). -/
noncomputable def jBeta (β : ℝ) : Set ℝ :=
  Set.Icc (1 - √(1 - β)) (√β)

theorem jBeta_def (β : ℝ) : jBeta β = Set.Icc (1 - √(1 - β)) (√β) := by rfl

@[simp, grind =]
theorem mem_jBeta_iff {β z : ℝ} :
    z ∈ jBeta β ↔ 1 - √(1 - β) ≤ z ∧ z ≤ √β := Iff.rfl

/-- Universal-clique parameter $h_\beta(z) = \frac{\beta - z^2}{2(1 - z)}$ for $z \neq 1$, with
convention $h_\beta(1) = 0$ (`\eqref{eq:Jbeta-hbeta}`). -/
noncomputable def hBeta (β z : ℝ) : ℝ :=
  if z = 1 then 0 else (β - z ^ 2) / (2 * (1 - z))

theorem hBeta_def (β z : ℝ) :
    hBeta β z = if z = 1 then 0 else (β - z ^ 2) / (2 * (1 - z)) := by rfl

@[simp, grind =]
theorem hBeta_one (β : ℝ) : hBeta β 1 = 0 := by simp [hBeta]

theorem hBeta_of_ne_one {β z : ℝ} (hz : z ≠ 1) :
    hBeta β z = (β - z ^ 2) / (2 * (1 - z)) := by simp [hBeta, hz]

/-- Three-class complement-split $S_{2,1}$-density functional
$C_\beta(z) = (z - h_\beta(z))z^2(1 - z) + (1 - z)h_\beta(z)^2(1 - h_\beta(z))$ for $z \neq 1$,
with continuous boundary value $C_\beta(1) = 0$ (`\eqref{eq:Cbeta}`). -/
noncomputable def cBeta (β z : ℝ) : ℝ :=
  if z = 1 then 0
  else (z - hBeta β z) * z ^ 2 * (1 - z) + (1 - z) * hBeta β z ^ 2 * (1 - hBeta β z)

theorem cBeta_def (β z : ℝ) :
    cBeta β z =
      if z = 1 then 0
      else (z - hBeta β z) * z ^ 2 * (1 - z) + (1 - z) * hBeta β z ^ 2 * (1 - hBeta β z) := by
  rfl

@[simp, grind =]
theorem cBeta_one (β : ℝ) : cBeta β 1 = 0 := by simp [cBeta]

theorem cBeta_of_ne_one {β z : ℝ} (hz : z ≠ 1) :
    cBeta β z =
      (z - hBeta β z) * z ^ 2 * (1 - z) + (1 - z) * hBeta β z ^ 2 * (1 - hBeta β z) := by
  simp [cBeta, hz]

/-- Lower profile value $M(\beta) = \inf_{z \in J_\beta} C_\beta(z)$. -/
noncomputable def mBeta (β : ℝ) : ℝ :=
  sInf (cBeta β '' jBeta β)

theorem mBeta_def (β : ℝ) : mBeta β = sInf (cBeta β '' jBeta β) := by rfl

/-- Cauchy-branch degree-square threshold $\sigma_*(\beta) = 2\beta - 1 + (1 - \beta)^{3/2}$
(`\eqref{eq:sigma-star}`). -/
noncomputable def sigmaStar (β : ℝ) : ℝ :=
  2 * β - 1 + (√(1 - β)) ^ 3

theorem sigmaStar_def (β : ℝ) : sigmaStar β = 2 * β - 1 + (√(1 - β)) ^ 3 := by rfl

@[simp, grind =]
theorem sigmaStar_apply (β : ℝ) : sigmaStar β = 2 * β - 1 + (√(1 - β)) ^ 3 := by rfl

/-! ### 6. Weak and Strict Closed Staircase Patterns -/

/-- A tuple $\mathbf{x} = (x_0, \dots, x_r)$ is a *weak closed staircase pattern* if
$0 = x_0 \le x_1 \le \dots \le x_r \le 1$. -/
def IsWeakStaircase (r : ℕ) (x : Fin (r + 1) → ℝ) : Prop :=
  x 0 = 0 ∧ Monotone x ∧ x (Fin.last r) ≤ 1

@[simp, grind =]
theorem isWeakStaircase_iff {r : ℕ} {x : Fin (r + 1) → ℝ} :
    IsWeakStaircase r x ↔ x 0 = 0 ∧ Monotone x ∧ x (Fin.last r) ≤ 1 := Iff.rfl

/-- A tuple $\mathbf{x} = (x_0, \dots, x_r)$ is a *strict closed staircase pattern* if
$0 = x_0 < x_1 < \dots < x_r \le 1$. -/
def IsStrictStaircase (r : ℕ) (x : Fin (r + 1) → ℝ) : Prop :=
  x 0 = 0 ∧ StrictMono x ∧ x (Fin.last r) ≤ 1

@[simp, grind =]
theorem isStrictStaircase_iff {r : ℕ} {x : Fin (r + 1) → ℝ} :
    IsStrictStaircase r x ↔ x 0 = 0 ∧ StrictMono x ∧ x (Fin.last r) ≤ 1 := Iff.rfl

/-- Every strict staircase pattern is a weak staircase pattern. -/
theorem IsStrictStaircase.isWeakStaircase {r : ℕ} {x : Fin (r + 1) → ℝ}
    (hx : IsStrictStaircase r x) : IsWeakStaircase r x :=
  ⟨hx.1, hx.2.1.monotone, hx.2.2⟩

/-- Staircase edge-density functional
$\beta_r(\mathbf{x}) = \sum_{i=1}^r (x_i - x_{i-1}) x_{r+1-i}$. -/
def staircaseBeta (r : ℕ) (x : Fin (r + 1) → ℝ) : ℝ :=
  ∑ i : Fin r, (x i.succ - x i.castSucc) * x ⟨r - i.1, by omega⟩

theorem staircaseBeta_def (r : ℕ) (x : Fin (r + 1) → ℝ) :
    staircaseBeta r x = ∑ i : Fin r, (x i.succ - x i.castSucc) * x ⟨r - i.1, by omega⟩ := by rfl

@[simp]
theorem staircaseBeta_zero (x : Fin 1 → ℝ) : staircaseBeta 0 x = 0 := by
  simp [staircaseBeta_def]

/-- Staircase $S_{2,1}$-density functional
$F_r(\mathbf{x}) = \sum_{i=1}^r (x_i - x_{i-1}) \psi(x_{r+1-i})$. -/
def staircaseF (r : ℕ) (x : Fin (r + 1) → ℝ) : ℝ :=
  ∑ i : Fin r, (x i.succ - x i.castSucc) * psi (x ⟨r - i.1, by omega⟩)

theorem staircaseF_def (r : ℕ) (x : Fin (r + 1) → ℝ) :
    staircaseF r x = ∑ i : Fin r, (x i.succ - x i.castSucc) * psi (x ⟨r - i.1, by omega⟩) := by
  rfl

@[simp]
theorem staircaseF_zero (x : Fin 1 → ℝ) : staircaseF 0 x = 0 := by
  simp [staircaseF_def]

end Papers.arxiv_2606_23351

end
