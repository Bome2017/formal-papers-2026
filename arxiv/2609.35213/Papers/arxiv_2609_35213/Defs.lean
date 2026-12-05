module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itai Benjamini, "Very sharp distance and
   range transitions for random walk bridges on Ramanujan graphs", arXiv:2609.35213,
   https://arxiv.org/abs/2609.35213. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2609.35213/README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.NormalizedAdjacency
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Setup, Ramanujan Graphs, Bridge Laws, and Observables

Foundational definitions, spectral identities, and probability-measure bridges for simple random
walk bridges on finite connected $D$-regular Ramanujan graphs, formalizing the setup of Itai
Benjamini, *Very sharp distance and range transitions for random walk bridges on Ramanujan graphs*
(`arXiv:2609.35213`) under standard Lean axioms.

## Main declarations

- **Spectral, range, and critical-window constants**:
  `rho`, `gamma`, `alpha`, `beta`, `treeReturnConst`, `bipartiteFactor`, `stationaryWeight`,
  `criticalCenter`, `trivialSpectralTerm`, together with positivity, order inequalities, and
  algebraic identities (`rho_pos`, `rho_lt_one`, `one_sub_rho_sq_eq`, `gamma_pos`, `alpha_pos`,
  `alpha_lt_beta`, `beta_lt_one`, `beta_eq_two_mul_alpha`, `treeReturnConst_pos`,
  `trivialSpectralTerm_eq_stationaryWeight_of_even`, `trivialSpectralTerm_le_stationaryWeight`,
  `exp_neg_gamma_mul_sub_criticalCenter`).
- **Ramanujan graphs and extremal / girth properties**:
  `IsRamanujan`, `IsRamanujan.isRegularOfDegree`, `IsRamanujan.connected`,
  `IsRamanujan.four_le_card`, `IsRamanujan.not_isAcyclic`, `IsRamanujan.three_le_girth`,
  `IsRamanujan.natCast_girth_eq_egirth`, `normAdjEigenvalue_rev_eq_neg_of_isBipartite`,
  `IsRamanujan.abs_normAdjEigenvalue_le_of_pos`, `isRamanujan_top_fin_four`.
- **Fixed-length walks, matrix powers, return and first-return probabilities**:
  `WalkOfLength`, `walkOfLengthEquiv`, `instFintypeWalkOfLength`, `walkCount`,
  `normWalkMatrix_pow_apply_eq`, `returnProb`, `returnProb_eq_of_isVertexTransitive`,
  `returnProb_eq_sum_normAdjEigenvalues_div`, `isFirstReturn`, `firstReturnProb`,
  `firstReturnProb_eq_of_isVertexTransitive`.
- **Random-walk bridge probability spaces and observables**:
  `nonempty_walkOfLength_self_even`, `bridgeCount`, `bridgeProb`, `bridgeExpect`,
  `uniformWalkMeasure`, `bridgeMeasure`, `bridgeProb_eq_measure_real`, `bridgeExpect_eq_integral`,
  `walkVisitedFinset`, `bridgeVisitedCard`, `bridgeNormalizedRange`, `bridgeMaxDist`, `rangeLaw`,
  `mixtureMeasure`, `IsThetaProb`, `TendstoInBridgeProb`.

## Source correspondence

Corresponds to Section 2 (`Setup and statements`, including `\label{eq:constants}` and
`\label{eq:center}`) and the spectral trace setup at the start of Section 3 (`\label{lem:approx}`)
of `R-bridges.tex`.

-/

@[expose] public section

open Filter Finset Matrix MeasureTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2609_35213

/-! ### 1. Spectral, Range, and Critical-Window Constants -/

section Constants

/-- Tree spectral radius $\rho = 2 \sqrt{D - 1} / D$ for degree $D$. -/
noncomputable def rho (D : ℕ) : ℝ := 2 * Real.sqrt ((D : ℝ) - 1) / (D : ℝ)

/-- Definitional expansion of `rho`. -/
theorem rho_def (D : ℕ) : rho D = 2 * Real.sqrt ((D : ℝ) - 1) / (D : ℝ) := rfl

/-- Exponential decay rate $\gamma = -\log \rho$ of tree return probabilities. -/
noncomputable def gamma (D : ℕ) : ℝ := -Real.log (rho D)

/-- Definitional expansion of `gamma`. -/
theorem gamma_def (D : ℕ) : gamma D = -Real.log (rho D) := rfl

/-- Normalized range constant $\alpha = (D - 2) / (2(D - 1))$ for a tree bridge. -/
noncomputable def alpha (D : ℕ) : ℝ := ((D : ℝ) - 2) / (2 * ((D : ℝ) - 1))

/-- Definitional expansion of `alpha`. -/
theorem alpha_def (D : ℕ) : alpha D = ((D : ℝ) - 2) / (2 * ((D : ℝ) - 1)) := rfl

/-- Normalized range constant $\beta = (D - 2) / (D - 1)$ for an unconditioned tree walk. -/
noncomputable def beta (D : ℕ) : ℝ := ((D : ℝ) - 2) / ((D : ℝ) - 1)

/-- Definitional expansion of `beta`. -/
theorem beta_def (D : ℕ) : beta D = ((D : ℝ) - 2) / ((D : ℝ) - 1) := rfl

/-- Prefactor $b_D = 2^{3/2} D (D - 1) / (\sqrt{\pi} (D - 2)^2)$ for tree return asymptotics. -/
noncomputable def treeReturnConst (D : ℕ) : ℝ :=
  (2 : ℝ) ^ ((3 : ℝ) / 2) * (D : ℝ) * ((D : ℝ) - 1) / (Real.sqrt Real.pi * ((D : ℝ) - 2) ^ 2)

/-- Definitional expansion of `treeReturnConst`. -/
theorem treeReturnConst_def (D : ℕ) :
    treeReturnConst D =
      (2 : ℝ) ^ ((3 : ℝ) / 2) * (D : ℝ) * ((D : ℝ) - 1) /
        (Real.sqrt Real.pi * ((D : ℝ) - 2) ^ 2) := rfl

/-- Algebraic form of `treeReturnConst` replacing $2^{3/2}$ by $2 \sqrt{2}$. -/
theorem treeReturnConst_eq_two_mul_sqrt_two (D : ℕ) :
    treeReturnConst D =
      2 * Real.sqrt 2 * (D : ℝ) * ((D : ℝ) - 1) / (Real.sqrt Real.pi * ((D : ℝ) - 2) ^ 2) := by
  have h2 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by ring, Real.rpow_add two_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [treeReturnConst_def, h2]

/-- Algebraic identity $1 - \rho^2 = ((D - 2) / D)^2$ for $3 \le D$. -/
theorem one_sub_rho_sq_eq {D : ℕ} (hD : 3 ≤ D) :
    1 - rho D ^ 2 = (((D : ℝ) - 2) / (D : ℝ)) ^ 2 := by
  have h3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < D := by linarith
  rw [rho_def, div_pow, mul_pow, Real.sq_sqrt (by linarith)]
  field_simp [hD0.ne']; ring

/-- Square-root identity $\sqrt{1 - \rho^2} = (D - 2) / D$ for $3 \le D$. -/
theorem sqrt_one_sub_rho_sq_eq {D : ℕ} (hD : 3 ≤ D) :
    Real.sqrt (1 - rho D ^ 2) = ((D : ℝ) - 2) / (D : ℝ) := by
  have h3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  rw [one_sub_rho_sq_eq hD, Real.sqrt_sq (div_nonneg (by linarith) (by linarith))]

/-- Positivity $0 < \rho$ for $3 \le D$. -/
theorem rho_pos {D : ℕ} (hD : 3 ≤ D) : 0 < rho D := by
  rw [rho_def]; have h3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  exact div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (by linarith))) (by linarith)

/-- Strict upper bound $\rho < 1$ for $3 \le D$. -/
theorem rho_lt_one {D : ℕ} (hD : 3 ≤ D) : rho D < 1 := by
  have h3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  have hpos : 0 < (((D : ℝ) - 2) / (D : ℝ)) ^ 2 :=
    sq_pos_of_pos (div_pos (by linarith) (by linarith))
  nlinarith [one_sub_rho_sq_eq hD, rho_pos hD]

/-- Positivity $0 < \gamma$ for $3 \le D$. -/
theorem gamma_pos {D : ℕ} (hD : 3 ≤ D) : 0 < gamma D := by
  rw [gamma_def, neg_pos]; exact Real.log_neg (rho_pos hD) (rho_lt_one hD)

/-- Exponential relation $e^{-\gamma} = \rho$ for $3 \le D$. -/
theorem exp_neg_gamma_eq_rho {D : ℕ} (hD : 3 ≤ D) : Real.exp (-gamma D) = rho D := by
  rw [gamma_def, neg_neg, Real.exp_log (rho_pos hD)]

/-- Exponential power relation $e^{-\gamma m} = \rho^m$ for $3 \le D$ and $m : \mathbb{N}$. -/
theorem exp_neg_gamma_mul_natCast {D : ℕ} (hD : 3 ≤ D) (m : ℕ) :
    Real.exp (-gamma D * (m : ℝ)) = rho D ^ m := by
  rw [mul_comm, Real.exp_nat_mul, exp_neg_gamma_eq_rho hD]

/-- Exact factor-of-two relation $\beta = 2 \alpha$. -/
theorem beta_eq_two_mul_alpha (D : ℕ) : beta D = 2 * alpha D := by
  rw [beta_def, alpha_def, ← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero]

/-- Positivity $0 < \alpha$ for $3 \le D$. -/
theorem alpha_pos {D : ℕ} (hD : 3 ≤ D) : 0 < alpha D := by
  rw [alpha_def]; have h3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  exact div_pos (by linarith) (by linarith)

/-- Strict inequality $\alpha < \beta$ for $3 \le D$. -/
theorem alpha_lt_beta {D : ℕ} (hD : 3 ≤ D) : alpha D < beta D := by
  linarith [alpha_pos hD, beta_eq_two_mul_alpha D]

/-- Positivity $0 < \beta$ for $3 \le D$. -/
theorem beta_pos {D : ℕ} (hD : 3 ≤ D) : 0 < beta D := (alpha_pos hD).trans (alpha_lt_beta hD)

/-- Strict upper bound $\beta < 1$ for $3 \le D$. -/
theorem beta_lt_one {D : ℕ} (hD : 3 ≤ D) : beta D < 1 := by
  rw [beta_def]; have h3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  rw [div_lt_one (by linarith)]; linarith

/-- Strict upper bound $\alpha < 1$ for $3 \le D$. -/
theorem alpha_lt_one {D : ℕ} (hD : 3 ≤ D) : alpha D < 1 := (alpha_lt_beta hD).trans (beta_lt_one hD)

/-- Positivity $0 < b_D$ of `treeReturnConst D` for $3 \le D$. -/
theorem treeReturnConst_pos {D : ℕ} (hD : 3 ≤ D) : 0 < treeReturnConst D := by
  rw [treeReturnConst_def]; have h3 : (3 : ℝ) ≤ D := by exact_mod_cast hD
  exact div_pos
    (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (by linarith)) (by linarith))
    (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (sq_pos_of_pos (by linarith)))

/-- Bipartiteness factor $a_N$: equal to $2$ when $G$ is bipartite and $1$ otherwise. -/
noncomputable def bipartiteFactor {V : Type*} (G : SimpleGraph V) : ℝ := by
  classical exact if G.IsBipartite then 2 else 1

/-- Conditional expansion of `bipartiteFactor`. -/
theorem bipartiteFactor_def {V : Type*} (G : SimpleGraph V) [Decidable G.IsBipartite] :
    bipartiteFactor G = if G.IsBipartite then 2 else 1 := by
  by_cases h : G.IsBipartite <;> simp [bipartiteFactor, h]

@[simp, grind =]
theorem bipartiteFactor_of_isBipartite {V : Type*} {G : SimpleGraph V} (h : G.IsBipartite) :
    bipartiteFactor G = 2 := by simp [bipartiteFactor, h]

@[simp, grind =]
theorem bipartiteFactor_of_not_isBipartite {V : Type*} {G : SimpleGraph V} (h : ¬ G.IsBipartite) :
    bipartiteFactor G = 1 := by simp [bipartiteFactor, h]

/-- Positivity $0 < a_N$ of `bipartiteFactor`. -/
theorem bipartiteFactor_pos {V : Type*} (G : SimpleGraph V) : 0 < bipartiteFactor G := by
  by_cases h : G.IsBipartite <;> simp [h]

/-- Lower bound $1 \le a_N$ on `bipartiteFactor`. -/
theorem one_le_bipartiteFactor {V : Type*} (G : SimpleGraph V) : 1 ≤ bipartiteFactor G := by
  by_cases h : G.IsBipartite <;> simp [h]

/-- Upper bound $a_N \le 2$ on `bipartiteFactor`. -/
theorem bipartiteFactor_le_two {V : Type*} (G : SimpleGraph V) : bipartiteFactor G ≤ 2 := by
  by_cases h : G.IsBipartite <;> simp [h]

/-- Stationary trivial-spectrum weight $s_N = a_N / |V|$ at admissible even times. -/
noncomputable def stationaryWeight {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  bipartiteFactor G / (Fintype.card V : ℝ)

/-- Definitional expansion of `stationaryWeight`. -/
theorem stationaryWeight_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    stationaryWeight G = bipartiteFactor G / (Fintype.card V : ℝ) := rfl

/-- Nonnegativity of `stationaryWeight`. -/
theorem stationaryWeight_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) :
    0 ≤ stationaryWeight G := div_nonneg (bipartiteFactor_pos G).le (Nat.cast_nonneg _)

/-- Positivity of `stationaryWeight` on any nonempty finite vertex type. -/
theorem stationaryWeight_pos {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    0 < stationaryWeight G := div_pos (bipartiteFactor_pos G) (Nat.cast_pos.mpr Fintype.card_pos)

/-- Real-valued critical bridge-length center
$m_N^* = (\log N - \frac{3}{2} \log \log N + \log(b_D \gamma^{3/2} / a)) / \gamma$. -/
noncomputable def criticalCenter (D : ℕ) (a : ℝ) (N : ℕ) : ℝ :=
  (Real.log (N : ℝ) - (3 / 2 : ℝ) * Real.log (Real.log (N : ℝ)) +
    Real.log (treeReturnConst D * gamma D ^ ((3 : ℝ) / 2) / a)) / gamma D

/-- Definitional expansion of `criticalCenter`. -/
theorem criticalCenter_def (D : ℕ) (a : ℝ) (N : ℕ) :
    criticalCenter D a N =
      (Real.log (N : ℝ) - (3 / 2 : ℝ) * Real.log (Real.log (N : ℝ)) +
        Real.log (treeReturnConst D * gamma D ^ ((3 : ℝ) / 2) / a)) / gamma D := rfl

/-- Exact exponential identity expanding $e^{-\gamma (m - m_N^*)}$ for $3 \le D$, $0 < a$, and
$2 \le N$. -/
theorem exp_neg_gamma_mul_sub_criticalCenter {D : ℕ} (hD : 3 ≤ D) {a : ℝ} (ha : 0 < a)
    {N : ℕ} (hN : 2 ≤ N) (m : ℝ) :
    Real.exp (-gamma D * (m - criticalCenter D a N)) =
      Real.exp (-gamma D * m) * (N : ℝ) * (Real.log (N : ℝ)) ^ (-(3 / 2 : ℝ)) *
        (treeReturnConst D * gamma D ^ ((3 : ℝ) / 2) / a) := by
  have hgamma : 0 < gamma D := gamma_pos hD
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hconst_pos : 0 < treeReturnConst D * gamma D ^ ((3 : ℝ) / 2) / a :=
    div_pos (mul_pos (treeReturnConst_pos hD) (Real.rpow_pos_of_pos hgamma _)) ha
  have hmul :
      -gamma D * (m - criticalCenter D a N) =
        -gamma D * m + Real.log (N : ℝ) + (-(3 / 2 : ℝ) * Real.log (Real.log (N : ℝ))) +
          Real.log (treeReturnConst D * gamma D ^ ((3 : ℝ) / 2) / a) := by
    rw [criticalCenter_def]; field_simp [hgamma.ne']; ring
  rw [hmul, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (zero_lt_one.trans hN1),
    Real.exp_log hconst_pos, Real.rpow_def_of_pos (Real.log_pos hN1)]
  ring_nf

/-- Contribution $\sigma_N(r)$ of the trivial eigenvalues ($1$, and $-1$ when $G$ is bipartite) to
the $r$-step return probability on $G$. -/
noncomputable def trivialSpectralTerm {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) : ℝ := by
  classical exact (if G.IsBipartite then 1 + (-1 : ℝ) ^ r else 1) / (Fintype.card V : ℝ)

/-- Conditional expansion of `trivialSpectralTerm`. -/
theorem trivialSpectralTerm_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Decidable G.IsBipartite] (r : ℕ) :
    trivialSpectralTerm G r =
      (if G.IsBipartite then 1 + (-1 : ℝ) ^ r else 1) / (Fintype.card V : ℝ) := by
  by_cases h : G.IsBipartite <;> simp [trivialSpectralTerm, h]

@[simp, grind =]
theorem trivialSpectralTerm_of_isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : G.IsBipartite) (r : ℕ) :
    trivialSpectralTerm G r = (1 + (-1 : ℝ) ^ r) / (Fintype.card V : ℝ) := by
  simp [trivialSpectralTerm, h]

@[simp, grind =]
theorem trivialSpectralTerm_of_not_isBipartite {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : ¬ G.IsBipartite) (r : ℕ) :
    trivialSpectralTerm G r = 1 / (Fintype.card V : ℝ) := by simp [trivialSpectralTerm, h]

/-- Nonnegativity of `trivialSpectralTerm`. -/
theorem trivialSpectralTerm_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ) :
    0 ≤ trivialSpectralTerm G r := by
  by_cases h : G.IsBipartite
  · rw [trivialSpectralTerm_of_isBipartite h]; apply div_nonneg _ (Nat.cast_nonneg _)
    rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩ <;> norm_num [pow_add, pow_mul]
  · rw [trivialSpectralTerm_of_not_isBipartite h]; positivity

/-- At even step counts $r$, the trivial spectral contribution $\sigma_N(r)$ equals $s_N$. -/
theorem trivialSpectralTerm_eq_stationaryWeight_of_even {V : Type*} [Fintype V]
    (G : SimpleGraph V) {r : ℕ} (hr : Even r) :
    trivialSpectralTerm G r = stationaryWeight G := by
  by_cases h : G.IsBipartite <;> simp [h, stationaryWeight_def, hr.neg_one_pow, one_add_one_eq_two]

/-- For every step count $r$, $\sigma_N(r) \le s_N$. -/
theorem trivialSpectralTerm_le_stationaryWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r : ℕ) : trivialSpectralTerm G r ≤ stationaryWeight G := by
  by_cases h : G.IsBipartite
  · rw [trivialSpectralTerm_of_isBipartite h, stationaryWeight_def,
      bipartiteFactor_of_isBipartite h]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩ <;> norm_num [pow_add, pow_mul]
  · rw [trivialSpectralTerm_of_not_isBipartite h, stationaryWeight_def,
      bipartiteFactor_of_not_isBipartite h]

end Constants

/-! ### 2. Ramanujan Graphs and Bipartite / Girth Properties -/

section Ramanujan

/-- A finite simple graph $G$ is a $D$-regular *Ramanujan graph* if it is $D$-regular, connected,
and every normalized adjacency eigenvalue other than $1$ (and $-1$ when $G$ is bipartite) lies in
$[-\rho, \rho]$. -/
def IsRamanujan {V : Type*} [Fintype V] (G : SimpleGraph V) (D : ℕ) : Prop := by
  classical
  exact G.IsRegularOfDegree D ∧ G.Connected ∧
    ∀ i : Fin (Fintype.card V), G.normAdjEigenvalue i ≠ 1 →
      (G.IsBipartite → G.normAdjEigenvalue i ≠ -1) → |G.normAdjEigenvalue i| ≤ rho D

/-- Definitional expansion of `IsRamanujan` under given decidability instances. -/
theorem isRamanujan_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : ℕ) :
    IsRamanujan G D =
      (G.IsRegularOfDegree D ∧ G.Connected ∧
        ∀ i : Fin (Fintype.card V), G.normAdjEigenvalue i ≠ 1 →
          (G.IsBipartite → G.normAdjEigenvalue i ≠ -1) → |G.normAdjEigenvalue i| ≤ rho D) := by
  let P (dE : DecidableEq V) (dR : DecidableRel G.Adj) : Prop :=
    G.IsRegularOfDegree D ∧ G.Connected ∧
      ∀ i : Fin (Fintype.card V), G.normAdjEigenvalue i ≠ 1 →
        (G.IsBipartite → G.normAdjEigenvalue i ≠ -1) → |G.normAdjEigenvalue i| ≤ rho D
  exact congrArg₂ P (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- Logical characterization of `IsRamanujan`. -/
@[grind =]
theorem isRamanujan_iff {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} :
    IsRamanujan G D ↔
      G.IsRegularOfDegree D ∧ G.Connected ∧
        ∀ i : Fin (Fintype.card V), G.normAdjEigenvalue i ≠ 1 →
          (G.IsBipartite → G.normAdjEigenvalue i ≠ -1) → |G.normAdjEigenvalue i| ≤ rho D := by
  rw [isRamanujan_def]

/-- Every `IsRamanujan G D` graph is $D$-regular. -/
theorem IsRamanujan.isRegularOfDegree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (h : IsRamanujan G D) : G.IsRegularOfDegree D := by
  classical exact (isRamanujan_iff.mp h).1

/-- Every `IsRamanujan G D` graph is connected. -/
theorem IsRamanujan.connected {V : Type*} [Fintype V] {G : SimpleGraph V} {D : ℕ}
    (h : IsRamanujan G D) : G.Connected := by
  classical exact (isRamanujan_iff.mp h).2.1

/-- Any `IsRamanujan G D` graph has at least $D + 1$ vertices. -/
theorem IsRamanujan.succ_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} {D : ℕ}
    (h : IsRamanujan G D) : D + 1 ≤ Fintype.card V := by
  classical
  obtain ⟨v₀⟩ := h.connected.nonempty
  have hcard := Finset.card_le_card (Finset.subset_univ (insert v₀ (G.neighborFinset v₀)))
  rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v₀),
    G.card_neighborFinset_eq_degree, h.isRegularOfDegree v₀, Finset.card_univ] at hcard
  omega

/-- Any `IsRamanujan G D` graph with $3 \le D$ has at least $4$ vertices. -/
theorem IsRamanujan.four_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} {D : ℕ}
    (h : IsRamanujan G D) (hD : 3 ≤ D) : 4 ≤ Fintype.card V := by
  have := h.succ_le_card; omega

/-- Any `IsRamanujan G D` graph with $3 \le D$ contains a cycle (is not acyclic). -/
theorem IsRamanujan.not_isAcyclic {V : Type*} [Fintype V] {G : SimpleGraph V} {D : ℕ}
    (h : IsRamanujan G D) (hD : 3 ≤ D) : ¬ G.IsAcyclic := by
  classical
  have : Nonempty V := h.connected.nonempty
  intro hacyc
  have := hacyc.degree_le_one_of_isRegularOfDegree h.isRegularOfDegree; omega

/-- Any `IsRamanujan G D` graph with $3 \le D$ has girth at least $3$. -/
theorem IsRamanujan.three_le_girth {V : Type*} [Fintype V] {G : SimpleGraph V} {D : ℕ}
    (h : IsRamanujan G D) (hD : 3 ≤ D) : 3 ≤ G.girth := G.three_le_girth (h.not_isAcyclic hD)

/-- For any `IsRamanujan G D` graph with $3 \le D$, the natural-number girth equals `G.egirth`. -/
theorem IsRamanujan.natCast_girth_eq_egirth {V : Type*} [Fintype V] {G : SimpleGraph V} {D : ℕ}
    (h : IsRamanujan G D) (hD : 3 ≤ D) : (G.girth : ℕ∞) = G.egirth :=
  ENat.natCast_toNat (G.egirth_eq_top.not.mpr (h.not_isAcyclic hD))

/-- On a finite bipartite simple graph without isolated vertices, the sorted normalized adjacency
spectrum is symmetric about zero: $\mu_{|V|-1-i}(G) = -\mu_i(G)$. -/
theorem normAdjEigenvalue_rev_eq_neg_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v)
    (hbip : G.IsBipartite) (i : Fin (Fintype.card V)) :
    G.normAdjEigenvalue (Fin.rev i) = -G.normAdjEigenvalue i := by
  obtain ⟨c⟩ := hbip
  let s : V → ℝ := fun v ↦ if c v = 0 then 1 else -1
  have hs : ∀ v : V, s v = 1 ∨ s v = -1 := fun v ↦ by dsimp only [s]; split_ifs <;> simp
  have hconj :
      Matrix.diagonal s * G.normSymmAdjMatrix * Matrix.diagonal s = -G.normSymmAdjMatrix := by
    ext u v; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply]
    by_cases huv : u = v
    · subst huv; simp [(hdeg u).ne']
    · by_cases hadj : G.Adj u v
      · have hne : c u ≠ c v := c.valid hadj
        have hmul : s u * s v = -1 := by
          dsimp only [s]
          rcases eq_or_ne (c u) 0 with h1 | h1 <;> rcases eq_or_ne (c v) 0 with h2 | h2
          · exact absurd (h1.trans h2.symm) hne
          · simp [h1, h2]
          · simp [h1, h2]
          · exact absurd (by omega : c u = c v) hne
        rw [show s u * G.normSymmAdjMatrix u v * s v = (s u * s v) * G.normSymmAdjMatrix u v
          by ring, hmul, neg_one_mul]
      · simp [G.normSymmAdjMatrix_apply_of_ne_not_adj huv hadj]
  have hneg_mat :
      -(Matrix.diagonal s * G.normSymmAdjMatrix * Matrix.diagonal s) = G.normSymmAdjMatrix := by
    rw [hconj, neg_neg]
  have hneg := G.isHermitian_normSymmAdjMatrix.eigenvalues₀_neg_conj_diagonal_sign hs (Fin.rev i)
  have heq :
      (G.isHermitian_normSymmAdjMatrix.conj_diagonal s).neg.eigenvalues₀ (Fin.rev i) =
        G.normAdjEigenvalue (Fin.rev i) := by
    rw [SimpleGraph.normAdjEigenvalue_def]; congr 1
  rw [← heq, hneg, Fin.rev_rev, SimpleGraph.normAdjEigenvalue_def]

/-- On an `IsRamanujan G D` graph, every index $i$ with $0 < i$ (and $i + 1 < |V|$ when $G$ is
bipartite) represents a nontrivial eigenvalue satisfying $|\mu_i(G)| \le \rho(D)$. -/
theorem IsRamanujan.abs_normAdjEigenvalue_le_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} (h : IsRamanujan G D)
    {i : Fin (Fintype.card V)} (hi : 0 < i.val)
    (hbip : G.IsBipartite → i.val + 1 < Fintype.card V) :
    |G.normAdjEigenvalue i| ≤ rho D := by
  have hcard : 2 ≤ Fintype.card V := by omega
  have hconn : G.Connected := h.connected
  have hlt1 : G.normAdjEigenvalue ⟨1, hcard⟩ < 1 := hconn.normAdjEigenvalue_one_lt_one hcard
  have hi_ne_one : G.normAdjEigenvalue i ≠ 1 := by
    linarith [G.normAdjEigenvalue_antitone (Fin.mk_le_mk.mpr hi : (⟨1, hcard⟩ : Fin _) ≤ i)]
  have hi_ne_neg_one : G.IsBipartite → G.normAdjEigenvalue i ≠ -1 := fun hb ↦ by
    let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hdeg : ∀ v : V, 0 < G.degree v := fun v ↦ hconn.preconnected.degree_pos_of_nontrivial v
    have hrev_ge : (⟨1, hcard⟩ : Fin (Fintype.card V)) ≤ Fin.rev i := by
      simp only [Fin.le_def, Fin.val_rev]; have := hbip hb; omega
    have hrev_lt : G.normAdjEigenvalue (Fin.rev i) < 1 :=
      (G.normAdjEigenvalue_antitone hrev_ge).trans_lt hlt1
    rw [normAdjEigenvalue_rev_eq_neg_of_isBipartite hdeg hb i] at hrev_lt
    linarith
  exact (isRamanujan_iff.mp h).2.2 i hi_ne_one hi_ne_neg_one

/-- Non-vacuity witness: the complete graph $K_4$ on `Fin 4` is a vertex-transitive $3$-regular
Ramanujan graph (`D = 3`, `girth = 3`, nonbipartite). -/
theorem isRamanujan_top_fin_four :
    IsRamanujan (⊤ : SimpleGraph (Fin 4)) 3 ∧ (⊤ : SimpleGraph (Fin 4)).IsVertexTransitive := by
  let G : SimpleGraph (Fin 4) := ⊤
  refine ⟨isRamanujan_iff.mpr ⟨SimpleGraph.IsRegularOfDegree.top, SimpleGraph.connected_top, ?_⟩,
    fun u v ↦ ⟨SimpleGraph.Iso.completeGraph (Equiv.swap u v), Equiv.swap_apply_left u v⟩⟩
  intro i hi1 _
  let hM := G.isHermitian_normSymmAdjMatrix
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 4)))
  let v : EuclideanSpace ℝ (Fin 4) := hM.eigenvectorBasis (e i)
  let x : Fin 4 → ℝ := ⇑v
  have hnorm : x ⬝ᵥ x = 1 := by
    have hn1 : ‖v‖ = 1 := hM.eigenvectorBasis.orthonormal.1 (e i)
    have hsq : ‖v‖ ^ 2 = x ⬝ᵥ x := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [x]
    rw [hn1, one_pow] at hsq; exact hsq.symm
  have heig : G.normSymmAdjMatrix *ᵥ x = G.normAdjEigenvalue i • x := by
    have hm := hM.mulVec_eigenvectorBasis (e i)
    have hev : hM.eigenvalues (e i) = G.normAdjEigenvalue i := by
      rw [SimpleGraph.normAdjEigenvalue_def]; exact hM.eigenvalues_apply_equivOfCardEq i
    simpa only [v, x, hev] using hm
  have hdeg3 : ∀ v : Fin 4, G.degree v = 3 := by intro v; revert v; decide
  have hmat : ∀ y : Fin 4, (G.normSymmAdjMatrix *ᵥ x) y = ((∑ z : Fin 4, x z) - x y) / 3 := by
    intro y
    rw [Matrix.mulVec, dotProduct]
    have hsum : (∑ z : Fin 4, if y = z then x z else 0) = x y := by simp
    calc
      ∑ z : Fin 4, G.normSymmAdjMatrix y z * x z
          = ∑ z : Fin 4, (if y = z then (0 : ℝ) else 1 / 3) * x z := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            by_cases hyz : y = z
            · subst hyz; simp [G, hdeg3]
            · have hadj : G.Adj y z := hyz
              rw [G.normSymmAdjMatrix_apply_of_adj hadj]
              simp [hyz, G, hdeg3]
      _ = (∑ z : Fin 4, (x z - if y = z then x z else 0)) / 3 := by
            rw [Finset.sum_div]; refine Finset.sum_congr rfl fun z _ ↦ ?_
            by_cases hyz : y = z <;> simp [hyz]; ring
      _ = ((∑ z : Fin 4, x z) - x y) / 3 := by rw [Finset.sum_sub_distrib, hsum]
  have hs0 : (∑ z : Fin 4, x z) = 0 := by
    have hsum_eig : ∑ y : Fin 4, (G.normSymmAdjMatrix *ᵥ x) y =
        G.normAdjEigenvalue i * ∑ y : Fin 4, x y := by
      rw [heig]; simp [Finset.mul_sum]
    have hlhs : ∑ y : Fin 4, (G.normSymmAdjMatrix *ᵥ x) y = ∑ z : Fin 4, x z := by
      simp_rw [hmat, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]; ring
    rw [hlhs] at hsum_eig
    by_contra hne
    exact hi1 (mul_right_cancel₀ hne (by linarith))
  have hx_ne : ∃ y : Fin 4, x y ≠ 0 := by
    by_contra! hall; simp [dotProduct, hall] at hnorm
  obtain ⟨y₀, hy₀⟩ := hx_ne
  have heval : G.normAdjEigenvalue i = -1 / 3 := by
    have hy := congrFun heig y₀
    rw [hmat y₀, hs0, zero_sub, Pi.smul_apply, smul_eq_mul] at hy
    exact mul_right_cancel₀ hy₀ (by linarith)
  rw [heval, rho_def]
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  norm_num; linarith

end Ramanujan

/-! ### 3. Fixed-Length Walks, Walk Counts, and Matrix Powers -/

section WalksAndReturns

/-- The type of walks in `G` from `u` to `v` of exact length `r`. -/
def WalkOfLength {V : Type*} (G : SimpleGraph V) (u v : V) (r : ℕ) : Type _ :=
  {w : G.Walk u v // w.length = r}

/-- Underlying walk of `w : WalkOfLength G u v r`. -/
@[coe]
def WalkOfLength.val {V : Type*} {G : SimpleGraph V} {u v : V} {r : ℕ}
    (w : WalkOfLength G u v r) : G.Walk u v := Subtype.val w

/-- Coercion from `WalkOfLength G u v r` to `G.Walk u v`. -/
instance instCoeOutWalkOfLength {V : Type*} {G : SimpleGraph V} {u v : V} {r : ℕ} :
    CoeOut (WalkOfLength G u v r) (G.Walk u v) := ⟨WalkOfLength.val⟩

@[simp, grind =]
theorem WalkOfLength.length_val {V : Type*} {G : SimpleGraph V} {u v : V} {r : ℕ}
    (w : WalkOfLength G u v r) : w.val.length = r := Subtype.prop w

/-- Construct a `WalkOfLength G u v r` from `w : G.Walk u v` and `hw : w.length = r`. -/
def WalkOfLength.mk {V : Type*} {G : SimpleGraph V} {u v : V} {r : ℕ}
    (w : G.Walk u v) (hw : w.length = r) : WalkOfLength G u v r := ⟨w, hw⟩

@[simp, grind =]
theorem WalkOfLength.val_mk {V : Type*} {G : SimpleGraph V} {u v : V} {r : ℕ}
    (w : G.Walk u v) (hw : w.length = r) : (WalkOfLength.mk w hw).val = w := rfl

@[ext]
theorem WalkOfLength.ext {V : Type*} {G : SimpleGraph V} {u v : V} {r : ℕ}
    {w₁ w₂ : WalkOfLength G u v r} (h : w₁.val = w₂.val) : w₁ = w₂ := Subtype.ext h

/-- Discrete measurable space (`⊤`) on `WalkOfLength G u v r`. -/
instance instMeasurableSpaceWalkOfLength {V : Type*} (G : SimpleGraph V) (u v : V) (r : ℕ) :
    MeasurableSpace (WalkOfLength G u v r) := ⊤

/-- Every subset of `WalkOfLength G u v r` is measurable. -/
instance instDiscreteMeasurableSpaceWalkOfLength {V : Type*} (G : SimpleGraph V) (u v : V)
    (r : ℕ) : DiscreteMeasurableSpace (WalkOfLength G u v r) := ⟨fun _ ↦ trivial⟩

/-- The trivial zero-step closed walk witnesses `Nonempty (WalkOfLength G o o 0)`. -/
instance instNonemptyWalkOfLengthZero {V : Type*} (G : SimpleGraph V) (o : V) :
    Nonempty (WalkOfLength G o o 0) := ⟨WalkOfLength.mk .nil rfl⟩

/-- Build a walk of length `r` from a step-by-step adjacent vertex sequence `Fin (r + 1) → V`. -/
def walkOfFinSeq {V : Type*} {G : SimpleGraph V} :
    (r : ℕ) → (f : Fin (r + 1) → V) →
      (∀ i : Fin r, G.Adj (f i.castSucc) (f i.succ)) → G.Walk (f 0) (f (Fin.last r))
  | 0, _, _ => .nil
  | r + 1, f, hadj =>
    .cons (by rw [← Fin.castSucc_zero]; exact hadj 0)
      (walkOfFinSeq r (fun j ↦ f j.succ) (fun i ↦ hadj i.succ))

private lemma length_walkOfFinSeq {V : Type*} {G : SimpleGraph V} (r : ℕ) (f : Fin (r + 1) → V)
    (hadj : ∀ i : Fin r, G.Adj (f i.castSucc) (f i.succ)) :
    (walkOfFinSeq r f hadj).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [walkOfFinSeq, SimpleGraph.Walk.length_cons, ih]

private lemma getVert_walkOfFinSeq {V : Type*} {G : SimpleGraph V} (r : ℕ) (f : Fin (r + 1) → V)
    (hadj : ∀ i : Fin r, G.Adj (f i.castSucc) (f i.succ)) (i : Fin (r + 1)) :
    (walkOfFinSeq r f hadj).getVert i.val = f i := by
  induction r with
  | zero => obtain rfl : i = 0 := Fin.eq_zero i; rfl
  | succ r ih =>
    refine Fin.cases rfl (fun j ↦ ?_) i
    rw [walkOfFinSeq, Fin.val_succ, SimpleGraph.Walk.getVert_cons_succ]
    exact ih (fun k ↦ f k.succ) (fun k ↦ hadj k.succ) j

private lemma walk_eq_of_getVert_eq {V : Type*} {G : SimpleGraph V} {u v : V}
    (w₁ w₂ : G.Walk u v) (hlen : w₁.length = w₂.length)
    (hvert : ∀ k ≤ w₁.length, w₁.getVert k = w₂.getVert k) : w₁ = w₂ := by
  induction w₁ with
  | nil => cases w₂ with | nil => rfl | cons _ _ => simp at hlen
  | @cons u x v h₁ w₁' ih =>
    cases w₂ with
    | nil => simp at hlen
    | @cons _ y _ h₂ w₂' =>
      have hxy : x = y := by simpa using hvert 1 (by simp)
      subst hxy; congr 1
      exact ih w₂' (by simpa using hlen) fun k hk ↦ by simpa using hvert (k + 1) (by simpa using hk)

private lemma adj_getVert_succ_of_lt {V : Type*} {G : SimpleGraph V} {u v : V} (w : G.Walk u v)
    {k : ℕ} (hk : k < w.length) : G.Adj (w.getVert k) (w.getVert (k + 1)) := by
  induction w generalizing k with
  | nil => simp at hk
  | cons hadj _ ih =>
    cases k with | zero => simpa using hadj | succ k' => exact ih (by simpa using hk)

/-- Canonical bijection between `WalkOfLength G u v r` and vertex trajectories
`f : Fin (r + 1) → V` with `f 0 = u`, `f (Fin.last r) = v`, and step-by-step adjacency. -/
def walkOfLengthEquiv {V : Type*} (G : SimpleGraph V) (u v : V) (r : ℕ) :
    WalkOfLength G u v r ≃
      {f : Fin (r + 1) → V //
        f 0 = u ∧ f (Fin.last r) = v ∧ ∀ i : Fin r, G.Adj (f i.castSucc) (f i.succ)} where
  toFun w :=
    ⟨fun i ↦ w.val.getVert i.val,
      by change w.val.getVert 0 = u; exact w.val.getVert_zero,
      by
        change w.val.getVert r = v
        exact (congrArg w.val.getVert w.length_val.symm).trans w.val.getVert_length,
      fun i ↦ by
        simpa [Fin.val_castSucc] using
          adj_getVert_succ_of_lt w.val (i.is_lt.trans_eq w.length_val.symm)⟩
  invFun s :=
    WalkOfLength.mk ((walkOfFinSeq r s.1 s.2.2.2).copy s.2.1 s.2.2.1)
      (by simp [length_walkOfFinSeq])
  left_inv w := by
    ext1
    refine walk_eq_of_getVert_eq _ w.val ((WalkOfLength.length_val _).trans w.length_val.symm)
      fun k hk ↦ ?_
    have hk' : k < r + 1 := by rw [WalkOfLength.length_val] at hk; omega
    dsimp only; rw [WalkOfLength.val_mk, SimpleGraph.Walk.getVert_copy]
    exact getVert_walkOfFinSeq r (fun i ↦ w.val.getVert i.val) _ ⟨k, hk'⟩
  right_inv s := by
    apply Subtype.ext; funext i; dsimp only
    rw [WalkOfLength.val_mk, SimpleGraph.Walk.getVert_copy]
    exact getVert_walkOfFinSeq r s.1 s.2.2.2 i

/-- Finite-type structure on `WalkOfLength G u v r` for any finite vertex type `V`. -/
noncomputable instance instFintypeWalkOfLength {V : Type*} [Fintype V] (G : SimpleGraph V)
    (u v : V) (r : ℕ) : Fintype (WalkOfLength G u v r) := by
  classical exact Fintype.ofEquiv _ (walkOfLengthEquiv G u v r).symm

/-- Number of walks in `G` from `u` to `v` of length `r`. -/
noncomputable def walkCount {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) (r : ℕ) : ℕ :=
  Fintype.card (WalkOfLength G u v r)

/-- Definitional expansion of `walkCount`. -/
theorem walkCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V) (r : ℕ) :
    walkCount G u v r = Fintype.card (WalkOfLength G u v r) := rfl

/-- On a $D$-regular graph with $1 \le D$, the $(u, v)$-entry of `G.normWalkMatrix ^ r` equals
`walkCount G u v r / D ^ r`. -/
theorem normWalkMatrix_pow_apply_eq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D)
    (u v : V) (r : ℕ) :
    (G.normWalkMatrix ^ r) u v = (walkCount G u v r : ℝ) / (D : ℝ) ^ r := by
  have hDr : (D : ℝ) ^ r ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr (by omega))
  have hadj : G.adjMatrix ℝ = (D : ℝ) • G.normWalkMatrix := by
    ext x y; have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [SimpleGraph.adjMatrix_apply, Matrix.smul_apply, SimpleGraph.normWalkMatrix_apply,
      smul_eq_mul, hreg x]
    split_ifs <;> simp [hD0]
  have hcard : walkCount G u v r = Fintype.card {p : G.Walk u v | p.length = r} :=
    Fintype.card_congr (Equiv.refl {p : G.Walk u v // p.length = r})
  rw [eq_div_iff hDr, mul_comm, ← smul_eq_mul, ← Matrix.smul_apply, ← smul_pow, ← hadj,
    G.adjMatrix_pow_apply_eq_card_walk, hcard]

/-- Return probability $u_N(r) = P_N^r(o, o)$ of the simple random walk on $G$ at root $o$. -/
noncomputable def returnProb {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (r : ℕ) : ℝ := by
  classical exact (G.normWalkMatrix ^ r) o o

/-- Definitional expansion of `returnProb` under given decidability instances. -/
theorem returnProb_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (o : V) (r : ℕ) :
    returnProb G o r = (G.normWalkMatrix ^ r) o o := by
  let f (dE : DecidableEq V) (dR : DecidableRel G.Adj) : ℝ := (G.normWalkMatrix ^ r) o o
  exact congrArg₂ f (Subsingleton.elim _ _) (Subsingleton.elim _ _)

@[simp, grind =]
theorem returnProb_zero {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) :
    returnProb G o 0 = 1 := by
  classical rw [returnProb_def, pow_zero, Matrix.one_apply_eq]

/-- Nonnegativity of the return probability `returnProb G o r`. -/
theorem returnProb_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (r : ℕ) :
    0 ≤ returnProb G o r := by
  classical
  rw [returnProb_def]
  suffices ∀ n : ℕ, ∀ x y : V, 0 ≤ (G.normWalkMatrix ^ n) x y from this r o o
  intro n; induction n with
  | zero => intro x y; by_cases hxy : x = y <;> simp [hxy]
  | succ n ih =>
    intro x y; rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_nonneg fun z _ ↦ mul_nonneg (ih x z) ?_
    rw [SimpleGraph.normWalkMatrix_apply]; split_ifs <;> positivity

/-- On a $D$-regular graph with $1 \le D$, `returnProb G o r = walkCount G o o r / D ^ r`. -/
theorem returnProb_eq_walkCount_div {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (r : ℕ) :
    returnProb G o r = (walkCount G o o r : ℝ) / (D : ℝ) ^ r := by
  classical rw [returnProb_def, normWalkMatrix_pow_apply_eq hreg hD]

private lemma normWalkMatrix_pow_apply_iso {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (φ : G ≃g G) (r : ℕ) (x y : V) :
    (G.normWalkMatrix ^ r) (φ x) (φ y) = (G.normWalkMatrix ^ r) x y := by
  have hdeg : ∀ z : V, G.degree (φ z) = G.degree z := fun z ↦ by
    rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w _ ↦ φ.symm w)
      (fun w hw ↦ by
        rw [SimpleGraph.mem_neighborFinset] at hw ⊢
        exact φ.map_rel_iff.mp (by simpa using hw))
      (fun _ _ _ _ h ↦ φ.symm.injective h)
      (fun w hw ↦ ⟨φ w, by
        rw [SimpleGraph.mem_neighborFinset] at hw ⊢
        exact φ.map_rel_iff.mpr hw, φ.symm_apply_apply w⟩)
  induction r generalizing x y with
  | zero => by_cases hxy : x = y <;> simp [hxy, φ.injective.eq_iff]
  | succ r ih =>
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply, ← φ.toEquiv.sum_comp]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [RelIso.coe_fn_toEquiv, ih x z, SimpleGraph.normWalkMatrix_apply, φ.map_rel_iff,
      hdeg z]

/-- On a vertex-transitive finite simple graph, the $r$-step return probability is independent of
the chosen root vertex. -/
theorem returnProb_eq_of_isVertexTransitive {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (u v : V) (r : ℕ) :
    returnProb G u r = returnProb G v r := by
  classical
  obtain ⟨φ, rfl⟩ := hvt u v
  rw [returnProb_def, returnProb_def, normWalkMatrix_pow_apply_iso φ r u u]

private lemma conj_pow_eq {V : Type*} [Fintype V] [DecidableEq V]
    (P Q A : Matrix V V ℝ) (hPQ : P * Q = 1) (hQP : Q * P = 1) (r : ℕ) :
    (P * A * Q) ^ r = P * A ^ r * Q := by
  induction r with
  | zero => simp [hPQ]
  | succ r ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      (P * A ^ r * Q) * (P * A * Q) = P * A ^ r * (Q * P) * A * Q := by simp only [Matrix.mul_assoc]
      _ = P * (A ^ r * A) * Q := by simp [hQP, Matrix.mul_assoc]

/-- Spectral trace formula for vertex-transitive finite graphs without isolated vertices:
$u_N(r) = \frac{1}{|V|} \sum_{i} \mu_i(G)^r$. -/
theorem returnProb_eq_sum_normAdjEigenvalues_div {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hvt : G.IsVertexTransitive)
    (hdeg : ∀ v : V, 0 < G.degree v) (o : V) (r : ℕ) :
    returnProb G o r =
      (∑ i : Fin (Fintype.card V), G.normAdjEigenvalue i ^ r) / (Fintype.card V : ℝ) := by
  have hne : Nonempty V := ⟨o⟩
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have htr_walk : (G.normWalkMatrix ^ r).trace = returnProb G o r * (Fintype.card V : ℝ) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    calc
      ∑ x : V, (G.normWalkMatrix ^ r) x x = ∑ x : V, returnProb G x r :=
        Finset.sum_congr rfl fun x _ ↦ (returnProb_def G x r).symm
      _ = ∑ _x : V, returnProb G o r :=
        Finset.sum_congr rfl fun x _ ↦ returnProb_eq_of_isVertexTransitive hvt x o r
      _ = returnProb G o r * (Fintype.card V : ℝ) := by simp [mul_comm]
  have hpow :
      G.normWalkMatrix ^ r = G.invSqrtDegMatrix * G.normSymmAdjMatrix ^ r * G.sqrtDegMatrix := by
    rw [G.normWalkMatrix_eq_invSqrtDegMatrix_mul_normSymmAdjMatrix_mul hdeg]
    exact conj_pow_eq G.invSqrtDegMatrix G.sqrtDegMatrix G.normSymmAdjMatrix
      (G.invSqrtDegMatrix_mul_sqrtDegMatrix_eq_one hdeg)
      (G.sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg) r
  have htr_eq : (G.normWalkMatrix ^ r).trace = (G.normSymmAdjMatrix ^ r).trace := by
    rw [hpow, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      G.sqrtDegMatrix_mul_invSqrtDegMatrix_eq_one hdeg, Matrix.one_mul]
  have heig :
      (G.normSymmAdjMatrix ^ r).trace = ∑ i : Fin (Fintype.card V), G.normAdjEigenvalue i ^ r := by
    let hM := G.isHermitian_normSymmAdjMatrix
    rw [hM.trace_pow_eq_sum_eigenvalues_pow r]
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    rw [← e.sum_comp]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hM.eigenvalues_apply_equivOfCardEq i]; simp [SimpleGraph.normAdjEigenvalue_def]
  rw [htr_eq, heig] at htr_walk
  exact eq_div_of_mul_eq hcard_pos.ne' htr_walk.symm

/-- Predicate stating that a closed walk `w : G.Walk o o` makes its first positive return to `o`
at its final step `w.length`. -/
def isFirstReturn {V : Type*} {G : SimpleGraph V} {o : V} (w : G.Walk o o) : Prop :=
  1 ≤ w.length ∧ ∀ k : ℕ, 1 ≤ k → k < w.length → w.getVert k ≠ o

/-- Definitional expansion of `isFirstReturn`. -/
theorem isFirstReturn_def {V : Type*} {G : SimpleGraph V} {o : V} (w : G.Walk o o) :
    isFirstReturn w = (1 ≤ w.length ∧ ∀ k : ℕ, 1 ≤ k → k < w.length → w.getVert k ≠ o) := rfl

/-- First-return probability $f_N(r) = \mathbb{P}_o(\tau_o^+ = r)$ on a $D$-regular graph $G$. -/
noncomputable def firstReturnProb {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V)
    (D r : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun w : WalkOfLength G o o r ↦ isFirstReturn w.val).card : ℝ) /
    (D : ℝ) ^ r

/-- Definitional expansion of `firstReturnProb` under decidability of `isFirstReturn`. -/
theorem firstReturnProb_def {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (D r : ℕ)
    [DecidablePred fun w : WalkOfLength G o o r ↦ isFirstReturn w.val] :
    firstReturnProb G o D r =
      ((Finset.univ.filter fun w : WalkOfLength G o o r ↦ isFirstReturn w.val).card : ℝ) /
        (D : ℝ) ^ r := by
  unfold firstReturnProb
  obtain rfl : Classical.decPred _ = ‹DecidablePred _› := Subsingleton.elim _ _; rfl

@[simp, grind =]
theorem firstReturnProb_zero {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (D : ℕ) :
    firstReturnProb G o D 0 = 0 := by
  let : DecidablePred fun w : WalkOfLength G o o 0 ↦ isFirstReturn w.val := Classical.decPred _
  rw [firstReturnProb_def]
  have hemp : (Finset.univ.filter fun w : WalkOfLength G o o 0 ↦ isFirstReturn w.val) = ∅ := by
    ext w; simp [isFirstReturn]
  simp [hemp]

/-- Nonnegativity of `firstReturnProb`. -/
theorem firstReturnProb_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (D r : ℕ) :
    0 ≤ firstReturnProb G o D r := by
  let : DecidablePred fun w : WalkOfLength G o o r ↦ isFirstReturn w.val := Classical.decPred _
  rw [firstReturnProb_def]; positivity

/-- Upper bound `firstReturnProb G o D r ≤ returnProb G o r` on a $D$-regular graph with
$1 \le D$. -/
theorem firstReturnProb_le_returnProb {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (r : ℕ) :
    firstReturnProb G o D r ≤ returnProb G o r := by
  let : DecidablePred fun w : WalkOfLength G o o r ↦ isFirstReturn w.val := Classical.decPred _
  rw [firstReturnProb_def, returnProb_eq_walkCount_div hreg hD, walkCount_def]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_filter_le Finset.univ _)
    (by positivity)

private def walkOfLengthIsoEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (u v : V) (r : ℕ) : WalkOfLength G u v r ≃ WalkOfLength H (φ u) (φ v) r where
  toFun w := WalkOfLength.mk (w.val.map φ.toHom) (by simp)
  invFun w := WalkOfLength.mk
    ((w.val.map φ.symm.toHom).copy (φ.symm_apply_apply u) (φ.symm_apply_apply v)) (by simp)
  left_inv w := by
    ext1; refine walk_eq_of_getVert_eq _ w.val ((WalkOfLength.length_val _).trans w.length_val.symm)
      fun k _ ↦ ?_
    rw [WalkOfLength.val_mk, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_map,
      WalkOfLength.val_mk, SimpleGraph.Walk.getVert_map]
    exact φ.symm_apply_apply _
  right_inv w := by
    ext1; refine walk_eq_of_getVert_eq _ w.val ((WalkOfLength.length_val _).trans w.length_val.symm)
      fun k _ ↦ ?_
    rw [WalkOfLength.val_mk, SimpleGraph.Walk.getVert_map, WalkOfLength.val_mk,
      SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_map]
    exact φ.apply_symm_apply _

/-- On a vertex-transitive graph, `firstReturnProb G u D r` is independent of the root `u`. -/
theorem firstReturnProb_eq_of_isVertexTransitive {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hvt : G.IsVertexTransitive) (u v : V) (D r : ℕ) :
    firstReturnProb G u D r = firstReturnProb G v D r := by
  let : DecidablePred fun w : WalkOfLength G u u r ↦ isFirstReturn w.val := Classical.decPred _
  let : DecidablePred fun w : WalkOfLength G v v r ↦ isFirstReturn w.val := Classical.decPred _
  obtain ⟨φ, rfl⟩ := hvt u v
  rw [firstReturnProb_def, firstReturnProb_def, ← Fintype.card_subtype, ← Fintype.card_subtype]
  congr 2
  refine Fintype.card_congr (Equiv.subtypeEquiv (walkOfLengthIsoEquiv φ u u r) fun w ↦ ?_)
  change isFirstReturn w.val ↔ isFirstReturn (w.val.map φ.toHom)
  simp [isFirstReturn, SimpleGraph.Walk.length_map, SimpleGraph.Walk.getVert_map,
    φ.injective.ne_iff]

end WalksAndReturns

/-! ### 4. Random-Walk Bridge Probability Space and Expectation -/

section BridgeSpace

private def evenStepLoop {V : Type*} {G : SimpleGraph V} {o u : V} (hadj : G.Adj o u) :
    (k : ℕ) → G.Walk o o
  | 0 => .nil
  | k + 1 => .cons hadj (.cons hadj.symm (evenStepLoop hadj k))

private lemma length_evenStepLoop {V : Type*} {G : SimpleGraph V} {o u : V} (hadj : G.Adj o u)
    (k : ℕ) : (evenStepLoop hadj k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [evenStepLoop, SimpleGraph.Walk.length_cons, ih]; omega

/-- On a $D$-regular graph with $1 \le D$, there exists at least one closed walk from $o$ to $o$ of
any even length $m$. -/
theorem nonempty_walkOfLength_self_even {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) {m : ℕ}
    (hm : Even m) : Nonempty (WalkOfLength G o o m) := by
  have hpos : 0 < (G.neighborFinset o).card := by
    rw [G.card_neighborFinset_eq_degree, hreg o]; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos; obtain ⟨k, rfl⟩ := hm
  exact ⟨WalkOfLength.mk (evenStepLoop ((G.mem_neighborFinset o u).mp hu) k)
    (by rw [length_evenStepLoop]; omega)⟩

/-- Total number of closed walks of length `m` rooted at `o`. -/
noncomputable def bridgeCount {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ) : ℕ :=
  walkCount G o o m

/-- Definitional expansion of `bridgeCount`. -/
theorem bridgeCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ) :
    bridgeCount G o m = walkCount G o o m := rfl

/-- Positivity of `bridgeCount G o m` whenever `Nonempty (WalkOfLength G o o m)`. -/
theorem bridgeCount_pos {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    [Nonempty (WalkOfLength G o o m)] : 0 < bridgeCount G o m := Fintype.card_pos

/-- Bridge probability $\mathbb{P}^{\mathrm{br}}_{N,m}(E)$ of an event
$E \subseteq \mathrm{WalkOfLength}\ G\ o\ o\ m$. -/
noncomputable def bridgeProb {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    (E : Set (WalkOfLength G o o m)) : ℝ := by
  classical exact ((Finset.univ.filter (· ∈ E)).card : ℝ) / (bridgeCount G o m : ℝ)

/-- Conditional expansion of `bridgeProb` under a decidable membership predicate. -/
theorem bridgeProb_def {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    (E : Set (WalkOfLength G o o m)) [DecidablePred (· ∈ E)] :
    bridgeProb G o m E = ((Finset.univ.filter (· ∈ E)).card : ℝ) / (bridgeCount G o m : ℝ) := by
  unfold bridgeProb
  obtain rfl : Classical.decPred _ = ‹DecidablePred _› := Subsingleton.elim _ _; rfl

/-- Bridge expectation $\mathbb{E}^{\mathrm{br}}_{N,m}[f]$ of an observable `f`. -/
noncomputable def bridgeExpect {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    (f : WalkOfLength G o o m → ℝ) : ℝ :=
  (∑ w : WalkOfLength G o o m, f w) / (bridgeCount G o m : ℝ)

/-- Definitional expansion of `bridgeExpect`. -/
theorem bridgeExpect_def {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    (f : WalkOfLength G o o m → ℝ) :
    bridgeExpect G o m f = (∑ w : WalkOfLength G o o m, f w) / (bridgeCount G o m : ℝ) := rfl

/-- Normalized counting measure on `WalkOfLength G o o m`, defined uniformly for arbitrary graphs
(including infinite locally finite regular trees). -/
noncomputable def uniformWalkMeasure {V : Type*} (G : SimpleGraph V) (o : V) (m : ℕ) :
    Measure (WalkOfLength G o o m) :=
  (Measure.count (Set.univ : Set (WalkOfLength G o o m)))⁻¹ • Measure.count

/-- Definitional expansion of `uniformWalkMeasure`. -/
theorem uniformWalkMeasure_def {V : Type*} (G : SimpleGraph V) (o : V) (m : ℕ) :
    uniformWalkMeasure G o m =
      (Measure.count (Set.univ : Set (WalkOfLength G o o m)))⁻¹ • Measure.count := rfl

/-- Whenever `WalkOfLength G o o m` is finite and nonempty, `uniformWalkMeasure G o m` is a
probability measure. -/
instance instIsProbabilityMeasureUniformWalkMeasure {V : Type*} (G : SimpleGraph V) (o : V)
    (m : ℕ) [Finite (WalkOfLength G o o m)] [Nonempty (WalkOfLength G o o m)] :
    IsProbabilityMeasure (uniformWalkMeasure G o m) := by
  rw [uniformWalkMeasure_def]; infer_instance

/-- The uniform probability measure $\mathbb{P}^{\mathrm{br}}_{N,m}$ on `WalkOfLength G o o m`. -/
noncomputable def bridgeMeasure {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    [Nonempty (WalkOfLength G o o m)] : ProbabilityMeasure (WalkOfLength G o o m) :=
  ⟨uniformWalkMeasure G o m, inferInstance⟩

@[simp, grind =]
theorem coe_bridgeMeasure {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    [Nonempty (WalkOfLength G o o m)] :
    (bridgeMeasure G o m : Measure (WalkOfLength G o o m)) = uniformWalkMeasure G o m := rfl

/-- Unconditional equality between `(uniformWalkMeasure G o m).real E` and `bridgeProb G o m E`. -/
theorem uniformWalkMeasure_real_eq_bridgeProb {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V)
    (m : ℕ) (E : Set (WalkOfLength G o o m)) :
    (uniformWalkMeasure G o m).real E = bridgeProb G o m E := by
  classical
  rw [uniformWalkMeasure_def, bridgeProb_def, Measure.real_def, smul_apply, smul_eq_mul]
  have huniv :
      Measure.count (Set.univ : Set (WalkOfLength G o o m)) = (bridgeCount G o m : ℝ≥0∞) := by
    rw [Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe,
      bridgeCount_def, walkCount_def]
  have hE : Measure.count E = ((Finset.univ.filter (· ∈ E)).card : ℝ≥0∞) := by
    have hfin : E = ↑(Finset.univ.filter (· ∈ E)) := by ext w; simp
    nth_rw 1 [hfin]; rw [Measure.count_apply_finset]
  rw [huniv, hE, ENNReal.toReal_mul]
  by_cases h0 : bridgeCount G o m = 0
  · have hcard0 : (Finset.univ.filter (· ∈ E)).card = 0 := by
      have hle : (Finset.univ.filter (· ∈ E)).card ≤ bridgeCount G o m := Finset.card_filter_le _ _
      omega
    simp [h0, hcard0]
  · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_inv_mul]

/-- The real evaluation of `bridgeMeasure G o m` on any event `E` agrees with `bridgeProb G o m E`.
-/
theorem bridgeProb_eq_measure_real {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    [Nonempty (WalkOfLength G o o m)] (E : Set (WalkOfLength G o o m)) :
    bridgeProb G o m E = (bridgeMeasure G o m : Measure (WalkOfLength G o o m)).real E :=
  (uniformWalkMeasure_real_eq_bridgeProb G o m E).symm

/-- Bochner integration against `bridgeMeasure G o m` agrees with `bridgeExpect G o m f`. -/
theorem bridgeExpect_eq_integral {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    [Nonempty (WalkOfLength G o o m)] (f : WalkOfLength G o o m → ℝ) :
    bridgeExpect G o m f = ∫ w, f w ∂(bridgeMeasure G o m : Measure (WalkOfLength G o o m)) := by
  rw [coe_bridgeMeasure, uniformWalkMeasure_def, integral_smul_measure,
    integral_fintype Integrable.of_finite, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    ENat.toENNReal_coe]
  simp only [count_real_singleton, smul_eq_mul, one_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [bridgeExpect_def, bridgeCount_def, walkCount_def, div_eq_inv_mul]

/-- On a $D$-regular graph with $1 \le D$, the conditional simple-random-walk ratio
$\mathbb{P}_o(E, X_m = o) / u_N(m)$ equals `bridgeProb G o m E` whenever `returnProb G o m ≠ 0`. -/
theorem bridgeProb_eq_div_returnProb {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (hreg : G.IsRegularOfDegree D) (hD : 1 ≤ D) (o : V) (m : ℕ)
    (hret : returnProb G o m ≠ 0) (E : Set (WalkOfLength G o o m)) [DecidablePred (· ∈ E)] :
    bridgeProb G o m E =
      (((Finset.univ.filter (· ∈ E)).card : ℝ) / (D : ℝ) ^ m) / returnProb G o m := by
  have hDm : (0 : ℝ) < (D : ℝ) ^ m := by positivity
  have hbc : (bridgeCount G o m : ℝ) ≠ 0 := by
    rw [returnProb_eq_walkCount_div hreg hD, ← bridgeCount_def] at hret
    exact fun h0 ↦ hret (by simp [h0])
  rw [returnProb_eq_walkCount_div hreg hD, ← bridgeCount_def, bridgeProb_def]
  field_simp [hDm.ne', hbc]

end BridgeSpace

/-! ### 5. Bridge Observables, Range Law, Two-Point Mixture, and Asymptotic Modes -/

section Observables

/-- The finite set $\{X_0, \ldots, X_{m-1}\}$ of vertices visited by `w : WalkOfLength G o o m`
during its first `m` time indices. -/
noncomputable def walkVisitedFinset {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (w : WalkOfLength G o o m) : Finset V := by
  classical exact (Finset.range m).image fun j ↦ w.val.getVert j

@[simp, grind =]
theorem mem_walkVisitedFinset_iff {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (w : WalkOfLength G o o m) (v : V) :
    v ∈ walkVisitedFinset w ↔ ∃ j < m, w.val.getVert j = v := by
  classical simp [walkVisitedFinset]

/-- Number of distinct visited vertices $V_m = |\{X_0, \ldots, X_{m-1}\}|$ of a bridge `w`. -/
noncomputable def bridgeVisitedCard {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (w : WalkOfLength G o o m) : ℕ := (walkVisitedFinset w).card

/-- Definitional expansion of `bridgeVisitedCard`. -/
theorem bridgeVisitedCard_def {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (w : WalkOfLength G o o m) : bridgeVisitedCard w = (walkVisitedFinset w).card := rfl

/-- Upper bound $V_m \le m$ on the number of visited vertices. -/
theorem bridgeVisitedCard_le {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (w : WalkOfLength G o o m) : bridgeVisitedCard w ≤ m := by
  classical simpa [bridgeVisitedCard_def, walkVisitedFinset] using
    Finset.card_image_le (s := Finset.range m) (f := fun j ↦ w.val.getVert j)

/-- Normalized range $W_m = V_m / m$ of a bridge `w : WalkOfLength G o o m`. -/
noncomputable def bridgeNormalizedRange {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (w : WalkOfLength G o o m) : ℝ := (bridgeVisitedCard w : ℝ) / (m : ℝ)

/-- Definitional expansion of `bridgeNormalizedRange`. -/
theorem bridgeNormalizedRange_def {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (w : WalkOfLength G o o m) : bridgeNormalizedRange w = (bridgeVisitedCard w : ℝ) / (m : ℝ) :=
  rfl

/-- Nonnegativity $0 \le W_m$ of the normalized bridge range. -/
theorem bridgeNormalizedRange_nonneg {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (w : WalkOfLength G o o m) : 0 ≤ bridgeNormalizedRange w := by
  rw [bridgeNormalizedRange_def]; positivity

/-- Unit upper bound $W_m \le 1$ on the normalized bridge range, valid for all $m : \mathbb{N}$. -/
theorem bridgeNormalizedRange_le_one {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (w : WalkOfLength G o o m) : bridgeNormalizedRange w ≤ 1 := by
  rw [bridgeNormalizedRange_def]; rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))]
    exact_mod_cast bridgeVisitedCard_le w

/-- Maximum graph distance $H_m = \max_{0 \le j \le m} d_G(o, X_j)$ from `o` along `w`. -/
noncomputable def bridgeMaxDist {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (w : WalkOfLength G o o m) : ℕ :=
  (Finset.range (m + 1)).sup fun j ↦ G.dist o (w.val.getVert j)

/-- Definitional expansion of `bridgeMaxDist`. -/
theorem bridgeMaxDist_def {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (w : WalkOfLength G o o m) :
    bridgeMaxDist w = (Finset.range (m + 1)).sup fun j ↦ G.dist o (w.val.getVert j) := rfl

@[simp, grind =]
theorem bridgeMaxDist_le_iff {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (w : WalkOfLength G o o m) (k : ℕ) :
    bridgeMaxDist w ≤ k ↔ ∀ j ≤ m, G.dist o (w.val.getVert j) ≤ k := by
  rw [bridgeMaxDist_def, Finset.sup_le_iff]
  exact ⟨fun h j hj ↦ h j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)),
    fun h j hj ↦ h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))⟩

/-- Every vertex along `w` up to step `m` is at distance at most `bridgeMaxDist w` from `o`. -/
theorem dist_getVert_le_bridgeMaxDist {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (w : WalkOfLength G o o m) {j : ℕ} (hj : j ≤ m) :
    G.dist o (w.val.getVert j) ≤ bridgeMaxDist w :=
  (bridgeMaxDist_le_iff w (bridgeMaxDist w)).mp le_rfl j hj

/-- Deterministic bridge-height bound $H_m \le \lfloor m / 2 \rfloor$. -/
theorem bridgeMaxDist_le_div_two {V : Type*} {G : SimpleGraph V} {o : V} {m : ℕ}
    (w : WalkOfLength G o o m) : bridgeMaxDist w ≤ m / 2 := by
  rw [bridgeMaxDist_le_iff]; intro j hj
  have h1 : G.dist o (w.val.getVert j) ≤ j :=
    (SimpleGraph.dist_le (w.val.take j)).trans_eq
      (by rw [SimpleGraph.Walk.take_length, w.length_val, Nat.min_eq_left hj])
  have h2 : G.dist o (w.val.getVert j) ≤ m - j :=
    (SimpleGraph.dist_le (w.val.drop j).reverse).trans_eq
      (by rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.drop_length, w.length_val])
  omega

/-- Law of the normalized range $W_m$ on $\mathbb{R}$ under `bridgeMeasure G o m`. -/
noncomputable def rangeLaw {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ) :
    ProbabilityMeasure ℝ := by
  classical exact if h : Nonempty (WalkOfLength G o o m) then
    (@bridgeMeasure V _ G o m h).map bridgeNormalizedRange
  else ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩

/-- Whenever `WalkOfLength G o o m` is nonempty, `rangeLaw G o m` pushes forward `bridgeMeasure`. -/
theorem rangeLaw_eq_map {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    [Nonempty (WalkOfLength G o o m)] :
    rangeLaw G o m = (bridgeMeasure G o m).map bridgeNormalizedRange := by
  simp [rangeLaw, ‹Nonempty (WalkOfLength G o o m)›]

/-- Integrating any continuous function against `rangeLaw G o m` equals `bridgeExpect`. -/
theorem integral_rangeLaw {V : Type*} [Fintype V] (G : SimpleGraph V) (o : V) (m : ℕ)
    [Nonempty (WalkOfLength G o o m)] {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ x, φ x ∂(rangeLaw G o m : Measure ℝ) =
      bridgeExpect G o m (fun w ↦ φ (bridgeNormalizedRange w)) := by
  rw [rangeLaw_eq_map, ProbabilityMeasure.toMeasure_map,
    integral_map Measurable.of_discrete.aemeasurable hφ.aestronglyMeasurable,
    bridgeExpect_eq_integral]

/-- Two-point mixture probability measure $\theta \delta_a + (1 - \theta) \delta_b$ on $\mathbb{R}$
(with $\theta$ clamped to $[0, 1]$ outside the unit interval). -/
noncomputable def mixtureMeasure (a b θ : ℝ) : ProbabilityMeasure ℝ :=
  let p : ℝ := max 0 (min 1 θ)
  ⟨ENNReal.ofReal p • Measure.dirac a + ENNReal.ofReal (1 - p) • Measure.dirac b, by
    refine ⟨?_⟩
    have hp0 : 0 ≤ p := le_max_left 0 _
    have hp1 : p ≤ 1 := max_le zero_le_one (min_le_left 1 θ)
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one,
      ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel, ENNReal.ofReal_one]⟩

/-- For $\theta \in [0, 1]$, coercing `mixtureMeasure a b θ` yields the convex Dirac combination. -/
theorem coe_mixtureMeasure_of_mem_Icc (a b : ℝ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (mixtureMeasure a b θ : Measure ℝ) =
      ENNReal.ofReal θ • Measure.dirac a + ENNReal.ofReal (1 - θ) • Measure.dirac b := by
  have hp : max 0 (min 1 θ) = θ := by rw [min_eq_right h1, max_eq_right h0]
  simp [mixtureMeasure, hp]

/-- Integral of $f : \mathbb{R} \to \mathbb{R}$ against `mixtureMeasure a b θ` for
$\theta \in [0, 1]$. -/
theorem integral_mixtureMeasure (a b : ℝ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂(mixtureMeasure a b θ : Measure ℝ) = θ * f a + (1 - θ) * f b := by
  rw [coe_mixtureMeasure_of_mem_Icc a b h0 h1]
  have hint_a : Integrable f (ENNReal.ofReal θ • Measure.dirac a) :=
    (integrable_dirac (a := a) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint_b : Integrable f (ENNReal.ofReal (1 - θ) • Measure.dirac b) :=
    (integrable_dirac (a := b) (f := f) (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure hint_a hint_b, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal h0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h1), smul_eq_mul, smul_eq_mul]

/-- Tightness at scale $b_i$ (`Z = Θ_ℙ(b)` along filter `l`). -/
def IsThetaProb {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (l : Filter ι) (μ : ∀ i, Measure (Ω i)) (Z : ∀ i, Ω i → ℝ) (b : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ c < C ∧
    ∀ᶠ i in l, 1 - ε ≤ (μ i).real {ω : Ω i | c * b i ≤ Z i ω ∧ Z i ω ≤ C * b i}

/-- Definitional expansion of `IsThetaProb`. -/
theorem isThetaProb_def {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (l : Filter ι) (μ : ∀ i, Measure (Ω i)) (Z : ∀ i, Ω i → ℝ) (b : ι → ℝ) :
    IsThetaProb l μ Z b =
      (∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ c < C ∧
        ∀ᶠ i in l, 1 - ε ≤ (μ i).real {ω : Ω i | c * b i ≤ Z i ω ∧ Z i ω ≤ C * b i}) := rfl

/-- Characterization of `IsThetaProb` under `uniformWalkMeasure` via `bridgeProb`. -/
theorem isThetaProb_uniformWalkMeasure_iff {ι : Type*} {V : ι → Type*} [∀ i, Fintype (V i)]
    (l : Filter ι) (G : ∀ i, SimpleGraph (V i)) (o : ∀ i, V i) (m : ι → ℕ)
    (Z : ∀ i, WalkOfLength (G i) (o i) (o i) (m i) → ℝ) (b : ι → ℝ) :
    IsThetaProb l (fun i ↦ uniformWalkMeasure (G i) (o i) (m i)) Z b ↔
      ∀ ε : ℝ, 0 < ε → ∃ c C : ℝ, 0 < c ∧ c < C ∧
        ∀ᶠ i in l,
          1 - ε ≤ bridgeProb (G i) (o i) (m i) {w | c * b i ≤ Z i w ∧ Z i w ≤ C * b i} := by
  simp only [IsThetaProb, uniformWalkMeasure_real_eq_bridgeProb]

/-- Convergence in probability $Z_i \xrightarrow{\mathbb{P}} c$ along filter `l` under `bridgeProb`.
-/
def TendstoInBridgeProb {ι : Type*} {V : ι → Type*} [∀ i, Fintype (V i)]
    (l : Filter ι) (G : ∀ i, SimpleGraph (V i)) (o : ∀ i, V i) (m : ι → ℕ)
    (Z : ∀ i, WalkOfLength (G i) (o i) (o i) (m i) → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun i ↦ bridgeProb (G i) (o i) (m i) {w | ε ≤ |Z i w - c|}) l (𝓝 0)

/-- Definitional expansion of `TendstoInBridgeProb`. -/
theorem tendstoInBridgeProb_def {ι : Type*} {V : ι → Type*} [∀ i, Fintype (V i)]
    (l : Filter ι) (G : ∀ i, SimpleGraph (V i)) (o : ∀ i, V i) (m : ι → ℕ)
    (Z : ∀ i, WalkOfLength (G i) (o i) (o i) (m i) → ℝ) (c : ℝ) :
    TendstoInBridgeProb l G o m Z c =
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun i ↦ bridgeProb (G i) (o i) (m i) {w | ε ≤ |Z i w - c|}) l (𝓝 0)) := rfl

/-- Second-moment ($L^2$) Markov criterion for `TendstoInBridgeProb`. -/
theorem tendstoInBridgeProb_of_tendsto_sq {ι : Type*} {V : ι → Type*} [∀ i, Fintype (V i)]
    {l : Filter ι} {G : ∀ i, SimpleGraph (V i)} {o : ∀ i, V i} {m : ι → ℕ}
    {Z : ∀ i, WalkOfLength (G i) (o i) (o i) (m i) → ℝ} {c : ℝ}
    (hsq : Tendsto (fun i ↦ bridgeExpect (G i) (o i) (m i) (fun w ↦ (Z i w - c) ^ 2)) l (𝓝 0)) :
    TendstoInBridgeProb l G o m Z c := by
  intro ε hε
  let E : ∀ i, Set (WalkOfLength (G i) (o i) (o i) (m i)) := fun i ↦ {w | ε ≤ |Z i w - c|}
  have hnn : ∀ i, 0 ≤ bridgeProb (G i) (o i) (m i) (E i) := fun i ↦ by
    classical rw [bridgeProb_def]; positivity
  have hmarkov : ∀ i,
      bridgeProb (G i) (o i) (m i) (E i) ≤
        bridgeExpect (G i) (o i) (m i) (fun w ↦ (Z i w - c) ^ 2) / ε ^ 2 := fun i ↦ by
    classical rw [bridgeProb_def, bridgeExpect_def, div_div, mul_comm _ (ε ^ 2)]
    by_cases hbc : bridgeCount (G i) (o i) (m i) = 0
    · simp [hbc]
    · have hbc_pos : (0 : ℝ) < bridgeCount (G i) (o i) (m i) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hbc)
      rw [div_le_div_iff₀ hbc_pos (mul_pos (sq_pos_of_pos hε) hbc_pos)]
      have hsum :
          ((Finset.univ.filter (· ∈ E i)).card : ℝ) * ε ^ 2 ≤
            ∑ w : WalkOfLength (G i) (o i) (o i) (m i), (Z i w - c) ^ 2 := by
        calc
          ((Finset.univ.filter (· ∈ E i)).card : ℝ) * ε ^ 2
              = ∑ _w ∈ Finset.univ.filter (· ∈ E i), ε ^ 2 := by simp
          _ ≤ ∑ w ∈ Finset.univ.filter (· ∈ E i), (Z i w - c) ^ 2 := by
              refine Finset.sum_le_sum fun w hw ↦ ?_
              rw [← sq_abs (Z i w - c)]
              exact pow_le_pow_left₀ hε.le (Finset.mem_filter.mp hw).2 2
          _ ≤ ∑ w : WalkOfLength (G i) (o i) (o i) (m i), (Z i w - c) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      nlinarith
  exact squeeze_zero hnn hmarkov (by simpa using hsq.div_const (ε ^ 2))

end Observables

end Papers.arxiv_2609_35213
