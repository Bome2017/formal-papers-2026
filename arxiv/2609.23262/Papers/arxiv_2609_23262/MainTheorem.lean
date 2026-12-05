module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Gutin, Y. Hao, Y. Zhou, "An
   $O(k\log(n/k))$ Bound on Spanning Bipartite Connectivity", arXiv:2609.23262,
   https://arxiv.org/abs/2609.23262. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2609_23262.PotentialExtraction
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Probabilistic Moment Estimate and Main Spanning Bipartite Connectivity Theorems

This module formalizes under standard Lean axioms the uniform random two-colouring probability
space, conditional expectation factorization and exponential moment estimate (eq. (10)), expected
potential bound (Claim 4.2), quantitative threshold theorem (Theorem 4.1), main explicit bound
(Theorem 1.1), asymptotic $O(k \log(n/k))$ corollary, and concrete non-vacuity checks from
G. Gutin, Y. Hao, and Y. Zhou, *An $O(k\log(n/k))$ Bound on Spanning Bipartite Connectivity*
(`arXiv:2609.23262`).

## Main declarations

* `Papers.arxiv_2609_23262.coloringMeasure` and
  `Papers.arxiv_2609_23262.cond_coloringMeasure_eq_pi`: uniform probability measure on
  independent part-orientation coin flips `↥P.parts → Bool`, together with its product
  factorization when conditioned on the orientation `c i = b` of part `i`.
* `Papers.arxiv_2609_23262.interBichromCount`: random count
  $X_{ij}(c) = |F_i^c \cap E_G(V_i, V_j)|$ of bichromatic attachment edges of part `i` entering
  part `j`.
* `Papers.arxiv_2609_23262.cond_integral_bichrom_eq_prod_cond_integral`,
  `Papers.arxiv_2609_23262.cond_integral_bichrom_le`, and
  `Papers.arxiv_2609_23262.integral_bichrom_le`: conditional independence factorization and
  exponential moment bound $\mathbb{E}[2^{-|F_i^c|/(k - 1)}] \le (3/4)^{|S_i|/(k - 1)}$.
* `Papers.arxiv_2609_23262.integral_potential_lt_one_of_decay` and
  `Papers.arxiv_2609_23262.exists_potential_lt_one_of_decay`: Claim 4.2 establishing
  $\mathbb{E}[\Phi([t])] < 1$ and the existence of a colouring outcome with $\Phi([t]) < 1$.
* `Papers.arxiv_2609_23262.spanningBipartiteConnectivity_le_quantitativeThreshold`: Theorem 4.1,
  giving $f(k, n) \le \min\{n - 1, s(k, n, d)\}$ whenever $2 \le k \le n / 2$, $d \ge 2k$, and
  $d(4/3)^{d/(k - 1)} > n$.
* `Papers.arxiv_2609_23262.spanningBipartiteConnectivity_le_main`: Theorem 1.1 (eq. (1)),
  giving $f(k, n) \le \min\{n - 1, \lfloor 6(k - 1)\log_2(n / (k - 1)) \rfloor\}$ for all
  integers $2 \le k \le n / 2$.
* `Papers.arxiv_2609_23262.spanningBipartiteConnectivity_le_twelve_mul_logb` and
  `Papers.arxiv_2609_23262.spanningBipartiteConnectivity_isBigO`: explicit and
  `Asymptotics.IsBigO` formulations of $f(k, n) = O(k \log(n / k))$.
* `Papers.arxiv_2609_23262.nonvacuity_quantitative_witness` and
  `Papers.arxiv_2609_23262.nonvacuity_graph_witness`: concrete non-vacuity checks verifying
  that the theorem hypotheses hold jointly and yield non-trivial bounds on explicit non-complete,
  non-bipartite graphs.

## Source correspondence

* Section 3 (line 165) and Section 4 (lines 306--313): random colouring space `coloringMeasure`,
  conditional fiber `coloringFiber`, and edge-count variables $X_{ij}(c)$ (`interBichromCount`).
* Section 4, Claim 4.2 (`\label{cl:phi}`, lines 314--341) and eq. (10) (`\label{eq:moment}`,
  lines 321--327): `cond_integral_interBichrom_eq`,
  `cond_integral_bichrom_eq_prod_cond_integral`, `cond_integral_bichrom_le`,
  `integral_bichrom_le`, `integral_potential_le`, `integral_potential_lt_one_of_decay`, and
  `exists_potential_lt_one_of_decay`.
* Section 4, Theorem 4.1 (`\label{thm:quantitative}`, lines 291--344):
  `spanningBipartiteConnectivity_le_quantitativeThreshold`.
* Abstract (line 36--40), Section 1, Theorem 1.1 (`\label{thm:main}`, eq. (1) `\label{eq:main}`,
  lines 64--70), and Section 4 proof (lines 348--396): `spanningBipartiteConnectivity_le_main`,
  `spanningBipartiteConnectivity_le_twelve_mul_logb`, `spanningBipartiteConnectivity_le_mul_log`,
  and `spanningBipartiteConnectivity_isBigO`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_23262

open MeasureTheory ProbabilityTheory

/-! ### Private helper identities -/

private lemma two_rpow_sum {α : Type*} (s : Finset α) (g : α → ℝ) :
    ∏ x ∈ s, (2 : ℝ) ^ (g x) = (2 : ℝ) ^ (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2)]

private lemma three_fourths_rpow_sum {α : Type*} (s : Finset α) (g : α → ℝ) :
    ∏ x ∈ s, (3 / 4 : ℝ) ^ (g x) = (3 / 4 : ℝ) ^ (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
      Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 4)]

/-! ### Random two-colouring probability space and conditional measure -/

/-- Uniform probability measure on part-orientation assignments `c : ↥P.parts → Bool`, modeling
independent fair coin flips reversing the bipartition of each part (and colouring each singleton
red or blue with probability `1 / 2`). -/
noncomputable def coloringMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) : Measure (↥P.parts → Bool) :=
  ProbabilityTheory.uniformOn (Set.univ : Set (↥P.parts → Bool))

/-- Definitional unfolding of `coloringMeasure`. -/
theorem coloringMeasure_def {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) :
    coloringMeasure P = ProbabilityTheory.uniformOn (Set.univ : Set (↥P.parts → Bool)) := by
  rfl

/-- `coloringMeasure P` is a probability measure. -/
instance isProbabilityMeasure_coloringMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) :
    IsProbabilityMeasure (coloringMeasure P) :=
  ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ

/-- Event fixing the orientation coin `c i = b` of part `i`. -/
def coloringFiber {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (i : ↥P.parts) (b : Bool) :
    Set (↥P.parts → Bool) :=
  {c : ↥P.parts → Bool | c i = b}

/-- Definitional unfolding of `coloringFiber`. -/
theorem coloringFiber_def {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (i : ↥P.parts) (b : Bool) :
    coloringFiber P i b = {c : ↥P.parts → Bool | c i = b} := by
  rfl

/-- `coloringFiber P i b` is a measurable event in `↥P.parts → Bool`. -/
theorem measurableSet_coloringFiber {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (i : ↥P.parts) (b : Bool) :
    MeasurableSet (coloringFiber P i b) := by
  change MeasurableSet ((fun c : ↥P.parts → Bool ↦ c i) ⁻¹' ({b} : Set Bool))
  exact (measurable_pi_apply i) (measurableSet_singleton b)

/-- `coloringFiber P i b` is a coordinate box `Set.univ.pi`. -/
theorem coloringFiber_eq_pi {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (i : ↥P.parts) (b : Bool) :
    coloringFiber P i b =
      Set.univ.pi fun j : ↥P.parts ↦ if j = i then ({b} : Set Bool) else Set.univ := by
  classical
  ext c
  simp only [coloringFiber_def, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · intro hci j
    split_ifs with hji
    · subst hji
      exact Set.mem_singleton_iff.mpr hci
    · exact Set.mem_univ _
  · intro h
    have hi := h i
    simp only [↓reduceIte, Set.mem_singleton_iff] at hi
    exact hi

/-- Conditioning `coloringMeasure P` on `c i = b` produces the product measure where coordinate `i`
is concentrated at `b` and all other coordinates `j ≠ i` remain independent uniform coins. -/
theorem cond_coloringMeasure_eq_pi {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (Finset.univ : Finset V)) (i : ↥P.parts) (b : Bool) :
    (coloringMeasure P)[|coloringFiber P i b] =
      Measure.pi fun j : ↥P.parts ↦
        ProbabilityTheory.uniformOn (if j = i then ({b} : Set Bool) else Set.univ) := by
  classical
  have hfin : (Set.univ : Set (↥P.parts → Bool)).Finite := Set.finite_univ
  have hne : Measure.count (Set.univ : Set (↥P.parts → Bool)) ≠ ⊤ :=
    (Measure.count_apply_lt_top.2 hfin).ne
  rw [coloringMeasure_def, ProbabilityTheory.uniformOn,
    ProbabilityTheory.cond_cond_eq_cond_inter' .univ (measurableSet_coloringFiber P i b) hne,
    Set.univ_inter]
  change ProbabilityTheory.uniformOn (coloringFiber P i b) = _
  rw [coloringFiber_eq_pi, ProbabilityTheory.uniformOn_pi]

/-! ### Conditional independence and exponential moment bound (eq. (10)) -/

/-- Random variable $X_{ij}(c) = |F_i^c \cap E_G(V_i, V_j)|$ counting bichromatic attachment edges
of part `i` entering part `j`. -/
noncomputable def interBichromCount {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (i j : ↥P.parts) : ℕ :=
  ((bichromEdges hk hd hP ht hconn c i).filter
    (fun e ↦ ∃ u ∈ i.1, ∃ w ∈ j.1, e = s(u, w))).card

/-- Definitional unfolding of `interBichromCount`. -/
theorem interBichromCount_def {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (i j : ↥P.parts) :
    interBichromCount hk hd hP ht hconn c i j =
      ((bichromEdges hk hd hP ht hconn c i).filter
        (fun e ↦ ∃ u ∈ i.1, ∃ w ∈ j.1, e = s(u, w))).card := by
  rfl

/-- Evaluation of $X_{ij}(c)$ in terms of compatibility counts: $X_{ij}(c) = p_{ij}$ if
`c j = c i` and $q_{ij}$ if `c j ≠ c i`. -/
theorem interBichromCount_eq_ite {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (c : ↥P.parts → Bool) (i j : ↥P.parts) :
    interBichromCount hk hd hP ht hconn c i j =
      if c j = c i then compatCountP hk hd hP ht hconn i j
      else compatCountQ hk hd hP ht hconn i j :=
  card_bichromEdges_filter_part_eq_ite hk hd hP ht hconn c i j

private lemma isProbabilityMeasure_fiberCoord {V : Type*} [Fintype V] [DecidableEq V]
    {P : Finpartition (Finset.univ : Finset V)} (i : ↥P.parts) (b : Bool) (j : ↥P.parts) :
    IsProbabilityMeasure
      (ProbabilityTheory.uniformOn (if j = i then ({b} : Set Bool) else Set.univ)) := by
  refine ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) ?_
  split_ifs
  · exact Set.singleton_nonempty b
  · exact Set.univ_nonempty

private lemma integral_uniformOn_bool_ite (b : Bool) (p q : ℕ) (k : ℕ) :
    ∫ x : Bool,
        (2 : ℝ) ^ (-((if x = b then p else q : ℕ) : ℝ) / ((k : ℝ) - 1))
        ∂ProbabilityTheory.uniformOn (Set.univ : Set Bool) =
      ((2 : ℝ) ^ (-(p : ℝ) / ((k : ℝ) - 1)) + (2 : ℝ) ^ (-(q : ℝ) / ((k : ℝ) - 1))) / 2 := by
  rw [TauCeti.Probability.integral_uniformOn_univ, Fintype.card_bool, Fintype.sum_bool,
    smul_eq_mul]
  cases b <;> norm_num <;> ring

/-- For distinct parts `j ≠ i`, the conditional expectation of $2^{-X_{ij}(c)/(k - 1)}$ given
`c i = b` equals $\frac{1}{2}(2^{-p_{ij}/(k - 1)} + 2^{-q_{ij}/(k - 1)})$. -/
theorem cond_integral_interBichrom_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (i : ↥P.parts) {j : ↥P.parts} (hij : j ≠ i) (b : Bool) :
    ∫ c, (2 : ℝ) ^ (-(interBichromCount hk hd hP ht hconn c i j : ℝ) / ((k : ℝ) - 1))
        ∂(coloringMeasure P)[|coloringFiber P i b] =
      ((2 : ℝ) ^ (-(compatCountP hk hd hP ht hconn i j : ℝ) / ((k : ℝ) - 1)) +
        (2 : ℝ) ^ (-(compatCountQ hk hd hP ht hconn i j : ℝ) / ((k : ℝ) - 1))) / 2 := by
  classical
  let μcond : Measure (↥P.parts → Bool) := (coloringMeasure P)[|coloringFiber P i b]
  have hae : ∀ᵐ c ∂μcond,
      (2 : ℝ) ^ (-(interBichromCount hk hd hP ht hconn c i j : ℝ) / ((k : ℝ) - 1)) =
        (2 : ℝ) ^ (-((if c j = b then compatCountP hk hd hP ht hconn i j
          else compatCountQ hk hd hP ht hconn i j : ℕ) : ℝ) / ((k : ℝ) - 1)) := by
    filter_upwards [ProbabilityTheory.ae_cond_mem (measurableSet_coloringFiber P i b)] with c hc
    have hci : c i = b := hc
    rw [interBichromCount_eq_ite, hci]
  have : ∀ r : ↥P.parts,
      IsProbabilityMeasure
        (ProbabilityTheory.uniformOn (if r = i then ({b} : Set Bool) else Set.univ)) :=
    fun r ↦ isProbabilityMeasure_fiberCoord i b r
  have hpi :
      μcond = Measure.pi fun r : ↥P.parts ↦
        ProbabilityTheory.uniformOn (if r = i then ({b} : Set Bool) else Set.univ) :=
    cond_coloringMeasure_eq_pi P i b
  let g : Bool → ℝ := fun x ↦
    (2 : ℝ) ^ (-((if x = b then compatCountP hk hd hP ht hconn i j
      else compatCountQ hk hd hP ht hconn i j : ℕ) : ℝ) / ((k : ℝ) - 1))
  let h : ↥P.parts → Bool → ℝ := fun r x ↦ if r = j then g x else 1
  have hae' : ∀ᵐ c ∂μcond,
      (2 : ℝ) ^ (-(interBichromCount hk hd hP ht hconn c i j : ℝ) / ((k : ℝ) - 1)) =
        ∏ r : ↥P.parts, h r (c r) := by
    filter_upwards [hae] with c hc
    rw [hc]
    change g (c j) = ∏ r : ↥P.parts, h r (c r)
    rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ h r (c r)) (Finset.mem_univ j)]
    simp [h]
  rw [MeasureTheory.integral_congr_ae hae', hpi, MeasureTheory.integral_fintype_prod_eq_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hrest_int :
      ∏ r ∈ Finset.univ.erase j,
        ∫ x : Bool, h r x
          ∂ProbabilityTheory.uniformOn (if r = i then ({b} : Set Bool) else Set.univ) = 1 := by
    refine Finset.prod_eq_one fun r hr ↦ ?_
    have hrj : r ≠ j := Finset.ne_of_mem_erase hr
    have hprob_r : IsProbabilityMeasure
        (ProbabilityTheory.uniformOn (if r = i then ({b} : Set Bool) else Set.univ)) :=
      this r
    simp only [h, ite_eq_right hrj, MeasureTheory.integral_const, smul_eq_mul, mul_one]
    exact MeasureTheory.probReal_univ
  rw [hrest_int, mul_one]
  simp only [h, ↓reduceIte, ite_eq_right hij]
  exact integral_uniformOn_bool_ite b _ _ k

/-- Conditional product formula for the bichromatic attachment moment: under `c i = b`, the
conditional expectation of $2^{-|F_i^c|/(k - 1)}$ equals the product of the conditional
expectations over $j \ne i$. -/
theorem cond_integral_bichrom_eq_prod_cond_integral {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (i : ↥P.parts) (b : Bool) :
    ∫ c, (2 : ℝ) ^ (-((bichromEdges hk hd hP ht hconn c i).card : ℝ) / ((k : ℝ) - 1))
        ∂(coloringMeasure P)[|coloringFiber P i b] =
      ∏ j ∈ Finset.univ.erase i,
        ∫ c, (2 : ℝ) ^ (-(interBichromCount hk hd hP ht hconn c i j : ℝ) / ((k : ℝ) - 1))
          ∂(coloringMeasure P)[|coloringFiber P i b] := by
  classical
  let μcond : Measure (↥P.parts → Bool) := (coloringMeasure P)[|coloringFiber P i b]
  let f : ↥P.parts → Bool → ℝ := fun j x ↦
    if j = i then 1
    else (2 : ℝ) ^ (-((if x = b then compatCountP hk hd hP ht hconn i j
      else compatCountQ hk hd hP ht hconn i j : ℕ) : ℝ) / ((k : ℝ) - 1))
  have hae : ∀ᵐ c ∂μcond,
      (2 : ℝ) ^ (-((bichromEdges hk hd hP ht hconn c i).card : ℝ) / ((k : ℝ) - 1)) =
        ∏ j : ↥P.parts, f j (c j) := by
    filter_upwards [ProbabilityTheory.ae_cond_mem (measurableSet_coloringFiber P i b)] with c hc
    have hci : c i = b := hc
    have hprod : ∏ j : ↥P.parts, f j (c j) =
        ∏ j ∈ Finset.univ.erase i, f j (c j) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ f j (c j)) (Finset.mem_univ i)]
      simp [f]
    have hpow : ∏ j ∈ Finset.univ.erase i, f j (c j) =
        (2 : ℝ) ^ (∑ j ∈ Finset.univ.erase i,
          (-((if c j = c i then compatCountP hk hd hP ht hconn i j
            else compatCountQ hk hd hP ht hconn i j : ℕ) : ℝ) / ((k : ℝ) - 1))) := by
      rw [← two_rpow_sum]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [f, hji, hci]
    have hsum :
        (∑ j ∈ Finset.univ.erase i,
          (-((if c j = c i then compatCountP hk hd hP ht hconn i j
            else compatCountQ hk hd hP ht hconn i j : ℕ) : ℝ) / ((k : ℝ) - 1))) =
          -((bichromEdges hk hd hP ht hconn c i).card : ℝ) / ((k : ℝ) - 1) := by
      simp only [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
      rw [card_bichromEdges_eq_sum_ite]
      push_cast
      rfl
    rw [hprod, hpow, hsum]
  have : ∀ r : ↥P.parts,
      IsProbabilityMeasure
        (ProbabilityTheory.uniformOn (if r = i then ({b} : Set Bool) else Set.univ)) :=
    fun r ↦ isProbabilityMeasure_fiberCoord i b r
  have hpi :
      μcond = Measure.pi fun r : ↥P.parts ↦
        ProbabilityTheory.uniformOn (if r = i then ({b} : Set Bool) else Set.univ) :=
    cond_coloringMeasure_eq_pi P i b
  rw [MeasureTheory.integral_congr_ae hae, hpi, MeasureTheory.integral_fintype_prod_eq_prod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi_one :
      (∫ x : Bool, f i x
        ∂ProbabilityTheory.uniformOn (if i = i then ({b} : Set Bool) else Set.univ)) = 1 := by
    have : IsProbabilityMeasure (ProbabilityTheory.uniformOn ({b} : Set Bool)) :=
      ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.finite_singleton b)
        (Set.singleton_nonempty b)
    simp only [f, ↓reduceIte, MeasureTheory.integral_const, smul_eq_mul, mul_one]
    exact MeasureTheory.probReal_univ
  rw [hi_one, one_mul]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  rw [cond_integral_interBichrom_eq hk hd hP ht hconn i hji b]
  simp only [f, ite_eq_right hji]
  exact integral_uniformOn_bool_ite b _ _ k

/-- Explicit product formula for the conditional exponential moment given `c i = b`. -/
theorem cond_integral_bichrom_eq_prod {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (i : ↥P.parts) (b : Bool) :
    ∫ c, (2 : ℝ) ^ (-((bichromEdges hk hd hP ht hconn c i).card : ℝ) / ((k : ℝ) - 1))
        ∂(coloringMeasure P)[|coloringFiber P i b] =
      ∏ j ∈ Finset.univ.erase i,
        ((2 : ℝ) ^ (-(compatCountP hk hd hP ht hconn i j : ℝ) / ((k : ℝ) - 1)) +
          (2 : ℝ) ^ (-(compatCountQ hk hd hP ht hconn i j : ℝ) / ((k : ℝ) - 1))) / 2 := by
  rw [cond_integral_bichrom_eq_prod_cond_integral hk hd hP ht hconn i b]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  exact cond_integral_interBichrom_eq hk hd hP ht hconn i (Finset.ne_of_mem_erase hj) b

/-- Conditional exponential moment bound: for every part `i` and orientation `b`,
$$\mathbb{E}\left[2^{-|F_i^c| / (k - 1)} \mid c(i) = b\right] \le (3 / 4)^{|S_i| / (k - 1)}.$$ -/
theorem cond_integral_bichrom_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (i : ↥P.parts) (b : Bool) :
    ∫ c, (2 : ℝ) ^ (-((bichromEdges hk hd hP ht hconn c i).card : ℝ) / ((k : ℝ) - 1))
        ∂(coloringMeasure P)[|coloringFiber P i b] ≤
      (3 / 4 : ℝ) ^ (((attachmentEdges hk hd hP ht hconn i).card : ℝ) / ((k : ℝ) - 1)) := by
  rw [cond_integral_bichrom_eq_prod hk hd hP ht hconn i b]
  have hprod_le :
      (∏ j ∈ Finset.univ.erase i,
        ((2 : ℝ) ^ (-(compatCountP hk hd hP ht hconn i j : ℝ) / ((k : ℝ) - 1)) +
          (2 : ℝ) ^ (-(compatCountQ hk hd hP ht hconn i j : ℝ) / ((k : ℝ) - 1))) / 2) ≤
        ∏ j ∈ Finset.univ.erase i,
          (3 / 4 : ℝ) ^ (((compatCountP hk hd hP ht hconn i j : ℝ) +
            (compatCountQ hk hd hP ht hconn i j : ℝ)) / ((k : ℝ) - 1)) := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    exact dyadic_pair_nat_moment_le hk
      (compatCountP_le_sub_one hk hd hP ht hconn hij)
      (compatCountQ_le_sub_one hk hd hP ht hconn hij)
  refine hprod_le.trans_eq ?_
  rw [three_fourths_rpow_sum]
  congr 1
  rw [← Finset.sum_div, ← sum_compatCount_eq_card_attachmentEdges hk hd hP ht hconn i]
  push_cast
  rfl

/-- Unconditional exponential moment bound: for every part `i`,
$$\mathbb{E}\left[2^{-|F_i^c| / (k - 1)}\right] \le (3 / 4)^{|S_i| / (k - 1)}.$$ -/
theorem integral_bichrom_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (i : ↥P.parts) :
    ∫ c, (2 : ℝ) ^ (-((bichromEdges hk hd hP ht hconn c i).card : ℝ) / ((k : ℝ) - 1))
        ∂coloringMeasure P ≤
      (3 / 4 : ℝ) ^ (((attachmentEdges hk hd hP ht hconn i).card : ℝ) / ((k : ℝ) - 1)) := by
  let f : (↥P.parts → Bool) → ℝ := fun c ↦
    (2 : ℝ) ^ (-((bichromEdges hk hd hP ht hconn c i).card : ℝ) / ((k : ℝ) - 1))
  let X : (↥P.parts → Bool) → Bool := fun c ↦ c i
  have hdecomp :
      ∑ b : Bool, (coloringMeasure P (X ⁻¹' {b})) • (coloringMeasure P)[|X ← b] =
        coloringMeasure P :=
    ProbabilityTheory.sum_meas_smul_cond_fiber (X := X) (measurable_of_finite X) (coloringMeasure P)
  have hsum_int :
      ∫ c, f c ∂coloringMeasure P =
        ∑ b : Bool, (coloringMeasure P (X ⁻¹' {b})).toReal *
          ∫ c, f c ∂(coloringMeasure P)[|X ← b] := by
    conv_lhs => rw [← hdecomp]
    rw [MeasureTheory.integral_finsetSum_measure
      (fun _ _ ↦ MeasureTheory.Integrable.smul_measure
        MeasureTheory.Integrable.of_finite (measure_ne_top _ _))]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [MeasureTheory.integral_smul_measure, smul_eq_mul]
  have hsum_weights : ∑ b : Bool, (coloringMeasure P (X ⁻¹' {b})).toReal = 1 := by
    have hdisj :
        Set.PairwiseDisjoint (Finset.univ : Finset Bool) (fun b ↦ X ⁻¹' ({b} : Set Bool)) := by
      intro b₁ _ b₂ _ hb
      rw [Function.onFun, Set.disjoint_left]
      intro c hc₁ hc₂
      exact hb (hc₁.symm.trans hc₂)
    have hunion : ⋃ b ∈ (Finset.univ : Finset Bool), X ⁻¹' ({b} : Set Bool) = Set.univ := by
      ext c
      simp
    have hmeas_sum : ∑ b : Bool, coloringMeasure P (X ⁻¹' {b}) = 1 := by
      rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_coloringFiber P i _),
        hunion, measure_univ]
    have hne_top : ∀ b ∈ (Finset.univ : Finset Bool), coloringMeasure P (X ⁻¹' {b}) ≠ ⊤ :=
      fun _ _ ↦ measure_ne_top _ _
    have htoReal := congrArg ENNReal.toReal hmeas_sum
    rw [ENNReal.toReal_sum hne_top, ENNReal.toReal_one] at htoReal
    exact htoReal
  rw [hsum_int]
  calc
    ∑ b : Bool, (coloringMeasure P (X ⁻¹' {b})).toReal *
        ∫ c, f c ∂(coloringMeasure P)[|X ← b]
      ≤ ∑ b : Bool, (coloringMeasure P (X ⁻¹' {b})).toReal *
          (3 / 4 : ℝ) ^ (((attachmentEdges hk hd hP ht hconn i).card : ℝ) / ((k : ℝ) - 1)) := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            exact mul_le_mul_of_nonneg_left
              (cond_integral_bichrom_le hk hd hP ht hconn i b) ENNReal.toReal_nonneg
    _ = (∑ b : Bool, (coloringMeasure P (X ⁻¹' {b})).toReal) *
          (3 / 4 : ℝ) ^ (((attachmentEdges hk hd hP ht hconn i).card : ℝ) / ((k : ℝ) - 1)) := by
            rw [← Finset.sum_mul]
    _ = (3 / 4 : ℝ) ^ (((attachmentEdges hk hd hP ht hconn i).card : ℝ) / ((k : ℝ) - 1)) := by
            rw [hsum_weights, one_mul]

/-! ### Expected potential bound (Claim 4.2) -/

/-- Upper bound on the expected full potential $\mathbb{E}[\Phi([t])]$ in terms of the counts
$a$ of non-singleton parts and $b$ of singleton parts when $G$ is $s$-vertex-connected. -/
theorem integral_potential_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d s : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (hs : G.IsVertexConnected s) :
    ∫ c, potential hk hd hP ht hconn c Finset.univ ∂coloringMeasure P ≤
      ((Finset.univ.filter (fun i : ↥P.parts ↦ 1 < i.1.card)).card : ℝ) *
          (3 / 4 : ℝ) ^ ((d : ℝ) / ((k : ℝ) - 1)) +
        singletonWeight k d *
          ((Finset.univ.filter (fun i : ↥P.parts ↦ i.1.card = 1)).card : ℝ) *
          (3 / 4 : ℝ) ^ ((s : ℝ) / ((k : ℝ) - 1)) := by
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hpot_eq :
      (fun c : ↥P.parts → Bool ↦ potential hk hd hP ht hconn c Finset.univ) =
        fun c ↦ ∑ i : ↥P.parts, partWeight k d i *
          (2 : ℝ) ^ (-((bichromEdges hk hd hP ht hconn c i).card : ℝ) / ((k : ℝ) - 1)) := by
    ext c
    exact potential_univ hk hd hP ht hconn c
  rw [hpot_eq, MeasureTheory.integral_finsetSum _ (fun _ _ ↦ MeasureTheory.Integrable.of_finite)]
  have hsum_le :
      (∑ i : ↥P.parts,
        ∫ c, partWeight k d i *
          (2 : ℝ) ^ (-((bichromEdges hk hd hP ht hconn c i).card : ℝ) / ((k : ℝ) - 1))
          ∂coloringMeasure P) ≤
        ∑ i : ↥P.parts, partWeight k d i *
          (3 / 4 : ℝ) ^ (((attachmentEdges hk hd hP ht hconn i).card : ℝ) / ((k : ℝ) - 1)) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_bichrom_le hk hd hP ht hconn i)
      (partWeight_nonneg hk d i)
  refine hsum_le.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ↥P.parts ↦ 1 < i.1.card)]
  have hfilt :
      (Finset.univ.filter fun i : ↥P.parts ↦ ¬ 1 < i.1.card) =
        Finset.univ.filter (fun i : ↥P.parts ↦ i.1.card = 1) := by
    refine Finset.filter_congr fun i _ ↦ ?_
    have hge : 1 ≤ i.1.card := one_le_card_part P i
    omega
  rw [hfilt]
  refine add_le_add ?_ ?_
  · have hA :
        ∑ i ∈ Finset.univ.filter (fun i : ↥P.parts ↦ 1 < i.1.card),
          partWeight k d i *
            (3 / 4 : ℝ) ^ (((attachmentEdges hk hd hP ht hconn i).card : ℝ) / ((k : ℝ) - 1)) =
          ∑ _i ∈ Finset.univ.filter (fun i : ↥P.parts ↦ 1 < i.1.card),
            (3 / 4 : ℝ) ^ ((d : ℝ) / ((k : ℝ) - 1)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi1 : 1 < i.1.card := (Finset.mem_filter.mp hi).2
      rw [partWeight_of_one_lt k d hi1, one_mul,
        card_attachmentEdges_of_one_lt hk hd hP ht hconn hi1]
    rw [hA, Finset.sum_const, nsmul_eq_mul]
  · have hB :
        ∑ i ∈ Finset.univ.filter (fun i : ↥P.parts ↦ i.1.card = 1),
          partWeight k d i *
            (3 / 4 : ℝ) ^ (((attachmentEdges hk hd hP ht hconn i).card : ℝ) / ((k : ℝ) - 1)) ≤
          ∑ _i ∈ Finset.univ.filter (fun i : ↥P.parts ↦ i.1.card = 1),
            singletonWeight k d * (3 / 4 : ℝ) ^ ((s : ℝ) / ((k : ℝ) - 1)) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi1 : i.1.card = 1 := (Finset.mem_filter.mp hi).2
      rw [partWeight_of_card_eq_one k d hi1]
      refine mul_le_mul_of_nonneg_left ?_ (singletonWeight_pos hk).le
      have hs_le := le_card_attachmentEdges_of_card_eq_one hk hd hP ht hconn hs hi1
      have hexp_le : (s : ℝ) / ((k : ℝ) - 1) ≤
          ((attachmentEdges hk hd hP ht hconn i).card : ℝ) / ((k : ℝ) - 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hs_le) hk1_pos.le
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_le
    refine hB.trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    ring

/-- **Expected potential bound**: under the quantitative decay conditions for `(k, |V|, d, s)`,
the expected potential satisfies $\mathbb{E}[\Phi([t])] < 1$. -/
theorem integral_potential_lt_one_of_decay {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d s : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (hs : G.IsVertexConnected s) (hn : 1 ≤ Fintype.card V)
    (hd_cond : (Fintype.card V : ℝ) < (d : ℝ) * (4 / 3 : ℝ) ^ ((d : ℝ) / ((k : ℝ) - 1)))
    (hs_cond : singletonWeight k d * (3 / 4 : ℝ) ^ ((s : ℝ) / ((k : ℝ) - 1)) <
      1 / (Fintype.card V : ℝ)) :
    ∫ c, potential hk hd hP ht hconn c Finset.univ ∂coloringMeasure P < 1 := by
  let A : Finset ↥P.parts := Finset.univ.filter fun i : ↥P.parts ↦ 1 < i.1.card
  let B : Finset ↥P.parts := Finset.univ.filter fun i : ↥P.parts ↦ i.1.card = 1
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have h1 := (Finset.mem_filter.mp hiA).2
    have h2 := (Finset.mem_filter.mp hiB).2
    omega
  have hunion : A ∪ B = Finset.univ := by
    ext i
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hge : 1 ≤ i.1.card := one_le_card_part P i
    exact iff_true_intro (by omega)
  have hparts_sum : A.card + B.card = P.parts.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_coe]
  have had_le : A.card * d + B.card ≤ Fintype.card V := by
    have hA_le : A.card * d ≤ ∑ i ∈ A, i.1.card := by
      calc
        A.card * d = ∑ _i ∈ A, d := (Finset.sum_const d).symm
        _ ≤ ∑ i ∈ A, i.1.card := Finset.sum_le_sum fun i hi ↦
              card_part_ge_of_one_lt hP.1 (Finset.mem_filter.mp hi).2
    have hB_eq : B.card = ∑ i ∈ B, i.1.card := by
      calc
        B.card = ∑ _i ∈ B, (1 : ℕ) := by simp
        _ = ∑ i ∈ B, i.1.card :=
              Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2.symm
    have htot := sum_card_parts_eq_card P
    rw [← hunion, Finset.sum_union hdisj] at htot
    omega
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hn
  have h34_lt : (3 / 4 : ℝ) ^ ((d : ℝ) / ((k : ℝ) - 1)) < (d : ℝ) / (Fintype.card V : ℝ) := by
    have h43_pos : (0 : ℝ) < (4 / 3 : ℝ) ^ ((d : ℝ) / ((k : ℝ) - 1)) := by positivity
    have hinv : (3 / 4 : ℝ) ^ ((d : ℝ) / ((k : ℝ) - 1)) =
        ((4 / 3 : ℝ) ^ ((d : ℝ) / ((k : ℝ) - 1)))⁻¹ := by
      rw [← Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4 / 3)]
      norm_num
    rw [hinv, ← one_div, div_lt_div_iff₀ h43_pos hn_pos, one_mul]
    linarith
  have hbase := integral_potential_le hk hd hP ht hconn hs
  have had_real : (A.card : ℝ) * (d : ℝ) + (B.card : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast had_le
  have hfrac_le :
      ((A.card : ℝ) * (d : ℝ) + (B.card : ℝ)) / (Fintype.card V : ℝ) ≤ 1 :=
    (div_le_one hn_pos).mpr had_real
  have hlt_frac :
      (A.card : ℝ) * (3 / 4 : ℝ) ^ ((d : ℝ) / ((k : ℝ) - 1)) +
        singletonWeight k d * (B.card : ℝ) * (3 / 4 : ℝ) ^ ((s : ℝ) / ((k : ℝ) - 1)) <
      ((A.card : ℝ) * (d : ℝ) + (B.card : ℝ)) / (Fintype.card V : ℝ) := by
    have hB_le :
        singletonWeight k d * (B.card : ℝ) * (3 / 4 : ℝ) ^ ((s : ℝ) / ((k : ℝ) - 1)) ≤
          (B.card : ℝ) / (Fintype.card V : ℝ) := by
      calc
        singletonWeight k d * (B.card : ℝ) * (3 / 4 : ℝ) ^ ((s : ℝ) / ((k : ℝ) - 1))
          = (B.card : ℝ) * (singletonWeight k d * (3 / 4 : ℝ) ^ ((s : ℝ) / ((k : ℝ) - 1))) := by
              ring
        _ ≤ (B.card : ℝ) * (1 / (Fintype.card V : ℝ)) :=
              mul_le_mul_of_nonneg_left hs_cond.le (Nat.cast_nonneg _)
        _ = (B.card : ℝ) / (Fintype.card V : ℝ) := by ring
    have hA_le :
        (A.card : ℝ) * (3 / 4 : ℝ) ^ ((d : ℝ) / ((k : ℝ) - 1)) ≤
          (A.card : ℝ) * (d : ℝ) / (Fintype.card V : ℝ) := by
      calc
        (A.card : ℝ) * (3 / 4 : ℝ) ^ ((d : ℝ) / ((k : ℝ) - 1))
          ≤ (A.card : ℝ) * ((d : ℝ) / (Fintype.card V : ℝ)) :=
              mul_le_mul_of_nonneg_left h34_lt.le (Nat.cast_nonneg _)
        _ = (A.card : ℝ) * (d : ℝ) / (Fintype.card V : ℝ) := by ring
    rw [add_div]
    rcases Nat.eq_zero_or_pos A.card with hA0 | hApos
    · have hBpos : 0 < B.card := by omega
      have hB_lt :
          singletonWeight k d * (B.card : ℝ) * (3 / 4 : ℝ) ^ ((s : ℝ) / ((k : ℝ) - 1)) <
            (B.card : ℝ) / (Fintype.card V : ℝ) := by
        have hB_pos_r : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hBpos
        calc
          singletonWeight k d * (B.card : ℝ) * (3 / 4 : ℝ) ^ ((s : ℝ) / ((k : ℝ) - 1))
            = (B.card : ℝ) * (singletonWeight k d * (3 / 4 : ℝ) ^ ((s : ℝ) / ((k : ℝ) - 1))) := by
                ring
          _ < (B.card : ℝ) * (1 / (Fintype.card V : ℝ)) :=
                mul_lt_mul_of_pos_left hs_cond hB_pos_r
          _ = (B.card : ℝ) / (Fintype.card V : ℝ) := by ring
      linarith
    · have hA_pos_r : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hApos
      have hA_lt :
          (A.card : ℝ) * (3 / 4 : ℝ) ^ ((d : ℝ) / ((k : ℝ) - 1)) <
            (A.card : ℝ) * (d : ℝ) / (Fintype.card V : ℝ) := by
        calc
          (A.card : ℝ) * (3 / 4 : ℝ) ^ ((d : ℝ) / ((k : ℝ) - 1))
            < (A.card : ℝ) * ((d : ℝ) / (Fintype.card V : ℝ)) :=
                mul_lt_mul_of_pos_left h34_lt hA_pos_r
          _ = (A.card : ℝ) * (d : ℝ) / (Fintype.card V : ℝ) := by ring
      linarith
  exact hbase.trans_lt (hlt_frac.trans_le hfrac_le)

/-- Probabilistic conclusion from the expected potential estimate: there exists a deterministic
two-colouring outcome `c : ↥P.parts → Bool` satisfying `potential ... c Finset.univ < 1`. -/
theorem exists_potential_lt_one_of_decay {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k d s : ℕ} {P : Finpartition (Finset.univ : Finset V)}
    (hk : 2 ≤ k) (hd : 2 * k ≤ d) (hP : IsMinAdmissiblePartition G k d P)
    (ht : 2 ≤ P.parts.card) (hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ))
    (hs : G.IsVertexConnected s) (hn : 1 ≤ Fintype.card V)
    (hd_cond : (Fintype.card V : ℝ) < (d : ℝ) * (4 / 3 : ℝ) ^ ((d : ℝ) / ((k : ℝ) - 1)))
    (hs_cond : singletonWeight k d * (3 / 4 : ℝ) ^ ((s : ℝ) / ((k : ℝ) - 1)) <
      1 / (Fintype.card V : ℝ)) :
    ∃ c : ↥P.parts → Bool, potential hk hd hP ht hconn c Finset.univ < 1 := by
  have hlt :=
    integral_potential_lt_one_of_decay hk hd hP ht hconn hs hn hd_cond hs_cond
  by_contra! hall
  have hge : (1 : ℝ) ≤ ∫ c, potential hk hd hP ht hconn c Finset.univ ∂coloringMeasure P := by
    have hconst : (1 : ℝ) = ∫ _c : ↥P.parts → Bool, (1 : ℝ) ∂coloringMeasure P := by
      simp [MeasureTheory.integral_const, MeasureTheory.probReal_univ]
    rw [hconst]
    exact MeasureTheory.integral_mono
      (MeasureTheory.integrable_const (1 : ℝ)) MeasureTheory.Integrable.of_finite hall
  linarith

/-! ### Main theorems (Theorem 4.1, Theorem 1.1, and $O(k \log(n / k))$ bound) -/

/-- **Quantitative spanning bipartite connectivity threshold**: for integers $2 \le k \le n / 2$
and $d \ge 2k$ satisfying $d(4/3)^{d / (k - 1)} > n$,
$$f(k, n) \le \min\left\{n - 1,\, \max\left\{d + 2k - 3,\,
\lfloor (k - 1)\log_{4/3}(n\omega(k, d)) \rfloor + 1\right\}\right\}.$$ -/
theorem spanningBipartiteConnectivity_le_quantitativeThreshold {k n d : ℕ}
    (hk : 2 ≤ k) (hn : 2 * k ≤ n) (hd : 2 * k ≤ d)
    (hd_cond : (n : ℝ) < (d : ℝ) * (4 / 3 : ℝ) ^ ((d : ℝ) / ((k : ℝ) - 1))) :
    spanningBipartiteConnectivity k n ≤ min (n - 1) (quantitativeThreshold k n d) := by
  let s : ℕ := quantitativeThreshold k n d
  by_cases hs_ge : n - 1 ≤ s
  · rw [min_eq_left hs_ge]
    exact spanningBipartiteConnectivity_le_sub_one (by omega) hn
  · have hs_lt : s < n - 1 := Nat.lt_of_not_ge hs_ge
    rw [min_eq_right hs_lt.le, spanningBipartiteConnectivity_le_iff]
    intro G hGs
    have hd_lt_n : d < n := by
      have hleft := le_quantitativeThreshold_left k n d
      change d + 2 * k - 3 ≤ s at hleft
      omega
    have hconn : G.IsVertexConnected (d + 2 * k - 3 : ℕ) :=
      hGs.anti (Nat.cast_le.mpr (le_quantitativeThreshold_left k n d))
    obtain ⟨P, hP⟩ := exists_isMinAdmissiblePartition G k d
    by_cases ht : 2 ≤ P.parts.card
    · exfalso
      have hs_cond := quantitativeThreshold_singleton_decay (d := d) hk (by omega : 1 ≤ n)
      have hs_cond' :
          singletonWeight k d * (3 / 4 : ℝ) ^ ((s : ℝ) / ((k : ℝ) - 1)) <
            1 / (Fintype.card (Fin n) : ℝ) := by
        simpa only [Fintype.card_fin] using hs_cond
      rw [← Fintype.card_fin n] at hd_cond
      obtain ⟨c, hc⟩ := exists_potential_lt_one_of_decay hk hd hP ht hconn hGs
        (by rw [Fintype.card_fin]; omega) hd_cond hs_cond'
      have hd_univ : d ≤ (partUnion (Finset.univ : Finset ↥P.parts)).card := by
        rw [card_partUnion_univ, Fintype.card_fin]
        exact hd_lt_n.le
      obtain ⟨W, hW2, hdW, hspan⟩ :=
        exists_hasSpanningBipartiteKConnected_of_potential_lt_one hk hd hP ht hconn c hd_univ hc
      rw [partUnion_def] at hdW hspan
      exact not_hasSpanningBipartiteKConnected_biUnion_of_isMinAdmissiblePartition hP hW2 hdW hspan
    · have hpos_parts : 1 ≤ P.parts.card :=
        Nat.succ_le_of_lt (Finset.card_pos.mpr
          ⟨(partOf P ⟨0, by omega⟩).1, (partOf P ⟨0, by omega⟩).2⟩)
      have hcard1 : P.parts.card = 1 := by omega
      obtain ⟨U, hU⟩ := Finset.card_eq_one.mp hcard1
      have hUmem : U ∈ P.parts := by rw [hU]; exact Finset.mem_singleton_self U
      have hU_eq : U = Finset.univ := by
        have hb := biUnion_univ_parts P
        ext x
        constructor
        · intro _
          exact Finset.mem_univ x
        · intro hx
          rw [← hb, Finset.mem_biUnion] at hx
          obtain ⟨i, -, hxi⟩ := hx
          have hiU : i.1 = U := Finset.mem_singleton.mp (hU ▸ i.2)
          exact hiU ▸ hxi
      have hU_gt : 1 < U.card := by rw [hU_eq, Finset.card_univ, Fintype.card_fin]; omega
      have hspanU : HasSpanningBipartiteKConnected (G.induce (U : Set (Fin n))) k :=
        ((hP.1 U hUmem).resolve_left (by omega)).2
      rw [hU_eq, Finset.coe_univ] at hspanU
      let e : G.induce (Set.univ : Set (Fin n)) ≃g G :=
        { toFun x := x.1
          invFun x := ⟨x, Set.mem_univ x⟩
          left_inv _ := rfl
          right_inv _ := rfl
          map_rel_iff' := Iff.rfl }
      exact (hasSpanningBipartiteKConnected_congr e).mp hspanU

/-- **Main spanning bipartite connectivity bound**: for all integers $2 \le k \le n / 2$,
$$f(k, n) \le \min\left\{n - 1,\,
\left\lfloor 6(k - 1)\log_2\frac{n}{k - 1} \right\rfloor\right\}.$$ -/
theorem spanningBipartiteConnectivity_le_main {k n : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) :
    spanningBipartiteConnectivity k n ≤
      min (n - 1) ⌊6 * ((k : ℝ) - 1) * Real.logb 2 ((n : ℝ) / ((k : ℝ) - 1))⌋₊ := by
  have hquant := spanningBipartiteConnectivity_le_quantitativeThreshold hk hn
    (two_mul_le_explicitPartThreshold hk hn) (explicitPartThreshold_cond hk hn)
  exact hquant.trans (min_le_min_left (n - 1) (quantitativeThreshold_le_floor_six_mul_logb hk hn))

/-- Explicit $12 k \log_2(n / k)$ upper bound for all integers $2 \le k \le n / 2$. -/
theorem spanningBipartiteConnectivity_le_twelve_mul_logb {k n : ℕ}
    (hk : 2 ≤ k) (hn : 2 * k ≤ n) :
    (spanningBipartiteConnectivity k n : ℝ) ≤
      12 * (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_real : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hnk_ge_two : 2 ≤ (n : ℝ) / (k : ℝ) := (le_div_iff₀ hk_pos).mpr hn_real
  have hnk_pos : 0 < (n : ℝ) / (k : ℝ) := by linarith
  have hratio_le : (n : ℝ) / ((k : ℝ) - 1) ≤ ((n : ℝ) / (k : ℝ)) ^ 2 := by
    have h1 : (k : ℝ) ≤ 2 * ((k : ℝ) - 1) := by linarith
    calc
      (n : ℝ) / ((k : ℝ) - 1)
        = ((n : ℝ) / (k : ℝ)) * ((k : ℝ) / ((k : ℝ) - 1)) := by field_simp [hk_pos.ne', hk1_pos.ne']
      _ ≤ ((n : ℝ) / (k : ℝ)) * 2 := by
            refine mul_le_mul_of_nonneg_left ((div_le_iff₀ hk1_pos).mpr h1) hnk_pos.le
      _ ≤ ((n : ℝ) / (k : ℝ)) * ((n : ℝ) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hnk_ge_two hnk_pos.le
      _ = ((n : ℝ) / (k : ℝ)) ^ 2 := (sq _).symm
  have hlog_le :
      Real.logb 2 ((n : ℝ) / ((k : ℝ) - 1)) ≤ 2 * Real.logb 2 ((n : ℝ) / (k : ℝ)) := by
    have hmono :=
      Real.logb_le_logb_of_le (b := 2) (by norm_num) (div_pos (by linarith) hk1_pos) hratio_le
    rwa [Real.logb_pow, Nat.cast_ofNat] at hmono
  have hlog_nonneg : 0 ≤ Real.logb 2 ((n : ℝ) / (k : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hlogb1 : 0 ≤ Real.logb 2 ((n : ℝ) / ((k : ℝ) - 1)) := by
    have hge1 : 1 ≤ (n : ℝ) / ((k : ℝ) - 1) := by
      rw [one_le_div hk1_pos]
      linarith
    exact Real.logb_nonneg (by norm_num) hge1
  have hmain := (spanningBipartiteConnectivity_le_main hk hn).trans (min_le_right _ _)
  have hfloor :
      (spanningBipartiteConnectivity k n : ℝ) ≤
        6 * ((k : ℝ) - 1) * Real.logb 2 ((n : ℝ) / ((k : ℝ) - 1)) := by
    have hle :
        ((spanningBipartiteConnectivity k n : ℝ)) ≤
          (⌊6 * ((k : ℝ) - 1) * Real.logb 2 ((n : ℝ) / ((k : ℝ) - 1))⌋₊ : ℝ) := by
      exact_mod_cast hmain
    have hexp_nonneg : 0 ≤ 6 * ((k : ℝ) - 1) * Real.logb 2 ((n : ℝ) / ((k : ℝ) - 1)) :=
      mul_nonneg (mul_nonneg (by norm_num) hk1_pos.le) hlogb1
    exact hle.trans (Nat.floor_le hexp_nonneg)
  calc
    (spanningBipartiteConnectivity k n : ℝ)
      ≤ 6 * ((k : ℝ) - 1) * Real.logb 2 ((n : ℝ) / ((k : ℝ) - 1)) := hfloor
    _ ≤ 6 * (k : ℝ) * (2 * Real.logb 2 ((n : ℝ) / (k : ℝ))) := by
          have hk1_nonneg : 0 ≤ (k : ℝ) - 1 := hk1_pos.le
          gcongr
          linarith
    _ = 12 * (k : ℝ) * Real.logb 2 ((n : ℝ) / (k : ℝ)) := by ring

/-- Explicit natural-logarithm upper bound
$f(k, n) \le \frac{12}{\ln 2} k \ln(n / k)$ for all $2 \le k \le n / 2$. -/
theorem spanningBipartiteConnectivity_le_mul_log {k n : ℕ} (hk : 2 ≤ k) (hn : 2 * k ≤ n) :
    (spanningBipartiteConnectivity k n : ℝ) ≤
      (12 / Real.log 2) * ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) := by
  have h := spanningBipartiteConnectivity_le_twelve_mul_logb hk hn
  rwa [← Real.log_div_log,
    show 12 * (k : ℝ) * (Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2) =
      (12 / Real.log 2) * ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ))) by ring] at h

/-- **Asymptotic logarithmic upper bound**:
$f(k, n) = O(k \log(n / k))$ uniformly across all pairs $(k, n)$ satisfying $2 \le k \le n / 2$. -/
theorem spanningBipartiteConnectivity_isBigO :
    (fun p : ℕ × ℕ ↦ (spanningBipartiteConnectivity p.1 p.2 : ℝ))
      =O[Filter.principal {p : ℕ × ℕ | 2 ≤ p.1 ∧ 2 * p.1 ≤ p.2}]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * Real.log ((p.2 : ℝ) / (p.1 : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound (12 / Real.log 2) ?_
  rw [Filter.eventually_principal]
  intro ⟨k, n⟩ ⟨hk, hn⟩
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_real : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnk_ge_two : 2 ≤ (n : ℝ) / (k : ℝ) := (le_div_iff₀ (by linarith)).mpr hn_real
  have hlog_nonneg : 0 ≤ Real.log ((n : ℝ) / (k : ℝ)) := Real.log_nonneg (by linarith)
  have hrhs_nonneg : 0 ≤ (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nonneg]
  exact spanningBipartiteConnectivity_le_mul_log hk hn

/-! ### Non-vacuity checks -/

/-- Quantitative non-vacuity check: for $(k, n, d) = (2, 64, 15)$, the hypotheses of
`spanningBipartiteConnectivity_le_quantitativeThreshold` and
`spanningBipartiteConnectivity_le_main` hold jointly, giving $d(2, 64) = 15$,
$s(2, 64, 15) \le 36 < 63 = n - 1$, and $f(2, 64) \le 36 < 63$. -/
theorem nonvacuity_quantitative_witness :
    explicitPartThreshold 2 64 = 15 ∧
      ((64 : ℝ) < (15 : ℝ) * (4 / 3 : ℝ) ^ ((15 : ℝ) / ((2 : ℝ) - 1))) ∧
      quantitativeThreshold 2 64 15 ≤ 36 ∧
      min (64 - 1) ⌊6 * ((2 : ℝ) - 1) * Real.logb 2 ((64 : ℝ) / ((2 : ℝ) - 1))⌋₊ = 36 ∧
      spanningBipartiteConnectivity 2 64 ≤ 36 := by
  have hd_eq : explicitPartThreshold 2 64 = 15 := by
    rw [explicitPartThreshold_def]
    norm_num
    have hlow : (14 : ℝ) ≤ Real.logb (4 / 3) 64 := by
      rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 4 / 3) (by norm_num)]
      norm_num
    have hhigh : Real.logb (4 / 3) 64 < (15 : ℝ) := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 4 / 3) (by norm_num)]
      norm_num
    have hfloor_eq : ⌊Real.logb (4 / 3) 64⌋₊ = 14 := by
      apply Nat.floor_eq_iff (by linarith) |>.mpr
      norm_cast at hlow hhigh ⊢
    rw [hfloor_eq]
  have hd_cond : (64 : ℝ) < (15 : ℝ) * (4 / 3 : ℝ) ^ ((15 : ℝ) / ((2 : ℝ) - 1)) := by
    simpa [hd_eq] using explicitPartThreshold_cond (k := 2) (n := 64) (by decide) (by decide)
  have hlog64 : Real.logb 2 64 = 6 := by
    have h64 : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
    rw [h64, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hmin_eq :
      min (64 - 1) ⌊6 * ((2 : ℝ) - 1) * Real.logb 2 ((64 : ℝ) / ((2 : ℝ) - 1))⌋₊ = 36 := by
    norm_num [hlog64]
  have hq_le : quantitativeThreshold 2 64 15 ≤ 36 := by
    have h := quantitativeThreshold_le_floor_six_mul_logb (k := 2) (n := 64) (by decide) (by decide)
    rw [hd_eq] at h
    norm_num [hlog64] at h
    exact h
  have hmain := spanningBipartiteConnectivity_le_main (k := 2) (n := 64) (by decide) (by decide)
  have hmain_eq :
      min (64 - 1) ⌊6 * (((2 : ℕ) : ℝ) - 1) * Real.logb 2 (((64 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1))⌋₊ =
        36 := by
    norm_num [hlog64]
  rw [hmain_eq] at hmain
  exact ⟨hd_eq, hd_cond, hq_le, hmin_eq, hmain⟩

/-- Concrete non-complete, non-bipartite graph non-vacuity check: on $76$ vertices
(`Fin 38 ⊕ Fin 38`), $K_{38,38}$ augmented with one edge inside the left class is neither
complete nor bipartite, is $37$-vertex-connected, and lies within the explicit threshold
$f(2, 76) \le 37$ of `spanningBipartiteConnectivity_le_main`, yielding a spanning bipartite
$2$-vertex-connected subgraph. -/
theorem nonvacuity_graph_witness :
    let G : SimpleGraph (Fin 38 ⊕ Fin 38) :=
      { Adj x y :=
          (x.isLeft ≠ y.isLeft) ∨
            (x = Sum.inl 0 ∧ y = Sum.inl 1) ∨
            (x = Sum.inl 1 ∧ y = Sum.inl 0)
        symm.symm := fun x y h ↦ by
          rcases h with h | h | h
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
          · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
        loopless.irrefl := fun x h ↦ by
          rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
          · exact h rfl
          · exact Fin.zero_ne_one (Sum.inl.inj h)
          · exact Fin.zero_ne_one (Sum.inl.inj h).symm }
    G ≠ ⊤ ∧ ¬ G.IsBipartite ∧ G.IsVertexConnected (37 : ℕ) ∧
      HasSpanningBipartiteKConnected G 2 := by
  intro G
  have hnot_top : G ≠ ⊤ := by
    intro htop
    have hadj : G.Adj (Sum.inl 0) (Sum.inl 2) := by
      rw [htop]
      exact (SimpleGraph.top_adj _ _).mpr (by decide)
    rcases hadj with h | ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h
  have hnot_bip : ¬ G.IsBipartite := by
    rintro ⟨c⟩
    have h01 : c (Sum.inl 0) ≠ c (Sum.inl 1) := c.valid (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have h0r : c (Sum.inl 0) ≠ c (Sum.inr 0) := c.valid (Or.inl (by decide))
    have h1r : c (Sum.inl 1) ≠ c (Sum.inr 0) := c.valid (Or.inl (by decide))
    omega
  have hconn : G.IsVertexConnected (37 : ℕ) := by
    rw [isVertexConnected_iff_card_and_induce_connected G (k := 37) (by decide)]
    refine ⟨by simp, fun X hX ↦ ?_⟩
    let Xleft : Finset (Fin 38) :=
      Finset.univ.filter fun a : Fin 38 ↦ (Sum.inl a : Fin 38 ⊕ Fin 38) ∈ X
    let Xright : Finset (Fin 38) :=
      Finset.univ.filter fun b : Fin 38 ↦ (Sum.inr b : Fin 38 ⊕ Fin 38) ∈ X
    have hXL : Xleft.card ≤ X.card := by
      have himg : Xleft.image (Sum.inl : Fin 38 → Fin 38 ⊕ Fin 38) ⊆ X := by
        intro v hv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_filter.mp ha).2
      rw [← Finset.card_image_of_injective Xleft
        (Sum.inl_injective : Function.Injective (Sum.inl : Fin 38 → Fin 38 ⊕ Fin 38))]
      exact Finset.card_le_card himg
    have hXR : Xright.card ≤ X.card := by
      have himg : Xright.image (Sum.inr : Fin 38 → Fin 38 ⊕ Fin 38) ⊆ X := by
        intro v hv
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
        exact (Finset.mem_filter.mp hb).2
      rw [← Finset.card_image_of_injective Xright
        (Sum.inr_injective : Function.Injective (Sum.inr : Fin 38 → Fin 38 ⊕ Fin 38))]
      exact Finset.card_le_card himg
    obtain ⟨a₀, -, ha₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := Xleft) (t := Finset.univ) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    obtain ⟨b₀, -, hb₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := Xright) (t := Finset.univ) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    have ha₀X : Sum.inl a₀ ∉ (X : Set (Fin 38 ⊕ Fin 38)) := fun h ↦
      ha₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hb₀X : Sum.inr b₀ ∉ (X : Set (Fin 38 ⊕ Fin 38)) := fun h ↦
      hb₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    let u₀ : ↥(X : Set (Fin 38 ⊕ Fin 38))ᶜ := ⟨Sum.inl a₀, ha₀X⟩
    let v₀ : ↥(X : Set (Fin 38 ⊕ Fin 38))ᶜ := ⟨Sum.inr b₀, hb₀X⟩
    have huv : (G.induce (X : Set (Fin 38 ⊕ Fin 38))ᶜ).Adj u₀ v₀ :=
      Or.inl (by simp [u₀, v₀])
    refine (SimpleGraph.connected_iff_exists_forall_reachable _).mpr ⟨u₀, fun y ↦ ?_⟩
    cases hy : y.1 with
    | inl a =>
      have hy_adj : (G.induce (X : Set (Fin 38 ⊕ Fin 38))ᶜ).Adj y v₀ := by
        change G.Adj y.1 (Sum.inr b₀)
        rw [hy]
        exact Or.inl (by simp)
      exact huv.reachable.trans hy_adj.symm.reachable
    | inr b =>
      have hy_adj : (G.induce (X : Set (Fin 38 ⊕ Fin 38))ᶜ).Adj u₀ y := by
        change G.Adj (Sum.inl a₀) y.1
        rw [hy]
        exact Or.inl (by simp)
      exact hy_adj.reachable
  have hmain := spanningBipartiteConnectivity_le_main (k := 2) (n := 76) (by decide) (by decide)
  have hbound : ⌊6 * ((2 : ℝ) - 1) * Real.logb 2 ((76 : ℝ) / ((2 : ℝ) - 1))⌋₊ ≤ 37 := by
    have hpow : (76 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (19 : ℕ) := by norm_num
    have hlog_pow : Real.logb 2 ((76 : ℝ) ^ (3 : ℕ)) < Real.logb 2 ((2 : ℝ) ^ (19 : ℕ)) :=
      Real.logb_lt_logb (by norm_num) (by positivity) hpow
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog_pow
    norm_num at hlog_pow
    have hlt38 : 6 * ((2 : ℝ) - 1) * Real.logb 2 ((76 : ℝ) / ((2 : ℝ) - 1)) < 38 := by
      have heq : (76 : ℝ) / ((2 : ℝ) - 1) = 76 := by norm_num
      have h21 : (2 : ℝ) - 1 = 1 := by norm_num
      rw [heq, h21]
      linarith
    have hfloor_lt :
        ⌊6 * ((2 : ℝ) - 1) * Real.logb 2 ((76 : ℝ) / ((2 : ℝ) - 1))⌋₊ < 38 :=
      Nat.floor_lt' (by decide) |>.mpr hlt38
    omega
  have hf_le : spanningBipartiteConnectivity 2 76 ≤ 37 :=
    hmain.trans ((min_le_right _ _).trans hbound)
  have hspan : HasSpanningBipartiteKConnected G 2 :=
    hasSpanningBipartiteKConnected_of_spanningBipartiteConnectivity_le
      (n := 76) (by simp) hf_le hconn
  exact ⟨hnot_top, hnot_bip, hconn, hspan⟩

end Papers.arxiv_2609_23262
