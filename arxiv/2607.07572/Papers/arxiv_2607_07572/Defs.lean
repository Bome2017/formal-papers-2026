module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Pérez-Guijarro, "Analysis of the
   sample complexity for PAC-learning functions defined over quantum states", arXiv:2607.07572,
   https://arxiv.org/abs/2607.07572. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.MachineLearning.PACLearning.Defs
public import Cslib.MachineLearning.PACLearning.VCDimension
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.MachineLearning.PACLearning.VCDimension
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Quantum-State PAC Learning

This module defines the quantum PAC learning model for concepts over quantum states
`c : X → Bool` where `X ⊆ EuclideanSpace ℂ ι` consists of unit-norm pure states, following
Jordi Pérez-Guijarro, *"Analysis of the sample complexity for PAC-learning functions defined
over quantum states"* (`arXiv:2607.07572`).

## Main definitions

* `FinDist X`: finitely supported probability distributions over an instance space `X`,
  with total variation distance `tvDist`, concept disagreement `conceptDist`, and
  `minConceptDist`.
* `ketBool`, `vecTensorPower`, `matrixTensorPower`: computational-basis label qubits and
  `t`-fold tensor powers of state vectors and density matrices.
* `exampleState D c`: the classical-quantum example density matrix
  `σ_D^c = ∑_ψ D(ψ) |ψ⟩⟨ψ| ⊗ |c(ψ)⟩⟨c(ψ)|`.
* `QuantumLearner X t`: general positive-operator-valued measure (POV-measure) quantum
  learning algorithm operating on `t` copies of quantum examples, with constructor `ofPOVM`
  from finite `Cslib.Quantum.POVM`s.
* `IsQuantumPACLearnerFor`, `IsQuantumPACLearnable`, `quantumSampleComplexity`: `(ε, δ)`-PAC
  learning from quantum examples, plus `k`-copy variants `IsKCopyQuantumPACLearnerFor` and
  `IsKCopyQuantumPACLearnable`.
* `IsNontrivial`: Blumer–Ehrenfeucht–Haussler–Warmuth nontriviality of a concept class.
* `IsOppositePair`, `maxOppositeFidelity`, `negLogENNReal`: opposite pure-state pairs and
  maximum squared overlap `F`.
* `posPow`, `quantumChernoffOverlap`, `quantumChernoffDist`, `lambdaFunc`: support-projected
  fractional matrix powers, quantum Chernoff overlap `Q(ρ, σ)`, quantum Chernoff distance
  `C_Q(ρ, σ)`, and the lower-bound functional `Λ_C(α)`.
* `IsOppositeDensityPair`, `mixedOppositeBound`: opposite pairs of density matrices and the
  upper bound `B_C`.
* `stateGramMatrix`, `minEigenvalue`: Gram matrix `G_{i,j} = ⟨ψ_i | ψ_j⟩` and its smallest
  eigenvalue `λ_min(G)`.

## Main results

* `isDensityMatrix_matrixTensorPower`, `isDensityMatrix_exampleState`: preservation of
  density-matrix structure under tensor powers and classical-quantum example mixtures.
* `abs_conceptDist_sub_le_tvDist`, `conceptDist_triangle`: total-variation stability and
  triangle inequality for concept error.
* `isNontrivial_of_two_le_evcDim`: every concept class with VC dimension at least `2` is
  nontrivial.
-/

public section

namespace Papers.arxiv_2607_07572

open Matrix Finset Cslib.Quantum Cslib.MachineLearning.PACLearning
open scoped ComplexOrder Kronecker MatrixOrder ENNReal NNReal BigOperators

/-! ### Extended negative logarithm -/

/-- Extended nonnegative negative logarithm `x ↦ -ln x` on `[0, 1]`, returning `⊤` for `x ≤ 0`
and `0` for `x ≥ 1`. -/
noncomputable def negLogENNReal (x : ℝ) : ℝ≥0∞ :=
  if x ≤ 0 then ⊤ else ENNReal.ofReal (-Real.log x)

theorem negLogENNReal_nonpos {x : ℝ} (hx : x ≤ 0) : negLogENNReal x = ⊤ := by
  simp [negLogENNReal, hx]

theorem negLogENNReal_pos {x : ℝ} (hx : 0 < x) :
    negLogENNReal x = ENNReal.ofReal (-Real.log x) := by
  simp [negLogENNReal, not_le.mpr hx]

@[simp] theorem negLogENNReal_zero : negLogENNReal 0 = ⊤ :=
  negLogENNReal_nonpos le_rfl

@[simp] theorem negLogENNReal_one : negLogENNReal 1 = 0 := by
  simp [negLogENNReal]

theorem negLogENNReal_antitone {x y : ℝ} (hxy : x ≤ y) :
    negLogENNReal y ≤ negLogENNReal x := by
  by_cases hx : x ≤ 0
  · rw [negLogENNReal_nonpos hx]; exact le_top
  · have hxpos : 0 < x := lt_of_not_ge hx
    have hypos : 0 < y := hxpos.trans_le hxy
    rw [negLogENNReal_pos hxpos, negLogENNReal_pos hypos]
    exact ENNReal.ofReal_le_ofReal (neg_le_neg (Real.log_le_log hxpos hxy))

/-! ### Finitely supported probability distributions -/

/-- A finitely supported probability distribution over `X`. On finite domains this coincides
with `PMF X`; on infinite domains it provides well-defined finite-sum classical-quantum states
and error probabilities without measurability restrictions on concepts. -/
@[ext]
structure FinDist (X : Type*) where
  /-- The underlying probability mass function. -/
  toPMF : PMF X
  /-- Finiteness of the support. -/
  finite_support : toPMF.support.Finite

namespace FinDist

variable {X : Type*}

/-- The finite support of a finitely supported distribution as a `Finset`. -/
noncomputable def supp (D : FinDist X) : Finset X :=
  D.finite_support.toFinset

@[simp] theorem mem_supp {D : FinDist X} {x : X} : x ∈ D.supp ↔ D.toPMF x ≠ 0 := by
  simp [supp, PMF.mem_support_iff]

/-- Real probability mass assigned to `x`. -/
noncomputable def prob (D : FinDist X) (x : X) : ℝ :=
  (D.toPMF x).toReal

theorem prob_nonneg (D : FinDist X) (x : X) : 0 ≤ D.prob x :=
  ENNReal.toReal_nonneg

theorem prob_eq_zero_of_notMem_supp (D : FinDist X) {x : X} (hx : x ∉ D.supp) :
    D.prob x = 0 := by
  rw [mem_supp, not_not] at hx
  simp [prob, hx]

theorem sum_prob_of_supp_subset (D : FinDist X) {S : Finset X} (hS : D.supp ⊆ S) :
    ∑ x ∈ S, D.prob x = 1 := by
  have htsum : ∑' x, D.toPMF x = 1 := D.toPMF.tsum_coe
  have hfin : ∑ x ∈ S, D.toPMF x = 1 := by
    rw [← htsum]
    symm
    refine tsum_eq_sum fun x hx => ?_
    by_contra hne
    exact hx (hS (mem_supp.mpr hne))
  have hne_top : ∀ x ∈ S, D.toPMF x ≠ ⊤ := fun x _ => D.toPMF.apply_ne_top x
  calc
    ∑ x ∈ S, D.prob x = (∑ x ∈ S, D.toPMF x).toReal :=
      (ENNReal.toReal_sum hne_top).symm
    _ = (1 : ℝ≥0∞).toReal := by rw [hfin]
    _ = 1 := ENNReal.toReal_one

theorem sum_prob (D : FinDist X) : ∑ x ∈ D.supp, D.prob x = 1 :=
  D.sum_prob_of_supp_subset subset_rfl

theorem prob_le_one (D : FinDist X) (x : X) : D.prob x ≤ 1 := by
  classical
  by_cases hx : x ∈ D.supp
  · calc
      D.prob x ≤ ∑ y ∈ D.supp, D.prob y :=
        Finset.single_le_sum (fun y _ => D.prob_nonneg y) hx
      _ = 1 := D.sum_prob
  · rw [D.prob_eq_zero_of_notMem_supp hx]; exact zero_le_one

/-- Any `PMF` on a finite type is a `FinDist`. -/
def ofFintype [Fintype X] (p : PMF X) : FinDist X :=
  ⟨p, Set.toFinite _⟩

@[simp] theorem ofFintype_prob [Fintype X] (p : PMF X) (x : X) :
    (ofFintype p).prob x = (p x).toReal := by
  rw [ofFintype, prob]

/-- Construct a `FinDist` from nonnegative real weights on a `Finset` summing to `1`. -/
noncomputable def ofFinsetWeights (S : Finset X) (w : X → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hsum : ∑ x ∈ S, w x = 1) : FinDist X := by
  classical
  refine ⟨⟨fun x => if x ∈ S then ENNReal.ofReal (w x) else 0, ?_⟩, ?_⟩
  · have hs : HasSum (fun x => if x ∈ S then ENNReal.ofReal (w x) else 0)
        (∑ x ∈ S, if x ∈ S then ENNReal.ofReal (w x) else 0) :=
      hasSum_sum_of_ne_finset_zero fun x hx => ite_eq_right hx
    have hsum' : (∑ x ∈ S, if x ∈ S then ENNReal.ofReal (w x) else 0) = 1 := by
      calc
        (∑ x ∈ S, if x ∈ S then ENNReal.ofReal (w x) else 0) =
            ∑ x ∈ S, ENNReal.ofReal (w x) :=
          Finset.sum_congr rfl fun x hx => ite_eq_left hx
        _ = ENNReal.ofReal (∑ x ∈ S, w x) := (ENNReal.ofReal_sum_of_nonneg hw).symm
        _ = 1 := by rw [hsum, ENNReal.ofReal_one]
    exact hsum' ▸ hs
  · refine S.finite_toSet.subset fun x hx => ?_
    by_contra hnot
    exact ((PMF.mem_support_iff _ _).mp hx) (ite_eq_right hnot)

theorem ofFinsetWeights_prob {S : Finset X} {w : X → ℝ}
    (hw : ∀ x ∈ S, 0 ≤ w x) (hsum : ∑ x ∈ S, w x = 1) (x : X) [inst : Decidable (x ∈ S)] :
    (ofFinsetWeights S w hw hsum).prob x = if x ∈ S then w x else 0 := by
  by_cases hx : x ∈ S
  · rw [ite_eq_left hx]
    clear inst
    classical
    change (if x ∈ S then ENNReal.ofReal (w x) else 0).toReal = w x
    rw [ite_eq_left hx]
    exact ENNReal.toReal_ofReal (hw x hx)
  · rw [ite_eq_right hx]
    clear inst
    classical
    change (if x ∈ S then ENNReal.ofReal (w x) else 0).toReal = 0
    rw [ite_eq_right hx]
    simp

theorem ofFinsetWeights_supp_subset {S : Finset X} {w : X → ℝ}
    (hw : ∀ x ∈ S, 0 ≤ w x) (hsum : ∑ x ∈ S, w x = 1) :
    (ofFinsetWeights S w hw hsum).supp ⊆ S := by
  classical
  intro x hx
  rw [FinDist.mem_supp] at hx
  by_contra hnot
  have hp : (ofFinsetWeights S w hw hsum).toPMF x = 0 := by
    change (if x ∈ S then ENNReal.ofReal (w x) else 0) = 0
    exact ite_eq_right hnot
  exact hx hp

/-- Two-point distribution assigning mass `p` to `x₀` and `1 - p` to `x₁` (when `x₀ ≠ x₁`). -/
noncomputable def twoPoint {x₀ x₁ : X} (hne : x₀ ≠ x₁) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    FinDist X := by
  classical
  exact ofFinsetWeights {x₀, x₁} (fun x => if x = x₀ then p else 1 - p)
    (fun x _ => by split_ifs <;> linarith)
    (by rw [Finset.sum_pair hne]; simp [hne.symm])

theorem twoPoint_prob [DecidableEq X] {x₀ x₁ : X} (hne : x₀ ≠ x₁)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : X) :
    (twoPoint hne hp0 hp1).prob x =
      if x = x₀ then p else if x = x₁ then 1 - p else 0 := by
  rw [twoPoint, ofFinsetWeights_prob]
  by_cases h0 : x = x₀
  · subst h0
    simp only [Finset.mem_insert, Finset.mem_singleton, true_or, ↓reduceIte]
  · by_cases h1 : x = x₁
    · subst h1
      simp only [Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceIte, h0]
    · simp only [Finset.mem_insert, Finset.mem_singleton, h0, h1, or_self, ↓reduceIte]

theorem twoPoint_prob_fst {x₀ x₁ : X} (hne : x₀ ≠ x₁) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoPoint hne hp0 hp1).prob x₀ = p := by
  classical
  rw [twoPoint_prob]; simp

theorem twoPoint_prob_snd {x₀ x₁ : X} (hne : x₀ ≠ x₁) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoPoint hne hp0 hp1).prob x₁ = 1 - p := by
  classical
  rw [twoPoint_prob]; simp [hne.symm]

theorem twoPoint_supp_subset [DecidableEq X] {x₀ x₁ : X} (hne : x₀ ≠ x₁)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (twoPoint hne hp0 hp1).supp ⊆ {x₀, x₁} := by
  intro x hx
  unfold twoPoint at hx
  have h := ofFinsetWeights_supp_subset _ _ hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
  exact h

/-- Uniform distribution on a nonempty `Finset`. -/
noncomputable def uniform (S : Finset X) (hS : S.Nonempty) : FinDist X :=
  ofFinsetWeights S (fun _ => (S.card : ℝ)⁻¹)
    (fun _ _ => by positivity)
    (by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hpos : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)
      exact mul_inv_cancel₀ hpos)

theorem uniform_prob {S : Finset X} (hS : S.Nonempty) (x : X) [Decidable (x ∈ S)] :
    (uniform S hS).prob x = if x ∈ S then (S.card : ℝ)⁻¹ else 0 :=
  ofFinsetWeights_prob _ _ x

/-- Total variation distance `d_TV(D, D') = (1/2) ∑_x |D(x) - D'(x)|`. -/
noncomputable def tvDist (D D' : FinDist X) : ℝ := by
  classical
  exact (1 / 2 : ℝ) * ∑ x ∈ D.supp ∪ D'.supp, |D.prob x - D'.prob x|

theorem tvDist_eq_sum_of_subset (D D' : FinDist X) {S : Finset X}
    (hD : D.supp ⊆ S) (hD' : D'.supp ⊆ S) :
    tvDist D D' = (1 / 2 : ℝ) * ∑ x ∈ S, |D.prob x - D'.prob x| := by
  classical
  unfold tvDist
  congr 1
  refine Finset.sum_subset (Finset.union_subset hD hD') fun x _ hx => ?_
  rw [Finset.mem_union, not_or] at hx
  rw [D.prob_eq_zero_of_notMem_supp hx.1, D'.prob_eq_zero_of_notMem_supp hx.2, sub_self, abs_zero]

theorem tvDist_nonneg (D D' : FinDist X) : 0 ≤ tvDist D D' := by
  classical
  unfold tvDist
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

@[simp] theorem tvDist_self (D : FinDist X) : tvDist D D = 0 := by
  classical
  simp [tvDist]

theorem tvDist_symm (D D' : FinDist X) : tvDist D D' = tvDist D' D := by
  classical
  rw [tvDist_eq_sum_of_subset D D' Finset.subset_union_left Finset.subset_union_right,
    tvDist_eq_sum_of_subset D' D Finset.subset_union_right Finset.subset_union_left]
  congr 1
  exact Finset.sum_congr rfl fun x _ => abs_sub_comm _ _

/-- Disagreement probability `dist_D(h, c) = P_{x ~ D}(h(x) ≠ c(x))`. -/
noncomputable def conceptDist (D : FinDist X) (h c : X → Bool) : ℝ :=
  ∑ x ∈ D.supp, if h x ≠ c x then D.prob x else 0

theorem conceptDist_eq_sum_of_subset (D : FinDist X) {S : Finset X} (hS : D.supp ⊆ S)
    (h c : X → Bool) :
    D.conceptDist h c = ∑ x ∈ S, if h x ≠ c x then D.prob x else 0 := by
  unfold conceptDist
  refine Finset.sum_subset hS fun x _ hx => ?_
  simp [D.prob_eq_zero_of_notMem_supp hx]

theorem conceptDist_nonneg (D : FinDist X) (h c : X → Bool) : 0 ≤ D.conceptDist h c :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> [exact D.prob_nonneg x; exact le_rfl]

theorem conceptDist_le_one (D : FinDist X) (h c : X → Bool) : D.conceptDist h c ≤ 1 := by
  calc
    D.conceptDist h c ≤ ∑ x ∈ D.supp, D.prob x :=
      Finset.sum_le_sum fun x _ => by split_ifs <;> [exact le_rfl; exact D.prob_nonneg x]
    _ = 1 := D.sum_prob

@[simp] theorem conceptDist_self (D : FinDist X) (c : X → Bool) : D.conceptDist c c = 0 := by
  simp [conceptDist]

theorem conceptDist_comm (D : FinDist X) (h c : X → Bool) :
    D.conceptDist h c = D.conceptDist c h := by
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [ne_comm]

theorem conceptDist_triangle (D : FinDist X) (f g h : X → Bool) :
    D.conceptDist f h ≤ D.conceptDist f g + D.conceptDist g h := by
  unfold conceptDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  cases hfx : f x <;> cases hgx : g x <;> cases hhx : h x <;>
    simp [D.prob_nonneg x]

/-- Total variation stability: `|dist_D(c₁, c₂) - dist_{D'}(c₁, c₂)| ≤ d_TV(D, D')`. -/
theorem abs_conceptDist_sub_le_tvDist (D D' : FinDist X) (c₁ c₂ : X → Bool) :
    |D.conceptDist c₁ c₂ - D'.conceptDist c₁ c₂| ≤ tvDist D D' := by
  classical
  let S := D.supp ∪ D'.supp
  let A := S.filter fun x => c₁ x ≠ c₂ x
  have hD : D.conceptDist c₁ c₂ = ∑ x ∈ A, D.prob x := by
    rw [D.conceptDist_eq_sum_of_subset Finset.subset_union_left, Finset.sum_filter]
  have hD' : D'.conceptDist c₁ c₂ = ∑ x ∈ A, D'.prob x := by
    rw [D'.conceptDist_eq_sum_of_subset Finset.subset_union_right, Finset.sum_filter]
  have hsum_zero : ∑ x ∈ S, (D.prob x - D'.prob x) = 0 := by
    rw [Finset.sum_sub_distrib,
      D.sum_prob_of_supp_subset Finset.subset_union_left,
      D'.sum_prob_of_supp_subset Finset.subset_union_right, sub_self]
  let B := S.filter fun x => ¬ (c₁ x ≠ c₂ x)
  have hsplit : (∑ x ∈ A, (D.prob x - D'.prob x)) + (∑ x ∈ B, (D.prob x - D'.prob x)) = 0 := by
    rw [← hsum_zero]
    exact Finset.sum_filter_add_sum_filter_not S (fun x => c₁ x ≠ c₂ x)
      (fun x => D.prob x - D'.prob x)
  have h1 : |∑ x ∈ A, (D.prob x - D'.prob x)| ≤ ∑ x ∈ A, |D.prob x - D'.prob x| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : |∑ x ∈ A, (D.prob x - D'.prob x)| ≤ ∑ x ∈ B, |D.prob x - D'.prob x| := by
    have hneg : ∑ x ∈ A, (D.prob x - D'.prob x) = -(∑ x ∈ B, (D.prob x - D'.prob x)) := by
      linarith
    rw [hneg, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have htot : (∑ x ∈ A, |D.prob x - D'.prob x|) + (∑ x ∈ B, |D.prob x - D'.prob x|) =
      ∑ x ∈ S, |D.prob x - D'.prob x| :=
    Finset.sum_filter_add_sum_filter_not S (fun x => c₁ x ≠ c₂ x)
      (fun x => |D.prob x - D'.prob x|)
  rw [hD, hD', ← Finset.sum_sub_distrib,
    tvDist_eq_sum_of_subset D D' Finset.subset_union_left Finset.subset_union_right]
  linarith

/-- Minimum disagreement across two distributions:
`dist_{D, D'}(c, c') = min(dist_D(c, c'), dist_{D'}(c, c'))`. -/
noncomputable def minConceptDist (D D' : FinDist X) (c c' : X → Bool) : ℝ :=
  min (D.conceptDist c c') (D'.conceptDist c c')

theorem minConceptDist_eq (D D' : FinDist X) (c c' : X → Bool) :
    D.minConceptDist D' c c' = min (D.conceptDist c c') (D'.conceptDist c c') := by
  rfl

theorem minConceptDist_self (D : FinDist X) (c c' : X → Bool) :
    D.minConceptDist D c c' = D.conceptDist c c' := by
  rw [minConceptDist_eq, min_self]

theorem minConceptDist_le_left (D D' : FinDist X) (c c' : X → Bool) :
    D.minConceptDist D' c c' ≤ D.conceptDist c c' := by
  rw [minConceptDist_eq]; exact min_le_left _ _

theorem minConceptDist_le_right (D D' : FinDist X) (c c' : X → Bool) :
    D.minConceptDist D' c c' ≤ D'.conceptDist c c' := by
  rw [minConceptDist_eq]; exact min_le_right _ _

theorem minConceptDist_comm_dist (D D' : FinDist X) (c c' : X → Bool) :
    D.minConceptDist D' c c' = D'.minConceptDist D c' c := by
  rw [minConceptDist_eq, minConceptDist_eq, D.conceptDist_comm, D'.conceptDist_comm, min_comm]

end FinDist

/-! ### Computational-basis qubits, tensor powers, and classical-quantum states -/

/-- Computational-basis state `|b⟩` in `EuclideanSpace ℂ Bool` (`false` = `|0⟩`, `true` = `|1⟩`). -/
noncomputable def ketBool (b : Bool) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 (fun b' => if b' = b then (1 : ℂ) else 0)

@[simp] theorem ketBool_apply (b b' : Bool) :
    (ketBool b).ofLp b' = if b' = b then (1 : ℂ) else 0 := by
  rw [ketBool]

theorem norm_ketBool (b : Bool) : ‖ketBool b‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, one_pow]
  cases b <;> simp

theorem pureState_ketBool (b : Bool) :
    pureState (ketBool b) = Matrix.single b b (1 : ℂ) := by
  ext i j
  simp only [pureState_apply, ketBool_apply, Matrix.single_apply]
  cases b <;> cases i <;> cases j <;> simp

/-- The `t`-fold tensor power `|ψ⟩^{⊗t}` in `EuclideanSpace ℂ (Fin t → ι)`. -/
noncomputable def vecTensorPower {ι : Type*} (t : ℕ) (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Fin t → ι) :=
  WithLp.toLp 2 (fun u : Fin t → ι => ∏ j : Fin t, ψ.ofLp (u j))

@[simp] theorem vecTensorPower_apply {ι : Type*} (t : ℕ) (ψ : EuclideanSpace ℂ ι)
    (u : Fin t → ι) :
    (vecTensorPower t ψ).ofLp u = ∏ j : Fin t, ψ.ofLp (u j) := by
  rw [vecTensorPower]

theorem inner_vecTensorPower {ι : Type*} [Fintype ι] (t : ℕ) (ψ φ : EuclideanSpace ℂ ι) :
    inner ℂ (vecTensorPower t ψ) (vecTensorPower t φ) = (inner ℂ ψ φ) ^ t := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [vecTensorPower_apply, RCLike.inner_apply, map_prod]
  have h1 : ∀ u : Fin t → ι,
      (∏ j : Fin t, φ.ofLp (u j)) * (∏ j : Fin t, (starRingEnd ℂ) (ψ.ofLp (u j))) =
        ∏ j : Fin t, φ.ofLp (u j) * (starRingEnd ℂ) (ψ.ofLp (u j)) := fun u =>
    (Finset.prod_mul_distrib).symm
  simp_rw [h1]
  have h := (Fintype.prod_sum (fun (_ : Fin t) (i : ι) =>
    φ.ofLp i * (starRingEnd ℂ) (ψ.ofLp i))).symm
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

theorem norm_vecTensorPower {ι : Type*} [Fintype ι] (t : ℕ) (ψ : EuclideanSpace ℂ ι) :
    ‖vecTensorPower t ψ‖ = ‖ψ‖ ^ t := by
  have hsq : ‖vecTensorPower t ψ‖ ^ 2 = (‖ψ‖ ^ t) ^ 2 := by
    have h1 := inner_vecTensorPower t ψ ψ
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have h2 : ((‖vecTensorPower t ψ‖ ^ 2 : ℝ) : ℂ) = (((‖ψ‖ ^ t) ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [← pow_mul, mul_comm t 2, pow_mul]
      exact h1
    exact Complex.ofReal_injective h2
  exact (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) t)).mp hsq

/-- The `t`-fold Kronecker power `ρ^{⊗t}` on `Fin t → κ`. -/
def matrixTensorPower {κ : Type*} (t : ℕ) (ρ : Matrix κ κ ℂ) :
    Matrix (Fin t → κ) (Fin t → κ) ℂ :=
  fun u v => ∏ j : Fin t, ρ (u j) (v j)

@[simp] theorem matrixTensorPower_apply {κ : Type*} (t : ℕ) (ρ : Matrix κ κ ℂ)
    (u v : Fin t → κ) :
    matrixTensorPower t ρ u v = ∏ j : Fin t, ρ (u j) (v j) := by
  rw [matrixTensorPower]

theorem matrixTensorPower_one {κ : Type*} [DecidableEq κ] (t : ℕ) :
    matrixTensorPower t (1 : Matrix κ κ ℂ) = 1 := by
  ext u v
  simp only [matrixTensorPower_apply, Matrix.one_apply]
  by_cases h : u = v
  · subst h; simp
  · rw [ite_eq_right h]
    have hex : ∃ j : Fin t, u j ≠ v j := by
      by_contra hall; push Not at hall; exact h (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

theorem matrixTensorPower_mul {κ : Type*} [Fintype κ] (t : ℕ) (A B : Matrix κ κ ℂ) :
    matrixTensorPower t (A * B) = matrixTensorPower t A * matrixTensorPower t B := by
  ext u v
  simp only [matrixTensorPower_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]

theorem matrixTensorPower_conjTranspose {κ : Type*} (t : ℕ) (A : Matrix κ κ ℂ) :
    (matrixTensorPower t A)ᴴ = matrixTensorPower t Aᴴ := by
  ext u v
  simp only [conjTranspose_apply, matrixTensorPower_apply, star_prod]

theorem matrixTensorPower_trace {κ : Type*} [Fintype κ] (t : ℕ) (A : Matrix κ κ ℂ) :
    (matrixTensorPower t A).trace = A.trace ^ t := by
  simp only [Matrix.trace, Matrix.diag_apply, matrixTensorPower_apply]
  have h := (Fintype.prod_sum (fun (_ : Fin t) (i : κ) => A i i)).symm
  simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

theorem matrixTensorPower_pureState {κ : Type*} (t : ℕ) (ψ : EuclideanSpace ℂ κ) :
    matrixTensorPower t (pureState ψ) = pureState (vecTensorPower t ψ) := by
  ext u v
  simp only [matrixTensorPower_apply, pureState_apply, vecTensorPower_apply,
    star_prod, Finset.prod_mul_distrib]

theorem posSemidef_matrixTensorPower {κ : Type*} [Finite κ]
    (t : ℕ) {ρ : Matrix κ κ ℂ} (hρ : ρ.PosSemidef) :
    (matrixTensorPower t ρ).PosSemidef := by
  let _ := Fintype.ofFinite κ
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  rw [hB, Matrix.star_eq_conjTranspose, matrixTensorPower_mul, ← matrixTensorPower_conjTranspose]
  exact posSemidef_conjTranspose_mul_self _

theorem isDensityMatrix_matrixTensorPower {κ : Type*} [Fintype κ]
    (t : ℕ) {ρ : Matrix κ κ ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (matrixTensorPower t ρ) :=
  ⟨posSemidef_matrixTensorPower t hρ.posSemidef, by
    rw [matrixTensorPower_trace, hρ.trace_eq_one, one_pow]⟩

/-- The classical-quantum example density matrix
`σ_D^c = ∑_ψ D(ψ) |ψ⟩⟨ψ| ⊗ |c(ψ)⟩⟨c(ψ)|` on `ℂ^ι ⊗ ℂ^2`. -/
noncomputable def exampleState {ι : Type*} {X : Set (EuclideanSpace ℂ ι)}
    (D : FinDist X) (c : X → Bool) : Matrix (ι × Bool) (ι × Bool) ℂ :=
  ∑ x ∈ D.supp, D.prob x • (pureState x.1 ⊗ₖ pureState (ketBool (c x)))

theorem exampleState_eq_sum_of_subset {ι : Type*} {X : Set (EuclideanSpace ℂ ι)}
    (D : FinDist X) {S : Finset X} (hS : D.supp ⊆ S) (c : X → Bool) :
    exampleState D c = ∑ x ∈ S, D.prob x • (pureState x.1 ⊗ₖ pureState (ketBool (c x))) := by
  unfold exampleState
  refine Finset.sum_subset hS fun x _ hx => ?_
  rw [D.prob_eq_zero_of_notMem_supp hx, zero_smul]

theorem isDensityMatrix_exampleState {ι : Type*} [Fintype ι]
    {X : Set (EuclideanSpace ℂ ι)} (hX : ∀ ψ ∈ X, ‖ψ‖ = 1)
    (D : FinDist X) (c : X → Bool) :
    IsDensityMatrix (exampleState D c) := by
  constructor
  · refine posSemidef_sum D.supp fun x _ => ?_
    exact ((posSemidef_pureState x.1).kronecker (posSemidef_pureState (ketBool (c x)))).smul
      (D.prob_nonneg x)
  · unfold exampleState
    rw [Matrix.trace_sum]
    have hterm : ∀ x ∈ D.supp,
        (D.prob x • (pureState x.1 ⊗ₖ pureState (ketBool (c x)))).trace = (D.prob x : ℂ) := by
      intro x _
      rw [Matrix.trace_smul, Matrix.trace_kronecker, trace_pureState, trace_pureState,
        hX x.1 x.2, norm_ketBool]
      simp [Complex.real_smul]
    rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, D.sum_prob, Complex.ofReal_one]

/-- Block-diagonal decomposition of `σ_D^c`: the `(i, b), (j, b')` entry vanishes when `b ≠ b'`,
and for `b = b'` equals the unnormalized label-`b` state block. -/
noncomputable def labelBlock {ι : Type*} {X : Set (EuclideanSpace ℂ ι)}
    (D : FinDist X) (c : X → Bool) (b : Bool) : Matrix ι ι ℂ :=
  ∑ x ∈ D.supp, if c x = b then D.prob x • pureState x.1 else 0

theorem labelBlock_eq_sum {ι : Type*} {X : Set (EuclideanSpace ℂ ι)}
    (D : FinDist X) (c : X → Bool) (b : Bool) :
    labelBlock D c b = ∑ x ∈ D.supp, if c x = b then D.prob x • pureState x.1 else 0 := by
  rw [labelBlock]

theorem exampleState_apply {ι : Type*} {X : Set (EuclideanSpace ℂ ι)}
    (D : FinDist X) (c : X → Bool) (i j : ι) (b b' : Bool) :
    exampleState D c (i, b) (j, b') =
      if b = b' then labelBlock D c b i j else 0 := by
  simp only [exampleState, labelBlock, Matrix.sum_apply, Matrix.smul_apply, kronecker_apply,
    pureState_ketBool, Matrix.single_apply]
  by_cases hbb : b = b'
  · subst hbb
    rw [ite_eq_left rfl]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases hcx : c x <;> cases b <;> simp
  · rw [ite_eq_right hbb]
    refine Finset.sum_eq_zero fun x _ => ?_
    cases hcx : c x <;> cases b <;> cases b' <;> simp at hbb ⊢

theorem exampleState_eq_add_kronecker {ι : Type*} {X : Set (EuclideanSpace ℂ ι)}
    (D : FinDist X) (c : X → Bool) :
    exampleState D c =
      labelBlock D c false ⊗ₖ pureState (ketBool false) +
      labelBlock D c true ⊗ₖ pureState (ketBool true) := by
  ext ⟨i, b⟩ ⟨j, b'⟩
  rw [exampleState_apply, Matrix.add_apply, kronecker_apply, kronecker_apply,
    pureState_ketBool, pureState_ketBool, Matrix.single_apply, Matrix.single_apply]
  cases b <;> cases b' <;> simp

theorem posSemidef_labelBlock {ι : Type*} {X : Set (EuclideanSpace ℂ ι)}
    (D : FinDist X) (c : X → Bool) (b : Bool) :
    (labelBlock D c b).PosSemidef := by
  refine posSemidef_sum D.supp fun x _ => ?_
  split_ifs
  · exact (posSemidef_pureState x.1).smul (D.prob_nonneg x)
  · exact PosSemidef.zero

/-! ### General quantum learning algorithms and sample complexity -/

/-- A general quantum learning algorithm (quantum-to-classical channel / POV-measure) on `t`
quantum examples in `ℂ^ι` over domain `X`. Every physically realizable quantum algorithm
(arbitrary unitaries, ancillas, adaptive measurements, internal randomness, continuous-outcome
measurements, and classical post-processing) defines a `QuantumLearner`. -/
structure QuantumLearner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Set (EuclideanSpace ℂ ι)) (t : ℕ) where
  /-- Outcome space of the measurement and classical post-processing. -/
  Outcome : Type
  /-- Measurable structure on `Outcome`. -/
  [measurableSpace : MeasurableSpace Outcome]
  /-- Hypothesis decoding map from outcomes to Boolean functions on `X`. -/
  decode : Outcome → X → Bool
  /-- Pointwise measurability of hypothesis evaluation. -/
  measurable_eval : ∀ x : X, Measurable fun ω => decode ω x
  /-- Induced output probability measure on `Outcome` for each `t`-copy density matrix. -/
  prob : ∀ (ρ : Matrix (Fin t → ι × Bool) (Fin t → ι × Bool) ℂ),
    IsDensityMatrix ρ → MeasureTheory.Measure Outcome
  /-- Every output distribution is a probability measure. -/
  [isProb : ∀ ρ hρ, MeasureTheory.IsProbabilityMeasure (prob ρ hρ)]
  /-- Positive semidefinite POVM effect matrix for each measurable outcome event. -/
  effect : Set Outcome → Matrix (Fin t → ι × Bool) (Fin t → ι × Bool) ℂ
  /-- Every measurable event has a positive semidefinite effect matrix. -/
  effect_posSemidef : ∀ S, MeasurableSet S → (effect S).PosSemidef
  /-- Complementary effects sum to the identity. -/
  effect_compl : ∀ S, MeasurableSet S → effect Sᶜ = 1 - effect S
  /-- Born rule: `P_ρ(S) = Re Tr(E(S) ρ)` for every measurable event `S`. -/
  prob_eq_trace : ∀ ρ hρ S, MeasurableSet S →
    (prob ρ hρ S).toReal = (effect S * ρ).trace.re

attribute [scoped instance] QuantumLearner.measurableSpace QuantumLearner.isProb

namespace QuantumLearner

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Set (EuclideanSpace ℂ ι)} {t : ℕ}

/-- Every finite-outcome `Cslib.Quantum.POVM` paired with a decoding map yields a
`QuantumLearner`. -/
@[expose] noncomputable def ofPOVM {A : Type} [Fintype A]
    (M : POVM A (Fin t → ι × Bool)) (decode : A → X → Bool) : QuantumLearner X t where
  Outcome := A
  measurableSpace := ⊤
  decode := decode
  measurable_eval := fun _ => by
    let _ : MeasurableSpace A := ⊤
    exact measurable_of_countable _
  prob := fun ρ hρ =>
    let _ : MeasurableSpace A := ⊤
    (M.measureDensity ρ hρ).toMeasure
  isProb := fun _ _ => by
    let _ : MeasurableSpace A := ⊤
    infer_instance
  effect := fun S => ∑ a ∈ S.toFinite.toFinset, M.effect a
  effect_posSemidef := fun S _ => posSemidef_sum _ fun a _ => M.posSemidef a
  effect_compl := fun S _ => by
    classical
    have hdisj : Disjoint S.toFinite.toFinset Sᶜ.toFinite.toFinset :=
      Finset.disjoint_left.mpr fun a ha1 ha2 => by
        simp only [Set.Finite.mem_toFinset, Set.mem_compl_iff] at ha1 ha2
        exact ha2 ha1
    have hunion : S.toFinite.toFinset ∪ Sᶜ.toFinite.toFinset = Finset.univ := by
      ext a; simp [em]
    have hsum : (∑ a ∈ S.toFinite.toFinset, M.effect a) +
        (∑ a ∈ Sᶜ.toFinite.toFinset, M.effect a) = 1 := by
      rw [← Finset.sum_union hdisj, hunion, M.sum_effect]
    exact eq_sub_of_add_eq' hsum
  prob_eq_trace := fun ρ hρ S _ => by
    classical
    let _ : MeasurableSpace A := ⊤
    rw [PMF.toMeasure_apply_fintype,
      ENNReal.toReal_sum (fun a _ => by
        rw [Set.indicator_apply]
        split_ifs
        · exact (M.measureDensity ρ hρ).apply_ne_top a
        · exact ENNReal.zero_ne_top)]
    have h1 : (∑ a : A, (S.indicator (⇑(M.measureDensity ρ hρ)) a).toReal) =
        ∑ a ∈ S.toFinite.toFinset, M.densityProb ρ a := by
      have hterm : ∀ a : A,
          (S.indicator (⇑(M.measureDensity ρ hρ)) a).toReal =
            if a ∈ S then M.densityProb ρ a else 0 := fun a => by
        rw [Set.indicator_apply]
        split_ifs
        · rw [POVM.measureDensity_apply,
            ENNReal.toReal_ofReal (M.densityProb_nonneg hρ.posSemidef a)]
        · simp
      simp_rw [hterm, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext a; simp
    rw [h1]
    simp only [POVM.densityProb, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

theorem ofPOVM_prob_toReal {A : Type} [Fintype A]
    (M : POVM A (Fin t → ι × Bool)) (decode : A → X → Bool)
    {ρ : Matrix (Fin t → ι × Bool) (Fin t → ι × Bool) ℂ} (hρ : IsDensityMatrix ρ)
    (S : Set A) :
    ((ofPOVM M decode).prob ρ hρ S).toReal =
      ∑ a ∈ S.toFinite.toFinset, M.densityProb ρ a := by
  have htr := (ofPOVM M decode).prob_eq_trace ρ hρ S trivial
  rw [htr]
  simp only [ofPOVM, POVM.densityProb, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

/-- Coarse-graining any measurable outcome event `S` of a `QuantumLearner` into a two-outcome
`POVM Bool` (`false` = event `S`, `true` = complement `Sᶜ`). -/
noncomputable def eventPOVM (L : QuantumLearner X t) {S : Set L.Outcome}
    (hS : MeasurableSet S) : POVM Bool (Fin t → ι × Bool) where
  effect b := if b then L.effect Sᶜ else L.effect S
  posSemidef b := by
    cases b
    · exact L.effect_posSemidef S hS
    · exact L.effect_posSemidef Sᶜ hS.compl
  sum_effect := by
    rw [Fintype.sum_bool]
    simp [L.effect_compl S hS]

theorem eventPOVM_densityProb_false (L : QuantumLearner X t) {S : Set L.Outcome}
    (hS : MeasurableSet S) {ρ : Matrix (Fin t → ι × Bool) (Fin t → ι × Bool) ℂ}
    (hρ : IsDensityMatrix ρ) :
    (L.eventPOVM hS).densityProb ρ false = (L.prob ρ hρ S).toReal := by
  simp [eventPOVM, POVM.densityProb, L.prob_eq_trace ρ hρ S hS]

theorem eventPOVM_densityProb_true (L : QuantumLearner X t) {S : Set L.Outcome}
    (hS : MeasurableSet S) {ρ : Matrix (Fin t → ι × Bool) (Fin t → ι × Bool) ℂ}
    (hρ : IsDensityMatrix ρ) :
    (L.eventPOVM hS).densityProb ρ true = (L.prob ρ hρ Sᶜ).toReal := by
  simp [eventPOVM, POVM.densityProb, L.prob_eq_trace ρ hρ Sᶜ hS.compl]

/-- Measurability of the disagreement error `ω ↦ dist_D(L.decode ω, c)` for any finitely
supported distribution `D`. -/
theorem measurable_conceptDist (L : QuantumLearner X t) (D : FinDist X) (c : X → Bool) :
    Measurable fun ω => D.conceptDist (L.decode ω) c := by
  unfold FinDist.conceptDist
  refine Finset.measurable_sum D.supp fun x _ => ?_
  have hm : MeasurableSet {ω : L.Outcome | L.decode ω x ≠ c x} :=
    (L.measurable_eval x) (measurableSet_singleton (c x)).compl
  exact Measurable.ite hm measurable_const measurable_const

/-- Measurability of the PAC failure event `{ω | ε < dist_D(L.decode ω, c)}`. -/
theorem measurableSet_failEvent (L : QuantumLearner X t) (D : FinDist X) (c : X → Bool) (ε : ℝ) :
    MeasurableSet {ω : L.Outcome | ε < D.conceptDist (L.decode ω) c} :=
  measurableSet_lt measurable_const (L.measurable_conceptDist D c)

/-- Measurability of the PAC success event `{ω | dist_D(L.decode ω, c) ≤ ε}`. -/
theorem measurableSet_succEvent (L : QuantumLearner X t) (D : FinDist X) (c : X → Bool) (ε : ℝ) :
    MeasurableSet {ω : L.Outcome | D.conceptDist (L.decode ω) c ≤ ε} :=
  measurableSet_le (L.measurable_conceptDist D c) measurable_const

end QuantumLearner

/-- `IsQuantumPACLearnerFor hX t ε δ C` asserts that there exists a quantum learning algorithm
using `t` quantum examples `(ket ψ, c(ket ψ))` that is `(ε, δ)`-PAC for `C` over all finitely
supported distributions `D` on `X`. -/
def IsQuantumPACLearnerFor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} (hX : ∀ ψ ∈ X, ‖ψ‖ = 1)
    (t : ℕ) (ε δ : ℝ) (C : ConceptClass X Bool) : Prop :=
  ∃ L : QuantumLearner X t,
    ∀ (D : FinDist X) (c : X → Bool), c ∈ C →
      (L.prob (matrixTensorPower t (exampleState D c))
        (isDensityMatrix_matrixTensorPower t (isDensityMatrix_exampleState hX D c))
        {ω | ε < D.conceptDist (L.decode ω) c}).toReal ≤ δ

theorem isQuantumPACLearnerFor_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1}
    {t : ℕ} {ε δ : ℝ} {C : ConceptClass X Bool} :
    IsQuantumPACLearnerFor hX t ε δ C ↔
      ∃ L : QuantumLearner X t,
        ∀ (D : FinDist X) (c : X → Bool), c ∈ C →
          (L.prob (matrixTensorPower t (exampleState D c))
            (isDensityMatrix_matrixTensorPower t (isDensityMatrix_exampleState hX D c))
            {ω | ε < D.conceptDist (L.decode ω) c}).toReal ≤ δ :=
  Iff.rfl

/-- A concept class `C` over quantum states `X` is PAC-learnable from quantum examples if for
every `ε, δ ∈ (0, 1)` there exists a finite sample complexity `t` achieving `(ε, δ)`-PAC
learning. -/
def IsQuantumPACLearnable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} (hX : ∀ ψ ∈ X, ‖ψ‖ = 1)
    (C : ConceptClass X Bool) : Prop :=
  ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
    ∃ t : ℕ, IsQuantumPACLearnerFor hX t ε δ C

theorem isQuantumPACLearnable_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1}
    {C : ConceptClass X Bool} :
    IsQuantumPACLearnable hX C ↔
      ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        ∃ t : ℕ, IsQuantumPACLearnerFor hX t ε δ C :=
  Iff.rfl

/-- Quantum sample complexity `t_{Q, C}(ε, δ) ∈ ℕ∞`, defined as the minimum sample size `t`
achieving `(ε, δ)`-PAC learning from quantum examples, or `⊤` (`∞`) if no finite `t` suffices. -/
noncomputable def quantumSampleComplexity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} (hX : ∀ ψ ∈ X, ‖ψ‖ = 1)
    (C : ConceptClass X Bool) (ε δ : ℝ) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : IsQuantumPACLearnerFor hX t ε δ C), (t : ℕ∞)

theorem quantumSampleComplexity_le_of_isLearner {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1}
    {t : ℕ} {ε δ : ℝ} {C : ConceptClass X Bool}
    (h : IsQuantumPACLearnerFor hX t ε δ C) :
    quantumSampleComplexity hX C ε δ ≤ (t : ℕ∞) :=
  iInf₂_le t h

theorem le_quantumSampleComplexity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1}
    {ε δ : ℝ} {C : ConceptClass X Bool} {b : ℕ∞}
    (hb : ∀ t : ℕ, IsQuantumPACLearnerFor hX t ε δ C → b ≤ (t : ℕ∞)) :
    b ≤ quantumSampleComplexity hX C ε δ :=
  le_iInf₂ hb

theorem le_quantumSampleComplexity_toENNReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1}
    {ε δ : ℝ} {C : ConceptClass X Bool} {b : ℝ≥0∞}
    (hb : ∀ t : ℕ, IsQuantumPACLearnerFor hX t ε δ C → b ≤ (t : ℝ≥0∞)) :
    b ≤ (quantumSampleComplexity hX C ε δ : ℝ≥0∞) := by
  by_cases htop : quantumSampleComplexity hX C ε δ = ⊤
  · rw [htop]; simp
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hk]
    have hex : ∃ t : ℕ, t ≤ k ∧ IsQuantumPACLearnerFor hX t ε δ C := by
      by_contra hall
      push Not at hall
      have hge : ((k + 1 : ℕ) : ℕ∞) ≤ quantumSampleComplexity hX C ε δ :=
        le_quantumSampleComplexity fun t ht => by
          have : k < t := lt_of_not_ge fun hle => hall t hle ht
          exact Nat.cast_le.mpr this
      rw [← hk] at hge
      have : k + 1 ≤ k := Nat.cast_le.mp hge
      omega
    obtain ⟨t, htk, ht⟩ := hex
    exact (hb t ht).trans (by exact_mod_cast htk)

theorem quantumSampleComplexity_eq_top_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1}
    {ε δ : ℝ} {C : ConceptClass X Bool} :
    quantumSampleComplexity hX C ε δ = ⊤ ↔ ∀ t : ℕ, ¬ IsQuantumPACLearnerFor hX t ε δ C := by
  simp [quantumSampleComplexity]

/-! ### Multi-copy (`k`-copy) quantum PAC learning -/

/-- The `k`-copy classical-quantum example density matrix
`∑_ψ D(ψ) |ψ⟩⟨ψ|^{⊗k} ⊗ |c(ψ)⟩⟨c(ψ)|` on `ℂ^{Fin k → ι} ⊗ ℂ^2`. -/
noncomputable def kCopyExampleState {ι : Type*} {X : Set (EuclideanSpace ℂ ι)}
    (k : ℕ) (D : FinDist X) (c : X → Bool) :
    Matrix ((Fin k → ι) × Bool) ((Fin k → ι) × Bool) ℂ :=
  ∑ x ∈ D.supp, D.prob x • (pureState (vecTensorPower k x.1) ⊗ₖ pureState (ketBool (c x)))

theorem kCopyExampleState_eq_sum {ι : Type*} {X : Set (EuclideanSpace ℂ ι)}
    (k : ℕ) (D : FinDist X) (c : X → Bool) :
    kCopyExampleState k D c =
      ∑ x ∈ D.supp, D.prob x • (pureState (vecTensorPower k x.1) ⊗ₖ pureState (ketBool (c x))) := by
  rw [kCopyExampleState]

theorem isDensityMatrix_kCopyExampleState {ι : Type*} [Fintype ι]
    {X : Set (EuclideanSpace ℂ ι)} (hX : ∀ ψ ∈ X, ‖ψ‖ = 1)
    (k : ℕ) (D : FinDist X) (c : X → Bool) :
    IsDensityMatrix (kCopyExampleState k D c) := by
  constructor
  · refine posSemidef_sum D.supp fun x _ => ?_
    exact ((posSemidef_pureState _).kronecker (posSemidef_pureState _)).smul (D.prob_nonneg x)
  · unfold kCopyExampleState
    rw [Matrix.trace_sum]
    have hterm : ∀ x ∈ D.supp,
        (D.prob x • (pureState (vecTensorPower k x.1) ⊗ₖ pureState (ketBool (c x)))).trace =
          (D.prob x : ℂ) := by
      intro x _
      rw [Matrix.trace_smul, Matrix.trace_kronecker, trace_pureState, trace_pureState,
        norm_vecTensorPower, hX x.1 x.2, one_pow, norm_ketBool]
      simp [Complex.real_smul]
    rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, D.sum_prob, Complex.ofReal_one]

/-- A quantum learner taking `t` examples of the form `(|ψ⟩^{⊗k}, c(|ψ⟩))`. -/
structure KCopyQuantumLearner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Set (EuclideanSpace ℂ ι)) (k t : ℕ) where
  /-- Outcome space of the measurement and classical post-processing. -/
  Outcome : Type
  /-- Measurable structure on `Outcome`. -/
  [measurableSpace : MeasurableSpace Outcome]
  /-- Hypothesis decoding map. -/
  decode : Outcome → X → Bool
  /-- Pointwise measurability of hypothesis evaluation. -/
  measurable_eval : ∀ x : X, Measurable fun ω => decode ω x
  /-- Output probability measure for each `t`-sample `k`-copy density matrix. -/
  prob : ∀ (ρ : Matrix (Fin t → (Fin k → ι) × Bool) (Fin t → (Fin k → ι) × Bool) ℂ),
    IsDensityMatrix ρ → MeasureTheory.Measure Outcome
  /-- Probability measure instance. -/
  [isProb : ∀ ρ hρ, MeasureTheory.IsProbabilityMeasure (prob ρ hρ)]
  /-- POVM effect matrix for each measurable outcome event. -/
  effect : Set Outcome →
    Matrix (Fin t → (Fin k → ι) × Bool) (Fin t → (Fin k → ι) × Bool) ℂ
  /-- Positivity of effect matrices. -/
  effect_posSemidef : ∀ S, MeasurableSet S → (effect S).PosSemidef
  /-- Complementary effects sum to the identity. -/
  effect_compl : ∀ S, MeasurableSet S → effect Sᶜ = 1 - effect S
  /-- Born rule. -/
  prob_eq_trace : ∀ ρ hρ S, MeasurableSet S →
    (prob ρ hρ S).toReal = (effect S * ρ).trace.re

attribute [scoped instance] KCopyQuantumLearner.measurableSpace KCopyQuantumLearner.isProb

/-- `(ε, δ)`-PAC learnability with `t` examples of `k` copies `(|ψ⟩^{⊗k}, c(|ψ⟩))`. -/
def IsKCopyQuantumPACLearnerFor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} (hX : ∀ ψ ∈ X, ‖ψ‖ = 1)
    (k t : ℕ) (ε δ : ℝ) (C : ConceptClass X Bool) : Prop :=
  ∃ L : KCopyQuantumLearner X k t,
    ∀ (D : FinDist X) (c : X → Bool), c ∈ C →
      (L.prob (matrixTensorPower t (kCopyExampleState k D c))
        (isDensityMatrix_matrixTensorPower t (isDensityMatrix_kCopyExampleState hX k D c))
        {ω | ε < D.conceptDist (L.decode ω) c}).toReal ≤ δ

theorem isKCopyQuantumPACLearnerFor_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1}
    {k t : ℕ} {ε δ : ℝ} {C : ConceptClass X Bool} :
    IsKCopyQuantumPACLearnerFor hX k t ε δ C ↔
      ∃ L : KCopyQuantumLearner X k t,
        ∀ (D : FinDist X) (c : X → Bool), c ∈ C →
          (L.prob (matrixTensorPower t (kCopyExampleState k D c))
            (isDensityMatrix_matrixTensorPower t (isDensityMatrix_kCopyExampleState hX k D c))
            {ω | ε < D.conceptDist (L.decode ω) c}).toReal ≤ δ :=
  Iff.rfl

/-- A concept class `C` is PAC-learnable with copy-count schedule `k : ℝ → ℝ → ℕ` if for every
`ε, δ ∈ (0, 1)` there exists a finite `t` achieving `(ε, δ)`-PAC learning with `k ε δ` copies
per example. -/
def IsKCopyQuantumPACLearnable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} (hX : ∀ ψ ∈ X, ‖ψ‖ = 1)
    (k : ℝ → ℝ → ℕ) (C : ConceptClass X Bool) : Prop :=
  ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
    ∃ t : ℕ, IsKCopyQuantumPACLearnerFor hX (k ε δ) t ε δ C

theorem isKCopyQuantumPACLearnable_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {hX : ∀ ψ ∈ X, ‖ψ‖ = 1}
    {k : ℝ → ℝ → ℕ} {C : ConceptClass X Bool} :
    IsKCopyQuantumPACLearnable hX k C ↔
      ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
        ∃ t : ℕ, IsKCopyQuantumPACLearnerFor hX (k ε δ) t ε δ C :=
  Iff.rfl

/-! ### Nontriviality and opposite pairs -/

/-- A concept class is **nontrivial** (Blumer–Ehrenfeucht–Haussler–Warmuth 1989) if there
exist two concepts that agree on at least one point and disagree on at least one point. -/
def IsNontrivial {α : Type*} (C : ConceptClass α Bool) : Prop :=
  ∃ c₁ ∈ C, ∃ c₂ ∈ C, ∃ x₀ x₁ : α, c₁ x₀ = c₂ x₀ ∧ c₁ x₁ ≠ c₂ x₁

theorem isNontrivial_iff {α : Type*} {C : ConceptClass α Bool} :
    IsNontrivial C ↔ ∃ c₁ ∈ C, ∃ c₂ ∈ C, ∃ x₀ x₁ : α, c₁ x₀ = c₂ x₀ ∧ c₁ x₁ ≠ c₂ x₁ :=
  Iff.rfl

/-- Every concept class with VC-dimension at least `2` is nontrivial. -/
theorem isNontrivial_of_two_le_evcDim {α : Type*} {C : ConceptClass α Bool}
    (hd : (2 : ℕ∞) ≤ evcDim C) : IsNontrivial C := by
  have hne : ∃ W : Finset α, SetShatters C ↑W ∧ 2 ≤ W.card := by
    by_contra hall
    push Not at hall
    have hle : evcDim C ≤ 1 := evcDim_le_iff.mpr fun W hW =>
      Nat.cast_le.mpr (Nat.lt_succ_iff.mp (hall W hW))
    exact absurd (hd.trans hle) (by decide)
  obtain ⟨W, hW, hcard⟩ := hne
  obtain ⟨x₀, hx₀, x₁, hx₁, hne'⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hcard)
  obtain ⟨c₁, hc₁, h1⟩ := hW ∅ (Set.empty_subset _)
  obtain ⟨c₂, hc₂, h2⟩ := hW {x₁} (Set.singleton_subset_iff.mpr hx₁)
  refine ⟨c₁, hc₁, c₂, hc₂, x₀, x₁, ?_, ?_⟩
  · have h10 : c₁ x₀ = false := by
      by_contra h
      have htrue : c₁ x₀ = true := by cases hc : c₁ x₀ <;> simp_all
      have hm : x₀ ∈ c₁ ⁻¹' {true} ∩ ↑W := ⟨htrue, hx₀⟩
      rw [h1] at hm; exact hm
    have h20 : c₂ x₀ = false := by
      by_contra h
      have htrue : c₂ x₀ = true := by cases hc : c₂ x₀ <;> simp_all
      have hm : x₀ ∈ c₂ ⁻¹' {true} ∩ ↑W := ⟨htrue, hx₀⟩
      rw [h2, Set.mem_singleton_iff] at hm
      exact hne' hm
    rw [h10, h20]
  · have h11 : c₁ x₁ = false := by
      by_contra h
      have htrue : c₁ x₁ = true := by cases hc : c₁ x₁ <;> simp_all
      have hm : x₁ ∈ c₁ ⁻¹' {true} ∩ ↑W := ⟨htrue, hx₁⟩
      rw [h1] at hm; exact hm
    have h21 : c₂ x₁ = true := by
      have hm : x₁ ∈ c₂ ⁻¹' {true} ∩ ↑W := by rw [h2]; exact Set.mem_singleton x₁
      exact hm.1
    rw [h11, h21]; decide

/-- **Definition 1** (`main.tex:132-134`): A pair of quantum states `{|ψ⟩, |ψ'⟩}` in `X` is an
**opposite pair** with respect to `C` if there exist `c, c' ∈ C` such that
`c(|ψ⟩) = c'(|ψ'⟩) = true` and `c(|ψ'⟩) = c'(|ψ⟩) = false`. -/
def IsOppositePair {ι : Type*} {X : Set (EuclideanSpace ℂ ι)}
    (C : ConceptClass X Bool) (ψ ψ' : X) : Prop :=
  ∃ c ∈ C, ∃ c' ∈ C, c ψ = true ∧ c' ψ' = true ∧ c ψ' = false ∧ c' ψ = false

theorem isOppositePair_iff {ι : Type*} {X : Set (EuclideanSpace ℂ ι)}
    {C : ConceptClass X Bool} {ψ ψ' : X} :
    IsOppositePair C ψ ψ' ↔
      ∃ c ∈ C, ∃ c' ∈ C, c ψ = true ∧ c' ψ' = true ∧ c ψ' = false ∧ c' ψ = false :=
  Iff.rfl

/-- Every concept class with VC-dimension at least `2` has at least one opposite pair. -/
theorem exists_isOppositePair_of_two_le_evcDim {ι : Type*} {X : Set (EuclideanSpace ℂ ι)}
    {C : ConceptClass X Bool} (hd : (2 : ℕ∞) ≤ evcDim C) :
    ∃ ψ ψ' : X, IsOppositePair C ψ ψ' := by
  have hne : ∃ W : Finset X, SetShatters C ↑W ∧ 2 ≤ W.card := by
    by_contra hall
    push Not at hall
    have hle : evcDim C ≤ 1 := evcDim_le_iff.mpr fun W hW =>
      Nat.cast_le.mpr (Nat.lt_succ_iff.mp (hall W hW))
    exact absurd (hd.trans hle) (by decide)
  obtain ⟨W, hW, hcard⟩ := hne
  obtain ⟨ψ, hψ, ψ', hψ', hne'⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hcard)
  obtain ⟨c, hc, h1⟩ := hW {ψ} (Set.singleton_subset_iff.mpr hψ)
  obtain ⟨c', hc', h2⟩ := hW {ψ'} (Set.singleton_subset_iff.mpr hψ')
  refine ⟨ψ, ψ', c, hc, c', hc', ?_, ?_, ?_, ?_⟩
  · exact (h1.symm ▸ Set.mem_singleton ψ).1
  · exact (h2.symm ▸ Set.mem_singleton ψ').1
  · by_contra h
    have ht : c ψ' = true := by cases hcψ : c ψ' <;> simp_all
    have hm : ψ' ∈ ({ψ} : Set X) := h1 ▸ ⟨ht, hψ'⟩
    exact hne' hm.symm
  · by_contra h
    have ht : c' ψ = true := by cases hcψ : c' ψ <;> simp_all
    have hm : ψ ∈ ({ψ'} : Set X) := h2 ▸ ⟨ht, hψ⟩
    exact hne' hm

/-- Maximum squared overlap `F = sup |⟨ψ | ψ'⟩|^2` over all opposite pairs of quantum states
with respect to `C` (returns `0` if `C` has no opposite pairs). -/
noncomputable def maxOppositeFidelity {ι : Type*} [Fintype ι]
    {X : Set (EuclideanSpace ℂ ι)} (C : ConceptClass X Bool) : ℝ :=
  sSup {r : ℝ | ∃ ψ ψ' : X, IsOppositePair C ψ ψ' ∧ r = ‖inner ℂ ψ.1 ψ'.1‖ ^ 2}

theorem maxOppositeFidelity_bddAbove {ι : Type*} [Fintype ι]
    {X : Set (EuclideanSpace ℂ ι)} (hX : ∀ ψ ∈ X, ‖ψ‖ = 1) (C : ConceptClass X Bool) :
    BddAbove {r : ℝ | ∃ ψ ψ' : X, IsOppositePair C ψ ψ' ∧ r = ‖inner ℂ ψ.1 ψ'.1‖ ^ 2} := by
  refine ⟨1, ?_⟩
  rintro r ⟨ψ, ψ', -, rfl⟩
  have hcs : ‖inner ℂ ψ.1 ψ'.1‖ ≤ 1 := by
    calc
      ‖inner ℂ ψ.1 ψ'.1‖ ≤ ‖ψ.1‖ * ‖ψ'.1‖ := norm_inner_le_norm ψ.1 ψ'.1
      _ = 1 := by rw [hX ψ.1 ψ.2, hX ψ'.1 ψ'.2, mul_one]
  nlinarith [norm_nonneg (inner ℂ ψ.1 ψ'.1)]

theorem maxOppositeFidelity_le_one {ι : Type*} [Fintype ι]
    {X : Set (EuclideanSpace ℂ ι)} (hX : ∀ ψ ∈ X, ‖ψ‖ = 1) (C : ConceptClass X Bool) :
    maxOppositeFidelity C ≤ 1 := by
  unfold maxOppositeFidelity
  by_cases hne : {r : ℝ | ∃ ψ ψ' : X, IsOppositePair C ψ ψ' ∧ r = ‖inner ℂ ψ.1 ψ'.1‖ ^ 2}.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨ψ, ψ', -, rfl⟩
    have hcs : ‖inner ℂ ψ.1 ψ'.1‖ ≤ 1 := by
      calc
        ‖inner ℂ ψ.1 ψ'.1‖ ≤ ‖ψ.1‖ * ‖ψ'.1‖ := norm_inner_le_norm ψ.1 ψ'.1
        _ = 1 := by rw [hX ψ.1 ψ.2, hX ψ'.1 ψ'.2, mul_one]
    nlinarith [norm_nonneg (inner ℂ ψ.1 ψ'.1)]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact zero_le_one

theorem maxOppositeFidelity_le_of_forall {ι : Type*} [Fintype ι]
    {X : Set (EuclideanSpace ℂ ι)} {C : ConceptClass X Bool} {b : ℝ} (hb0 : 0 ≤ b)
    (h : ∀ ψ ψ' : X, IsOppositePair C ψ ψ' → ‖inner ℂ ψ.1 ψ'.1‖ ^ 2 ≤ b) :
    maxOppositeFidelity C ≤ b := by
  unfold maxOppositeFidelity
  by_cases hne : {r : ℝ | ∃ ψ ψ' : X, IsOppositePair C ψ ψ' ∧ r = ‖inner ℂ ψ.1 ψ'.1‖ ^ 2}.Nonempty
  · refine csSup_le hne ?_
    rintro r ⟨ψ, ψ', hopp, rfl⟩
    exact h ψ ψ' hopp
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hb0

theorem le_maxOppositeFidelity {ι : Type*} [Fintype ι]
    {X : Set (EuclideanSpace ℂ ι)} (hX : ∀ ψ ∈ X, ‖ψ‖ = 1) {C : ConceptClass X Bool}
    {ψ ψ' : X} (hopp : IsOppositePair C ψ ψ') :
    ‖inner ℂ ψ.1 ψ'.1‖ ^ 2 ≤ maxOppositeFidelity C :=
  le_csSup (maxOppositeFidelity_bddAbove hX C) ⟨ψ, ψ', hopp, rfl⟩

/-! ### Quantum Chernoff distance and `Λ_C(α)` -/

/-- Support-projected fractional power `ρ^s` of a positive semidefinite matrix `ρ` via
continuous functional calculus: maps positive eigenvalues `λ` to `λ^s` and `0` to `0`
(giving the support projection at `s = 0`, `ρ` at `s = 1`, and `CFC.rpow ρ s` for `s > 0`). -/
noncomputable def posPow {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : Matrix κ κ ℂ) (s : ℝ) : Matrix κ κ ℂ :=
  cfc (fun x : ℝ => if 0 < x then x ^ s else 0) ρ

theorem posPow_eq_cfc {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ : Matrix κ κ ℂ) (s : ℝ) :
    posPow ρ s = cfc (fun x : ℝ => if 0 < x then x ^ s else 0) ρ := by
  rw [posPow]

/-- The quantum Chernoff overlap `Q(ρ, σ) = inf_{s ∈ [0, 1]} Re Tr(ρ^s σ^{1-s})`. -/
noncomputable def quantumChernoffOverlap {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ σ : Matrix κ κ ℂ) : ℝ :=
  sInf ((fun s : ℝ => (posPow ρ s * posPow σ (1 - s)).trace.re) '' Set.Icc (0 : ℝ) 1)

theorem quantumChernoffOverlap_eq_sInf {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ σ : Matrix κ κ ℂ) :
    quantumChernoffOverlap ρ σ =
      sInf ((fun s : ℝ => (posPow ρ s * posPow σ (1 - s)).trace.re) '' Set.Icc (0 : ℝ) 1) := by
  rw [quantumChernoffOverlap]

/-- The quantum Chernoff distance `C_Q(ρ, σ) = -ln Q(ρ, σ) ∈ ℝ≥0∞` (`main.tex:250`), taking
value `⊤` when `Q(ρ, σ) = 0`. -/
noncomputable def quantumChernoffDist {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ σ : Matrix κ κ ℂ) : ℝ≥0∞ :=
  negLogENNReal (quantumChernoffOverlap ρ σ)

theorem quantumChernoffDist_eq_negLog {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ρ σ : Matrix κ κ ℂ) :
    quantumChernoffDist ρ σ = negLogENNReal (quantumChernoffOverlap ρ σ) := by
  rw [quantumChernoffDist]

/-- The quantum sample-complexity lower-bound functional `Λ_C(α)` (`main.tex:244`):
`inf { C_Q(σ_D^c, σ_{D'}^{c'}) | c, c' ∈ C, dist_{D,D'}(c, c') > α, d_TV(D, D') ≤ α / 6 }`. -/
noncomputable def lambdaFunc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} (C : ConceptClass X Bool) (α : ℝ) : ℝ≥0∞ :=
  ⨅ (D : FinDist X) (D' : FinDist X) (c : X → Bool) (c' : X → Bool)
    (_ : c ∈ C) (_ : c' ∈ C) (_ : α < D.minConceptDist D' c c')
    (_ : D.tvDist D' ≤ α / 6),
    quantumChernoffDist (exampleState D c) (exampleState D' c')

theorem lambdaFunc_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {C : ConceptClass X Bool} {α : ℝ}
    {D D' : FinDist X} {c c' : X → Bool}
    (hc : c ∈ C) (hc' : c' ∈ C)
    (hdist : α < D.minConceptDist D' c c') (htv : D.tvDist D' ≤ α / 6) :
    lambdaFunc C α ≤ quantumChernoffDist (exampleState D c) (exampleState D' c') :=
  iInf_le_of_le D <| iInf_le_of_le D' <| iInf_le_of_le c <| iInf_le_of_le c' <|
    iInf_le_of_le hc <| iInf_le_of_le hc' <| iInf_le_of_le hdist <| iInf_le_of_le htv le_rfl

theorem le_lambdaFunc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {C : ConceptClass X Bool} {α : ℝ} {b : ℝ≥0∞}
    (hb : ∀ (D D' : FinDist X) (c c' : X → Bool), c ∈ C → c' ∈ C →
      α < D.minConceptDist D' c c' → D.tvDist D' ≤ α / 6 →
      b ≤ quantumChernoffDist (exampleState D c) (exampleState D' c')) :
    b ≤ lambdaFunc C α := by
  unfold lambdaFunc
  exact le_iInf fun D => le_iInf fun D' => le_iInf fun c => le_iInf fun c' =>
    le_iInf fun hc => le_iInf fun hc' => le_iInf fun hdist => le_iInf fun htv =>
      hb D D' c c' hc hc' hdist htv

/-! ### Opposite density-matrix pairs (Definition 2) and `B_C` -/

/-- **Definition 2** (`main.tex:331-346`): A pair of density matrices `(σ, σ')` is an
**opposite pair** with respect to `C` if there exist finitely supported distributions `D₁, D₂`
on `X` and concepts `c, c' ∈ C` such that `c = 1, c' = 0` on `supp(D₁)`,
`c = 0, c' = 1` on `supp(D₂)`, `σ = ∑ D₁(ψ) |ψ⟩⟨ψ|`, and `σ' = ∑ D₂(ψ') |ψ'⟩⟨ψ'|`. -/
def IsOppositeDensityPair {ι : Type*}
    {X : Set (EuclideanSpace ℂ ι)} (C : ConceptClass X Bool)
    (σ σ' : Matrix ι ι ℂ) : Prop :=
  ∃ (D₁ D₂ : FinDist X) (c : X → Bool) (c' : X → Bool),
    c ∈ C ∧ c' ∈ C ∧
    (∀ x ∈ D₁.supp, c x = true ∧ c' x = false) ∧
    (∀ x ∈ D₂.supp, c x = false ∧ c' x = true) ∧
    σ = ∑ x ∈ D₁.supp, D₁.prob x • pureState x.1 ∧
    σ' = ∑ x ∈ D₂.supp, D₂.prob x • pureState x.1

theorem isOppositeDensityPair_iff {ι : Type*}
    {X : Set (EuclideanSpace ℂ ι)} {C : ConceptClass X Bool} {σ σ' : Matrix ι ι ℂ} :
    IsOppositeDensityPair C σ σ' ↔
      ∃ (D₁ D₂ : FinDist X) (c : X → Bool) (c' : X → Bool),
        c ∈ C ∧ c' ∈ C ∧
        (∀ x ∈ D₁.supp, c x = true ∧ c' x = false) ∧
        (∀ x ∈ D₂.supp, c x = false ∧ c' x = true) ∧
        σ = ∑ x ∈ D₁.supp, D₁.prob x • pureState x.1 ∧
        σ' = ∑ x ∈ D₂.supp, D₂.prob x • pureState x.1 :=
  Iff.rfl

/-- The mixed-state opposite-pair upper bound `B_C` (`main.tex:354`):
`inf_{σ, σ' opp., η ∈ [0, 1]} C_Q(η σ ⊗ |1⟩⟨1| + (1-η) σ' ⊗ |0⟩⟨0|,
  η σ ⊗ |0⟩⟨0| + (1-η) σ' ⊗ |1⟩⟨1|)`. -/
noncomputable def mixedOppositeBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} (C : ConceptClass X Bool) : ℝ≥0∞ :=
  ⨅ (σ : Matrix ι ι ℂ) (σ' : Matrix ι ι ℂ) (_ : IsOppositeDensityPair C σ σ')
    (η : ℝ) (_ : 0 ≤ η) (_ : η ≤ 1),
    quantumChernoffDist
      (η • (σ ⊗ₖ pureState (ketBool true)) + (1 - η) • (σ' ⊗ₖ pureState (ketBool false)))
      (η • (σ ⊗ₖ pureState (ketBool false)) + (1 - η) • (σ' ⊗ₖ pureState (ketBool true)))

theorem le_mixedOppositeBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {C : ConceptClass X Bool} {b : ℝ≥0∞}
    (hb : ∀ (σ σ' : Matrix ι ι ℂ), IsOppositeDensityPair C σ σ' →
      ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
        b ≤ quantumChernoffDist
          (η • (σ ⊗ₖ pureState (ketBool true)) + (1 - η) • (σ' ⊗ₖ pureState (ketBool false)))
          (η • (σ ⊗ₖ pureState (ketBool false)) + (1 - η) • (σ' ⊗ₖ pureState (ketBool true)))) :
    b ≤ mixedOppositeBound C := by
  unfold mixedOppositeBound
  exact le_iInf fun σ => le_iInf fun σ' => le_iInf fun hopp =>
    le_iInf fun η => le_iInf fun h0 => le_iInf fun h1 => hb σ σ' hopp η h0 h1

theorem mixedOppositeBound_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Set (EuclideanSpace ℂ ι)} {C : ConceptClass X Bool}
    {σ σ' : Matrix ι ι ℂ} (hopp : IsOppositeDensityPair C σ σ')
    {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    mixedOppositeBound C ≤ quantumChernoffDist
      (η • (σ ⊗ₖ pureState (ketBool true)) + (1 - η) • (σ' ⊗ₖ pureState (ketBool false)))
      (η • (σ ⊗ₖ pureState (ketBool false)) + (1 - η) • (σ' ⊗ₖ pureState (ketBool true))) :=
  iInf_le_of_le σ <| iInf_le_of_le σ' <| iInf_le_of_le hopp <|
    iInf_le_of_le η <| iInf_le_of_le h0 <| iInf_le_of_le h1 le_rfl

/-! ### Gram matrices and smallest eigenvalue -/

/-- The Gram matrix `G_{i, j} = ⟨ψ_i | ψ_j⟩` of a finite family of quantum states. -/
noncomputable def stateGramMatrix {ι : Type*} [Fintype ι] {N : ℕ}
    (ψ : Fin N → EuclideanSpace ℂ ι) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.gram ℂ ψ

@[simp] theorem stateGramMatrix_apply {ι : Type*} [Fintype ι] {N : ℕ}
    (ψ : Fin N → EuclideanSpace ℂ ι) (i j : Fin N) :
    stateGramMatrix ψ i j = inner ℂ (ψ i) (ψ j) :=
  Matrix.gram_apply ψ i j

theorem stateGramMatrix_posSemidef {ι : Type*} [Fintype ι] {N : ℕ}
    (ψ : Fin N → EuclideanSpace ℂ ι) :
    (stateGramMatrix ψ).PosSemidef := by
  let H : Matrix ι (Fin N) ℂ := fun k j => (ψ j).ofLp k
  have hG : stateGramMatrix ψ = Hᴴ * H := by
    ext i j
    rw [stateGramMatrix_apply, PiLp.inner_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_apply]
    simp [RCLike.inner_apply, H, mul_comm]
  rw [hG]
  exact posSemidef_conjTranspose_mul_self H

/-- Minimum eigenvalue `λ_min(G)` of a Hermitian `N × N` complex matrix (for `N ≥ 1`, defined
via the spectral eigenvalues of `hG`). -/
noncomputable def minEigenvalue {N : ℕ} [NeZero N] {G : Matrix (Fin N) (Fin N) ℂ}
    (hG : G.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hG.eigenvalues

theorem minEigenvalue_le {N : ℕ} [NeZero N] {G : Matrix (Fin N) (Fin N) ℂ}
    (hG : G.IsHermitian) (i : Fin N) :
    minEigenvalue hG ≤ hG.eigenvalues i :=
  Finset.inf'_le hG.eigenvalues (Finset.mem_univ i)

theorem le_minEigenvalue {N : ℕ} [NeZero N] {G : Matrix (Fin N) (Fin N) ℂ}
    (hG : G.IsHermitian) {r : ℝ} (hr : ∀ i : Fin N, r ≤ hG.eigenvalues i) :
    r ≤ minEigenvalue hG :=
  Finset.le_inf' Finset.univ_nonempty hG.eigenvalues fun i _ => hr i

theorem exists_eigenvalue_eq_minEigenvalue {N : ℕ} [NeZero N] {G : Matrix (Fin N) (Fin N) ℂ}
    (hG : G.IsHermitian) :
    ∃ i : Fin N, hG.eigenvalues i = minEigenvalue hG := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hG.eigenvalues
  exact ⟨i, hi.symm⟩

end Papers.arxiv_2607_07572
