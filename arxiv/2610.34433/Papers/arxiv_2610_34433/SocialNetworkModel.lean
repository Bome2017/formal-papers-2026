module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunus Alp Biyikoglu, R. Srikant,
   "Non-Ergodic Markovian Mirror Descent with Unbounded Noise", arXiv:2610.34433,
   https://arxiv.org/abs/2610.34433. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34433.FinitePoisson
public import Papers.arxiv_2610_34433.PeriodicChains
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import PaperLib.Probability.MarkovChain.HarrisErgodic
public import PaperLib.InformationTheory.Entropy.Shannon

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Social Network Opinion-Dynamics Model, Augmented Pair Chain, and Log-Likelihood Uniqueness

Formalizes Section 2.1 and Appendix A.1 of `arXiv:2610.34433` under standard Lean axioms:
- Parameter spaces `Ω_r` (`nodeParamSet`) and `Ω` (`networkParamSet`);
- Bernoulli opinion-dynamics Markov chain `{X_t}` (`opinionMatrix`) and augmented pair chain
  `{Y_t^{(i)} = (X_t, X_{t+1}(i))}` (`pairMatrix`), with stationary distributions, finite-prefix
  trajectory law correspondence, and finite irreducible Harris recurrence;
- Simplex bijection `Φ`, `Φ⁻¹` (`phiTransform`, `phiInvTransform`), empirical log-likelihood
  discrepancy, a.s. empirical TV convergence, ML consistency bridge, and KL-divergence uniqueness.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped BigOperators Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2610_34433

/-! ### Parameter spaces `Ω_r` and `Ω` -/

/-- Single-node parameter space `Ω_r` of nonnegative simplex vectors with last coordinate at
least `b_min`. -/
def nodeParamSet (p : ℕ) (b_min : ℝ) : Set (EuclideanSpace ℝ (Fin (p + 1))) :=
  {ω | (∀ k, 0 ≤ ω k) ∧ b_min ≤ ω (Fin.last p) ∧ ∑ k, ω k = 1}

/-- Definitional formula for `nodeParamSet`. -/
theorem nodeParamSet_def (p : ℕ) (b_min : ℝ) :
    nodeParamSet p b_min =
      {ω : EuclideanSpace ℝ (Fin (p + 1)) |
        (∀ k, 0 ≤ ω k) ∧ b_min ≤ ω (Fin.last p) ∧ ∑ k, ω k = 1} := by rfl

/-- Membership characterization for `nodeParamSet`. -/
@[simp]
theorem mem_nodeParamSet_iff {p : ℕ} {b_min : ℝ} {ω : EuclideanSpace ℝ (Fin (p + 1))} :
    ω ∈ nodeParamSet p b_min ↔ (∀ k, 0 ≤ ω k) ∧ b_min ≤ ω (Fin.last p) ∧ ∑ k, ω k = 1 := by
  exact Iff.rfl

/-- `nodeParamSet p b_min` is the intersection of the standard simplex with the half-space
`b_min ≤ ω (Fin.last p)`. -/
theorem nodeParamSet_eq_stdSimplex_inter (p : ℕ) (b_min : ℝ) :
    nodeParamSet p b_min =
      Optimization.stdSimplex (Fin (p + 1)) ∩ {ω | b_min ≤ ω (Fin.last p)} := by
  ext ω
  simp only [mem_nodeParamSet_iff, mem_inter_iff, Optimization.mem_stdSimplex_iff, mem_ofPred_eq]
  tauto

/-- Every point of `nodeParamSet p b_min` lies in the standard simplex. -/
theorem nodeParamSet_subset_stdSimplex (p : ℕ) (b_min : ℝ) :
    nodeParamSet p b_min ⊆ Optimization.stdSimplex (Fin (p + 1)) := by
  rw [nodeParamSet_eq_stdSimplex_inter]
  exact inter_subset_left

/-- Convexity of `nodeParamSet p b_min`. -/
theorem convex_nodeParamSet (p : ℕ) (b_min : ℝ) : Convex ℝ (nodeParamSet p b_min) := by
  rw [nodeParamSet_eq_stdSimplex_inter]
  refine Optimization.convex_stdSimplex.inter ?_
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  calc
    b_min = (a + b) * b_min := by rw [hab, one_mul]
    _ = a * b_min + b * b_min := by ring
    _ ≤ a * x (Fin.last p) + b * y (Fin.last p) :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

/-- Closedness of `nodeParamSet p b_min`. -/
theorem isClosed_nodeParamSet (p : ℕ) (b_min : ℝ) : IsClosed (nodeParamSet p b_min) := by
  rw [nodeParamSet_eq_stdSimplex_inter]
  refine Optimization.isClosed_stdSimplex.inter ?_
  exact isClosed_Ici.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (Fin.last p))

/-- Compactness of `nodeParamSet p b_min`. -/
theorem isCompact_nodeParamSet (p : ℕ) (b_min : ℝ) : IsCompact (nodeParamSet p b_min) := by
  rw [nodeParamSet_eq_stdSimplex_inter]
  refine Optimization.isCompact_stdSimplex.inter_right ?_
  exact isClosed_Ici.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (Fin.last p))

/-- Nonemptiness of `nodeParamSet p b_min` whenever `b_min ≤ 1`. -/
theorem nonempty_nodeParamSet {p : ℕ} {b_min : ℝ} (hb1 : b_min ≤ 1) :
    (nodeParamSet p b_min).Nonempty := by
  refine ⟨WithLp.toLp 2 fun k : Fin (p + 1) ↦ if k = Fin.last p then (1 : ℝ) else 0, ?_⟩
  rw [mem_nodeParamSet_iff]
  refine ⟨fun k ↦ ?_, ?_, ?_⟩
  · dsimp; split_ifs <;> norm_num
  · simpa using hb1
  · simp [Finset.sum_ite_eq']

/-- Coordinate upper bound `ω k ≤ 1` on `nodeParamSet p b_min`. -/
theorem nodeParamSet_apply_le_one {p : ℕ} {b_min : ℝ} {ω : EuclideanSpace ℝ (Fin (p + 1))}
    (hω : ω ∈ nodeParamSet p b_min) (k : Fin (p + 1)) : ω k ≤ 1 := by
  calc
    ω k ≤ ∑ j : Fin (p + 1), ω j :=
      Finset.single_le_sum (fun j _ ↦ hω.1 j) (Finset.mem_univ k)
    _ = 1 := hω.2.2

/-- Whenever `nodeParamSet p b_min` is nonempty, `b_min ≤ 1`. -/
theorem le_one_of_mem_nodeParamSet {p : ℕ} {b_min : ℝ} {ω : EuclideanSpace ℝ (Fin (p + 1))}
    (hω : ω ∈ nodeParamSet p b_min) : b_min ≤ 1 :=
  hω.2.1.trans (nodeParamSet_apply_le_one hω (Fin.last p))

/-- Network parameter space `Ω = (Ω_r)^p`. -/
def networkParamSet (p : ℕ) (b_min : ℝ) : Set (Fin p → EuclideanSpace ℝ (Fin (p + 1))) :=
  {ω | ∀ i, ω i ∈ nodeParamSet p b_min}

/-- Definitional formula for `networkParamSet`. -/
theorem networkParamSet_def (p : ℕ) (b_min : ℝ) :
    networkParamSet p b_min =
      {ω : Fin p → EuclideanSpace ℝ (Fin (p + 1)) | ∀ i, ω i ∈ nodeParamSet p b_min} := by rfl

/-- Membership characterization for `networkParamSet`. -/
@[simp]
theorem mem_networkParamSet_iff {p : ℕ} {b_min : ℝ}
    {ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))} :
    ω ∈ networkParamSet p b_min ↔ ∀ i, ω i ∈ nodeParamSet p b_min := by exact Iff.rfl

private theorem networkParamSet_eq_univ_pi (p : ℕ) (b_min : ℝ) :
    networkParamSet p b_min = Set.univ.pi fun _ : Fin p ↦ nodeParamSet p b_min := by
  ext ω; simp

/-- Convexity of `networkParamSet p b_min`. -/
theorem convex_networkParamSet (p : ℕ) (b_min : ℝ) : Convex ℝ (networkParamSet p b_min) := by
  rw [networkParamSet_eq_univ_pi]
  exact convex_pi fun _ _ ↦ convex_nodeParamSet p b_min

/-- Compactness of `networkParamSet p b_min`. -/
theorem isCompact_networkParamSet (p : ℕ) (b_min : ℝ) :
    IsCompact (networkParamSet p b_min) := by
  rw [networkParamSet_eq_univ_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_nodeParamSet p b_min

/-- Nonemptiness of `networkParamSet p b_min` whenever `b_min ≤ 1`. -/
theorem nonempty_networkParamSet {p : ℕ} {b_min : ℝ} (hb1 : b_min ≤ 1) :
    (networkParamSet p b_min).Nonempty := by
  obtain ⟨ωr, hωr⟩ := nonempty_nodeParamSet (p := p) hb1
  exact ⟨fun _ ↦ ωr, fun _ ↦ hωr⟩

/-! ### Bernoulli node transition probabilities and opinion-dynamics chain `{X_t}` -/

/-- One-step Bernoulli conditional probability `P^{(i)}_{ω_r}(z | x)` for a single node. -/
noncomputable def nodeCondProb {p : ℕ} (ωr : EuclideanSpace ℝ (Fin (p + 1))) (x : Fin p → Bool)
    (z : Bool) : ℝ :=
  let prob := (∑ j : Fin p, ωr j.castSucc * (if x j then (1 : ℝ) else 0)) + ωr (Fin.last p) / 2
  if z then prob else 1 - prob

/-- Definitional formula for `nodeCondProb`. -/
theorem nodeCondProb_def {p : ℕ} (ωr : EuclideanSpace ℝ (Fin (p + 1))) (x : Fin p → Bool) :
    nodeCondProb ωr x = fun z ↦
      let prob := (∑ j : Fin p, ωr j.castSucc * (if x j then (1 : ℝ) else 0)) +
        ωr (Fin.last p) / 2
      if z then prob else 1 - prob := by rfl

/-- Evaluation formula for `nodeCondProb` at `z = true`. -/
@[simp]
theorem nodeCondProb_true {p : ℕ} (ωr : EuclideanSpace ℝ (Fin (p + 1))) (x : Fin p → Bool) :
    nodeCondProb ωr x true =
      (∑ j : Fin p, ωr j.castSucc * (if x j then (1 : ℝ) else 0)) + ωr (Fin.last p) / 2 := by
  rfl

/-- Evaluation formula for `nodeCondProb` at `z = false`. -/
@[simp]
theorem nodeCondProb_false {p : ℕ} (ωr : EuclideanSpace ℝ (Fin (p + 1))) (x : Fin p → Bool) :
    nodeCondProb ωr x false = 1 - nodeCondProb ωr x true := by rfl

/-- `nodeCondProb ωr x true + nodeCondProb ωr x false = 1`. -/
theorem nodeCondProb_true_add_false {p : ℕ} (ωr : EuclideanSpace ℝ (Fin (p + 1)))
    (x : Fin p → Bool) :
    nodeCondProb ωr x true + nodeCondProb ωr x false = 1 := by
  simp only [nodeCondProb_false]
  ring

/-- Sum of `nodeCondProb ωr x z` over `z : Bool` is `1`. -/
theorem sum_bool_nodeCondProb {p : ℕ} (ωr : EuclideanSpace ℝ (Fin (p + 1))) (x : Fin p → Bool) :
    ∑ z : Bool, nodeCondProb ωr x z = 1 := by
  rw [Fintype.sum_bool, nodeCondProb_true_add_false]

/-- Continuity of `ωr ↦ nodeCondProb ωr x z`. -/
theorem continuous_nodeCondProb {p : ℕ} (x : Fin p → Bool) (z : Bool) :
    Continuous (fun ωr : EuclideanSpace ℝ (Fin (p + 1)) ↦ nodeCondProb ωr x z) := by
  have htrue :
      Continuous (fun ωr : EuclideanSpace ℝ (Fin (p + 1)) ↦ nodeCondProb ωr x true) := by
    simp_rw [nodeCondProb_true]
    refine Continuous.add (continuous_finsetSum Finset.univ fun j _ ↦ ?_) ?_
    · exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j.castSucc).mul continuous_const
    · exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (Fin.last p)).div_const 2
  cases z
  · exact continuous_const.sub htrue
  · exact htrue

/-- Affine linearity of `ωr ↦ nodeCondProb ωr x z`. -/
theorem nodeCondProb_affine {p : ℕ} (ω₁ ω₂ : EuclideanSpace ℝ (Fin (p + 1)))
    (x : Fin p → Bool) (z : Bool) {a b : ℝ} (hab : a + b = 1) :
    nodeCondProb (a • ω₁ + b • ω₂) x z =
      a * nodeCondProb ω₁ x z + b * nodeCondProb ω₂ x z := by
  have htrue :
      nodeCondProb (a • ω₁ + b • ω₂) x true =
        a * nodeCondProb ω₁ x true + b * nodeCondProb ω₂ x true := by
    simp only [nodeCondProb_true, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    ring
  cases z
  · simp only [nodeCondProb_false, htrue]
    calc
      1 - (a * nodeCondProb ω₁ x true + b * nodeCondProb ω₂ x true)
          = (a + b) - (a * nodeCondProb ω₁ x true + b * nodeCondProb ω₂ x true) := by rw [hab]
      _ = a * (1 - nodeCondProb ω₁ x true) + b * (1 - nodeCondProb ω₂ x true) := by ring
  · exact htrue

private theorem nodeCondProb_true_bounds {p : ℕ} {b_min : ℝ}
    {ωr : EuclideanSpace ℝ (Fin (p + 1))} (hωr : ωr ∈ nodeParamSet p b_min) (x : Fin p → Bool) :
    b_min / 2 ≤ nodeCondProb ωr x true ∧ nodeCondProb ωr x true ≤ 1 - b_min / 2 := by
  have hsum : (∑ j : Fin p, ωr j.castSucc) + ωr (Fin.last p) = 1 := by
    simpa [Fin.sum_univ_castSucc] using hωr.2.2
  have hsum_nn : 0 ≤ ∑ j : Fin p, ωr j.castSucc * (if x j then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hωr.1 j.castSucc) (by split_ifs <;> norm_num)
  have hsum_le :
      ∑ j : Fin p, ωr j.castSucc * (if x j then (1 : ℝ) else 0) ≤ ∑ j : Fin p, ωr j.castSucc :=
    Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hωr.1 j.castSucc)
      (by split_ifs <;> norm_num)
  rw [nodeCondProb_true]
  constructor <;> linarith [hωr.2.1]

/-- Lower bound `b_min / 2 ≤ nodeCondProb ωr x z` on `nodeParamSet p b_min`. -/
theorem nodeCondProb_ge_half_b_min {p : ℕ} {b_min : ℝ}
    {ωr : EuclideanSpace ℝ (Fin (p + 1))} (hωr : ωr ∈ nodeParamSet p b_min)
    (x : Fin p → Bool) (z : Bool) :
    b_min / 2 ≤ nodeCondProb ωr x z := by
  obtain ⟨hlo, hhi⟩ := nodeCondProb_true_bounds hωr x
  cases z
  · rw [nodeCondProb_false]; linarith
  · exact hlo

/-- Upper bound `nodeCondProb ωr x z ≤ 1 - b_min / 2` on `nodeParamSet p b_min`. -/
theorem nodeCondProb_le_one_sub_half_b_min {p : ℕ} {b_min : ℝ}
    {ωr : EuclideanSpace ℝ (Fin (p + 1))} (hωr : ωr ∈ nodeParamSet p b_min)
    (x : Fin p → Bool) (z : Bool) :
    nodeCondProb ωr x z ≤ 1 - b_min / 2 := by
  obtain ⟨hlo, hhi⟩ := nodeCondProb_true_bounds hωr x
  cases z
  · rw [nodeCondProb_false]; linarith
  · exact hhi

/-- Strict positivity `0 < nodeCondProb ωr x z` on `nodeParamSet p b_min` when `0 < b_min`. -/
theorem nodeCondProb_pos {p : ℕ} {b_min : ℝ} {ωr : EuclideanSpace ℝ (Fin (p + 1))}
    (hωr : ωr ∈ nodeParamSet p b_min) (hb : 0 < b_min) (x : Fin p → Bool) (z : Bool) :
    0 < nodeCondProb ωr x z :=
  lt_of_lt_of_le (half_pos hb) (nodeCondProb_ge_half_b_min hωr x z)

/-- Upper bound `nodeCondProb ωr x z ≤ 1` on `nodeParamSet p b_min` when `0 ≤ b_min`. -/
theorem nodeCondProb_le_one {p : ℕ} {b_min : ℝ} {ωr : EuclideanSpace ℝ (Fin (p + 1))}
    (hωr : ωr ∈ nodeParamSet p b_min) (hb : 0 ≤ b_min) (x : Fin p → Bool) (z : Bool) :
    nodeCondProb ωr x z ≤ 1 :=
  (nodeCondProb_le_one_sub_half_b_min hωr x z).trans (by linarith)

/-- Full network Markov transition matrix `P_ω(v | u) = ∏ i, P^{(i)}_{ω_i}(v i | u)` on
`Fin p → Bool`. -/
noncomputable def opinionMatrix {p : ℕ} (ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))) :
    Matrix (Fin p → Bool) (Fin p → Bool) ℝ :=
  Matrix.of fun u v ↦ ∏ i : Fin p, nodeCondProb (ω i) u (v i)

/-- Definitional formula for `opinionMatrix`. -/
theorem opinionMatrix_def {p : ℕ} (ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))) :
    opinionMatrix ω = Matrix.of fun u v ↦ ∏ i : Fin p, nodeCondProb (ω i) u (v i) := by rfl

/-- Entrywise evaluation of `opinionMatrix`. -/
@[simp]
theorem opinionMatrix_apply {p : ℕ} (ω : Fin p → EuclideanSpace ℝ (Fin (p + 1)))
    (u v : Fin p → Bool) :
    opinionMatrix ω u v = ∏ i : Fin p, nodeCondProb (ω i) u (v i) := by rfl

/-- Uniform entrywise lower bound `(b_min / 2) ^ p ≤ opinionMatrix ω u v` for
`ω ∈ networkParamSet p b_min` and `0 ≤ b_min`. -/
theorem opinionMatrix_ge {p : ℕ} {b_min : ℝ}
    {ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω : ω ∈ networkParamSet p b_min)
    (hb : 0 ≤ b_min) (u v : Fin p → Bool) :
    (b_min / 2) ^ p ≤ opinionMatrix ω u v := by
  rw [opinionMatrix_apply]
  calc
    (b_min / 2) ^ p = ∏ _i : Fin p, (b_min / 2) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ i : Fin p, nodeCondProb (ω i) u (v i) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ by linarith)
        (fun i _ ↦ nodeCondProb_ge_half_b_min (hω i) u (v i))

/-- Row-stochasticity of `opinionMatrix ω` for `ω ∈ networkParamSet p b_min` and `0 ≤ b_min`. -/
theorem isStochasticMatrix_opinionMatrix {p : ℕ} {b_min : ℝ}
    {ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω : ω ∈ networkParamSet p b_min)
    (hb : 0 ≤ b_min) :
    IsStochasticMatrix (opinionMatrix ω) := by
  refine ⟨fun u v ↦ (pow_nonneg (by linarith : 0 ≤ b_min / 2) p).trans
    (opinionMatrix_ge hω hb u v), fun u ↦ ?_⟩
  simp_rw [opinionMatrix_apply]
  rw [← Fintype.prod_sum fun i z ↦ nodeCondProb (ω i) u z]
  simp

/-- Entrywise strict positivity of `opinionMatrix ω` when `0 < b_min`. -/
theorem opinionMatrix_pos {p : ℕ} {b_min : ℝ}
    {ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω : ω ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (u v : Fin p → Bool) :
    0 < opinionMatrix ω u v :=
  lt_of_lt_of_le (pow_pos (half_pos hb) p) (opinionMatrix_ge hω hb.le u v)

/-- Irreducibility of `opinionMatrix ω` when `ω ∈ networkParamSet p b_min` and `0 < b_min`. -/
theorem isIrreducible_opinionMatrix {p : ℕ} {b_min : ℝ}
    {ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω : ω ∈ networkParamSet p b_min)
    (hb : 0 < b_min) :
    (opinionMatrix ω).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (isStochasticMatrix_opinionMatrix hω hb.le).nonneg]
  intro u v
  exact ⟨1, zero_lt_one, by simpa [pow_one] using opinionMatrix_pos hω hb u v⟩

/-- All positive powers of `opinionMatrix ω` have strictly positive entries when `0 < b_min`. -/
private theorem opinionMatrix_pow_pos {p : ℕ} {b_min : ℝ}
    {ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω : ω ∈ networkParamSet p b_min)
    (hb : 0 < b_min) :
    ∀ {k : ℕ}, 0 < k → ∀ u v : Fin p → Bool, 0 < (opinionMatrix ω ^ k) u v
  | 1, _, u, v => by simpa [pow_one] using opinionMatrix_pos hω hb u v
  | k + 2, _, u, v => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos (fun w _ ↦ mul_pos (opinionMatrix_pow_pos hω hb (Nat.succ_pos k) u w)
      (opinionMatrix_pos hω hb w v)) Finset.univ_nonempty

/-- Aperiodicity of `opinionMatrix ω` when `ω ∈ networkParamSet p b_min` and `0 < b_min`. -/
theorem isAperiodic_opinionMatrix {p : ℕ} {b_min : ℝ}
    {ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω : ω ∈ networkParamSet p b_min)
    (hb : 0 < b_min) :
    (opinionMatrix ω).IsAperiodic := by
  rw [Matrix.isAperiodic_iff]
  intro u
  exact ⟨1, fun k hk ↦ opinionMatrix_pow_pos hω hb hk u u⟩

/-- Unichain property of `opinionMatrix ω`. -/
theorem isUnichain_opinionMatrix {p : ℕ} {b_min : ℝ}
    {ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω : ω ∈ networkParamSet p b_min)
    (hb : 0 < b_min) :
    (opinionMatrix ω).IsUnichain :=
  (isIrreducible_opinionMatrix hω hb).isUnichain (isStochasticMatrix_opinionMatrix hω hb.le)

/-- Strict positivity of the stationary distribution `π_X` of `opinionMatrix ω` everywhere on
`Fin p → Bool`. -/
theorem stationary_opinionMatrix_pos {p : ℕ} {b_min : ℝ}
    {ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω : ω ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (x : Fin p → Bool) :
    0 < (isUnichain_opinionMatrix hω hb).stationary x := by
  rw [Matrix.IsUnichain.stationary_pos_iff_mem_uniqueClosedClass,
    (isIrreducible_opinionMatrix hω hb).uniqueClosedClass_eq_univ]
  exact mem_univ x

/-! ### Augmented pair chain `{Y_t^{(i)} = (X_t, X_{t+1}(i))}` -/

/-- Exact transition matrix of the augmented pair Markov chain `Y_t^{(i)} = (X_t, X_{t+1}(i))`
on `(Fin p → Bool) × Bool`. -/
noncomputable def pairMatrix {p : ℕ} (ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))) (i : Fin p) :
    Matrix ((Fin p → Bool) × Bool) ((Fin p → Bool) × Bool) ℝ :=
  Matrix.of fun a b ↦
    (if b.1 i = a.2 then ∏ j : {j : Fin p // j ≠ i}, nodeCondProb (ω j.1) a.1 (b.1 j.1) else 0) *
      nodeCondProb (ω i) b.1 b.2

/-- Definitional formula for `pairMatrix`. -/
theorem pairMatrix_def {p : ℕ} (ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))) (i : Fin p) :
    pairMatrix ω i = Matrix.of fun a b ↦
      (if b.1 i = a.2 then
        ∏ j : {j : Fin p // j ≠ i}, nodeCondProb (ω j.1) a.1 (b.1 j.1) else 0) *
        nodeCondProb (ω i) b.1 b.2 := by rfl

/-- Entrywise evaluation of `pairMatrix`. -/
@[simp]
theorem pairMatrix_apply {p : ℕ} (ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))) (i : Fin p)
    (a b : (Fin p → Bool) × Bool) :
    pairMatrix ω i a b =
      (if b.1 i = a.2 then
        ∏ j : {j : Fin p // j ≠ i}, nodeCondProb (ω j.1) a.1 (b.1 j.1) else 0) *
        nodeCondProb (ω i) b.1 b.2 := by rfl

private def fiberEquiv {p : ℕ} (i : Fin p) (z : Bool) :
    ({j : Fin p // j ≠ i} → Bool) ≃ {v : Fin p → Bool // v i = z} where
  toFun w := ⟨fun j ↦ if h : j = i then z else w ⟨j, h⟩, by simp⟩
  invFun v j := v.1 j.1
  left_inv w := funext fun j ↦ by simp [j.2]
  right_inv v := Subtype.ext <| funext fun j ↦ by
    by_cases hj : j = i
    · subst hj; simp [v.2]
    · simp [hj]

private theorem sum_fiber_prod_nodeCondProb {p : ℕ}
    (ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))) (i : Fin p) (u : Fin p → Bool) (z : Bool) :
    (∑ v : Fin p → Bool,
      if v i = z then ∏ j : {j : Fin p // j ≠ i}, nodeCondProb (ω j.1) u (v j.1) else 0) = 1 := by
  classical
  have hsub :
      (∑ v : Fin p → Bool,
        if v i = z then ∏ j : {j : Fin p // j ≠ i}, nodeCondProb (ω j.1) u (v j.1) else 0) =
      ∑ v : {v : Fin p → Bool // v i = z},
        ∏ j : {j : Fin p // j ≠ i}, nodeCondProb (ω j.1) u (v.1 j.1) := by
    rw [← Finset.sum_filter]
    exact Finset.sum_subtype (Finset.univ.filter fun v : Fin p → Bool ↦ v i = z)
      (fun _ ↦ by simp) (fun v ↦ ∏ j : {j : Fin p // j ≠ i}, nodeCondProb (ω j.1) u (v j.1))
  rw [hsub, ← Equiv.sum_comp (fiberEquiv i z)]
  have hprod :
      (∑ w : ({j : Fin p // j ≠ i} → Bool),
        ∏ j : {j : Fin p // j ≠ i}, nodeCondProb (ω j.1) u ((fiberEquiv i z w).1 j.1)) =
      ∑ w : ({j : Fin p // j ≠ i} → Bool),
        ∏ j : {j : Fin p // j ≠ i}, nodeCondProb (ω j.1) u (w j) :=
    Finset.sum_congr rfl fun w _ ↦ Finset.prod_congr rfl fun j _ ↦ by
      simp [fiberEquiv, j.2]
  rw [hprod, ← Fintype.prod_sum fun (j : {j : Fin p // j ≠ i}) b ↦ nodeCondProb (ω j.1) u b]
  simp

/-- Row-stochasticity of `pairMatrix ω i` for `ω ∈ networkParamSet p b_min` and `0 ≤ b_min`. -/
theorem isStochasticMatrix_pairMatrix {p : ℕ} {b_min : ℝ}
    {ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω : ω ∈ networkParamSet p b_min)
    (hb : 0 ≤ b_min) (i : Fin p) :
    IsStochasticMatrix (pairMatrix ω i) := by
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_⟩
  · have h1 : 0 ≤ if b.1 i = a.2 then
        ∏ j : {j : Fin p // j ≠ i}, nodeCondProb (ω j.1) a.1 (b.1 j.1) else 0 := by
      split_ifs
      · exact Finset.prod_nonneg fun j _ ↦ (by linarith : 0 ≤ b_min / 2).trans
          (nodeCondProb_ge_half_b_min (hω j.1) a.1 (b.1 j.1))
      · exact le_rfl
    have h2 : 0 ≤ nodeCondProb (ω i) b.1 b.2 :=
      (by linarith : 0 ≤ b_min / 2).trans (nodeCondProb_ge_half_b_min (hω i) b.1 b.2)
    exact mul_nonneg h1 h2
  · simp_rw [pairMatrix_apply, Fintype.sum_prod_type, ← Finset.mul_sum, sum_bool_nodeCondProb,
      mul_one]
    exact sum_fiber_prod_nodeCondProb ω i a.1 a.2

/-- Uniform two-step lower bound `(b_min / 2) ^ (2 * p) ≤ (pairMatrix ω i ^ 2) a b`. -/
theorem pairMatrix_sq_ge {p : ℕ} {b_min : ℝ}
    {ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω : ω ∈ networkParamSet p b_min)
    (hb : 0 ≤ b_min) (i : Fin p) (a b : (Fin p → Bool) × Bool) :
    (b_min / 2) ^ (2 * p) ≤ (pairMatrix ω i ^ 2) a b := by
  have hb2 : 0 ≤ b_min / 2 := by linarith
  have hst := isStochasticMatrix_pairMatrix hω hb i
  let v₀ : Fin p → Bool := fun j ↦ if j = i then a.2 else false
  let c : (Fin p → Bool) × Bool := (v₀, b.1 i)
  have hcard : Fintype.card {j : Fin p // j ≠ i} + 1 = p := by
    rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin, Nat.sub_add_cancel (Fin.pos i)]
  have hpow_ge : ∀ x z w, (b_min / 2) ^ p ≤
      (∏ j : {j : Fin p // j ≠ i}, nodeCondProb (ω j.1) x (w j.1)) *
        nodeCondProb (ω i) w z := by
    intro x z w
    have hprod : (b_min / 2) ^ Fintype.card {j : Fin p // j ≠ i} ≤
        ∏ j : {j : Fin p // j ≠ i}, nodeCondProb (ω j.1) x (w j.1) := by
      calc
        (b_min / 2) ^ Fintype.card {j : Fin p // j ≠ i}
            = ∏ _j : {j : Fin p // j ≠ i}, (b_min / 2) := by
              rw [Finset.prod_const, Finset.card_univ]
        _ ≤ ∏ j : {j : Fin p // j ≠ i}, nodeCondProb (ω j.1) x (w j.1) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hb2) fun j _ ↦
            nodeCondProb_ge_half_b_min (hω j.1) x (w j.1)
    have h1 := mul_le_mul hprod (nodeCondProb_ge_half_b_min (hω i) w z) hb2
      (Finset.prod_nonneg fun j _ ↦ hb2.trans (nodeCondProb_ge_half_b_min (hω j.1) x (w j.1)))
    rw [← pow_succ, hcard] at h1
    exact h1
  have hac : (b_min / 2) ^ p ≤ pairMatrix ω i a c := by
    simpa [c, v₀, pairMatrix_apply] using hpow_ge a.1 (b.1 i) v₀
  have hcb : (b_min / 2) ^ p ≤ pairMatrix ω i c b := by
    simpa [c, pairMatrix_apply] using hpow_ge v₀ b.2 b.1
  calc
    (b_min / 2) ^ (2 * p) = (b_min / 2) ^ p * (b_min / 2) ^ p := by rw [two_mul, pow_add]
    _ ≤ pairMatrix ω i a c * pairMatrix ω i c b :=
      mul_le_mul hac hcb (pow_nonneg hb2 p) (hst.nonneg a c)
    _ ≤ ∑ d : (Fin p → Bool) × Bool, pairMatrix ω i a d * pairMatrix ω i d b :=
      Finset.single_le_sum (fun d _ ↦ mul_nonneg (hst.nonneg a d) (hst.nonneg d b))
        (Finset.mem_univ c)
    _ = (pairMatrix ω i ^ 2) a b := by rw [pow_two, Matrix.mul_apply]

/-- Irreducibility of `pairMatrix ω i` when `ω ∈ networkParamSet p b_min` and `0 < b_min`. -/
theorem isIrreducible_pairMatrix {p : ℕ} {b_min : ℝ}
    {ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω : ω ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (i : Fin p) :
    (pairMatrix ω i).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (isStochasticMatrix_pairMatrix hω hb.le i).nonneg]
  intro a b
  exact ⟨2, by decide, lt_of_lt_of_le (pow_pos (half_pos hb) (2 * p))
    (pairMatrix_sq_ge hω hb.le i a b)⟩

/-- Strict positivity of `(pairMatrix ω i ^ k) a b` for every `k ≥ 2` when `0 < b_min`. -/
private theorem pairMatrix_pow_pos {p : ℕ} {b_min : ℝ}
    {ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω : ω ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (i : Fin p) {k : ℕ} (hk : 2 ≤ k) (a b : (Fin p → Bool) × Bool) :
    0 < (pairMatrix ω i ^ k) a b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_add, Matrix.mul_apply]
  have hst := (isStochasticMatrix_pairMatrix hω hb.le i).pow m
  have hsum : ∑ c, (pairMatrix ω i ^ m) a c = 1 := hst.row_sum a
  have hne : ∃ c, 0 < (pairMatrix ω i ^ m) a c := by
    by_contra! hle
    have h0 : ∑ c, (pairMatrix ω i ^ m) a c ≤ 0 := Finset.sum_nonpos fun c _ ↦ hle c
    linarith
  obtain ⟨c, hc⟩ := hne
  refine lt_of_lt_of_le (mul_pos hc (lt_of_lt_of_le (pow_pos (half_pos hb) (2 * p))
    (pairMatrix_sq_ge hω hb.le i c b))) ?_
  exact Finset.single_le_sum (fun d _ ↦ mul_nonneg (hst.nonneg a d)
    ((isStochasticMatrix_pairMatrix hω hb.le i).pow 2 |>.nonneg d b)) (Finset.mem_univ c)

/-- Aperiodicity of `pairMatrix ω i` when `ω ∈ networkParamSet p b_min` and `0 < b_min`. -/
theorem isAperiodic_pairMatrix {p : ℕ} {b_min : ℝ}
    {ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω : ω ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (i : Fin p) :
    (pairMatrix ω i).IsAperiodic := by
  rw [Matrix.isAperiodic_iff]
  intro a
  exact ⟨2, fun k hk ↦ pairMatrix_pow_pos hω hb i hk a a⟩

/-- Unichain property of `pairMatrix ω i`. -/
theorem isUnichain_pairMatrix {p : ℕ} {b_min : ℝ}
    {ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω : ω ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (i : Fin p) :
    (pairMatrix ω i).IsUnichain :=
  (isIrreducible_pairMatrix hω hb i).isUnichain (isStochasticMatrix_pairMatrix hω hb.le i)

private theorem prod_ne_mul_self_eq_opinionMatrix {p : ℕ}
    (ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))) (i : Fin p) (u v : Fin p → Bool) :
    (∏ j : {j : Fin p // j ≠ i}, nodeCondProb (ω j.1) u (v j.1)) *
        nodeCondProb (ω i) u (v i) =
      opinionMatrix ω u v := by
  classical
  rw [opinionMatrix_apply]
  have h1 :
      (∏ j : {j : Fin p // j ≠ i}, nodeCondProb (ω j.1) u (v j.1)) =
        ∏ j ∈ Finset.univ.erase i, nodeCondProb (ω j) u (v j) :=
    (Finset.prod_subtype (Finset.univ.erase i) (fun j ↦ by simp [Finset.mem_erase])
      (fun j ↦ nodeCondProb (ω j) u (v j))).symm
  rw [h1, mul_comm, Finset.mul_prod_erase Finset.univ (fun j ↦ nodeCondProb (ω j) u (v j))
    (Finset.mem_univ i)]

/-- Exact closed form `π_Y (x, z) = π_X x * nodeCondProb (ω i) x z` for the stationary
distribution of `pairMatrix ω i`. -/
theorem stationary_pairMatrix_eq {p : ℕ} {b_min : ℝ}
    {ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω : ω ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (i : Fin p) (x : Fin p → Bool) (z : Bool) :
    (isUnichain_pairMatrix hω hb i).stationary (x, z) =
      (isUnichain_opinionMatrix hω hb).stationary x * nodeCondProb (ω i) x z := by
  let hX := isUnichain_opinionMatrix hω hb
  let hY := isUnichain_pairMatrix hω hb i
  let πY : (Fin p → Bool) × Bool → ℝ := fun a ↦ hX.stationary a.1 * nodeCondProb (ω i) a.1 a.2
  have hprob : IsProbDist πY := by
    refine isProbDist_iff.mpr ⟨fun a ↦ mul_nonneg (hX.isProbDist_stationary.nonneg a.1)
      (nodeCondProb_pos (hω i) hb a.1 a.2).le, ?_⟩
    simp_rw [πY, Fintype.sum_prod_type, ← Finset.mul_sum, sum_bool_nodeCondProb, mul_one,
      hX.isProbDist_stationary.sum_eq_one]
  have hstat : IsStationaryMeasure (pairMatrix ω i) πY := by
    rw [isStationaryMeasure_iff]
    ext b
    simp only [Matrix.vecMul, dotProduct, πY, Fintype.sum_prod_type, pairMatrix_apply]
    have hinner : ∀ u : Fin p → Bool,
        (∑ z' : Bool, hX.stationary u * nodeCondProb (ω i) u z' *
          ((if b.1 i = z' then ∏ j : {j : Fin p // j ≠ i}, nodeCondProb (ω j.1) u (b.1 j.1)
            else 0) * nodeCondProb (ω i) b.1 b.2)) =
        (hX.stationary u * opinionMatrix ω u b.1) * nodeCondProb (ω i) b.1 b.2 := by
      intro u
      have h1 :
          (∑ z' : Bool, hX.stationary u * nodeCondProb (ω i) u z' *
            ((if b.1 i = z' then ∏ j : {j : Fin p // j ≠ i}, nodeCondProb (ω j.1) u (b.1 j.1)
              else 0) * nodeCondProb (ω i) b.1 b.2)) =
          ∑ z' : Bool, if z' = b.1 i then hX.stationary u * nodeCondProb (ω i) u z' *
            ((∏ j : {j : Fin p // j ≠ i}, nodeCondProb (ω j.1) u (b.1 j.1)) *
              nodeCondProb (ω i) b.1 b.2) else 0 :=
        Finset.sum_congr rfl fun z' _ ↦ by by_cases hz : z' = b.1 i <;> simp [hz, eq_comm]
      rw [h1, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte, ← prod_ne_mul_self_eq_opinionMatrix ω i u b.1]
      ring
    simp_rw [hinner, ← Finset.sum_mul]
    have hst := congrFun hX.isStationaryMeasure_stationary b.1
    simpa [Matrix.vecMul, dotProduct] using congrArg (· * nodeCondProb (ω i) b.1 b.2) hst
  exact (congrFun (hY.eq_stationary hprob hstat) (x, z)).symm

/-- Strict positivity of the stationary distribution of `pairMatrix ω i` everywhere on
`(Fin p → Bool) × Bool`. -/
theorem stationary_pairMatrix_pos {p : ℕ} {b_min : ℝ}
    {ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω : ω ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (i : Fin p) (y : (Fin p → Bool) × Bool) :
    0 < (isUnichain_pairMatrix hω hb i).stationary y := by
  rw [← Prod.eta y, stationary_pairMatrix_eq hω hb i y.1 y.2]
  exact mul_pos (stationary_opinionMatrix_pos hω hb y.1)
    (nodeCondProb_pos (hω i) hb y.1 y.2)

/-! ### Finite-prefix trajectory law correspondence and Harris ergodicity -/

/-- Initial measure on `(Fin p → Bool) × Bool` corresponding to `Y_0^{(i)} = (X_0, X_1(i))`
when `X_0 ~ μ₀`. -/
noncomputable def pairInitMeasure {p : ℕ} (μ₀ : Measure (Fin p → Bool))
    (ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))) (i : Fin p) :
    Measure ((Fin p → Bool) × Bool) :=
  Measure.sum fun y : (Fin p → Bool) × Bool ↦
    (μ₀ {y.1} * ENNReal.ofReal (nodeCondProb (ω i) y.1 y.2)) • Measure.dirac y

/-- Definitional formula for `pairInitMeasure`. -/
theorem pairInitMeasure_def {p : ℕ} (μ₀ : Measure (Fin p → Bool))
    (ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))) (i : Fin p) :
    pairInitMeasure μ₀ ω i = Measure.sum fun y : (Fin p → Bool) × Bool ↦
      (μ₀ {y.1} * ENNReal.ofReal (nodeCondProb (ω i) y.1 y.2)) • Measure.dirac y := by rfl

/-- Singleton measure of `pairInitMeasure μ₀ ω i`. -/
@[simp]
theorem pairInitMeasure_apply_singleton {p : ℕ} (μ₀ : Measure (Fin p → Bool))
    (ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))) (i : Fin p)
    (y : (Fin p → Bool) × Bool) :
    pairInitMeasure μ₀ ω i {y} =
      μ₀ {y.1} * ENNReal.ofReal (nodeCondProb (ω i) y.1 y.2) := by
  rw [pairInitMeasure_def, Measure.sum_apply _ (measurableSet_singleton y), tsum_fintype]
  have hterm : ∀ y' : (Fin p → Bool) × Bool,
      ((μ₀ {y'.1} * ENNReal.ofReal (nodeCondProb (ω i) y'.1 y'.2)) • Measure.dirac y') {y} =
        if y' = y then μ₀ {y.1} * ENNReal.ofReal (nodeCondProb (ω i) y.1 y.2) else 0 := by
    intro y'
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton y)]
    by_cases h : y' = y
    · subst h; simp
    · simp [h]
  simp [hterm, Finset.sum_ite_eq']

/-- `pairInitMeasure μ₀ ω i` is a probability measure whenever `μ₀` is a probability measure,
`ω ∈ networkParamSet p b_min`, and `0 ≤ b_min`. -/
theorem isProbabilityMeasure_pairInitMeasure {p : ℕ} {b_min : ℝ}
    {μ₀ : Measure (Fin p → Bool)} [IsProbabilityMeasure μ₀]
    {ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω : ω ∈ networkParamSet p b_min)
    (hb : 0 ≤ b_min) (i : Fin p) :
    IsProbabilityMeasure (pairInitMeasure μ₀ ω i) := by
  constructor
  rw [pairInitMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, Fintype.sum_prod_type]
  have hinner : ∀ u : Fin p → Bool,
      (∑ z : Bool, μ₀ {u} * ENNReal.ofReal (nodeCondProb (ω i) u z)) = μ₀ {u} := by
    intro u
    rw [← Finset.mul_sum, Fintype.sum_bool,
      ← ENNReal.ofReal_add ((by linarith : 0 ≤ b_min / 2).trans
        (nodeCondProb_ge_half_b_min (hω i) u true))
        ((by linarith : 0 ≤ b_min / 2).trans (nodeCondProb_ge_half_b_min (hω i) u false)),
      nodeCondProb_true_add_false, ENNReal.ofReal_one, mul_one]
  simp_rw [hinner]
  rw [sum_measure_singleton, Finset.coe_univ, measure_univ]

private theorem prefix_pair_ofReal_prod_eq {p : ℕ} {b_min : ℝ}
    {ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω : ω ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (i : Fin p) {T : ℕ} (w : Fin (T + 1) → (Fin p → Bool) × Bool)
    (hw : ∀ t : Fin T, (w t.succ).1 i = (w t.castSucc).2) :
    ENNReal.ofReal (nodeCondProb (ω i) (w 0).1 (w 0).2) *
        ∏ t : Fin T, ENNReal.ofReal (pairMatrix ω i (w t.castSucc) (w t.succ)) =
      (∏ t : Fin T, ENNReal.ofReal (opinionMatrix ω (w t.castSucc).1 (w t.succ).1)) *
        ENNReal.ofReal (nodeCondProb (ω i) (w (Fin.last T)).1 (w (Fin.last T)).2) := by
  have hb2 : 0 ≤ b_min / 2 := by linarith
  have hrest_nn : ∀ u v : Fin p → Bool,
      0 ≤ ∏ j : {j : Fin p // j ≠ i}, nodeCondProb (ω j.1) u (v j.1) := fun u v ↦
    Finset.prod_nonneg fun j _ ↦ hb2.trans (nodeCondProb_ge_half_b_min (hω j.1) u (v j.1))
  have hpair_eq : ∀ t : Fin T,
      ENNReal.ofReal (pairMatrix ω i (w t.castSucc) (w t.succ)) =
        ENNReal.ofReal (∏ j : {j : Fin p // j ≠ i},
          nodeCondProb (ω j.1) (w t.castSucc).1 ((w t.succ).1 j.1)) *
        ENNReal.ofReal (nodeCondProb (ω i) (w t.succ).1 (w t.succ).2) := fun t ↦ by
    rw [pairMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd (hw t) h),
      ENNReal.ofReal_mul (hrest_nn _ _)]
  have hop_eq : ∀ t : Fin T,
      ENNReal.ofReal (opinionMatrix ω (w t.castSucc).1 (w t.succ).1) =
        ENNReal.ofReal (∏ j : {j : Fin p // j ≠ i},
          nodeCondProb (ω j.1) (w t.castSucc).1 ((w t.succ).1 j.1)) *
        ENNReal.ofReal (nodeCondProb (ω i) (w t.castSucc).1 (w t.castSucc).2) := fun t ↦ by
    rw [← prod_ne_mul_self_eq_opinionMatrix ω i, hw t, ENNReal.ofReal_mul (hrest_nn _ _)]
  simp_rw [hpair_eq, hop_eq, Finset.prod_mul_distrib]
  have htele :
      ENNReal.ofReal (nodeCondProb (ω i) (w 0).1 (w 0).2) *
          ∏ t : Fin T, ENNReal.ofReal (nodeCondProb (ω i) (w t.succ).1 (w t.succ).2) =
        (∏ t : Fin T, ENNReal.ofReal (nodeCondProb (ω i) (w t.castSucc).1 (w t.castSucc).2)) *
          ENNReal.ofReal (nodeCondProb (ω i) (w (Fin.last T)).1 (w (Fin.last T)).2) := by
    let g : Fin (T + 1) → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (nodeCondProb (ω i) (w k).1 (w k).2)
    change g 0 * ∏ t : Fin T, g t.succ = (∏ t : Fin T, g t.castSucc) * g (Fin.last T)
    rw [← Fin.prod_univ_succ g, ← Fin.prod_univ_castSucc g]
  rw [mul_left_comm, htele]
  ring

/-- **Finite-prefix trajectory law correspondence**: under the opinion-dynamics chain `{X_t}`
started from `μ₀`, the finite prefix `(X_0, X_1(i)), …, (X_T, X_{T+1}(i))` has the exact same
joint law as the first `T + 1` steps of the augmented pair chain `{Y_t^{(i)}}` started from
`pairInitMeasure μ₀ ω i`. -/
theorem markovChainLaw_pair_prefix_eq {p : ℕ} {b_min : ℝ}
    {μ₀ : Measure (Fin p → Bool)} [IsProbabilityMeasure μ₀]
    {ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω : ω ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (i : Fin p) (T : ℕ) :
    let hX := isUnichain_opinionMatrix hω hb
    let hPair := isUnichain_pairMatrix hω hb i
    ((markovChainLaw μ₀ (unichainKernel hX)).map
        (fun η (t : Fin (T + 1)) ↦ (η t.1, η (t.1 + 1) i))) =
      (markovChainLaw (pairInitMeasure μ₀ ω i) (unichainKernel hPair)).map
        (fun ξ (t : Fin (T + 1)) ↦ ξ t.1) := by
  dsimp only
  let hX := isUnichain_opinionMatrix hω hb
  let hPair := isUnichain_pairMatrix hω hb i
  have : IsProbabilityMeasure (pairInitMeasure μ₀ ω i) :=
    isProbabilityMeasure_pairInitMeasure hω hb.le i
  refine Measure.ext_iff_singleton.mpr fun w ↦ ?_
  rw [markovChainLaw_map_prefix_apply_singleton]
  let pref : (ℕ → Fin p → Bool) → (Fin (T + 2) → Fin p → Bool) := fun η k ↦ η k.1
  let proj : (Fin (T + 2) → Fin p → Bool) → (Fin (T + 1) → (Fin p → Bool) × Bool) :=
    fun u t ↦ (u t.castSucc, u t.succ i)
  have hcomp :
      (fun η (t : Fin (T + 1)) ↦ (η t.1, η (t.1 + 1) i)) = proj ∘ pref := by
    ext η t <;> rfl
  have hpref_meas : Measurable pref := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1
  rw [hcomp, ← Measure.map_map (measurable_of_finite proj) hpref_meas,
    Measure.map_apply (measurable_of_finite proj) (measurableSet_singleton w),
    show (proj ⁻¹' {w}) = ↑(Finset.univ.filter fun u ↦ proj u = w) by ext u; simp,
    ← sum_measure_singleton, Finset.sum_filter]
  by_cases hw : ∀ t : Fin T, (w t.succ).1 i = (w t.castSucc).2
  · have hRHS :
        (pairInitMeasure μ₀ ω i) {w 0} *
            ∏ t : Fin T, (unichainKernel hPair (w t.castSucc)) {w t.succ} =
          μ₀ {(w 0).1} *
            (ENNReal.ofReal (nodeCondProb (ω i) (w 0).1 (w 0).2) *
              ∏ t : Fin T, ENNReal.ofReal (pairMatrix ω i (w t.castSucc) (w t.succ))) := by
      rw [pairInitMeasure_apply_singleton, mul_assoc]
      congr 2
      exact Finset.prod_congr rfl fun t _ ↦ unichainKernel_apply_singleton hPair _ _
    rw [hRHS, prefix_pair_ofReal_prod_eq hω hb i w hw]
    let cand : {v : Fin p → Bool // v i = (w (Fin.last T)).2} → Fin (T + 2) → Fin p → Bool :=
      fun v k ↦ Fin.lastCases v.1 (fun t ↦ (w t).1) k
    have hsum_cand :
        (∑ u : Fin (T + 2) → Fin p → Bool,
          if proj u = w then
            ((markovChainLaw μ₀ (unichainKernel hX)).map pref) {u} else 0) =
        ∑ v : {v : Fin p → Bool // v i = (w (Fin.last T)).2},
          ((markovChainLaw μ₀ (unichainKernel hX)).map pref) {cand v} := by
      classical
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun v _ ↦ cand v)
        (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun t ↦
          Prod.ext (by dsimp only [proj, cand]; exact Fin.lastCases_castSucc t) <| by
            cases t using Fin.lastCases with
            | last => dsimp only [proj, cand]; rw [Fin.succ_last, Fin.lastCases_last, v.2]
            | cast t' =>
              dsimp only [proj, cand]
              rw [← Fin.castSucc_succ, Fin.lastCases_castSucc]
              exact hw t'⟩)
        (fun v₁ _ v₂ _ h ↦ Subtype.ext <| by
          have hlast := congrFun h (Fin.last (T + 1))
          dsimp only [cand] at hlast
          rwa [Fin.lastCases_last, Fin.lastCases_last] at hlast)
        (fun u hu ↦ by
          have hu' : proj u = w := (Finset.mem_filter.mp hu).2
          refine ⟨⟨u (Fin.last (T + 1)), ?_⟩, Finset.mem_univ _, funext fun k ↦ ?_⟩
          · have h := congrArg Prod.snd (congrFun hu' (Fin.last T))
            dsimp only [proj] at h; rwa [Fin.succ_last] at h
          · cases k using Fin.lastCases with
            | last => dsimp only [cand]; exact Fin.lastCases_last
            | cast t =>
              dsimp only [cand]; rw [Fin.lastCases_castSucc]
              exact (congrArg Prod.fst (congrFun hu' t)).symm)
        (fun _ _ ↦ rfl)
    rw [hsum_cand]
    have hterm : ∀ v : {v : Fin p → Bool // v i = (w (Fin.last T)).2},
        ((markovChainLaw μ₀ (unichainKernel hX)).map pref) {cand v} =
          μ₀ {(w 0).1} *
            (∏ t : Fin T, ENNReal.ofReal (opinionMatrix ω (w t.castSucc).1 (w t.succ).1)) *
            ENNReal.ofReal (opinionMatrix ω (w (Fin.last T)).1 v.1) := by
      intro v
      rw [markovChainLaw_map_prefix_apply_singleton μ₀ (unichainKernel hX) (T + 1) (cand v)]
      have h0 : cand v 0 = (w 0).1 := by
        change cand v (Fin.castSucc (0 : Fin (T + 1))) = (w 0).1
        exact Fin.lastCases_castSucc 0
      have hprod :
          (∏ k : Fin (T + 1), (unichainKernel hX (cand v k.castSucc)) {cand v k.succ}) =
            (∏ t : Fin T, ENNReal.ofReal (opinionMatrix ω (w t.castSucc).1 (w t.succ).1)) *
              ENNReal.ofReal (opinionMatrix ω (w (Fin.last T)).1 v.1) := by
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl fun t _ ↦ ?_
          rw [unichainKernel_apply_singleton]
          have hc1 : cand v t.castSucc.castSucc = (w t.castSucc).1 :=
            Fin.lastCases_castSucc t.castSucc
          have hc2 : cand v t.castSucc.succ = (w t.succ).1 := by
            dsimp only [cand]
            rw [← Fin.castSucc_succ, Fin.lastCases_castSucc]
          rw [hc1, hc2]
        · rw [unichainKernel_apply_singleton]
          have hc1 : cand v (Fin.castSucc (Fin.last T)) = (w (Fin.last T)).1 :=
            Fin.lastCases_castSucc (Fin.last T)
          have hc2 : cand v (Fin.last T).succ = v.1 := by
            dsimp only [cand]
            rw [Fin.succ_last, Fin.lastCases_last]
          rw [hc1, hc2]
      rw [h0, hprod, ← mul_assoc]
    simp_rw [hterm, ← Finset.mul_sum, mul_assoc]
    congr 2
    have h_eq : ∀ v : {v : Fin p → Bool // v i = (w (Fin.last T)).2},
        ENNReal.ofReal (opinionMatrix ω (w (Fin.last T)).1 v.1) =
          ENNReal.ofReal (∏ j : {j : Fin p // j ≠ i},
            nodeCondProb (ω j.1) (w (Fin.last T)).1 (v.1 j.1)) *
          ENNReal.ofReal (nodeCondProb (ω i) (w (Fin.last T)).1 (w (Fin.last T)).2) := fun v ↦ by
      rw [← prod_ne_mul_self_eq_opinionMatrix ω i, v.2, ENNReal.ofReal_mul
        (Finset.prod_nonneg fun j _ ↦ (by linarith : 0 ≤ b_min / 2).trans
          (nodeCondProb_ge_half_b_min (hω j.1) _ _))]
    simp_rw [h_eq, ← Finset.sum_mul]
    have hsum_rest :
        (∑ v : {v : Fin p → Bool // v i = (w (Fin.last T)).2},
          ENNReal.ofReal (∏ j : {j : Fin p // j ≠ i},
            nodeCondProb (ω j.1) (w (Fin.last T)).1 (v.1 j.1))) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.prod_nonneg fun j _ ↦
        (by linarith : 0 ≤ b_min / 2).trans (nodeCondProb_ge_half_b_min (hω j.1) _ _))]
      have hs1 := sum_fiber_prod_nodeCondProb ω i (w (Fin.last T)).1 (w (Fin.last T)).2
      have hs2 :
          (∑ v : {v : Fin p → Bool // v i = (w (Fin.last T)).2},
            ∏ j : {j : Fin p // j ≠ i},
              nodeCondProb (ω j.1) (w (Fin.last T)).1 (v.1 j.1)) = 1 := by
        classical
        rwa [← Finset.sum_filter,
          Finset.sum_subtype (Finset.univ.filter fun v : Fin p → Bool ↦
            v i = (w (Fin.last T)).2) (p := fun v : Fin p → Bool ↦ v i = (w (Fin.last T)).2)
            (fun _ ↦ by simp)] at hs1
      rw [hs2, ENNReal.ofReal_one]
    rw [hsum_rest, one_mul]
  · push Not at hw
    obtain ⟨t₀, ht₀⟩ := hw
    have hLHS :
        (∑ u : Fin (T + 2) → Fin p → Bool,
          if proj u = w then
            ((markovChainLaw μ₀ (unichainKernel hX)).map pref) {u} else 0) = 0 := by
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      split_ifs with hu
      · exfalso
        apply ht₀
        have h1 := congrArg Prod.fst (congrFun hu t₀.succ)
        have h2 := congrArg Prod.snd (congrFun hu t₀.castSucc)
        dsimp only [proj] at h1 h2
        rw [← h1, ← h2]
        rfl
      · rfl
    have hRHS :
        (pairInitMeasure μ₀ ω i) {w 0} *
            ∏ t : Fin T, (unichainKernel hPair (w t.castSucc)) {w t.succ} = 0 := by
      have hfac : (unichainKernel hPair (w t₀.castSucc)) {w t₀.succ} = 0 := by
        rw [unichainKernel_apply_singleton, pairMatrix_apply,
          ite_eq_right_iff.mpr (fun h ↦ absurd h ht₀), zero_mul, ENNReal.ofReal_zero]
      rw [Finset.prod_eq_zero (Finset.mem_univ t₀) hfac, mul_zero]
    rw [hLHS, hRHS]

/-- **Infinite-trajectory law correspondence**: pushing forward
`markovChainLaw μ₀ (unichainKernel hX)` by `η ↦ fun t ↦ (η t, η (t + 1) i)` gives
`markovChainLaw (pairInitMeasure μ₀ ω i) (unichainKernel hPair)`. -/
theorem markovChainLaw_pair_eq {p : ℕ} {b_min : ℝ}
    {μ₀ : Measure (Fin p → Bool)} [IsProbabilityMeasure μ₀]
    {ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω : ω ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (i : Fin p) :
    let hX := isUnichain_opinionMatrix hω hb
    let hPair := isUnichain_pairMatrix hω hb i
    (markovChainLaw μ₀ (unichainKernel hX)).map (fun η t ↦ (η t, η (t + 1) i)) =
      markovChainLaw (pairInitMeasure μ₀ ω i) (unichainKernel hPair) := by
  dsimp only
  let hX := isUnichain_opinionMatrix hω hb
  let hPair := isUnichain_pairMatrix hω hb i
  have : IsProbabilityMeasure (pairInitMeasure μ₀ ω i) :=
    isProbabilityMeasure_pairInitMeasure hω hb.le i
  let Y : ℕ → (ℕ → Fin p → Bool) → (Fin p → Bool) × Bool := fun t η ↦ (η t, η (t + 1) i)
  have hY_meas : ∀ t, AEMeasurable (Y t) (markovChainLaw μ₀ (unichainKernel hX)) := fun t ↦
    ((measurable_pi_apply t).prodMk ((measurable_pi_apply i).comp
      (measurable_pi_apply (t + 1)))).aemeasurable
  have hlaw :
      HasLaw (fun η t ↦ Y t η) (markovChainLaw (pairInitMeasure μ₀ ω i) (unichainKernel hPair))
        (markovChainLaw μ₀ (unichainKernel hX)) := by
    rw [hasLaw_markovChainLaw_iff_prefixLaw_singleton _ _ hY_meas]
    intro T w
    rw [prefixLaw_def, blockLaw_def, ← markovChainLaw_map_prefix_apply_singleton
      (pairInitMeasure μ₀ ω i) (unichainKernel hPair) T w,
      ← markovChainLaw_pair_prefix_eq hω hb i T]
  exact hlaw.map_eq

/-- **Finite irreducible Harris-ergodic theorem** (without aperiodicity): every finite
irreducible stochastic matrix yields a `π`-Harris-recurrent Markov kernel. -/
theorem isHarrisRecurrent_unichainKernel {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S]
    {P : Matrix S S ℝ} (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    let hP := hIrr.isUnichain hStoch
    (unichainKernel hP).IsHarrisRecurrent (unichainStationaryMeasure hP) := by
  dsimp only
  let hP := hIrr.isUnichain hStoch
  let κ := unichainKernel hP
  let π := unichainStationaryMeasure hP
  have : IsProbabilityMeasure π := (isUniqueStationary_unichainKernel hP).isProb
  have hinv : κ.Invariant π := (isUniqueStationary_unichainKernel hP).invariant
  have hπ_pos : ∀ x : S, 0 < π {x} := by
    intro x
    rw [unichainStationaryMeasure_apply_singleton, ENNReal.ofReal_pos,
      Matrix.IsUnichain.stationary_pos_iff_mem_uniqueClosedClass,
      hIrr.uniqueClosedClass_eq_univ]
    exact mem_univ x
  have : Kernel.IsIrreducible π κ := by
    rw [Kernel.isIrreducible_iff]
    intro A hA hπA x
    have hAne : A.Nonempty := by
      by_contra! hemp
      simp [hemp] at hπA
    obtain ⟨y, hy⟩ := hAne
    obtain ⟨k, _, hk⟩ := hIrr.hasAccess x y
    refine ⟨k, lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hy))⟩
    rw [unichainKernel_pow_apply_singleton, ENNReal.ofReal_pos]
    exact hk
  rw [Kernel.isHarrisRecurrent_iff]
  intro x A hA hπA
  let E_io : Set (ℕ → S) := {η : ℕ → S | ∃ᶠ n in atTop, η n ∈ A}
  have hE_eq : E_io = ⋂ m : ℕ, ⋃ n ≥ m, (fun η : ℕ → S ↦ η n) ⁻¹' A := by
    ext η; simp [E_io, Filter.frequently_atTop]
  have hE_meas : MeasurableSet E_io := by
    rw [hE_eq]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun n ↦
      MeasurableSet.iUnion fun _ ↦ hA.preimage (measurable_pi_apply n)
  have hπ_one : markovChainLaw π κ E_io = 1 :=
    hinv.markovChainLaw_frequently_eq_one_of_isIrreducible hA hπA
  have hcomp : markovChainLaw π κ E_io =
      ∫⁻ y, markovChainLaw (Measure.dirac y) κ E_io ∂π := by
    rw [Measure.markovChainLaw_eq_comp, Measure.bind_apply hE_meas κ.markovChainKernel.aemeasurable]
    exact lintegral_congr fun y ↦ by rw [κ.markovChainKernel_apply]
  have hmeas_dirac : Measurable (fun y : S ↦ markovChainLaw (Measure.dirac y) κ E_io) := by
    rw [show (fun y : S ↦ markovChainLaw (Measure.dirac y) κ E_io) =
        (fun y : S ↦ κ.markovChainKernel y E_io) from
      funext fun y ↦ congrArg (fun μ ↦ μ E_io) (κ.markovChainKernel_apply y).symm]
    exact κ.markovChainKernel.measurable_coe hE_meas
  have hae : ∀ᵐ y ∂π, markovChainLaw (Measure.dirac y) κ E_io = 1 := by
    have hfin : ∫⁻ y, markovChainLaw (Measure.dirac y) κ E_io ∂π ≠ ⊤ := by
      rw [← hcomp, hπ_one]
      exact ENNReal.one_ne_top
    have hzero : ∫⁻ y, (1 - markovChainLaw (Measure.dirac y) κ E_io) ∂π = 0 := by
      rw [lintegral_sub hmeas_dirac hfin (ae_of_all _ fun _ ↦ prob_le_one),
        MeasureTheory.lintegral_const, measure_univ, one_mul, ← hcomp, hπ_one, tsub_self]
    have hsub : ∀ᵐ y ∂π, 1 - markovChainLaw (Measure.dirac y) κ E_io = 0 :=
      (lintegral_eq_zero_iff (measurable_const.sub hmeas_dirac)).mp hzero
    filter_upwards [hsub] with y hy
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hy)
  by_contra hne
  exact (hπ_pos x).ne' (measure_mono_null (Set.singleton_subset_iff.mpr hne) (ae_iff.mp hae))

/-- Harris recurrence of the augmented pair chain `unichainKernel (isUnichain_pairMatrix ...)`. -/
theorem isHarrisRecurrent_pairMatrix {p : ℕ} {b_min : ℝ}
    {ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω : ω ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (i : Fin p) :
    let hPair := isUnichain_pairMatrix hω hb i
    (unichainKernel hPair).IsHarrisRecurrent (unichainStationaryMeasure hPair) :=
  isHarrisRecurrent_unichainKernel (isStochasticMatrix_pairMatrix hω hb.le i)
    (isIrreducible_pairMatrix hω hb i)

/-- Almost-sure Cesàro convergence along `pairMatrix ω i` for any `φ` and initial law `μ`. -/
theorem ae_tendsto_cesaro_pairMatrix {p : ℕ} {b_min : ℝ}
    {ω : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω : ω ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (i : Fin p) (μ : Measure ((Fin p → Bool) × Bool))
    [IsProbabilityMeasure μ] (φ : (Fin p → Bool) × Bool → ℝ) :
    let hPair := isUnichain_pairMatrix hω hb i
    ∀ᵐ ySeq ∂markovChainLaw μ (unichainKernel hPair),
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, φ (ySeq t)) atTop
        (𝓝 (∑ y, hPair.stationary y * φ y)) := by
  dsimp only
  let hPair := isUnichain_pairMatrix hω hb i
  have : IsProbabilityMeasure (unichainStationaryMeasure hPair) :=
    (isUniqueStationary_unichainKernel hPair).isProb
  have h := (isHarrisRecurrent_pairMatrix hω hb i).ae_tendsto_cesaro
    (isUniqueStationary_unichainKernel hPair).invariant (Integrable.of_finite (f := φ)) μ
  simpa [unichainStationaryMeasure_integral hPair φ, smul_eq_mul] using h

/-! ### Simplex bijection `Φ`, `Φ⁻¹` and log-likelihood objective -/

/-- Invertible affine map `Φ : Ω_r → Δ` shifting out the lower bound `b_min`. -/
noncomputable def phiTransform (p : ℕ) (b_min : ℝ) (ωr : EuclideanSpace ℝ (Fin (p + 1))) :
    EuclideanSpace ℝ (Fin (p + 1)) :=
  WithLp.toLp 2 fun k : Fin (p + 1) ↦
    if k = Fin.last p then (ωr k - b_min) / (1 - b_min) else ωr k / (1 - b_min)

/-- Definitional formula for `phiTransform`. -/
theorem phiTransform_def (p : ℕ) (b_min : ℝ) :
    phiTransform p b_min = fun ωr : EuclideanSpace ℝ (Fin (p + 1)) ↦
      WithLp.toLp 2 fun k : Fin (p + 1) ↦
        if k = Fin.last p then (ωr k - b_min) / (1 - b_min) else ωr k / (1 - b_min) := by rfl

/-- Coordinatewise evaluation of `phiTransform`. -/
@[simp]
theorem phiTransform_apply (p : ℕ) (b_min : ℝ) (ωr : EuclideanSpace ℝ (Fin (p + 1)))
    (k : Fin (p + 1)) :
    phiTransform p b_min ωr k =
      if k = Fin.last p then (ωr k - b_min) / (1 - b_min) else ωr k / (1 - b_min) := by rfl

/-- Inverse affine map `Φ⁻¹ : Δ → Ω_r`. -/
noncomputable def phiInvTransform (p : ℕ) (b_min : ℝ) (u : EuclideanSpace ℝ (Fin (p + 1))) :
    EuclideanSpace ℝ (Fin (p + 1)) :=
  WithLp.toLp 2 fun k : Fin (p + 1) ↦
    if k = Fin.last p then (1 - b_min) * u k + b_min else (1 - b_min) * u k

/-- Definitional formula for `phiInvTransform`. -/
theorem phiInvTransform_def (p : ℕ) (b_min : ℝ) :
    phiInvTransform p b_min = fun u : EuclideanSpace ℝ (Fin (p + 1)) ↦
      WithLp.toLp 2 fun k : Fin (p + 1) ↦
        if k = Fin.last p then (1 - b_min) * u k + b_min else (1 - b_min) * u k := by rfl

/-- Coordinatewise evaluation of `phiInvTransform`. -/
@[simp]
theorem phiInvTransform_apply (p : ℕ) (b_min : ℝ) (u : EuclideanSpace ℝ (Fin (p + 1)))
    (k : Fin (p + 1)) :
    phiInvTransform p b_min u k =
      if k = Fin.last p then (1 - b_min) * u k + b_min else (1 - b_min) * u k := by rfl

/-- `phiTransform` maps `nodeParamSet p b_min` into `Optimization.stdSimplex (Fin (p + 1))`
when `b_min < 1`. -/
theorem phiTransform_mem_stdSimplex {p : ℕ} {b_min : ℝ} (hb1 : b_min < 1)
    {ωr : EuclideanSpace ℝ (Fin (p + 1))} (hωr : ωr ∈ nodeParamSet p b_min) :
    phiTransform p b_min ωr ∈ Optimization.stdSimplex (Fin (p + 1)) := by
  have hden : 0 < 1 - b_min := sub_pos.mpr hb1
  rw [Optimization.mem_stdSimplex_iff]
  refine ⟨fun k ↦ ?_, ?_⟩
  · simp only [phiTransform_apply]
    split_ifs with hk
    · rw [hk]; exact div_nonneg (sub_nonneg.mpr hωr.2.1) hden.le
    · exact div_nonneg (hωr.1 k) hden.le
  · simp only [phiTransform_apply, Fin.sum_univ_castSucc, Fin.castSucc_ne_last, ite_false,
      ite_true]
    have hsum : (∑ j : Fin p, ωr j.castSucc) + ωr (Fin.last p) = 1 := by
      simpa [Fin.sum_univ_castSucc] using hωr.2.2
    rw [← Finset.sum_div, ← add_div,
      show (∑ j : Fin p, ωr j.castSucc) + (ωr (Fin.last p) - b_min) = 1 - b_min by
        linarith [hsum],
      div_self hden.ne']

/-- `phiInvTransform` maps `Optimization.stdSimplex (Fin (p + 1))` into `nodeParamSet p b_min`
when `0 ≤ b_min ≤ 1`. -/
theorem phiInvTransform_mem_nodeParamSet {p : ℕ} {b_min : ℝ} (hb0 : 0 ≤ b_min) (hb1 : b_min ≤ 1)
    {u : EuclideanSpace ℝ (Fin (p + 1))} (hu : u ∈ Optimization.stdSimplex (Fin (p + 1))) :
    phiInvTransform p b_min u ∈ nodeParamSet p b_min := by
  have hden : 0 ≤ 1 - b_min := sub_nonneg.mpr hb1
  rw [mem_nodeParamSet_iff]
  refine ⟨fun k ↦ ?_, ?_, ?_⟩
  · simp only [phiInvTransform_apply]
    split_ifs
    · exact add_nonneg (mul_nonneg hden (hu.1 k)) hb0
    · exact mul_nonneg hden (hu.1 k)
  · simp only [phiInvTransform_apply, ite_true]
    linarith [mul_nonneg hden (hu.1 (Fin.last p))]
  · simp only [phiInvTransform_apply, Fin.sum_univ_castSucc, Fin.castSucc_ne_last, ite_false,
      ite_true]
    have hsum : (∑ j : Fin p, u j.castSucc) + u (Fin.last p) = 1 := by
      simpa [Fin.sum_univ_castSucc] using hu.2
    rw [← Finset.mul_sum]
    calc
      (1 - b_min) * (∑ j : Fin p, u j.castSucc) + ((1 - b_min) * u (Fin.last p) + b_min)
          = (1 - b_min) * ((∑ j : Fin p, u j.castSucc) + u (Fin.last p)) + b_min := by ring
      _ = 1 := by rw [hsum]; ring

/-- Left inverse: `phiInvTransform p b_min (phiTransform p b_min ωr) = ωr` whenever `b_min ≠ 1`. -/
@[simp]
theorem phiInvTransform_phiTransform {p : ℕ} {b_min : ℝ} (hb1 : b_min ≠ 1)
    (ωr : EuclideanSpace ℝ (Fin (p + 1))) :
    phiInvTransform p b_min (phiTransform p b_min ωr) = ωr := by
  have hden : 1 - b_min ≠ 0 := sub_ne_zero.mpr (Ne.symm hb1)
  ext k
  simp only [phiInvTransform_apply, phiTransform_apply]
  split_ifs
  · field_simp [hden]; ring
  · field_simp [hden]

/-- Right inverse: `phiTransform p b_min (phiInvTransform p b_min u) = u` whenever `b_min ≠ 1`. -/
@[simp]
theorem phiTransform_phiInvTransform {p : ℕ} {b_min : ℝ} (hb1 : b_min ≠ 1)
    (u : EuclideanSpace ℝ (Fin (p + 1))) :
    phiTransform p b_min (phiInvTransform p b_min u) = u := by
  have hden : 1 - b_min ≠ 0 := sub_ne_zero.mpr (Ne.symm hb1)
  ext k
  simp only [phiTransform_apply, phiInvTransform_apply]
  split_ifs
  · field_simp [hden]; ring
  · field_simp [hden]

/-- Continuity of `phiTransform p b_min`. -/
theorem continuous_phiTransform (p : ℕ) (b_min : ℝ) :
    Continuous (phiTransform p b_min) := by
  rw [phiTransform_def]
  refine (PiLp.continuous_toLp 2 fun _ : Fin (p + 1) ↦ ℝ).comp (continuous_pi fun k ↦ ?_)
  split_ifs
  · exact ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) k).sub continuous_const).div_const _
  · exact (PiLp.continuous_apply 2 (fun _ ↦ ℝ) k).div_const _

/-- Continuity of `phiInvTransform p b_min`. -/
theorem continuous_phiInvTransform (p : ℕ) (b_min : ℝ) :
    Continuous (phiInvTransform p b_min) := by
  rw [phiInvTransform_def]
  refine (PiLp.continuous_toLp 2 fun _ : Fin (p + 1) ↦ ℝ).comp (continuous_pi fun k ↦ ?_)
  split_ifs
  · exact (continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) k)).add continuous_const
  · exact continuous_const.mul (PiLp.continuous_apply 2 (fun _ ↦ ℝ) k)

/-- Affine combination preservation for `phiInvTransform`. -/
theorem phiInvTransform_affine (p : ℕ) (b_min : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin (p + 1)))
    {a b : ℝ} (hab : a + b = 1) :
    phiInvTransform p b_min (a • u₁ + b • u₂) =
      a • phiInvTransform p b_min u₁ + b • phiInvTransform p b_min u₂ := by
  ext k
  simp only [phiInvTransform_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs
  · calc
      (1 - b_min) * (a * u₁ k + b * u₂ k) + b_min
          = (1 - b_min) * (a * u₁ k + b * u₂ k) + (a + b) * b_min := by rw [hab, one_mul]
      _ = a * ((1 - b_min) * u₁ k + b_min) + b * ((1 - b_min) * u₂ k + b_min) := by ring
  · ring

/-- Difference formula `Φ⁻¹(u₁) - Φ⁻¹(u₂) = (1 - b_min) • (u₁ - u₂)`. -/
theorem phiInvTransform_sub (p : ℕ) (b_min : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin (p + 1))) :
    phiInvTransform p b_min u₁ - phiInvTransform p b_min u₂ = (1 - b_min) • (u₁ - u₂) := by
  ext k
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, phiInvTransform_apply]
  split_ifs <;> ring

/-- Negative log-likelihood loss `f^{(i)}(ω_r, y) = -log P^{(i)}_{ω_r}(y.2 | y.1)`. -/
noncomputable def fNode {p : ℕ} (ωr : EuclideanSpace ℝ (Fin (p + 1)))
    (y : (Fin p → Bool) × Bool) : ℝ :=
  -Real.log (nodeCondProb ωr y.1 y.2)

/-- Definitional formula for `fNode`. -/
theorem fNode_def {p : ℕ} (ωr : EuclideanSpace ℝ (Fin (p + 1))) :
    fNode ωr = fun y ↦ -Real.log (nodeCondProb ωr y.1 y.2) := by rfl

/-- Pointwise evaluation of `fNode`. -/
@[simp]
theorem fNode_apply {p : ℕ} (ωr : EuclideanSpace ℝ (Fin (p + 1))) (y : (Fin p → Bool) × Bool) :
    fNode ωr y = -Real.log (nodeCondProb ωr y.1 y.2) := by rfl

/-- Expected negative log-likelihood `f̄^{(i)}(ω_r) = E_{Y ~ π_{Y^{(i)}}}[f^{(i)}(ω_r, Y)]`. -/
noncomputable def fBarNode {p : ℕ} {b_min : ℝ}
    {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω₀ : ω₀ ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (i : Fin p) (ωr : EuclideanSpace ℝ (Fin (p + 1))) : ℝ :=
  stationaryObj (unichainStationaryMeasure (isUnichain_pairMatrix hω₀ hb i)) fNode ωr

/-- Definitional formula for `fBarNode`. -/
theorem fBarNode_def {p : ℕ} {b_min : ℝ} {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))}
    (hω₀ : ω₀ ∈ networkParamSet p b_min) (hb : 0 < b_min) (i : Fin p) :
    fBarNode hω₀ hb i =
      stationaryObj (unichainStationaryMeasure (isUnichain_pairMatrix hω₀ hb i)) fNode := by rfl

/-- Finite-sum expansion of `fBarNode` over `y : (Fin p → Bool) × Bool`. -/
theorem fBarNode_eq_sum {p : ℕ} {b_min : ℝ} {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))}
    (hω₀ : ω₀ ∈ networkParamSet p b_min) (hb : 0 < b_min) (i : Fin p)
    (ωr : EuclideanSpace ℝ (Fin (p + 1))) :
    fBarNode hω₀ hb i ωr =
      ∑ y : (Fin p → Bool) × Bool,
        (isUnichain_pairMatrix hω₀ hb i).stationary y * fNode ωr y := by
  rw [fBarNode, stationaryObj_apply, unichainStationaryMeasure_integral]
  simp [smul_eq_mul]

/-- Maximum log-likelihood bound `f_max = -log (b_min / 2)`. -/
noncomputable def fMax (b_min : ℝ) : ℝ := -Real.log (b_min / 2)

/-- Definitional formula for `fMax`. -/
theorem fMax_def (b_min : ℝ) : fMax b_min = -Real.log (b_min / 2) := by rfl

/-- Uniform bounds `0 ≤ fNode ωr y ≤ fMax b_min` on `nodeParamSet p b_min`. -/
theorem fNode_bounds {p : ℕ} {b_min : ℝ} {ωr : EuclideanSpace ℝ (Fin (p + 1))}
    (hωr : ωr ∈ nodeParamSet p b_min) (hb : 0 < b_min) (y : (Fin p → Bool) × Bool) :
    0 ≤ fNode ωr y ∧ fNode ωr y ≤ fMax b_min := by
  have hlo : b_min / 2 ≤ nodeCondProb ωr y.1 y.2 := nodeCondProb_ge_half_b_min hωr y.1 y.2
  have hhi : nodeCondProb ωr y.1 y.2 ≤ 1 := nodeCondProb_le_one hωr hb.le y.1 y.2
  have hpos : 0 < nodeCondProb ωr y.1 y.2 := nodeCondProb_pos hωr hb y.1 y.2
  rw [fNode_apply, fMax_def]
  exact ⟨neg_nonneg.mpr (Real.log_nonpos hpos.le hhi),
    neg_le_neg (Real.log_le_log (half_pos hb) hlo)⟩

/-- Continuity of `fNode · y` on `nodeParamSet p b_min` when `0 < b_min`. -/
theorem continuousOn_fNode {p : ℕ} {b_min : ℝ} (hb : 0 < b_min)
    (y : (Fin p → Bool) × Bool) :
    ContinuousOn (fun ωr ↦ fNode ωr y) (nodeParamSet p b_min) := fun _ hωr ↦
  ((continuous_nodeCondProb y.1 y.2).continuousAt.log
    (nodeCondProb_pos hωr hb y.1 y.2).ne').neg.continuousWithinAt

/-- Continuity of `fBarNode hω₀ hb i` on `nodeParamSet p b_min`. -/
theorem continuousOn_fBarNode {p : ℕ} {b_min : ℝ}
    {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω₀ : ω₀ ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (i : Fin p) :
    ContinuousOn (fBarNode hω₀ hb i) (nodeParamSet p b_min) := by
  have heq : fBarNode hω₀ hb i = fun ωr ↦
      ∑ y : (Fin p → Bool) × Bool,
        (isUnichain_pairMatrix hω₀ hb i).stationary y * fNode ωr y :=
    funext fun ωr ↦ fBarNode_eq_sum hω₀ hb i ωr
  rw [heq]
  exact continuousOn_finsetSum Finset.univ fun y _ ↦
    continuousOn_const.mul (continuousOn_fNode hb y)

/-- Empirical visitation frequency `π̂_Y^{(T)}(y) = (1 / T) ∑_{t=0}^{T-1} 1{ySeq t = y}`. -/
noncomputable def empFreq {S : Type*} [DecidableEq S] (T : ℕ) (ySeq : ℕ → S) (y : S) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, if ySeq t = y then (1 : ℝ) else 0

/-- Definitional formula for `empFreq`. -/
theorem empFreq_def {S : Type*} [DecidableEq S] (T : ℕ) (ySeq : ℕ → S) :
    empFreq T ySeq = fun y ↦
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, if ySeq t = y then (1 : ℝ) else 0 := by rfl

/-- Pointwise evaluation of `empFreq`. -/
@[simp]
theorem empFreq_apply {S : Type*} [DecidableEq S] (T : ℕ) (ySeq : ℕ → S) (y : S) :
    empFreq T ySeq y =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, if ySeq t = y then (1 : ℝ) else 0 := by rfl

/-- Empirical vs. stationary log-likelihood discrepancy `Δ^{(i)}(ωr, T)`. -/
noncomputable def empDiscrepancy {p : ℕ} {b_min : ℝ}
    {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω₀ : ω₀ ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (i : Fin p) (ωr : EuclideanSpace ℝ (Fin (p + 1))) (T : ℕ)
    (ySeq : ℕ → (Fin p → Bool) × Bool) : ℝ :=
  |(T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, fNode ωr (ySeq t) - fBarNode hω₀ hb i ωr|

/-- Definitional formula for `empDiscrepancy`. -/
theorem empDiscrepancy_def {p : ℕ} {b_min : ℝ}
    {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω₀ : ω₀ ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (i : Fin p) (ωr : EuclideanSpace ℝ (Fin (p + 1))) (T : ℕ)
    (ySeq : ℕ → (Fin p → Bool) × Bool) :
    empDiscrepancy hω₀ hb i ωr T ySeq =
      |(T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, fNode ωr (ySeq t) - fBarNode hω₀ hb i ωr| := by rfl

/-- Empirical discrepancy bound `Δ^{(i)}(ωr, T) ≤ f_max ‖π̂_Y^{(T)} - π_Y‖_1`. -/
theorem empDiscrepancy_le {p : ℕ} {b_min : ℝ}
    {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω₀ : ω₀ ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (i : Fin p) {ωr : EuclideanSpace ℝ (Fin (p + 1))}
    (hωr : ωr ∈ nodeParamSet p b_min) (T : ℕ) (ySeq : ℕ → (Fin p → Bool) × Bool) :
    empDiscrepancy hω₀ hb i ωr T ySeq ≤
      fMax b_min * ∑ y : (Fin p → Bool) × Bool,
        |empFreq T ySeq y - (isUnichain_pairMatrix hω₀ hb i).stationary y| := by
  have hemp : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, fNode ωr (ySeq t) =
      ∑ y : (Fin p → Bool) × Bool, empFreq T ySeq y * fNode ωr y := by
    have h1 : ∑ t ∈ Finset.range T, fNode ωr (ySeq t) =
        ∑ t ∈ Finset.range T, ∑ y : (Fin p → Bool) × Bool,
          (if ySeq t = y then (1 : ℝ) else 0) * fNode ωr y :=
      Finset.sum_congr rfl fun t _ ↦ by simp
    rw [h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_mul, empFreq_apply, mul_assoc]
  rw [empDiscrepancy_def, hemp, fBarNode_eq_sum hω₀ hb i ωr, ← Finset.sum_sub_distrib]
  have hsub :
      (∑ y : (Fin p → Bool) × Bool, (empFreq T ySeq y * fNode ωr y -
        (isUnichain_pairMatrix hω₀ hb i).stationary y * fNode ωr y)) =
      ∑ y : (Fin p → Bool) × Bool,
        fNode ωr y * (empFreq T ySeq y - (isUnichain_pairMatrix hω₀ hb i).stationary y) :=
    Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hsub, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
  obtain ⟨h0, hmax⟩ := fNode_bounds hωr hb y
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_mul_of_nonneg_right hmax (abs_nonneg _)

/-- Almost-sure convergence of the empirical distribution `π̂_Y^{(T)}` to `π_Y` in `ℓ₁`
along `markovChainLaw μ_init (unichainKernel hPair)`, without requiring aperiodicity. -/
theorem ae_tendsto_empTV_pairMatrix {p : ℕ} {b_min : ℝ}
    {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω₀ : ω₀ ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (i : Fin p) (μ_init : Measure ((Fin p → Bool) × Bool))
    [IsProbabilityMeasure μ_init] :
    let hPair := isUnichain_pairMatrix hω₀ hb i
    ∀ᵐ ySeq ∂markovChainLaw μ_init (unichainKernel hPair),
      Tendsto (fun T : ℕ ↦
        ∑ y : (Fin p → Bool) × Bool, |empFreq T ySeq y - hPair.stationary y|) atTop (𝓝 0) := by
  dsimp only
  let hPair := isUnichain_pairMatrix hω₀ hb i
  have hy : ∀ y : (Fin p → Bool) × Bool, ∀ᵐ ySeq ∂markovChainLaw μ_init (unichainKernel hPair),
      Tendsto (fun T : ℕ ↦ empFreq T ySeq y) atTop (𝓝 (hPair.stationary y)) := fun y ↦ by
    have hc := ae_tendsto_cesaro_pairMatrix hω₀ hb i μ_init
      (fun s : (Fin p → Bool) × Bool ↦ if s = y then (1 : ℝ) else 0)
    have hsum : (∑ s : (Fin p → Bool) × Bool,
        hPair.stationary s * (if s = y then (1 : ℝ) else 0)) = hPair.stationary y := by simp
    simpa [empFreq_def, hsum] using hc
  filter_upwards [ae_all_iff.mpr hy] with ySeq hySeq
  have hzero : (0 : ℝ) = ∑ _y : (Fin p → Bool) × Bool,
      |hPair.stationary _y - hPair.stationary _y| := by simp
  rw [hzero]
  exact tendsto_finsetSum Finset.univ fun y _ ↦ ((hySeq y).sub tendsto_const_nhds).abs

/-- Deterministic ML consistency bridge: along any path where `‖π̂_Y^{(T)} - π_Y‖_1 → 0` and
empirical ML minimizers `ωSeq T ∈ Ω_r` converge to `(ω₀ i)`, `(ω₀ i)` minimizes `fBarNode`. -/
theorem isMinOn_fBarNode_of_ml_limit {p : ℕ} {b_min : ℝ}
    {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω₀ : ω₀ ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (i : Fin p) (ySeq : ℕ → (Fin p → Bool) × Bool)
    (htv : Tendsto (fun T : ℕ ↦ ∑ y : (Fin p → Bool) × Bool,
      |empFreq T ySeq y - (isUnichain_pairMatrix hω₀ hb i).stationary y|) atTop (𝓝 0))
    (ωSeq : ℕ → EuclideanSpace ℝ (Fin (p + 1))) (hω_mem : ∀ T, ωSeq T ∈ nodeParamSet p b_min)
    (hω_min : ∀ T : ℕ, ∀ ωr ∈ nodeParamSet p b_min,
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, fNode (ωSeq T) (ySeq t) ≤
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, fNode ωr (ySeq t))
    (hω_lim : Tendsto ωSeq atTop (𝓝 (ω₀ i))) :
    IsMinOn (fBarNode hω₀ hb i) (nodeParamSet p b_min) (ω₀ i) := by
  obtain ⟨ωStar, hωStar_mem, hωStar_min⟩ :=
    (isCompact_nodeParamSet p b_min).exists_isMinOn ⟨ω₀ i, hω₀ i⟩
      (continuousOn_fBarNode hω₀ hb i)
  let err (T : ℕ) : ℝ := 2 * fMax b_min * ∑ y : (Fin p → Bool) × Bool,
    |empFreq T ySeq y - (isUnichain_pairMatrix hω₀ hb i).stationary y|
  have hle : ∀ T : ℕ, fBarNode hω₀ hb i (ωSeq T) ≤ fBarNode hω₀ hb i ωStar + err T := fun T ↦ by
    have hd1 := empDiscrepancy_le hω₀ hb i (hω_mem T) T ySeq
    have hd2 := empDiscrepancy_le hω₀ hb i hωStar_mem T ySeq
    rw [empDiscrepancy_def] at hd1 hd2
    have h1 := (abs_le.mp hd1).1; have h2 := (abs_le.mp hd2).2
    have h3 := hω_min T ωStar hωStar_mem
    dsimp only [err]; linarith
  have hf_lim : Tendsto (fun T ↦ fBarNode hω₀ hb i (ωSeq T)) atTop
      (𝓝 (fBarNode hω₀ hb i (ω₀ i))) :=
    ((continuousOn_fBarNode hω₀ hb i).continuousWithinAt (hω₀ i)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hω_lim
        (Eventually.of_forall hω_mem))
  have hrhs_lim : Tendsto (fun T ↦ fBarNode hω₀ hb i ωStar + err T) atTop
      (𝓝 (fBarNode hω₀ hb i ωStar)) := by
    simpa [err] using tendsto_const_nhds.add (htv.const_mul (2 * fMax b_min))
  have hle0 := le_of_tendsto_of_tendsto hf_lim hrhs_lim (Eventually.of_forall hle)
  exact fun ωr hωr ↦ hle0.trans (hωStar_min hωr)

/-- KL-divergence decomposition of the population excess log-likelihood:
`f̄^{(i)}(ω_r) - f̄^{(i)}((ω₀)_i) = ∑_x π_X(x) D_KL(P^{(i)}_{(ω₀)_i}(·|x) ‖ P^{(i)}_{ω_r}(·|x))`. -/
theorem fBarNode_sub_eq_klDiv {p : ℕ} {b_min : ℝ}
    {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω₀ : ω₀ ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (i : Fin p) {ωr : EuclideanSpace ℝ (Fin (p + 1))}
    (hωr : ωr ∈ nodeParamSet p b_min) :
    fBarNode hω₀ hb i ωr - fBarNode hω₀ hb i (ω₀ i) =
      ∑ x : Fin p → Bool, (isUnichain_opinionMatrix hω₀ hb).stationary x *
        InformationTheory.discreteKLDiv
          (fun z ↦ nodeCondProb (ω₀ i) x z) (fun z ↦ nodeCondProb ωr x z) := by
  rw [fBarNode_eq_sum hω₀ hb i ωr, fBarNode_eq_sum hω₀ hb i (ω₀ i), ← Finset.sum_sub_distrib,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hterm : ∀ z : Bool,
      (isUnichain_pairMatrix hω₀ hb i).stationary (x, z) * fNode ωr (x, z) -
        (isUnichain_pairMatrix hω₀ hb i).stationary (x, z) * fNode (ω₀ i) (x, z) =
      (isUnichain_opinionMatrix hω₀ hb).stationary x *
        (nodeCondProb (ω₀ i) x z *
          Real.log (nodeCondProb (ω₀ i) x z / nodeCondProb ωr x z)) := by
    intro z
    have h0 := (nodeCondProb_pos (hω₀ i) hb x z).ne'
    have h1 := (nodeCondProb_pos hωr hb x z).ne'
    rw [stationary_pairMatrix_eq hω₀ hb i x z, fNode_apply, fNode_apply, Real.log_div h0 h1]
    ring
  simp_rw [hterm, ← Finset.mul_sum, ← InformationTheory.discreteKLDiv_eq_sum]

/-- Unconditional optimality: `(ω₀ i)` minimizes `fBarNode hω₀ hb i` on `nodeParamSet p b_min`. -/
theorem isMinOn_fBarNode {p : ℕ} {b_min : ℝ}
    {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω₀ : ω₀ ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (i : Fin p) :
    IsMinOn (fBarNode hω₀ hb i) (nodeParamSet p b_min) (ω₀ i) := by
  rw [isMinOn_iff]
  intro ωr hωr
  rw [← sub_nonneg, fBarNode_sub_eq_klDiv hω₀ hb i hωr]
  refine Finset.sum_nonneg fun x _ ↦ mul_nonneg
    (stationary_opinionMatrix_pos hω₀ hb x).le ?_
  exact InformationTheory.discreteKLDiv_nonneg
    (fun z ↦ (nodeCondProb_pos (hω₀ i) hb x z).le)
    (fun z ↦ (nodeCondProb_pos hωr hb x z).le)
    (sum_bool_nodeCondProb (ω₀ i) x)
    (sum_bool_nodeCondProb ωr x)
    (fun z hz ↦ absurd hz (nodeCondProb_pos hωr hb x z).ne')

private theorem discreteKLDiv_eq_zero_iff_eq_of_pos {X : Type*} [Fintype X] {p q : X → ℝ}
    (hp₀ : ∀ x, 0 < p x) (hq₀ : ∀ x, 0 < q x) (hp₁ : ∑ x, p x = 1) (hq₁ : ∑ x, q x = 1)
    (hkl : InformationTheory.discreteKLDiv p q = 0) :
    ∀ x, p x = q x := by
  let g : X → ℝ := fun x ↦ p x * Real.log (p x / q x) - (p x - q x)
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ by
    have hr := Real.self_sub_one_le_mul_log (div_pos (hp₀ x) (hq₀ x)).le
    have hmul := mul_le_mul_of_nonneg_left hr (hq₀ x).le
    have hsimp : q x * (p x / q x - 1) = p x - q x := by field_simp [(hq₀ x).ne']
    have hsimp2 : q x * (p x / q x * Real.log (p x / q x)) = p x * Real.log (p x / q x) := by
      field_simp [(hq₀ x).ne']
    dsimp only [g]
    linarith
  have hsum : ∑ x, g x = 0 := by
    simp only [g, Finset.sum_sub_distrib, ← InformationTheory.discreteKLDiv_eq_sum, hkl, hp₁, hq₁,
      sub_self]
  have hg_zero : ∀ x, g x = 0 := fun x ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hg_nn y).mp hsum x (Finset.mem_univ x)
  intro x
  by_contra hne
  have hratio : p x / q x ≠ 1 := fun h ↦ hne (div_eq_one_iff_eq (hq₀ x).ne' |>.mp h)
  have hlt := Real.self_sub_one_lt_mul_log (div_pos (hp₀ x) (hq₀ x)).le hratio
  have hmul := mul_lt_mul_of_pos_left hlt (hq₀ x)
  have hsimp : q x * (p x / q x - 1) = p x - q x := by field_simp [(hq₀ x).ne']
  have hsimp2 : q x * (p x / q x * Real.log (p x / q x)) = p x * Real.log (p x / q x) := by
    field_simp [(hq₀ x).ne']
  have hgx := hg_zero x
  dsimp only [g] at hgx
  linarith

private theorem eq_of_nodeCondProb_eq {p : ℕ} {ω₁ ω₂ : EuclideanSpace ℝ (Fin (p + 1))}
    (h : ∀ (x : Fin p → Bool) (z : Bool), nodeCondProb ω₁ x z = nodeCondProb ω₂ x z) :
    ω₁ = ω₂ := by
  have hlast : ω₁ (Fin.last p) = ω₂ (Fin.last p) := by
    have h0 := h (fun _ ↦ false) true
    simp [nodeCondProb_true] at h0
    linarith
  have hcast : ∀ j : Fin p, ω₁ j.castSucc = ω₂ j.castSucc := by
    intro j
    let ej : Fin p → Bool := fun k ↦ decide (k = j)
    have hj := h ej true
    simp only [nodeCondProb_true, ej, decide_eq_true_eq, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hlast] at hj
    linarith
  ext k
  cases k using Fin.lastCases with
  | last => exact hlast
  | cast j => exact hcast j

/-- Uniqueness of the minimizer `(ω₀ i)` of `fBarNode hω₀ hb i` on `nodeParamSet p b_min`. -/
theorem eq_of_fBarNode_le {p : ℕ} {b_min : ℝ}
    {ω₀ : Fin p → EuclideanSpace ℝ (Fin (p + 1))} (hω₀ : ω₀ ∈ networkParamSet p b_min)
    (hb : 0 < b_min) (i : Fin p) {ωr : EuclideanSpace ℝ (Fin (p + 1))}
    (hωr : ωr ∈ nodeParamSet p b_min)
    (hle : fBarNode hω₀ hb i ωr ≤ fBarNode hω₀ hb i (ω₀ i)) :
    ωr = ω₀ i := by
  have hge : fBarNode hω₀ hb i (ω₀ i) ≤ fBarNode hω₀ hb i ωr :=
    isMinOn_fBarNode hω₀ hb i hωr
  have hdiff0 : fBarNode hω₀ hb i ωr - fBarNode hω₀ hb i (ω₀ i) = 0 := by linarith
  rw [fBarNode_sub_eq_klDiv hω₀ hb i hωr] at hdiff0
  have hnn : ∀ x : Fin p → Bool,
      0 ≤ (isUnichain_opinionMatrix hω₀ hb).stationary x *
        InformationTheory.discreteKLDiv
          (fun z ↦ nodeCondProb (ω₀ i) x z) (fun z ↦ nodeCondProb ωr x z) := by
    intro x
    refine mul_nonneg (stationary_opinionMatrix_pos hω₀ hb x).le ?_
    exact InformationTheory.discreteKLDiv_nonneg
      (fun z ↦ (nodeCondProb_pos (hω₀ i) hb x z).le)
      (fun z ↦ (nodeCondProb_pos hωr hb x z).le)
      (sum_bool_nodeCondProb (ω₀ i) x)
      (sum_bool_nodeCondProb ωr x)
      (fun z hz ↦ absurd hz (nodeCondProb_pos hωr hb x z).ne')
  have hprob_eq : ∀ (x : Fin p → Bool) (z : Bool),
      nodeCondProb ωr x z = nodeCondProb (ω₀ i) x z := by
    intro x z
    have hterm0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hnn y).mp hdiff0 x (Finset.mem_univ x)
    have hkl0 : InformationTheory.discreteKLDiv
        (fun w ↦ nodeCondProb (ω₀ i) x w) (fun w ↦ nodeCondProb ωr x w) = 0 :=
      (mul_eq_zero.mp hterm0).resolve_left (stationary_opinionMatrix_pos hω₀ hb x).ne'
    exact (discreteKLDiv_eq_zero_iff_eq_of_pos
      (fun w ↦ nodeCondProb_pos (hω₀ i) hb x w)
      (fun w ↦ nodeCondProb_pos hωr hb x w)
      (sum_bool_nodeCondProb (ω₀ i) x)
      (sum_bool_nodeCondProb ωr x) hkl0 z).symm
  exact eq_of_nodeCondProb_eq hprob_eq

end Papers.arxiv_2610_34433
