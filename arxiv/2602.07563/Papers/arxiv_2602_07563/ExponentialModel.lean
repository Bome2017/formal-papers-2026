module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Moment generating
   functions in combinatorial optimization: Bipartite matching", arXiv:2602.07563 (v1),
   https://arxiv.org/abs/2602.07563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomAssignment.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Moments.Basic
public import Papers.arxiv_2602_07563.GhostCombinatorics
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Exponential Edge-Cost Measures and Ghost Generating Expectations

Canonical probabilistic model for minimum-cost bipartite $k$-matchings and extended ghost
$k$-matchings with independent exponential edge costs in Lean with standard axioms for
`arXiv:2602.07563v1`.

## Main declarations

- `Papers.arxiv_2602_07563.edgeCostMeasure`, `Papers.arxiv_2602_07563.ghostEdgeRate`,
  `Papers.arxiv_2602_07563.ghostCostMeasure`: canonical product exponential measures on
  `Fin m × Fin n → ℝ` and `Option (Fin m) × Fin n → ℝ`, bridged to `canonicalIIDMeasure`,
  `minAssignmentCost`, and `IsIIDNonnegAssignment`.
- `Papers.arxiv_2602_07563.matchingCostRV`, `Papers.arxiv_2602_07563.ghostCostRV`,
  `Papers.arxiv_2602_07563.subgraphGhostCostRV`, `Papers.arxiv_2602_07563.complexMGF`:
  measurable matching-cost random variables, complex moment generating function, bridges to
  `ProbabilityTheory.mgf` and `MeasureTheory.charFun`, and $(m, n)$-transpose symmetry.
- `Papers.arxiv_2602_07563.ae_unique_minGhostKMatching`,
  `Papers.arxiv_2602_07563.ae_unique_minSubgraphGhostKMatching`,
  `Papers.arxiv_2602_07563.ghostCountIndicator`,
  `Papers.arxiv_2602_07563.subgraphGhostCountIndicator`,
  `Papers.arxiv_2602_07563.ghostExpectation`,
  `Papers.arxiv_2602_07563.mixedGhostExpectation`: almost sure uniqueness of minimum-cost
  matchings, ghost-count indicators, and column-permutation symmetry.

## Source correspondence

- `\label{S:bipartiteMatching}` (`Moments1.tex`, lines 5429–5434): `edgeCostMeasure`,
  `edgeCostMeasure_diag_eq_canonicalIIDMeasure`,
  `minBipartiteMatchingCost_diag_eq_minAssignmentCost`, `isIIDNonnegAssignment_edgeCostMeasure`,
  `matchingCostRV`, `complexMGF`, `complexMGF_ofReal`, `complexMGF_I_mul`, `complexMGF_swap`.
- `\label{S:ghost}`, `\label{ghostGenerating}` (`Moments1.tex`, lines 5435–5451, 5773–5784):
  `ghostEdgeRate`, `ghostCostMeasure`, `ghostCostRV`, `subgraphGhostCostRV`,
  `ae_unique_minGhostKMatching`, `ae_unique_minSubgraphGhostKMatching`, `ghostCountIndicator`,
  `subgraphGhostCountIndicator`, `ghostExpectation`, `mixedGhostExpectation`.
- `\label{L:integration}` (`Moments1.tex`, lines 5850–5855): `permGhostCols`,
  `measurePreserving_permGhostCols`, `nsmul_integral_cexp_mul_ghostEdgeMemIndicator_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_07563

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

/-! ### Section 1: Canonical Exponential Edge-Cost Measures and `RandomAssignment` Bridge -/

section CanonicalMeasures

/-- Canonical product measure on `Fin m × Fin n → ℝ` with i.i.d. `expMeasure 1` edge costs. -/
noncomputable def edgeCostMeasure (m n : ℕ) : Measure (Fin m × Fin n → ℝ) :=
  Measure.pi fun _ ↦ expMeasure 1

/-- Definitional unfolding of `edgeCostMeasure`. -/
theorem edgeCostMeasure_def (m n : ℕ) :
    edgeCostMeasure m n = Measure.pi fun _ ↦ expMeasure 1 := by rfl

/-- `edgeCostMeasure m n` is a probability measure. -/
instance instIsProbabilityMeasureEdgeCostMeasure (m n : ℕ) :
    IsProbabilityMeasure (edgeCostMeasure m n) := by
  have := isProbabilityMeasure_expMeasure one_pos; rw [edgeCostMeasure_def]; infer_instance

/-- On $K_{n,n}$, `edgeCostMeasure n n` coincides with `canonicalIIDMeasure`. -/
theorem edgeCostMeasure_diag_eq_canonicalIIDMeasure (n : ℕ) :
    edgeCostMeasure n n = canonicalIIDMeasure (Fin n) (expMeasure 1) := by
  rw [edgeCostMeasure_def, canonicalIIDMeasure_apply_def]

/-- On $K_{n,n}$, `minBipartiteMatchingCost n n n cost` coincides with `minAssignmentCost`. -/
theorem minBipartiteMatchingCost_diag_eq_minAssignmentCost (n : ℕ) (cost : Fin n × Fin n → ℝ) :
    minBipartiteMatchingCost n n n cost = minAssignmentCost (fun i j ↦ cost (i, j)) := by
  apply le_antisymm
  · obtain ⟨σ, hσ⟩ := exists_matchingCost_eq_minAssignmentCost (fun i j ↦ cost (i, j))
    let f : Fin n ↪ Fin n × Fin n := ⟨fun i ↦ (i, σ i), fun _ _ h ↦ congrArg Prod.fst h⟩
    have hM : IsBipartiteKMatching n (Finset.univ.map f) := by
      refine (isBipartiteKMatching_def n _).mpr ⟨by simp, fun e₁ h₁ e₂ h₂ heq ↦ ?_,
        fun e₁ h₁ e₂ h₂ heq ↦ ?_⟩
      · rcases Finset.mem_map.mp h₁ with ⟨_, -, rfl⟩
        rcases Finset.mem_map.mp h₂ with ⟨_, -, rfl⟩; exact congrArg f heq
      · rcases Finset.mem_map.mp h₁ with ⟨_, -, rfl⟩
        rcases Finset.mem_map.mp h₂ with ⟨_, -, rfl⟩; exact congrArg f (σ.injective heq)
    calc minBipartiteMatchingCost n n n cost
        ≤ matchingCost cost (Finset.univ.map f) :=
          minBipartiteMatchingCost_le_of_isBipartiteKMatching hM
      _ = ProbabilityTheory.matchingCost (fun i j ↦ cost (i, j)) σ := by
          rw [matchingCost_def, Finset.sum_map, ProbabilityTheory.matchingCost_apply]; rfl
      _ = minAssignmentCost (fun i j ↦ cost (i, j)) := hσ
  · obtain ⟨M, hM, hmin⟩ := exists_isBipartiteKMatching_matchingCost_eq (le_min le_rfl le_rfl) cost
    have hleft : matchedLeft M = Finset.univ :=
      Finset.eq_univ_of_card _ (hM.card_matchedLeft.trans (Fintype.card_fin n).symm)
    have hex : ∀ i : Fin n, ∃ j : Fin n, (i, j) ∈ M := fun i ↦
      mem_matchedLeft.mp (hleft ▸ Finset.mem_univ i)
    rcases (isBipartiteKMatching_def n M).mp hM with ⟨_, h1M, h2M⟩
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective (fun i ↦ (hex i).choose)
      (Finite.injective_iff_bijective.mp fun i₁ i₂ h ↦
        congrArg Prod.fst (h2M _ (hex i₁).choose_spec _ (hex i₂).choose_spec h))
    have hM_eq : M = Finset.univ.map ⟨fun i ↦ (i, σ i), fun _ _ h ↦ congrArg Prod.fst h⟩ := by
      ext ⟨i, j⟩; simp only [Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun hij ↦ ⟨i, Prod.ext rfl (congrArg Prod.snd (h1M _ (hex i).choose_spec _ hij rfl))⟩,
        fun ⟨k, hk⟩ ↦ hk ▸ (hex k).choose_spec⟩
    rw [← hmin, hM_eq, matchingCost_def, Finset.sum_map]
    exact minAssignmentCost_le_matchingCost (fun i j ↦ cost (i, j)) σ

/-- Under `edgeCostMeasure n n`, `(i, j) ↦ ω (i, j)` forms an `IsIIDNonnegAssignment`. -/
theorem isIIDNonnegAssignment_edgeCostMeasure (n : ℕ) :
    IsIIDNonnegAssignment (edgeCostMeasure n n) (fun i j ω ↦ ω (i, j)) (expMeasure 1) := by
  have := isProbabilityMeasure_expMeasure one_pos
  rw [edgeCostMeasure_diag_eq_canonicalIIDMeasure, ← canonicalIIDEntry_def]
  exact isIIDNonnegAssignment_canonical (Fin n) (expMeasure 1)
    hasPowerLawLowerTail_expMeasure_one.measure_Iio_zero

/-- Exponential rate of an edge in `(A + g, B)`: ordinary edges have rate `1`, ghost edges `h`. -/
def ghostEdgeRate (m n : ℕ) (h : ℝ) (e : Option (Fin m) × Fin n) : ℝ :=
  match e.1 with | some _ => 1 | none => h

/-- Definitional unfolding of `ghostEdgeRate`. -/
theorem ghostEdgeRate_def (m n : ℕ) (h : ℝ) (e : Option (Fin m) × Fin n) :
    ghostEdgeRate m n h e = match e.1 with | some _ => 1 | none => h := by rfl

@[simp] theorem ghostEdgeRate_some (m n : ℕ) (h : ℝ) (a : Fin m) (b : Fin n) :
    ghostEdgeRate m n h (some a, b) = 1 := by rfl

@[simp] theorem ghostEdgeRate_none (m n : ℕ) (h : ℝ) (b : Fin n) :
    ghostEdgeRate m n h (none, b) = h := by rfl

/-- When `0 < h`, every edge in `Option (Fin m) × Fin n` has strictly positive rate. -/
theorem ghostEdgeRate_pos {m n : ℕ} {h : ℝ} (hh : 0 < h) (e : Option (Fin m) × Fin n) :
    0 < ghostEdgeRate m n h e := by rcases e with ⟨_ | _, _⟩; exacts [hh, one_pos]

/-- Canonical product measure on `Option (Fin m) × Fin n → ℝ` with rates `1` and `h`. -/
noncomputable def ghostCostMeasure (m n : ℕ) (h : ℝ) : Measure (Option (Fin m) × Fin n → ℝ) :=
  Measure.pi fun e ↦ expMeasure (ghostEdgeRate m n h e)

/-- Definitional unfolding of `ghostCostMeasure`. -/
theorem ghostCostMeasure_def (m n : ℕ) (h : ℝ) :
    ghostCostMeasure m n h = Measure.pi fun e ↦ expMeasure (ghostEdgeRate m n h e) := by rfl

/-- When `0 < h`, `ghostCostMeasure m n h` is a probability measure. -/
theorem isProbabilityMeasure_ghostCostMeasure {m n : ℕ} {h : ℝ} (hh : 0 < h) :
    IsProbabilityMeasure (ghostCostMeasure m n h) := by
  have (e : Option (Fin m) × Fin n) := isProbabilityMeasure_expMeasure (ghostEdgeRate_pos hh e)
  rw [ghostCostMeasure_def]; infer_instance

/-- Product exponential variables with positive rates are strictly positive almost surely. -/
theorem ae_pos_pi_exp {ι : Type*} [Fintype ι] {r : ι → ℝ} (hr : ∀ i, 0 < r i) :
    ∀ᵐ x ∂(Measure.pi fun i ↦ expMeasure (r i)), ∀ i, 0 < x i := by
  have (i : ι) := isProbabilityMeasure_expMeasure (hr i); rw [ae_all_iff]; intro i
  exact TauCeti.Probability.ae_pos_of_hasLaw_expMeasure
    (measurePreserving_eval (fun j ↦ expMeasure (r j)) i).hasLaw

/-- Almost surely under `edgeCostMeasure m n`, every ordinary edge cost is strictly positive. -/
theorem ae_pos_edgeCostMeasure {m n : ℕ} : ∀ᵐ ω ∂edgeCostMeasure m n, ∀ e, 0 < ω e := by
  rw [edgeCostMeasure_def]; exact ae_pos_pi_exp fun _ ↦ one_pos

/-- Almost surely under `ghostCostMeasure m n h` (`0 < h`), every edge cost is strictly positive. -/
theorem ae_pos_ghostCostMeasure {m n : ℕ} {h : ℝ} (hh : 0 < h) :
    ∀ᵐ ω ∂ghostCostMeasure m n h, ∀ e, 0 < ω e := by
  rw [ghostCostMeasure_def]; exact ae_pos_pi_exp (ghostEdgeRate_pos hh)

end CanonicalMeasures

/-! ### Section 2: Matching-Cost Random Variables, Complex MGF, Bridges, and Symmetry -/

section MatchingCostRVs

/-- Minimum cost $C_{k,m,n}(\omega)$ of an ordinary bipartite $k$-matching on `Fin m × Fin n`. -/
noncomputable def matchingCostRV (k m n : ℕ) (ω : Fin m × Fin n → ℝ) : ℝ :=
  minBipartiteMatchingCost k m n ω

/-- Definitional unfolding of `matchingCostRV`. -/
theorem matchingCostRV_def (k m n : ℕ) (ω : Fin m × Fin n → ℝ) :
    matchingCostRV k m n ω = minBipartiteMatchingCost k m n ω := by rfl

@[simp] theorem matchingCostRV_zero (m n : ℕ) (ω : Fin m × Fin n → ℝ) :
    matchingCostRV 0 m n ω = 0 := minBipartiteMatchingCost_zero m n ω

/-- Continuity of `matchingCostRV k m n`. -/
@[fun_prop] theorem continuous_matchingCostRV (k m n : ℕ) : Continuous (matchingCostRV k m n) := by
  rw [show matchingCostRV k m n = fun ω ↦ minBipartiteMatchingCost k m n ω from rfl]
  simp_rw [minBipartiteMatchingCost_def]; split_ifs
  · refine Continuous.finset_inf'_apply _ fun M _ ↦ ?_
    simp_rw [matchingCost_def]; exact continuous_finsetSum M fun e _ ↦ continuous_apply e
  · exact continuous_const

/-- Measurability of `matchingCostRV k m n`. -/
@[fun_prop] theorem measurable_matchingCostRV (k m n : ℕ) : Measurable (matchingCostRV k m n) :=
  (continuous_matchingCostRV k m n).measurable

/-- Almost sure nonnegativity of `matchingCostRV k m n` under `edgeCostMeasure m n`. -/
theorem ae_nonneg_matchingCostRV (k m n : ℕ) :
    ∀ᵐ ω ∂edgeCostMeasure m n, 0 ≤ matchingCostRV k m n ω :=
  ae_pos_edgeCostMeasure.mono fun _ hω ↦ minBipartiteMatchingCost_nonneg fun e ↦ (hω e).le

/-- Minimum cost of an extended ghost $k$-matching on `Option (Fin m) × Fin n`. -/
noncomputable def ghostCostRV (k m n : ℕ) (ω : Option (Fin m) × Fin n → ℝ) : ℝ :=
  minGhostMatchingCost k m n ω

/-- Definitional unfolding of `ghostCostRV`. -/
theorem ghostCostRV_def (k m n : ℕ) (ω : Option (Fin m) × Fin n → ℝ) :
    ghostCostRV k m n ω = minGhostMatchingCost k m n ω := by rfl

@[simp] theorem ghostCostRV_zero (m n : ℕ) (ω : Option (Fin m) × Fin n → ℝ) :
    ghostCostRV 0 m n ω = 0 := minGhostMatchingCost_zero m n ω

/-- Continuity of `ghostCostRV k m n`. -/
@[fun_prop] theorem continuous_ghostCostRV (k m n : ℕ) : Continuous (ghostCostRV k m n) := by
  rw [show ghostCostRV k m n = fun ω ↦ minGhostMatchingCost k m n ω from rfl]
  simp_rw [minGhostMatchingCost_def]; split_ifs
  · refine Continuous.finset_inf'_apply _ fun M _ ↦ ?_
    simp_rw [matchingCost_def]; exact continuous_finsetSum M fun e _ ↦ continuous_apply e
  · exact continuous_const

/-- Measurability of `ghostCostRV k m n`. -/
@[fun_prop] theorem measurable_ghostCostRV (k m n : ℕ) : Measurable (ghostCostRV k m n) :=
  (continuous_ghostCostRV k m n).measurable

/-- Almost sure nonnegativity of `ghostCostRV k m n` under `ghostCostMeasure m n h`. -/
theorem ae_nonneg_ghostCostRV (k m n : ℕ) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ ω ∂ghostCostMeasure m n h, 0 ≤ ghostCostRV k m n ω :=
  (ae_pos_ghostCostMeasure hh).mono fun _ hω ↦ minGhostMatchingCost_nonneg fun e ↦ (hω e).le

/-- Minimum cost of a ghost $k$-matching on $(A + g, B - b_n)$. -/
noncomputable def subgraphGhostCostRV (k m n : ℕ) (ω : Option (Fin m) × Fin n → ℝ) : ℝ :=
  minSubgraphGhostCost k m n ω

/-- Definitional unfolding of `subgraphGhostCostRV`. -/
theorem subgraphGhostCostRV_def (k m n : ℕ) (ω : Option (Fin m) × Fin n → ℝ) :
    subgraphGhostCostRV k m n ω = minSubgraphGhostCost k m n ω := by rfl

/-- Continuity of `subgraphGhostCostRV k m n`. -/
@[fun_prop] theorem continuous_subgraphGhostCostRV (k m n : ℕ) :
    Continuous (subgraphGhostCostRV k m n) := by
  have heq : subgraphGhostCostRV k m n =
      fun ω ↦ ghostCostRV k m (n - 1) (fun e ↦ ω (e.1, ⟨e.2.1, by omega⟩)) := by
    ext ω; rw [subgraphGhostCostRV_def, minSubgraphGhostCost_def, ghostCostRV_def]
  rw [heq]
  exact (continuous_ghostCostRV k m (n - 1)).comp (continuous_pi fun _ ↦ continuous_apply _)

/-- Measurability of `subgraphGhostCostRV k m n`. -/
@[fun_prop] theorem measurable_subgraphGhostCostRV (k m n : ℕ) :
    Measurable (subgraphGhostCostRV k m n) :=
  (continuous_subgraphGhostCostRV k m n).measurable

/-- Almost sure nonnegativity of `subgraphGhostCostRV k m n` under `ghostCostMeasure m n h`. -/
theorem ae_nonneg_subgraphGhostCostRV (k m n : ℕ) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ ω ∂ghostCostMeasure m n h, 0 ≤ subgraphGhostCostRV k m n ω :=
  (ae_pos_ghostCostMeasure hh).mono fun ω hω ↦ by
    rw [subgraphGhostCostRV_def, minSubgraphGhostCost_def]
    exact minGhostMatchingCost_nonneg fun e ↦ (hω _).le

/-- Complex moment generating function $F_{k,m,n}(z) = \mathbb{E}[\exp(z \cdot C_{k,m,n})]$. -/
noncomputable def complexMGF (k m n : ℕ) (z : ℂ) : ℂ :=
  ∫ ω, Complex.exp (z * (matchingCostRV k m n ω : ℂ)) ∂(edgeCostMeasure m n)

/-- Definitional unfolding of `complexMGF`. -/
theorem complexMGF_def (k m n : ℕ) (z : ℂ) : complexMGF k m n z =
      ∫ ω, Complex.exp (z * (matchingCostRV k m n ω : ℂ)) ∂(edgeCostMeasure m n) := by rfl

@[simp] theorem complexMGF_zero_left (m n : ℕ) (z : ℂ) : complexMGF 0 m n z = 1 := by
  simp [complexMGF_def]

@[simp] theorem complexMGF_zero_right (k m n : ℕ) : complexMGF k m n 0 = 1 := by
  simp [complexMGF_def]

/-- For every `t : ℝ`, `complexMGF k m n (t : ℂ)` coincides with the coerced real `mgf`. -/
theorem complexMGF_ofReal (k m n : ℕ) (t : ℝ) : complexMGF k m n (t : ℂ) =
      ((mgf (matchingCostRV k m n) (edgeCostMeasure m n) t : ℝ) : ℂ) := by
  have h1 : ((∫ ω, Real.exp (t * matchingCostRV k m n ω) ∂edgeCostMeasure m n : ℝ) : ℂ) =
      ∫ ω, ((Real.exp (t * matchingCostRV k m n ω) : ℝ) : ℂ) ∂edgeCostMeasure m n :=
    integral_ofReal.symm
  rw [complexMGF_def, mgf]; dsimp only; rw [h1]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by
    dsimp only; rw [← Complex.ofReal_mul, Complex.ofReal_exp])

/-- Along `z = I * t`, `complexMGF k m n (I * t)` coincides with `MeasureTheory.charFun`. -/
theorem complexMGF_I_mul (k m n : ℕ) (t : ℝ) : complexMGF k m n (Complex.I * (t : ℂ)) =
      charFun ((edgeCostMeasure m n).map (matchingCostRV k m n)) t := by
  rw [charFun_apply_real, integral_map (measurable_matchingCostRV k m n).aemeasurable
    (by fun_prop), complexMGF_def]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; congr 1; ring)

private lemma isBipartiteKMatching_map_swap {A B : Type} {k : ℕ} {M : Finset (A × B)}
    (hM : IsBipartiteKMatching k M) :
    IsBipartiteKMatching k (M.map ⟨Prod.swap, Prod.swap_injective⟩) := by
  rcases (isBipartiteKMatching_def k M).mp hM with ⟨hc, h1, h2⟩
  refine (isBipartiteKMatching_def k _).mpr ⟨by simp [hc], fun e₁ he₁ e₂ he₂ hs1 ↦ ?_,
    fun e₁ he₁ e₂ he₂ hs2 ↦ ?_⟩
  · rcases Finset.mem_map.mp he₁ with ⟨_, hx₁, rfl⟩
    rcases Finset.mem_map.mp he₂ with ⟨_, hx₂, rfl⟩; exact congrArg Prod.swap (h2 _ hx₁ _ hx₂ hs1)
  · rcases Finset.mem_map.mp he₁ with ⟨_, hx₁, rfl⟩
    rcases Finset.mem_map.mp he₂ with ⟨_, hx₂, rfl⟩; exact congrArg Prod.swap (h1 _ hx₁ _ hx₂ hs2)

/-- Transpose symmetry of `minBipartiteMatchingCost` under swapping `Fin m` and `Fin n`. -/
theorem minBipartiteMatchingCost_swap (k m n : ℕ) (cost : Fin n × Fin m → ℝ) :
    minBipartiteMatchingCost k m n (fun e ↦ cost e.swap) = minBipartiteMatchingCost k n m cost := by
  by_cases hk : k ≤ min m n
  · have hknm : k ≤ min n m := (min_comm m n) ▸ hk
    apply le_antisymm
    · obtain ⟨N, hN, hminN⟩ := exists_isBipartiteKMatching_matchingCost_eq hknm cost
      calc minBipartiteMatchingCost k m n (fun e ↦ cost e.swap)
          ≤ matchingCost (fun e ↦ cost e.swap) (N.map ⟨Prod.swap, Prod.swap_injective⟩) :=
            minBipartiteMatchingCost_le_of_isBipartiteKMatching (isBipartiteKMatching_map_swap hN)
        _ = matchingCost cost N := by rw [matchingCost_def, matchingCost_def, Finset.sum_map]; simp
        _ = minBipartiteMatchingCost k n m cost := hminN
    · obtain ⟨M, hM, hminM⟩ := exists_isBipartiteKMatching_matchingCost_eq hk (fun e ↦ cost e.swap)
      calc minBipartiteMatchingCost k n m cost
          ≤ matchingCost cost (M.map ⟨Prod.swap, Prod.swap_injective⟩) :=
            minBipartiteMatchingCost_le_of_isBipartiteKMatching (isBipartiteKMatching_map_swap hM)
        _ = matchingCost (fun e ↦ cost e.swap) M := by
            rw [matchingCost_def, matchingCost_def, Finset.sum_map]; rfl
        _ = minBipartiteMatchingCost k m n (fun e ↦ cost e.swap) := hminM
  · have hknm : ¬ k ≤ min n m := (min_comm m n) ▸ hk
    rw [minBipartiteMatchingCost_def, minBipartiteMatchingCost_def,
      dite_eq_right_iff.mpr fun h ↦ (hk h).elim, dite_eq_right_iff.mpr fun h ↦ (hknm h).elim]

/-- Transpose symmetry $F_{k,m,n}(z) = F_{k,n,m}(z)$ of `complexMGF`. -/
theorem complexMGF_swap (k m n : ℕ) (z : ℂ) : complexMGF k m n z = complexMGF k n m z := by
  have := isProbabilityMeasure_expMeasure one_pos
  let Φ := MeasurableEquiv.piCongrLeft (fun _ : Fin m × Fin n ↦ ℝ)
    (Equiv.prodComm (Fin m) (Fin n)).symm
  have hmp : MeasurePreserving Φ (edgeCostMeasure n m) (edgeCostMeasure m n) := by
    rw [edgeCostMeasure_def, edgeCostMeasure_def]
    exact measurePreserving_piCongrLeft (fun _ : Fin m × Fin n ↦ expMeasure 1) _
  rw [complexMGF_def, ← hmp.integral_comp', complexMGF_def]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); dsimp only; congr 2
  rw [matchingCostRV_def, matchingCostRV_def, ← minBipartiteMatchingCost_swap]; rfl

private lemma integrable_cexp_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : Measurable X) (hnn : ∀ᵐ ω ∂μ, 0 ≤ X ω) {z : ℂ}
    (hz : z.re ≤ 0) : Integrable (fun ω ↦ Complex.exp (z * (X ω : ℂ))) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Complex.exp (z * (X ω : ℂ))) μ :=
    (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.measurable_ofReal.comp hX))).aestronglyMeasurable
  refine Integrable.of_bound hmeas 1 (hnn.mono fun ω hω ↦ ?_); rw [Complex.norm_exp]
  refine Real.exp_le_one_iff.mpr ?_
  simpa [Complex.mul_re] using mul_nonpos_of_nonpos_of_nonneg hz hω

/-- Integrability of `ω ↦ Complex.exp (z * matchingCostRV k m n ω)` for `z.re ≤ 0`. -/
theorem integrable_cexp_matchingCostRV_of_re_nonpos {k m n : ℕ} {z : ℂ} (hz : z.re ≤ 0) :
    Integrable (fun ω ↦ Complex.exp (z * (matchingCostRV k m n ω : ℂ))) (edgeCostMeasure m n) :=
  integrable_cexp_of_ae_nonneg (measurable_matchingCostRV k m n) (ae_nonneg_matchingCostRV k m n) hz

/-- Integrability of `ω ↦ Complex.exp (z * ghostCostRV k m n ω)` for `0 < h`, `z.re ≤ 0`. -/
theorem integrable_cexp_ghostCostRV_of_re_nonpos {k m n : ℕ} {h : ℝ} (hh : 0 < h) {z : ℂ}
    (hz : z.re ≤ 0) :
    Integrable (fun ω ↦ Complex.exp (z * (ghostCostRV k m n ω : ℂ))) (ghostCostMeasure m n h) := by
  have := isProbabilityMeasure_ghostCostMeasure (m := m) (n := n) hh
  exact integrable_cexp_of_ae_nonneg (measurable_ghostCostRV k m n)
    (ae_nonneg_ghostCostRV k m n hh) hz

/-- Integrability of `ω ↦ Complex.exp (z * subgraphGhostCostRV k m n ω)` for `0 < h`, `z.re ≤ 0`. -/
theorem integrable_cexp_subgraphGhostCostRV_of_re_nonpos {k m n : ℕ} {h : ℝ} (hh : 0 < h) {z : ℂ}
    (hz : z.re ≤ 0) :
    Integrable (fun ω ↦ Complex.exp (z * (subgraphGhostCostRV k m n ω : ℂ)))
      (ghostCostMeasure m n h) := by
  have := isProbabilityMeasure_ghostCostMeasure (m := m) (n := n) hh
  exact integrable_cexp_of_ae_nonneg (measurable_subgraphGhostCostRV k m n)
    (ae_nonneg_subgraphGhostCostRV k m n hh) hz

/-- Integrability of `ω ↦ Real.exp (t * matchingCostRV k m n ω)` for `t ≤ 0`. -/
theorem integrable_exp_matchingCostRV_of_nonpos {k m n : ℕ} {t : ℝ} (ht : t ≤ 0) :
    Integrable (fun ω ↦ Real.exp (t * matchingCostRV k m n ω)) (edgeCostMeasure m n) := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ Real.exp (t * matchingCostRV k m n ω))
      (edgeCostMeasure m n) :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_matchingCostRV k m n))).aestronglyMeasurable
  refine Integrable.of_bound hmeas 1 ((ae_nonneg_matchingCostRV k m n).mono fun ω hω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht hω)

end MatchingCostRVs

/-! ### Section 3: A.s. Uniqueness, Ghost-Count Indicators, Symmetry, and $h \to 0^+$ Limits -/

section GhostIndicatorsAndLimits

/-- Splitting a finite product probability measure at a designated coordinate `i₀`. -/
theorem measure_pi_split_coord {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (i₀ : ι) :
    ∃ (N : ℕ) (e : Fin (N + 1) ≃ ι) (k₀ : Fin (N + 1)), e k₀ = i₀ ∧ MeasurePreserving
        ((MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e).symm.trans
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) k₀))
        (Measure.pi μ) ((μ i₀).prod (Measure.pi fun j : Fin N ↦ μ (e (k₀.succAbove j)))) := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩; let N := Fintype.card ι - 1
  let e : Fin (N + 1) ≃ ι := Fintype.equivOfCardEq (by simp [N]; omega)
  let k₀ : Fin (N + 1) := e.symm i₀; have hek₀ : e k₀ = i₀ := e.apply_symm_apply i₀
  refine ⟨N, e, k₀, hek₀, ?_⟩
  have h2 := measurePreserving_piFinSuccAbove (fun k : Fin (N + 1) ↦ μ (e k)) k₀
  rw [hek₀] at h2; exact h2.comp (measurePreserving_piCongrLeft μ e).symm

private lemma measure_pi_matchingCost_eq_zero {E : Type*} [Fintype E]
    (μ : E → Measure ℝ) [∀ e, IsProbabilityMeasure (μ e)] [∀ e, NullSingletonClass (μ e)]
    {M₁ M₂ : Finset E} (hne : M₁ ≠ M₂) :
    Measure.pi μ {ω : E → ℝ | matchingCost ω M₁ = matchingCost ω M₂} = 0 := by
  classical
  have hex : ∃ e₀ : E, (e₀ ∈ M₁ ∧ e₀ ∉ M₂) ∨ (e₀ ∈ M₂ ∧ e₀ ∉ M₁) := by
    by_contra hall; push Not at hall
    exact hne (Finset.ext fun e ↦ ⟨fun h1 ↦ (hall e).1 h1, fun h2 ↦ (hall e).2 h2⟩)
  obtain ⟨e₀, he₀⟩ := hex; obtain ⟨N, e, k₀, hek₀, hmp⟩ := measure_pi_split_coord μ e₀
  let Ψ := (MeasurableEquiv.piCongrLeft (fun _ : E ↦ ℝ) e).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ ℝ) k₀)
  let S : Set (E → ℝ) := {ω | matchingCost ω M₁ = matchingCost ω M₂}
  have hSm : MeasurableSet S := by
    simp only [S]; simp_rw [matchingCost_def]
    exact measurableSet_eq_fun (Finset.measurable_sum M₁ fun x _ ↦ measurable_pi_apply x)
      (Finset.measurable_sum M₂ fun x _ ↦ measurable_pi_apply x)
  have hpre : Measure.pi μ S =
      ((μ e₀).prod (Measure.pi fun j : Fin N ↦ μ (e (k₀.succAbove j)))) (Ψ.symm ⁻¹' S) := by
    rw [← hmp.map_eq, Measure.map_apply Ψ.measurable (Ψ.symm.measurable hSm)]; congr 1; ext ω; simp
  rw [hpre, Measure.prod_apply_symm (Ψ.symm.measurable hSm)]
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y ↦ ?_)
  change (μ e₀) {x : ℝ | Ψ.symm (x, y) ∈ S} = 0; let rhs : ℝ := (if e₀ ∈ M₁ then (1 : ℝ) else -1) *
    ((∑ x ∈ M₂.erase e₀, Ψ.symm (0, y) x) - (∑ x ∈ M₁.erase e₀, Ψ.symm (0, y) x))
  have hsub : {x : ℝ | Ψ.symm (x, y) ∈ S} ⊆ {rhs} := by
    intro x hx; change matchingCost (Ψ.symm (x, y)) M₁ = matchingCost (Ψ.symm (x, y)) M₂ at hx
    have hval : ∀ (a : ℝ) (z : E), Ψ.symm (a, y) z =
        Fin.insertNth (α := fun _ : Fin (N + 1) ↦ ℝ) k₀ a y (e.symm z) := fun a z ↦ by
      simp [Ψ, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.piCongrLeft,
        Equiv.piCongrLeft, Fin.insertNthEquiv]
    have hx0 : Ψ.symm (x, y) e₀ = x := by
      rw [hval, show e.symm e₀ = k₀ by rw [← hek₀, Equiv.symm_apply_apply],
        Fin.insertNth_apply_same]
    have hrest : ∀ M : Finset E,
        ∑ z ∈ M.erase e₀, Ψ.symm (x, y) z = ∑ z ∈ M.erase e₀, Ψ.symm (0, y) z := fun M ↦
      Finset.sum_congr rfl fun z hz ↦ by
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq fun h : e.symm z = k₀ ↦
          (Finset.mem_erase.mp hz).1 (by rw [← hek₀, ← h, e.apply_symm_apply])
        rw [hval, hval, ← hj, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    change x = rhs; rcases he₀ with ⟨h1, h2⟩ | ⟨h2, h1⟩
    · rw [matchingCost_def, matchingCost_def, ← Finset.add_sum_erase _ _ h1,
        ← Finset.erase_eq_of_notMem h2, hx0, hrest M₁, hrest M₂] at hx
      simp only [rhs, h1, ↓reduceIte]; linarith
    · rw [matchingCost_def, matchingCost_def, ← Finset.erase_eq_of_notMem h1,
        ← Finset.add_sum_erase _ _ h2, hx0, hrest M₁, hrest M₂] at hx
      simp only [rhs, h1, ↓reduceIte]; linarith
  exact measure_mono_null hsub (measure_singleton rhs)

/-- Coordinates of a finite product of atomless probability measures are pairwise distinct
almost surely. -/
theorem ae_pi_pairwise_ne {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NullSingletonClass (μ i)] :
    ∀ᵐ x ∂Measure.pi μ, ∀ i j : ι, i ≠ j → x i ≠ x j := by
  classical
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; by_cases hij : i = j
  · exact ae_of_all _ fun _ h ↦ (h hij).elim
  · have h0 : (Measure.pi μ) {x | x i = x j} = 0 := by
      simpa [matchingCost_singleton] using measure_pi_matchingCost_eq_zero μ
        (fun h : ({i} : Finset ι) = {j} ↦ hij (Finset.singleton_injective h))
    rw [ae_iff]; simpa [hij] using h0

/-- Distinct subsets in a finite family have distinct matching costs almost surely under an
atomless product measure. -/
theorem ae_pairwise_matchingCost_ne {E : Type} [Fintype E]
    (μ : E → Measure ℝ) [∀ e, IsProbabilityMeasure (μ e)] [∀ e, NullSingletonClass (μ e)]
    (ℱ : Finset (Finset E)) :
    ∀ᵐ ω ∂Measure.pi μ, ∀ M₁ ∈ ℱ, ∀ M₂ ∈ ℱ, M₁ ≠ M₂ → matchingCost ω M₁ ≠ matchingCost ω M₂ := by
  rw [ae_all_iff]; intro M₁; rw [ae_all_iff]; intro _; rw [ae_all_iff]; intro M₂
  rw [ae_all_iff]; intro _; by_cases hne : M₁ = M₂; · exact ae_of_all _ fun _ h ↦ (h hne).elim
  · rw [ae_iff]; simpa [hne] using measure_pi_matchingCost_eq_zero μ hne

private lemma ae_unique_min_in_finset {E : Type} [Fintype E]
    (μ : E → Measure ℝ) [∀ e, IsProbabilityMeasure (μ e)] [∀ e, NullSingletonClass (μ e)]
    (ℱ : Finset (Finset E)) (P : Finset E → Prop) (hP_mem : ∀ {M}, P M → M ∈ ℱ)
    (c : (E → ℝ) → ℝ) (hex : ∀ ω, ∃ M₀, P M₀ ∧ matchingCost ω M₀ = c ω) :
    ∀ᵐ ω ∂Measure.pi μ, ∃! M : Finset E, P M ∧ matchingCost ω M = c ω := by
  refine (ae_pairwise_matchingCost_ne μ ℱ).mono fun ω hω ↦ ?_
  obtain ⟨M₀, hM₀, hmin₀⟩ := hex ω; refine ⟨M₀, ⟨hM₀, hmin₀⟩, fun M ⟨hM, hmin⟩ ↦ ?_⟩
  by_contra hne; exact hω M (hP_mem hM) M₀ (hP_mem hM₀) hne (hmin.trans hmin₀.symm)

/-- Under `ghostCostMeasure m n h` (`0 < h`), distinct subsets `M₁ ≠ M₂` have distinct costs a.s. -/
theorem measure_matchingCost_eq_zero_of_ne {m n : ℕ} {h : ℝ} (hh : 0 < h)
    {M₁ M₂ : Finset (Option (Fin m) × Fin n)} (hne : M₁ ≠ M₂) :
    ghostCostMeasure m n h {ω | matchingCost ω M₁ = matchingCost ω M₂} = 0 := by
  have (e : Option (Fin m) × Fin n) := isProbabilityMeasure_expMeasure (ghostEdgeRate_pos hh e)
  rw [ghostCostMeasure_def]
  exact measure_pi_matchingCost_eq_zero (fun e ↦ expMeasure (ghostEdgeRate m n h e)) hne

/-- Under `edgeCostMeasure m n`, distinct subsets `M₁ ≠ M₂` have distinct costs a.s. -/
theorem measure_edgeCost_matchingCost_eq_zero_of_ne {m n : ℕ}
    {M₁ M₂ : Finset (Fin m × Fin n)} (hne : M₁ ≠ M₂) :
    edgeCostMeasure m n {ω | matchingCost ω M₁ = matchingCost ω M₂} = 0 := by
  have := isProbabilityMeasure_expMeasure one_pos; rw [edgeCostMeasure_def]
  exact measure_pi_matchingCost_eq_zero (fun _ ↦ expMeasure 1) hne

/-- Almost sure uniqueness of the minimum-cost extended ghost $k$-matching when `k ≤ n`, `0 < h`. -/
theorem ae_unique_minGhostKMatching {k m n : ℕ} (hk : k ≤ n) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ ω ∂ghostCostMeasure m n h, ∃! M : Finset (Option (Fin m) × Fin n),
        IsGhostKMatching k M ∧ matchingCost ω M = minGhostMatchingCost k m n ω := by
  have (e : Option (Fin m) × Fin n) := isProbabilityMeasure_expMeasure (ghostEdgeRate_pos hh e)
  rw [ghostCostMeasure_def]
  exact ae_unique_min_in_finset _ (ghostKMatchings m n k) (IsGhostKMatching k)
    mem_ghostKMatchings.mpr _ (exists_isGhostKMatching_matchingCost_eq (m := m) hk)

/-- Almost sure uniqueness of the minimum-cost subgraph ghost $k$-matching when `1 ≤ n`,
`k ≤ n - 1`, and `0 < h`. -/
theorem ae_unique_minSubgraphGhostKMatching {k m n : ℕ} (hn : 1 ≤ n) (hk : k ≤ n - 1)
    {h : ℝ} (hh : 0 < h) :
    ∀ᵐ ω ∂ghostCostMeasure m n h, ∃! M : Finset (Option (Fin m) × Fin n),
        IsSubgraphGhostKMatching k m n M ∧ matchingCost ω M = minSubgraphGhostCost k m n ω := by
  have (e : Option (Fin m) × Fin n) := isProbabilityMeasure_expMeasure (ghostEdgeRate_pos hh e)
  rw [ghostCostMeasure_def]
  exact ae_unique_min_in_finset _ (ghostKMatchings m n k) (IsSubgraphGhostKMatching k m n)
    (fun hM ↦ mem_ghostKMatchings.mpr (isSubgraphGhostKMatching_iff.mp hM).1) _
    (exists_isSubgraphGhostKMatching_matchingCost_eq hn hk)

/-- Almost sure uniqueness of the minimum-cost ordinary bipartite $k$-matching
when `k ≤ min m n`. -/
theorem ae_unique_minBipartiteKMatching {k m n : ℕ} (hk : k ≤ min m n) : ∀ᵐ ω ∂edgeCostMeasure m n,
      ∃! M : Finset (Fin m × Fin n),
        IsBipartiteKMatching k M ∧ matchingCost ω M = minBipartiteMatchingCost k m n ω := by
  have := isProbabilityMeasure_expMeasure one_pos; rw [edgeCostMeasure_def]
  exact ae_unique_min_in_finset _ (bipartiteKMatchings (Fin m) (Fin n) k) (IsBipartiteKMatching k)
    mem_bipartiteKMatchings.mpr _ (exists_isBipartiteKMatching_matchingCost_eq hk)

private lemma measurableSet_strictMinIn {E : Type} (ℱ₀ ℱ : Finset (Finset E)) :
    MeasurableSet {ω : E → ℝ | ∃ M ∈ ℱ₀, ∀ M' ∈ ℱ, M' ≠ M →
      matchingCost ω M < matchingCost ω M'} := by
  classical
  have heq : {ω : E → ℝ | ∃ M ∈ ℱ₀, ∀ M' ∈ ℱ, M' ≠ M → matchingCost ω M < matchingCost ω M'} =
      ⋃ M ∈ ℱ₀, ⋂ M' ∈ ℱ.erase M, {ω : E → ℝ | matchingCost ω M < matchingCost ω M'} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Finset.mem_erase, exists_prop]
    exact ⟨fun ⟨M, hM, hs⟩ ↦ ⟨M, hM, fun M' ⟨hne, hM'⟩ ↦ hs M' hM' hne⟩,
      fun ⟨M, hM, hs⟩ ↦ ⟨M, hM, fun M' hM' hne ↦ hs M' ⟨hne, hM'⟩⟩⟩
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun M _ ↦ Finset.measurableSet_biInter _ fun M' _ ↦ ?_
  simp_rw [matchingCost_def]
  exact measurableSet_lt (Finset.measurable_sum M fun e _ ↦ measurable_pi_apply e)
    (Finset.measurable_sum M' fun e _ ↦ measurable_pi_apply e)

private lemma card_ghostEdgeSet_le_of_isGhostKMatching {A B : Type*} {k : ℕ}
    {M : Finset (Option A × B)} (hM : IsGhostKMatching k M) : (ghostEdgeSet M).card ≤ k :=
  (Finset.card_le_card fun _ he ↦ (mem_ghostEdgeSet.mp he).1).trans_eq
    ((isGhostKMatching_def k M).mp hM).1

/-- Event that the extended ghost $k$-matching problem admits a unique minimum-cost solution
containing exactly `d` ghost edges. -/
def HasUniqueMinGhostWithCount (k m n d : ℕ) (ω : Option (Fin m) × Fin n → ℝ) : Prop :=
  ∃ M : Finset (Option (Fin m) × Fin n), IsGhostKMatching k M ∧ (ghostEdgeSet M).card = d ∧
      matchingCost ω M = minGhostMatchingCost k m n ω ∧
      ∀ M' : Finset (Option (Fin m) × Fin n),
        IsGhostKMatching k M' → matchingCost ω M' = minGhostMatchingCost k m n ω → M' = M

/-- Characterization of `HasUniqueMinGhostWithCount k m n d ω` via strict cost optimality. -/
theorem hasUniqueMinGhostWithCount_iff_strict {k m n d : ℕ} {ω : Option (Fin m) × Fin n → ℝ} :
    HasUniqueMinGhostWithCount k m n d ω ↔ ∃ M : Finset (Option (Fin m) × Fin n),
        IsGhostKMatching k M ∧ (ghostEdgeSet M).card = d ∧ ∀ M' : Finset (Option (Fin m) × Fin n),
            IsGhostKMatching k M' → M' ≠ M → matchingCost ω M < matchingCost ω M' := by
  constructor
  · rintro ⟨M, hM, hd, hmin, huniq⟩; refine ⟨M, hM, hd, fun M' hM' hne ↦ ?_⟩
    exact lt_of_le_of_ne (hmin.trans_le (minGhostMatchingCost_le_of_isGhostKMatching hM'))
      fun heq ↦ hne (huniq M' hM' (heq.symm.trans hmin))
  · rintro ⟨M, hM, hd, hstrict⟩; have hmin : matchingCost ω M = minGhostMatchingCost k m n ω := by
      have hk : k ≤ n := ghostKMatchings_nonempty_iff.mp ⟨M, mem_ghostKMatchings.mpr hM⟩
      obtain ⟨M₀, hM₀, hmin₀⟩ := exists_isGhostKMatching_matchingCost_eq (m := m) hk ω
      by_cases h0 : M₀ = M; · exact h0 ▸ hmin₀
      · have := hmin₀.trans_le (minGhostMatchingCost_le_of_isGhostKMatching hM)
        linarith [hstrict M₀ hM₀ h0]
    exact ⟨M, hM, hd, hmin, fun M' hM' _ ↦ by by_contra hne; linarith [hstrict M' hM' hne]⟩

/-- Measurability of `{ω | HasUniqueMinGhostWithCount k m n d ω}`. -/
theorem measurableSet_hasUniqueMinGhostWithCount (k m n d : ℕ) :
    MeasurableSet {ω | HasUniqueMinGhostWithCount k m n d ω} := by
  have heq : {ω | HasUniqueMinGhostWithCount k m n d ω} = {ω : Option (Fin m) × Fin n → ℝ |
        ∃ M ∈ (ghostKMatchings m n k).filter fun M ↦ (ghostEdgeSet M).card = d,
          ∀ M' ∈ ghostKMatchings m n k, M' ≠ M → matchingCost ω M < matchingCost ω M'} := by
    ext ω; simp only [Set.mem_ofPred_eq, hasUniqueMinGhostWithCount_iff_strict, Finset.mem_filter,
      mem_ghostKMatchings, and_assoc]
  rw [heq]; exact measurableSet_strictMinIn _ _

/-- Indicator random variable $I_{k,m,n}(d)$ of `HasUniqueMinGhostWithCount k m n d ω`. -/
noncomputable def ghostCountIndicator (k m n d : ℕ) (ω : Option (Fin m) × Fin n → ℝ) : ℝ :=
  Set.indicator {ω | HasUniqueMinGhostWithCount k m n d ω} (fun _ ↦ (1 : ℝ)) ω

/-- Definitional unfolding of `ghostCountIndicator`. -/
theorem ghostCountIndicator_def (k m n d : ℕ) (ω : Option (Fin m) × Fin n → ℝ) :
    ghostCountIndicator k m n d ω =
      Set.indicator {ω | HasUniqueMinGhostWithCount k m n d ω} (fun _ ↦ (1 : ℝ)) ω := by rfl

/-- Measurability of `ghostCountIndicator k m n d`. -/
@[fun_prop] theorem measurable_ghostCountIndicator (k m n d : ℕ) :
    Measurable (ghostCountIndicator k m n d) :=
  measurable_const.indicator (measurableSet_hasUniqueMinGhostWithCount k m n d)

/-- Nonnegativity of `ghostCountIndicator k m n d`. -/
theorem ghostCountIndicator_nonneg (k m n d : ℕ) (ω : Option (Fin m) × Fin n → ℝ) :
    0 ≤ ghostCountIndicator k m n d ω := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω

/-- Pointwise upper bound `ghostCountIndicator k m n d ω ≤ 1`. -/
theorem ghostCountIndicator_le_one (k m n d : ℕ) (ω : Option (Fin m) × Fin n → ℝ) :
    ghostCountIndicator k m n d ω ≤ 1 := Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω

/-- Impossible ghost-edge count `k < d` forces `ghostCountIndicator k m n d ω = 0`. -/
theorem ghostCountIndicator_of_gt {k m n d : ℕ} (hkd : k < d) (ω : Option (Fin m) × Fin n → ℝ) :
    ghostCountIndicator k m n d ω = 0 := by
  rw [ghostCountIndicator_def]; refine Set.indicator_of_notMem ?_ _
  rintro ⟨_, hM, _, -, -⟩; have := card_ghostEdgeSet_le_of_isGhostKMatching hM; omega

/-- Impossible ordinary-edge count `m + d < k` forces `ghostCountIndicator k m n d ω = 0`. -/
theorem ghostCountIndicator_of_card_lt {k m n d : ℕ} (hkmd : m + d < k)
    (ω : Option (Fin m) × Fin n → ℝ) : ghostCountIndicator k m n d ω = 0 := by
  rw [ghostCountIndicator_def]; refine Set.indicator_of_notMem ?_ _
  rintro ⟨M, hM, _, -, -⟩; have := hM.card_matchedOrdinary_add_card_ghostEdgeSet
  have : (matchedOrdinary M).card ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  omega

/-- Mutual exclusivity of `ghostCountIndicator k m n d₁` and `ghostCountIndicator k m n d₂`. -/
theorem ghostCountIndicator_mul_eq_zero_of_ne {k m n d₁ d₂ : ℕ} (hne : d₁ ≠ d₂)
    (ω : Option (Fin m) × Fin n → ℝ) :
    ghostCountIndicator k m n d₁ ω * ghostCountIndicator k m n d₂ ω = 0 := by
  rw [ghostCountIndicator_def, ghostCountIndicator_def]
  by_cases h1 : HasUniqueMinGhostWithCount k m n d₁ ω
  · have h2 : ω ∉ {ω | HasUniqueMinGhostWithCount k m n d₂ ω} := by
      rintro ⟨M₂, hM₂, hd₂, hmin₂, -⟩; rcases h1 with ⟨_, _, hd₁, _, huniq₁⟩
      exact hne (hd₁.symm.trans ((congrArg (fun M ↦ (ghostEdgeSet M).card)
        (huniq₁ M₂ hM₂ hmin₂)).symm.trans hd₂))
    rw [Set.indicator_of_notMem h2, mul_zero]
  · rw [Set.indicator_of_notMem (show ω ∉ _ from h1), zero_mul]

/-- Almost surely under `ghostCostMeasure m n h` (`k ≤ n`, `0 < h`), `ghostCountIndicator k m n d`
sums to `1` over `d ∈ Finset.range (k + 1)`. -/
theorem sum_ghostCountIndicator_ae_eq_one {k m n : ℕ} (hk : k ≤ n) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ ω ∂ghostCostMeasure m n h,
      ∑ d ∈ Finset.range (k + 1), ghostCountIndicator k m n d ω = 1 := by
  refine (ae_unique_minGhostKMatching (m := m) hk hh).mono fun ω ⟨M₀, ⟨hM₀, hmin₀⟩, huniq₀⟩ ↦ ?_
  let d₀ := (ghostEdgeSet M₀).card
  have hd₀_mem : d₀ ∈ Finset.range (k + 1) := by
    rw [Finset.mem_range]; have := card_ghostEdgeSet_le_of_isGhostKMatching hM₀; omega
  rw [Finset.sum_eq_single d₀]
  · have hmem₀ : HasUniqueMinGhostWithCount k m n d₀ ω :=
      ⟨M₀, hM₀, rfl, hmin₀, fun M' hM' hmin' ↦ huniq₀ M' ⟨hM', hmin'⟩⟩
    rw [ghostCountIndicator_def, Set.indicator_of_mem hmem₀]
  · intro d _ hne; have hnot : ω ∉ {ω | HasUniqueMinGhostWithCount k m n d ω} := by
      rintro ⟨M, hM, hd, hmin, -⟩
      exact hne (hd.symm.trans (congrArg (fun X ↦ (ghostEdgeSet X).card) (huniq₀ M ⟨hM, hmin⟩)))
    rw [ghostCountIndicator_def, Set.indicator_of_notMem hnot]
  · intro hnot; exact (hnot hd₀_mem).elim

/-- Event that the induced-subgraph ghost $k$-matching problem on `(A + g, B - b_n)` admits a
unique minimum-cost solution containing exactly `d` ghost edges. -/
def HasUniqueMinSubgraphGhostWithCount (k m n d : ℕ) (ω : Option (Fin m) × Fin n → ℝ) : Prop :=
  ∃ M : Finset (Option (Fin m) × Fin n),
    IsSubgraphGhostKMatching k m n M ∧ (ghostEdgeSet M).card = d ∧
      matchingCost ω M = minSubgraphGhostCost k m n ω ∧
      ∀ M' : Finset (Option (Fin m) × Fin n), IsSubgraphGhostKMatching k m n M' →
          matchingCost ω M' = minSubgraphGhostCost k m n ω → M' = M

/-- Characterization of `HasUniqueMinSubgraphGhostWithCount k m n d ω` via strict optimality. -/
theorem hasUniqueMinSubgraphGhostWithCount_iff_strict {k m n d : ℕ}
    {ω : Option (Fin m) × Fin n → ℝ} :
    HasUniqueMinSubgraphGhostWithCount k m n d ω ↔ ∃ M : Finset (Option (Fin m) × Fin n),
        IsSubgraphGhostKMatching k m n M ∧ (ghostEdgeSet M).card = d ∧
          ∀ M' : Finset (Option (Fin m) × Fin n),
            IsSubgraphGhostKMatching k m n M' → M' ≠ M → matchingCost ω M < matchingCost ω M' := by
  constructor
  · rintro ⟨M, hM, hd, hmin, huniq⟩; refine ⟨M, hM, hd, fun M' hM' hne ↦ ?_⟩
    by_cases hn : 1 ≤ n
    · exact lt_of_le_of_ne
        (hmin.trans_le (minSubgraphGhostCost_le_of_isSubgraphGhostKMatching hn hM'))
        fun heq ↦ hne (huniq M' hM' (heq.symm.trans hmin))
    · have hn0 : n = 0 := by omega
      subst n; exact (hne ((Finset.eq_empty_of_forall_notMem fun e _ ↦ Fin.elim0 e.2).trans
        (Finset.eq_empty_of_forall_notMem fun e _ ↦ Fin.elim0 e.2).symm)).elim
  · rintro ⟨M, hM, hd, hstrict⟩; by_cases hn : 1 ≤ n
    · have hk : k ≤ n - 1 := ghostKMatchings_nonempty_iff.mp
        ⟨_, mem_ghostKMatchings.mpr ((subgraphGhostKMatchingEquiv hn).symm ⟨M, hM⟩).2⟩
      have hmin : matchingCost ω M = minSubgraphGhostCost k m n ω := by
        obtain ⟨M₀, hM₀, hmin₀⟩ := exists_isSubgraphGhostKMatching_matchingCost_eq hn hk ω
        by_cases h0 : M₀ = M; · exact h0 ▸ hmin₀
        · have := hmin₀.trans_le (minSubgraphGhostCost_le_of_isSubgraphGhostKMatching hn hM)
          linarith [hstrict M₀ hM₀ h0]
      exact ⟨M, hM, hd, hmin, fun M' hM' _ ↦ by by_contra hne; linarith [hstrict M' hM' hne]⟩
    · have hn0 : n = 0 := by omega
      subst n
      have hM_emp : M = ∅ := Finset.eq_empty_of_forall_notMem fun e _ ↦ Fin.elim0 e.2
      have hk0 : k = 0 :=
        ((isGhostKMatching_def k M).mp (isSubgraphGhostKMatching_iff.mp hM).1).1.symm.trans
          (by simp [hM_emp])
      subst k
      have hmin : matchingCost ω M = minSubgraphGhostCost 0 m 0 ω := by
        rw [minSubgraphGhostCost_def, minGhostMatchingCost_zero, hM_emp, matchingCost_empty]
      exact ⟨M, hM, hd, hmin, fun _ _ _ ↦
        (Finset.eq_empty_of_forall_notMem fun e _ ↦ Fin.elim0 e.2).trans hM_emp.symm⟩

/-- Measurability of `{ω | HasUniqueMinSubgraphGhostWithCount k m n d ω}`. -/
theorem measurableSet_hasUniqueMinSubgraphGhostWithCount (k m n d : ℕ) :
    MeasurableSet {ω | HasUniqueMinSubgraphGhostWithCount k m n d ω} := by
  let allSub := (ghostKMatchings m n k).filter fun M ↦ ∀ e ∈ M, ∀ _ : 1 ≤ n, e.2 ≠ ⟨n - 1, by omega⟩
  have heq : {ω | HasUniqueMinSubgraphGhostWithCount k m n d ω} = {ω : Option (Fin m) × Fin n → ℝ |
        ∃ M ∈ allSub.filter fun M ↦ (ghostEdgeSet M).card = d,
          ∀ M' ∈ allSub, M' ≠ M → matchingCost ω M < matchingCost ω M'} := by
    ext ω; simp only [Set.mem_ofPred_eq, hasUniqueMinSubgraphGhostWithCount_iff_strict, allSub,
      Finset.mem_filter, mem_ghostKMatchings, isSubgraphGhostKMatching_iff, and_assoc]
  rw [heq]; exact measurableSet_strictMinIn _ _

/-- Indicator random variable $I_{k,m,n-1}(d)$ on the induced subgraph $(A + g, B - b_n)$. -/
noncomputable def subgraphGhostCountIndicator (k m n d : ℕ) (ω : Option (Fin m) × Fin n → ℝ) : ℝ :=
  Set.indicator {ω | HasUniqueMinSubgraphGhostWithCount k m n d ω} (fun _ ↦ (1 : ℝ)) ω

/-- Definitional unfolding of `subgraphGhostCountIndicator`. -/
theorem subgraphGhostCountIndicator_def (k m n d : ℕ) (ω : Option (Fin m) × Fin n → ℝ) :
    subgraphGhostCountIndicator k m n d ω =
      Set.indicator {ω | HasUniqueMinSubgraphGhostWithCount k m n d ω} (fun _ ↦ (1 : ℝ)) ω := by
  rfl

/-- Measurability of `subgraphGhostCountIndicator k m n d`. -/
@[fun_prop] theorem measurable_subgraphGhostCountIndicator (k m n d : ℕ) :
    Measurable (subgraphGhostCountIndicator k m n d) :=
  measurable_const.indicator (measurableSet_hasUniqueMinSubgraphGhostWithCount k m n d)

/-- Nonnegativity of `subgraphGhostCountIndicator k m n d`. -/
theorem subgraphGhostCountIndicator_nonneg (k m n d : ℕ) (ω : Option (Fin m) × Fin n → ℝ) :
    0 ≤ subgraphGhostCountIndicator k m n d ω := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω

/-- Pointwise upper bound `subgraphGhostCountIndicator k m n d ω ≤ 1`. -/
theorem subgraphGhostCountIndicator_le_one (k m n d : ℕ) (ω : Option (Fin m) × Fin n → ℝ) :
    subgraphGhostCountIndicator k m n d ω ≤ 1 := Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω

/-- Impossible ghost-edge count `k < d` forces `subgraphGhostCountIndicator k m n d ω = 0`. -/
theorem subgraphGhostCountIndicator_of_gt {k m n d : ℕ} (hkd : k < d)
    (ω : Option (Fin m) × Fin n → ℝ) : subgraphGhostCountIndicator k m n d ω = 0 := by
  rw [subgraphGhostCountIndicator_def]; refine Set.indicator_of_notMem ?_ _; rintro ⟨_, hM, _, -, -⟩
  have := card_ghostEdgeSet_le_of_isGhostKMatching (isSubgraphGhostKMatching_iff.mp hM).1; omega

/-- Almost surely under `ghostCostMeasure m n h` (`1 ≤ n`, `k ≤ n - 1`, `0 < h`),
`subgraphGhostCountIndicator k m n d` sums to `1` over `d ∈ Finset.range (k + 1)`. -/
theorem sum_subgraphGhostCountIndicator_ae_eq_one {k m n : ℕ} (hn : 1 ≤ n) (hk : k ≤ n - 1)
    {h : ℝ} (hh : 0 < h) :
    ∀ᵐ ω ∂ghostCostMeasure m n h,
      ∑ d ∈ Finset.range (k + 1), subgraphGhostCountIndicator k m n d ω = 1 := by
  refine (ae_unique_minSubgraphGhostKMatching (m := m) hn hk hh).mono
    fun ω ⟨M₀, ⟨hM₀, hmin₀⟩, huniq₀⟩ ↦ ?_
  let d₀ := (ghostEdgeSet M₀).card
  have hd₀_mem : d₀ ∈ Finset.range (k + 1) := by
    rw [Finset.mem_range]
    have := card_ghostEdgeSet_le_of_isGhostKMatching (isSubgraphGhostKMatching_iff.mp hM₀).1; omega
  rw [Finset.sum_eq_single d₀]
  · have hmem₀ : HasUniqueMinSubgraphGhostWithCount k m n d₀ ω :=
      ⟨M₀, hM₀, rfl, hmin₀, fun M' hM' hmin' ↦ huniq₀ M' ⟨hM', hmin'⟩⟩
    rw [subgraphGhostCountIndicator_def, Set.indicator_of_mem hmem₀]
  · intro d _ hne; have hnot : ω ∉ {ω | HasUniqueMinSubgraphGhostWithCount k m n d ω} := by
      rintro ⟨M, hM, hd, hmin, -⟩
      exact hne (hd.symm.trans (congrArg (fun X ↦ (ghostEdgeSet X).card) (huniq₀ M ⟨hM, hmin⟩)))
    rw [subgraphGhostCountIndicator_def, Set.indicator_of_notMem hnot]
  · intro hnot; exact (hnot hd₀_mem).elim

/-- Restricting a finite product probability measure to a decidable subtype of coordinates is
measure-preserving. -/
theorem measurePreserving_pi_subtype {ι κ : Type*} [Fintype ι] [Fintype κ]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (p : ι → Prop) (e : κ ≃ Subtype p) :
    MeasurePreserving (fun (ω : ι → ℝ) (k : κ) ↦ ω (e k))
      (Measure.pi μ) (Measure.pi fun k : κ ↦ μ (e k)) := by
  classical
  let Φ₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) p
  let Φ₂ := MeasurableEquiv.piCongrLeft (fun _ : Subtype p ↦ ℝ) e
  have hcomp : (fun ω ↦ Φ₂.symm (Φ₁ ω).1) = fun (ω : ι → ℝ) (k : κ) ↦ ω (e k) := by
    ext ω k; simp [Φ₁, Φ₂, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd,
      MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [← hcomp]; exact (measurePreserving_piCongrLeft _ e).symm.comp
    (measurePreserving_fst.comp (measurePreserving_piEquivPiSubtypeProd _ p))

/-- Projection restricting edge costs on `Option (Fin m) × Fin n` to $(A + g, B - b_n)$. -/
def projSubgraph (m n : ℕ) (ω : Option (Fin m) × Fin n → ℝ) : Option (Fin m) × Fin (n - 1) → ℝ :=
  fun e ↦ ω (embedSubgraphGhostEdge m n e)

/-- Definitional unfolding of `projSubgraph`. -/
theorem projSubgraph_def (m n : ℕ) (ω : Option (Fin m) × Fin n → ℝ) :
    projSubgraph m n ω = fun e ↦ ω (embedSubgraphGhostEdge m n e) := by rfl

/-- When `1 ≤ n` and `0 < h`, `projSubgraph m n` is measure-preserving. -/
theorem measurePreserving_projSubgraph {m n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h) :
    MeasurePreserving (projSubgraph m n)
      (ghostCostMeasure m n h) (ghostCostMeasure m (n - 1) h) := by
  have (e : Option (Fin m) × Fin n) := isProbabilityMeasure_expMeasure (ghostEdgeRate_pos hh e)
  have hlt : ∀ j : Fin (n - 1), j.1 < n := fun j ↦ Nat.lt_of_lt_of_le j.2 (by have := hn; omega)
  let p : Option (Fin m) × Fin n → Prop := fun e ↦ e.2.1 < n - 1
  let eSub : (Option (Fin m) × Fin (n - 1)) ≃ Subtype p :=
    { toFun := fun e ↦ ⟨(e.1, ⟨e.2.1, hlt e.2⟩), e.2.2⟩
      invFun := fun ⟨⟨o, ⟨j, _⟩⟩, hj⟩ ↦ (o, ⟨j, hj⟩)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hrate : (fun e : Option (Fin m) × Fin (n - 1) ↦ expMeasure (ghostEdgeRate m n h (eSub e))) =
      fun e ↦ expMeasure (ghostEdgeRate m (n - 1) h e) := by ext ⟨_ | _, _⟩ <;> rfl
  have hcomp : (fun (ω : Option (Fin m) × Fin n → ℝ) (e : Option (Fin m) × Fin (n - 1)) ↦
      ω (eSub e)) = projSubgraph m n := by
    ext ω ⟨_, _⟩; simp [eSub, projSubgraph_def, embedSubgraphGhostEdge_apply]
  rw [ghostCostMeasure_def, ghostCostMeasure_def, ← hcomp, ← hrate]
  exact measurePreserving_pi_subtype _ p eSub

private lemma card_ghostEdgeSet_subgraphGhostKMatchingEquiv {k m n : ℕ} (hn : 1 ≤ n)
    (M : {M : Finset (Option (Fin m) × Fin (n - 1)) // IsGhostKMatching k M}) :
    (ghostEdgeSet (subgraphGhostKMatchingEquiv hn M).1).card = (ghostEdgeSet M.1).card := by
  let cost : Option (Fin m) × Fin n → ℝ := fun e ↦ if e.1.isNone then 1 else 0
  have hcost : ∀ {B : Type} (N : Finset (Option (Fin m) × B)),
      matchingCost (fun e : Option (Fin m) × B ↦ if e.1.isNone then (1 : ℝ) else 0) N =
        (ghostEdgeSet N).card := fun N ↦ by
    rw [matchingCost_def]
    have hfilter : ghostEdgeSet N = N.filter fun e ↦ e.1.isNone := by ext e; simp [mem_ghostEdgeSet]
    rw [hfilter, Finset.sum_boole]
  have h := matchingCost_subgraphGhostKMatchingEquiv hn cost M; rw [hcost] at h
  have hfn : (fun e ↦ cost (embedSubgraphGhostEdge m n e)) =
      fun e : Option (Fin m) × Fin (n - 1) ↦ if e.1.isNone then (1 : ℝ) else 0 := by
    ext ⟨_, _⟩; simp [cost, embedSubgraphGhostEdge_apply]
  rw [hfn, hcost] at h; exact Nat.cast_injective h

/-- For `1 ≤ n`, `subgraphGhostCountIndicator k m n d ω` coincides with
`ghostCountIndicator k m (n - 1) d (projSubgraph m n ω)`. -/
theorem subgraphGhostCountIndicator_eq_comp_projSubgraph {k m n d : ℕ} (hn : 1 ≤ n)
    (ω : Option (Fin m) × Fin n → ℝ) :
    subgraphGhostCountIndicator k m n d ω =
      ghostCountIndicator k m (n - 1) d (projSubgraph m n ω) := by
  let eqv := subgraphGhostKMatchingEquiv (k := k) (m := m) hn
  have heq : HasUniqueMinSubgraphGhostWithCount k m n d ω ↔
      HasUniqueMinGhostWithCount k m (n - 1) d (projSubgraph m n ω) := by
    rw [hasUniqueMinSubgraphGhostWithCount_iff_strict, hasUniqueMinGhostWithCount_iff_strict]
    constructor
    · rintro ⟨M, hM, hd, hstrict⟩; let M₀ := eqv.symm ⟨M, hM⟩
      have hM₀_eq : (eqv M₀).1 = M := congrArg Subtype.val (eqv.apply_symm_apply ⟨M, hM⟩)
      refine ⟨M₀.1, M₀.2, by rw [← hd, ← hM₀_eq, card_ghostEdgeSet_subgraphGhostKMatchingEquiv],
        fun M₀' hM₀' hne' ↦ ?_⟩
      let M' := eqv ⟨M₀', hM₀'⟩; have hne : M'.1 ≠ M := fun heqM ↦ hne' (congrArg Subtype.val
        (eqv.injective (Subtype.ext (heqM.trans hM₀_eq.symm))))
      have hlt := hstrict M'.1 M'.2 hne; rwa [← hM₀_eq, matchingCost_subgraphGhostKMatchingEquiv,
        matchingCost_subgraphGhostKMatchingEquiv] at hlt
    · rintro ⟨M₀, hM₀, hd₀, hstrict⟩; let M := eqv ⟨M₀, hM₀⟩
      refine ⟨M.1, M.2, (card_ghostEdgeSet_subgraphGhostKMatchingEquiv hn _).trans hd₀,
        fun M' hM' hne ↦ ?_⟩
      let M₀' := eqv.symm ⟨M', hM'⟩
      have hM'_eq : (eqv M₀').1 = M' := congrArg Subtype.val (eqv.apply_symm_apply ⟨M', hM'⟩)
      have hne' : M₀'.1 ≠ M₀ := fun heqM₀ ↦ hne (hM'_eq.symm.trans
        (congrArg (fun X ↦ (eqv X).1) (Subtype.ext heqM₀)))
      have hlt := hstrict M₀'.1 M₀'.2 hne'; rwa [← hM'_eq, matchingCost_subgraphGhostKMatchingEquiv,
        matchingCost_subgraphGhostKMatchingEquiv]
  rw [ghostCountIndicator_def, subgraphGhostCountIndicator_def]
  by_cases h1 : HasUniqueMinSubgraphGhostWithCount k m n d ω
  · rw [Set.indicator_of_mem (show ω ∈ _ from h1),
      Set.indicator_of_mem (show projSubgraph m n ω ∈ _ from heq.mp h1)]
  · rw [Set.indicator_of_notMem (show ω ∉ _ from h1),
      Set.indicator_of_notMem (show projSubgraph m n ω ∉ _ from mt heq.mpr h1)]

/-- Ghost generating expectation $\mathbb{E}_h[\exp(z \cdot C_{k,m,n}) \cdot I_{k,m,n}(d)]$. -/
noncomputable def ghostExpectation (k m n d : ℕ) (h : ℝ) (z : ℂ) : ℂ :=
  ∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) * (ghostCountIndicator k m n d ω : ℂ)
    ∂(ghostCostMeasure m n h)

/-- Definitional unfolding of `ghostExpectation`. -/
theorem ghostExpectation_def (k m n d : ℕ) (h : ℝ) (z : ℂ) : ghostExpectation k m n d h z =
      ∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) * (ghostCountIndicator k m n d ω : ℂ)
        ∂(ghostCostMeasure m n h) := by rfl

/-- Mixed ghost expectation $\mathbb{E}_h[\exp(z \cdot C_{k,m,n}) \cdot I_{k-1,m,n-1}(d)]$. -/
noncomputable def mixedGhostExpectation (k m n d : ℕ) (h : ℝ) (z : ℂ) : ℂ :=
  ∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
    (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ) ∂(ghostCostMeasure m n h)

/-- Definitional unfolding of `mixedGhostExpectation`. -/
theorem mixedGhostExpectation_def (k m n d : ℕ) (h : ℝ) (z : ℂ) :
    mixedGhostExpectation k m n d h z = ∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
        (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ) ∂(ghostCostMeasure m n h) := by rfl

/-- When `1 ≤ n` and `0 < h`, the boundary expectation
$\mathbb{E}_h[\exp(z \cdot C_{k-1,m,n-1}) \cdot I_{k-1,m,n-1}(d)]$ equals
`ghostExpectation (k - 1) m (n - 1) d h z`. -/
theorem integral_cexp_subgraphGhostCostRV_mul_indicator_eq {k m n d : ℕ} (hn : 1 ≤ n)
    {h : ℝ} (hh : 0 < h) (z : ℂ) :
    (∫ ω, Complex.exp (z * (subgraphGhostCostRV (k - 1) m n ω : ℂ)) *
      (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ) ∂(ghostCostMeasure m n h)) =
      ghostExpectation (k - 1) m (n - 1) d h z := by
  have hmp := measurePreserving_projSubgraph (m := m) hn hh
  have hae : AEStronglyMeasurable (fun ω' : Option (Fin m) × Fin (n - 1) → ℝ ↦
        Complex.exp (z * (ghostCostRV (k - 1) m (n - 1) ω' : ℂ)) *
          (ghostCountIndicator (k - 1) m (n - 1) d ω' : ℂ))
      (ghostCostMeasure m (n - 1) h) :=
    ((Complex.continuous_exp.measurable.comp (measurable_const.mul
          (Complex.measurable_ofReal.comp (measurable_ghostCostRV (k - 1) m (n - 1))))).mul
      (Complex.measurable_ofReal.comp
        (measurable_ghostCountIndicator (k - 1) m (n - 1) d))).aestronglyMeasurable
  rw [ghostExpectation_def, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hae)]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only; rw [subgraphGhostCountIndicator_eq_comp_projSubgraph hn ω]; congr 2
  simp only [subgraphGhostCostRV_def, minSubgraphGhostCost_def, ghostCostRV_def,
    projSubgraph_def, embedSubgraphGhostEdge_apply]

/-- Norm bound `‖exp (z * c) * ind‖ ≤ 1` when `z.re ≤ 0`, `0 ≤ c`, and `0 ≤ ind ≤ 1`. -/
theorem norm_cexp_mul_indicator_le_one {z : ℂ} (hz : z.re ≤ 0) {c : ℝ} (hc : 0 ≤ c)
    {ind : ℝ} (hi0 : 0 ≤ ind) (hi1 : ind ≤ 1) :
    ‖Complex.exp (z * (c : ℂ)) * (ind : ℂ)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hi0]
  have hre : (z * (c : ℂ)).re ≤ 0 := by
    simpa [Complex.mul_re] using mul_nonpos_of_nonpos_of_nonneg hz hc
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hre) hi0).trans (by simpa using hi1)

private lemma integrable_cexp_ghostCostRV_mul_meas_ind {k m n : ℕ} {h : ℝ} (hh : 0 < h) {z : ℂ}
    (hz : z.re ≤ 0) {ind : (Option (Fin m) × Fin n → ℝ) → ℝ} (hind_meas : Measurable ind)
    (hind_nn : ∀ ω, 0 ≤ ind ω) (hind_le : ∀ ω, ind ω ≤ 1) :
    Integrable (fun ω ↦ Complex.exp (z * (ghostCostRV k m n ω : ℂ)) * (ind ω : ℂ))
      (ghostCostMeasure m n h) := by
  have := isProbabilityMeasure_ghostCostMeasure (m := m) (n := n) hh
  have hmeas : AEStronglyMeasurable (fun ω ↦ Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
      (ind ω : ℂ)) (ghostCostMeasure m n h) :=
    ((Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_ghostCostRV k m n)))).mul
      (Complex.measurable_ofReal.comp hind_meas)).aestronglyMeasurable
  exact Integrable.of_bound hmeas 1 ((ae_nonneg_ghostCostRV k m n hh).mono fun ω hω ↦
    norm_cexp_mul_indicator_le_one hz hω (hind_nn ω) (hind_le ω))

/-- Integrability of the integrand of `ghostExpectation k m n d h z` (`0 < h`, `z.re ≤ 0`). -/
theorem integrable_ghostExpectation_integrand {k m n d : ℕ} {h : ℝ} (hh : 0 < h) {z : ℂ}
    (hz : z.re ≤ 0) :
    Integrable (fun ω ↦ Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
      (ghostCountIndicator k m n d ω : ℂ)) (ghostCostMeasure m n h) :=
  integrable_cexp_ghostCostRV_mul_meas_ind hh hz (measurable_ghostCountIndicator k m n d)
    (ghostCountIndicator_nonneg k m n d) (ghostCountIndicator_le_one k m n d)

/-- Integrability of the integrand of `mixedGhostExpectation k m n d h z` (`0 < h`, `z.re ≤ 0`). -/
theorem integrable_mixedGhostExpectation_integrand {k m n d : ℕ} {h : ℝ} (hh : 0 < h) {z : ℂ}
    (hz : z.re ≤ 0) :
    Integrable (fun ω ↦ Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
      (subgraphGhostCountIndicator (k - 1) m n d ω : ℂ)) (ghostCostMeasure m n h) :=
  integrable_cexp_ghostCostRV_mul_meas_ind hh hz
    (measurable_subgraphGhostCountIndicator (k - 1) m n d)
    (subgraphGhostCountIndicator_nonneg (k - 1) m n d)
    (subgraphGhostCountIndicator_le_one (k - 1) m n d)

/-- Action of a column permutation `σ : Equiv.Perm (Fin n)` on `Option (Fin m) × Fin n → ℝ`. -/
def permGhostCols {m n : ℕ} (σ : Equiv.Perm (Fin n)) (ω : Option (Fin m) × Fin n → ℝ) :
    Option (Fin m) × Fin n → ℝ :=
  fun e ↦ ω (e.1, σ e.2)

/-- Definitional unfolding of `permGhostCols`. -/
theorem permGhostCols_def {m n : ℕ} (σ : Equiv.Perm (Fin n)) (ω : Option (Fin m) × Fin n → ℝ) :
    permGhostCols σ ω = fun e ↦ ω (e.1, σ e.2) := by rfl

/-- Column permutations preserve `ghostCostMeasure m n h` for every `0 < h`. -/
theorem measurePreserving_permGhostCols {m n : ℕ} (σ : Equiv.Perm (Fin n)) {h : ℝ} (hh : 0 < h) :
    MeasurePreserving (permGhostCols σ) (ghostCostMeasure m n h) (ghostCostMeasure m n h) := by
  have (e : Option (Fin m) × Fin n) := isProbabilityMeasure_expMeasure (ghostEdgeRate_pos hh e)
  let eCol := (Equiv.refl (Option (Fin m))).prodCongr σ
  let Φ := MeasurableEquiv.piCongrLeft (fun _ : Option (Fin m) × Fin n ↦ ℝ) eCol.symm
  have hrate : (fun e : Option (Fin m) × Fin n ↦ expMeasure (ghostEdgeRate m n h (eCol.symm e))) =
      fun e ↦ expMeasure (ghostEdgeRate m n h e) := by ext ⟨_ | _, _⟩ <;> rfl
  have hΦ : (Φ : (Option (Fin m) × Fin n → ℝ) → (Option (Fin m) × Fin n → ℝ)) =
      permGhostCols σ := by
    ext ω ⟨_, _⟩; simp [Φ, eCol, permGhostCols_def, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [← hΦ, ghostCostMeasure_def]
  conv_lhs => rw [← hrate]
  exact measurePreserving_piCongrLeft
    (fun e : Option (Fin m) × Fin n ↦ expMeasure (ghostEdgeRate m n h e)) eCol.symm

private def mapGhostColsFinset {m n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Finset (Option (Fin m) × Fin n)) : Finset (Option (Fin m) × Fin n) :=
  M.map ((Equiv.refl (Option (Fin m))).prodCongr σ).toEmbedding

private lemma mem_mapGhostColsFinset {m n : ℕ} (σ : Equiv.Perm (Fin n))
    {M : Finset (Option (Fin m) × Fin n)} {e : Option (Fin m) × Fin n} :
    e ∈ mapGhostColsFinset σ M ↔ (e.1, σ.symm e.2) ∈ M := by
  rw [mapGhostColsFinset, Finset.mem_map_equiv]; rfl

private lemma mapGhostColsFinset_symm_self {m n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Finset (Option (Fin m) × Fin n)) :
    mapGhostColsFinset σ (mapGhostColsFinset σ.symm M) = M := by
  ext ⟨_, _⟩; simp [mem_mapGhostColsFinset]

private lemma mapGhostColsFinset_self_symm {m n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Finset (Option (Fin m) × Fin n)) :
    mapGhostColsFinset σ.symm (mapGhostColsFinset σ M) = M := by
  ext ⟨_, _⟩; simp [mem_mapGhostColsFinset]

private lemma isGhostKMatching_mapGhostColsFinset {k m n : ℕ} (σ : Equiv.Perm (Fin n))
    {M : Finset (Option (Fin m) × Fin n)} (hM : IsGhostKMatching k M) :
    IsGhostKMatching k (mapGhostColsFinset σ M) := by
  rcases (isGhostKMatching_def k M).mp hM with ⟨hc, h2, ha⟩
  refine (isGhostKMatching_def k _).mpr ⟨by simp [mapGhostColsFinset, hc],
    fun e₁ he₁ e₂ he₂ hs2 ↦ ?_, fun e₁ he₁ e₂ he₂ a ha₁ ha₂ ↦ ?_⟩
  · rcases Finset.mem_map.mp he₁ with ⟨_, hx₁, rfl⟩
    rcases Finset.mem_map.mp he₂ with ⟨_, hx₂, rfl⟩; rw [h2 _ hx₁ _ hx₂ (σ.injective hs2)]
  · rcases Finset.mem_map.mp he₁ with ⟨_, hx₁, rfl⟩
    rcases Finset.mem_map.mp he₂ with ⟨_, hx₂, rfl⟩; rw [ha _ hx₁ _ hx₂ a ha₁ ha₂]

private lemma card_ghostEdgeSet_mapGhostColsFinset {m n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Finset (Option (Fin m) × Fin n)) :
    (ghostEdgeSet (mapGhostColsFinset σ M)).card = (ghostEdgeSet M).card := by
  have hfilter : ∀ N : Finset (Option (Fin m) × Fin n),
      ghostEdgeSet N = N.filter fun e ↦ e.1.isNone := fun N ↦ by ext e; simp [mem_ghostEdgeSet]
  rw [hfilter, hfilter, mapGhostColsFinset, Finset.filter_map, Finset.card_map]; rfl

private lemma matchingCost_permGhostCols_map {m n : ℕ} (σ : Equiv.Perm (Fin n))
    (ω : Option (Fin m) × Fin n → ℝ) (M : Finset (Option (Fin m) × Fin n)) :
    matchingCost (permGhostCols σ ω) M = matchingCost ω (mapGhostColsFinset σ M) := by
  rw [matchingCost_def, matchingCost_def, mapGhostColsFinset, Finset.sum_map]; rfl

private lemma strictMin_permGhostCols_iff {k m n : ℕ} (σ : Equiv.Perm (Fin n))
    (ω : Option (Fin m) × Fin n → ℝ) (M : Finset (Option (Fin m) × Fin n)) :
    (∀ M', IsGhostKMatching k M' → M' ≠ M →
      matchingCost (permGhostCols σ ω) M < matchingCost (permGhostCols σ ω) M') ↔
    (∀ M', IsGhostKMatching k M' → M' ≠ mapGhostColsFinset σ M →
      matchingCost ω (mapGhostColsFinset σ M) < matchingCost ω M') := by
  constructor
  · intro hs M' hM' hne'; have hmap := mapGhostColsFinset_symm_self σ M'
    have hlt := hs (mapGhostColsFinset σ.symm M') (isGhostKMatching_mapGhostColsFinset σ.symm hM')
      fun h ↦ hne' (hmap.symm.trans (congrArg (mapGhostColsFinset σ) h))
    rwa [matchingCost_permGhostCols_map, matchingCost_permGhostCols_map, hmap] at hlt
  · intro hs M' hM' hne'; rw [matchingCost_permGhostCols_map, matchingCost_permGhostCols_map]
    refine hs (mapGhostColsFinset σ M') (isGhostKMatching_mapGhostColsFinset σ hM') fun h ↦ hne' ?_
    have h1 := congrArg (mapGhostColsFinset σ.symm) h
    rwa [mapGhostColsFinset_self_symm, mapGhostColsFinset_self_symm] at h1

/-- Column-permutation invariance of `ghostCostRV`. -/
theorem ghostCostRV_permGhostCols {k m n : ℕ} (σ : Equiv.Perm (Fin n))
    (ω : Option (Fin m) × Fin n → ℝ) :
    ghostCostRV k m n (permGhostCols σ ω) = ghostCostRV k m n ω := by
  by_cases hk : k ≤ n
  · apply le_antisymm
    · obtain ⟨M, hM, hmin⟩ := exists_isGhostKMatching_matchingCost_eq (m := m) hk ω
      calc ghostCostRV k m n (permGhostCols σ ω)
          ≤ matchingCost (permGhostCols σ ω) (mapGhostColsFinset σ.symm M) :=
            minGhostMatchingCost_le_of_isGhostKMatching
              (isGhostKMatching_mapGhostColsFinset σ.symm hM)
        _ = matchingCost ω M := by rw [matchingCost_permGhostCols_map, mapGhostColsFinset_symm_self]
        _ = ghostCostRV k m n ω := hmin
    · obtain ⟨M, hM, hmin⟩ :=
        exists_isGhostKMatching_matchingCost_eq (m := m) hk (permGhostCols σ ω)
      calc ghostCostRV k m n ω
          ≤ matchingCost ω (mapGhostColsFinset σ M) :=
            minGhostMatchingCost_le_of_isGhostKMatching (isGhostKMatching_mapGhostColsFinset σ hM)
        _ = matchingCost (permGhostCols σ ω) M := (matchingCost_permGhostCols_map σ ω M).symm
        _ = ghostCostRV k m n (permGhostCols σ ω) := hmin
  · rw [ghostCostRV_def, ghostCostRV_def, minGhostMatchingCost_def, minGhostMatchingCost_def,
      dite_eq_right_iff.mpr fun h ↦ (hk h).elim, dite_eq_right_iff.mpr fun h ↦ (hk h).elim]

/-- Column-permutation invariance of `ghostCountIndicator`. -/
theorem ghostCountIndicator_permGhostCols {k m n d : ℕ} (σ : Equiv.Perm (Fin n))
    (ω : Option (Fin m) × Fin n → ℝ) :
    ghostCountIndicator k m n d (permGhostCols σ ω) = ghostCountIndicator k m n d ω := by
  have heq : HasUniqueMinGhostWithCount k m n d (permGhostCols σ ω) ↔
      HasUniqueMinGhostWithCount k m n d ω := by
    rw [hasUniqueMinGhostWithCount_iff_strict, hasUniqueMinGhostWithCount_iff_strict]; constructor
    · rintro ⟨M, hM, hd, hstrict⟩
      exact ⟨mapGhostColsFinset σ M, isGhostKMatching_mapGhostColsFinset σ hM,
        (card_ghostEdgeSet_mapGhostColsFinset σ M).trans hd,
        (strictMin_permGhostCols_iff σ ω M).mp hstrict⟩
    · rintro ⟨M, hM, hd, hstrict⟩
      refine ⟨mapGhostColsFinset σ.symm M, isGhostKMatching_mapGhostColsFinset σ.symm hM,
        (card_ghostEdgeSet_mapGhostColsFinset σ.symm M).trans hd,
        (strictMin_permGhostCols_iff σ ω _).mpr ?_⟩
      rwa [mapGhostColsFinset_symm_self]
  rw [ghostCountIndicator_def, ghostCountIndicator_def]
  by_cases h1 : HasUniqueMinGhostWithCount k m n d ω
  · rw [Set.indicator_of_mem (show permGhostCols σ ω ∈ _ from heq.mpr h1),
      Set.indicator_of_mem (show ω ∈ _ from h1)]
  · rw [Set.indicator_of_notMem (show permGhostCols σ ω ∉ _ from mt heq.mp h1),
      Set.indicator_of_notMem (show ω ∉ _ from h1)]

/-- Indicator that `ω` admits a unique minimum-cost ghost $k$-matching with `d` ghost edges
containing `(none, b₀)`. -/
noncomputable def ghostEdgeMemIndicator (k m n d : ℕ) (b₀ : Fin n)
    (ω : Option (Fin m) × Fin n → ℝ) : ℝ :=
  Set.indicator {ω | ∃ M : Finset (Option (Fin m) × Fin n),
      IsGhostKMatching k M ∧ (ghostEdgeSet M).card = d ∧ (none, b₀) ∈ M ∧
        ∀ M' : Finset (Option (Fin m) × Fin n),
          IsGhostKMatching k M' → M' ≠ M → matchingCost ω M < matchingCost ω M'}
    (fun _ ↦ (1 : ℝ)) ω

/-- Pointwise sum identity: summing `ghostEdgeMemIndicator k m n d b ω` over `b : Fin n`
yields `d * ghostCountIndicator k m n d ω`. -/
theorem sum_ghostEdgeMemIndicator_eq_mul (k m n d : ℕ) (ω : Option (Fin m) × Fin n → ℝ) :
    ∑ b : Fin n, ghostEdgeMemIndicator k m n d b ω = (d : ℝ) * ghostCountIndicator k m n d ω := by
  by_cases hu : HasUniqueMinGhostWithCount k m n d ω
  · obtain ⟨M, hM, hd, hstrict⟩ := hasUniqueMinGhostWithCount_iff_strict.mp hu
    have huniqM : ∀ M₀, IsGhostKMatching k M₀ →
        (∀ M', IsGhostKMatching k M' → M' ≠ M₀ → matchingCost ω M₀ < matchingCost ω M') →
        M₀ = M := fun M₀ hM₀ hs₀ ↦ by
      by_contra hne; linarith [hstrict M₀ hM₀ hne, hs₀ M hM (Ne.symm hne)]
    have hterm : ∀ b : Fin n,
        ghostEdgeMemIndicator k m n d b ω = if b ∈ ghostMatchedB M then (1 : ℝ) else 0 := by
      intro b
      simp only [ghostEdgeMemIndicator, Set.indicator_apply, Set.mem_ofPred_eq, mem_ghostMatchedB]
      split_ifs with h1 h2 h2
      · rfl
      · rcases h1 with ⟨M₀, hM₀, _, hb₀, hs₀⟩; exact (h2 ((huniqM M₀ hM₀ hs₀) ▸ hb₀)).elim
      · exact (h1 ⟨M, hM, hd, h2, hstrict⟩).elim
      · rfl
    simp_rw [hterm]
    rw [Finset.sum_boole, ghostCountIndicator_def, Set.indicator_of_mem (show ω ∈ _ from hu),
      mul_one, Nat.cast_inj, Finset.filter_mem_eq_inter, Finset.univ_inter, card_ghostMatchedB, hd]
  · have hterm : ∀ b : Fin n, ghostEdgeMemIndicator k m n d b ω = 0 := by
      intro b; refine Set.indicator_of_notMem ?_ _; rintro ⟨M, hM, hd, _, hstrict⟩
      exact hu (hasUniqueMinGhostWithCount_iff_strict.mpr ⟨M, hM, hd, hstrict⟩)
    rw [ghostCountIndicator_def, Set.indicator_of_notMem (show ω ∉ _ from hu), mul_zero]
    simp [hterm]

/-- Symmetry identity from `\label{L:integration}` (`Moments1.tex`, lines 5850–5855). -/
theorem nsmul_integral_cexp_mul_ghostEdgeMemIndicator_eq {k m n d : ℕ} (b₀ : Fin n)
    {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re ≤ 0) :
    (n : ℂ) * (∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
      (ghostEdgeMemIndicator k m n d b₀ ω : ℂ) ∂(ghostCostMeasure m n h)) =
      (d : ℂ) * ghostExpectation k m n d h z := by
  have := isProbabilityMeasure_ghostCostMeasure (m := m) (n := n) hh
  have hint_b : ∀ b : Fin n, Integrable (fun ω ↦ Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
        (ghostEdgeMemIndicator k m n d b ω : ℂ)) (ghostCostMeasure m n h) := by
    intro b
    have hmeas_ind : Measurable (ghostEdgeMemIndicator k m n d b) := by
      let S := (ghostKMatchings m n k).filter fun M ↦ (ghostEdgeSet M).card = d ∧ (none, b) ∈ M
      have hset : {ω | ∃ M : Finset (Option (Fin m) × Fin n),
          IsGhostKMatching k M ∧ (ghostEdgeSet M).card = d ∧ (none, b) ∈ M ∧
            ∀ M', IsGhostKMatching k M' → M' ≠ M → matchingCost ω M < matchingCost ω M'} =
          {ω : Option (Fin m) × Fin n → ℝ | ∃ M ∈ S, ∀ M' ∈ ghostKMatchings m n k,
            M' ≠ M → matchingCost ω M < matchingCost ω M'} := by
        ext ω; simp only [Set.mem_ofPred_eq, S, Finset.mem_filter, mem_ghostKMatchings, and_assoc]
      unfold ghostEdgeMemIndicator; rw [hset]
      exact measurable_const.indicator (measurableSet_strictMinIn _ _)
    exact integrable_cexp_ghostCostRV_mul_meas_ind hh hz hmeas_ind
      (fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
      (fun ω ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) ω)
  have hcol : ∀ b : Fin n, (∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
        (ghostEdgeMemIndicator k m n d b ω : ℂ) ∂(ghostCostMeasure m n h)) =
      (∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
        (ghostEdgeMemIndicator k m n d b₀ ω : ℂ) ∂(ghostCostMeasure m n h)) := by
    intro b; let σ := Equiv.swap b₀ b; have hmp := measurePreserving_permGhostCols (m := m) σ hh
    have hae_b : AEStronglyMeasurable (fun ω ↦ Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
          (ghostEdgeMemIndicator k m n d b ω : ℂ))
        (Measure.map (permGhostCols σ) (ghostCostMeasure m n h)) := by
      rw [hmp.map_eq]; exact (hint_b b).aestronglyMeasurable
    calc (∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
          (ghostEdgeMemIndicator k m n d b ω : ℂ) ∂(ghostCostMeasure m n h))
        = ∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) * (ghostEdgeMemIndicator k m n d b ω : ℂ)
            ∂Measure.map (permGhostCols σ) (ghostCostMeasure m n h) := by
            conv_lhs => rw [← hmp.map_eq]
      _ = ∫ ω, Complex.exp (z * (ghostCostRV k m n (permGhostCols σ ω) : ℂ)) *
            (ghostEdgeMemIndicator k m n d b (permGhostCols σ ω) : ℂ)
            ∂(ghostCostMeasure m n h) := integral_map hmp.measurable.aemeasurable hae_b
      _ = ∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
            (ghostEdgeMemIndicator k m n d b₀ ω : ℂ) ∂(ghostCostMeasure m n h) := by
            refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
            dsimp only; rw [ghostCostRV_permGhostCols σ ω]; congr 2
            have hmem_iff : (∃ M : Finset (Option (Fin m) × Fin n),
                IsGhostKMatching k M ∧ (ghostEdgeSet M).card = d ∧ (none, b) ∈ M ∧
                  ∀ M', IsGhostKMatching k M' → M' ≠ M →
                    matchingCost (permGhostCols σ ω) M < matchingCost (permGhostCols σ ω) M') ↔
                (∃ M : Finset (Option (Fin m) × Fin n),
                  IsGhostKMatching k M ∧ (ghostEdgeSet M).card = d ∧ (none, b₀) ∈ M ∧
                    ∀ M', IsGhostKMatching k M' → M' ≠ M →
                      matchingCost ω M < matchingCost ω M') := by
              constructor
              · rintro ⟨M, hM, hd, hb, hstrict⟩
                refine ⟨mapGhostColsFinset σ M, isGhostKMatching_mapGhostColsFinset σ hM,
                  (card_ghostEdgeSet_mapGhostColsFinset σ M).trans hd, ?_,
                  (strictMin_permGhostCols_iff σ ω M).mp hstrict⟩
                simpa [mem_mapGhostColsFinset, σ] using hb
              · rintro ⟨M, hM, hd, hb₀, hstrict⟩
                refine ⟨mapGhostColsFinset σ.symm M, isGhostKMatching_mapGhostColsFinset σ.symm hM,
                  (card_ghostEdgeSet_mapGhostColsFinset σ.symm M).trans hd, ?_,
                  (strictMin_permGhostCols_iff σ ω _).mpr ?_⟩
                · simpa [mem_mapGhostColsFinset, σ] using hb₀
                · rwa [mapGhostColsFinset_symm_self]
            simp only [ghostEdgeMemIndicator, Set.indicator_apply, Set.mem_ofPred_eq, hmem_iff]
  calc (n : ℂ) * (∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
        (ghostEdgeMemIndicator k m n d b₀ ω : ℂ) ∂(ghostCostMeasure m n h))
      = ∑ _b : Fin n, ∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
          (ghostEdgeMemIndicator k m n d b₀ ω : ℂ) ∂(ghostCostMeasure m n h) := by simp
    _ = ∑ b : Fin n, ∫ ω, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
          (ghostEdgeMemIndicator k m n d b ω : ℂ) ∂(ghostCostMeasure m n h) :=
          Finset.sum_congr rfl fun b _ ↦ (hcol b).symm
    _ = ∫ ω, ∑ b : Fin n, Complex.exp (z * (ghostCostRV k m n ω : ℂ)) *
          (ghostEdgeMemIndicator k m n d b ω : ℂ) ∂(ghostCostMeasure m n h) :=
          (integral_finsetSum Finset.univ fun b _ ↦ hint_b b).symm
    _ = (d : ℂ) * ghostExpectation k m n d h z := by
          rw [ghostExpectation_def, ← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          dsimp only; rw [← Finset.mul_sum, ← Complex.ofReal_sum, sum_ghostEdgeMemIndicator_eq_mul,
            Complex.ofReal_mul, Complex.ofReal_natCast]; ring


end GhostIndicatorsAndLimits

end Papers.arxiv_2602_07563
