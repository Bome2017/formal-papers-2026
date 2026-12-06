module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mohan, "On feasibility problems
   with spectral constraints", arXiv:2607.09254, https://arxiv.org/abs/2607.09254. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Alternating Projections for Feasibility with Spectral Constraints

This module formalizes the alternating projection algorithm, near-feasibility residual bounds,
achievable upper-bound property on plateau values, and repaired monotone gap theory from
Shravan Mohan, *"On feasibility problems with spectral constraints"* (`arXiv:2607.09254`), under
standard Lean axioms:

1. **Nearest-point projectors and Hilbert metric projections**: `IsNearestPointProj` on
   pseudo-metric spaces (`_def`, `_iff`, `.mem`, `.dist_le`, `.eq_self`) and the bridge
   `isNearestPointProj_hilbertProjection` connecting `GameTheory.hilbertProjection` on nonempty
   complete (in particular closed) convex subsets of real inner product spaces.
2. **Alternating projection iteration and finite-horizon early-stopping loop**: structural and
   spectral iterates `apA` and `apX`, distance gap `apGap`, early-stopping predicates
   `earlyStopCond` and `simplexEarlyStopCond`, and the finite-horizon loop `apAlgorithm` with
   invariant membership, early-stopping specification, and intersection fixed-point properties.
3. **Repaired Monotone Gap proposition and boundary counterexample**: proof of the two-step gap
   chain `dist (A_{k+1}) (X_{k+1}) ≤ dist (A_{k+1}) (X_k) ≤ dist (A_k) (X_k)` and gap antitonicity
   for all `k ≥ 1` (`monotone_gap_succ`, `monotone_gap_of_ge_one`, `apGap_antitone_on_pos`) even
   when `C` is non-convex, and for all `k ≥ 0` when `A₀ ∈ K` (`monotone_gap_of_mem`,
   `apGap_antitone_of_mem`), specialized to Hilbert and Frobenius matrix projections, together with
   the explicit `1 × 1` matrix counterexample `prop_gap_k0_counterexample` at `k = 0` when
   `A₀ ∉ K`.
4. **Near-feasibility bounds, achievable plateau upper bounds, and `2 × 2` witness**: residual
   distance bounds `ap_near_feasible_bounds`, achievable objective upper bounds
   `observation_O3_achievable_upper_bound` and `observation_O3_plateau_limit_upper_bound`, and the
   nontrivial `2 × 2` matrix witness `ap_nontrivial_fin_two_witness` exhibiting strict gap growth at
   `k = 0 → 1` followed by strict geometric decay for all `k ≥ 1` and convergence to `K ∩ C`.

## Source correspondence

Anchored to `paper.tex`:

- Section 4 and equation (11): `IsNearestPointProj`,
  `isNearestPointProj_hilbertProjection`, `apA`, `apX`, `apGap`.
- Equation (12) and Algorithm 1: `earlyStopCond`, `simplexEarlyStopCond`, `apAlgorithm`,
  `apAlgorithm_zero`, `apAlgorithm_mem_of_pos`, `apAlgorithm_mem_of_mem`,
  `apAlgorithm_earlyStop_spec`, `apAlgorithm_eq_of_mem_inter`.
- Proposition 5 (repaired): `monotone_gap_succ`, `monotone_gap_of_ge_one`,
  `apGap_antitone_on_pos`, `monotone_gap_of_mem`, `apGap_antitone_of_mem`,
  `hilbert_ap_monotone_gap_of_ge_one`, `hilbert_ap_monotone_gap_of_mem`,
  `frobenius_ap_monotone_gap_of_ge_one`, `frobenius_ap_monotone_gap_of_mem`,
  `prop_gap_k0_counterexample`.
- Section 7 and near-feasibility discussion in Section 4:
  `ap_near_feasible_bounds`, `apA_mem_inter_of_apGap_eq_zero`,
  `observation_O3_achievable_upper_bound`, `observation_O3_achievable_upper_bound_of_mem`,
  `observation_O3_plateau_limit_upper_bound`, `ap_nontrivial_fin_two_witness`.

## Formalization notes

In `paper.tex` (Section 4, Proposition 5), the Monotone Gap proposition
asserts that for any closed convex sets `\mathcal{K}, \mathcal{C}` and any starting point `A_0`,
`\|A_{k+1} - X_{k+1}\| \le \|A_{k+1} - X_k\| \le \|A_k - X_k\|` for all `k \ge 0`. Its proof
applies the nearest-point property of `\mathcal{P}_{\mathcal{K}}` to
`A_{k+1} = \mathcal{P}_{\mathcal{K}}(X_k)` using `A_k \in \mathcal{K}` as a competitor, noting
earlier that `A_k \in \mathcal{K}` for every `k \ge 1`. At `k = 0`, however, `A_0` need not belong
to `\mathcal{K}`; when `A_0 \notin \mathcal{K}`, both `\|A_1 - X_0\| \le \|A_0 - X_0\|` and
`\|A_1 - X_1\| \le \|A_0 - X_0\|` can fail strictly (`prop_gap_k0_counterexample`). Requiring
`k \ge 1` (or `A_0 \in \mathcal{K}`) repairs the claim.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2607_09254

section NearestPointProjector

/-- A map `P : E → E` is a nearest-point projector onto a subset `S : Set E` of a pseudo-metric
space if `P z ∈ S` for every `z : E` and `dist z (P z) ≤ dist z y` for every `z : E` and
`y ∈ S`. -/
@[nolint defsWithUnderscore]
def IsNearestPointProj {E : Type*} [PseudoMetricSpace E] (S : Set E) (P : E → E) : Prop :=
  (∀ z, P z ∈ S) ∧ (∀ z, ∀ y ∈ S, dist z (P z) ≤ dist z y)

/-- Definitional equality for `IsNearestPointProj`. -/
lemma isNearestPointProj_def {E : Type*} [PseudoMetricSpace E] (S : Set E) (P : E → E) :
    IsNearestPointProj S P =
      ((∀ z, P z ∈ S) ∧ (∀ z, ∀ y ∈ S, dist z (P z) ≤ dist z y)) := by
  rfl

/-- Logical equivalence unfolding `IsNearestPointProj`. -/
@[simp, grind =]
lemma isNearestPointProj_iff {E : Type*} [PseudoMetricSpace E] {S : Set E} {P : E → E} :
    IsNearestPointProj S P ↔
      (∀ z, P z ∈ S) ∧ (∀ z, ∀ y ∈ S, dist z (P z) ≤ dist z y) :=
  Iff.rfl

/-- A nearest-point projector `P` onto `S` maps every point into `S`. -/
lemma IsNearestPointProj.mem {E : Type*} [PseudoMetricSpace E] {S : Set E} {P : E → E}
    (hP : IsNearestPointProj S P) (z : E) : P z ∈ S :=
  hP.1 z

/-- A nearest-point projector `P` onto `S` minimizes distance from `z` among all `y ∈ S`. -/
lemma IsNearestPointProj.dist_le {E : Type*} [PseudoMetricSpace E] {S : Set E} {P : E → E}
    (hP : IsNearestPointProj S P) (z : E) {y : E} (hy : y ∈ S) : dist z (P z) ≤ dist z y :=
  hP.2 z y hy

/-- In a metric space, any nearest-point projector onto `S` fixes every point of `S`. -/
lemma IsNearestPointProj.eq_self {E : Type*} [MetricSpace E] {S : Set E} {P : E → E}
    (hP : IsNearestPointProj S P) {z : E} (hz : z ∈ S) : P z = z :=
  (dist_eq_zero.mp (le_antisymm (by simpa using hP.dist_le z hz) dist_nonneg)).symm

/-- The Hilbert metric projection onto any nonempty complete convex subset `K` of a real inner
product space is a nearest-point projector onto `K`. -/
theorem isNearestPointProj_hilbertProjection {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : Set E) (hne : K.Nonempty) (hcomp : IsComplete K)
    (hconv : Convex ℝ K) :
    IsNearestPointProj K (GameTheory.hilbertProjection K hne hcomp hconv) := by
  refine ⟨GameTheory.hilbertProjection_mem K hne hcomp hconv, fun z y hy ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, GameTheory.norm_sub_hilbertProjection_eq_iInf]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun (w : ↥K) ↦ norm_nonneg (z - w.1)⟩ ⟨y, hy⟩

/-- The Hilbert metric projection onto any nonempty closed convex subset `K` of a complete real
inner product space is a nearest-point projector onto `K`. -/
theorem isNearestPointProj_hilbertProjection_of_isClosed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : Set E) (hne : K.Nonempty)
    (hclosed : IsClosed K) (hconv : Convex ℝ K) :
    IsNearestPointProj K (GameTheory.hilbertProjection K hne hclosed.isComplete hconv) :=
  isNearestPointProj_hilbertProjection K hne hclosed.isComplete hconv

/-- The `AddCommMonoid` instance on a normed additive commutative group `E`. -/
@[expose, reducible, nolint defsWithUnderscore]
def ipsAddCommMonoid (E : Type*) [NormedAddCommGroup E] : AddCommMonoid E :=
  inferInstance

/-- The `SMul ℝ` instance on a real inner product space `E`. -/
@[expose, reducible, nolint defsWithUnderscore]
def ipsSMul (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : SMul ℝ E :=
  inferInstance

private lemma convex_of_ips_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (add₀ : AddCommMonoid E) (smul₀ : SMul ℝ E)
    (hadd : ∀ x y : E,
      @HAdd.hAdd E E E (@instHAdd E (ipsAddCommMonoid E).toAdd) x y =
        @HAdd.hAdd E E E (@instHAdd E add₀.toAdd) x y)
    (hsmul : ∀ (c : ℝ) (x : E),
      @HSMul.hSMul ℝ E E (@instHSMul ℝ E (ipsSMul E)) c x =
        @HSMul.hSMul ℝ E E (@instHSMul ℝ E smul₀) c x)
    {K : Set E} (hK : @Convex ℝ E _ _ add₀ smul₀ K) :
    @Convex ℝ E _ _ (ipsAddCommMonoid E) (ipsSMul E) K := by
  intro x hx y hy a b ha hb hab
  have hmem := hK hx hy ha hb hab
  rw [← hsmul a x, ← hsmul b y, ← hadd] at hmem
  exact hmem

/-- Converts convexity of a matrix set `K : Set (Matrix (Fin m) (Fin n) ℝ)` under standard
entrywise matrix operations into convexity under the Frobenius inner product space structure. -/
lemma frobeniusConvex {m n : ℕ} {K : Set (Matrix (Fin m) (Fin n) ℝ)} (hK : Convex ℝ K) :
    @Convex ℝ (Matrix (Fin m) (Fin n) ℝ) _ _
      (@ipsAddCommMonoid (Matrix (Fin m) (Fin n) ℝ) Matrix.frobeniusNormedAddCommGroup)
      (@ipsSMul (Matrix (Fin m) (Fin n) ℝ) Matrix.frobeniusNormedAddCommGroup
        Matrix.frobeniusInnerProductSpace) K := by
  refine @convex_of_ips_eq (Matrix (Fin m) (Fin n) ℝ) Matrix.frobeniusNormedAddCommGroup
    Matrix.frobeniusInnerProductSpace Matrix.addCommMonoid Matrix.smul ?_ ?_ K hK
  · intro A B
    ext i j
    let Eij : Matrix (Fin m) (Fin n) ℝ :=
      Matrix.of fun r c ↦ if r = i then (if c = j then (1 : ℝ) else 0) else 0
    have hinner : ∀ M : Matrix (Fin m) (Fin n) ℝ,
        @inner ℝ (Matrix (Fin m) (Fin n) ℝ) Matrix.frobeniusInnerProductSpace.toInner M Eij =
          M i j := by
      intro M
      rw [Matrix.frobenius_real_inner_eq_sum_mul]
      simp [Eij]
    have hadd_inner := @inner_add_left ℝ (Matrix (Fin m) (Fin n) ℝ) _
      Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup
      Matrix.frobeniusInnerProductSpace A B Eij
    rw [hinner, hinner, hinner] at hadd_inner
  · intro c A
    ext i j
    let Eij : Matrix (Fin m) (Fin n) ℝ :=
      Matrix.of fun r c ↦ if r = i then (if c = j then (1 : ℝ) else 0) else 0
    have hinner : ∀ M : Matrix (Fin m) (Fin n) ℝ,
        @inner ℝ (Matrix (Fin m) (Fin n) ℝ) Matrix.frobeniusInnerProductSpace.toInner M Eij =
          M i j := by
      intro M
      rw [Matrix.frobenius_real_inner_eq_sum_mul]
      simp [Eij]
    have hsmul_inner := @real_inner_smul_left (Matrix (Fin m) (Fin n) ℝ)
      Matrix.frobeniusNormedAddCommGroup.toSeminormedAddCommGroup
      Matrix.frobeniusInnerProductSpace A Eij c
    rw [hinner, hinner] at hsmul_inner
    exact hsmul_inner

private lemma frobenius_sub_eq {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.frobeniusNormedAddCommGroup.toSub.sub A B = A - B := by
  ext i j
  let Eij : Matrix (Fin m) (Fin n) ℝ :=
    fun r c ↦ if r = i then (if c = j then (1 : ℝ) else 0) else 0
  have hinner : ∀ M : Matrix (Fin m) (Fin n) ℝ, inner ℝ M Eij = M i j := by
    intro M
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    simp [Eij]
  have h1 : inner ℝ (Matrix.frobeniusNormedAddCommGroup.toSub.sub A B) Eij =
      inner ℝ A Eij - inner ℝ B Eij := inner_sub_left A B Eij
  rw [hinner, hinner, hinner] at h1
  exact h1

end NearestPointProjector

section AlternatingProjectionSequence

/-- Structural iterate `A_k` of the alternating projection iteration starting at `A₀`, defined by
`A_0 = A₀` and `A_{k+1} = \mathcal{P}_{\mathcal{K}}(\mathcal{P}_{\mathcal{C}}(A_k))`. -/
@[nolint defsWithUnderscore]
def apA {E : Type*} (projK projC : E → E) (A₀ : E) : ℕ → E
  | 0 => A₀
  | k + 1 => projK (projC (apA projK projC A₀ k))

/-- Spectral iterate `X_k = \mathcal{P}_{\mathcal{C}}(A_k)` of the alternating projection
iteration starting at `A₀`. -/
@[nolint defsWithUnderscore]
def apX {E : Type*} (projK projC : E → E) (A₀ : E) (k : ℕ) : E :=
  projC (apA projK projC A₀ k)

/-- Initial condition `A_0 = A₀` for `apA`. -/
@[simp, grind =]
lemma apA_zero {E : Type*} (projK projC : E → E) (A₀ : E) :
    apA projK projC A₀ 0 = A₀ := by
  rfl

/-- Step recurrence `A_{k+1} = \mathcal{P}_{\mathcal{K}}(X_k)` relating `apA` and `apX`. -/
lemma apA_succ {E : Type*} (projK projC : E → E) (A₀ : E) (k : ℕ) :
    apA projK projC A₀ (k + 1) = projK (apX projK projC A₀ k) := by
  rfl

/-- Definitional relation `X_k = \mathcal{P}_{\mathcal{C}}(A_k)` for `apX`. -/
@[simp, grind =]
lemma apX_def {E : Type*} (projK projC : E → E) (A₀ : E) (k : ℕ) :
    apX projK projC A₀ k = projC (apA projK projC A₀ k) := by
  rfl

/-- Every positive-index structural iterate `A_k` (`1 ≤ k`) belongs to `K` whenever `projK` maps
into `K`. -/
lemma apA_mem_of_pos {E : Type*} {K : Set E} {projK : E → E}
    (hK : ∀ z, projK z ∈ K) (projC : E → E) (A₀ : E) {k : ℕ} (hk : 1 ≤ k) :
    apA projK projC A₀ k ∈ K := by
  rcases k with _ | m
  · omega
  · exact hK _

/-- If `A₀ ∈ K` and `projK` maps into `K`, then `A_k ∈ K` for every `k : ℕ`. -/
lemma apA_mem_of_mem {E : Type*} {K : Set E} {projK : E → E}
    (hK : ∀ z, projK z ∈ K) (projC : E → E) {A₀ : E} (hA₀ : A₀ ∈ K) (k : ℕ) :
    apA projK projC A₀ k ∈ K := by
  cases k with
  | zero => exact hA₀
  | succ m => exact hK _

/-- Every spectral iterate `X_k` belongs to `C` whenever `projC` maps into `C`. -/
lemma apX_mem {E : Type*} {C : Set E} (projK : E → E) {projC : E → E}
    (hC : ∀ z, projC z ∈ C) (A₀ : E) (k : ℕ) :
    apX projK projC A₀ k ∈ C :=
  hC _

/-- Distance gap `dist (A_k) (X_k)` between the `k`-th structural and spectral iterates. -/
@[nolint defsWithUnderscore]
def apGap {E : Type*} [PseudoMetricSpace E] (projK projC : E → E) (A₀ : E) (k : ℕ) : ℝ :=
  dist (apA projK projC A₀ k) (apX projK projC A₀ k)

/-- Definitional unfolding of `apGap`. -/
lemma apGap_def {E : Type*} [PseudoMetricSpace E] (projK projC : E → E) (A₀ : E) (k : ℕ) :
    apGap projK projC A₀ k = dist (apA projK projC A₀ k) (apX projK projC A₀ k) := by
  rfl

/-- The alternating projection gap `apGap` is always nonnegative. -/
lemma apGap_nonneg {E : Type*} [PseudoMetricSpace E] (projK projC : E → E) (A₀ : E) (k : ℕ) :
    0 ≤ apGap projK projC A₀ k :=
  dist_nonneg

/-- In a seminormed additive commutative group, `apGap` equals `‖A_k - X_k‖`. -/
lemma apGap_eq_norm_sub {E : Type*} [SeminormedAddCommGroup E] (projK projC : E → E) (A₀ : E)
    (k : ℕ) :
    apGap projK projC A₀ k = ‖apA projK projC A₀ k - apX projK projC A₀ k‖ :=
  dist_eq_norm _ _

/-- Inequality early-stopping criterion `metric A ≤ target * (1 + tol)`. -/
@[nolint defsWithUnderscore]
def earlyStopCond {E : Type*} (metric : E → ℝ) (target tol : ℝ) (A : E) : Prop :=
  metric A ≤ target * (1 + tol)

/-- Definitional equality for `earlyStopCond`. -/
lemma earlyStopCond_def {E : Type*} (metric : E → ℝ) (target tol : ℝ) (A : E) :
    earlyStopCond metric target tol A = (metric A ≤ target * (1 + tol)) := by
  rfl

/-- Logical equivalence unfolding `earlyStopCond`. -/
@[simp, grind =]
lemma earlyStopCond_iff {E : Type*} {metric : E → ℝ} {target tol : ℝ} {A : E} :
    earlyStopCond metric target tol A ↔ metric A ≤ target * (1 + tol) :=
  Iff.rfl

@[nolint defsWithUnderscore]
noncomputable instance instDecidableEarlyStopCond {E : Type*} (metric : E → ℝ)
    (target tol : ℝ) (A : E) : Decidable (earlyStopCond metric target tol A) :=
  inferInstanceAs (Decidable (metric A ≤ target * (1 + tol)))

/-- Equality early-stopping criterion `|metric A - z| ≤ tol * z` for spectral simplex sweeps. -/
@[nolint defsWithUnderscore]
def simplexEarlyStopCond {E : Type*} (metric : E → ℝ) (z tol : ℝ) (A : E) : Prop :=
  |metric A - z| ≤ tol * z

/-- Definitional equality for `simplexEarlyStopCond`. -/
lemma simplexEarlyStopCond_def {E : Type*} (metric : E → ℝ) (z tol : ℝ) (A : E) :
    simplexEarlyStopCond metric z tol A = (|metric A - z| ≤ tol * z) := by
  rfl

/-- Logical equivalence unfolding `simplexEarlyStopCond`. -/
@[simp, grind =]
lemma simplexEarlyStopCond_iff {E : Type*} {metric : E → ℝ} {z tol : ℝ} {A : E} :
    simplexEarlyStopCond metric z tol A ↔ |metric A - z| ≤ tol * z :=
  Iff.rfl

/-- Auxiliary structural recursion for `apAlgorithm`: starting at index `k` with `rem` remaining
iterations, checks `k, k + 1, ..., k + rem - 1` in order for `earlyStopCond` and returns the
first qualifying iterate `apA projK projC A₀ (j + 1)`, or `apA projK projC A₀ (k + rem)` if
none qualifies. -/
@[nolint defsWithUnderscore]
noncomputable def apAlgorithmAux {E : Type*} (projK projC : E → E) (metric : E → ℝ)
    (target tol : ℝ) (A₀ : E) : ℕ → ℕ → E
  | k, 0 => apA projK projC A₀ k
  | k, rem + 1 =>
    let next := apA projK projC A₀ (k + 1)
    if earlyStopCond metric target tol next then next
    else apAlgorithmAux projK projC metric target tol A₀ (k + 1) rem

/-- Finite-horizon alternating projection loop: checks `k = 0, ..., T - 1` in order for
`earlyStopCond metric target tol (apA projK projC A₀ (k + 1))` and returns the first qualifying
iterate `apA projK projC A₀ (k + 1)`, or `apA projK projC A₀ T` if none qualifies. -/
@[nolint defsWithUnderscore]
noncomputable def apAlgorithm {E : Type*} (projK projC : E → E) (metric : E → ℝ)
    (target tol : ℝ) (A₀ : E) (T : ℕ) : E :=
  apAlgorithmAux projK projC metric target tol A₀ 0 T

/-- With horizon `T = 0`, `apAlgorithm` returns the initial point `A₀`. -/
@[simp]
lemma apAlgorithm_zero {E : Type*} (projK projC : E → E) (metric : E → ℝ)
    (target tol : ℝ) (A₀ : E) :
    apAlgorithm projK projC metric target tol A₀ 0 = A₀ := by
  rfl

private lemma exists_apAlgorithmAux_eq_apA {E : Type*} (projK projC : E → E) (metric : E → ℝ)
    (target tol : ℝ) (A₀ : E) :
    ∀ k rem, ∃ m, k ≤ m ∧ m ≤ k + rem ∧
      apAlgorithmAux projK projC metric target tol A₀ k rem = apA projK projC A₀ m
  | k, 0 => ⟨k, le_rfl, le_rfl, rfl⟩
  | k, rem + 1 => by
    dsimp [apAlgorithmAux]
    split_ifs
    · exact ⟨k + 1, Nat.le_succ k, by omega, rfl⟩
    · obtain ⟨m, hkm, hmle, heq⟩ :=
        exists_apAlgorithmAux_eq_apA projK projC metric target tol A₀ (k + 1) rem
      exact ⟨m, by omega, by omega, heq⟩

private lemma exists_apAlgorithmAux_eq_apA_of_pos {E : Type*} (projK projC : E → E)
    (metric : E → ℝ) (target tol : ℝ) (A₀ : E) :
    ∀ k rem, 1 ≤ rem → ∃ m, k + 1 ≤ m ∧ m ≤ k + rem ∧
      apAlgorithmAux projK projC metric target tol A₀ k rem = apA projK projC A₀ m
  | _, 0, hrem => by omega
  | k, rem + 1, _ => by
    dsimp [apAlgorithmAux]
    split_ifs
    · exact ⟨k + 1, le_rfl, by omega, rfl⟩
    · rcases Nat.eq_zero_or_pos rem with rfl | hpos
      · exact ⟨k + 1, le_rfl, by omega, rfl⟩
      · obtain ⟨m, hkm, hmle, heq⟩ :=
          exists_apAlgorithmAux_eq_apA_of_pos projK projC metric target tol A₀ (k + 1)
            rem hpos
        exact ⟨m, by omega, by omega, heq⟩

/-- For any horizon `T ≥ 1`, the iterate returned by `apAlgorithm` belongs to `K` whenever `projK`
maps into `K`. -/
theorem apAlgorithm_mem_of_pos {E : Type*} {K : Set E} {projK : E → E}
    (hK : ∀ z, projK z ∈ K) (projC : E → E) (metric : E → ℝ) (target tol : ℝ) (A₀ : E)
    {T : ℕ} (hT : 1 ≤ T) :
    apAlgorithm projK projC metric target tol A₀ T ∈ K := by
  obtain ⟨m, hm1, -, heq⟩ :=
    exists_apAlgorithmAux_eq_apA_of_pos projK projC metric target tol A₀ 0 T hT
  rw [apAlgorithm, heq]
  exact apA_mem_of_pos hK projC A₀ (by omega)

/-- Whenever `A₀ ∈ K` and `projK` maps into `K`, the iterate returned by `apAlgorithm` belongs
to `K` for every horizon `T : ℕ`. -/
theorem apAlgorithm_mem_of_mem {E : Type*} {K : Set E} {projK : E → E}
    (hK : ∀ z, projK z ∈ K) (projC : E → E) (metric : E → ℝ) (target tol : ℝ)
    {A₀ : E} (hA₀ : A₀ ∈ K) (T : ℕ) :
    apAlgorithm projK projC metric target tol A₀ T ∈ K := by
  obtain ⟨m, -, -, heq⟩ := exists_apAlgorithmAux_eq_apA projK projC metric target tol A₀ 0 T
  rw [apAlgorithm, heq]
  exact apA_mem_of_mem hK projC hA₀ m

private lemma apAlgorithmAux_earlyStop_spec {E : Type*} (projK projC : E → E) (metric : E → ℝ)
    (target tol : ℝ) (A₀ : E) :
    ∀ k rem, (∃ j, k ≤ j ∧ j < k + rem ∧
        earlyStopCond metric target tol (apA projK projC A₀ (j + 1))) →
      earlyStopCond metric target tol (apAlgorithmAux projK projC metric target tol A₀ k rem)
  | k, 0, ⟨j, hkj, hjk, _⟩ => by omega
  | k, rem + 1, ⟨j, hkj, hjk, hj⟩ => by
    dsimp [apAlgorithmAux]
    split_ifs with hcurr
    · exact hcurr
    · have hne : j ≠ k := by
        rintro rfl
        exact hcurr hj
      exact apAlgorithmAux_earlyStop_spec projK projC metric target tol A₀ (k + 1) rem
        ⟨j, by omega, by omega, hj⟩

/-- If at least one step `k < T` satisfies the early-stopping condition at `A_{k+1}`, then the
point returned by `apAlgorithm` satisfies the early-stopping condition. -/
theorem apAlgorithm_earlyStop_spec {E : Type*} (projK projC : E → E) (metric : E → ℝ)
    (target tol : ℝ) (A₀ : E) (T : ℕ)
    (hex : ∃ k < T, earlyStopCond metric target tol (apA projK projC A₀ (k + 1))) :
    earlyStopCond metric target tol (apAlgorithm projK projC metric target tol A₀ T) := by
  obtain ⟨k, hkT, hk⟩ := hex
  exact apAlgorithmAux_earlyStop_spec projK projC metric target tol A₀ 0 T
    ⟨k, Nat.zero_le k, by omega, hk⟩

private lemma apAlgorithmAux_eq_first {E : Type*} (projK projC : E → E) (metric : E → ℝ)
    (target tol : ℝ) (A₀ : E) :
    ∀ k rem j, k ≤ j → j < k + rem →
      earlyStopCond metric target tol (apA projK projC A₀ (j + 1)) →
      (∀ i, k ≤ i → i < j → ¬ earlyStopCond metric target tol (apA projK projC A₀ (i + 1))) →
      apAlgorithmAux projK projC metric target tol A₀ k rem = apA projK projC A₀ (j + 1)
  | k, 0, j, hkj, hjk, _, _ => by omega
  | k, rem + 1, j, hkj, hjk, hj, hmin => by
    dsimp [apAlgorithmAux]
    split_ifs with hcurr
    · obtain rfl | hlt := eq_or_lt_of_le hkj
      · rfl
      · exact False.elim (hmin k le_rfl hlt hcurr)
    · have hne : j ≠ k := by
        rintro rfl
        exact hcurr hj
      exact apAlgorithmAux_eq_first projK projC metric target tol A₀ (k + 1) rem j
        (by omega) (by omega) hj (fun i hi1 hi2 ↦ hmin i (by omega) hi2)

/-- If `k < T` is the first index where `A_{k+1}` satisfies `earlyStopCond`, then `apAlgorithm`
returns `A_{k+1}`. -/
theorem apAlgorithm_eq_first {E : Type*} (projK projC : E → E) (metric : E → ℝ)
    (target tol : ℝ) (A₀ : E) (T k : ℕ) (hkT : k < T)
    (hk : earlyStopCond metric target tol (apA projK projC A₀ (k + 1)))
    (hfirst : ∀ j < k, ¬ earlyStopCond metric target tol (apA projK projC A₀ (j + 1))) :
    apAlgorithm projK projC metric target tol A₀ T = apA projK projC A₀ (k + 1) :=
  apAlgorithmAux_eq_first projK projC metric target tol A₀ 0 T k (Nat.zero_le k)
    (by omega) hk (fun j _ hj ↦ hfirst j hj)

/-- If no index `k < T` satisfies `earlyStopCond` at `A_{k+1}`, then `apAlgorithm` returns
`A_T`. -/
theorem apAlgorithm_eq_apA_of_forall_not {E : Type*} (projK projC : E → E) (metric : E → ℝ)
    (target tol : ℝ) (A₀ : E) (T : ℕ)
    (hnone : ∀ k < T, ¬ earlyStopCond metric target tol (apA projK projC A₀ (k + 1))) :
    apAlgorithm projK projC metric target tol A₀ T = apA projK projC A₀ T := by
  have aux : ∀ k rem,
      (∀ j, k ≤ j → j < k + rem →
        ¬ earlyStopCond metric target tol (apA projK projC A₀ (j + 1))) →
      apAlgorithmAux projK projC metric target tol A₀ k rem = apA projK projC A₀ (k + rem) := by
    intro k rem
    induction rem generalizing k with
    | zero =>
      intro _
      rfl
    | succ rem ih =>
      intro hno
      dsimp [apAlgorithmAux]
      split_ifs with hcurr
      · exact False.elim (hno k le_rfl (by omega) hcurr)
      · rw [ih (k + 1) (fun j hj1 hj2 ↦ hno j (by omega) (by omega)), add_assoc, add_comm 1 rem]
  simpa [apAlgorithm] using aux 0 T (fun j _ hj ↦ hnone j (by simpa using hj))

/-- If `A₀ ∈ K ∩ C` and `projK`, `projC` fix points of `K` and `C`, then `A_k = A₀` for all
`k : ℕ`. -/
theorem apA_eq_of_mem_inter {E : Type*} {K C : Set E} {projK projC : E → E}
    {A₀ : E} (hA₀ : A₀ ∈ K ∩ C) (hK : ∀ x ∈ K, projK x = x) (hC : ∀ x ∈ C, projC x = x)
    (k : ℕ) :
    apA projK projC A₀ k = A₀ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [apA_succ, apX_def, ih, hC A₀ hA₀.2, hK A₀ hA₀.1]

/-- If `A₀ ∈ K ∩ C` and `projK`, `projC` fix points of `K` and `C`, then `X_k = A₀` for all
`k : ℕ`. -/
theorem apX_eq_of_mem_inter {E : Type*} {K C : Set E} {projK projC : E → E}
    {A₀ : E} (hA₀ : A₀ ∈ K ∩ C) (hK : ∀ x ∈ K, projK x = x) (hC : ∀ x ∈ C, projC x = x)
    (k : ℕ) :
    apX projK projC A₀ k = A₀ := by
  rw [apX_def, apA_eq_of_mem_inter hA₀ hK hC k, hC A₀ hA₀.2]

/-- If `A₀ ∈ K ∩ C` and `projK`, `projC` fix points of `K` and `C`, then `apAlgorithm` returns
`A₀` for every horizon `T : ℕ`. -/
theorem apAlgorithm_eq_of_mem_inter {E : Type*} {K C : Set E} {projK projC : E → E}
    (metric : E → ℝ) (target tol : ℝ) {A₀ : E} (hA₀ : A₀ ∈ K ∩ C)
    (hK : ∀ x ∈ K, projK x = x) (hC : ∀ x ∈ C, projC x = x) (T : ℕ) :
    apAlgorithm projK projC metric target tol A₀ T = A₀ := by
  obtain ⟨m, -, -, heq⟩ := exists_apAlgorithmAux_eq_apA projK projC metric target tol A₀ 0 T
  rw [apAlgorithm, heq, apA_eq_of_mem_inter hA₀ hK hC m]

/-- In a metric space, if `A₀ ∈ K ∩ C` and `projK`, `projC` are nearest-point projectors onto
`K` and `C`, then `apAlgorithm` returns `A₀` for every horizon `T : ℕ`. -/
theorem apAlgorithm_eq_of_mem_inter_of_isNearestPointProj {E : Type*} [MetricSpace E]
    {K C : Set E} {projK projC : E → E} (hK : IsNearestPointProj K projK)
    (hC : IsNearestPointProj C projC) (metric : E → ℝ) (target tol : ℝ)
    {A₀ : E} (hA₀ : A₀ ∈ K ∩ C) (T : ℕ) :
    apAlgorithm projK projC metric target tol A₀ T = A₀ :=
  apAlgorithm_eq_of_mem_inter metric target tol hA₀
    (fun _ hx ↦ hK.eq_self hx) (fun _ hx ↦ hC.eq_self hx) T

end AlternatingProjectionSequence

section MonotoneGap

/-- First half of the alternating projection gap step: for every `k : ℕ`,
`dist (A_{k+1}) (X_{k+1}) ≤ dist (A_{k+1}) (X_k)` whenever `projC` is a nearest-point projector
onto `C`. -/
lemma dist_apA_succ_apX_succ_le {E : Type*} [PseudoMetricSpace E] {C : Set E}
    (projK : E → E) {projC : E → E} (hC : IsNearestPointProj C projC) (A₀ : E) (k : ℕ) :
    dist (apA projK projC A₀ (k + 1)) (apX projK projC A₀ (k + 1)) ≤
      dist (apA projK projC A₀ (k + 1)) (apX projK projC A₀ k) :=
  hC.dist_le (apA projK projC A₀ (k + 1)) (apX_mem projK hC.mem A₀ k)

/-- Repaired Monotone Gap step for positive indices: for any subsets `K, C` (without requiring
convexity of `C`), any nearest-point projectors `projK` onto `K` and `projC` onto `C`, any
starting point `A₀`, and any `k : ℕ`,
`dist (A_{k+2}) (X_{k+2}) ≤ dist (A_{k+2}) (X_{k+1}) ≤ dist (A_{k+1}) (X_{k+1})`. -/
theorem monotone_gap_succ {E : Type*} [PseudoMetricSpace E] {K C : Set E}
    {projK projC : E → E} (hK : IsNearestPointProj K projK)
    (hC : IsNearestPointProj C projC) (A₀ : E) (k : ℕ) :
    dist (apA projK projC A₀ (k + 2)) (apX projK projC A₀ (k + 2)) ≤
      dist (apA projK projC A₀ (k + 2)) (apX projK projC A₀ (k + 1)) ∧
    dist (apA projK projC A₀ (k + 2)) (apX projK projC A₀ (k + 1)) ≤
      dist (apA projK projC A₀ (k + 1)) (apX projK projC A₀ (k + 1)) := by
  refine ⟨dist_apA_succ_apX_succ_le projK hC A₀ (k + 1), ?_⟩
  have hmem : apA projK projC A₀ (k + 1) ∈ K := hK.mem _
  have hproj : dist (apX projK projC A₀ (k + 1)) (apA projK projC A₀ (k + 2)) ≤
      dist (apX projK projC A₀ (k + 1)) (apA projK projC A₀ (k + 1)) :=
    hK.dist_le (apX projK projC A₀ (k + 1)) hmem
  simpa only [dist_comm] using hproj

/-- Repaired Monotone Gap inequality for `1 ≤ k`: for any subsets `K, C`, any nearest-point
projectors `projK, projC`, any starting point `A₀`, and any `k : ℕ` with `1 ≤ k`,
`dist (A_{k+1}) (X_{k+1}) ≤ dist (A_{k+1}) (X_k) ≤ dist (A_k) (X_k)`. -/
theorem monotone_gap_of_ge_one {E : Type*} [PseudoMetricSpace E] {K C : Set E}
    {projK projC : E → E} (hK : IsNearestPointProj K projK)
    (hC : IsNearestPointProj C projC) (A₀ : E) {k : ℕ} (hk : 1 ≤ k) :
    dist (apA projK projC A₀ (k + 1)) (apX projK projC A₀ (k + 1)) ≤
      dist (apA projK projC A₀ (k + 1)) (apX projK projC A₀ k) ∧
    dist (apA projK projC A₀ (k + 1)) (apX projK projC A₀ k) ≤
      dist (apA projK projC A₀ k) (apX projK projC A₀ k) := by
  rcases k with _ | m
  · omega
  · exact monotone_gap_succ hK hC A₀ m

/-- One-step gap non-increase `apGap (k + 1) ≤ apGap k` for all `1 ≤ k`. -/
lemma apGap_succ_le_of_ge_one {E : Type*} [PseudoMetricSpace E] {K C : Set E}
    {projK projC : E → E} (hK : IsNearestPointProj K projK)
    (hC : IsNearestPointProj C projC) (A₀ : E) {k : ℕ} (hk : 1 ≤ k) :
    apGap projK projC A₀ (k + 1) ≤ apGap projK projC A₀ k := by
  have h := monotone_gap_of_ge_one hK hC A₀ hk
  exact h.1.trans h.2

/-- For any starting point `A₀`, the alternating projection gap `apGap` is antitone on
`{k : ℕ | 1 ≤ k}`. -/
theorem apGap_antitone_on_pos {E : Type*} [PseudoMetricSpace E] {K C : Set E}
    {projK projC : E → E} (hK : IsNearestPointProj K projK)
    (hC : IsNearestPointProj C projC) (A₀ : E) :
    AntitoneOn (apGap projK projC A₀) {k : ℕ | 1 ≤ k} := by
  intro a ha b hb hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have had : a ≤ a + d := Nat.le_add_right a d
    have hpos : 1 ≤ a + d := le_trans ha had
    exact (apGap_succ_le_of_ge_one hK hC A₀ hpos).trans (ih hpos had)

/-- When the initial point satisfies `A₀ ∈ K`, the two-step Monotone Gap inequality holds for
every `k : ℕ` (including `k = 0`). -/
theorem monotone_gap_of_mem {E : Type*} [PseudoMetricSpace E] {K C : Set E}
    {projK projC : E → E} (hK : IsNearestPointProj K projK)
    (hC : IsNearestPointProj C projC) {A₀ : E} (hA₀ : A₀ ∈ K) (k : ℕ) :
    dist (apA projK projC A₀ (k + 1)) (apX projK projC A₀ (k + 1)) ≤
      dist (apA projK projC A₀ (k + 1)) (apX projK projC A₀ k) ∧
    dist (apA projK projC A₀ (k + 1)) (apX projK projC A₀ k) ≤
      dist (apA projK projC A₀ k) (apX projK projC A₀ k) := by
  refine ⟨dist_apA_succ_apX_succ_le projK hC A₀ k, ?_⟩
  have hmem : apA projK projC A₀ k ∈ K := apA_mem_of_mem hK.mem projC hA₀ k
  have hproj : dist (apX projK projC A₀ k) (apA projK projC A₀ (k + 1)) ≤
      dist (apX projK projC A₀ k) (apA projK projC A₀ k) :=
    hK.dist_le (apX projK projC A₀ k) hmem
  simpa only [dist_comm] using hproj

/-- When `A₀ ∈ K`, the alternating projection gap `apGap` is antitone on all of `ℕ`. -/
theorem apGap_antitone_of_mem {E : Type*} [PseudoMetricSpace E] {K C : Set E}
    {projK projC : E → E} (hK : IsNearestPointProj K projK)
    (hC : IsNearestPointProj C projC) {A₀ : E} (hA₀ : A₀ ∈ K) :
    Antitone (apGap projK projC A₀) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have h := monotone_gap_of_mem hK hC hA₀ k
  exact h.1.trans h.2

/-- Specialization of the repaired Monotone Gap inequality (`1 ≤ k`) to Hilbert metric projections
onto nonempty closed convex sets in a complete real inner product space. -/
theorem hilbert_ap_monotone_gap_of_ge_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K C : Set E) (hKne : K.Nonempty)
    (hKclosed : IsClosed K) (hKconv : Convex ℝ K) (hCne : C.Nonempty) (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) (A₀ : E) {k : ℕ} (hk : 1 ≤ k) :
    let projK := GameTheory.hilbertProjection K hKne hKclosed.isComplete hKconv
    let projC := GameTheory.hilbertProjection C hCne hCclosed.isComplete hCconv
    ‖apA projK projC A₀ (k + 1) - apX projK projC A₀ (k + 1)‖ ≤
      ‖apA projK projC A₀ (k + 1) - apX projK projC A₀ k‖ ∧
    ‖apA projK projC A₀ (k + 1) - apX projK projC A₀ k‖ ≤
      ‖apA projK projC A₀ k - apX projK projC A₀ k‖ := by
  simp only [← dist_eq_norm]
  exact monotone_gap_of_ge_one
    (isNearestPointProj_hilbertProjection_of_isClosed K hKne hKclosed hKconv)
    (isNearestPointProj_hilbertProjection_of_isClosed C hCne hCclosed hCconv) A₀ hk

/-- Specialization of the Monotone Gap inequality (all `k : ℕ`) to Hilbert metric projections
onto nonempty closed convex sets when `A₀ ∈ K`. -/
theorem hilbert_ap_monotone_gap_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K C : Set E) (hKne : K.Nonempty)
    (hKclosed : IsClosed K) (hKconv : Convex ℝ K) (hCne : C.Nonempty) (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) {A₀ : E} (hA₀ : A₀ ∈ K) (k : ℕ) :
    let projK := GameTheory.hilbertProjection K hKne hKclosed.isComplete hKconv
    let projC := GameTheory.hilbertProjection C hCne hCclosed.isComplete hCconv
    ‖apA projK projC A₀ (k + 1) - apX projK projC A₀ (k + 1)‖ ≤
      ‖apA projK projC A₀ (k + 1) - apX projK projC A₀ k‖ ∧
    ‖apA projK projC A₀ (k + 1) - apX projK projC A₀ k‖ ≤
      ‖apA projK projC A₀ k - apX projK projC A₀ k‖ := by
  simp only [← dist_eq_norm]
  exact monotone_gap_of_mem
    (isNearestPointProj_hilbertProjection_of_isClosed K hKne hKclosed hKconv)
    (isNearestPointProj_hilbertProjection_of_isClosed C hCne hCclosed hCconv) hA₀ k

/-- Frobenius-norm matrix specialization of the repaired Monotone Gap inequality (`1 ≤ k`) on
`Matrix (Fin m) (Fin n) ℝ`. -/
theorem frobenius_ap_monotone_gap_of_ge_one {m n : ℕ}
    (K C : Set (Matrix (Fin m) (Fin n) ℝ)) (hKne : K.Nonempty) (hKclosed : IsClosed K)
    (hKconv : Convex ℝ K) (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (A₀ : Matrix (Fin m) (Fin n) ℝ) {k : ℕ} (hk : 1 ≤ k) :
    let projK := GameTheory.hilbertProjection K hKne hKclosed.isComplete (frobeniusConvex hKconv)
    let projC := GameTheory.hilbertProjection C hCne hCclosed.isComplete (frobeniusConvex hCconv)
    ‖apA projK projC A₀ (k + 1) - apX projK projC A₀ (k + 1)‖ ≤
      ‖apA projK projC A₀ (k + 1) - apX projK projC A₀ k‖ ∧
    ‖apA projK projC A₀ (k + 1) - apX projK projC A₀ k‖ ≤
      ‖apA projK projC A₀ k - apX projK projC A₀ k‖ := by
  simpa only [frobenius_sub_eq] using
    hilbert_ap_monotone_gap_of_ge_one K C hKne hKclosed (frobeniusConvex hKconv)
      hCne hCclosed (frobeniusConvex hCconv) A₀ hk

/-- Frobenius-norm matrix specialization of the Monotone Gap inequality (all `k : ℕ`) on
`Matrix (Fin m) (Fin n) ℝ` when `A₀ ∈ K`. -/
theorem frobenius_ap_monotone_gap_of_mem {m n : ℕ}
    (K C : Set (Matrix (Fin m) (Fin n) ℝ)) (hKne : K.Nonempty) (hKclosed : IsClosed K)
    (hKconv : Convex ℝ K) (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    {A₀ : Matrix (Fin m) (Fin n) ℝ} (hA₀ : A₀ ∈ K) (k : ℕ) :
    let projK := GameTheory.hilbertProjection K hKne hKclosed.isComplete (frobeniusConvex hKconv)
    let projC := GameTheory.hilbertProjection C hCne hCclosed.isComplete (frobeniusConvex hCconv)
    ‖apA projK projC A₀ (k + 1) - apX projK projC A₀ (k + 1)‖ ≤
      ‖apA projK projC A₀ (k + 1) - apX projK projC A₀ k‖ ∧
    ‖apA projK projC A₀ (k + 1) - apX projK projC A₀ k‖ ≤
      ‖apA projK projC A₀ k - apX projK projC A₀ k‖ := by
  simpa only [frobenius_sub_eq] using
    hilbert_ap_monotone_gap_of_mem K C hKne hKclosed (frobeniusConvex hKconv)
      hCne hCclosed (frobeniusConvex hCconv) hA₀ k

/-- Explicit `k = 0` counterexample to the unguarded Monotone Gap inequality on `1 × 1` real
matrices under the Frobenius norm: taking `K = {fun _ _ ↦ 1}`, `C = {0}`, and `A₀ = 0 ∉ K`, the
unique nearest-point projectors yield `‖A_0 - X_0‖ = 0 < 1 = ‖A_1 - X_0‖ = ‖A_1 - X_1‖`. -/
theorem prop_gap_k0_counterexample :
    let K : Set (Matrix (Fin 1) (Fin 1) ℝ) := {fun _ _ ↦ (1 : ℝ)}
    let C : Set (Matrix (Fin 1) (Fin 1) ℝ) := {(0 : Matrix (Fin 1) (Fin 1) ℝ)}
    let A₀ : Matrix (Fin 1) (Fin 1) ℝ := 0
    ∃ (hneK : K.Nonempty) (hclosedK : IsClosed K) (hconvK : Convex ℝ K)
      (hneC : C.Nonempty) (hclosedC : IsClosed C) (hconvC : Convex ℝ C),
      let projK := GameTheory.hilbertProjection K hneK hclosedK.isComplete
        (frobeniusConvex hconvK)
      let projC := GameTheory.hilbertProjection C hneC hclosedC.isComplete
        (frobeniusConvex hconvC)
      A₀ ∉ K ∧
      IsNearestPointProj K projK ∧
      (∀ P, IsNearestPointProj K P → P = projK) ∧
      IsNearestPointProj C projC ∧
      (∀ Q, IsNearestPointProj C Q → Q = projC) ∧
      apX projK projC A₀ 0 = 0 ∧
      apA projK projC A₀ 1 = (fun _ _ ↦ (1 : ℝ)) ∧
      apX projK projC A₀ 1 = 0 ∧
      ‖apA projK projC A₀ 0 - apX projK projC A₀ 0‖ = 0 ∧
      ‖apA projK projC A₀ 1 - apX projK projC A₀ 0‖ = 1 ∧
      ‖apA projK projC A₀ 1 - apX projK projC A₀ 1‖ = 1 ∧
      ‖apA projK projC A₀ 0 - apX projK projC A₀ 0‖ <
        ‖apA projK projC A₀ 1 - apX projK projC A₀ 0‖ ∧
      ‖apA projK projC A₀ 0 - apX projK projC A₀ 0‖ <
        ‖apA projK projC A₀ 1 - apX projK projC A₀ 1‖ := by
  intro K C A₀
  let oneMat : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
  have hneK : K.Nonempty := Set.singleton_nonempty oneMat
  have hclosedK : IsClosed K := isClosed_singleton
  have hconvK : Convex ℝ K := convex_singleton oneMat
  have hneC : C.Nonempty := Set.singleton_nonempty 0
  have hclosedC : IsClosed C := isClosed_singleton
  have hconvC : Convex ℝ C := convex_singleton 0
  refine ⟨hneK, hclosedK, hconvK, hneC, hclosedC, hconvC, ?_⟩
  set projK := GameTheory.hilbertProjection K hneK hclosedK.isComplete (frobeniusConvex hconvK)
  set projC := GameTheory.hilbertProjection C hneC hclosedC.isComplete (frobeniusConvex hconvC)
  have hnotmem : A₀ ∉ K := by
    intro hmem
    have h01 : (0 : ℝ) = 1 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hmem
    exact zero_ne_one h01
  have hprojK_eq : ∀ Z, projK Z = oneMat :=
    fun Z ↦ Set.mem_singleton_iff.mp (GameTheory.hilbertProjection_mem K hneK hclosedK.isComplete
      (frobeniusConvex hconvK) Z)
  have hprojC_eq : ∀ Z, projC Z = 0 :=
    fun Z ↦ Set.mem_singleton_iff.mp (GameTheory.hilbertProjection_mem C hneC hclosedC.isComplete
      (frobeniusConvex hconvC) Z)
  have huniqK : ∀ P, IsNearestPointProj K P → P = projK := by
    intro P hP
    ext Z i j
    have hPZ : P Z = oneMat := Set.mem_singleton_iff.mp (hP.mem Z)
    rw [hPZ, hprojK_eq Z]
  have huniqC : ∀ Q, IsNearestPointProj C Q → Q = projC := by
    intro Q hQ
    ext Z i j
    have hQZ : Q Z = 0 := Set.mem_singleton_iff.mp (hQ.mem Z)
    rw [hQZ, hprojC_eq Z]
  have hX0 : apX projK projC A₀ 0 = 0 := hprojC_eq _
  have hA1 : apA projK projC A₀ 1 = oneMat := hprojK_eq _
  have hX1 : apX projK projC A₀ 1 = 0 := hprojC_eq _
  have hnorm_one : ‖oneMat‖ = 1 := by
    rw [Matrix.frobenius_norm_def]
    simp [oneMat]
  have hn00 : ‖apA projK projC A₀ 0 - apX projK projC A₀ 0‖ = 0 := by
    rw [apA_zero, hX0, sub_self, norm_zero]
  have hn10 : ‖apA projK projC A₀ 1 - apX projK projC A₀ 0‖ = 1 := by
    rw [hA1, hX0, sub_zero, hnorm_one]
  have hn11 : ‖apA projK projC A₀ 1 - apX projK projC A₀ 1‖ = 1 := by
    rw [hA1, hX1, sub_zero, hnorm_one]
  refine ⟨hnotmem,
    isNearestPointProj_hilbertProjection_of_isClosed K hneK hclosedK (frobeniusConvex hconvK),
    huniqK,
    isNearestPointProj_hilbertProjection_of_isClosed C hneC hclosedC (frobeniusConvex hconvC),
    huniqC, hX0, hA1, hX1, hn00, hn10, hn11, ?_, ?_⟩
  · linarith
  · linarith

end MonotoneGap

section NearFeasibilityAndObservationO3

/-- Near-feasibility residual bounds: for every `k ≥ 1`, `A_k ∈ K` lies within distance `apGap k`
of `C` and `X_k ∈ C` lies within distance `apGap k` of `K`; at `k = 0`, `X_0 ∈ C` lies within
distance `dist (A_1) (X_0)` of `K`. -/
theorem ap_near_feasible_bounds {E : Type*} [PseudoMetricSpace E] {K C : Set E}
    {projK projC : E → E} (hK : IsNearestPointProj K projK)
    (hC : IsNearestPointProj C projC) (A₀ : E) :
    (∀ k : ℕ, 1 ≤ k →
      apA projK projC A₀ k ∈ K ∧
      Metric.infDist (apA projK projC A₀ k) C ≤ apGap projK projC A₀ k ∧
      apX projK projC A₀ k ∈ C ∧
      Metric.infDist (apX projK projC A₀ k) K ≤ apGap projK projC A₀ k) ∧
    Metric.infDist (apX projK projC A₀ 0) K ≤
      dist (apA projK projC A₀ 1) (apX projK projC A₀ 0) := by
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · have hAk : apA projK projC A₀ k ∈ K := apA_mem_of_pos hK.mem projC A₀ hk
    have hXk : apX projK projC A₀ k ∈ C := apX_mem projK hC.mem A₀ k
    refine ⟨hAk, Metric.infDist_le_dist_of_mem hXk, hXk, ?_⟩
    exact (Metric.infDist_le_dist_of_mem hAk).trans_eq (dist_comm _ _)
  · have hA1 : apA projK projC A₀ 1 ∈ K := hK.mem _
    exact (Metric.infDist_le_dist_of_mem hA1).trans_eq (dist_comm _ _)

/-- In a metric space, if `K` and `C` are closed and nonempty and `apGap k = 0` for some `1 ≤ k`,
then both `A_k` and `X_k` lie in `K ∩ C`. -/
theorem apA_mem_inter_of_apGap_eq_zero {E : Type*} [MetricSpace E] {K C : Set E}
    (hKne : K.Nonempty) (hKclosed : IsClosed K) (hCne : C.Nonempty) (hCclosed : IsClosed C)
    {projK projC : E → E} (hK : IsNearestPointProj K projK)
    (hC : IsNearestPointProj C projC) (A₀ : E) {k : ℕ} (hk : 1 ≤ k)
    (hgap : apGap projK projC A₀ k = 0) :
    apA projK projC A₀ k ∈ K ∩ C ∧ apX projK projC A₀ k ∈ K ∩ C := by
  obtain ⟨hAk, hdistC, hXk, hdistK⟩ := (ap_near_feasible_bounds hK hC A₀).1 k hk
  have hinfC : Metric.infDist (apA projK projC A₀ k) C = 0 :=
    le_antisymm (hdistC.trans_eq hgap) Metric.infDist_nonneg
  have hinfK : Metric.infDist (apX projK projC A₀ k) K = 0 :=
    le_antisymm (hdistK.trans_eq hgap) Metric.infDist_nonneg
  exact ⟨⟨hAk, (hCclosed.mem_iff_infDist_zero hCne).mpr hinfC⟩,
    ⟨(hKclosed.mem_iff_infDist_zero hKne).mpr hinfK, hXk⟩⟩

/-- Achievable upper-bound property for structural iterates: for any real-valued objective `φ`
bounded below on `K` and any `k ≥ 1`, `φ (A_k)` is an upper bound on `⨅ x : ↥K, φ x.1`. -/
theorem observation_O3_achievable_upper_bound {E : Type*} {K : Set E} {projK : E → E}
    (hK : ∀ z, projK z ∈ K) (projC : E → E) (A₀ : E) (φ : E → ℝ)
    (hbdd : BddBelow (φ '' K)) {k : ℕ} (hk : 1 ≤ k) :
    (⨅ x : ↥K, φ x.1) ≤ φ (apA projK projC A₀ k) := by
  obtain ⟨m, hm⟩ := hbdd
  have hbdd' : BddBelow (Set.range fun x : ↥K ↦ φ x.1) :=
    ⟨m, by rintro _ ⟨x, rfl⟩; exact hm ⟨x.1, x.2, rfl⟩⟩
  exact ciInf_le hbdd' ⟨apA projK projC A₀ k, apA_mem_of_pos hK projC A₀ hk⟩

/-- Achievable upper-bound property when `A₀ ∈ K`: `φ (A_k)` upper-bounds `⨅ x : ↥K, φ x.1`
for every `k : ℕ`. -/
theorem observation_O3_achievable_upper_bound_of_mem {E : Type*} {K : Set E} {projK : E → E}
    (hK : ∀ z, projK z ∈ K) (projC : E → E) {A₀ : E} (hA₀ : A₀ ∈ K) (φ : E → ℝ)
    (hbdd : BddBelow (φ '' K)) (k : ℕ) :
    (⨅ x : ↥K, φ x.1) ≤ φ (apA projK projC A₀ k) := by
  obtain ⟨m, hm⟩ := hbdd
  have hbdd' : BddBelow (Set.range fun x : ↥K ↦ φ x.1) :=
    ⟨m, by rintro _ ⟨x, rfl⟩; exact hm ⟨x.1, x.2, rfl⟩⟩
  exact ciInf_le hbdd' ⟨apA projK projC A₀ k, apA_mem_of_mem hK projC hA₀ k⟩

/-- Plateau-limit upper bound: if `φ (A_k)` converges to a plateau value `L` as `k → ∞`, then
`L` upper-bounds the infimum `⨅ x : ↥K, φ x.1` of `φ` over `K`. -/
theorem observation_O3_plateau_limit_upper_bound {E : Type*} {K : Set E} {projK : E → E}
    (hK : ∀ z, projK z ∈ K) (projC : E → E) (A₀ : E) (φ : E → ℝ)
    (hbdd : BddBelow (φ '' K)) {L : ℝ}
    (hlim : Filter.Tendsto (fun k ↦ φ (apA projK projC A₀ k)) Filter.atTop (𝓝 L)) :
    (⨅ x : ↥K, φ x.1) ≤ L :=
  ge_of_tendsto hlim
    (Filter.eventually_atTop.mpr ⟨1, fun _ hk ↦
      observation_O3_achievable_upper_bound hK projC A₀ φ hbdd hk⟩)

/-- When `A₀ ∈ K`, the alternating projection gap converges to its infimum over `ℕ`. -/
theorem apGap_tendsto_of_mem {E : Type*} [PseudoMetricSpace E] {K C : Set E}
    {projK projC : E → E} (hK : IsNearestPointProj K projK)
    (hC : IsNearestPointProj C projC) {A₀ : E} (hA₀ : A₀ ∈ K) :
    Filter.Tendsto (apGap projK projC A₀) Filter.atTop
      (𝓝 (⨅ k : ℕ, apGap projK projC A₀ k)) :=
  tendsto_atTop_ciInf (apGap_antitone_of_mem hK hC hA₀)
    ⟨0, Set.forall_mem_range.mpr fun k ↦ apGap_nonneg projK projC A₀ k⟩

end NearFeasibilityAndObservationO3

section NontrivialWitness

private abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ

private def witnessK : Set Mat2 :=
  {X | X 0 0 = 1 ∧ X 1 0 = 0}

private def witnessC : Set Mat2 :=
  {X | X 0 0 = X 0 1}

private def projWitnessK (Z : Mat2) : Mat2 :=
  !![1, Z 0 1; 0, Z 1 1]

private noncomputable def projWitnessC (Z : Mat2) : Mat2 :=
  !![(Z 0 0 + Z 0 1) / 2, (Z 0 0 + Z 0 1) / 2; Z 1 0, Z 1 1]

private lemma witnessK_nonempty : witnessK.Nonempty :=
  ⟨!![1, 0; 0, 0], by simp [witnessK]⟩

private lemma witnessK_isClosed : IsClosed witnessK := by
  have h1 : IsClosed {X : Mat2 | X 0 0 = 1} :=
    isClosed_eq (continuous_id.matrix_elem 0 0) continuous_const
  have h2 : IsClosed {X : Mat2 | X 1 0 = 0} :=
    isClosed_eq (continuous_id.matrix_elem 1 0) continuous_const
  exact h1.inter h2

private lemma witnessK_convex : Convex ℝ witnessK := by
  intro x hx y hy a b _ _ hab
  simp only [witnessK, Set.mem_ofPred_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at *
  constructor <;> nlinarith

private lemma witnessC_nonempty : witnessC.Nonempty :=
  ⟨0, by simp [witnessC]⟩

private lemma witnessC_isClosed : IsClosed witnessC :=
  isClosed_eq (continuous_id.matrix_elem 0 0) (continuous_id.matrix_elem 0 1)

private lemma witnessC_convex : Convex ℝ witnessC := by
  intro x hx y hy a b _ _ hab
  simp only [witnessC, Set.mem_ofPred_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at *
  rw [hx, hy]

private lemma hilbertProjection_witnessK (Z : Mat2) :
    GameTheory.hilbertProjection witnessK witnessK_nonempty witnessK_isClosed.isComplete
      (frobeniusConvex witnessK_convex) Z = projWitnessK Z := by
  symm
  rw [GameTheory.eq_hilbertProjection_iff]
  refine ⟨by simp [witnessK, projWitnessK], fun Y hY ↦ ?_⟩
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.sub_apply, projWitnessK,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rcases hY with ⟨hY00, hY10⟩
  rw [hY00, hY10]
  ring_nf
  exact le_rfl

private lemma hilbertProjection_witnessC (Z : Mat2) :
    GameTheory.hilbertProjection witnessC witnessC_nonempty witnessC_isClosed.isComplete
      (frobeniusConvex witnessC_convex) Z = projWitnessC Z := by
  symm
  rw [GameTheory.eq_hilbertProjection_iff]
  refine ⟨by simp [witnessC, projWitnessC], fun Y hY ↦ ?_⟩
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [Fin.sum_univ_two, Fin.isValue, Matrix.sub_apply, projWitnessC,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  have hYeq : Y 0 0 = Y 0 1 := hY
  rw [hYeq]
  ring_nf
  exact le_rfl

private lemma witness_apA_succ (m : ℕ) :
    apA projWitnessK projWitnessC !![(0 : ℝ), 1 / 2; 0, 2] (m + 1) =
      !![1, 1 - 3 * (1 / 2 : ℝ) ^ (m + 2); 0, 2] := by
  induction m with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [apA, projWitnessK, projWitnessC]
    norm_num
  | succ m ih =>
    rw [apA_succ, apX_def, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projWitnessK, projWitnessC]
    ring

private lemma witness_apX_succ (m : ℕ) :
    apX projWitnessK projWitnessC !![(0 : ℝ), 1 / 2; 0, 2] (m + 1) =
      !![1 - 3 * (1 / 2 : ℝ) ^ (m + 3), 1 - 3 * (1 / 2 : ℝ) ^ (m + 3); 0, 2] := by
  rw [apX_def, witness_apA_succ m]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [projWitnessC]
  all_goals ring

private lemma norm_mat2_top (a b : ℝ) :
    ‖(!![a, b; 0, 0] : Mat2)‖ = √(a ^ 2 + b ^ 2) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp [Fin.sum_univ_two]

private lemma mat2_tendsto_of_norm_sub_tendsto_zero (f : ℕ → Mat2) (X_star : Mat2)
    (hnorm : Filter.Tendsto (fun m ↦ ‖f (m + 1) - X_star‖) Filter.atTop (𝓝 0)) :
    Filter.Tendsto f Filter.atTop (𝓝 X_star) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  have hpi : Filter.Tendsto (fun n (i : Fin 2) (j : Fin 2) ↦ f (n + 1) i j) Filter.atTop
      (𝓝 fun i j ↦ X_star i j) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [tendsto_pi_nhds]
    intro j
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun m ↦ Matrix.norm_apply_le_frobenius_norm (f (m + 1) - X_star) i j) hnorm
  exact (continuous_matrixOf.mpr continuous_id).continuousAt.tendsto.comp hpi

/-- Nontrivial `2 × 2` matrix witness in `Matrix (Fin 2) (Fin 2) ℝ` under the Frobenius norm:
for the affine subspace `K = {X | X 0 0 = 1 ∧ X 1 0 = 0}`, the linear subspace
`C = {X | X 0 0 = X 0 1}`, and starting point `A₀ = !![0, 1 / 2; 0, 2] ∉ K ∪ C`, the gap
strictly increases at `k = 0 → 1`, strictly decreases geometrically for all `k ≥ 1`, and both
sequences `A_k` and `X_k` converge to `!![1, 1; 0, 2] ∈ K ∩ C`. -/
theorem ap_nontrivial_fin_two_witness :
    let K : Set (Matrix (Fin 2) (Fin 2) ℝ) := {X | X 0 0 = 1 ∧ X 1 0 = 0}
    let C : Set (Matrix (Fin 2) (Fin 2) ℝ) := {X | X 0 0 = X 0 1}
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; 0, 2]
    ∃ (hneK : K.Nonempty) (hclosedK : IsClosed K) (hconvK : Convex ℝ K)
      (hneC : C.Nonempty) (hclosedC : IsClosed C) (hconvC : Convex ℝ C),
      let projK := GameTheory.hilbertProjection K hneK hclosedK.isComplete
        (frobeniusConvex hconvK)
      let projC := GameTheory.hilbertProjection C hneC hclosedC.isComplete
        (frobeniusConvex hconvC)
      A₀ ∉ K ∧
      A₀ ∉ C ∧
      apGap projK projC A₀ 0 < apGap projK projC A₀ 1 ∧
      (∀ k : ℕ, 1 ≤ k → apGap projK projC A₀ (k + 1) < apGap projK projC A₀ k) ∧
      AntitoneOn (apGap projK projC A₀) {k : ℕ | 1 ≤ k} ∧
      ∃ X_star ∈ K ∩ C,
        Filter.Tendsto (apA projK projC A₀) Filter.atTop (𝓝 X_star) ∧
        Filter.Tendsto (apX projK projC A₀) Filter.atTop (𝓝 X_star) := by
  refine ⟨witnessK_nonempty, witnessK_isClosed, witnessK_convex,
    witnessC_nonempty, witnessC_isClosed, witnessC_convex, ?_⟩
  set projK := GameTheory.hilbertProjection witnessK witnessK_nonempty
    witnessK_isClosed.isComplete (frobeniusConvex witnessK_convex)
  set projC := GameTheory.hilbertProjection witnessC witnessC_nonempty
    witnessC_isClosed.isComplete (frobeniusConvex witnessC_convex)
  let A₀ : Mat2 := !![0, 1 / 2; 0, 2]
  have hprojK : projK = projWitnessK := funext hilbertProjection_witnessK
  have hprojC : projC = projWitnessC := funext hilbertProjection_witnessC
  have hnotK : A₀ ∉ witnessK := by
    intro h
    have h01 : (0 : ℝ) = 1 := h.1
    exact zero_ne_one h01
  have hnotC : A₀ ∉ witnessC := by
    intro h
    have h01 : (0 : ℝ) = 1 / 2 := h
    norm_num at h01
  have hgap0 : apGap projK projC A₀ 0 = √(1 / 8) := by
    rw [apGap_eq_norm_sub, hprojK, hprojC]
    have hdiff : apA projWitnessK projWitnessC A₀ 0 - apX projWitnessK projWitnessC A₀ 0 =
        !![-1 / 4, 1 / 4; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A₀, apA, apX, projWitnessC] <;> norm_num
    rw [hdiff, norm_mat2_top]
    norm_num
  have hgap_succ : ∀ m : ℕ,
      apGap projK projC A₀ (m + 1) = √(18 * ((1 / 2 : ℝ) ^ (m + 3)) ^ 2) := by
    intro m
    rw [apGap_eq_norm_sub, hprojK, hprojC]
    have hdiff : apA projWitnessK projWitnessC A₀ (m + 1) -
        apX projWitnessK projWitnessC A₀ (m + 1) =
        !![3 * (1 / 2 : ℝ) ^ (m + 3), -3 * (1 / 2 : ℝ) ^ (m + 3); 0, 0] := by
      rw [witness_apA_succ m, witness_apX_succ m]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      ring
    rw [hdiff, norm_mat2_top]
    congr 1
    ring
  have hinc : apGap projK projC A₀ 0 < apGap projK projC A₀ 1 := by
    rw [hgap0, hgap_succ 0]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdec : ∀ k : ℕ, 1 ≤ k → apGap projK projC A₀ (k + 1) < apGap projK projC A₀ k := by
    intro k hk
    rcases k with _ | m
    · omega
    · rw [hgap_succ (m + 1), hgap_succ m]
      have hpos : 0 < ((1 / 2 : ℝ) ^ (m + 3)) ^ 2 := by positivity
      have hlt : 18 * ((1 / 2 : ℝ) ^ (m + 4)) ^ 2 < 18 * ((1 / 2 : ℝ) ^ (m + 3)) ^ 2 := by
        have heq : 18 * ((1 / 2 : ℝ) ^ (m + 4)) ^ 2 =
            (1 / 4) * (18 * ((1 / 2 : ℝ) ^ (m + 3)) ^ 2) := by ring
        linarith
      exact Real.sqrt_lt_sqrt (by positivity) hlt
  have hanti : AntitoneOn (apGap projK projC A₀) {k : ℕ | 1 ≤ k} :=
    apGap_antitone_on_pos
      (isNearestPointProj_hilbertProjection_of_isClosed witnessK witnessK_nonempty
        witnessK_isClosed (frobeniusConvex witnessK_convex))
      (isNearestPointProj_hilbertProjection_of_isClosed witnessC witnessC_nonempty
        witnessC_isClosed (frobeniusConvex witnessC_convex)) A₀
  let X_star : Mat2 := !![1, 1; 0, 2]
  have hXstar_mem : X_star ∈ witnessK ∩ witnessC := ⟨⟨rfl, rfl⟩, rfl⟩
  have hpow_lim : Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlimA : Filter.Tendsto (apA projK projC A₀) Filter.atTop (𝓝 X_star) := by
    refine mat2_tendsto_of_norm_sub_tendsto_zero (apA projK projC A₀) X_star ?_
    have hnormA : (fun m : ℕ ↦ ‖apA projK projC A₀ (m + 1) - X_star‖) =
        fun m : ℕ ↦ 3 * (1 / 2 : ℝ) ^ (m + 2) := by
      ext m
      rw [hprojK, hprojC, witness_apA_succ m]
      have hdiff : (!![1, 1 - 3 * (1 / 2 : ℝ) ^ (m + 2); 0, 2] : Mat2) - X_star =
          !![0, -3 * (1 / 2 : ℝ) ^ (m + 2); 0, 0] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [X_star]
      have hsq : (0 : ℝ) ^ 2 + (-3 * (1 / 2 : ℝ) ^ (m + 2)) ^ 2 =
          (3 * (1 / 2 : ℝ) ^ (m + 2)) ^ 2 := by ring
      rw [hdiff, norm_mat2_top, hsq, Real.sqrt_sq (by positivity)]
    rw [hnormA]
    have hlim_shift : Filter.Tendsto (fun m : ℕ ↦ 3 * (1 / 2 : ℝ) ^ (m + 2))
        Filter.atTop (𝓝 (3 * 0)) :=
      tendsto_const_nhds.mul ((Filter.tendsto_add_atTop_iff_nat 2).mpr hpow_lim)
    simpa using hlim_shift
  have hlimX : Filter.Tendsto (apX projK projC A₀) Filter.atTop (𝓝 X_star) := by
    refine mat2_tendsto_of_norm_sub_tendsto_zero (apX projK projC A₀) X_star ?_
    have hnormX : (fun m : ℕ ↦ ‖apX projK projC A₀ (m + 1) - X_star‖) =
        fun m : ℕ ↦ √2 * (3 * (1 / 2 : ℝ) ^ (m + 3)) := by
      ext m
      rw [hprojK, hprojC, witness_apX_succ m]
      have hdiff : (!![1 - 3 * (1 / 2 : ℝ) ^ (m + 3), 1 - 3 * (1 / 2 : ℝ) ^ (m + 3); 0, 2] :
          Mat2) - X_star = !![-3 * (1 / 2 : ℝ) ^ (m + 3), -3 * (1 / 2 : ℝ) ^ (m + 3); 0, 0] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [X_star]
      rw [hdiff, norm_mat2_top]
      have hsq : (-3 * (1 / 2 : ℝ) ^ (m + 3)) ^ 2 + (-3 * (1 / 2 : ℝ) ^ (m + 3)) ^ 2 =
          2 * (3 * (1 / 2 : ℝ) ^ (m + 3)) ^ 2 := by ring
      rw [hsq, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    rw [hnormX]
    have hlim_shift : Filter.Tendsto (fun m : ℕ ↦ √2 * (3 * (1 / 2 : ℝ) ^ (m + 3)))
        Filter.atTop (𝓝 (√2 * (3 * 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.mul
        ((Filter.tendsto_add_atTop_iff_nat 3).mpr hpow_lim))
    simpa using hlim_shift
  exact ⟨hnotK, hnotC, hinc, hdec, hanti, X_star, hXstar_mem, hlimA, hlimX⟩

end NontrivialWitness

end Papers.arxiv_2607_09254
