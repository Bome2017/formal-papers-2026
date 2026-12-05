module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Yarovaya, "Supercritical Branching
   Random Walks on Nested Lattices", arXiv:2610.27129, https://arxiv.org/abs/2610.27129.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.Compact

/-!
# Hereditary Random Walks on Nested Integer Lattices

Formalization of the axiomatic setup, nested lattice consistency conditions, Fourier symbol,
monotonicity lemmas, and quantitative small-frequency estimates for continuous-time symmetric
random walks on integer lattices `Fin d → ℤ`.

## Main declarations

- `Papers.arxiv_2610_27129.IsReachableRate`: reachability under positive transition rates.
- `Papers.arxiv_2610_27129.IsLatticeRateMatrix`: transition rate matrix axioms for symmetric,
  irreducible, spatially homogeneous continuous-time random walks on `Fin d → ℤ`.
- `Papers.arxiv_2610_27129.reducedRate`: translation-reduced rate function `a_d(x) := A 0 x`.
- `Papers.arxiv_2610_27129.HasFiniteJumpVariance`,
  `Papers.arxiv_2610_27129.HasInfiniteJumpVariance`,
  `Papers.arxiv_2610_27129.HasHeavyTail`,
  `Papers.arxiv_2610_27129.HasHeavyTail.hasInfiniteJumpVariance`: finite-variance and regular
  heavy-tail conditions, together with divergence of the second moment under heavy tails.
- `Papers.arxiv_2610_27129.IsNestedConsistent`,
  `Papers.arxiv_2610_27129.IsIncreasingNestedConsistent`,
  `Papers.arxiv_2610_27129.abs_reducedRate_zero_mono`: nested lattice consistency conditions and
  monotonicity of `|a_d(0)|` in `d`.
- `Papers.arxiv_2610_27129.fourierSymbol`,
  `Papers.arxiv_2610_27129.fourierSymbol_neg_of_mem_cube`,
  `Papers.arxiv_2610_27129.fourierSymbol_antitone_dim`: Fourier transform `ϕ_d(θ)`, strict
  negativity on `[-π, π]^d \ {0}`, and monotonicity in dimension `d`.
- `Papers.arxiv_2610_27129.exists_quad_lower_bound_fourierSymbol`,
  `Papers.arxiv_2610_27129.fourierSymbol_le_of_hasFiniteJumpVariance`: quadratic small-frequency
  bounds on `-ϕ_d(θ)`.

## Source correspondence

- `Nestedlattices.tex`
  (`arXiv:2610.27129`, Section 2 `\label{S:RW}`):
  - Axioms `1^(d)`–`6^(d)` & `\label{R:1}`: `IsReachableRate`, `IsLatticeRateMatrix`, `reducedRate`.
  - Equation `\eqref{P:1}`: `HasFiniteJumpVariance`.
  - Equations `\eqref{HT}` & `\eqref{Inf_Var}`: `HasHeavyTail`, `HasInfiniteJumpVariance`,
    `HasHeavyTail.hasInfiniteJumpVariance`.
  - Definition 1 (`\label{def:multiRW}`, `\eqref{eq:multidim}`, `\eqref{eq:multidim2}`):
    `IsNestedConsistent`, `IsIncreasingNestedConsistent`.
  - Equation `\eqref{eq:phi-positive}`: `fourierSymbol`, `fourierSymbol_neg_of_mem_cube`.
  - Lemma 1: `abs_reducedRate_zero_mono`.
  - Lemma 2: `fourierSymbol_antitone_dim`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped BigOperators Real

namespace Papers.arxiv_2610_27129

/-! ### Transition rate matrices and reduced rates -/

section RateMatrix

/-- Reachability from `x` to `y` on `Fin d → ℤ` via finite chains of strictly positive rates. -/
def IsReachableRate {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (x y : Fin d → ℤ) : Prop :=
  Relation.ReflTransGen (fun u v ↦ 0 < A u v) x y

/-- Axioms for a symmetric, irreducible, spatially homogeneous transition rate matrix
`A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ` of a continuous-time random walk on `ℤ^d`. -/
structure IsLatticeRateMatrix {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) : Prop where
  /-- Nonnegativity of off-diagonal transition rates. -/
  offDiag_nonneg : ∀ x y, x ≠ y → 0 ≤ A x y
  /-- Strict negativity of diagonal holding rates. -/
  diag_neg : ∀ x, A x x < 0
  /-- Row summability of transition rates. -/
  row_summable : ∀ x, Summable (fun y ↦ A x y)
  /-- Zero row sums (conservation of total probability rate). -/
  row_sum_zero : ∀ x, ∑' y, A x y = 0
  /-- Symmetry of the transition rate matrix. -/
  symm : ∀ x y, A x y = A y x
  /-- Irreducibility: every lattice site is reachable from every other site. -/
  irreducible : ∀ x y, IsReachableRate A x y
  /-- Spatial homogeneity: `A x y` depends only on the displacement `y - x`. -/
  homogeneous : ∀ x y, A x y = A 0 (y - x)

/-- Translation-reduced transition rate `a_d(x) := A 0 x`. -/
def reducedRate {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ := A 0 x

/-- Definitional unfolding of `reducedRate`. -/
theorem reducedRate_def {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    reducedRate A x = A 0 x := rfl

lemma IsLatticeRateMatrix.one_le_dim {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) : 1 ≤ d := by
  by_contra! hd
  have hd0 : d = 0 := Nat.lt_one_iff.mp hd
  subst hd0
  have hsum := hA.row_sum_zero 0
  have hneg := hA.diag_neg 0
  have hsub : ∑' y : Fin 0 → ℤ, A 0 y = A 0 0 := tsum_eq_single (0 : Fin 0 → ℤ) fun y hy ↦ by
    exact absurd (Subsingleton.elim y 0) hy
  linarith

lemma reducedRate_neg {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) (x : Fin d → ℤ) :
    reducedRate A (-x) = reducedRate A x := by
  rw [reducedRate, reducedRate, hA.symm 0 (-x), hA.homogeneous (-x) 0, zero_sub, neg_neg]

lemma summable_reducedRate {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) :
    Summable (reducedRate A) := hA.row_summable 0

lemma tsum_reducedRate_eq_zero {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) :
    ∑' x, reducedRate A x = 0 := hA.row_sum_zero 0

lemma reducedRate_zero_neg {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) :
    reducedRate A 0 < 0 := hA.diag_neg 0

lemma reducedRate_nonneg_of_ne {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {x : Fin d → ℤ} (hx : x ≠ 0) :
    0 ≤ reducedRate A x := hA.offDiag_nonneg 0 x hx.symm

lemma abs_reducedRate_zero_eq_tsum {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) :
    |reducedRate A 0| = ∑' x : {x : Fin d → ℤ // x ≠ 0}, reducedRate A x.1 := by
  classical
  have hsum : Summable (reducedRate A) := summable_reducedRate hA
  have h0 : ∑' x, reducedRate A x = 0 := tsum_reducedRate_eq_zero hA
  have hsplit := hsum.tsum_eq_add_tsum_ite (0 : Fin d → ℤ)
  rw [h0] at hsplit
  have hsub : ∑' x : Fin d → ℤ, (if x = 0 then (0 : ℝ) else reducedRate A x) =
      ∑' x : {x : Fin d → ℤ // x ≠ 0}, reducedRate A x.1 := by
    have hts : (∑' x : {x : Fin d → ℤ // x ≠ 0}, reducedRate A x.1) =
        ∑' x : {x : Fin d → ℤ // x ≠ 0}, (if x.1 = 0 then (0 : ℝ) else reducedRate A x.1) :=
      tsum_congr fun x ↦ by simp [x.2]
    rw [hts]
    refine (Subtype.val_injective.tsum_eq
      (f := fun x ↦ if x = 0 then (0 : ℝ) else reducedRate A x) ?_).symm
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0; simp at hy
    · exact ⟨⟨y, hy0⟩, rfl⟩
  rw [hsub] at hsplit
  rw [abs_of_neg (reducedRate_zero_neg hA)]
  linarith

lemma summable_abs_reducedRate {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) :
    Summable (fun x ↦ |reducedRate A x|) := by
  classical
  have hsum : Summable (reducedRate A) := summable_reducedRate hA
  have hpos : Summable (fun x : {x : Fin d → ℤ // x ≠ 0} ↦ reducedRate A x.1) :=
    hsum.subtype (· ≠ 0)
  have hind : Summable (Set.indicator {x : Fin d → ℤ | x ≠ 0} (reducedRate A)) :=
    (summable_subtype_iff_indicator).mp hpos
  have hzero : Summable (fun x : Fin d → ℤ ↦ if x = 0 then |reducedRate A 0| else 0) :=
    (hasSum_ite_eq 0 |reducedRate A 0|).summable
  have habs_eq : (fun x ↦ |reducedRate A x|) =
      fun x ↦ (if x = 0 then |reducedRate A 0| else 0) +
        Set.indicator {x : Fin d → ℤ | x ≠ 0} (reducedRate A) x := by
    ext x
    by_cases hx : x = 0
    · subst hx
      simp
    · simp [hx, abs_of_nonneg (reducedRate_nonneg_of_ne hA hx)]
  rw [habs_eq]
  exact hzero.add hind

lemma tsum_abs_reducedRate {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) :
    ∑' x, |reducedRate A x| = 2 * |reducedRate A 0| := by
  classical
  have habs := summable_abs_reducedRate hA
  rw [habs.tsum_eq_add_tsum_ite (0 : Fin d → ℤ)]
  have hsub : ∑' x : Fin d → ℤ, (if x = 0 then (0 : ℝ) else |reducedRate A x|) =
      ∑' x : {x : Fin d → ℤ // x ≠ 0}, reducedRate A x.1 := by
    have hts : (∑' x : {x : Fin d → ℤ // x ≠ 0}, reducedRate A x.1) =
        ∑' x : {x : Fin d → ℤ // x ≠ 0}, (if x.1 = 0 then (0 : ℝ) else |reducedRate A x.1|) :=
      tsum_congr fun x ↦ by simp [x.2, abs_of_nonneg (reducedRate_nonneg_of_ne hA x.2)]
    rw [hts]
    refine (Subtype.val_injective.tsum_eq
      (f := fun x ↦ if x = 0 then (0 : ℝ) else |reducedRate A x|) ?_).symm
    intro y hy
    by_cases hy0 : y = 0
    · subst hy0; simp at hy
    · exact ⟨⟨y, hy0⟩, rfl⟩
  rw [hsub, ← abs_reducedRate_zero_eq_tsum hA]
  ring

end RateMatrix

/-! ### Jump variance and heavy-tail conditions -/

section TailConditions

/-- Finite jump variance condition `∑_x |x|² a_d(x) < ∞` for a lattice transition rate matrix. -/
def HasFiniteJumpVariance {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) : Prop :=
  Summable (fun x : Fin d → ℤ ↦ (∑ i : Fin d, (x i : ℝ) ^ 2) * reducedRate A x)

/-- Infinite jump variance condition `∑_x |x|² a_d(x) = ∞` for a lattice transition rate matrix. -/
def HasInfiniteJumpVariance {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) : Prop :=
  ¬ Summable (fun x : Fin d → ℤ ↦ (∑ i : Fin d, (x i : ℝ) ^ 2) * reducedRate A x)

/-- Canonical embedding of a lattice point `x : Fin d → ℤ` into `EuclideanSpace ℝ (Fin d)`. -/
def latticeEuclidean {d : ℕ} (x : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (x i : ℝ))

/-- Definitional unfolding of `latticeEuclidean`. -/
theorem latticeEuclidean_def {d : ℕ} (x : Fin d → ℤ) :
    latticeEuclidean x = (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (x i : ℝ)) := rfl

/-- Squared Euclidean norm of `latticeEuclidean x` equals `∑ i, (x i : ℝ) ^ 2`. -/
theorem latticeEuclidean_norm_sq {d : ℕ} (x : Fin d → ℤ) :
    ‖latticeEuclidean x‖ ^ 2 = ∑ i : Fin d, (x i : ℝ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [latticeEuclidean]

/-- Strict positivity of `‖latticeEuclidean x‖` for `x ≠ 0`. -/
theorem latticeEuclidean_norm_pos {d : ℕ} {x : Fin d → ℤ} (hx : x ≠ 0) :
    0 < ‖latticeEuclidean x‖ := by
  rw [norm_pos_iff]
  intro h0
  apply hx
  ext i
  have hi := congrFun (congrArg (EuclideanSpace.equiv (Fin d) ℝ) h0) i
  have hzero : ((x i : ℤ) : ℝ) = 0 := by simpa [latticeEuclidean] using hi
  exact Int.cast_eq_zero.mp hzero

/-- Normalized unit vector `x / |x|` on the Euclidean sphere for `x ≠ 0`. -/
def latticeUnitSphere {d : ℕ} (x : Fin d → ℤ) (hx : x ≠ 0) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨‖latticeEuclidean x‖⁻¹ • latticeEuclidean x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (latticeEuclidean_norm_pos hx).ne'⟩

/-- Regular heavy-tail condition: `α ∈ (0, 2)`, `H` is positive, symmetric, and continuous on
the unit sphere, and `a_d(x) ~ H(x/|x|) / |x|^{d+α}` as `|x| → ∞`. -/
def HasHeavyTail {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (α : ℝ)
    (H : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) : Prop :=
  α ∈ Set.Ioo 0 2 ∧ Continuous H ∧ (∀ u, 0 < H u) ∧
    (∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, H ⟨-u.1, by simp⟩ = H u) ∧
    Filter.Tendsto
      (fun x : Fin d → ℤ ↦
        if hx : x = 0 then 0
        else reducedRate A x * ‖latticeEuclidean x‖ ^ ((d : ℝ) + α) /
          H (latticeUnitSphere x hx))
      Filter.cofinite (nhds 1)

private lemma exists_min_sphere {d : ℕ} (hd : 1 ≤ d)
    {H : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hHc : Continuous H) (hHpos : ∀ u, 0 < H u) :
    ∃ m > 0, ∀ u, m ≤ H u := by
  classical
  have hne : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩⟩
  obtain ⟨u₀, -, hu₀⟩ := IsCompact.exists_isMinOn isCompact_univ Set.univ_nonempty hHc.continuousOn
  refine ⟨H u₀, hHpos u₀, fun u ↦ hu₀ (Set.mem_univ u)⟩

private lemma exists_max_sphere {d : ℕ} (hd : 1 ≤ d)
    {H : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hHc : Continuous H) (hHpos : ∀ u, 0 < H u) :
    ∃ M > 0, ∀ u, H u ≤ M := by
  classical
  have hne : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    ⟨⟨EuclideanSpace.single ⟨0, hd⟩ 1, by simp⟩⟩
  obtain ⟨u₀, -, hu₀⟩ := IsCompact.exists_isMaxOn isCompact_univ Set.univ_nonempty hHc.continuousOn
  refine ⟨H u₀, hHpos u₀, fun u ↦ hu₀ (Set.mem_univ u)⟩

/-- Regular heavy-tail decay `HasHeavyTail A α H` implies infinite jump variance. -/
theorem HasHeavyTail.hasInfiniteJumpVariance {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    {α : ℝ} {H : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hA : IsLatticeRateMatrix A) (hHT : HasHeavyTail A α H) :
    HasInfiniteJumpVariance A := by
  classical
  rcases hHT with ⟨hα, hHc, hHpos, -, hlim⟩
  have hd : 1 ≤ d := hA.one_le_dim
  obtain ⟨m, hmpos, hm⟩ := exists_min_sphere hd hHc hHpos
  have hhalf : ∀ᶠ x : Fin d → ℤ in Filter.cofinite,
      (1 / 2 : ℝ) < if hx : x = 0 then 0 else
        reducedRate A x * ‖latticeEuclidean x‖ ^ ((d : ℝ) + α) /
          H (latticeUnitSphere x hx) :=
    hlim.eventually (Ioi_mem_nhds (by norm_num))
  rw [Filter.eventually_cofinite] at hhalf
  let bad : Set (Fin d → ℤ) :=
    {x : Fin d → ℤ | x = 0 ∨ ¬ ((1 / 2 : ℝ) < if hx : x = 0 then 0 else
      reducedRate A x * ‖latticeEuclidean x‖ ^ ((d : ℝ) + α) /
        H (latticeUnitSphere x hx))}
  have hbad_fin : bad.Finite := (Set.finite_singleton 0).union hhalf
  have hbad_norm_bdd : ∃ R : ℕ, 1 ≤ R ∧ ∀ x ∈ bad, ∀ i : Fin d, |x i| < R := by
    let F : Finset (Fin d → ℤ) := hbad_fin.toFinset
    let R : ℕ := 1 + F.sup fun x ↦ Finset.univ.sup fun i : Fin d ↦ (x i).natAbs
    refine ⟨R, by omega, fun x hx i ↦ ?_⟩
    have hxF : x ∈ F := hbad_fin.mem_toFinset.mpr hx
    have h1 : (x i).natAbs ≤ Finset.univ.sup fun j : Fin d ↦ (x j).natAbs :=
      Finset.le_sup (f := fun j : Fin d ↦ (x j).natAbs) (Finset.mem_univ i)
    have h2 : Finset.univ.sup (fun j : Fin d ↦ (x j).natAbs) ≤
        F.sup (fun y ↦ Finset.univ.sup fun j : Fin d ↦ (y j).natAbs) :=
      Finset.le_sup (f := fun y ↦ Finset.univ.sup fun j : Fin d ↦ (y j).natAbs) hxF
    have hnat : (x i).natAbs < R := by omega
    rw [← Int.ofNat_lt, ← Int.abs_eq_natAbs] at hnat
    exact hnat
  intro hsum
  obtain ⟨R, hR1, hR⟩ := hbad_norm_bdd
  let f : (Fin d → ℤ) → ℝ := fun x ↦ (∑ i : Fin d, (x i : ℝ) ^ 2) * reducedRate A x
  have hf_nonneg : ∀ x : Fin d → ℤ, 0 ≤ f x := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [f]
    · exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (reducedRate_nonneg_of_ne hA hx)
  let s : ℕ → Finset (Fin d → ℤ) := fun k ↦
    Fintype.piFinset fun i : Fin d ↦
      if i = ⟨0, hd⟩ then Finset.Ico ((2 ^ k : ℕ) : ℤ) ((2 ^ (k + 1) : ℕ) : ℤ)
      else Finset.Icc (1 : ℤ) ((2 ^ k : ℕ) : ℤ)
  have hs_disj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (s k₁) (s k₂) := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 := Finset.mem_Ico.mp (by simpa [s] using Fintype.mem_piFinset.mp hx₁ ⟨0, hd⟩)
    have h2 := Finset.mem_Ico.mp (by simpa [s] using Fintype.mem_piFinset.mp hx₂ ⟨0, hd⟩)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (2 ^ (k₁ + 1) : ℕ) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) hlt
      have hpowz : ((2 ^ (k₁ + 1) : ℕ) : ℤ) ≤ ((2 ^ k₂ : ℕ) : ℤ) := by exact_mod_cast hpow
      linarith [h1.2, h2.1]
    · have hpow : (2 ^ (k₂ + 1) : ℕ) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by norm_num) hgt
      have hpowz : ((2 ^ (k₂ + 1) : ℕ) : ℤ) ≤ ((2 ^ k₁ : ℕ) : ℤ) := by exact_mod_cast hpow
      linarith [h1.1, h2.2]
  have hs_card : ∀ k : ℕ, (s k).card = (2 ^ k) ^ d := by
    intro k
    simp only [s, Fintype.card_piFinset]
    have hprod : (∏ i : Fin d, (if i = ⟨0, hd⟩ then
          Finset.Ico ((2 ^ k : ℕ) : ℤ) ((2 ^ (k + 1) : ℕ) : ℤ)
        else Finset.Icc (1 : ℤ) ((2 ^ k : ℕ) : ℤ)).card) = ∏ _i : Fin d, 2 ^ k := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      split_ifs
      · rw [Int.card_Ico, ← Int.ofNat_sub (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)),
          Int.toNat_natCast]
        have hsub : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by
          rw [pow_succ']
          omega
        exact hsub
      · rw [Int.card_Icc]
        have h1le : (1 : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
        omega
    rw [hprod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hs_norm : ∀ k : ℕ, ∀ x ∈ s k,
      ((2 ^ k : ℕ) : ℝ) ≤ ‖latticeEuclidean x‖ ∧
        ‖latticeEuclidean x‖ ≤ 2 * Real.sqrt d * ((2 ^ k : ℕ) : ℝ) := by
    intro k x hx
    have h0 := Finset.mem_Ico.mp (by simpa [s] using Fintype.mem_piFinset.mp hx ⟨0, hd⟩)
    have h0r : ((2 ^ k : ℕ) : ℝ) ≤ (x ⟨0, hd⟩ : ℝ) := by exact_mod_cast h0.1
    have hsq0 : ((2 ^ k : ℕ) : ℝ) ^ 2 ≤ ‖latticeEuclidean x‖ ^ 2 := by
      rw [latticeEuclidean_norm_sq]
      calc
        ((2 ^ k : ℕ) : ℝ) ^ 2 ≤ (x ⟨0, hd⟩ : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h0r 2
        _ ≤ ∑ i : Fin d, (x i : ℝ) ^ 2 :=
          Finset.single_le_sum (f := fun i : Fin d ↦ (x i : ℝ) ^ 2)
            (fun i _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, hd⟩ : Fin d))
    have hlo : ((2 ^ k : ℕ) : ℝ) ≤ ‖latticeEuclidean x‖ :=
      le_of_sq_le_sq hsq0 (norm_nonneg _)
    have hcoord_sq : ∀ i : Fin d, (x i : ℝ) ^ 2 ≤ (2 * ((2 ^ k : ℕ) : ℝ)) ^ 2 := by
      intro i
      have hi := Fintype.mem_piFinset.mp hx i
      by_cases h0i : i = ⟨0, hd⟩
      · subst h0i
        simp only [ite_true, Finset.mem_Ico] at hi
        have hle : (x ⟨0, hd⟩ : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
          have : (x ⟨0, hd⟩ : ℤ) ≤ ((2 ^ (k + 1) : ℕ) : ℤ) := hi.2.le
          have h2 : (x ⟨0, hd⟩ : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at h2 ⊢
          rw [pow_succ'] at h2
          linarith
        have hnn : (0 : ℝ) ≤ (x ⟨0, hd⟩ : ℝ) := by linarith [h0r]
        exact pow_le_pow_left₀ hnn hle 2
      · simp only [h0i, ite_false, Finset.mem_Icc] at hi
        have hnn : (0 : ℝ) ≤ (x i : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ x i)
        have hle : (x i : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
          have : (x i : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hi.2
          linarith [show (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) by positivity]
        exact pow_le_pow_left₀ hnn hle 2
    have hsq_hi : ‖latticeEuclidean x‖ ^ 2 ≤ (2 * Real.sqrt d * ((2 ^ k : ℕ) : ℝ)) ^ 2 := by
      rw [latticeEuclidean_norm_sq]
      calc
        ∑ i : Fin d, (x i : ℝ) ^ 2 ≤ ∑ _i : Fin d, (2 * ((2 ^ k : ℕ) : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcoord_sq i
        _ = (d : ℝ) * (2 * ((2 ^ k : ℕ) : ℝ)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (2 * Real.sqrt d * ((2 ^ k : ℕ) : ℝ)) ^ 2 := by
          have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
          calc
            (d : ℝ) * (2 * ((2 ^ k : ℕ) : ℝ)) ^ 2 =
                4 * (Real.sqrt d) ^ 2 * ((2 ^ k : ℕ) : ℝ) ^ 2 := by
              rw [Real.sq_sqrt hd0]
              ring
            _ = (2 * Real.sqrt d * ((2 ^ k : ℕ) : ℝ)) ^ 2 := by ring
    have hhi : ‖latticeEuclidean x‖ ≤ 2 * Real.sqrt d * ((2 ^ k : ℕ) : ℝ) :=
      le_of_sq_le_sq hsq_hi (by positivity)
    exact ⟨hlo, hhi⟩
  let c : ℝ := (m / 2) * min (1 : ℝ) ((2 * Real.sqrt d) ^ (2 - ((d : ℝ) + α)))
  have hc_pos : 0 < c := by
    have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    have h1 : 0 < (2 * Real.sqrt d) ^ (2 - ((d : ℝ) + α)) := Real.rpow_pos_of_pos (by positivity) _
    exact mul_pos (half_pos hmpos) (lt_min zero_lt_one h1)
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, R ≤ 2 ^ k₀ := ⟨R, Nat.le_of_lt Nat.lt_two_pow_self⟩
  have hsum_k : ∀ k : ℕ, k₀ ≤ k → c ≤ ∑ x ∈ s k, f x := by
    intro k hk
    have h2k_ge : R ≤ 2 ^ k := hk₀.trans (Nat.pow_le_pow_right (by norm_num) hk)
    have hterm : ∀ x ∈ s k, c / ((2 ^ k : ℕ) : ℝ) ^ (d : ℝ) ≤ f x := by
      intro x hx
      have hx_not_bad : x ∉ bad := by
        intro hx_bad
        have hlt := hR x hx_bad ⟨0, hd⟩
        have h0 := Finset.mem_Ico.mp (by simpa [s] using Fintype.mem_piFinset.mp hx ⟨0, hd⟩)
        have hle1 : (R : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast h2k_ge
        have hle2 : ((2 ^ k : ℕ) : ℤ) ≤ |x ⟨0, hd⟩| := h0.1.trans (le_abs_self _)
        linarith
      have hxne : x ≠ 0 := fun hx0 ↦ hx_not_bad (Or.inl hx0)
      have hgt : (1 / 2 : ℝ) < reducedRate A x * ‖latticeEuclidean x‖ ^ ((d : ℝ) + α) /
          H (latticeUnitSphere x hxne) := by
        by_contra! hle
        apply hx_not_bad
        right
        simpa [hxne] using hle
      have hnorm_bounds := hs_norm k x hx
      have hnorm_pos : 0 < ‖latticeEuclidean x‖ := latticeEuclidean_norm_pos hxne
      have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
      have hrate : (m / 2) * ‖latticeEuclidean x‖ ^ (-((d : ℝ) + α)) ≤ reducedRate A x := by
        have hH_pos : 0 < H (latticeUnitSphere x hxne) := hHpos _
        have h1 : (1 / 2 : ℝ) * H (latticeUnitSphere x hxne) ≤
            reducedRate A x * ‖latticeEuclidean x‖ ^ ((d : ℝ) + α) :=
          (lt_div_iff₀ hH_pos).mp hgt |>.le
        have hm_le := hm (latticeUnitSphere x hxne)
        have h2 : m / 2 ≤ reducedRate A x * ‖latticeEuclidean x‖ ^ ((d : ℝ) + α) := by linarith
        calc
          (m / 2) * ‖latticeEuclidean x‖ ^ (-((d : ℝ) + α)) =
              (m / 2) / ‖latticeEuclidean x‖ ^ ((d : ℝ) + α) := by
            rw [Real.rpow_neg hnorm_pos.le, ← div_eq_mul_inv]
          _ ≤ reducedRate A x * ‖latticeEuclidean x‖ ^ ((d : ℝ) + α) /
              ‖latticeEuclidean x‖ ^ ((d : ℝ) + α) :=
            div_le_div_of_nonneg_right h2 (Real.rpow_nonneg hnorm_pos.le _)
          _ = reducedRate A x :=
            mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hnorm_pos _).ne'
      have hfx : (m / 2) * ‖latticeEuclidean x‖ ^ (2 - ((d : ℝ) + α)) ≤ f x := by
        have hpow2 : ‖latticeEuclidean x‖ ^ 2 = ‖latticeEuclidean x‖ ^ (2 : ℝ) :=
          (Real.rpow_two _).symm
        have hexp : ‖latticeEuclidean x‖ ^ (2 : ℝ) * ‖latticeEuclidean x‖ ^ (-((d : ℝ) + α)) =
            ‖latticeEuclidean x‖ ^ (2 - ((d : ℝ) + α)) := by
          rw [← Real.rpow_add hnorm_pos, sub_eq_add_neg]
        calc
          (m / 2) * ‖latticeEuclidean x‖ ^ (2 - ((d : ℝ) + α)) =
              ‖latticeEuclidean x‖ ^ 2 * ((m / 2) * ‖latticeEuclidean x‖ ^ (-((d : ℝ) + α))) := by
            rw [hpow2, ← hexp]; ring
          _ ≤ ‖latticeEuclidean x‖ ^ 2 * reducedRate A x :=
            mul_le_mul_of_nonneg_left hrate (sq_nonneg _)
          _ = f x := by rw [latticeEuclidean_norm_sq]
      have hpow_lb : min (1 : ℝ) ((2 * Real.sqrt d) ^ (2 - ((d : ℝ) + α))) *
          ((2 ^ k : ℕ) : ℝ) ^ (2 - ((d : ℝ) + α)) ≤
          ‖latticeEuclidean x‖ ^ (2 - ((d : ℝ) + α)) := by
        by_cases hexp_nonneg : 0 ≤ 2 - ((d : ℝ) + α)
        · calc
            min (1 : ℝ) ((2 * Real.sqrt d) ^ (2 - ((d : ℝ) + α))) *
                ((2 ^ k : ℕ) : ℝ) ^ (2 - ((d : ℝ) + α)) ≤
                1 * ((2 ^ k : ℕ) : ℝ) ^ (2 - ((d : ℝ) + α)) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg h2k_pos.le _)
            _ = ((2 ^ k : ℕ) : ℝ) ^ (2 - ((d : ℝ) + α)) := one_mul _
            _ ≤ ‖latticeEuclidean x‖ ^ (2 - ((d : ℝ) + α)) :=
              Real.rpow_le_rpow h2k_pos.le hnorm_bounds.1 hexp_nonneg
        · have hexp_neg : 2 - ((d : ℝ) + α) ≤ 0 := le_of_not_ge hexp_nonneg
          have h2d_pos : 0 < 2 * Real.sqrt d := by
            have := Real.sqrt_pos.mpr (show (0 : ℝ) < d by exact_mod_cast hd)
            positivity
          calc
            min (1 : ℝ) ((2 * Real.sqrt d) ^ (2 - ((d : ℝ) + α))) *
                ((2 ^ k : ℕ) : ℝ) ^ (2 - ((d : ℝ) + α)) ≤
                (2 * Real.sqrt d) ^ (2 - ((d : ℝ) + α)) *
                ((2 ^ k : ℕ) : ℝ) ^ (2 - ((d : ℝ) + α)) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg h2k_pos.le _)
            _ = (2 * Real.sqrt d * ((2 ^ k : ℕ) : ℝ)) ^ (2 - ((d : ℝ) + α)) :=
              (Real.mul_rpow h2d_pos.le h2k_pos.le).symm
            _ ≤ ‖latticeEuclidean x‖ ^ (2 - ((d : ℝ) + α)) :=
              Real.rpow_le_rpow_of_nonpos hnorm_pos hnorm_bounds.2 hexp_neg
      have h2k_ge1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      have h2ma_nonneg : 0 ≤ 2 - α := by linarith [hα.2]
      have hpow_2ma : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ (2 - α) :=
        Real.one_le_rpow h2k_ge1 h2ma_nonneg
      have hsplit_exp : ((2 ^ k : ℕ) : ℝ) ^ (2 - ((d : ℝ) + α)) =
          ((2 ^ k : ℕ) : ℝ) ^ (2 - α) / ((2 ^ k : ℕ) : ℝ) ^ (d : ℝ) := by
        rw [eq_div_iff (Real.rpow_pos_of_pos h2k_pos _).ne', ← Real.rpow_add h2k_pos]
        congr 1
        ring
      calc
        c / ((2 ^ k : ℕ) : ℝ) ^ (d : ℝ) ≤
            (c * ((2 ^ k : ℕ) : ℝ) ^ (2 - α)) / ((2 ^ k : ℕ) : ℝ) ^ (d : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg h2k_pos.le _)
          exact le_mul_of_one_le_right hc_pos.le hpow_2ma
        _ = (m / 2) * (min (1 : ℝ) ((2 * Real.sqrt d) ^ (2 - ((d : ℝ) + α))) *
            ((2 ^ k : ℕ) : ℝ) ^ (2 - ((d : ℝ) + α))) := by
          rw [hsplit_exp]
          simp only [c]
          ring
        _ ≤ (m / 2) * ‖latticeEuclidean x‖ ^ (2 - ((d : ℝ) + α)) :=
          mul_le_mul_of_nonneg_left hpow_lb (half_pos hmpos).le
        _ ≤ f x := hfx
    calc
      c = ((s k).card : ℝ) * (c / ((2 ^ k : ℕ) : ℝ) ^ (d : ℝ)) := by
        rw [hs_card k]
        have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
        rw [Nat.cast_pow, ← Real.rpow_natCast ((2 ^ k : ℕ) : ℝ) d,
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos h2k_pos _).ne']
      _ = ∑ _x ∈ s k, c / ((2 ^ k : ℕ) : ℝ) ^ (d : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ s k, f x := Finset.sum_le_sum hterm
  obtain ⟨M, hM⟩ := exists_nat_gt ((∑' x, f x) / c)
  let U : Finset (Fin d → ℤ) := (Finset.Ico k₀ (k₀ + M)).biUnion s
  have hsum_U : (M : ℝ) * c ≤ ∑ x ∈ U, f x := by
    rw [Finset.sum_biUnion fun i _ j _ hij ↦ hs_disj i j hij]
    calc
      (M : ℝ) * c = ∑ _k ∈ Finset.Ico k₀ (k₀ + M), c := by
        rw [Finset.sum_const, Nat.card_Ico, show k₀ + M - k₀ = M by omega, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.Ico k₀ (k₀ + M), ∑ x ∈ s k, f x :=
        Finset.sum_le_sum fun k hk ↦ hsum_k k (Finset.mem_Ico.mp hk).1
  have hU_le : ∑ x ∈ U, f x ≤ ∑' x, f x := hsum.sum_le_tsum U fun x _ ↦ hf_nonneg x
  have hMc : (∑' x, f x) < (M : ℝ) * c := by
    have := (div_lt_iff₀ hc_pos).mp hM
    linarith
  linarith

end TailConditions

/-! ### Nested lattice consistency and Lemma 1 -/

section NestedConsistency

/-- Nested lattice consistency: for `d ≥ 1` and `x ≠ 0`,
`a_{d+1}(x_1, …, x_d, 0) = a_d(x_1, …, x_d)`. -/
def IsNestedConsistent (A : (d : ℕ) → (Fin d → ℤ) → (Fin d → ℤ) → ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ x : Fin d → ℤ, x ≠ 0 →
    reducedRate (A (d + 1)) (Fin.snoc x 0) = reducedRate (A d) x

/-- Increasing nested lattice consistency: for `d ≥ 1` and `x ≠ 0`,
`a_d(x_1, …, x_d) ≤ a_{d+1}(x_1, …, x_d, 0)`. -/
def IsIncreasingNestedConsistent (A : (d : ℕ) → (Fin d → ℤ) → (Fin d → ℤ) → ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ x : Fin d → ℤ, x ≠ 0 →
    reducedRate (A d) x ≤ reducedRate (A (d + 1)) (Fin.snoc x 0)

lemma IsNestedConsistent.isIncreasingNestedConsistent
    {A : (d : ℕ) → (Fin d → ℤ) → (Fin d → ℤ) → ℝ} (hA : IsNestedConsistent A) :
    IsIncreasingNestedConsistent A :=
  fun d hd x hx ↦ (hA d hd x hx).ge

/-- Monotonicity of `|a_d(0)|` in the dimension `d` for increasing nested lattice-consistent
random walks. -/
theorem abs_reducedRate_zero_mono
    {A : (d : ℕ) → (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hinc : IsIncreasingNestedConsistent A) {d : ℕ} (hd : 1 ≤ d)
    (hAd : IsLatticeRateMatrix (A d)) (hAd1 : IsLatticeRateMatrix (A (d + 1))) :
    |reducedRate (A d) 0| ≤ |reducedRate (A (d + 1)) 0| := by
  classical
  rw [abs_reducedRate_zero_eq_tsum hAd, abs_reducedRate_zero_eq_tsum hAd1]
  let f : {x : Fin d → ℤ // x ≠ 0} → {y : Fin (d + 1) → ℤ // y ≠ 0} :=
    fun x ↦ ⟨Fin.snoc (α := fun _ ↦ ℤ) x.1 0, fun h0 ↦ x.2 (by
      have := congrArg Fin.init h0
      ext i
      simpa [Fin.init] using congrFun this i)⟩
  have hf_inj : Function.Injective f := fun x₁ x₂ h ↦ by
    apply Subtype.ext
    have := congrArg (fun z : {y : Fin (d + 1) → ℤ // y ≠ 0} ↦ Fin.init z.1) h
    simpa [f] using this
  have hsum_d : Summable (fun x : {x : Fin d → ℤ // x ≠ 0} ↦ reducedRate (A d) x.1) :=
    (summable_reducedRate hAd).subtype _
  have hsum_d1 : Summable (fun y : {y : Fin (d + 1) → ℤ // y ≠ 0} ↦
      reducedRate (A (d + 1)) y.1) :=
    (summable_reducedRate hAd1).subtype _
  have hcomp_sum : Summable (fun x : {x : Fin d → ℤ // x ≠ 0} ↦
      reducedRate (A (d + 1)) (f x).1) :=
    hsum_d1.comp_injective hf_inj
  calc
    ∑' x : {x : Fin d → ℤ // x ≠ 0}, reducedRate (A d) x.1 ≤
        ∑' x : {x : Fin d → ℤ // x ≠ 0}, reducedRate (A (d + 1)) (f x).1 := by
      refine hsum_d.tsum_le_tsum (fun x ↦ hinc d hd x.1 x.2) hcomp_sum
    _ ≤ ∑' y : {y : Fin (d + 1) → ℤ // y ≠ 0}, reducedRate (A (d + 1)) y.1 := by
      exact hcomp_sum.tsum_le_tsum_of_inj f hf_inj
        (fun y _ ↦ reducedRate_nonneg_of_ne hAd1 y.2) (fun _ ↦ le_rfl) hsum_d1

end NestedConsistency

/-! ### Fourier symbol and Lemma 2 -/

section FourierSymbol

/-- Fourier transform (symbol) `ϕ_d(θ) := ∑_{x ∈ ℤ^d} a_d(x) (cos ⟨x, θ⟩ - 1)`. -/
def fourierSymbol {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (θ : Fin d → ℝ) : ℝ :=
  ∑' x : Fin d → ℤ, reducedRate A x * (Real.cos (∑ i : Fin d, (x i : ℝ) * θ i) - 1)

/-- Definitional unfolding of `fourierSymbol`. -/
theorem fourierSymbol_def {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) (θ : Fin d → ℝ) :
    fourierSymbol A θ =
      ∑' x : Fin d → ℤ, reducedRate A x * (Real.cos (∑ i : Fin d, (x i : ℝ) * θ i) - 1) := rfl

private lemma summable_fourierTerm {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) (θ : Fin d → ℝ) :
    Summable (fun x : Fin d → ℤ ↦
      reducedRate A x * (Real.cos (∑ i : Fin d, (x i : ℝ) * θ i) - 1)) := by
  refine (summable_abs_reducedRate hA).mul_left (2 : ℝ) |>.of_norm_bounded fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  have hcos : |Real.cos (∑ i : Fin d, (x i : ℝ) * θ i) - 1| ≤ 2 := by
    have h1 := abs_le.mp (Real.abs_cos_le_one (∑ i : Fin d, (x i : ℝ) * θ i))
    rw [abs_le]
    constructor <;> linarith
  calc
    |reducedRate A x| * |Real.cos (∑ i : Fin d, (x i : ℝ) * θ i) - 1| ≤
        |reducedRate A x| * 2 := mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
    _ = 2 * |reducedRate A x| := mul_comm _ _

private lemma summable_reducedRate_mul_cos {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) (θ : Fin d → ℝ) :
    Summable (fun x : Fin d → ℤ ↦ reducedRate A x * Real.cos (∑ i : Fin d, (x i : ℝ) * θ i)) := by
  refine (summable_abs_reducedRate hA).of_norm_bounded fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private lemma summable_reducedRate_mul_sin {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) (θ : Fin d → ℝ) :
    Summable (fun x : Fin d → ℤ ↦ reducedRate A x * Real.sin (∑ i : Fin d, (x i : ℝ) * θ i)) := by
  refine (summable_abs_reducedRate hA).of_norm_bounded fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

lemma fourierSymbol_eq_tsum_cos {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) (θ : Fin d → ℝ) :
    fourierSymbol A θ =
      ∑' x : Fin d → ℤ, reducedRate A x * Real.cos (∑ i : Fin d, (x i : ℝ) * θ i) := by
  have hcos := summable_reducedRate_mul_cos hA θ
  have hrate := summable_reducedRate hA
  have heq : (fun x : Fin d → ℤ ↦
      reducedRate A x * (Real.cos (∑ i : Fin d, (x i : ℝ) * θ i) - 1)) =
      fun x ↦ reducedRate A x * Real.cos (∑ i : Fin d, (x i : ℝ) * θ i) - reducedRate A x := by
    ext x; ring
  rw [fourierSymbol, heq, hcos.tsum_sub hrate, tsum_reducedRate_eq_zero hA, sub_zero]

lemma fourierSymbol_ofReal_eq_tsum_exp {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) (θ : Fin d → ℝ) :
    (fourierSymbol A θ : ℂ) =
      ∑' x : Fin d → ℤ,
        (reducedRate A x : ℂ) * Complex.exp (Complex.I * (∑ i : Fin d, (x i : ℝ) * θ i)) := by
  have hsin_zero : ∑' x : Fin d → ℤ,
      reducedRate A x * Real.sin (∑ i : Fin d, (x i : ℝ) * θ i) = 0 := by
    have hneg_eq : (∑' x : Fin d → ℤ,
        reducedRate A x * Real.sin (∑ i : Fin d, (x i : ℝ) * θ i)) =
        ∑' x : Fin d → ℤ,
          -(reducedRate A x * Real.sin (∑ i : Fin d, (x i : ℝ) * θ i)) := by
      rw [← (Equiv.neg (Fin d → ℤ)).tsum_eq
        (fun x ↦ reducedRate A x * Real.sin (∑ i : Fin d, (x i : ℝ) * θ i))]
      refine tsum_congr fun x ↦ ?_
      have hdot : (∑ i : Fin d, (((Equiv.neg (Fin d → ℤ) x) i : ℤ) : ℝ) * θ i) =
          -(∑ i : Fin d, (x i : ℝ) * θ i) := by
        simp [neg_mul, Finset.sum_neg_distrib]
      have hneg_rate : reducedRate A (Equiv.neg (Fin d → ℤ) x) = reducedRate A x :=
        reducedRate_neg hA x
      rw [hneg_rate, hdot, Real.sin_neg, mul_neg]
    rw [tsum_neg] at hneg_eq
    linarith
  have hcos := summable_reducedRate_mul_cos hA θ
  have hsin := summable_reducedRate_mul_sin hA θ
  have hre_sum : Summable (fun x : Fin d → ℤ ↦
      ((reducedRate A x * Real.cos (∑ i : Fin d, (x i : ℝ) * θ i) : ℝ) : ℂ)) :=
    Complex.summable_ofReal.mpr hcos
  have him_sum : Summable (fun x : Fin d → ℤ ↦
      ((reducedRate A x * Real.sin (∑ i : Fin d, (x i : ℝ) * θ i) : ℝ) : ℂ) * Complex.I) :=
    (Complex.summable_ofReal.mpr hsin).mul_right Complex.I
  have hsplit : (∑' x : Fin d → ℤ,
      (reducedRate A x : ℂ) * Complex.exp (Complex.I * (∑ i : Fin d, (x i : ℝ) * θ i))) =
      (∑' x : Fin d → ℤ,
        ((reducedRate A x * Real.cos (∑ i : Fin d, (x i : ℝ) * θ i) : ℝ) : ℂ)) +
      (∑' x : Fin d → ℤ,
        ((reducedRate A x * Real.sin (∑ i : Fin d, (x i : ℝ) * θ i) : ℝ) : ℂ) * Complex.I) := by
    rw [← hre_sum.tsum_add him_sum]
    refine tsum_congr fun x ↦ ?_
    rw [mul_comm Complex.I _, Complex.exp_mul_I]
    push_cast
    ring
  rw [fourierSymbol_eq_tsum_cos hA θ, hsplit]
  rw [tsum_mul_right, ← Complex.ofReal_tsum, ← Complex.ofReal_tsum, hsin_zero]
  simp

lemma continuous_fourierSymbol {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) :
    Continuous (fourierSymbol A) := by
  refine continuous_tsum (u := fun x : Fin d → ℤ ↦ 2 * |reducedRate A x|) ?_ ?_ ?_
  · intro x
    refine continuous_const.mul ((Real.continuous_cos.comp ?_).sub continuous_const)
    exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)
  · exact (summable_abs_reducedRate hA).mul_left 2
  · intro x θ
    rw [Real.norm_eq_abs, abs_mul]
    have hcos : |Real.cos (∑ i : Fin d, (x i : ℝ) * θ i) - 1| ≤ 2 := by
      have h1 := abs_le.mp (Real.abs_cos_le_one (∑ i : Fin d, (x i : ℝ) * θ i))
      rw [abs_le]
      constructor <;> linarith
    calc
      |reducedRate A x| * |Real.cos (∑ i : Fin d, (x i : ℝ) * θ i) - 1| ≤
          |reducedRate A x| * 2 := mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
      _ = 2 * |reducedRate A x| := mul_comm _ _

lemma fourierSymbol_nonpos {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) (θ : Fin d → ℝ) :
    fourierSymbol A θ ≤ 0 := by
  have hsum := summable_fourierTerm hA θ
  rw [fourierSymbol, ← tsum_zero]
  refine hsum.tsum_le_tsum ?_ summable_zero
  intro x
  by_cases hx : x = 0
  · subst hx; simp
  · have ha : 0 ≤ reducedRate A x := reducedRate_nonneg_of_ne hA hx
    have hcos : Real.cos (∑ i : Fin d, (x i : ℝ) * θ i) - 1 ≤ 0 := by
      linarith [Real.cos_le_one (∑ i : Fin d, (x i : ℝ) * θ i)]
    exact mul_nonpos_of_nonneg_of_nonpos ha hcos

lemma neg_two_mul_abs_le_fourierSymbol {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) (θ : Fin d → ℝ) :
    -2 * |reducedRate A 0| ≤ fourierSymbol A θ := by
  classical
  have hsum := summable_fourierTerm hA θ
  have habs := summable_abs_reducedRate hA
  have hdom : Summable (fun x : Fin d → ℤ ↦ if x = 0 then (0 : ℝ) else -2 * |reducedRate A x|) := by
    refine Summable.of_norm_bounded
      (g := fun x ↦ 2 * |reducedRate A x|) (habs.mul_left 2) fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · simp [hx]
  have hdom_eq : ∑' x : Fin d → ℤ, (if x = 0 then (0 : ℝ) else -2 * |reducedRate A x|) =
      -2 * |reducedRate A 0| := by
    have hsplit := (habs.mul_left (-2)).tsum_eq_add_tsum_ite (0 : Fin d → ℤ)
    rw [tsum_mul_left, tsum_abs_reducedRate hA] at hsplit
    linarith
  rw [← hdom_eq]
  refine hdom.tsum_le_tsum (fun x ↦ ?_) hsum
  by_cases hx : x = 0
  · subst hx
    simp
  · have ha : 0 ≤ reducedRate A x := reducedRate_nonneg_of_ne hA hx
    have h1 : -2 ≤ Real.cos (∑ i : Fin d, (x i : ℝ) * θ i) - 1 := by
      linarith [Real.neg_one_le_cos (∑ i : Fin d, (x i : ℝ) * θ i)]
    simp only [hx, ↓reduceIte, abs_of_nonneg ha]
    nlinarith

lemma fourierSymbol_zero {d : ℕ} (A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ) :
    fourierSymbol A 0 = 0 := by
  simp [fourierSymbol]

private lemma cos_dot_eq_one_along_chain {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {θ : Fin d → ℝ}
    (hcos : ∀ x : Fin d → ℤ, x ≠ 0 → 0 < reducedRate A x →
      Real.cos (∑ i : Fin d, (x i : ℝ) * θ i) = 1) :
    ∀ x : Fin d → ℤ, Real.cos (∑ i : Fin d, (x i : ℝ) * θ i) = 1 := by
  have hind : ∀ x y : Fin d → ℤ, IsReachableRate A x y →
      Real.cos (∑ i : Fin d, ((y - x) i : ℝ) * θ i) = 1 := by
    intro x y hxy
    induction hxy with
    | refl => simp
    | @tail b c _ hbc ih =>
      have hpos : 0 < reducedRate A (c - b) := by
        simpa [reducedRate, hA.homogeneous b c] using hbc
      have hne : c - b ≠ 0 := by
        intro h0
        rw [h0] at hpos
        linarith [reducedRate_zero_neg hA]
      have hstep := hcos (c - b) hne hpos
      have hdot : (∑ i : Fin d, ((c - x) i : ℝ) * θ i) =
          (∑ i : Fin d, ((b - x) i : ℝ) * θ i) + (∑ i : Fin d, ((c - b) i : ℝ) * θ i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsub : (c - x) i = (b - x) i + (c - b) i := by simp [sub_eq_add_neg]; ring
        rw [hsub]
        push_cast
        ring
      rw [hdot, Real.cos_add, ih, hstep]
      have hsin1 : Real.sin (∑ i : Fin d, ((b - x) i : ℝ) * θ i) = 0 := by
        have := Real.sin_sq_add_cos_sq (∑ i : Fin d, ((b - x) i : ℝ) * θ i)
        rw [ih, one_pow] at this
        nlinarith
      rw [hsin1]
      ring
  intro x
  simpa using hind 0 x (hA.irreducible 0 x)

/-- Strict negativity of `ϕ_d(θ)` on `[-π, π]^d \ {0}` for irreducible lattice rate matrices. -/
theorem fourierSymbol_neg_of_mem_cube {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) {θ : Fin d → ℝ}
    (hθ : ∀ i : Fin d, θ i ∈ Set.Icc (-Real.pi) Real.pi) (hθ0 : θ ≠ 0) :
    fourierSymbol A θ < 0 := by
  classical
  have hle := fourierSymbol_nonpos hA θ
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hsum := summable_fourierTerm hA θ
  have hterm_nonpos : ∀ x : Fin d → ℤ,
      reducedRate A x * (Real.cos (∑ i : Fin d, (x i : ℝ) * θ i) - 1) ≤ 0 := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · exact mul_nonpos_of_nonneg_of_nonpos (reducedRate_nonneg_of_ne hA hx)
        (by linarith [Real.cos_le_one (∑ i : Fin d, (x i : ℝ) * θ i)])
  have hzero_term : ∀ x : Fin d → ℤ,
      reducedRate A x * (Real.cos (∑ i : Fin d, (x i : ℝ) * θ i) - 1) = 0 := by
    intro x
    by_contra! hne
    have hlt : reducedRate A x * (Real.cos (∑ i : Fin d, (x i : ℝ) * θ i) - 1) < 0 :=
      lt_of_le_of_ne (hterm_nonpos x) hne
    have hsum_lt : fourierSymbol A θ < 0 := by
      rw [fourierSymbol, ← tsum_zero]
      exact hsum.tsum_lt_tsum hterm_nonpos hlt summable_zero
    exact absurd heq hsum_lt.ne
  have hcos1 : ∀ x : Fin d → ℤ, Real.cos (∑ i : Fin d, (x i : ℝ) * θ i) = 1 := by
    refine cos_dot_eq_one_along_chain hA fun x _ hpos ↦ ?_
    have hz := hzero_term x
    rcases mul_eq_zero.mp hz with ha0 | hc0
    · linarith
    · linarith
  apply hθ0
  ext i
  have hi := hcos1 (Pi.single i (1 : ℤ))
  have hdot : (∑ j : Fin d, (((Pi.single i (1 : ℤ) : Fin d → ℤ) j : ℤ) : ℝ) * θ j) = θ i := by
    simp [Pi.single_apply]
  rw [hdot] at hi
  exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos, (hθ i).1])
    (by linarith [Real.pi_pos, (hθ i).2])).mp hi

/-- Dimension monotonicity of the Fourier symbol `ϕ_{d+1}(θ_1, …, θ_d, θ_{d+1}) ≤ ϕ_d(θ_1, …, θ_d)`
for an increasing nested lattice-consistent family of random walks. -/
theorem fourierSymbol_antitone_dim
    {A : (d : ℕ) → (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hinc : IsIncreasingNestedConsistent A) {d : ℕ} (hd : 1 ≤ d)
    (hAd : IsLatticeRateMatrix (A d)) (hAd1 : IsLatticeRateMatrix (A (d + 1)))
    (θ : Fin (d + 1) → ℝ) :
    fourierSymbol (A (d + 1)) θ ≤ fourierSymbol (A d) (Fin.init θ) := by
  classical
  let g : (Fin (d + 1) → ℤ) → ℝ := fun y ↦
    reducedRate (A (d + 1)) y * (Real.cos (∑ i : Fin (d + 1), (y i : ℝ) * θ i) - 1)
  let h : (Fin d → ℤ) → ℝ := fun x ↦
    reducedRate (A d) x * (Real.cos (∑ i : Fin d, (x i : ℝ) * Fin.init θ i) - 1)
  have hg_sum : Summable g := summable_fourierTerm hAd1 θ
  have hh_sum : Summable h := summable_fourierTerm hAd (Fin.init θ)
  have hg_nonpos : ∀ y, g y ≤ 0 := fun y ↦ by
    by_cases hy : y = 0
    · subst hy; simp [g]
    · exact mul_nonpos_of_nonneg_of_nonpos (reducedRate_nonneg_of_ne hAd1 hy)
        (by linarith [Real.cos_le_one (∑ i : Fin (d + 1), (y i : ℝ) * θ i)])
  let f : (Fin d → ℤ) → (Fin (d + 1) → ℤ) := fun x ↦ Fin.snoc x 0
  have hf_inj : Function.Injective f := Fin.snoc_left_injective (α := fun _ ↦ ℤ) 0
  have hcomp_sum : Summable (fun x ↦ g (f x)) := hg_sum.comp_injective hf_inj
  have hdot_snoc : ∀ x : Fin d → ℤ,
      (∑ i : Fin (d + 1), ((Fin.snoc (α := fun _ ↦ ℤ) x (0 : ℤ) i : ℤ) : ℝ) * θ i) =
        ∑ i : Fin d, (x i : ℝ) * Fin.init θ i := by
    intro x
    rw [Fin.sum_univ_castSucc]
    simp [Fin.init]
  have hle_term : ∀ x : Fin d → ℤ, g (f x) ≤ h x := by
    intro x
    by_cases hx : x = 0
    · subst hx
      have hsnoc0 : Fin.snoc (α := fun _ ↦ ℤ) (0 : Fin d → ℤ) 0 = 0 := by
        ext i; cases i using Fin.lastCases <;> simp
      simp [g, h, f, hsnoc0]
    · have hnonpos : Real.cos (∑ i : Fin d, (x i : ℝ) * Fin.init θ i) - 1 ≤ 0 := by
        linarith [Real.cos_le_one (∑ i : Fin d, (x i : ℝ) * Fin.init θ i)]
      have hrate : reducedRate (A d) x ≤ reducedRate (A (d + 1)) (f x) := hinc d hd x hx
      calc
        g (f x) = reducedRate (A (d + 1)) (f x) *
            (Real.cos (∑ i : Fin d, (x i : ℝ) * Fin.init θ i) - 1) := by
          simp only [g, f, hdot_snoc]
        _ ≤ reducedRate (A d) x *
            (Real.cos (∑ i : Fin d, (x i : ℝ) * Fin.init θ i) - 1) :=
          mul_le_mul_of_nonpos_right hrate hnonpos
  calc
    fourierSymbol (A (d + 1)) θ = ∑' y, g y := rfl
    _ ≤ ∑' x, g (f x) := by
      have hneg : ∑' x, (-g (f x)) ≤ ∑' y, (-g y) :=
        hcomp_sum.neg.tsum_le_tsum_of_inj f hf_inj (fun y _ ↦ neg_nonneg.mpr (hg_nonpos y))
          (fun _ ↦ le_rfl) hg_sum.neg
      rw [tsum_neg, tsum_neg] at hneg
      linarith
    _ ≤ ∑' x, h x := hcomp_sum.tsum_le_tsum hle_term hh_sum

end FourierSymbol

/-! ### Quantitative small-frequency bounds on `-ϕ_d(θ)` -/

section SmallFrequencyBounds

private lemma one_sub_cos_ge_quad {t : ℝ} (ht : |t| ≤ Real.pi) :
    (2 / Real.pi ^ 2) * t ^ 2 ≤ 1 - Real.cos t := by
  linarith [Real.cos_le_one_sub_mul_cos_sq ht]

private lemma one_sub_cos_le_half_sq (t : ℝ) :
    1 - Real.cos t ≤ t ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := t)]

private lemma exists_generating_steps {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) (y : Fin d → ℤ) :
    ∃ F : Finset (Fin d → ℤ), (∀ x ∈ F, x ≠ 0 ∧ 0 < reducedRate A x) ∧
      ∃ c : (Fin d → ℤ) → ℤ, y = ∑ x ∈ F, c x • x := by
  classical
  have hreach : ∀ a b : Fin d → ℤ, IsReachableRate A a b →
      ∃ F : Finset (Fin d → ℤ), (∀ x ∈ F, x ≠ 0 ∧ 0 < reducedRate A x) ∧
        ∃ c : (Fin d → ℤ) → ℤ, b - a = ∑ x ∈ F, c x • x := by
    intro a b hab
    induction hab with
    | refl => exact ⟨∅, by simp, fun _ ↦ 0, by simp⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨F, hF, coeff, hsum⟩
      have hpos : 0 < reducedRate A (c - b) := by
        simpa [reducedRate, hA.homogeneous b c] using hbc
      have hne : c - b ≠ 0 := fun h0 ↦ by
        rw [h0] at hpos
        linarith [reducedRate_zero_neg hA]
      refine ⟨insert (c - b) F, fun x hx ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hxF
        · exact ⟨hne, hpos⟩
        · exact hF x hxF
      · by_cases hmem : c - b ∈ F
        · refine ⟨fun x ↦ if x = c - b then coeff x + 1 else coeff x, ?_⟩
          rw [Finset.insert_eq_of_mem hmem]
          have hdecomp : ∑ x ∈ F, (if x = c - b then coeff x + 1 else coeff x) • x =
              (∑ x ∈ F, coeff x • x) + (c - b) := by
            rw [← Finset.sum_erase_add F _ hmem]
            simp only [ite_true, add_smul, one_smul]
            have hrest : ∑ x ∈ F.erase (c - b),
                (if x = c - b then coeff x + 1 else coeff x) • x =
                ∑ x ∈ F.erase (c - b), coeff x • x := by
              refine Finset.sum_congr rfl fun x hx ↦ ?_
              simp [Finset.ne_of_mem_erase hx]
            rw [hrest, ← Finset.sum_erase_add F (fun x ↦ coeff x • x) hmem]
            abel
          rw [hdecomp, ← hsum]
          abel
        · refine ⟨fun x ↦ if x = c - b then 1 else coeff x, ?_⟩
          rw [Finset.sum_insert hmem]
          simp only [ite_true, one_smul]
          have hrest : ∑ x ∈ F, (if x = c - b then 1 else coeff x) • x = ∑ x ∈ F, coeff x • x := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hne' : x ≠ c - b := fun h0 ↦ hmem (h0 ▸ hx)
            simp [hne']
          rw [hrest, ← hsum]
          abel
  simpa using hreach 0 y (hA.irreducible 0 y)

private lemma exists_finite_quad_lower_bound {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) :
    ∃ (F : Finset (Fin d → ℤ)) (r c₀ : ℝ),
      (∀ x ∈ F, x ≠ 0 ∧ 0 < reducedRate A x) ∧ 0 < r ∧ 0 < c₀ ∧
      ∀ θ : Fin d → ℝ, (∀ i, |θ i| ≤ r) →
        c₀ * (∑ i : Fin d, θ i ^ 2) ≤
          ∑ x ∈ F, reducedRate A x * (1 - Real.cos (∑ i : Fin d, (x i : ℝ) * θ i)) := by
  classical
  have hd : 1 ≤ d := hA.one_le_dim
  have hgen : ∀ i : Fin d, ∃ F : Finset (Fin d → ℤ),
      (∀ x ∈ F, x ≠ 0 ∧ 0 < reducedRate A x) ∧
      ∃ c : (Fin d → ℤ) → ℤ, Pi.single i (1 : ℤ) = ∑ x ∈ F, c x • x :=
    fun i ↦ exists_generating_steps hA (Pi.single i 1)
  choose Fi hFi_pos ci hFi_eq using hgen
  let F : Finset (Fin d → ℤ) := Finset.univ.biUnion Fi
  have hF_pos : ∀ x ∈ F, x ≠ 0 ∧ 0 < reducedRate A x := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, -, hxi⟩
    exact hFi_pos i x hxi
  let maxCoord : ℕ := F.sup fun x ↦ Finset.univ.sup fun i : Fin d ↦ (x i).natAbs
  let L : ℝ := 1 + (d : ℝ) * (maxCoord : ℝ)
  have hL_pos : 0 < L := by positivity
  let r : ℝ := Real.pi / L
  have hr_pos : 0 < r := div_pos Real.pi_pos hL_pos
  have hdot_le : ∀ θ : Fin d → ℝ, (∀ i, |θ i| ≤ r) → ∀ x ∈ F,
      |∑ i : Fin d, (x i : ℝ) * θ i| ≤ Real.pi := by
    intro θ hθ x hx
    have hsum_le : ∑ i : Fin d, |(x i : ℝ)| ≤ L := by
      calc
        ∑ i : Fin d, |(x i : ℝ)| ≤ ∑ _i : Fin d, (maxCoord : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 : (x i).natAbs ≤ Finset.univ.sup fun j : Fin d ↦ (x j).natAbs :=
            Finset.le_sup (f := fun j : Fin d ↦ (x j).natAbs) (Finset.mem_univ i)
          have h2 : Finset.univ.sup (fun j : Fin d ↦ (x j).natAbs) ≤ maxCoord :=
            Finset.le_sup (f := fun y ↦ Finset.univ.sup fun j : Fin d ↦ (y j).natAbs) hx
          have h3 : |(x i : ℝ)| = ((x i).natAbs : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [h3]
          exact_mod_cast h1.trans h2
        _ = (d : ℝ) * (maxCoord : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ L := by dsimp [L]; linarith
    calc
      |∑ i : Fin d, (x i : ℝ) * θ i| ≤ ∑ i : Fin d, |(x i : ℝ) * θ i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, |(x i : ℝ)| * |θ i| := by
        refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i : Fin d, |(x i : ℝ)| * r :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hθ i) (abs_nonneg _)
      _ = (∑ i : Fin d, |(x i : ℝ)|) * r := (Finset.sum_mul _ _ _).symm
      _ ≤ L * r := mul_le_mul_of_nonneg_right hsum_le hr_pos.le
      _ = Real.pi := by
        dsimp [r]
        exact mul_div_cancel₀ Real.pi hL_pos.ne'
  let aMin : ℝ := if hF : F.Nonempty then F.inf' hF (fun x ↦ reducedRate A x) else 1
  have haMin_pos : 0 < aMin := by
    by_cases hF : F.Nonempty
    · simp only [aMin, hF, ↓reduceDIte, Finset.lt_inf'_iff]
      intro x hx
      exact (hF_pos x hx).2
    · simp [aMin, hF]
  let coeffSq : ℝ := 1 + ∑ i : Fin d, ∑ x ∈ Fi i, ((ci i x : ℝ) ^ 2)
  have hcoeffSq_pos : 0 < coeffSq := by
    have : 0 ≤ ∑ i : Fin d, ∑ x ∈ Fi i, ((ci i x : ℝ) ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  let c₀ : ℝ := (2 / Real.pi ^ 2) * aMin / coeffSq
  have hc₀_pos : 0 < c₀ := by positivity
  refine ⟨F, r, c₀, hF_pos, hr_pos, hc₀_pos, fun θ hθ ↦ ?_⟩
  have hcoord : ∀ i : Fin d,
      θ i ^ 2 ≤ (∑ x ∈ Fi i, ((ci i x : ℝ) ^ 2)) *
        (∑ x ∈ F, (∑ j : Fin d, (x j : ℝ) * θ j) ^ 2) := by
    intro i
    have hθ_eq : θ i = ∑ x ∈ Fi i, (ci i x : ℝ) * (∑ j : Fin d, (x j : ℝ) * θ j) := by
      have hei : ∑ j : Fin d, (((Pi.single i (1 : ℤ) : Fin d → ℤ) j : ℤ) : ℝ) * θ j = θ i := by
        simp [Pi.single_apply]
      rw [← hei, hFi_eq i]
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hθ_eq]
    calc
      (∑ x ∈ Fi i, (ci i x : ℝ) * (∑ j : Fin d, (x j : ℝ) * θ j)) ^ 2 ≤
          (∑ x ∈ Fi i, (ci i x : ℝ) ^ 2) *
            (∑ x ∈ Fi i, (∑ j : Fin d, (x j : ℝ) * θ j) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (∑ x ∈ Fi i, (ci i x : ℝ) ^ 2) *
            (∑ x ∈ F, (∑ j : Fin d, (x j : ℝ) * θ j) ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
        exact Finset.subset_biUnion_of_mem Fi (Finset.mem_univ i)
  have hsum_theta : ∑ i : Fin d, θ i ^ 2 ≤
      coeffSq * (∑ x ∈ F, (∑ j : Fin d, (x j : ℝ) * θ j) ^ 2) := by
    calc
      ∑ i : Fin d, θ i ^ 2 ≤
          ∑ i : Fin d, (∑ x ∈ Fi i, ((ci i x : ℝ) ^ 2)) *
            (∑ x ∈ F, (∑ j : Fin d, (x j : ℝ) * θ j) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (∑ i : Fin d, ∑ x ∈ Fi i, ((ci i x : ℝ) ^ 2)) *
            (∑ x ∈ F, (∑ j : Fin d, (x j : ℝ) * θ j) ^ 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ coeffSq * (∑ x ∈ F, (∑ j : Fin d, (x j : ℝ) * θ j) ^ 2) := by
        refine mul_le_mul_of_nonneg_right (by linarith)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hcos_sum : (2 / Real.pi ^ 2) * aMin *
      (∑ x ∈ F, (∑ j : Fin d, (x j : ℝ) * θ j) ^ 2) ≤
      ∑ x ∈ F, reducedRate A x * (1 - Real.cos (∑ j : Fin d, (x j : ℝ) * θ j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have ha_ge : aMin ≤ reducedRate A x := by
      have hF : F.Nonempty := ⟨x, hx⟩
      simp only [aMin, hF, ↓reduceDIte]
      exact Finset.inf'_le _ hx
    have h1cos : (2 / Real.pi ^ 2) * (∑ j : Fin d, (x j : ℝ) * θ j) ^ 2 ≤
        1 - Real.cos (∑ j : Fin d, (x j : ℝ) * θ j) :=
      one_sub_cos_ge_quad (hdot_le θ hθ x hx)
    calc
      (2 / Real.pi ^ 2) * aMin * (∑ j : Fin d, (x j : ℝ) * θ j) ^ 2 =
          aMin * ((2 / Real.pi ^ 2) * (∑ j : Fin d, (x j : ℝ) * θ j) ^ 2) := by ring
      _ ≤ reducedRate A x * (1 - Real.cos (∑ j : Fin d, (x j : ℝ) * θ j)) := by
        refine mul_le_mul ha_ge h1cos ?_ (hF_pos x hx).2.le
        exact mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)
  calc
    c₀ * (∑ i : Fin d, θ i ^ 2) ≤
        c₀ * (coeffSq * (∑ x ∈ F, (∑ j : Fin d, (x j : ℝ) * θ j) ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum_theta hc₀_pos.le
    _ = (2 / Real.pi ^ 2) * aMin * (∑ x ∈ F, (∑ j : Fin d, (x j : ℝ) * θ j) ^ 2) := by
      simp only [c₀]
      field_simp [hcoeffSq_pos.ne']
    _ ≤ ∑ x ∈ F, reducedRate A x * (1 - Real.cos (∑ j : Fin d, (x j : ℝ) * θ j)) := hcos_sum

/-- Quantitative quadratic lower bound `-ϕ_d(θ) ≥ c ∑ θ_i²` on `[-π, π]^d`. -/
theorem exists_quad_lower_bound_fourierSymbol {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) :
    ∃ c > 0, ∀ θ : Fin d → ℝ, (∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi) →
      c * (∑ i : Fin d, θ i ^ 2) ≤ -fourierSymbol A θ := by
  classical
  have hd : 1 ≤ d := hA.one_le_dim
  obtain ⟨F, r, c₀, hF_pos, hr_pos, hc₀_pos, hF_lb⟩ := exists_finite_quad_lower_bound hA
  have hneg_phi_eq : ∀ θ : Fin d → ℝ, -fourierSymbol A θ =
      ∑' x : Fin d → ℤ, reducedRate A x * (1 - Real.cos (∑ i : Fin d, (x i : ℝ) * θ i)) := by
    intro θ
    rw [fourierSymbol, ← tsum_neg]
    exact tsum_congr fun x ↦ by ring
  have hfin_le_phi : ∀ θ : Fin d → ℝ,
      ∑ x ∈ F, reducedRate A x * (1 - Real.cos (∑ i : Fin d, (x i : ℝ) * θ i)) ≤
        -fourierSymbol A θ := by
    intro θ
    rw [hneg_phi_eq θ]
    have hsum_neg : Summable (fun x : Fin d → ℤ ↦
        reducedRate A x * (1 - Real.cos (∑ i : Fin d, (x i : ℝ) * θ i))) := by
      convert (summable_fourierTerm hA θ).neg using 1
      ext x; ring
    refine hsum_neg.sum_le_tsum F fun x _ ↦ ?_
    by_cases hx : x = 0
    · subst hx; simp
    · exact mul_nonneg (reducedRate_nonneg_of_ne hA hx)
        (by linarith [Real.cos_le_one (∑ i : Fin d, (x i : ℝ) * θ i)])
  let r' : ℝ := min r Real.pi
  have hr'_pos : 0 < r' := lt_min hr_pos Real.pi_pos
  let K : Set (Fin d → ℝ) :=
    {θ : Fin d → ℝ | (∀ i, θ i ∈ Set.Icc (-Real.pi) Real.pi) ∧ ∃ i, r' ≤ |θ i|}
  have hK_compact : IsCompact K := by
    let cube : Set (Fin d → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-Real.pi) Real.pi
    have hcube_compact : IsCompact cube := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hK_eq : K = cube ∩ ⋃ i : Fin d, {θ : Fin d → ℝ | r' ≤ |θ i|} := by
      ext θ
      simp only [K, cube, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_iUnion]
    have hclosed : IsClosed (⋃ i : Fin d, {θ : Fin d → ℝ | r' ≤ |θ i|}) := by
      refine isClosed_iUnion_of_finite fun i ↦ ?_
      exact isClosed_le continuous_const ((continuous_apply i).abs)
    rw [hK_eq]
    exact hcube_compact.inter_right hclosed
  by_cases hK_ne : K.Nonempty
  · have hcont_neg : Continuous (fun θ : Fin d → ℝ ↦ -fourierSymbol A θ) :=
      (continuous_fourierSymbol hA).neg
    obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ := hK_compact.exists_isMinOn hK_ne hcont_neg.continuousOn
    have hθ₀_ne : θ₀ ≠ 0 := by
      intro h0
      rcases hθ₀_mem.2 with ⟨i, hi⟩
      rw [h0] at hi
      simp at hi
      linarith
    have hm_pos : 0 < -fourierSymbol A θ₀ :=
      neg_pos.mpr (fourierSymbol_neg_of_mem_cube hA hθ₀_mem.1 hθ₀_ne)
    let c₁ : ℝ := (-fourierSymbol A θ₀) / ((d : ℝ) * Real.pi ^ 2)
    have hc₁_pos : 0 < c₁ := by
      have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
      have hpi_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      positivity
    refine ⟨min c₀ c₁, lt_min hc₀_pos hc₁_pos, fun θ hθ ↦ ?_⟩
    by_cases hsmall : ∀ i, |θ i| ≤ r'
    · calc
        min c₀ c₁ * (∑ i : Fin d, θ i ^ 2) ≤ c₀ * (∑ i : Fin d, θ i ^ 2) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ ≤ ∑ x ∈ F, reducedRate A x * (1 - Real.cos (∑ i : Fin d, (x i : ℝ) * θ i)) :=
          hF_lb θ fun i ↦ (hsmall i).trans (min_le_left _ _)
        _ ≤ -fourierSymbol A θ := hfin_le_phi θ
    · push Not at hsmall
      rcases hsmall with ⟨i₀, hi₀⟩
      have hθK : θ ∈ K := ⟨hθ, i₀, hi₀.le⟩
      have hsum_le : ∑ i : Fin d, θ i ^ 2 ≤ (d : ℝ) * Real.pi ^ 2 := by
        calc
          ∑ i : Fin d, θ i ^ 2 ≤ ∑ _i : Fin d, Real.pi ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hmem := hθ i
            have habs : |θ i| ≤ Real.pi := abs_le.mpr ⟨hmem.1, hmem.2⟩
            exact sq_le_sq.mpr (by simpa [abs_of_pos Real.pi_pos] using habs)
          _ = (d : ℝ) * Real.pi ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc
        min c₀ c₁ * (∑ i : Fin d, θ i ^ 2) ≤ c₁ * (∑ i : Fin d, θ i ^ 2) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ ≤ c₁ * ((d : ℝ) * Real.pi ^ 2) := mul_le_mul_of_nonneg_left hsum_le hc₁_pos.le
        _ = -fourierSymbol A θ₀ := by
          simp only [c₁]
          have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
          field_simp [hd_pos.ne', Real.pi_pos.ne']
        _ ≤ -fourierSymbol A θ := hθ₀_min hθK
  · refine ⟨c₀, hc₀_pos, fun θ hθ ↦ ?_⟩
    have hsmall : ∀ i, |θ i| ≤ r' := by
      intro i
      by_contra! hi
      exact hK_ne ⟨θ, hθ, i, hi.le⟩
    calc
      c₀ * (∑ i : Fin d, θ i ^ 2) ≤
          ∑ x ∈ F, reducedRate A x * (1 - Real.cos (∑ i : Fin d, (x i : ℝ) * θ i)) :=
        hF_lb θ fun i ↦ (hsmall i).trans (min_le_left _ _)
      _ ≤ -fourierSymbol A θ := hfin_le_phi θ

/-- Quadratic upper bound `-ϕ_d(θ) ≤ C ∑ θ_i²` under finite jump variance. -/
theorem fourierSymbol_le_of_hasFiniteJumpVariance {d : ℕ} {A : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hA : IsLatticeRateMatrix A) (hvar : HasFiniteJumpVariance A) :
    ∃ C > 0, ∀ θ : Fin d → ℝ, -fourierSymbol A θ ≤ C * (∑ i : Fin d, θ i ^ 2) := by
  classical
  let σ2 : ℝ := ∑' x : Fin d → ℤ, (∑ i : Fin d, (x i : ℝ) ^ 2) * reducedRate A x
  have hterm_nonneg : ∀ x : Fin d → ℤ, 0 ≤ (∑ i : Fin d, (x i : ℝ) ^ 2) * reducedRate A x := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (reducedRate_nonneg_of_ne hA hx)
  have hσ2_nonneg : 0 ≤ σ2 := tsum_nonneg hterm_nonneg
  refine ⟨σ2 / 2 + 1, by linarith, fun θ ↦ ?_⟩
  have hneg_phi : -fourierSymbol A θ =
      ∑' x : Fin d → ℤ, reducedRate A x * (1 - Real.cos (∑ i : Fin d, (x i : ℝ) * θ i)) := by
    rw [fourierSymbol, ← tsum_neg]
    refine tsum_congr fun x ↦ ?_
    ring
  have hterm_le : ∀ x : Fin d → ℤ,
      reducedRate A x * (1 - Real.cos (∑ i : Fin d, (x i : ℝ) * θ i)) ≤
        ((∑ i : Fin d, (x i : ℝ) ^ 2) * reducedRate A x / 2) * (∑ i : Fin d, θ i ^ 2) := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · have ha : 0 ≤ reducedRate A x := reducedRate_nonneg_of_ne hA hx
      have h1 : 1 - Real.cos (∑ i : Fin d, (x i : ℝ) * θ i) ≤
          (∑ i : Fin d, (x i : ℝ) * θ i) ^ 2 / 2 := one_sub_cos_le_half_sq _
      have hcs : (∑ i : Fin d, (x i : ℝ) * θ i) ^ 2 ≤
          (∑ i : Fin d, (x i : ℝ) ^ 2) * (∑ i : Fin d, θ i ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ (x i : ℝ)) θ
      calc
        reducedRate A x * (1 - Real.cos (∑ i : Fin d, (x i : ℝ) * θ i)) ≤
            reducedRate A x * ((∑ i : Fin d, (x i : ℝ) * θ i) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left h1 ha
        _ ≤ reducedRate A x *
            (((∑ i : Fin d, (x i : ℝ) ^ 2) * (∑ i : Fin d, θ i ^ 2)) / 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcs (by norm_num)) ha
        _ = ((∑ i : Fin d, (x i : ℝ) ^ 2) * reducedRate A x / 2) * (∑ i : Fin d, θ i ^ 2) := by
          ring
  have hsum_neg : Summable (fun x : Fin d → ℤ ↦
      reducedRate A x * (1 - Real.cos (∑ i : Fin d, (x i : ℝ) * θ i))) := by
    convert (summable_fourierTerm hA θ).neg using 1
    ext x; ring
  have hsum_rhs : Summable (fun x : Fin d → ℤ ↦
      ((∑ i : Fin d, (x i : ℝ) ^ 2) * reducedRate A x / 2) * (∑ i : Fin d, θ i ^ 2)) :=
    (hvar.div_const 2).mul_right (∑ i : Fin d, θ i ^ 2)
  calc
    -fourierSymbol A θ =
        ∑' x : Fin d → ℤ, reducedRate A x * (1 - Real.cos (∑ i : Fin d, (x i : ℝ) * θ i)) :=
      hneg_phi
    _ ≤ ∑' x : Fin d → ℤ,
        ((∑ i : Fin d, (x i : ℝ) ^ 2) * reducedRate A x / 2) * (∑ i : Fin d, θ i ^ 2) :=
      hsum_neg.tsum_le_tsum hterm_le hsum_rhs
    _ = (σ2 / 2) * (∑ i : Fin d, θ i ^ 2) := by
      rw [tsum_mul_right, tsum_div_const]
    _ ≤ (σ2 / 2 + 1) * (∑ i : Fin d, θ i ^ 2) := by
      refine mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end SmallFrequencyBounds

end Papers.arxiv_2610_27129

