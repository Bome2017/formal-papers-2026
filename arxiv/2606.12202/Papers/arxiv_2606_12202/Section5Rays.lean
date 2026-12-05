module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Geller, Michal Misiurewicz, "Sparse
   metric spaces and sparse ends", arXiv:2606.12202, https://arxiv.org/abs/2606.12202. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12202.Defs
import all Papers.arxiv_2606_12202.Defs
public import Papers.arxiv_2606_12202.AlphaConnected
public import Papers.arxiv_2606_12202.SparseEnds
public import Papers.arxiv_2606_12202.Section5Examples
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Pairing
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Section 5 Multi-Ray Examples: Examples 5.2, 5.3, and 5.4

This module formalizes the multi-ray constructions in the Euclidean plane $\mathbb{R}^2$ from
Section 5 of William Geller and Michał Misiurewicz, *Sparse metric spaces and sparse ends*
(`arXiv:2606.12202v1`), proved under standard Lean axioms:

* **Multi-ray carrier and Euclidean separation**: `rayPoint`, `multiRaySet`,
  `min_mul_dist_le_dist_smul`, and `exists_radius_not_isAlphaKClose_smul`.
* **Boundary counterexample at $\alpha = 1$ for Example 5.2 (`sparse.tex:1047–1051`)**:
  `twoOppositeRayDirs`, `not_separated_multiRaySet_at_alpha_one`,
  `subsingleton_alphaEnd_twoOppositeRays_alpha_one`, and
  `nonempty_unique_alphaEnd_twoOppositeRays_alpha_one` show that the separation claim and end
  count of Example 5.2 require $0 \le \alpha < 1$.
* **Example 5.2 (`\label{ex2}`, `sparse.tex:1039–1052`)**: `example_5_2_alphaEndEquiv` and
  `example_5_2_ncard_alphaEnd` prove that for $M$ distinct rays in $\mathbb{R}^2$ with exponents
  $q_m \ge 1$ and $0 \le \alpha < 1$, the $\alpha$-ends are in bijection with
  $\{m : (q_m - 1) / q_m \le \alpha\}$.
* **Example 5.3 (`\label{ex3}`, `sparse.tex:1054–1060`)**: `example_5_3_alphaEndInjective` shows
  that for an arbitrary family of rays whose unit directions are pairwise isolated, the active
  indices $\{i : (q_i - 1) / q_i \le \alpha\}$ inject into $\mathcal{E}^\alpha_\infty(X)$.
* **Example 5.4 (`\label{ex4}`, `sparse.tex:1062–1081`)**: `example5_4UnitVec`, `example5_4Exp`,
  `example5_4Set`, `example_5_4_closure_contains_nat_axis`,
  `example_5_4_individual_ray_isEmpty_zeroEnd`, and `example_5_4_nonempty_zeroEnd` construct
  infinitely many rays with $q_m > 1$ whose individual $0$-end spaces are empty, yet whose union
  accumulates along $\{(k, 0) : k \ge 2\}$ and therefore admits a $0$-end.
-/

public section

namespace Papers.arxiv_2606_12202

open Set Filter Topology

/-! ### Part 1: Multi-Ray Carrier and Euclidean Separation -/

/-- The $n$-th point $n^q u$ on the ray in $\mathbb{R}^2$ with unit direction $u$ and exponent
$q$ (`sparse.tex:1043–1045`). -/
noncomputable def rayPoint (u : EuclideanSpace ℝ (Fin 2)) (q : ℝ) (n : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  ((n : ℝ) ^ q) • u

theorem rayPoint_def (u : EuclideanSpace ℝ (Fin 2)) (q : ℝ) (n : ℕ) :
    rayPoint u q n = ((n : ℝ) ^ q) • u := by
  rfl

/-- The union $\bigcup_i \{n^{q_i} u_i : n \in \mathbb{N}\} \subset \mathbb{R}^2$ of power rays
emanating from the origin (`sparse.tex:1040–1045, 1055–1065`). -/
noncomputable def multiRaySet {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 2)) (q : ι → ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ i, range (rayPoint (u i) (q i))

theorem multiRaySet_def {ι : Type*} (u : ι → EuclideanSpace ℝ (Fin 2)) (q : ι → ℝ) :
    multiRaySet u q = ⋃ i, range (rayPoint (u i) (q i)) := by
  rfl

@[simp]
theorem mem_multiRaySet_iff {ι : Type*} {u : ι → EuclideanSpace ℝ (Fin 2)} {q : ι → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ multiRaySet u q ↔ ∃ (i : ι) (n : ℕ), rayPoint (u i) (q i) n = x := by
  simp [multiRaySet_def]

/-- Euclidean separation inequality for points on rays from the origin: for unit vectors
$u_1, u_2 \in \mathbb{R}^2$ and radii $r_1, r_2 \ge 0$,
$\min(r_1, r_2) \cdot d(u_1, u_2) \le d(r_1 u_1, r_2 u_2)$. -/
theorem min_mul_dist_le_dist_smul {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    min r₁ r₂ * dist u₁ u₂ ≤ dist (r₁ • u₁) (r₂ • u₂) := by
  have hmin : 0 ≤ min r₁ r₂ := le_min hr₁ hr₂
  have hsq_u : ‖u₁ - u₂‖ ^ 2 = 2 - 2 * inner ℝ u₁ u₂ := by
    rw [norm_sub_sq_real, hu₁, hu₂]
    ring
  have hsq_ru : ‖r₁ • u₁ - r₂ • u₂‖ ^ 2 =
      (r₁ - r₂) ^ 2 + r₁ * r₂ * ‖u₁ - u₂‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, hu₁, hu₂,
      Real.norm_of_nonneg hr₁, Real.norm_of_nonneg hr₂, mul_one, mul_one,
      inner_smul_left, inner_smul_right, hsq_u]
    simp only [conj_trivial]
    ring
  have hmin_sq : (min r₁ r₂) ^ 2 ≤ r₁ * r₂ := by
    rw [sq]
    exact mul_le_mul (min_le_left r₁ r₂) (min_le_right r₁ r₂) hmin hr₁
  have hsq_le : (min r₁ r₂ * dist u₁ u₂) ^ 2 ≤ (dist (r₁ • u₁) (r₂ • u₂)) ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, mul_pow, hsq_ru]
    have hmul : (min r₁ r₂) ^ 2 * ‖u₁ - u₂‖ ^ 2 ≤ r₁ * r₂ * ‖u₁ - u₂‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hmin_sq (sq_nonneg _)
    have hdiff : 0 ≤ (r₁ - r₂) ^ 2 := sq_nonneg _
    linarith
  have hle_abs : |min r₁ r₂ * dist u₁ u₂| ≤ |dist (r₁ • u₁) (r₂ • u₂)| :=
    sq_le_sq.mp hsq_le
  rwa [abs_of_nonneg (mul_nonneg hmin dist_nonneg), abs_of_nonneg dist_nonneg] at hle_abs

/-- Ray separation outside a large ball for $0 \le \alpha < 1$ (`sparse.tex:1047–1048`): for any
angular separation $c > 0$ and scale $K > 0$, there exists $R > 0$ such that no two points
$r_1 u_1, r_2 u_2$ with $\|u_i\| = 1$, $d(u_1, u_2) \ge c$, and $r_1, r_2 \ge R$ are
$(\alpha, K)$-close relative to $0$. -/
theorem exists_radius_not_isAlphaKClose_smul {c K α : ℝ}
    (hc : 0 < c) (hK : 0 < K) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ R > (0 : ℝ), ∀ {u₁ u₂ : EuclideanSpace ℝ (Fin 2)},
      ‖u₁‖ = 1 → ‖u₂‖ = 1 → c ≤ dist u₁ u₂ →
      ∀ {r₁ r₂ : ℝ}, R ≤ r₁ → R ≤ r₂ →
        ¬IsAlphaKClose (0 : EuclideanSpace ℝ (Fin 2)) α K (r₁ • u₁) (r₂ • u₂) := by
  set β : ℝ := 1 - α
  have hβ : 0 < β := sub_pos.mpr hα1
  set R : ℝ := max 1 ((2 * K / c) ^ (1 / β) + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR : 0 < R := zero_lt_one.trans_le hR1
  refine ⟨R, hR, fun {u₁ u₂} hu₁ hu₂ hdist {r₁ r₂} hr₁ hr₂ hclose ↦ ?_⟩
  have hr₁_nonneg : 0 ≤ r₁ := hR.le.trans hr₁
  have hr₂_nonneg : 0 ≤ r₂ := hR.le.trans hr₂
  set m : ℝ := min r₁ r₂
  have hm_ge_R : R ≤ m := le_min hr₁ hr₂
  have hm1 : 1 ≤ m := hR1.trans hm_ge_R
  have hm_pos : 0 < m := zero_lt_one.trans_le hm1
  have hm_gt : (2 * K / c) ^ (1 / β) < m := by
    have h1 : (2 * K / c) ^ (1 / β) + 1 ≤ R := le_max_right _ _
    linarith
  have hpow_gt : 2 * K / c < m ^ β := by
    have hbase : 0 ≤ 2 * K / c := by positivity
    have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg hbase (1 / β)) hm_gt hβ
    rwa [← Real.rpow_mul hbase, one_div_mul_cancel hβ.ne', Real.rpow_one] at h1
  have hmul_gt : 2 * K < c * m ^ β := by
    have h1 : 2 * K < m ^ β * c := (div_lt_iff₀ hc).mp hpow_gt
    linarith
  have hmα_ge1 : 1 ≤ m ^ α := Real.one_le_rpow hm1 hα0
  have hmα_pos : 0 < m ^ α := zero_lt_one.trans_le hmα_ge1
  have hm_split : m ^ β * m ^ α = m := by
    rw [← Real.rpow_add hm_pos]
    have : β + α = 1 := by dsimp [β]; ring
    rw [this, Real.rpow_one]
  have hsep : c * m ≤ dist (r₁ • u₁) (r₂ • u₂) := by
    have h1 := min_mul_dist_le_dist_smul hu₁ hu₂ hr₁_nonneg hr₂_nonneg
    have h2 : m * c ≤ m * dist u₁ u₂ := mul_le_mul_of_nonneg_left hdist hm_pos.le
    linarith
  have hd₁ : dist (r₁ • u₁) (0 : EuclideanSpace ℝ (Fin 2)) = r₁ := by
    rw [dist_zero_right, norm_smul, hu₁, mul_one, Real.norm_of_nonneg hr₁_nonneg]
  have hd₂ : dist (r₂ • u₂) (0 : EuclideanSpace ℝ (Fin 2)) = r₂ := by
    rw [dist_zero_right, norm_smul, hu₂, mul_one, Real.norm_of_nonneg hr₂_nonneg]
  rw [isAlphaKClose_iff, hd₁, hd₂] at hclose
  have h2K_lt : 2 * K * m ^ α < c * m := by
    have h1 : (2 * K) * m ^ α < (c * m ^ β) * m ^ α :=
      mul_lt_mul_of_pos_right hmul_gt hmα_pos
    have h2 : (c * m ^ β) * m ^ α = c * m := by rw [mul_assoc, hm_split]
    linarith
  have hK_le : K ≤ K * m ^ α := by
    simpa using mul_le_mul_of_nonneg_left hmα_ge1 hK.le
  change dist (r₁ • u₁) (r₂ • u₂) ≤ K * m ^ α + K at hclose
  linarith

/-! ### Private Helpers for Single-Ray Transport, Chaining, and Isolation -/

private theorem dist_rayPoint_zero {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (q : ℝ) (n : ℕ) :
    dist (rayPoint u q n) (0 : EuclideanSpace ℝ (Fin 2)) = (n : ℝ) ^ q := by
  rw [rayPoint_def, dist_zero_right, norm_smul, hu, mul_one,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) q)]

private theorem dist_smul_smul_of_norm_one {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (t₁ t₂ : ℝ) :
    dist (t₁ • u) (t₂ • u) = dist t₁ t₂ := by
  rw [dist_eq_norm, ← sub_smul, norm_smul, hu, mul_one, Real.norm_eq_abs, Real.dist_eq]

private theorem isQuasiIsometricEmbedding_rayEmbed {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    Metric.IsQuasiIsometricEmbedding 1 0 (fun t : ℝ ↦ t • u) := by
  rw [Metric.isQuasiIsometricEmbedding_iff]
  refine ⟨le_rfl, le_rfl, fun t₁ t₂ ↦ ?_⟩
  rw [dist_smul_smul_of_norm_one hu t₁ t₂]
  simp

private theorem image_powerRaySet_rayEmbed (u : EuclideanSpace ℝ (Fin 2)) (q : ℝ) :
    (fun t : ℝ ↦ t • u) '' powerRaySet q = range (rayPoint u q) := by
  ext x
  simp [powerRaySet_def, rayPoint_def]

private theorem isAlphaKChained_of_le_aux {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {α K : ℝ} {S : Set X} {a : ℕ → X} {m n : ℕ} (hmn : m ≤ n)
    (hmem : ∀ k, m ≤ k → k ≤ n → a k ∈ S)
    (hstep : ∀ k, m ≤ k → k < n → IsAlphaKClose x₀ α K (a k) (a (k + 1))) :
    IsAlphaKChained x₀ α K S (a m) (a n) := by
  induction n, hmn using Nat.le_induction with
  | base => exact IsAlphaKChained.refl (hmem m le_rfl le_rfl)
  | succ k hmk ih =>
    have ih' : IsAlphaKChained x₀ α K S (a m) (a k) :=
      ih (fun j hmj hjk ↦ hmem j hmj (hjk.trans (Nat.le_succ k)))
        (fun j hmj hjk ↦ hstep j hmj (lt_of_lt_of_le hjk (Nat.le_succ k)))
    have hlast : IsAlphaKChained x₀ α K S (a k) (a (k + 1)) := by
      rw [isAlphaKChained_iff]
      exact ⟨hmem k hmk (Nat.le_succ k), hmem (k + 1) (hmk.trans (Nat.le_succ k)) le_rfl,
        Relation.ReflTransGen.single
          ⟨hmem k hmk (Nat.le_succ k), hmem (k + 1) (hmk.trans (Nat.le_succ k)) le_rfl,
            hstep k hmk (Nat.lt_succ_self k)⟩⟩
    exact ih'.trans hlast

private theorem isAlphaKConnected_range_of_forall_succ_aux {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {α K : ℝ} {a : ℕ → X}
    (hstep : ∀ k, IsAlphaKClose x₀ α K (a k) (a (k + 1))) :
    IsAlphaKConnected x₀ α K (range a) := by
  rw [isAlphaKConnected_iff]
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
  rcases le_total m n with hmn | hnm
  · exact isAlphaKChained_of_le_aux hmn (fun k _ _ ↦ mem_range_self k) (fun k _ _ ↦ hstep k)
  · exact (isAlphaKChained_of_le_aux hnm (fun k _ _ ↦ mem_range_self k)
      (fun k _ _ ↦ hstep k)).symm

private theorem isAlphaKClose_rayPoint_succ_of_le {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {q α : ℝ} (hq : 1 ≤ q) (hα : (q - 1) / q ≤ α) (n : ℕ) :
    IsAlphaKClose (0 : EuclideanSpace ℝ (Fin 2)) α (q * 2 ^ q)
      (rayPoint u q n) (rayPoint u q (n + 1)) := by
  have h := isAlphaKClose_powerRaySet_succ_of_le hq hα n
  rw [isAlphaKClose_iff] at h ⊢
  rw [rayPoint_def, rayPoint_def, dist_smul_smul_of_norm_one hu]
  have hd0 : dist (((n : ℝ) ^ q) • u) (0 : EuclideanSpace ℝ (Fin 2)) =
      dist ((n : ℝ) ^ q) 0 := by
    rw [dist_zero_right, norm_smul, hu, mul_one, Real.norm_eq_abs, Real.dist_eq, sub_zero]
  have hd1 : dist ((((n + 1 : ℕ) : ℝ) ^ q) • u) (0 : EuclideanSpace ℝ (Fin 2)) =
      dist (((n + 1 : ℕ) : ℝ) ^ q) 0 := by
    rw [dist_zero_right, norm_smul, hu, mul_one, Real.norm_eq_abs, Real.dist_eq, sub_zero]
  rwa [hd0, hd1]

private theorem isAlphaKChained_ray_outside_ball_of_le {u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) {q α R : ℝ} (hq : 1 ≤ q) (hα : (q - 1) / q ≤ α)
    {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ range (rayPoint u q) \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)
    (hy : y ∈ range (rayPoint u q) \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) :
    IsAlphaKChained (0 : EuclideanSpace ℝ (Fin 2)) α (q * 2 ^ q)
      (range (rayPoint u q) \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R) x y := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  rcases hx with ⟨⟨i, rfl⟩, hi_out⟩
  rcases hy with ⟨⟨j, rfl⟩, hj_out⟩
  rw [Metric.mem_ball, dist_rayPoint_zero hu, not_lt] at hi_out hj_out
  have hmem : ∀ k, min i j ≤ k →
      rayPoint u q k ∈ range (rayPoint u q) \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
    intro k hk
    refine ⟨mem_range_self k, ?_⟩
    rw [Metric.mem_ball, dist_rayPoint_zero hu, not_lt]
    rcases min_cases i j with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin] at hk
      exact hi_out.trans (Real.rpow_le_rpow (Nat.cast_nonneg i) (Nat.cast_le.mpr hk) hq0)
    · rw [hmin] at hk
      exact hj_out.trans (Real.rpow_le_rpow (Nat.cast_nonneg j) (Nat.cast_le.mpr hk) hq0)
  rcases le_total i j with hij | hji
  · exact isAlphaKChained_of_le_aux hij
      (fun k hik _ ↦ hmem k ((min_le_left i j).trans hik))
      (fun k _ _ ↦ isAlphaKClose_rayPoint_succ_of_le hu hq hα k)
  · exact (isAlphaKChained_of_le_aux hji
      (fun k hjk _ ↦ hmem k ((min_le_right i j).trans hjk))
      (fun k _ _ ↦ isAlphaKClose_rayPoint_succ_of_le hu hq hα k)).symm

private theorem rpow_sub_one_le_succ_rpow_sub_aux {q x : ℝ} (hq : 1 ≤ q) (hx : 0 < x) :
    x ^ (q - 1) ≤ (x + 1) ^ q - x ^ q := by
  have hx1 : 0 < x + 1 := by linarith
  have h1 : x ^ (q - 1) ≤ (x + 1) ^ (q - 1) :=
    Real.rpow_le_rpow hx.le (by linarith) (sub_nonneg.mpr hq)
  have h2 : x ^ (q - 1) * (x + 1) ≤ (x + 1) ^ (q - 1) * (x + 1) :=
    mul_le_mul_of_nonneg_right h1 hx1.le
  have h3 : (x + 1) ^ (q - 1) * (x + 1) = (x + 1) ^ q := by
    conv_rhs => rw [← sub_add_cancel q 1, Real.rpow_add hx1, Real.rpow_one]
  have h4 : x ^ (q - 1) * (x + 1) = x ^ q + x ^ (q - 1) := by
    rw [mul_add, mul_one]
    have : x ^ (q - 1) * x = x ^ q := by
      conv_rhs => rw [← sub_add_cancel q 1, Real.rpow_add hx, Real.rpow_one]
    linarith
  linarith

private theorem exists_radius_not_isAlphaKClose_same_ray_of_lt
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {q α K : ℝ} (hq : 1 ≤ q) (hα0 : 0 ≤ α) (hα : α < (q - 1) / q) (hK : 0 < K) :
    ∃ R > (0 : ℝ), ∀ {a b : EuclideanSpace ℝ (Fin 2)},
      a ∈ range (rayPoint u q) \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R →
      b ∈ range (rayPoint u q) \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R →
      a ≠ b → ¬IsAlphaKClose (0 : EuclideanSpace ℝ (Fin 2)) α K a b := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  have hqα_lt : q * α < q - 1 := by
    have := (lt_div_iff₀ hq_pos).mp hα
    linarith
  set δ := q - 1 - q * α
  have hδ : 0 < δ := sub_pos.mpr hqα_lt
  set B := max 1 ((2 * K + 1) ^ (1 / δ) + 1)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hR_pos : 0 < B ^ q := Real.rpow_pos_of_pos (zero_lt_one.trans_le hB1) q
  have hlt_case : ∀ {m n : ℕ},
      rayPoint u q m ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (B ^ q) →
      m < n →
      ¬IsAlphaKClose (0 : EuclideanSpace ℝ (Fin 2)) α K
        (rayPoint u q m) (rayPoint u q n) := by
    intro m n hm_out hmn hclose
    have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    rw [Metric.mem_ball, dist_rayPoint_zero hu, not_lt] at hm_out
    have hBm : B ≤ (m : ℝ) := by
      by_contra hlt
      push Not at hlt
      have : (m : ℝ) ^ q < B ^ q := Real.rpow_lt_rpow hm0 hlt hq_pos
      linarith
    have hm1 : 1 ≤ (m : ℝ) := hB1.trans hBm
    have hm_pos : 0 < (m : ℝ) := zero_lt_one.trans_le hm1
    have hm_gt : (2 * K + 1) ^ (1 / δ) < (m : ℝ) := by
      have : (2 * K + 1) ^ (1 / δ) + 1 ≤ B := le_max_right _ _
      linarith
    have hm1_le_n : ((m + 1 : ℕ) : ℝ) ^ q ≤ (n : ℝ) ^ q :=
      Real.rpow_le_rpow (Nat.cast_nonneg (m + 1)) (Nat.cast_le.mpr hmn) hq_pos.le
    have hdiff_lower : (m : ℝ) ^ (q - 1) ≤ (n : ℝ) ^ q - (m : ℝ) ^ q := by
      have hstep := rpow_sub_one_le_succ_rpow_sub_aux hq hm_pos
      push_cast at hm1_le_n
      linarith
    have hδ_pow : 2 * K + 1 < (m : ℝ) ^ δ := by
      have h2K1 : 0 ≤ 2 * K + 1 := by positivity
      have h1 := Real.rpow_lt_rpow (Real.rpow_nonneg h2K1 (1 / δ)) hm_gt hδ
      rwa [← Real.rpow_mul h2K1, one_div_mul_cancel hδ.ne', Real.rpow_one] at h1
    have hqα_ge1 : 1 ≤ (m : ℝ) ^ (q * α) :=
      Real.one_le_rpow hm1 (mul_nonneg hq_pos.le hα0)
    have hpow_split : (m : ℝ) ^ (q - 1) = (m : ℝ) ^ δ * (m : ℝ) ^ (q * α) := by
      rw [← Real.rpow_add hm_pos]
      congr 1
      dsimp [δ]
      ring
    have hpow_lt : (m : ℝ) ^ q < (n : ℝ) ^ q :=
      Real.rpow_lt_rpow hm0 (Nat.cast_lt.mpr hmn) hq_pos
    rw [isAlphaKClose_iff, dist_rayPoint_zero hu, dist_rayPoint_zero hu,
      min_eq_left hpow_lt.le, ← Real.rpow_mul hm0, rayPoint_def, rayPoint_def,
      dist_smul_smul_of_norm_one hu, Real.dist_eq, abs_sub_comm,
      abs_of_pos (sub_pos.mpr hpow_lt)] at hclose
    have hmul_lt : (2 * K + 1) * (m : ℝ) ^ (q * α) < (m : ℝ) ^ δ * (m : ℝ) ^ (q * α) :=
      mul_lt_mul_of_pos_right hδ_pow (zero_lt_one.trans_le hqα_ge1)
    have hK_le : K ≤ K * (m : ℝ) ^ (q * α) := by
      simpa using mul_le_mul_of_nonneg_left hqα_ge1 hK.le
    linarith
  refine ⟨B ^ q, hR_pos, ?_⟩
  rintro _ _ ⟨⟨m, rfl⟩, hm_out⟩ ⟨⟨n, rfl⟩, hn_out⟩ hne
  have hmn_ne : m ≠ n := fun h ↦ hne (h ▸ rfl)
  rcases lt_or_gt_of_ne hmn_ne with hlt | hgt
  · exact hlt_case hm_out hlt
  · intro hclose
    exact hlt_case hn_out hgt hclose.symm

private theorem eq_of_smul_eq_of_norm_one {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 ≤ r₂)
    (heq : r₁ • u₁ = r₂ • u₂) : u₁ = u₂ := by
  have hnorm : r₁ = r₂ := by
    have h := congrArg norm heq
    rw [norm_smul, norm_smul, hu₁, hu₂, mul_one, mul_one,
      Real.norm_of_nonneg hr₁.le, Real.norm_of_nonneg hr₂] at h
    exact h
  subst hnorm
  exact smul_right_injective (EuclideanSpace ℝ (Fin 2)) hr₁.ne' heq

private theorem mem_isolated_ray_of_isAlphaKChained {ι : Type*}
    {u : ι → EuclideanSpace ℝ (Fin 2)} (hu_norm : ∀ i, ‖u i‖ = 1)
    {q : ι → ℝ} {i : ι} {δ K α R R' : ℝ} (hRR' : R ≤ R')
    (hiso : ∀ j, j ≠ i → δ ≤ dist (u i) (u j))
    (hsep : ∀ {u₁ u₂ : EuclideanSpace ℝ (Fin 2)},
      ‖u₁‖ = 1 → ‖u₂‖ = 1 → δ ≤ dist u₁ u₂ →
      ∀ {r₁ r₂ : ℝ}, R ≤ r₁ → R ≤ r₂ →
        ¬IsAlphaKClose (0 : EuclideanSpace ℝ (Fin 2)) α K (r₁ • u₁) (r₂ • u₂))
    {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ range (rayPoint (u i) (q i)))
    (hch : IsAlphaKChained (0 : EuclideanSpace ℝ (Fin 2)) α K
      (multiRaySet u q \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R') a b) :
    b ∈ range (rayPoint (u i) (q i)) := by
  have hrel := (isAlphaKChained_iff.mp hch).2.2
  clear hch
  induction hrel with
  | refl => exact ha
  | @tail x y _ hxy ih =>
    rcases ih with ⟨m, rfl⟩
    rcases hxy with ⟨hx_mem, hy_mem, hclose⟩
    rcases hy_mem with ⟨hy_multi, hy_out⟩
    rcases mem_multiRaySet_iff.mp hy_multi with ⟨j, n, rfl⟩
    by_cases hji : j = i
    · subst hji; exact mem_range_self n
    · exfalso
      have hx_out := hx_mem.2
      rw [Metric.mem_ball, dist_rayPoint_zero (hu_norm i), not_lt] at hx_out
      rw [Metric.mem_ball, dist_rayPoint_zero (hu_norm j), not_lt] at hy_out
      exact hsep (hu_norm i) (hu_norm j) (hiso j hji)
        (hRR'.trans hx_out) (hRR'.trans hy_out) hclose

private theorem not_eventually_const_of_isAlphaKQuasiRay {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {α K : ℝ} {S : Set X} {x : ℕ → X}
    (hx : IsAlphaKQuasiRay x₀ α K S x) {N : ℕ} (hconst : ∀ n ≥ N, x n = x N) : False := by
  rw [isAlphaKQuasiRay_def] at hx
  rcases hx with ⟨_, _, _, _, K', L, C, hK', hL, _, hqi⟩
  obtain ⟨M, hM⟩ := exists_nat_gt ((realAlphaKRay α K' N + L * (C + 1)) / K')
  set n := max N M
  have hnN : N ≤ n := le_max_left N M
  have hnM : M ≤ n := le_max_right N M
  have hdist0 : dist (x N) (x n) = 0 := by rw [hconst n hnN, dist_self]
  have hqi_n := (hqi N n).1
  rw [hdist0] at hqi_n
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have h1 : L⁻¹ * dist (realAlphaKRay α K' N) (realAlphaKRay α K' n) ≤ C := by linarith
  have h2 : L * (L⁻¹ * dist (realAlphaKRay α K' N) (realAlphaKRay α K' n)) ≤ L * C :=
    mul_le_mul_of_nonneg_left h1 hLpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul] at h2
  have hle_ray : realAlphaKRay α K' N ≤ realAlphaKRay α K' n :=
    (realAlphaKRay_strictMono hK').monotone hnN
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle_ray)] at h2
  have h3 : (M : ℝ) * K' ≤ realAlphaKRay α K' n :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnM) hK'.le).trans
      (mul_le_realAlphaKRay hK'.le n)
  have h4 : realAlphaKRay α K' N + L * (C + 1) < (M : ℝ) * K' := (div_lt_iff₀ hK').mp hM
  linarith

private theorem eq_of_isAlphaKChained_in_isolated_ray {ι : Type*}
    {u : ι → EuclideanSpace ℝ (Fin 2)} (hu_norm : ∀ i, ‖u i‖ = 1)
    {q : ι → ℝ} {i : ι} {δ K α R_iso R_same R' : ℝ}
    (hR_iso_le : R_iso ≤ R') (hR_same_le : R_same ≤ R')
    (hiso : ∀ j, j ≠ i → δ ≤ dist (u i) (u j))
    (hsep : ∀ {u₁ u₂ : EuclideanSpace ℝ (Fin 2)},
      ‖u₁‖ = 1 → ‖u₂‖ = 1 → δ ≤ dist u₁ u₂ →
      ∀ {r₁ r₂ : ℝ}, R_iso ≤ r₁ → R_iso ≤ r₂ →
        ¬IsAlphaKClose (0 : EuclideanSpace ℝ (Fin 2)) α K (r₁ • u₁) (r₂ • u₂))
    (hno_same : ∀ {a b : EuclideanSpace ℝ (Fin 2)},
      a ∈ range (rayPoint (u i) (q i)) \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R_same →
      b ∈ range (rayPoint (u i) (q i)) \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R_same →
      a ≠ b → ¬IsAlphaKClose (0 : EuclideanSpace ℝ (Fin 2)) α K a b)
    {a b : EuclideanSpace ℝ (Fin 2)}
    (ha : a ∈ range (rayPoint (u i) (q i)))
    (hch : IsAlphaKChained (0 : EuclideanSpace ℝ (Fin 2)) α K
      (multiRaySet u q \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R') a b) :
    a = b := by
  have hrel := (isAlphaKChained_iff.mp hch).2.2
  clear hch
  induction hrel with
  | refl => rfl
  | @tail x y _ hxy ih =>
    subst ih
    rcases hxy with ⟨hx_mem, hy_mem, hclose⟩
    have hy_in_ray : y ∈ range (rayPoint (u i) (q i)) := by
      rcases ha with ⟨m, rfl⟩
      rcases mem_multiRaySet_iff.mp hy_mem.1 with ⟨j, n, rfl⟩
      by_cases hji : j = i
      · subst hji; exact mem_range_self n
      · exfalso
        have hx_out := hx_mem.2
        have hy_out := hy_mem.2
        rw [Metric.mem_ball, dist_rayPoint_zero (hu_norm i), not_lt] at hx_out
        rw [Metric.mem_ball, dist_rayPoint_zero (hu_norm j), not_lt] at hy_out
        exact hsep (hu_norm i) (hu_norm j) (hiso j hji)
          (hR_iso_le.trans hx_out) (hR_iso_le.trans hy_out) hclose
    by_contra hne
    have ha_out : a ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R_same := fun h ↦
      hx_mem.2 (Metric.ball_subset_ball hR_same_le h)
    have hy_out : y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R_same := fun h ↦
      hy_mem.2 (Metric.ball_subset_ball hR_same_le h)
    exact hno_same ⟨ha, ha_out⟩ ⟨hy_in_ray, hy_out⟩ hne hclose

private theorem eq_of_isAlphaKChained_of_forall_not_close_aux {X : Type*} [PseudoMetricSpace X]
    {x₀ : X} {α K : ℝ} {T : Set X} {a b : X}
    (hno : ∀ {u v : X}, u ∈ T → v ∈ T → u ≠ v → ¬IsAlphaKClose x₀ α K u v)
    (hch : IsAlphaKChained x₀ α K T a b) : a = b := by
  have hrel := (isAlphaKChained_iff.mp hch).2.2
  clear hch
  induction hrel with
  | refl => rfl
  | @tail c d _ hcd ih =>
    subst ih
    by_contra hne
    exact hno hcd.1 hcd.2.1 hne hcd.2.2

private theorem isEmpty_alphaEnd_ray_of_lt {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {q α : ℝ} (hq : 1 ≤ q) (hα0 : 0 ≤ α) (hα : α < (q - 1) / q) :
    IsEmpty (AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) α (range (rayPoint u q))) := by
  refine ⟨fun e ↦ ?_⟩
  refine Quotient.inductionOn e fun ⟨K, eK⟩ ↦ ?_
  refine Quotient.inductionOn eK fun ⟨x, hx⟩ ↦ ?_
  obtain ⟨R, hR, hno⟩ := exists_radius_not_isAlphaKClose_same_ray_of_lt hu hq hα0 hα K.2
  have hx' := hx
  rw [isAlphaKQuasiRay_def] at hx'
  rcases hx' with ⟨_, hrange, _, htail, _⟩
  obtain ⟨N, hN⟩ := htail R hR
  have hconst : ∀ n ≥ N, x n = x N := by
    intro n hn
    have hch := ((hN n hn).2).mono_set (sdiff_subset_sdiff_left hrange)
    exact (eq_of_isAlphaKChained_of_forall_not_close_aux hno hch).symm
  exact not_eventually_const_of_isAlphaKQuasiRay hx hconst

private theorem exists_ray_quasiRay {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {q α : ℝ} (hq : 1 ≤ q) (hα : (q - 1) / q ≤ α) (hα1 : α ≤ 1)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : range (rayPoint u q) ⊆ S) :
    ∃ (K : {K : ℝ // 0 < K}) (x : AlphaKQuasiRay (0 : EuclideanSpace ℝ (Fin 2)) α K.1 S),
      range x.1 ⊆ range (rayPoint u q) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hα0 : 0 ≤ α := (div_nonneg (sub_nonneg.mpr hq) hq0).trans hα
  set e₀ := (nonempty_unique_alphaEnd_powerRaySet_of_le hq hα hα1).some.default
  obtain ⟨⟨K₀, eK₀⟩, _⟩ := Quotient.exists_rep e₀
  obtain ⟨y, _⟩ := Quotient.exists_rep eK₀
  have hφ := isQuasiIsometricEmbedding_rayEmbed hu
  have hsub_ray : (fun t : ℝ ↦ t • u) '' powerRaySet q ⊆ range (rayPoint u q) := by
    rw [image_powerRaySet_rayEmbed]
  set K : {K : ℝ // 0 < K} :=
    ⟨quasiIsometryAlphaK (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 2)) α K₀.1 1 0 (fun t : ℝ ↦ t • u),
      quasiIsometryAlphaK_pos (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 2)) hφ K₀.2⟩
  set x : AlphaKQuasiRay (0 : EuclideanSpace ℝ (Fin 2)) α K.1 S :=
    ⟨(fun t : ℝ ↦ t • u) ∘ y.1,
      y.2.map_isQuasiIsometricEmbedding (0 : EuclideanSpace ℝ (Fin 2)) hφ hα0 (hsub_ray.trans hS)⟩
  refine ⟨K, x, ?_⟩
  rw [range_comp]
  exact (image_mono y.2.2.1).trans hsub_ray

private noncomputable def canonicalRayEnd {ι : Type*} {u : ι → EuclideanSpace ℝ (Fin 2)}
    (hu_norm : ∀ i, ‖u i‖ = 1) {q : ι → ℝ} (hq : ∀ i, 1 ≤ q i) {α : ℝ}
    (hα1 : α ≤ 1) (i : {i : ι // (q i - 1) / q i ≤ α}) :
    AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) α (multiRaySet u q) :=
  let h := exists_ray_quasiRay (hu_norm i.1) (hq i.1) i.2 hα1
    (subset_iUnion (fun j ↦ range (rayPoint (u j) (q j))) i.1)
  alphaKEndToAlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) α (multiRaySet u q) h.choose
    (Quotient.mk (alphaKQuasiRaySetoid _ α h.choose.1 _) h.choose_spec.choose)

private theorem exists_rep_canonicalRayEnd {ι : Type*} {u : ι → EuclideanSpace ℝ (Fin 2)}
    (hu_norm : ∀ i, ‖u i‖ = 1) {q : ι → ℝ} (hq : ∀ i, 1 ≤ q i) {α : ℝ}
    (hα1 : α ≤ 1) (i : {i : ι // (q i - 1) / q i ≤ α}) :
    ∃ (K : {K : ℝ // 0 < K}) (x : AlphaKQuasiRay (0 : EuclideanSpace ℝ (Fin 2)) α K.1
        (multiRaySet u q)),
      range x.1 ⊆ range (rayPoint (u i.1) (q i.1)) ∧
      canonicalRayEnd hu_norm hq hα1 i =
        alphaKEndToAlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) α (multiRaySet u q) K
          (Quotient.mk (alphaKQuasiRaySetoid _ α K.1 _) x) := by
  let h := exists_ray_quasiRay (hu_norm i.1) (hq i.1) i.2 hα1
    (subset_iUnion (fun j ↦ range (rayPoint (u j) (q j))) i.1)
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec, rfl⟩

/-! ### Part 2: Counterexample at $\alpha = 1$ for Example 5.2 -/

/-- Two opposite unit vectors $(1, 0)$ and $(-1, 0)$ in $\mathbb{R}^2$, used to show that the
separation claim and end count of Example 5.2 fail at $\alpha = 1$ (`sparse.tex:1047–1051`). -/
def twoOppositeRayDirs : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(-1 : ℝ), 0]]

theorem twoOppositeRayDirs_def :
    twoOppositeRayDirs = ![WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(-1 : ℝ), 0]] := by
  rfl

private theorem norm_toLp_fin2 (a b : ℝ) :
    ‖WithLp.toLp 2 ![a, b]‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two]

theorem norm_twoOppositeRayDirs (m : Fin 2) : ‖twoOppositeRayDirs m‖ = 1 := by
  fin_cases m <;> simp [twoOppositeRayDirs_def, norm_toLp_fin2]

theorem injective_twoOppositeRayDirs : Function.Injective twoOppositeRayDirs := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exfalso
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    simp [twoOppositeRayDirs_def] at h0
    norm_num at h0
  · exfalso
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    simp [twoOppositeRayDirs_def] at h0
    norm_num at h0
  · rfl

private theorem dist_twoOppositeRayDirs_01 :
    dist (twoOppositeRayDirs 0) (twoOppositeRayDirs 1) = 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, twoOppositeRayDirs_def, Matrix.cons_val_zero, Matrix.cons_val_one,
    PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  norm_num [Real.sqrt_eq_iff_mul_self_eq]

private theorem isAlphaKClose_twoOppositeRays_same_n (n : ℕ) :
    IsAlphaKClose (0 : EuclideanSpace ℝ (Fin 2)) 1 2
      (rayPoint (twoOppositeRayDirs 0) 1 n) (rayPoint (twoOppositeRayDirs 1) 1 n) := by
  rw [isAlphaKClose_iff, dist_rayPoint_zero (norm_twoOppositeRayDirs 0),
    dist_rayPoint_zero (norm_twoOppositeRayDirs 1), Real.rpow_one, min_self, Real.rpow_one,
    rayPoint_def, rayPoint_def, Real.rpow_one, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (Nat.cast_nonneg n), ← dist_eq_norm, dist_twoOppositeRayDirs_01]
  linarith

/-- **Boundary counterexample at $\alpha = 1$ (`sparse.tex:1047–1051`)**: for opposite rays
$(n, 0)$ and $(-n, 0)$ ($q_0 = q_1 = 1$), no ball $B(0, R)$ separates the two rays at
$(\alpha, K) = (1, 2)$. -/
theorem not_separated_multiRaySet_at_alpha_one {R : ℝ} (hR : 0 < R) :
    ∃ n : ℕ, R ≤ (n : ℝ) ∧
      rayPoint (twoOppositeRayDirs 0) 1 n ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R ∧
      rayPoint (twoOppositeRayDirs 1) 1 n ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R ∧
      IsAlphaKClose (0 : EuclideanSpace ℝ (Fin 2)) 1 2
        (rayPoint (twoOppositeRayDirs 0) 1 n) (rayPoint (twoOppositeRayDirs 1) 1 n) := by
  obtain ⟨n, hn⟩ := exists_nat_ge R
  have hn_pos : 0 < (n : ℝ) := hR.trans_le hn
  refine ⟨n, hn, ?_, ?_, isAlphaKClose_twoOppositeRays_same_n n⟩
  · rw [Metric.mem_ball, rayPoint_def, Real.rpow_one, dist_zero_right, norm_smul,
      norm_twoOppositeRayDirs 0, mul_one, Real.norm_of_nonneg hn_pos.le, not_lt]
    exact hn
  · rw [Metric.mem_ball, rayPoint_def, Real.rpow_one, dist_zero_right, norm_smul,
      norm_twoOppositeRayDirs 1, mul_one, Real.norm_of_nonneg hn_pos.le, not_lt]
    exact hn

/-- At $\alpha = 1$, the union of two opposite unit-speed rays in $\mathbb{R}^2$ has at most one
$1$-end, even though both rays satisfy $(q_m - 1) / q_m = 0 \le 1$. -/
theorem subsingleton_alphaEnd_twoOppositeRays_alpha_one :
    Subsingleton (AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 1
      (multiRaySet twoOppositeRayDirs (fun _ ↦ 1))) := by
  set S := multiRaySet twoOppositeRayDirs (fun _ ↦ 1)
  have hstep_ray : ∀ (m : Fin 2) (n : ℕ),
      IsAlphaKClose (0 : EuclideanSpace ℝ (Fin 2)) 1 2
        (rayPoint (twoOppositeRayDirs m) 1 n) (rayPoint (twoOppositeRayDirs m) 1 (n + 1)) := by
    intro m n
    have h := isAlphaKClose_rayPoint_succ_of_le (norm_twoOppositeRayDirs m)
      (q := 1) (α := 1) le_rfl (by norm_num) n
    simpa [Real.rpow_one] using h
  refine Subsingleton.intro fun e₁ e₂ ↦ ?_
  refine Quotient.inductionOn₂ e₁ e₂ fun ⟨K₁, q₁⟩ ⟨K₂, q₂⟩ ↦ ?_
  refine Quotient.inductionOn₂ q₁ q₂ fun x₁ x₂ ↦ ?_
  apply Quotient.sound
  set L := max (2 : ℝ) (max K₁.1 K₂.1)
  have h2L : (2 : ℝ) ≤ L := le_max_left _ _
  have hK₁L : K₁.1 ≤ L := (le_max_left K₁.1 K₂.1).trans (le_max_right _ _)
  have hK₂L : K₂.1 ≤ L := (le_max_right K₁.1 K₂.1).trans (le_max_right _ _)
  refine ⟨L, hK₁L, hK₂L, ?_⟩
  rw [alphaKQuasiRayEquiv_iff]
  intro R hR
  rw [alphaKQuasiRaySameComponentAt_iff]
  obtain ⟨N₁, hN₁⟩ := x₁.2.2.2.2.1 R hR
  obtain ⟨N₂, hN₂⟩ := x₂.2.2.2.2.1 R hR
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
  have hn₂ : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
  obtain ⟨i₁, k₁, hk₁⟩ := mem_multiRaySet_iff.mp (x₁.2.2.1 (mem_range_self n))
  obtain ⟨i₂, k₂, hk₂⟩ := mem_multiRaySet_iff.mp (x₂.2.2.1 (mem_range_self n))
  have hk₁_out : rayPoint (twoOppositeRayDirs i₁) 1 k₁ ∉
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
    rw [hk₁]; exact (hN₁ n hn₁).1
  have hk₂_out : rayPoint (twoOppositeRayDirs i₂) 1 k₂ ∉
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
    rw [hk₂]; exact (hN₂ n hn₂).1
  rw [Metric.mem_ball, dist_rayPoint_zero (norm_twoOppositeRayDirs i₁), Real.rpow_one,
    not_lt] at hk₁_out
  rw [Metric.mem_ball, dist_rayPoint_zero (norm_twoOppositeRayDirs i₂), Real.rpow_one,
    not_lt] at hk₂_out
  set k := max k₁ k₂
  have hmem_out : ∀ (m : Fin 2) (j : ℕ), R ≤ (j : ℝ) →
      rayPoint (twoOppositeRayDirs m) 1 j ∈
        S \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
    intro m j hj
    refine ⟨mem_multiRaySet_iff.mpr ⟨m, j, rfl⟩, ?_⟩
    rw [Metric.mem_ball, dist_rayPoint_zero (norm_twoOppositeRayDirs m), Real.rpow_one, not_lt]
    exact hj
  have hch₁ : IsAlphaKChained (0 : EuclideanSpace ℝ (Fin 2)) 1 2
      (S \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)
      (rayPoint (twoOppositeRayDirs i₁) 1 k₁) (rayPoint (twoOppositeRayDirs i₁) 1 k) :=
    isAlphaKChained_of_le_aux (le_max_left k₁ k₂)
      (fun j hj _ ↦ hmem_out i₁ j (hk₁_out.trans (Nat.cast_le.mpr hj)))
      (fun j _ _ ↦ hstep_ray i₁ j)
  have hch₂ : IsAlphaKChained (0 : EuclideanSpace ℝ (Fin 2)) 1 2
      (S \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)
      (rayPoint (twoOppositeRayDirs i₂) 1 k₂) (rayPoint (twoOppositeRayDirs i₂) 1 k) :=
    isAlphaKChained_of_le_aux (le_max_right k₁ k₂)
      (fun j hj _ ↦ hmem_out i₂ j (hk₂_out.trans (Nat.cast_le.mpr hj)))
      (fun j _ _ ↦ hstep_ray i₂ j)
  have hjump : IsAlphaKChained (0 : EuclideanSpace ℝ (Fin 2)) 1 2
      (S \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R)
      (rayPoint (twoOppositeRayDirs i₁) 1 k) (rayPoint (twoOppositeRayDirs i₂) 1 k) := by
    have hkR : R ≤ (k : ℝ) := hk₁_out.trans (Nat.cast_le.mpr (le_max_left k₁ k₂))
    fin_cases i₁ <;> fin_cases i₂
    · exact IsAlphaKChained.refl (hmem_out 0 k hkR)
    · rw [isAlphaKChained_iff]
      exact ⟨hmem_out 0 k hkR, hmem_out 1 k hkR,
        Relation.ReflTransGen.single
          ⟨hmem_out 0 k hkR, hmem_out 1 k hkR, isAlphaKClose_twoOppositeRays_same_n k⟩⟩
    · rw [isAlphaKChained_iff]
      exact ⟨hmem_out 1 k hkR, hmem_out 0 k hkR,
        Relation.ReflTransGen.single
          ⟨hmem_out 1 k hkR, hmem_out 0 k hkR, (isAlphaKClose_twoOppositeRays_same_n k).symm⟩⟩
    · exact IsAlphaKChained.refl (hmem_out 1 k hkR)
  rw [← hk₁, ← hk₂]
  exact ((hch₁.trans hjump).trans hch₂.symm).mono_K h2L

/-- At $\alpha = 1$, the union of two opposite unit-speed rays in $\mathbb{R}^2$ has a unique
$1$-end (`Nonempty (Unique ...)`), witnessing that the formula of Example 5.2 requires
$0 \le \alpha < 1$. -/
theorem nonempty_unique_alphaEnd_twoOppositeRays_alpha_one :
    Nonempty (Unique (AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 1
      (multiRaySet twoOppositeRayDirs (fun _ ↦ 1)))) := by
  have hsub := subsingleton_alphaEnd_twoOppositeRays_alpha_one
  have hne : Nonempty (AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 1
      (multiRaySet twoOppositeRayDirs (fun _ ↦ 1))) :=
    ⟨canonicalRayEnd norm_twoOppositeRayDirs (fun _ ↦ le_rfl) le_rfl ⟨0, by norm_num⟩⟩
  obtain ⟨e⟩ := hne
  exact ⟨⟨⟨e⟩, fun y ↦ hsub.elim y e⟩⟩

/-! ### Part 3: Example 5.3 (Infinitely Many Isolated Rays) and Example 5.2 (Finitely Many Rays) -/

private theorem injective_canonicalRayEnd {ι : Type*} {u : ι → EuclideanSpace ℝ (Fin 2)}
    (hu_norm : ∀ i, ‖u i‖ = 1)
    (hu_iso : ∀ i, ∃ δ > (0 : ℝ), ∀ j, j ≠ i → δ ≤ dist (u i) (u j))
    {q : ι → ℝ} (hq : ∀ i, 1 ≤ q i) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Function.Injective (canonicalRayEnd hu_norm hq hα1.le) := by
  intro i₁ i₂ heq
  by_contra hne
  have hi_ne : i₁.1 ≠ i₂.1 := fun h ↦ hne (Subtype.ext h)
  obtain ⟨K₁, x₁, hx₁_ray, hx₁_eq⟩ := exists_rep_canonicalRayEnd hu_norm hq hα1.le i₁
  obtain ⟨K₂, x₂, hx₂_ray, hx₂_eq⟩ := exists_rep_canonicalRayEnd hu_norm hq hα1.le i₂
  rw [hx₁_eq, hx₂_eq, alphaKEndToAlphaEnd_def, alphaKEndToAlphaEnd_def] at heq
  rcases Quotient.exact heq with ⟨L, hK₁L, _, hxy⟩
  have hL : 0 < L := K₁.2.trans_le hK₁L
  obtain ⟨δ, hδ, hiso⟩ := hu_iso i₁.1
  obtain ⟨R, hR, hsep⟩ := exists_radius_not_isAlphaKClose_smul hδ hL hα0 hα1
  obtain ⟨N, hN⟩ := hxy R hR
  have hch := hN N le_rfl
  have hx₁_mem : x₁.1 N ∈ range (rayPoint (u i₁.1) (q i₁.1)) := hx₁_ray (mem_range_self N)
  have hx₂_in_i₁ : x₂.1 N ∈ range (rayPoint (u i₁.1) (q i₁.1)) :=
    mem_isolated_ray_of_isAlphaKChained hu_norm le_rfl hiso hsep hx₁_mem hch
  have hx₂_in_i₂ : x₂.1 N ∈ range (rayPoint (u i₂.1) (q i₂.1)) := hx₂_ray (mem_range_self N)
  rcases hx₂_in_i₁ with ⟨n₁, hn₁⟩
  rcases hx₂_in_i₂ with ⟨n₂, hn₂⟩
  have hx₂_out : x₂.1 N ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := hch.2.1.2
  rw [← hn₁, Metric.mem_ball, dist_rayPoint_zero (hu_norm i₁.1), not_lt] at hx₂_out
  have hr₁_pos : 0 < (n₁ : ℝ) ^ (q i₁.1) := hR.trans_le hx₂_out
  have hr₂_nonneg : 0 ≤ (n₂ : ℝ) ^ (q i₂.1) := Real.rpow_nonneg (Nat.cast_nonneg n₂) (q i₂.1)
  have hu_eq : u i₁.1 = u i₂.1 :=
    eq_of_smul_eq_of_norm_one (hu_norm i₁.1) (hu_norm i₂.1) hr₁_pos hr₂_nonneg
      (by simpa [rayPoint_def] using hn₁.trans hn₂.symm)
  have hdist_pos : 0 < dist (u i₁.1) (u i₂.1) := hδ.trans_le (hiso i₂.1 hi_ne.symm)
  rw [hu_eq, dist_self] at hdist_pos
  exact lt_irrefl 0 hdist_pos

/-- **Example 5.3 (`\label{ex3}`, `sparse.tex:1054–1060`)**: For an arbitrary family of power rays
with exponents $q_i \ge 1$ whose unit directions $u_i$ are pairwise isolated on the unit circle,
and for $0 \le \alpha < 1$, the set of active indices $\{i : (q_i - 1) / q_i \le \alpha\}$ injects
into $\mathcal{E}^\alpha_\infty(\bigcup_i \{n^{q_i} u_i\})$. -/
theorem example_5_3_alphaEndInjective {ι : Type*} {u : ι → EuclideanSpace ℝ (Fin 2)}
    (hu_norm : ∀ i, ‖u i‖ = 1)
    (hu_iso : ∀ i, ∃ δ > (0 : ℝ), ∀ j, j ≠ i → δ ≤ dist (u i) (u j))
    {q : ι → ℝ} (hq : ∀ i, 1 ≤ q i) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ f : {i : ι // (q i - 1) / q i ≤ α} →
      AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) α (multiRaySet u q),
      Function.Injective f :=
  ⟨canonicalRayEnd hu_norm hq hα1.le, injective_canonicalRayEnd hu_norm hu_iso hq hα0 hα1⟩

private theorem isolated_of_injective_fin {M : ℕ} {u : Fin M → EuclideanSpace ℝ (Fin 2)}
    (hu_inj : Function.Injective u) (m : Fin M) :
    ∃ δ > (0 : ℝ), ∀ j : Fin M, j ≠ m → δ ≤ dist (u m) (u j) := by
  set S : Finset (Fin M) := Finset.univ.filter (fun j ↦ j ≠ m)
  by_cases hS : S.Nonempty
  · set δ := S.inf' hS (fun j ↦ dist (u m) (u j))
    have hδ : 0 < δ := by
      rw [Finset.lt_inf'_iff]
      intro j hj
      have hjm : j ≠ m := (Finset.mem_filter.mp hj).2
      exact dist_pos.mpr (fun heq ↦ hjm (hu_inj heq).symm)
    refine ⟨δ, hδ, fun j hjm ↦ ?_⟩
    exact Finset.inf'_le (fun k ↦ dist (u m) (u k)) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjm⟩)
  · refine ⟨1, zero_lt_one, fun j hjm ↦ ?_⟩
    exfalso
    exact hS ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjm⟩⟩

/-- **Example 5.2 (`\label{ex2}`, `sparse.tex:1039–1052`)**: For $M$ distinct rays in $\mathbb{R}^2$
with exponents $q_m \ge 1$ and $0 \le \alpha < 1$, the space of $\alpha$-ends of
$\bigcup_{m < M} \{n^{q_m} u_m\}$ is in bijection with $\{m : (q_m - 1) / q_m \le \alpha\}$. -/
theorem example_5_2_alphaEndEquiv {M : ℕ} {u : Fin M → EuclideanSpace ℝ (Fin 2)}
    (hu_norm : ∀ m, ‖u m‖ = 1) (hu_inj : Function.Injective u)
    {q : Fin M → ℝ} (hq : ∀ m, 1 ≤ q m) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Nonempty (AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) α (multiRaySet u q) ≃
      {m : Fin M // (q m - 1) / q m ≤ α}) := by
  have hu_iso : ∀ m : Fin M, ∃ δ > (0 : ℝ), ∀ j : Fin M, j ≠ m → δ ≤ dist (u m) (u j) :=
    isolated_of_injective_fin hu_inj
  set f : {m : Fin M // (q m - 1) / q m ≤ α} →
      AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) α (multiRaySet u q) :=
    canonicalRayEnd hu_norm hq hα1.le
  have hf_inj : Function.Injective f :=
    injective_canonicalRayEnd hu_norm hu_iso hq hα0 hα1
  have hf_surj : Function.Surjective f := by
    intro e
    obtain ⟨⟨K, eK⟩, he⟩ := Quotient.exists_rep e
    obtain ⟨x, hx⟩ := Quotient.exists_rep eK
    have hsep_all : ∀ m : Fin M, ∃ (δ R : ℝ), 0 < δ ∧ 0 < R ∧
        (∀ j, j ≠ m → δ ≤ dist (u m) (u j)) ∧
        (∀ {u₁ u₂ : EuclideanSpace ℝ (Fin 2)},
          ‖u₁‖ = 1 → ‖u₂‖ = 1 → δ ≤ dist u₁ u₂ →
          ∀ {r₁ r₂ : ℝ}, R ≤ r₁ → R ≤ r₂ →
            ¬IsAlphaKClose (0 : EuclideanSpace ℝ (Fin 2)) α K.1 (r₁ • u₁) (r₂ • u₂)) := by
      intro m
      obtain ⟨δ, hδ, hiso⟩ := hu_iso m
      obtain ⟨R, hR, hsep⟩ := exists_radius_not_isAlphaKClose_smul hδ K.2 hα0 hα1
      exact ⟨δ, R, hδ, hR, hiso, hsep⟩
    choose δ_fn R_fn hδ_pos hR_pos hiso_fn hsep_fn using hsep_all
    set R_all : ℝ := 1 + ∑ m : Fin M, R_fn m
    have hR_all_pos : 0 < R_all := by
      have hsum : 0 ≤ ∑ m : Fin M, R_fn m := Finset.sum_nonneg fun m _ ↦ (hR_pos m).le
      linarith
    have hR_le_all : ∀ m : Fin M, R_fn m ≤ R_all := by
      intro m
      have h1 : R_fn m ≤ ∑ j : Fin M, R_fn j :=
        Finset.single_le_sum (fun j _ ↦ (hR_pos j).le) (Finset.mem_univ m)
      linarith
    obtain ⟨N, hN⟩ := x.2.2.2.2.1 R_all hR_all_pos
    obtain ⟨m, n₀, hn₀⟩ := mem_multiRaySet_iff.mp (x.2.2.1 (mem_range_self N))
    have hxN_in_m : x.1 N ∈ range (rayPoint (u m) (q m)) := ⟨n₀, hn₀⟩
    have htail_in_m : ∀ n ≥ N, x.1 n ∈ range (rayPoint (u m) (q m)) := by
      intro n hn
      have hch := ((hN n hn).2).mono_set (sdiff_subset_sdiff_left x.2.2.1)
      exact mem_isolated_ray_of_isAlphaKChained hu_norm (hR_le_all m)
        (hiso_fn m) (hsep_fn m) hxN_in_m hch
    have hm_active : (q m - 1) / q m ≤ α := by
      by_contra hlt
      push Not at hlt
      obtain ⟨R_same, hR_same, hno_same⟩ :=
        exists_radius_not_isAlphaKClose_same_ray_of_lt (hu_norm m) (hq m) hα0 hlt K.2
      set R' := max R_all R_same
      have hR' : 0 < R' := lt_of_lt_of_le hR_all_pos (le_max_left _ _)
      obtain ⟨N₁, hN₁⟩ := x.2.2.2.2.1 R' hR'
      set N' := max N N₁
      have hconst : ∀ n ≥ N', x.1 n = x.1 N' := by
        intro n hn
        have hch₁ : IsAlphaKChained (0 : EuclideanSpace ℝ (Fin 2)) α K.1
            (range x.1 \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R') (x.1 N') (x.1 n) :=
          ((hN₁ N' (le_max_right N N₁)).2).symm.trans ((hN₁ n ((le_max_right N N₁).trans hn)).2)
        have hch₂ := hch₁.mono_set (sdiff_subset_sdiff_left x.2.2.1)
        exact (eq_of_isAlphaKChained_in_isolated_ray hu_norm
          ((hR_le_all m).trans (le_max_left _ _)) (le_max_right _ _)
          (hiso_fn m) (hsep_fn m) hno_same (htail_in_m N' (le_max_left N N₁)) hch₂).symm
      exact not_eventually_const_of_isAlphaKQuasiRay x.2 hconst
    refine ⟨⟨m, hm_active⟩, ?_⟩
    obtain ⟨Kz, z, hz_ray, hz_eq⟩ := exists_rep_canonicalRayEnd hu_norm hq hα1.le ⟨m, hm_active⟩
    rw [show f ⟨m, hm_active⟩ = _ from hz_eq, ← he, ← hx, alphaKEndToAlphaEnd_def]
    apply Quotient.sound
    set L := max (q m * 2 ^ q m) (max Kz.1 K.1)
    have hqmL : q m * 2 ^ q m ≤ L := le_max_left _ _
    have hKzL : Kz.1 ≤ L := (le_max_left Kz.1 K.1).trans (le_max_right _ _)
    have hKL : K.1 ≤ L := (le_max_right Kz.1 K.1).trans (le_max_right _ _)
    refine ⟨L, hKzL, hKL, ?_⟩
    rw [alphaKQuasiRayEquiv_iff]
    intro R hR
    rw [alphaKQuasiRaySameComponentAt_iff]
    obtain ⟨Nz, hNz⟩ := z.2.2.2.2.1 R hR
    obtain ⟨Nx, hNx⟩ := x.2.2.2.2.1 R hR
    refine ⟨max N (max Nz Nx), fun n hn ↦ ?_⟩
    have hnN : N ≤ n := (le_max_left _ _).trans hn
    have hnNz : Nz ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
    have hnNx : Nx ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
    have hz_mem : z.1 n ∈ range (rayPoint (u m) (q m)) \
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R :=
      ⟨hz_ray (mem_range_self n), (hNz n hnNz).1⟩
    have hx_mem : x.1 n ∈ range (rayPoint (u m) (q m)) \
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R :=
      ⟨htail_in_m n hnN, (hNx n hnNx).1⟩
    have hch_ray := isAlphaKChained_ray_outside_ball_of_le (hu_norm m) (hq m) hm_active
      hz_mem hx_mem
    have hsub_m : range (rayPoint (u m) (q m)) ⊆ multiRaySet u q :=
      subset_iUnion (fun j ↦ range (rayPoint (u j) (q j))) m
    exact (hch_ray.mono_set (sdiff_subset_sdiff_left hsub_m)).mono_K hqmL
  exact ⟨(Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm⟩

/-- **Example 5.2 (cardinality form, `sparse.tex:1049–1051`)**: For $M$ distinct
rays in $\mathbb{R}^2$ with exponents $q_m \ge 1$ and $0 \le \alpha < 1$, the number of
$\alpha$-ends equals the number of indices $m$ with $(q_m - 1) / q_m \le \alpha$. -/
theorem example_5_2_ncard_alphaEnd {M : ℕ} {u : Fin M → EuclideanSpace ℝ (Fin 2)}
    (hu_norm : ∀ m, ‖u m‖ = 1) (hu_inj : Function.Injective u)
    {q : Fin M → ℝ} (hq : ∀ m, 1 ≤ q m) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Nat.card (AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) α (multiRaySet u q)) =
      Finset.card (Finset.univ.filter fun m : Fin M ↦ (q m - 1) / q m ≤ α) := by
  classical
  obtain ⟨e⟩ := example_5_2_alphaEndEquiv hu_norm hu_inj hq hα0 hα1
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-! ### Part 4: Example 5.4 (Infinitely Many Rays with Empty Individual $0$-Ends Yet a $0$-End) -/

/-- Unit direction vector $z_m = (\cos(1 / (m + 1)), \sin(1 / (m + 1))) \in \mathbb{R}^2$ for
Example 5.4 (`\label{ex4}`, `sparse.tex:1063`). -/
noncomputable def example5_4UnitVec (m : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (1 / ((m : ℝ) + 1)), Real.sin (1 / ((m : ℝ) + 1))]

theorem example5_4UnitVec_def (m : ℕ) :
    example5_4UnitVec m =
      WithLp.toLp 2 ![Real.cos (1 / ((m : ℝ) + 1)), Real.sin (1 / ((m : ℝ) + 1))] := by
  rfl

theorem norm_example5_4UnitVec (m : ℕ) : ‖example5_4UnitVec m‖ = 1 := by
  rw [example5_4UnitVec_def, norm_toLp_fin2, Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- Every unit vector $z_m = (\cos(1/(m+1)), \sin(1/(m+1)))$ is isolated in the family
$(z_k)_{k \in \mathbb{N}}$ (`sparse.tex:1063–1066`). -/
theorem isolated_example5_4UnitVec (m : ℕ) :
    ∃ δ > (0 : ℝ), ∀ j : ℕ, j ≠ m →
      δ ≤ dist (example5_4UnitVec m) (example5_4UnitVec j) := by
  have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hθ_range : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) ≤ Real.pi / 2 := by
    intro k
    refine ⟨by positivity, ?_⟩
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact h1.trans hpi2
  have hsin_le_dist : ∀ j : ℕ,
      |Real.sin (1 / ((m : ℝ) + 1)) - Real.sin (1 / ((j : ℝ) + 1))| ≤
        dist (example5_4UnitVec m) (example5_4UnitVec j) := by
    intro j
    have h1 : ‖(example5_4UnitVec m - example5_4UnitVec j) 1‖ ≤
        ‖example5_4UnitVec m - example5_4UnitVec j‖ :=
      PiLp.norm_apply_le (example5_4UnitVec m - example5_4UnitVec j) 1
    rw [← dist_eq_norm] at h1
    simpa [example5_4UnitVec_def, Real.norm_eq_abs] using h1
  set δ_right : ℝ := Real.sin (1 / ((m : ℝ) + 1)) - Real.sin (1 / ((m : ℝ) + 2))
  have hδ_right : 0 < δ_right := by
    dsimp [δ_right]
    have hlt : 1 / ((m : ℝ) + 2) < 1 / ((m : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hpos : 0 < 1 / ((m : ℝ) + 2) := by positivity
    have hsin_lt := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (hθ_range m).2 hlt
    linarith
  set δ_left : ℝ := if m = 0 then 1 else Real.sin (1 / (m : ℝ)) - Real.sin (1 / ((m : ℝ) + 1))
  have hδ_left : 0 < δ_left := by
    dsimp [δ_left]
    split_ifs with hm
    · exact zero_lt_one
    · have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      have hlt : 1 / ((m : ℝ) + 1) < 1 / (m : ℝ) :=
        one_div_lt_one_div_of_lt hm_pos (by linarith)
      have hle_pi : 1 / (m : ℝ) ≤ Real.pi / 2 :=
        (div_le_one_of_le₀ hm1 hm_pos.le).trans hpi2
      have hsin_lt := Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [(hθ_range m).1]) hle_pi hlt
      linarith
  refine ⟨min δ_left δ_right, lt_min hδ_left hδ_right, fun j hjm ↦ ?_⟩
  rcases lt_or_gt_of_ne hjm with hlt | hgt
  · have hm0 : m ≠ 0 := Nat.ne_of_gt (Nat.zero_le j |>.trans_lt hlt)
    have hj_le : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
    have hθ_le : 1 / (m : ℝ) ≤ 1 / ((j : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hj_le
    have hθ_lt : 1 / ((m : ℝ) + 1) < 1 / ((j : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hsin_mono : Real.sin (1 / (m : ℝ)) ≤ Real.sin (1 / ((j : ℝ) + 1)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, (by positivity : (0 : ℝ) < 1 / (m : ℝ))])
        (hθ_range j).2 hθ_le
    have hsin_lt : Real.sin (1 / ((m : ℝ) + 1)) < Real.sin (1 / ((j : ℝ) + 1)) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [(hθ_range m).1]) (hθ_range j).2 hθ_lt
    have h1 : δ_left ≤ |Real.sin (1 / ((m : ℝ) + 1)) - Real.sin (1 / ((j : ℝ) + 1))| := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hsin_lt)]
      dsimp [δ_left]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hm0 h).elim)]
      linarith
    exact (min_le_left _ _).trans (h1.trans (hsin_le_dist j))
  · have hm_le : (m : ℝ) + 2 ≤ (j : ℝ) + 1 := by
      have : m + 1 ≤ j := hgt
      have : ((m + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr this
      push_cast at this
      linarith
    have hθ_le : 1 / ((j : ℝ) + 1) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) hm_le
    have hθ_lt : 1 / ((j : ℝ) + 1) < 1 / ((m : ℝ) + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    have hsin_mono : Real.sin (1 / ((j : ℝ) + 1)) ≤ Real.sin (1 / ((m : ℝ) + 2)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [(hθ_range j).1])
        ((div_le_one_of_le₀ (by linarith) (by positivity)).trans hpi2) hθ_le
    have hsin_lt : Real.sin (1 / ((j : ℝ) + 1)) < Real.sin (1 / ((m : ℝ) + 1)) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [(hθ_range j).1]) (hθ_range m).2 hθ_lt
    have h1 : δ_right ≤ |Real.sin (1 / ((m : ℝ) + 1)) - Real.sin (1 / ((j : ℝ) + 1))| := by
      rw [abs_of_pos (sub_pos.mpr hsin_lt)]
      dsimp [δ_right]
      linarith
    exact (min_le_right _ _).trans (h1.trans (hsin_le_dist j))

/-- Exponent sequence $q_m = \log_2(\pi_1(m) + 2) + 1 / (m + 1) > 1$ for Example 5.4,
partitioning $(1 / (m + 1))$ via `Nat.unpair` so that $2^{q_m}$ accumulates at every integer
$k \ge 2$ (`\label{ex4}`, `sparse.tex:1071–1077`). -/
noncomputable def example5_4Exp (m : ℕ) : ℝ :=
  Real.logb 2 (((Nat.unpair m).1 : ℝ) + 2) + 1 / ((m : ℝ) + 1)

theorem example5_4Exp_def (m : ℕ) :
    example5_4Exp m = Real.logb 2 (((Nat.unpair m).1 : ℝ) + 2) + 1 / ((m : ℝ) + 1) := by
  rfl

theorem one_lt_example5_4Exp (m : ℕ) : 1 < example5_4Exp m := by
  rw [example5_4Exp_def]
  have h1 : (1 : ℝ) ≤ Real.logb 2 (((Nat.unpair m).1 : ℝ) + 2) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.unpair m).1])
  have h2 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  linarith

/-- The space $X = \bigcup_{m \in \mathbb{N}} \{n^{q_m} z_m : n \in \mathbb{N}\}$ of Example 5.4
(`\label{ex4}`, `sparse.tex:1062–1081`). -/
noncomputable def example5_4Set : Set (EuclideanSpace ℝ (Fin 2)) :=
  multiRaySet example5_4UnitVec example5_4Exp

theorem example5_4Set_def :
    example5_4Set = multiRaySet example5_4UnitVec example5_4Exp := by
  rfl

/-- **Example 5.4 (closure contains integer axis points, `sparse.tex:1076–1077`)**:
For every integer $k \ge 2$, the point $(k, 0) \in \mathbb{R}^2$ lies in the closure of
`example5_4Set`. -/
theorem example_5_4_closure_contains_nat_axis (k : ℕ) (hk : 2 ≤ k) :
    WithLp.toLp 2 ![(k : ℝ), 0] ∈ closure example5_4Set := by
  set m : ℕ → ℕ := fun j ↦ Nat.pair (k - 2) j
  have hm_ge : ∀ j, j ≤ m j := fun j ↦ by
    have h := Nat.unpair_right_le (m j)
    rwa [Nat.unpair_pair] at h
  have hm_top : Tendsto (fun j : ℕ ↦ (m j : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun j ↦ Nat.cast_le.mpr (hm_ge j)) tendsto_natCast_atTop_atTop
  have hinv_zero : Tendsto (fun j : ℕ ↦ 1 / ((m j : ℝ) + 1)) atTop (𝓝 0) := by
    have hplus : Tendsto (fun j : ℕ ↦ (m j : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 hm_top
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hplus
  have hcos : Tendsto (fun j : ℕ ↦ Real.cos (1 / ((m j : ℝ) + 1))) atTop (𝓝 1) := by
    have h := (Real.continuous_cos.tendsto 0).comp hinv_zero
    rw [Real.cos_zero] at h
    exact h
  have hsin : Tendsto (fun j : ℕ ↦ Real.sin (1 / ((m j : ℝ) + 1))) atTop (𝓝 0) := by
    have h := (Real.continuous_sin.tendsto 0).comp hinv_zero
    rw [Real.sin_zero] at h
    exact h
  have hu_tendsto : Tendsto (fun j ↦ example5_4UnitVec (m j)) atTop
      (𝓝 (WithLp.toLp 2 ![(1 : ℝ), 0])) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have h1 := (Metric.tendsto_nhds.mp hcos) (ε / 2) hε2
    have h2 := (Metric.tendsto_nhds.mp hsin) (ε / 2) hε2
    filter_upwards [h1, h2] with j hj1 hj2
    rw [dist_eq_norm, example5_4UnitVec_def]
    have hdiff : WithLp.toLp 2 ![Real.cos (1 / ((m j : ℝ) + 1)),
        Real.sin (1 / ((m j : ℝ) + 1))] - WithLp.toLp 2 ![(1 : ℝ), 0] =
        WithLp.toLp 2 ![Real.cos (1 / ((m j : ℝ) + 1)) - 1,
          Real.sin (1 / ((m j : ℝ) + 1))] := by
      ext i
      fin_cases i <;> simp
    rw [hdiff, norm_toLp_fin2]
    rw [Real.dist_eq] at hj1 hj2
    rw [sub_zero] at hj2
    have hsq : (Real.cos (1 / ((m j : ℝ) + 1)) - 1) ^ 2 +
        (Real.sin (1 / ((m j : ℝ) + 1))) ^ 2 < ε ^ 2 := by
      have ha : (Real.cos (1 / ((m j : ℝ) + 1)) - 1) ^ 2 < (ε / 2) ^ 2 := by
        rw [← sq_abs]
        exact sq_lt_sq' (by linarith [abs_nonneg (Real.cos (1 / ((m j : ℝ) + 1)) - 1)]) hj1
      have hb : (Real.sin (1 / ((m j : ℝ) + 1))) ^ 2 < (ε / 2) ^ 2 := by
        rw [← sq_abs]
        exact sq_lt_sq' (by linarith [abs_nonneg (Real.sin (1 / ((m j : ℝ) + 1)))]) hj2
      nlinarith
    exact (Real.sqrt_lt' hε).mpr hsq
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrad_eq : ∀ j, ((2 : ℕ) : ℝ) ^ example5_4Exp (m j) =
      (k : ℝ) * (2 : ℝ) ^ (1 / ((m j : ℝ) + 1)) := by
    intro j
    rw [Nat.cast_ofNat, example5_4Exp_def, Nat.unpair_pair]
    have hk_cast : (((k - 2 : ℕ) : ℝ) + 2) = (k : ℝ) := by
      have : (k - 2 : ℕ) + 2 = k := Nat.sub_add_cancel hk
      exact_mod_cast this
    rw [hk_cast, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_logb (by norm_num) (by norm_num) hk_pos]
  have hrad_tendsto : Tendsto (fun j ↦ ((2 : ℕ) : ℝ) ^ example5_4Exp (m j)) atTop (𝓝 (k : ℝ)) := by
    simp_rw [hrad_eq]
    have hpow : Tendsto (fun j ↦ (2 : ℝ) ^ (1 / ((m j : ℝ) + 1))) atTop (𝓝 1) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ (2 : ℝ) ^ t) 0 :=
        Real.continuousAt_const_rpow (by norm_num)
      have h := hcont.tendsto.comp hinv_zero
      rw [Real.rpow_zero] at h
      exact h
    simpa [mul_one] using hpow.const_mul (k : ℝ)
  have hpt_tendsto : Tendsto
      (fun j ↦ rayPoint (example5_4UnitVec (m j)) (example5_4Exp (m j)) 2) atTop
      (𝓝 ((k : ℝ) • WithLp.toLp 2 ![(1 : ℝ), 0])) := by
    simp_rw [rayPoint_def]
    exact hrad_tendsto.smul hu_tendsto
  have hsmul_eq : (k : ℝ) • WithLp.toLp 2 ![(1 : ℝ), 0] = WithLp.toLp 2 ![(k : ℝ), 0] := by
    ext i
    fin_cases i <;> simp
  rw [hsmul_eq] at hpt_tendsto
  refine mem_closure_of_tendsto hpt_tendsto (Filter.Eventually.of_forall fun j ↦ ?_)
  rw [example5_4Set_def, mem_multiRaySet_iff]
  exact ⟨m j, 2, rfl⟩

/-- **Example 5.4 (each individual ray has no $0$-ends, `sparse.tex:1065–1068`)**:
Because $q_m > 1$ for every $m$, each individual ray in `example5_4Set` has empty $0$-end space. -/
theorem example_5_4_individual_ray_isEmpty_zeroEnd (m : ℕ) :
    IsEmpty (AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0
      (range (rayPoint (example5_4UnitVec m) (example5_4Exp m)))) := by
  have hq : 1 < example5_4Exp m := one_lt_example5_4Exp m
  have hpos : 0 < (example5_4Exp m - 1) / example5_4Exp m :=
    div_pos (sub_pos.mpr hq) (zero_lt_one.trans hq)
  exact isEmpty_alphaEnd_ray_of_lt (norm_example5_4UnitVec m) hq.le le_rfl hpos

/-- **Example 5.4 (union admits a $0$-end, `sparse.tex:1076–1080`)**:
Even though every individual ray has no $0$-ends, `example5_4Set` has at least one $0$-end
obtained by shadowing the integer sequence $((k + 2, 0))_{k \in \mathbb{N}}$ in its closure. -/
theorem example_5_4_nonempty_zeroEnd :
    Nonempty (AlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 example5_4Set) := by
  set p : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ WithLp.toLp 2 ![((k + 2 : ℕ) : ℝ), 0]
  have hp_dist : ∀ m n : ℕ, dist (p m) (p n) = |((m : ℝ) - n)| := by
    intro m n
    rw [dist_eq_norm]
    have hdiff : p m - p n = WithLp.toLp 2 ![(m : ℝ) - n, 0] := by
      ext i
      fin_cases i <;> simp [p]
    rw [hdiff, norm_toLp_fin2]
    simp [Real.sqrt_sq_eq_abs]
  have hp_zero : ∀ k : ℕ, dist (p k) (0 : EuclideanSpace ℝ (Fin 2)) = (k : ℝ) + 2 := by
    intro k
    rw [dist_zero_right]
    dsimp [p]
    rw [norm_toLp_fin2]
    have hnonneg : 0 ≤ ((k + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hnonneg]
    push_cast
    rfl
  have hex : ∀ k : ℕ, ∃ y ∈ example5_4Set, dist (p k) y < (1 : ℝ) / 4 := by
    intro k
    have hmem : p k ∈ closure example5_4Set :=
      example_5_4_closure_contains_nat_axis (k + 2) (Nat.le_add_left 2 k)
    exact Metric.mem_closure_iff.mp hmem (1 / 4) (by norm_num)
  choose x hx_mem hx_dist using hex
  have hx_step : ∀ k : ℕ, IsAlphaKClose (0 : EuclideanSpace ℝ (Fin 2)) 0 1 (x k) (x (k + 1)) := by
    intro k
    rw [isAlphaKClose_iff, Real.rpow_zero, mul_one]
    have h1 : dist (x k) (x (k + 1)) ≤ dist (x k) (p k) + dist (p k) (x (k + 1)) :=
      dist_triangle _ _ _
    have h2 : dist (p k) (x (k + 1)) ≤ dist (p k) (p (k + 1)) + dist (p (k + 1)) (x (k + 1)) :=
      dist_triangle _ _ _
    have h3 : dist (p k) (p (k + 1)) = 1 := by
      rw [hp_dist]
      push_cast
      norm_num
    have h4 : dist (x k) (p k) < 1 / 4 := by rw [dist_comm]; exact hx_dist k
    have h5 : dist (p (k + 1)) (x (k + 1)) < 1 / 4 := hx_dist (k + 1)
    linarith
  have hray_val : ∀ n : ℕ, realAlphaKRay 0 1 n = 2 * (n : ℝ) := by
    intro n
    induction n with
    | zero => simp [realAlphaKRay_zero]
    | succ k ih =>
      rw [realAlphaKRay_succ, ih, Real.rpow_zero]
      push_cast
      ring
  have hquasi : IsAlphaKQuasiRay (0 : EuclideanSpace ℝ (Fin 2)) 0 1 example5_4Set x := by
    rw [isAlphaKQuasiRay_def]
    refine ⟨zero_lt_one, ?_, isAlphaKConnected_range_of_forall_succ_aux hx_step, ?_, ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact hx_mem k
    · intro R hR
      obtain ⟨N, hN⟩ := exists_nat_ge R
      have hout : ∀ k ≥ N, x k ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
        intro k hk
        rw [Metric.mem_ball, not_lt]
        have htri : dist (p k) (0 : EuclideanSpace ℝ (Fin 2)) ≤
            dist (p k) (x k) + dist (x k) (0 : EuclideanSpace ℝ (Fin 2)) :=
          dist_triangle _ _ _
        have hpk := hp_zero k
        have hdk := hx_dist k
        have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      refine ⟨N, fun n hn ↦ ⟨hout n hn, ?_⟩⟩
      exact isAlphaKChained_of_le_aux hn
        (fun k hNk _ ↦ ⟨mem_range_self k, hout k hNk⟩)
        (fun k _ _ ↦ hx_step k)
    · refine ⟨1, 2, 1, zero_lt_one, by norm_num, zero_le_one, fun m n ↦ ?_⟩
      have hray_dist : dist (realAlphaKRay 0 1 m) (realAlphaKRay 0 1 n) =
          2 * |(m : ℝ) - n| := by
        rw [hray_val m, hray_val n, Real.dist_eq, ← mul_sub, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hupper : dist (x m) (x n) ≤ |(m : ℝ) - n| + 1 / 2 := by
        have h1 : dist (x m) (x n) ≤ dist (x m) (p m) + dist (p m) (x n) := dist_triangle _ _ _
        have h2 : dist (p m) (x n) ≤ dist (p m) (p n) + dist (p n) (x n) := dist_triangle _ _ _
        have hm := hx_dist m
        have hn := hx_dist n
        rw [dist_comm (x m) (p m)] at h1
        rw [hp_dist] at h2
        linarith
      have hlower : |(m : ℝ) - n| - 1 / 2 ≤ dist (x m) (x n) := by
        have h1 : dist (p m) (p n) ≤ dist (p m) (x m) + dist (x m) (p n) := dist_triangle _ _ _
        have h2 : dist (x m) (p n) ≤ dist (x m) (x n) + dist (x n) (p n) := dist_triangle _ _ _
        have hm := hx_dist m
        have hn := hx_dist n
        rw [dist_comm (x n) (p n)] at h2
        rw [hp_dist] at h1
        linarith
      rw [hray_dist]
      have habs : 0 ≤ |(m : ℝ) - n| := abs_nonneg _
      constructor <;> linarith
  exact ⟨alphaKEndToAlphaEnd (0 : EuclideanSpace ℝ (Fin 2)) 0 example5_4Set ⟨1, zero_lt_one⟩
    (Quotient.mk (alphaKQuasiRaySetoid _ 0 1 _) ⟨x, hquasi⟩)⟩

end Papers.arxiv_2606_12202
