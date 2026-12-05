module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Arne Decadt, Yanni Dong, Tao
   Hu, Quanyu Tang, "On the maximum product of distances of diameter $2$ point sets",
   arXiv:2603.07088, https://arxiv.org/abs/2603.07088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Core Definitions, Attainment, and Regular-Polygon Benchmarks

This module defines the distance-product functional $\Delta(\mathbf{z})$, its normalized version
$\overline{\Delta}(\mathbf{z}) = \Delta(\mathbf{z})/n^n$, the diameter-$2$ feasibility constraint,
the supremum $\Delta_{\max}(n)$ and attainment of maximizers, the diameter graph, the
odd-cycle-with-pendants graph predicate, Euclidean congruence, and regular $n$-gon benchmarks
(including the discriminant of the $n$th roots of unity and the limit $e^{\pi^2/8}$ for odd $n$).

## Main declarations

- `Papers.arxiv_2603_07088.discProd`, `Papers.arxiv_2603_07088.normalizedDiscProd`:
  the distance product $\Delta(\mathbf{z})$ and normalized discriminant
  $\overline{\Delta}(\mathbf{z})$
- `Papers.arxiv_2603_07088.IsDiamTwoFeasible`, `Papers.arxiv_2603_07088.deltaMax`,
  `Papers.arxiv_2603_07088.normalizedDeltaMax`, `Papers.arxiv_2603_07088.IsMaximizer`,
  `Papers.arxiv_2603_07088.exists_isMaximizer`: feasibility, extremal values, and attainment
- `Papers.arxiv_2603_07088.rootsOfUnity`, `Papers.arxiv_2603_07088.discProd_rootsOfUnity`,
  `Papers.arxiv_2603_07088.regularOddDiamTwo`,
  `Papers.arxiv_2603_07088.tendsto_inv_cos_pi_div_two_mul_pow`: regular $n$-gon benchmarks
- `Papers.arxiv_2603_07088.diameterGraph`, `Papers.arxiv_2603_07088.IsOddCycleWithPendants`,
  `Papers.arxiv_2603_07088.IsOddCycleWithPendants.isUnicyclic`: diameter graph and structure
- `Papers.arxiv_2603_07088.IsCongruent`, `Papers.arxiv_2603_07088.nlpActiveSet`,
  `Papers.arxiv_2603_07088.ConjectureExtrPolygonProperties`: congruence, NLP active set, and
  conjectural properties of extremal polygons

## Source correspondence

- `paper.tex`, `arXiv:2603.07088`:
  - Section 1 (`\Delta`, `\oD`, `\Delta_{\max}`, Footnote 1, regular $n$-gon benchmarks):
    `discProd`, `normalizedDiscProd`, `deltaMax`, `normalizedDeltaMax`, `exists_isMaximizer`,
    `discProd_rootsOfUnity`, `normalizedDiscProd_regularOddDiamTwo`,
    `tendsto_inv_cos_pi_div_two_mul_pow`
  - Conjecture: `ConjectureExtrPolygonProperties`
  - Section 2 (`\label{NLPKKT}` active set): `nlpActiveSet`, `diameterGraph`
  - Lemma: `discProd_rootsOfUnity`

## Formalization Notes

None.
-/

public section

open Filter Set Finset Complex Real
open scoped Topology BigOperators

namespace Papers.arxiv_2603_07088

/-! ### 1. Distance Product Functional and Invariance Properties -/

/-- The product of all ordered pairwise Euclidean distances
$\Delta(z_1, \dots, z_n) = \prod_{i \ne j} |z_i - z_j|$ for a configuration `z : Fin n → ℂ`. -/
noncomputable def discProd {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖

/-- Definitional unfolding of `discProd`. -/
theorem discProd_def {n : ℕ} (z : Fin n → ℂ) :
    discProd z = ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖ := by rfl

/-- The distance product is nonnegative. -/
theorem discProd_nonneg {n : ℕ} (z : Fin n → ℂ) : 0 ≤ discProd z :=
  Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _

/-- For `n = 0`, the empty distance product equals `1`. -/
@[simp] theorem discProd_zero (z : Fin 0 → ℂ) : discProd z = 1 := by
  simp [discProd_def]

/-- For `n = 1`, the empty distance product equals `1`. -/
@[simp] theorem discProd_one (z : Fin 1 → ℂ) : discProd z = 1 := by
  simp [discProd_def]

/-- Pairwise product formula: $\Delta(\mathbf{z}) = \prod_{i < j} |z_i - z_j|^2$. -/
theorem discProd_eq_prod_lt_sq {n : ℕ} (z : Fin n → ℂ) :
    discProd z = ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
      ‖z p.1 - z p.2‖ ^ 2 := by
  rw [discProd_def]
  have h1 : (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2), ‖z p.1 - z p.2‖ := by
    have hsig : (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖) =
        ∏ x ∈ (Finset.univ : Finset (Fin n)).sigma (fun i ↦ Finset.univ.erase i),
          ‖z x.1 - z x.2‖ :=
        (Finset.prod_sigma Finset.univ (fun i ↦ Finset.univ.erase i) (fun x ↦ ‖z x.1 - z x.2‖)).symm
    rw [hsig]
    refine Finset.prod_bij (fun x _ ↦ (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and] at hx
      simp [Ne.symm hx.1]
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      cases h; rfl
    · intro ⟨i, j⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨i, j⟩, by simp [Ne.symm hp], rfl⟩
    · intro _ _; rfl
  rw [h1]
  have hpart : Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 ≠ p.2) =
      Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2) ∪
      Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2))
      (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1)) := by
    rw [Finset.disjoint_filter]; intro ⟨i, j⟩ _ hlt hgt; exact lt_asymm hlt hgt
  rw [hpart, Finset.prod_union hdisj]
  have hswap : (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.2 < p.1), ‖z p.1 - z p.2‖) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), ‖z p.1 - z p.2‖ := by
    refine Finset.prod_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro ⟨i, j⟩ hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h; cases h; rfl
    · intro ⟨i, j⟩ hp; exact ⟨(j, i), by simpa using hp, rfl⟩
    · intro ⟨i, j⟩ _; exact norm_sub_rev (z i) (z j)
  rw [hswap, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ (sq _).symm

/-- `discProd z > 0` if and only if the points `z` are pairwise distinct. -/
theorem discProd_pos_iff_injective {n : ℕ} (z : Fin n → ℂ) :
    0 < discProd z ↔ Function.Injective z := by
  rw [discProd_def]
  constructor
  · intro hpos i j hij
    by_contra hne
    have hzero : ∏ k : Fin n, ∏ l ∈ Finset.univ.erase k, ‖z k - z l‖ = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩) ?_
      simp [hij]
    linarith
  · intro hinj
    refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
    rw [norm_pos_iff, sub_ne_zero]
    exact fun h ↦ (Finset.mem_erase.mp hj).1 (hinj h).symm

/-- Scaling invariance: $\Delta(s \mathbf{z}) = |s|^{n(n-1)} \Delta(\mathbf{z})$. -/
theorem discProd_smul {n : ℕ} (s : ℂ) (z : Fin n → ℂ) :
    discProd (fun i ↦ s * z i) = ‖s‖ ^ (n * (n - 1)) * discProd z := by
  rw [discProd_def, discProd_def]
  have hstep : ∀ i : Fin n,
      (∏ j ∈ Finset.univ.erase i, ‖s * z i - s * z j‖) =
        ‖s‖ ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖ := by
    intro i
    calc ∏ j ∈ Finset.univ.erase i, ‖s * z i - s * z j‖
        = ∏ j ∈ Finset.univ.erase i, (‖s‖ * ‖z i - z j‖) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← mul_sub, norm_mul]
      _ = (∏ _j ∈ Finset.univ.erase i, ‖s‖) * ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖ :=
          Finset.prod_mul_distrib
      _ = ‖s‖ ^ (n - 1) * ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖ := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← pow_mul,
    mul_comm (n - 1) n]

/-- Real scaling invariance: $\Delta(s \mathbf{z}) = |s|^{n(n-1)} \Delta(\mathbf{z})$ for
$s \in \mathbb{R}$. -/
theorem discProd_real_smul {n : ℕ} (s : ℝ) (z : Fin n → ℂ) :
    discProd (fun i ↦ (s : ℂ) * z i) = |s| ^ (n * (n - 1)) * discProd z := by
  simpa [Complex.norm_real] using discProd_smul (s : ℂ) z

/-- Translation invariance of `discProd`. -/
@[simp] theorem discProd_add_const {n : ℕ} (z : Fin n → ℂ) (c : ℂ) :
    discProd (fun i ↦ z i + c) = discProd z := by
  simp [discProd_def]

/-- Rotation invariance of `discProd` under multiplication by a unit complex number. -/
theorem discProd_mul_unit {n : ℕ} {u : ℂ} (hu : ‖u‖ = 1) (z : Fin n → ℂ) :
    discProd (fun i ↦ u * z i) = discProd z := by
  rw [discProd_smul, hu, one_pow, one_mul]

/-- Complex conjugation invariance of `discProd`. -/
@[simp] theorem discProd_conj {n : ℕ} (z : Fin n → ℂ) :
    discProd (fun i ↦ starRingEnd ℂ (z i)) = discProd z := by
  simp only [discProd_def]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← map_sub, Complex.norm_conj]

/-- Relabeling invariance of `discProd` under permutations of `Fin n`. -/
theorem discProd_comp_equiv {n : ℕ} (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    discProd (z ∘ σ) = discProd z := by
  rw [discProd_def, discProd_def]
  refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
  refine Finset.prod_bij (fun j _ ↦ σ j) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (σ.injective h), Finset.mem_univ _⟩
  · intro j₁ _ j₂ _ h; exact σ.injective h
  · intro k hk
    refine ⟨σ.symm k, ?_, σ.apply_symm_apply k⟩
    refine Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hk).1 ?_, Finset.mem_univ _⟩
    simpa using congr_arg σ h
  · intro j _; rfl

/-- Continuity of `discProd` on `Fin n → ℂ`. -/
theorem continuous_discProd {n : ℕ} : Continuous (discProd (n := n)) := by
  unfold discProd
  fun_prop

/-- The normalized discriminant $\overline{\Delta}(\mathbf{z}) = \Delta(\mathbf{z}) / n^n$. -/
noncomputable def normalizedDiscProd {n : ℕ} (z : Fin n → ℂ) : ℝ :=
  discProd z / (n : ℝ) ^ n

/-- Definitional unfolding of `normalizedDiscProd`. -/
theorem normalizedDiscProd_def {n : ℕ} (z : Fin n → ℂ) :
    normalizedDiscProd z = discProd z / (n : ℝ) ^ n := by rfl

/-- `normalizedDiscProd` is nonnegative. -/
theorem normalizedDiscProd_nonneg {n : ℕ} (z : Fin n → ℂ) : 0 ≤ normalizedDiscProd z :=
  div_nonneg (discProd_nonneg z) (by positivity)

@[simp] theorem normalizedDiscProd_zero (z : Fin 0 → ℂ) : normalizedDiscProd z = 1 := by
  simp [normalizedDiscProd_def]

@[simp] theorem normalizedDiscProd_one (z : Fin 1 → ℂ) : normalizedDiscProd z = 1 := by
  simp [normalizedDiscProd_def]

@[simp] theorem normalizedDiscProd_add_const {n : ℕ} (z : Fin n → ℂ) (c : ℂ) :
    normalizedDiscProd (fun i ↦ z i + c) = normalizedDiscProd z := by
  simp [normalizedDiscProd_def]

theorem normalizedDiscProd_mul_unit {n : ℕ} {u : ℂ} (hu : ‖u‖ = 1) (z : Fin n → ℂ) :
    normalizedDiscProd (fun i ↦ u * z i) = normalizedDiscProd z := by
  simp [normalizedDiscProd_def, discProd_mul_unit hu]

@[simp] theorem normalizedDiscProd_conj {n : ℕ} (z : Fin n → ℂ) :
    normalizedDiscProd (fun i ↦ starRingEnd ℂ (z i)) = normalizedDiscProd z := by
  simp [normalizedDiscProd_def]

theorem normalizedDiscProd_comp_equiv {n : ℕ} (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    normalizedDiscProd (z ∘ σ) = normalizedDiscProd z := by
  simp [normalizedDiscProd_def, discProd_comp_equiv]

/-! ### 2. Diameter-2 Feasibility, Supremum, and Attainment -/

/-- A configuration `z : Fin n → ℂ` is diameter-$2$ feasible if all pairwise distances are
$\le 2$. -/
def IsDiamTwoFeasible {n : ℕ} (z : Fin n → ℂ) : Prop :=
  ∀ i j : Fin n, ‖z i - z j‖ ≤ 2

/-- Definitional unfolding of `IsDiamTwoFeasible`. -/
theorem isDiamTwoFeasible_def {n : ℕ} (z : Fin n → ℂ) :
    IsDiamTwoFeasible z = ∀ i j : Fin n, ‖z i - z j‖ ≤ 2 := by rfl

@[simp, grind =] theorem isDiamTwoFeasible_iff {n : ℕ} (z : Fin n → ℂ) :
    IsDiamTwoFeasible z ↔ ∀ i j : Fin n, ‖z i - z j‖ ≤ 2 := by exact Iff.rfl

/-- Diameter-$2$ feasibility is equivalent to `Metric.diam (Set.range z) ≤ 2`. -/
theorem isDiamTwoFeasible_iff_diam_range_le {n : ℕ} (z : Fin n → ℂ) :
    IsDiamTwoFeasible z ↔ Metric.diam (Set.range z) ≤ 2 := by
  constructor
  · intro h
    refine Metric.diam_le_of_forall_dist_le (by norm_num) ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    simpa [dist_eq_norm] using h i j
  · intro h i j
    have hbdd : Bornology.IsBounded (Set.range z) := (Set.finite_range z).isBounded
    simpa [dist_eq_norm] using
      (Metric.dist_le_diam_of_mem hbdd (Set.mem_range_self i) (Set.mem_range_self j)).trans h

theorem IsDiamTwoFeasible.add_const {n : ℕ} {z : Fin n → ℂ} (h : IsDiamTwoFeasible z) (c : ℂ) :
    IsDiamTwoFeasible (fun i ↦ z i + c) := by
  intro i j; simpa using h i j

theorem IsDiamTwoFeasible.mul_unit {n : ℕ} {z : Fin n → ℂ} (h : IsDiamTwoFeasible z)
    {u : ℂ} (hu : ‖u‖ = 1) : IsDiamTwoFeasible (fun i ↦ u * z i) := by
  intro i j; rw [← mul_sub, norm_mul, hu, one_mul]; exact h i j

theorem IsDiamTwoFeasible.conj {n : ℕ} {z : Fin n → ℂ} (h : IsDiamTwoFeasible z) :
    IsDiamTwoFeasible (fun i ↦ starRingEnd ℂ (z i)) := by
  intro i j; rw [← map_sub, Complex.norm_conj]; exact h i j

theorem IsDiamTwoFeasible.comp_equiv {n : ℕ} {z : Fin n → ℂ} (h : IsDiamTwoFeasible z)
    (σ : Equiv.Perm (Fin n)) : IsDiamTwoFeasible (z ∘ σ) :=
  fun i j ↦ h (σ i) (σ j)

/-- A priori upper bound $\Delta(\mathbf{z}) \le 2^{n(n-1)}$ for any diameter-$2$ configuration. -/
theorem IsDiamTwoFeasible.discProd_le_two_pow {n : ℕ} {z : Fin n → ℂ}
    (h : IsDiamTwoFeasible z) : discProd z ≤ (2 : ℝ) ^ (n * (n - 1)) := by
  rw [discProd_def]
  calc ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, ‖z i - z j‖
      ≤ ∏ i : Fin n, ∏ _j ∈ Finset.univ.erase i, (2 : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) ?_
        intro i _
        exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ h i j
    _ = (2 : ℝ) ^ (n * (n - 1)) := by
        simp [Finset.prod_const, Finset.card_erase_of_mem, ← pow_mul, mul_comm (n - 1) n]

/-- The maximum distance product
$\Delta_{\max}(n) = \sup\{\Delta(\mathbf{z}) : \diam(\mathbf{z}) \le 2\}$. -/
noncomputable def deltaMax (n : ℕ) : ℝ :=
  sSup (discProd '' {z : Fin n → ℂ | IsDiamTwoFeasible z})

/-- Definitional unfolding of `deltaMax`. -/
theorem deltaMax_def (n : ℕ) :
    deltaMax n = sSup (discProd '' {z : Fin n → ℂ | IsDiamTwoFeasible z}) := by rfl

/-- The normalized maximum discriminant $\overline{\Delta}_{\max}(n) = \Delta_{\max}(n) / n^n$. -/
noncomputable def normalizedDeltaMax (n : ℕ) : ℝ :=
  deltaMax n / (n : ℝ) ^ n

/-- Definitional unfolding of `normalizedDeltaMax`. -/
theorem normalizedDeltaMax_def (n : ℕ) :
    normalizedDeltaMax n = deltaMax n / (n : ℝ) ^ n := by rfl

private theorem bddAbove_discProd_feasible (n : ℕ) :
    BddAbove (discProd '' {z : Fin n → ℂ | IsDiamTwoFeasible z}) :=
  ⟨(2 : ℝ) ^ (n * (n - 1)), by rintro _ ⟨z, hz, rfl⟩; exact hz.discProd_le_two_pow⟩

private theorem nonempty_discProd_feasible (n : ℕ) :
    (discProd '' {z : Fin n → ℂ | IsDiamTwoFeasible z}).Nonempty :=
  ⟨discProd (0 : Fin n → ℂ), ⟨0, fun _ _ ↦ by simp, rfl⟩⟩

/-- Any diameter-$2$ feasible configuration satisfies $\Delta(\mathbf{z}) \le \Delta_{\max}(n)$. -/
theorem discProd_le_deltaMax {n : ℕ} {z : Fin n → ℂ} (h : IsDiamTwoFeasible z) :
    discProd z ≤ deltaMax n :=
  le_csSup (bddAbove_discProd_feasible n) ⟨z, h, rfl⟩

/-- Any diameter-$2$ feasible configuration satisfies
$\overline{\Delta}(\mathbf{z}) \le \overline{\Delta}_{\max}(n)$. -/
theorem normalizedDiscProd_le_normalizedDeltaMax {n : ℕ} {z : Fin n → ℂ}
    (h : IsDiamTwoFeasible z) : normalizedDiscProd z ≤ normalizedDeltaMax n :=
  div_le_div_of_nonneg_right (discProd_le_deltaMax h) (by positivity)

/-- Upper bound criterion for `deltaMax`. -/
theorem deltaMax_le_of_forall {n : ℕ} {c : ℝ}
    (hc : ∀ z : Fin n → ℂ, IsDiamTwoFeasible z → discProd z ≤ c) : deltaMax n ≤ c :=
  csSup_le (nonempty_discProd_feasible n) (by rintro _ ⟨z, hz, rfl⟩; exact hc z hz)

/-- Upper bound criterion for `normalizedDeltaMax`. -/
theorem normalizedDeltaMax_le_of_forall {n : ℕ} {c : ℝ}
    (hc : ∀ z : Fin n → ℂ, IsDiamTwoFeasible z → normalizedDiscProd z ≤ c) :
    normalizedDeltaMax n ≤ c := by
  rw [normalizedDeltaMax_def]
  have hpos : (0 : ℝ) < (n : ℝ) ^ n := by
    rcases n with _ | m
    · simp
    · positivity
  rw [div_le_iff₀ hpos]
  refine deltaMax_le_of_forall fun z hz ↦ ?_
  have h := hc z hz
  rw [normalizedDiscProd_def, div_le_iff₀ hpos] at h
  exact h

/-- A configuration `z : Fin n → ℂ` is a maximizer if it is diameter-$2$ feasible and attains
`deltaMax n`. -/
def IsMaximizer {n : ℕ} (z : Fin n → ℂ) : Prop :=
  IsDiamTwoFeasible z ∧ discProd z = deltaMax n

/-- Definitional unfolding of `IsMaximizer`. -/
theorem isMaximizer_def {n : ℕ} (z : Fin n → ℂ) :
    IsMaximizer z = (IsDiamTwoFeasible z ∧ discProd z = deltaMax n) := by rfl

@[simp, grind =] theorem isMaximizer_iff {n : ℕ} (z : Fin n → ℂ) :
    IsMaximizer z ↔ IsDiamTwoFeasible z ∧ discProd z = deltaMax n := by exact Iff.rfl

theorem IsMaximizer.feasible {n : ℕ} {z : Fin n → ℂ} (h : IsMaximizer z) :
    IsDiamTwoFeasible z := h.1

theorem IsMaximizer.discProd_eq {n : ℕ} {z : Fin n → ℂ} (h : IsMaximizer z) :
    discProd z = deltaMax n := h.2

theorem IsMaximizer.le_discProd {n : ℕ} {z w : Fin n → ℂ} (hz : IsMaximizer z)
    (hw : IsDiamTwoFeasible w) : discProd w ≤ discProd z := by
  rw [hz.2]; exact discProd_le_deltaMax hw

theorem IsMaximizer.add_const {n : ℕ} {z : Fin n → ℂ} (h : IsMaximizer z) (c : ℂ) :
    IsMaximizer (fun i ↦ z i + c) :=
  ⟨h.1.add_const c, by rw [discProd_add_const, h.2]⟩

theorem IsMaximizer.mul_unit {n : ℕ} {z : Fin n → ℂ} (h : IsMaximizer z)
    {u : ℂ} (hu : ‖u‖ = 1) : IsMaximizer (fun i ↦ u * z i) :=
  ⟨h.1.mul_unit hu, by rw [discProd_mul_unit hu, h.2]⟩

theorem IsMaximizer.conj {n : ℕ} {z : Fin n → ℂ} (h : IsMaximizer z) :
    IsMaximizer (fun i ↦ starRingEnd ℂ (z i)) :=
  ⟨h.1.conj, by rw [discProd_conj, h.2]⟩

theorem IsMaximizer.comp_equiv {n : ℕ} {z : Fin n → ℂ} (h : IsMaximizer z)
    (σ : Equiv.Perm (Fin n)) : IsMaximizer (z ∘ σ) :=
  ⟨h.1.comp_equiv σ, by rw [discProd_comp_equiv, h.2]⟩

/-- Attainment of the supremum $\Delta_{\max}(n)$ (Footnote 1): by translation invariance we may pin
one vertex at the origin, reducing to a compact feasible set on which `discProd` is continuous. -/
theorem exists_isMaximizer (n : ℕ) : ∃ z : Fin n → ℂ, IsMaximizer z := by
  rcases n with _ | m
  · refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    exact le_antisymm (discProd_le_deltaMax (fun i ↦ Fin.elim0 i))
      (deltaMax_le_of_forall fun z _ ↦ by simp)
  · let K : Set (Fin (m + 1) → ℂ) :=
      {z | IsDiamTwoFeasible z ∧ z 0 = 0}
    have hK_sub : K ⊆ Set.pi Set.univ (fun _ ↦ Metric.closedBall (0 : ℂ) 2) := by
      intro z ⟨hf, h0⟩ i _
      simpa [Metric.mem_closedBall, dist_eq_norm, h0] using hf i 0
    have hK_closed : IsClosed K := by
      have h1 : IsClosed {z : Fin (m + 1) → ℂ | IsDiamTwoFeasible z} := by
        have : {z : Fin (m + 1) → ℂ | IsDiamTwoFeasible z} =
            ⋂ i : Fin (m + 1), ⋂ j : Fin (m + 1), {z | ‖z i - z j‖ ≤ 2} := by
          ext z; simp [IsDiamTwoFeasible]
        rw [this]
        exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
          isClosed_le ((continuous_apply i).sub (continuous_apply j)).norm continuous_const
      exact h1.inter (isClosed_eq (continuous_apply 0) continuous_const)
    have hK_compact : IsCompact K :=
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset hK_closed hK_sub
    have hK_ne : K.Nonempty := ⟨0, fun _ _ ↦ by simp, rfl⟩
    obtain ⟨z, hzK, hzmax⟩ := hK_compact.exists_isMaxOn hK_ne continuous_discProd.continuousOn
    refine ⟨z, hzK.1, le_antisymm (discProd_le_deltaMax hzK.1) ?_⟩
    refine deltaMax_le_of_forall fun w hw ↦ ?_
    let w' : Fin (m + 1) → ℂ := fun i ↦ w i + (-w 0)
    have hw'K : w' ∈ K := ⟨hw.add_const (-w 0), by simp [w']⟩
    have hle := hzmax hw'K
    simpa [w'] using hle

/-! ### 3. Roots of Unity and Regular Polygon Benchmarks (`lem:rootsV`) -/

/-- The $n$th roots of unity $\zeta_k = e^{2\pi i k / n}$ on the unit circle. -/
noncomputable def rootsOfUnity (n : ℕ) (k : Fin n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / n)

/-- Definitional unfolding of `rootsOfUnity`. -/
theorem rootsOfUnity_def (n : ℕ) (k : Fin n) :
    rootsOfUnity n k = Complex.exp (2 * Real.pi * Complex.I * (k : ℕ) / n) := by rfl

/-- Every root of unity lies on the unit circle. -/
@[simp] theorem norm_rootsOfUnity (n : ℕ) (k : Fin n) : ‖rootsOfUnity n k‖ = 1 := by
  rw [rootsOfUnity_def]
  have h : (2 * Real.pi * Complex.I * (k : ℕ) / (n : ℂ)) =
      ((2 * Real.pi * (k : ℕ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- The $n$th roots of unity are diameter-$2$ feasible (they lie on the unit circle). -/
theorem isDiamTwoFeasible_rootsOfUnity (n : ℕ) : IsDiamTwoFeasible (rootsOfUnity n) := by
  intro i j
  calc ‖rootsOfUnity n i - rootsOfUnity n j‖
      ≤ ‖rootsOfUnity n i‖ + ‖rootsOfUnity n j‖ := norm_sub_le _ _
    _ = 2 := by norm_num [norm_rootsOfUnity]

/-- The $n$th roots of unity are pairwise distinct. -/
theorem rootsOfUnity_injective (n : ℕ) : Function.Injective (rootsOfUnity n) := by
  intro i j hij
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos i).ne')
  rw [rootsOfUnity_def, rootsOfUnity_def, Complex.exp_eq_exp_iff_exists_int] at hij
  obtain ⟨m, hm⟩ := hij
  have him : 2 * Real.pi * (i : ℕ) / n = 2 * Real.pi * (j : ℕ) / n + m * (2 * Real.pi) := by
    have := congr_arg Complex.im hm
    have hre1 : (2 * (Real.pi : ℂ) * Complex.I * (i : ℕ) / (n : ℂ)).im =
        2 * Real.pi * (i : ℕ) / n := by
      have : (2 * (Real.pi : ℂ) * Complex.I * (i : ℕ) / (n : ℂ)) =
          ((2 * Real.pi * (i : ℕ) / n : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this]; simp
    have hre2 : (2 * (Real.pi : ℂ) * Complex.I * (j : ℕ) / (n : ℂ) +
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im =
        2 * Real.pi * (j : ℕ) / n + m * (2 * Real.pi) := by
      have : (2 * (Real.pi : ℂ) * Complex.I * (j : ℕ) / (n : ℂ) +
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) =
          ((2 * Real.pi * (j : ℕ) / n + m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]; simp
    rw [hre1, hre2] at this; exact this
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have hdiff : ((i : ℤ) - (j : ℤ) : ℝ) = (m : ℝ) * (n : ℝ) := by
    have hmul : 2 * Real.pi * (((i : ℕ) : ℝ) / n - ((j : ℕ) : ℝ) / n) =
        2 * Real.pi * (m : ℝ) := by
      have hA : 2 * Real.pi * (((i : ℕ) : ℝ) / n) = 2 * Real.pi * (i : ℕ) / n := by ring
      have hB : 2 * Real.pi * (((j : ℕ) : ℝ) / n) = 2 * Real.pi * (j : ℕ) / n := by ring
      linarith
    have hdiv : ((i : ℕ) : ℝ) / n - ((j : ℕ) : ℝ) / n = (m : ℝ) :=
      mul_left_cancel₀ hpi hmul
    push_cast
    field_simp [hn.ne'] at hdiv ⊢
    linarith
  have hint : (i : ℤ) - (j : ℤ) = m * (n : ℤ) := by exact_mod_cast hdiff
  have hlt : |(i : ℤ) - (j : ℤ)| < (n : ℤ) := by
    rw [abs_lt]; constructor <;> omega
  have hm0 : m = 0 := by
    by_contra hmne
    have h1 : 1 ≤ |m| := Int.one_le_abs hmne
    have hn_abs : |(n : ℤ)| = (n : ℤ) := abs_of_nonneg (Nat.cast_nonneg n)
    have : (n : ℤ) ≤ |m * (n : ℤ)| := by
      rw [abs_mul, hn_abs]
      nlinarith
    rw [← hint] at this; omega
  subst hm0
  exact Fin.ext (by omega)

/-- Each `rootsOfUnity n k` is an $n$th root of unity: $(\zeta_k)^n = 1$. -/
theorem rootsOfUnity_pow (n : ℕ) (k : Fin n) : (rootsOfUnity n k) ^ n = 1 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos k).ne'
  rw [rootsOfUnity_def, ← Complex.exp_nat_mul]
  have h : (n : ℂ) * (2 * Real.pi * Complex.I * (k : ℕ) / n) =
      (k : ℕ) * (2 * Real.pi * Complex.I) := by
    field_simp [hn]
  rw [h, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

/-- Lemma: for $\zeta_k = e^{2\pi i k / n}$,
$\prod_{i \ne j} |\zeta_i - \zeta_j| = n^n$. -/
theorem discProd_rootsOfUnity (n : ℕ) : discProd (rootsOfUnity n) = (n : ℝ) ^ n := by
  rcases n with _ | m
  · simp
  · set N := m + 1
    let p : Polynomial ℂ := Polynomial.X ^ N - 1
    have hp_monic : p.Monic := Polynomial.monic_X_pow_sub_C 1 (Nat.succ_ne_zero m)
    have hp_deg : p.natDegree = N := by
      change (Polynomial.X ^ N - Polynomial.C (1 : ℂ)).natDegree = N
      exact Polynomial.natDegree_X_pow_sub_C (1 : ℂ)
    have hprod_div : (∏ j : Fin N, (Polynomial.X - Polynomial.C (rootsOfUnity N j))) ∣ p := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro i _ j _ hij
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (rootsOfUnity_injective N |>.ne hij)))
      · intro j _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_one, rootsOfUnity_pow, sub_self]
    have hprod_monic : (∏ j : Fin N, (Polynomial.X - Polynomial.C (rootsOfUnity N j))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _
    have hprod_deg :
        (∏ j : Fin N, (Polynomial.X - Polynomial.C (rootsOfUnity N j))).natDegree = N := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]
      simp
    have hp_eq : p = ∏ j : Fin N, (Polynomial.X - Polynomial.C (rootsOfUnity N j)) := by
      obtain ⟨q, hq⟩ := hprod_div
      have hq_monic : q.Monic := by
        have := hp_monic
        rw [hq] at this
        exact hprod_monic.of_mul_monic_left this
      have hq_deg : q.natDegree = 0 := by
        have hmul : p.natDegree = N + q.natDegree := by
          rw [hq, hprod_monic.natDegree_mul' hq_monic.ne_zero, hprod_deg]
        omega
      have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
      rw [hq, hq1, mul_one]
    have hderiv_eval : ∀ i : Fin N,
        (N : ℂ) * (rootsOfUnity N i) ^ (N - 1) =
          ∏ j ∈ Finset.univ.erase i, (rootsOfUnity N i - rootsOfUnity N j) := by
      intro i
      have h1 : Polynomial.derivative p = Polynomial.C (N : ℂ) * Polynomial.X ^ (N - 1) := by
        simp [p, Polynomial.derivative_sub, Polynomial.derivative_X_pow]
      have h2 : Polynomial.derivative p =
          ∑ k : Fin N, ∏ j ∈ Finset.univ.erase k,
            (Polynomial.X - Polynomial.C (rootsOfUnity N j)) := by
        rw [hp_eq, Polynomial.derivative_prod_finset]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp
      have hev := congr_arg (Polynomial.evalRingHom (rootsOfUnity N i)) (h1.symm.trans h2)
      simp only [map_mul, map_pow, map_sum, map_prod, map_sub, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X] at hev
      rw [Finset.sum_eq_single i] at hev
      · exact hev
      · intro k _ hki
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ i⟩)
          (sub_self _)
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [discProd_def]
    have hnorm : ∀ i : Fin N,
        (∏ j ∈ Finset.univ.erase i, ‖rootsOfUnity N i - rootsOfUnity N j‖) = (N : ℝ) := by
      intro i
      rw [← Complex.norm_prod, ← hderiv_eval i, norm_mul, norm_pow, norm_rootsOfUnity, one_pow,
        mul_one, Complex.norm_natCast]
    simp_rw [hnorm, Finset.prod_const, Finset.card_fin]

/-- Distance between two roots of unity expressed via sine. -/
theorem norm_sub_rootsOfUnity (n : ℕ) (i j : Fin n) :
    ‖rootsOfUnity n i - rootsOfUnity n j‖ =
      2 * |Real.sin (Real.pi * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / n)| := by
  have hce : ∀ a b : ℝ,
      ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ =
        2 * |Real.sin ((a - b) / 2)| := by
    intro a b
    have hfactor : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
        Complex.exp ((((a + b) / 2 : ℝ) : ℂ) * Complex.I) *
          (2 * Complex.I * (Real.sin ((a - b) / 2) : ℂ)) := by
      rw [Complex.ofReal_sin, Complex.sin]
      have h1 : (((a + b) / 2 : ℝ) : ℂ) * Complex.I + (((a - b) / 2 : ℝ) : ℂ) * Complex.I =
          (a : ℂ) * Complex.I := by push_cast; ring
      have h2 : (((a + b) / 2 : ℝ) : ℂ) * Complex.I + -((((a - b) / 2 : ℝ) : ℂ) * Complex.I) =
          (b : ℂ) * Complex.I := by push_cast; ring
      have hneg : -((((a - b) / 2 : ℝ) : ℂ) * Complex.I) =
          -(((a - b) / 2 : ℝ) : ℂ) * Complex.I := by ring
      have h3 : (2 : ℂ) * Complex.I *
          ((Complex.exp (-(((a - b) / 2 : ℝ) : ℂ) * Complex.I) -
            Complex.exp ((((a - b) / 2 : ℝ) : ℂ) * Complex.I)) * Complex.I / 2) =
          Complex.exp ((((a - b) / 2 : ℝ) : ℂ) * Complex.I) -
            Complex.exp (-(((a - b) / 2 : ℝ) : ℂ) * Complex.I) := by
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (Complex.exp (-(((a - b) / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp ((((a - b) / 2 : ℝ) : ℂ) * Complex.I)) * hI2
      rw [h3, mul_sub, ← Complex.exp_add, ← Complex.exp_add, h1, ← hneg, h2]
    rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  have h1 : rootsOfUnity n i = Complex.exp (((2 * Real.pi * (i : ℕ) / n : ℝ) : ℂ) * Complex.I) := by
    rw [rootsOfUnity_def]; congr 1; push_cast; ring
  have h2 : rootsOfUnity n j = Complex.exp (((2 * Real.pi * (j : ℕ) / n : ℝ) : ℂ) * Complex.I) := by
    rw [rootsOfUnity_def]; congr 1; push_cast; ring
  rw [h1, h2, hce]
  congr 3; ring

/-- For every $n$, $\Delta_{\max}(n) > 0$. -/
theorem deltaMax_pos (n : ℕ) : 0 < deltaMax n := by
  have hle := discProd_le_deltaMax (isDiamTwoFeasible_rootsOfUnity n)
  rw [discProd_rootsOfUnity] at hle
  have hpos : (0 : ℝ) < (n : ℝ) ^ n := by
    rcases n with _ | m
    · simp
    · positivity
  linarith

/-- Every maximizer has strictly positive distance product. -/
theorem IsMaximizer.discProd_pos {n : ℕ} {z : Fin n → ℂ} (h : IsMaximizer z) :
    0 < discProd z := by
  rw [h.2]; exact deltaMax_pos n

/-- Every maximizer consists of pairwise distinct points. -/
theorem IsMaximizer.injective {n : ℕ} {z : Fin n → ℂ} (h : IsMaximizer z) :
    Function.Injective z :=
  (discProd_pos_iff_injective z).mp h.discProd_pos

/-- For $n \ge 2$, every maximizer saturates the diameter bound: $\mathrm{diam}(P) = 2$. -/
theorem IsMaximizer.diam_eq_two {n : ℕ} (hn : 2 ≤ n) {z : Fin n → ℂ} (h : IsMaximizer z) :
    Metric.diam (Set.range z) = 2 := by
  have hle : Metric.diam (Set.range z) ≤ 2 := (isDiamTwoFeasible_iff_diam_range_le z).mp h.1
  by_contra hne
  have hlt : Metric.diam (Set.range z) < 2 := lt_of_le_of_ne hle hne
  have hpos : 0 < Metric.diam (Set.range z) := by
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    have hd : 0 < dist (z ⟨0, by omega⟩) (z ⟨1, by omega⟩) :=
      dist_pos.mpr (h.injective.ne h01)
    exact hd.trans_le (Metric.dist_le_diam_of_mem (Set.finite_range z).isBounded
      (Set.mem_range_self _) (Set.mem_range_self _))
  let s : ℝ := 2 / Metric.diam (Set.range z)
  have hs1 : 1 < s := by
    rw [one_lt_div hpos]; exact hlt
  have hs0 : 0 < s := by linarith
  let w : Fin n → ℂ := fun i ↦ (s : ℂ) * z i
  have hw_feas : IsDiamTwoFeasible w := by
    intro i j
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    have hij : ‖z i - z j‖ ≤ Metric.diam (Set.range z) := by
      simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem (Set.finite_range z).isBounded
        (Set.mem_range_self i) (Set.mem_range_self j)
    calc s * ‖z i - z j‖ ≤ s * Metric.diam (Set.range z) :=
          mul_le_mul_of_nonneg_left hij hs0.le
      _ = 2 := div_mul_cancel₀ 2 hpos.ne'
  have hpow : 1 < s ^ (n * (n - 1)) :=
    one_lt_pow₀ hs1 (Nat.mul_pos (by omega) (by omega)).ne'
  have hgt : discProd z < discProd w := by
    rw [show discProd w = |s| ^ (n * (n - 1)) * discProd z from discProd_real_smul s z,
      abs_of_pos hs0]
    exact lt_mul_of_one_lt_left h.discProd_pos hpow
  linarith [h.le_discProd hw_feas]

/-- Regular odd $n$-gon rescaled to diameter $2$: $z_k = \cos(\pi/(2n))^{-1} \zeta_k$. -/
noncomputable def regularOddDiamTwo (n : ℕ) (k : Fin n) : ℂ :=
  ((Real.cos (Real.pi / (2 * n)))⁻¹ : ℝ) * rootsOfUnity n k

/-- Definitional unfolding of `regularOddDiamTwo`. -/
theorem regularOddDiamTwo_def (n : ℕ) (k : Fin n) :
    regularOddDiamTwo n k = ((Real.cos (Real.pi / (2 * n)))⁻¹ : ℝ) * rootsOfUnity n k := by rfl

/-- For odd $n \ge 3$, the rescaled regular $n$-gon is diameter-$2$ feasible. -/
theorem isDiamTwoFeasible_regularOddDiamTwo {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    IsDiamTwoFeasible (regularOddDiamTwo n) := by
  intro i j
  have hnpos : (0 : ℝ) < n := by positivity
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * n)) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · linarith [Real.pi_pos, div_pos Real.pi_pos (show (0 : ℝ) < 2 * n by positivity)]
    · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos, (show (3 : ℝ) ≤ n by exact_mod_cast hn)]
  rw [regularOddDiamTwo_def, regularOddDiamTwo_def, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr hcos_pos.le), norm_sub_rootsOfUnity]
  rw [inv_mul_le_iff₀ hcos_pos]
  obtain ⟨m, rfl⟩ := hodd
  set d : ℕ := Int.natAbs ((i : ℤ) - (j : ℤ))
  have hd_lt : d < 2 * m + 1 := by
    have : |(i : ℤ) - (j : ℤ)| < (2 * m + 1 : ℤ) := by rw [abs_lt]; constructor <;> omega
    exact Int.ofNat_lt.mp (by simpa [d] using this)
  have hsin_eq : |Real.sin (Real.pi * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / (2 * m + 1 : ℕ))| =
      Real.sin (Real.pi * (d : ℝ) / (2 * m + 1 : ℕ)) := by
    have habs : |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| = (d : ℝ) := by
      have hcast : ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) = (((i : ℤ) - (j : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [hcast, ← Int.cast_abs, Int.abs_eq_natAbs]
      simp [d]
    have h1 : |Real.sin (Real.pi * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / (2 * m + 1 : ℕ))| =
        |Real.sin (Real.pi * (d : ℝ) / (2 * m + 1 : ℕ))| := by
      by_cases hsign : (0 : ℝ) ≤ ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)
      · rw [← habs, abs_of_nonneg hsign]
      · have hneg : ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) = -(d : ℝ) := by
          rw [← habs, abs_of_neg (not_le.mp hsign), neg_neg]
        rw [hneg, mul_neg, neg_div, Real.sin_neg, abs_neg]
    rw [h1, abs_of_nonneg]
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    rw [div_le_iff₀ hnpos]
    have : (d : ℝ) ≤ (2 * m + 1 : ℕ) := by exact_mod_cast hd_lt.le
    nlinarith [Real.pi_pos]
  rw [hsin_eq]
  have hstep : Real.sin (Real.pi * (d : ℝ) / (2 * m + 1 : ℕ)) ≤
      Real.cos (Real.pi / (2 * (2 * m + 1 : ℕ))) := by
    rw [← Real.sin_pi_div_two_sub]
    have harg_eq : Real.pi / 2 - Real.pi / (2 * (2 * m + 1 : ℕ)) =
        Real.pi * (m : ℝ) / (2 * m + 1 : ℕ) := by
      push_cast; field_simp [hnpos.ne']; ring
    rw [harg_eq]
    by_cases hdm : d ≤ m
    · refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
      · linarith [Real.pi_pos, show (0 : ℝ) ≤ Real.pi * d / (2 * m + 1 : ℕ) by positivity]
      · rw [div_le_div_iff₀ hnpos (by norm_num)]
        have : (2 * m : ℝ) ≤ (2 * m + 1 : ℕ) := by push_cast; linarith
        nlinarith [Real.pi_pos]
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hdm) Real.pi_pos.le) hnpos.le
    · have hdm' : 2 * m + 1 - d ≤ m := by omega
      have hsym : Real.sin (Real.pi * (d : ℝ) / (2 * m + 1 : ℕ)) =
          Real.sin (Real.pi * ((2 * m + 1 - d : ℕ) : ℝ) / (2 * m + 1 : ℕ)) := by
        rw [← Real.sin_pi_sub]
        congr 1
        rw [Nat.cast_sub hd_lt.le]
        field_simp [hnpos.ne']
      rw [hsym]
      refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_
      · linarith [Real.pi_pos,
          show (0 : ℝ) ≤ Real.pi * ((2 * m + 1 - d : ℕ) : ℝ) / (2 * m + 1 : ℕ) by positivity]
      · rw [div_le_div_iff₀ hnpos (by norm_num)]
        have : (2 * m : ℝ) ≤ (2 * m + 1 : ℕ) := by push_cast; linarith
        nlinarith [Real.pi_pos]
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hdm') Real.pi_pos.le) hnpos.le
  nlinarith

/-- Normalized discriminant of the diameter-$2$ regular odd $n$-gon:
$\overline{\Delta} = \cos(\pi/(2n))^{-n(n-1)}$. -/
theorem normalizedDiscProd_regularOddDiamTwo {n : ℕ} (hn : 3 ≤ n) :
    normalizedDiscProd (regularOddDiamTwo n) =
      ((Real.cos (Real.pi / (2 * n))) ^ (n * (n - 1)))⁻¹ := by
  have hcos_pos : 0 < Real.cos (Real.pi / (2 * n)) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · linarith [Real.pi_pos, div_pos Real.pi_pos (show (0 : ℝ) < 2 * n by positivity)]
    · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos, (show (3 : ℝ) ≤ n by exact_mod_cast hn)]
  rw [normalizedDiscProd_def]
  have hdisc : discProd (regularOddDiamTwo n) =
      ((Real.cos (Real.pi / (2 * n))) ^ (n * (n - 1)))⁻¹ * (n : ℝ) ^ n := by
    have : regularOddDiamTwo n = fun k ↦ (((Real.cos (Real.pi / (2 * n)))⁻¹ : ℝ) : ℂ) *
        rootsOfUnity n k := rfl
    rw [this, discProd_real_smul, abs_of_pos (inv_pos.mpr hcos_pos), inv_pow,
      discProd_rootsOfUnity]
  rw [hdisc, mul_div_cancel_right₀ _ (by positivity)]

/-- Asymptotic limit for the rescaling factor:
$\cos(\pi/(2n))^{-n(n-1)} \to e^{\pi^2 / 8}$ as $n \to \infty$. -/
theorem tendsto_inv_cos_pi_div_two_mul_pow :
    Tendsto (fun n : ℕ ↦ ((Real.cos (Real.pi / (2 * (n : ℝ)))) ^ (n * (n - 1)))⁻¹)
      atTop (𝓝 (Real.exp (Real.pi ^ 2 / 8))) := by
  suffices hlog : Tendsto (fun n : ℕ ↦
      -(n * (n - 1) : ℝ) * Real.log (Real.cos (Real.pi / (2 * (n : ℝ)))))
      atTop (𝓝 (Real.pi ^ 2 / 8)) by
    have hexp := (Real.continuous_exp.tendsto _).comp hlog
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hcos_pos : 0 < Real.cos (Real.pi / (2 * (n : ℝ))) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · linarith [Real.pi_pos, div_pos Real.pi_pos (show (0 : ℝ) < 2 * (n : ℝ) by positivity)]
      · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.pi_pos, (show (2 : ℝ) ≤ n by exact_mod_cast hn)]
    have hcast : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    simp only [Function.comp_apply, neg_mul, Real.exp_neg]
    rw [mul_comm, Real.exp_mul, Real.exp_log hcos_pos, ← hcast, Real.rpow_natCast]
  have hcos_bounds : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      1 - x ^ 2 / 2 ≤ Real.cos x ∧ Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 * (5 / 96) := by
    intro x hx0 hx1
    refine ⟨Real.one_sub_sq_div_two_le_cos, ?_⟩
    have h := (abs_le.mp (Real.cos_bound (show |x| ≤ 1 by rwa [abs_of_nonneg hx0]))).2
    rw [abs_of_nonneg hx0] at h
    linarith
  have hlow : Tendsto (fun n : ℕ ↦
      (n * (n - 1) : ℝ) * ((Real.pi / (2 * (n : ℝ))) ^ 2 / 2 -
        (Real.pi / (2 * (n : ℝ))) ^ 4 * (5 / 96))) atTop (𝓝 (Real.pi ^ 2 / 8)) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.pi ^ 2 / 8 * (1 - 1 / (n : ℝ)) -
        Real.pi ^ 4 * (5 / 1536) * ((1 : ℝ) / (n : ℝ) ^ 2 - 1 / (n : ℝ) ^ 3))
        atTop (𝓝 (Real.pi ^ 2 / 8 * (1 - 0) - Real.pi ^ 4 * (5 / 1536) * (0 - 0))) := by
      refine Tendsto.sub ?_ ?_
      · exact (tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).const_mul _
      · refine Tendsto.const_mul _ (Tendsto.sub ?_ ?_)
        · exact tendsto_const_nhds.div_atTop
            ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
        · exact tendsto_const_nhds.div_atTop
            ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simp only [sub_zero, mul_one, mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]; ring
  have hhigh : Tendsto (fun n : ℕ ↦
      (n * (n - 1) : ℝ) * ((Real.pi / (2 * (n : ℝ))) ^ 2 / 2 +
        (Real.pi / (2 * (n : ℝ))) ^ 4 / 2)) atTop (𝓝 (Real.pi ^ 2 / 8)) := by
    have h1 : Tendsto (fun n : ℕ ↦ Real.pi ^ 2 / 8 * (1 - 1 / (n : ℝ)) +
        Real.pi ^ 4 / 32 * ((1 : ℝ) / (n : ℝ) ^ 2 - 1 / (n : ℝ) ^ 3))
        atTop (𝓝 (Real.pi ^ 2 / 8 * (1 - 0) + Real.pi ^ 4 / 32 * (0 - 0))) := by
      refine Tendsto.add ?_ ?_
      · exact (tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).const_mul _
      · refine Tendsto.const_mul _ (Tendsto.sub ?_ ?_)
        · exact tendsto_const_nhds.div_atTop
            ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
        · exact tendsto_const_nhds.div_atTop
            ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simp only [sub_zero, mul_one, mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with n hn
    set x := Real.pi / (2 * (n : ℝ))
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [Real.pi_le_four]
    have hcos_le := (hcos_bounds x hx0 hx1).2
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hcos_pos : 0 < Real.cos x := by linarith [(hcos_bounds x hx0 hx1).1]
    have hlog_le : Real.log (Real.cos x) ≤ Real.cos x - 1 := Real.log_le_sub_one_of_pos hcos_pos
    have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith
    nlinarith
  · filter_upwards [eventually_ge_atTop 4] with n hn
    set x := Real.pi / (2 * (n : ℝ))
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn
      linarith [Real.pi_le_four]
    have hcos_ge := (hcos_bounds x hx0 hx1).1
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have hu_pos : 0 < 1 - x ^ 2 / 2 := by nlinarith
    have hlog_ge : -x ^ 2 / 2 - x ^ 4 / 2 ≤ Real.log (Real.cos x) := by
      have h1 : Real.log (1 - x ^ 2 / 2) ≤ Real.log (Real.cos x) :=
        Real.log_le_log hu_pos hcos_ge
      have h2 : -(x ^ 2 / 2) / (1 - x ^ 2 / 2) ≤ Real.log (1 - x ^ 2 / 2) := by
        have := Real.one_sub_inv_le_log_of_pos hu_pos
        have heq : 1 - (1 - x ^ 2 / 2)⁻¹ = -(x ^ 2 / 2) / (1 - x ^ 2 / 2) := by
          rw [eq_div_iff hu_pos.ne', sub_mul, inv_mul_cancel₀ hu_pos.ne']
          ring
        linarith
      have h3 : -x ^ 2 / 2 - x ^ 4 / 2 ≤ -(x ^ 2 / 2) / (1 - x ^ 2 / 2) := by
        rw [le_div_iff₀ hu_pos]
        have hx4 : 0 ≤ x ^ 4 := by positivity
        nlinarith [mul_nonneg hx4 (sub_nonneg.mpr hx2)]
      linarith
    have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith
    nlinarith

/-! ### 4. Diameter Graph, Odd-Cycle-with-Pendants, Congruence, and Conjecture -/

/-- The diameter graph of a configuration `z : Fin n → ℂ` under the diameter-$2$ normalization:
two distinct indices `i` and `j` are adjacent iff `‖z i - z j‖ = 2`. -/
def diameterGraph {n : ℕ} (z : Fin n → ℂ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j ↦ ‖z i - z j‖ = 2

@[simp, grind =] theorem diameterGraph_adj {n : ℕ} (z : Fin n → ℂ) (i j : Fin n) :
    (diameterGraph z).Adj i j ↔ i ≠ j ∧ ‖z i - z j‖ = 2 := by
  rw [diameterGraph, SimpleGraph.fromRel_adj, norm_sub_rev (z j) (z i), or_self]

/-- For a maximizer with $n \ge 2$, adjacency in `diameterGraph z` coincides with achieving
the diameter `Metric.diam (Set.range z)`. -/
theorem diameterGraph_adj_iff_diam {n : ℕ} (hn : 2 ≤ n) {z : Fin n → ℂ} (hz : IsMaximizer z)
    (i j : Fin n) :
    (diameterGraph z).Adj i j ↔ i ≠ j ∧ dist (z i) (z j) = Metric.diam (Set.range z) := by
  rw [diameterGraph_adj, hz.diam_eq_two hn, dist_eq_norm]

/-- Translation preserves `diameterGraph`. -/
@[simp] theorem diameterGraph_add_const {n : ℕ} (z : Fin n → ℂ) (c : ℂ) :
    diameterGraph (fun i ↦ z i + c) = diameterGraph z := by
  ext i j; simp

/-- Rotation by a unit complex number preserves `diameterGraph`. -/
theorem diameterGraph_mul_unit {n : ℕ} {u : ℂ} (hu : ‖u‖ = 1) (z : Fin n → ℂ) :
    diameterGraph (fun i ↦ u * z i) = diameterGraph z := by
  ext i j
  simp only [diameterGraph_adj, ← mul_sub, norm_mul, hu, one_mul]

/-- Complex conjugation preserves `diameterGraph`. -/
@[simp] theorem diameterGraph_conj {n : ℕ} (z : Fin n → ℂ) :
    diameterGraph (fun i ↦ starRingEnd ℂ (z i)) = diameterGraph z := by
  ext i j
  simp only [diameterGraph_adj, ← map_sub, Complex.norm_conj]

/-- A permutation of indices induces an isomorphism of diameter graphs. -/
def diameterGraphCompEquivIso {n : ℕ} (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    diameterGraph (z ∘ σ) ≃g diameterGraph z where
  toEquiv := σ
  map_rel_iff' := by
    intro i j
    simp [diameterGraph_adj, σ.injective.eq_iff]

/-- A graph consists of an odd cycle together possibly with pendant vertices attached to vertices of
the cycle (with no chords on the cycle and no edges between non-cycle vertices). -/
def IsOddCycleWithPendants {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ Odd c.length ∧
    (∀ a ∈ c.support, ∀ b ∈ c.support, G.Adj a b ↔ s(a, b) ∈ c.edges) ∧
    ∀ v, v ∉ c.support → ∃ w ∈ c.support, ∀ x, G.Adj v x ↔ x = w

/-- Definitional unfolding of `IsOddCycleWithPendants`. -/
theorem isOddCycleWithPendants_def {V : Type*} (G : SimpleGraph V) :
    IsOddCycleWithPendants G =
      (∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ Odd c.length ∧
        (∀ a ∈ c.support, ∀ b ∈ c.support, G.Adj a b ↔ s(a, b) ∈ c.edges) ∧
        ∀ v, v ∉ c.support → ∃ w ∈ c.support, ∀ x, G.Adj v x ↔ x = w) := by rfl

/-- Any graph satisfying `IsOddCycleWithPendants` is connected. -/
theorem IsOddCycleWithPendants.connected {V : Type*} {G : SimpleGraph V}
    (h : IsOddCycleWithPendants G) : G.Connected := by
  classical
  obtain ⟨u, c, _, _, _, hpend⟩ := h
  have hreach_u : ∀ v : V, G.Reachable v u := by
    intro v
    by_cases hv : v ∈ c.support
    · exact ((c.takeUntil v hv).reverse).reachable
    · obtain ⟨w, hw, hvw⟩ := hpend v hv
      exact (SimpleGraph.Adj.reachable ((hvw w).mpr rfl)).trans
        ((c.takeUntil w hw).reverse).reachable
  exact @SimpleGraph.Connected.mk V G (fun v w ↦ (hreach_u v).trans (hreach_u w).symm) ⟨u⟩

/-- Every finite graph satisfying `IsOddCycleWithPendants` is unicyclic. -/
theorem IsOddCycleWithPendants.isUnicyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : IsOddCycleWithPendants G) : G.IsUnicyclic := by
  classical
  rw [SimpleGraph.isUnicyclic_iff]
  refine ⟨h.connected, ?_⟩
  obtain ⟨u, c, hc, _, hchords, hpend⟩ := h
  let S : Finset V := c.support.toFinset
  let Ecyc : Finset (Sym2 V) := c.edges.toFinset
  have hEcyc_sub : Ecyc ⊆ G.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset]
    exact c.edges_subset_edgeSet (List.mem_toFinset.mp he)
  have hEcyc_card : Ecyc.card = S.card := by
    have h1 : Ecyc.card = c.edges.length := List.toFinset_card_of_nodup hc.edges_nodup
    have h2 : c.edges.length = c.length := c.length_edges
    have h3 : c.support.tail.Nodup := hc.support_nodup
    have h4 : c.support.tail.toFinset = S := by
      ext v
      simp only [S, List.mem_toFinset]
      constructor
      · intro hv; exact List.mem_of_mem_tail hv
      · intro hv
        have hhead : c.support = u :: c.support.tail := by
          cases hsupp : c.support with
          | nil => exact absurd hsupp c.support_ne_nil
          | cons a t =>
            have ha : a = u := by simpa [hsupp] using c.head_support
            simp [ha]
        rw [hhead, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact c.end_mem_tail_support (mt SimpleGraph.Walk.eq_nil_iff_nil.mpr hc.ne_nil)
        · exact hv
    have h5 : S.card = c.support.tail.length := by
      rw [← h4, List.toFinset_card_of_nodup h3]
    have h6 : c.support.tail.length = c.length := by
      have := c.length_support
      cases hsupp : c.support with
      | nil => exact absurd hsupp c.support_ne_nil
      | cons _ t => simp [hsupp] at this ⊢; omega
    omega
  have hchoice : ∀ v : V, v ∉ S → ∃ w ∈ S, ∀ x, G.Adj v x ↔ x = w := by
    intro v hv
    obtain ⟨w, hw, hvw⟩ := hpend v (by simpa [S] using hv)
    exact ⟨w, List.mem_toFinset.mpr hw, hvw⟩
  let Epend : Finset (Sym2 V) := G.edgeFinset \ Ecyc
  have hdisj : Disjoint Ecyc Epend := Finset.disjoint_sdiff
  have hunion : Ecyc ∪ Epend = G.edgeFinset := Finset.union_sdiff_of_subset hEcyc_sub
  have hEpend_card : Epend.card = (Finset.univ \ S).card := by
    symm
    refine Finset.card_bij (fun v hv ↦ s(v, (hchoice v (Finset.mem_sdiff.mp hv).2).choose))
      ?_ ?_ ?_
    · intro v hv
      have hvS : v ∉ S := (Finset.mem_sdiff.mp hv).2
      have hw := (hchoice v hvS).choose_spec
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · rw [SimpleGraph.mem_edgeFinset]
        exact (hw.2 _).mpr rfl
      · intro hmem
        have hv_in : v ∈ c.support :=
          c.fst_mem_support_of_mem_edges (List.mem_toFinset.mp hmem)
        exact hvS (List.mem_toFinset.mpr hv_in)
    · intro v₁ hv₁ v₂ hv₂ heq
      have hv₁S : v₁ ∉ S := (Finset.mem_sdiff.mp hv₁).2
      have hv₂S : v₂ ∉ S := (Finset.mem_sdiff.mp hv₂).2
      have hw₂S : (hchoice v₂ hv₂S).choose ∈ S := (hchoice v₂ hv₂S).choose_spec.1
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · rfl
      · exact absurd hw₂S hv₁S
    · intro e he
      obtain ⟨heG, heNotCyc⟩ := Finset.mem_sdiff.mp he
      rw [SimpleGraph.mem_edgeFinset] at heG
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := heG
        by_cases ha : a ∈ S
        · by_cases hb : b ∈ S
          · exfalso
            exact heNotCyc (List.mem_toFinset.mpr
              ((hchords a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb)).mp hab))
          · refine ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩, ?_⟩
            have hw := (hchoice b hb).choose_spec
            have hba : a = (hchoice b hb).choose := (hw.2 a).mp hab.symm
            rw [← hba, Sym2.eq_swap]
        · refine ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩, ?_⟩
          have hw := (hchoice a ha).choose_spec
          have hab' : b = (hchoice a ha).choose := (hw.2 b).mp hab
          rw [← hab']
  have hS_sub : S ⊆ Finset.univ := Finset.subset_univ S
  calc G.edgeFinset.card
      = (Ecyc ∪ Epend).card := by rw [hunion]
    _ = Ecyc.card + Epend.card := Finset.card_union_of_disjoint hdisj
    _ = S.card + (Finset.univ \ S).card := by rw [hEcyc_card, hEpend_card]
    _ = (S ∪ (Finset.univ \ S)).card := (Finset.card_union_of_disjoint Finset.disjoint_sdiff).symm
    _ = Fintype.card V := by rw [Finset.union_sdiff_of_subset hS_sub, Finset.card_univ]

/-- Two $n$-point configurations in $\mathbb{C}$ are congruent (up to translation, rotation, and
relabeling) if one is obtained from the other by a direct Euclidean isometry and permutation. -/
def IsCongruent {n : ℕ} (z w : Fin n → ℂ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (u c : ℂ), ‖u‖ = 1 ∧ ∀ i : Fin n, z (σ i) = u * w i + c

/-- Definitional unfolding of `IsCongruent`. -/
theorem isCongruent_def {n : ℕ} (z w : Fin n → ℂ) :
    IsCongruent z w =
      (∃ (σ : Equiv.Perm (Fin n)) (u c : ℂ), ‖u‖ = 1 ∧ ∀ i : Fin n, z (σ i) = u * w i + c) := by
  rfl

theorem IsCongruent.refl {n : ℕ} (z : Fin n → ℂ) : IsCongruent z z :=
  ⟨Equiv.refl _, 1, 0, by simp, fun _ ↦ by simp⟩

theorem IsCongruent.symm {n : ℕ} {z w : Fin n → ℂ} (h : IsCongruent z w) : IsCongruent w z := by
  obtain ⟨σ, u, c, hu, heq⟩ := h
  have hu0 : u ≠ 0 := by intro h0; simp [h0] at hu
  refine ⟨σ.symm, u⁻¹, -(u⁻¹ * c), by rw [norm_inv, hu, inv_one], fun i ↦ ?_⟩
  have hi := heq (σ.symm i)
  rw [σ.apply_symm_apply] at hi
  calc w (σ.symm i) = u⁻¹ * (u * w (σ.symm i) + c) + -(u⁻¹ * c) := by
        field_simp [hu0]; ring
    _ = u⁻¹ * z i + -(u⁻¹ * c) := by rw [← hi]

theorem IsCongruent.trans {n : ℕ} {z w v : Fin n → ℂ} (h1 : IsCongruent z w)
    (h2 : IsCongruent w v) : IsCongruent z v := by
  obtain ⟨σ₁, u₁, c₁, hu₁, heq₁⟩ := h1
  obtain ⟨σ₂, u₂, c₂, hu₂, heq₂⟩ := h2
  refine ⟨σ₂.trans σ₁, u₁ * u₂, u₁ * c₂ + c₁, by rw [norm_mul, hu₁, hu₂, mul_one], fun i ↦ ?_⟩
  simp only [Equiv.trans_apply, heq₁ (σ₂ i), heq₂ i]
  ring

/-- The active constraint set $\mathcal{A}(\mathbf{z})$ of the nonlinear program `(NLP)`:
ordered pairs `(j, k)` with `j < k` and $|z_k - z_j|^2 = 4$. -/
def nlpActiveSet {n : ℕ} (z : Fin n → ℂ) : Set (Fin n × Fin n) :=
  {p | p.1 < p.2 ∧ ‖z p.2 - z p.1‖ ^ 2 = 4}

/-- Definitional unfolding of `nlpActiveSet`. -/
theorem nlpActiveSet_def {n : ℕ} (z : Fin n → ℂ) :
    nlpActiveSet z = {p | p.1 < p.2 ∧ ‖z p.2 - z p.1‖ ^ 2 = 4} := by rfl

@[simp, grind =] theorem mem_nlpActiveSet_iff {n : ℕ} {z : Fin n → ℂ} {p : Fin n × Fin n} :
    p ∈ nlpActiveSet z ↔ p.1 < p.2 ∧ ‖z p.2 - z p.1‖ ^ 2 = 4 := by exact Iff.rfl

/-- Conjecture: structural and symmetry predictions for
diameter-$2$ maximizers of $\Delta$ for $n \ge 3$ (with clause (iii) applying for even $n \ge 6$,
since $n = 4$ has diameter graph $C_3$ with one pendant edge). -/
def ConjectureExtrPolygonProperties : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (z : Fin n → ℂ), IsMaximizer z →
    (Odd n → IsCongruent z (regularOddDiamTwo n)) ∧
    (Even n →
      (∃ (u c : ℂ), ‖u‖ = 1 ∧ u * starRingEnd ℂ c + c = 0 ∧
        Set.range (fun i ↦ u * starRingEnd ℂ (z i) + c) = Set.range z) ∧
      (6 ∣ n → ∃ c : ℂ,
        Set.range (fun i ↦ Complex.exp (2 * Real.pi * Complex.I / 3) * (z i - c) + c) =
          Set.range z) ∧
      (6 ≤ n → ∃ (u : Fin n) (c : (diameterGraph z).Walk u u),
        c.IsCycle ∧ c.length = n - 3 ∧
        (∀ a ∈ c.support, ∀ b ∈ c.support, (diameterGraph z).Adj a b ↔ s(a, b) ∈ c.edges) ∧
        ∀ v, v ∉ c.support → ∃ w ∈ c.support, ∀ x, (diameterGraph z).Adj v x ↔ x = w))

/-- Definitional unfolding of `ConjectureExtrPolygonProperties`. -/
theorem conjectureExtrPolygonProperties_def :
    ConjectureExtrPolygonProperties =
      (∀ (n : ℕ), 3 ≤ n → ∀ (z : Fin n → ℂ), IsMaximizer z →
        (Odd n → IsCongruent z (regularOddDiamTwo n)) ∧
        (Even n →
          (∃ (u c : ℂ), ‖u‖ = 1 ∧ u * starRingEnd ℂ c + c = 0 ∧
            Set.range (fun i ↦ u * starRingEnd ℂ (z i) + c) = Set.range z) ∧
          (6 ∣ n → ∃ c : ℂ,
            Set.range (fun i ↦ Complex.exp (2 * Real.pi * Complex.I / 3) * (z i - c) + c) =
              Set.range z) ∧
          (6 ≤ n → ∃ (u : Fin n) (c : (diameterGraph z).Walk u u),
            c.IsCycle ∧ c.length = n - 3 ∧
            (∀ a ∈ c.support, ∀ b ∈ c.support, (diameterGraph z).Adj a b ↔ s(a, b) ∈ c.edges) ∧
            ∀ v, v ∉ c.support → ∃ w ∈ c.support, ∀ x, (diameterGraph z).Adj v x ↔ x = w))) := by
  rfl

end Papers.arxiv_2603_07088
