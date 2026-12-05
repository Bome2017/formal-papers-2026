module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Goncalo Oliveira, "Critical points of point charge potentials along lines", arXiv:2609.00336,
https://arxiv.org/abs/2609.00336. Original paper copyright (c) 2026 Goncalo Oliveira, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2609_00336/README.md. -/

public import PaperLib.Analysis.Approximation.HaarSubspace
public import Papers.arxiv_2609_00336.Defs

import Papers.arxiv_2609_00336.LocalPerturbation
import Papers.arxiv_2609_00336.MorseCount
import Papers.arxiv_2609_00336.MorseGeneric
import Papers.arxiv_2609_00336.TaylorModel

/-!
# Nonsingularity of the Evaluation Matrix and the One-Dimensional Haar System

Nonsingularity of the `2N × 2N` evaluation matrix `Papers.arxiv_2609_00336.haarEvalMatrix`, the
`2N - 1` zero-counting bound on `Papers.arxiv_2609_00336.haarDomain`, and the `2N`-dimensional
continuous Haar subspace on `ℝ` when all transverse distances are strictly positive:

1. Establishes `Papers.arxiv_2609_00336.det_haarEvalMatrix_ne_zero` (for nonnegative transverse
   coordinates `0 ≤ b j`) and `Papers.arxiv_2609_00336.det_haarEvalMatrix_abs_ne_zero` (for
   pairwise distinct reduced profiles `(a j, |b j|)`), proving nonsingularity of the `2N × 2N`
   evaluation matrix via the planar collinear point-charge potential on nonzero left-kernel entries,
   local vanishing-order lower bounds at off-axis critical pairs and degenerate on-axis critical
   points, generic Morse perturbation, and the global `m - 1` Morse critical-point count.
2. Deduces `Papers.arxiv_2609_00336.card_zeros_haarFamily_le`, showing that any nontrivial linear
   combination of the `2N` functions `haarEvenBasis p (a j) (b j)` and `haarOddBasis p (a j) (b j)`
   has finitely many zeros in `haarDomain a b`, of cardinality at most `2 * N - 1`, together with
   non-vanishing (`Papers.arxiv_2609_00336.haarLinearComb_ne_zero_on_haarDomain`) and the
   identically-zero equivalence
   (`Papers.arxiv_2609_00336.haarLinearComb_eq_zero_on_haarDomain_iff`).
3. Constructs the continuous maps `Papers.arxiv_2609_00336.haarEvenContMap`,
   `Papers.arxiv_2609_00336.haarOddContMap`, `Papers.arxiv_2609_00336.haarFamilyContMap`, and
   their linear span `Papers.arxiv_2609_00336.haarSubspace` when `∀ j, 0 < b j`, proving linear
   independence (`Papers.arxiv_2609_00336.linearIndependent_haarFamilyContMap`) and the
   Haar-subspace property `ContinuousMap.IsHaarSubspace (haarSubspace p a b hb) (2 * N)`
   (`Papers.arxiv_2609_00336.isHaarSubspace_haarSubspace`).

## Main declarations

- `Papers.arxiv_2609_00336.det_haarEvalMatrix_ne_zero`,
  `Papers.arxiv_2609_00336.det_haarEvalMatrix_abs_ne_zero`: nonsingularity of `haarEvalMatrix`.
- `Papers.arxiv_2609_00336.card_zeros_haarFamily_le`: finiteness and `≤ 2 * N - 1` root-count
  bound on `haarDomain a b` for nontrivial linear combinations of the `2N` Haar basis functions.
- `Papers.arxiv_2609_00336.haarLinearComb_ne_zero_on_haarDomain`,
  `Papers.arxiv_2609_00336.haarLinearComb_eq_zero_on_haarDomain_iff`: non-vanishing on
  `haarDomain a b` of nontrivial linear combinations.
- `Papers.arxiv_2609_00336.continuous_haarEvenBasis`,
  `Papers.arxiv_2609_00336.continuous_haarOddBasis`,
  `Papers.arxiv_2609_00336.haarEvenContMap`, `Papers.arxiv_2609_00336.haarOddContMap`,
  `Papers.arxiv_2609_00336.haarFamilyContMap`, `Papers.arxiv_2609_00336.haarSubspace`:
  continuous Haar basis maps and spanned subspace of `C(ℝ, ℝ)` when `b` avoids zero.
- `Papers.arxiv_2609_00336.linearIndependent_haarFamilyContMap`,
  `Papers.arxiv_2609_00336.isHaarSubspace_haarSubspace`: linear independence and
  `2N`-dimensional Haar subspace theorem on `ℝ`.

## Source correspondence

Corresponds to `line_restriction.tex`:
- Section 4:
  - `\label{prop:evaluation}`, `\label{eq:Ub}`:
    `Papers.arxiv_2609_00336.det_haarEvalMatrix_ne_zero`,
    `Papers.arxiv_2609_00336.det_haarEvalMatrix_abs_ne_zero`.
- Section 1:
  - `\label{thm:Haar}`, `\label{eq:Haar-family}`:
    `Papers.arxiv_2609_00336.card_zeros_haarFamily_le`,
    `Papers.arxiv_2609_00336.haarLinearComb_ne_zero_on_haarDomain`,
    `Papers.arxiv_2609_00336.haarLinearComb_eq_zero_on_haarDomain_iff`,
    `Papers.arxiv_2609_00336.haarEvenContMap`, `Papers.arxiv_2609_00336.haarOddContMap`,
    `Papers.arxiv_2609_00336.haarFamilyContMap`, `Papers.arxiv_2609_00336.haarSubspace`,
    `Papers.arxiv_2609_00336.linearIndependent_haarFamilyContMap`,
    `Papers.arxiv_2609_00336.isHaarSubspace_haarSubspace`.

## Formalization Notes

None. -/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_00336

open Filter Function Metric Set Topology
open scoped Matrix

/-! ### 1. Nonsingularity of the evaluation matrix -/

section EvaluationMatrix

private lemma sum_restricted_eq {M m : ℕ} {q₀ : Fin M → ℝ} {I : Finset (Fin M)}
    (hI : ∀ r, r ∈ I ↔ q₀ r ≠ 0) (e : Fin m ≃ I) (f : Fin M → ℝ) :
    (∑ s : Fin m, q₀ (e s).1 * f (e s).1) = ∑ r : Fin M, q₀ r * f r := by
  have h1 : (∑ s : Fin m, q₀ (e s).1 * f (e s).1) = ∑ r : I, q₀ r.1 * f r.1 :=
    Fintype.sum_equiv e (fun s ↦ q₀ (e s).1 * f (e s).1) (fun r : I ↦ q₀ r.1 * f r.1) fun _ ↦ rfl
  have h2 : (∑ r : I, q₀ r.1 * f r.1) = ∑ r ∈ I, q₀ r * f r :=
    Finset.sum_coe_sort I (fun r ↦ q₀ r * f r)
  have h3 : (∑ r ∈ I, q₀ r * f r) = ∑ r : Fin M, q₀ r * f r := by
    have hflt : I = Finset.univ.filter (fun r ↦ q₀ r ≠ 0) := by
      ext r; simp [hI]
    rw [hflt]
    exact Finset.sum_filter_of_ne fun r _ hne ↦ left_ne_zero_of_mul hne
  exact h1.trans (h2.trans h3)

private lemma fderiv_collinearPotential_eq_zero_of_haarKernel {m : ℕ} {q x' : Fin m → ℝ}
    {p a b : ℝ} (hdom : pt2 a b ∈ collinearDomain x')
    (heven : ∑ s : Fin m, q s * haarEvenBasis p a b (x' s) = 0)
    (hodd : ∑ s : Fin m, q s * haarOddBasis p a b (x' s) = 0) :
    fderiv ℝ (collinearPotential q x' p) (pt2 a b) = 0 ∧
      fderiv ℝ (collinearPotential q x' p) (pt2 a (-b)) = 0 := by
  have hA : collinearPartialA q x' p a b = 0 := by
    rw [collinearPartialA_def]
    have hsum : (∑ s : Fin m, q s * (x' s - a) * ((a - x' s) ^ 2 + b ^ 2) ^ (-(p + 2) / 2)) =
        ∑ s : Fin m, q s * haarOddBasis p a b (x' s) :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [haarOddBasis_def, show (a - x' s) ^ 2 = (x' s - a) ^ 2 by ring, mul_assoc]
    rw [hsum, hodd, mul_zero]
  have hB : collinearPartialB q x' p a b = 0 := by
    rw [collinearPartialB_def]
    have hsum : (∑ s : Fin m, q s * ((a - x' s) ^ 2 + b ^ 2) ^ (-(p + 2) / 2)) =
        ∑ s : Fin m, q s * haarEvenBasis p a b (x' s) :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [haarEvenBasis_def, show (a - x' s) ^ 2 = (x' s - a) ^ 2 by ring]
    rw [hsum, heven, mul_zero]
  have hpos : fderiv ℝ (collinearPotential q x' p) (pt2 a b) = 0 := by
    rw [fderiv_collinearPotential_eq_zero_iff q x' p hdom, pt2_zero, pt2_one]
    exact ⟨hA, hB⟩
  exact ⟨hpos, (fderiv_collinearPotential_pt2_neg_snd_eq_zero_iff q x' p a b hdom).mpr hpos⟩

private lemma hessianMatrix_collinearPotential_zero_of_haarEvenKernel {m : ℕ} {q x' : Fin m → ℝ}
    {p a : ℝ} (hdom : pt2 a 0 ∈ collinearDomain x')
    (heven : ∑ s : Fin m, q s * haarEvenBasis p a 0 (x' s) = 0) :
    Matrix.hessianMatrix (collinearPotential q x' p) (pt2 a 0) = 0 := by
  have hsum : (∑ s : Fin m, q s * ((a - x' s) ^ 2) ^ (-(p + 2) / 2)) = 0 := by
    rw [show (∑ s : Fin m, q s * ((a - x' s) ^ 2) ^ (-(p + 2) / 2)) =
        ∑ s : Fin m, q s * haarEvenBasis p a 0 (x' s) from
      Finset.sum_congr rfl fun s _ ↦ by
        rw [haarEvenBasis_def, show (a - x' s) ^ 2 = (x' s - a) ^ 2 + 0 ^ 2 by ring]]
    exact heven
  have h00 : Matrix.hessianMatrix (collinearPotential q x' p) (pt2 a 0) 0 0 = 0 := by
    rw [hessianMatrix_collinearPotential_00 q x' p hdom, pt2_zero, pt2_one,
      collinearPartialAA_zero q x' p a hdom, hsum, mul_zero]
  have h01 : Matrix.hessianMatrix (collinearPotential q x' p) (pt2 a 0) 0 1 = 0 := by
    rw [hessianMatrix_collinearPotential_01 q x' p hdom, pt2_zero, pt2_one, collinearPartialAB_zero]
  have h10 : Matrix.hessianMatrix (collinearPotential q x' p) (pt2 a 0) 1 0 = 0 := by
    rw [hessianMatrix_collinearPotential_10 q x' p hdom, pt2_zero, pt2_one, collinearPartialAB_zero]
  have h11 : Matrix.hessianMatrix (collinearPotential q x' p) (pt2 a 0) 1 1 = 0 := by
    rw [hessianMatrix_collinearPotential_11 q x' p hdom, pt2_zero, pt2_one,
      collinearPartialBB_zero q x' p a hdom, hsum, mul_zero]
  ext i k
  fin_cases i <;> fin_cases k
  · exact h00
  · exact h01
  · exact h10
  · exact h11

private lemma profileCenters_sum_vanishingOrder_ge {N m : ℕ} (hN : 0 < N) (hm : 0 < m)
    {p : ℝ} (hp : 0 < p) {a b : Fin N → ℝ}
    (hab : Pairwise fun j k ↦ (a j, b j) ≠ (a k, b k)) (hb : ∀ j, 0 ≤ b j)
    {q x' : Fin m → ℝ} (hx' : Pairwise fun r s ↦ x' r ≠ x' s) (hq : ∀ s, q s ≠ 0)
    (hdom : ∀ j, pt2 (a j) (b j) ∈ collinearDomain x')
    (heven : ∀ j, ∑ s : Fin m, q s * haarEvenBasis p (a j) (b j) (x' s) = 0)
    (hodd : ∀ j, ∑ s : Fin m, q s * haarOddBasis p (a j) (b j) (x' s) = 0) :
    ∃ centers : Finset (EuclideanSpace ℝ (Fin 2)),
      centers.Nonempty ∧
      (∀ z ∈ centers, z ∈ collinearDomain x' ∧
        fderiv ℝ (collinearPotential q x' p) z = 0) ∧
      2 * N ≤ ∑ z ∈ centers, (vanishingOrder (collinearPotential q x' p) z - 1) := by
  classical
  let C : Fin N → Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun j ↦ {pt2 (a j) (b j), pt2 (a j) (-b j)}
  let centers : Finset (EuclideanSpace ℝ (Fin 2)) := Finset.univ.biUnion C
  have hC_coord : ∀ j : Fin N, ∀ z ∈ C j, (z 0, |z 1|) = (a j, b j) := fun j z hz ↦ by
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · rw [pt2_zero, pt2_one, abs_of_nonneg (hb j)]
    · rw [Finset.mem_singleton.mp hz', pt2_zero, pt2_one, abs_neg, abs_of_nonneg (hb j)]
  have hdisj : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint C :=
    fun j _ k _ hjk ↦ Finset.disjoint_left.mpr fun z hzj hzk ↦
      hab hjk ((hC_coord j z hzj).symm.trans (hC_coord k z hzk))
  have hne : centers.Nonempty :=
    ⟨pt2 (a ⟨0, hN⟩) (b ⟨0, hN⟩), Finset.mem_biUnion.mpr
      ⟨⟨0, hN⟩, Finset.mem_univ _, Finset.mem_insert_self _ _⟩⟩
  have hcrit : ∀ z ∈ centers, z ∈ collinearDomain x' ∧
      fderiv ℝ (collinearPotential q x' p) z = 0 := fun z hz ↦ by
    obtain ⟨j, _, hzj⟩ := Finset.mem_biUnion.mp hz
    have ⟨hc_pos, hc_neg⟩ :=
      fderiv_collinearPotential_eq_zero_of_haarKernel (hdom j) (heven j) (hodd j)
    rcases Finset.mem_insert.mp hzj with rfl | hzj'
    · exact ⟨hdom j, hc_pos⟩
    · rw [Finset.mem_singleton.mp hzj']
      exact ⟨(pt2_neg_snd_mem_collinearDomain_iff x' (a j) (b j)).mpr (hdom j), hc_neg⟩
  refine ⟨centers, hne, hcrit, ?_⟩
  rw [Finset.sum_biUnion hdisj]
  have hj_bound : ∀ j : Fin N,
      2 ≤ ∑ z ∈ C j, (vanishingOrder (collinearPotential q x' p) z - 1) := fun j ↦ by
    have ⟨hc_pos, hc_neg⟩ :=
      fderiv_collinearPotential_eq_zero_of_haarKernel (hdom j) (heven j) (hodd j)
    rcases eq_or_lt_of_le (hb j) with hbj0 | hbj_pos
    · have hCj : C j = {pt2 (a j) 0} := by
        dsimp only [C]; rw [← hbj0, neg_zero, Finset.pair_eq_singleton]
      have hdom0 : pt2 (a j) 0 ∈ collinearDomain x' := hbj0 ▸ hdom j
      have hc0 : fderiv ℝ (collinearPotential q x' p) (pt2 (a j) 0) = 0 := hbj0 ▸ hc_pos
      have heven0 : ∑ s : Fin m, q s * haarEvenBasis p (a j) 0 (x' s) = 0 := hbj0 ▸ heven j
      have hhess := hessianMatrix_collinearPotential_zero_of_haarEvenKernel hdom0 heven0
      rw [hCj, Finset.sum_singleton]
      exact two_le_sub_one_vanishingOrder_of_hessian_eq_zero hm hx' hq hp hdom0 hc0 hhess
    · have hne_pt : pt2 (a j) (b j) ≠ pt2 (a j) (-b j) := by
        rw [ne_eq, pt2_inj]; intro ⟨_, hbeq⟩; linarith
      have hdom_neg : pt2 (a j) (-b j) ∈ collinearDomain x' :=
        (pt2_neg_snd_mem_collinearDomain_iff x' (a j) (b j)).mpr (hdom j)
      have h1 := one_le_sub_one_vanishingOrder hm hx' hq hp (hdom j) hc_pos
      have h2 := one_le_sub_one_vanishingOrder hm hx' hq hp hdom_neg hc_neg
      dsimp only [C]
      rw [Finset.sum_pair hne_pt]
      omega
  calc 2 * N = ∑ _j : Fin N, 2 := by simp [mul_comm]
    _ ≤ ∑ j : Fin N, ∑ z ∈ C j, (vanishingOrder (collinearPotential q x' p) z - 1) :=
        Finset.sum_le_sum fun j _ ↦ hj_bound j

private lemma exists_disjoint_closedBalls_localPerturbation {m : ℕ} (hm : 0 < m)
    {p : ℝ} (hp : 0 < p) {q x' : Fin m → ℝ}
    (hx' : Pairwise fun r s ↦ x' r ≠ x' s) (hq : ∀ s, q s ≠ 0)
    {centers : Finset (EuclideanSpace ℝ (Fin 2))} (hne : centers.Nonempty)
    (hcrit : ∀ z ∈ centers, z ∈ collinearDomain x' ∧
      fderiv ℝ (collinearPotential q x' p) z = 0) :
    ∃ r > 0, ∃ η > 0,
      (∀ z ∈ centers, Metric.closedBall z r ⊆ collinearDomain x') ∧
      (centers : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint
        (fun z ↦ Metric.closedBall z r) ∧
      ∀ q' : Fin m → ℝ, ‖q' - q‖ < η →
        TauCeti.HasNondegenerateCriticalPointsOn (collinearPotential q' x' p)
          (collinearDomain x') →
        ∀ z ∈ centers,
          Set.ncard {w ∈ Metric.closedBall z r | fderiv ℝ (collinearPotential q' x' p) w = 0} =
            vanishingOrder (collinearPotential q x' p) z - 1 := by
  classical
  have hloc : ∀ z : centers, ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
      Metric.closedBall z.1 r ⊆ collinearDomain x' ∧
      (∀ w ∈ Metric.closedBall z.1 r, fderiv ℝ (collinearPotential q x' p) w = 0 → w = z.1) ∧
      ∃ η > 0, ∀ q' : Fin m → ℝ, ‖q' - q‖ < η →
        TauCeti.HasNondegenerateCriticalPointsOn (collinearPotential q' x' p)
          (Metric.closedBall z.1 r) →
        ({w ∈ Metric.closedBall z.1 r | fderiv ℝ (collinearPotential q' x' p) w = 0}.Finite ∧
         (∀ w ∈ Metric.closedBall z.1 r, fderiv ℝ (collinearPotential q' x' p) w = 0 →
           IsSaddlePoint (collinearPotential q' x' p) w) ∧
         Set.ncard {w ∈ Metric.closedBall z.1 r | fderiv ℝ (collinearPotential q' x' p) w = 0} =
           vanishingOrder (collinearPotential q x' p) z.1 - 1) :=
    fun z ↦ exists_radius_bound_localPerturbation hm hx' hq hp (hcrit z.1 z.2).1 (hcrit z.1 z.2).2
  obtain ⟨r₀, hr₀_all⟩ := Classical.axiomOfChoice hloc
  let r₁ : ℝ := centers.attach.inf' hne.attach r₀
  have hr₁_pos : 0 < r₁ := (Finset.lt_inf'_iff hne.attach).mpr fun z _ ↦ (hr₀_all z).1
  let r₂ : ℝ :=
    if h : centers.offDiag.Nonempty then
      centers.offDiag.inf' h (fun w ↦ dist w.1 w.2 / 3)
    else 1
  have hr₂_pos : 0 < r₂ := by
    dsimp only [r₂]
    split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr fun w hw ↦
        div_pos (dist_pos.mpr (Finset.mem_offDiag.mp hw).2.2) (by norm_num)
    · exact zero_lt_one
  let r : ℝ := min r₁ r₂
  have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
  have hr_le : ∀ z : centers, r ≤ r₀ z := fun z ↦
    (min_le_left r₁ r₂).trans (Finset.inf'_le r₀ (Finset.mem_attach centers z))
  have hr_disj : (centers : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint
      (fun z ↦ Metric.closedBall z r) := fun z₁ hz₁ z₂ hz₂ hne_z ↦ by
    have hw : (z₁, z₂) ∈ centers.offDiag := Finset.mem_offDiag.mpr ⟨hz₁, hz₂, hne_z⟩
    have hoff : centers.offDiag.Nonempty := ⟨(z₁, z₂), hw⟩
    have hr_dist : r ≤ dist z₁ z₂ / 3 := by
      calc r ≤ r₂ := min_le_right r₁ r₂
        _ = centers.offDiag.inf' hoff (fun w ↦ dist w.1 w.2 / 3) := by simp [r₂, hoff]
        _ ≤ dist z₁ z₂ / 3 := Finset.inf'_le (fun w ↦ dist w.1 w.2 / 3) hw
    have hpos_d : 0 < dist z₁ z₂ := dist_pos.mpr hne_z
    refine Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    have htri := dist_triangle z₁ w z₂
    rw [dist_comm z₁ w] at htri
    linarith [mem_closedBall.mp hw₁, mem_closedBall.mp hw₂]
  have hball_spec : ∀ z : centers, Metric.closedBall z.1 r ⊆ collinearDomain x' ∧
      ∃ η > 0, ∀ q' : Fin m → ℝ, ‖q' - q‖ < η →
        TauCeti.HasNondegenerateCriticalPointsOn (collinearPotential q' x' p)
          (Metric.closedBall z.1 r) →
        Set.ncard {w ∈ Metric.closedBall z.1 r | fderiv ℝ (collinearPotential q' x' p) w = 0} =
          vanishingOrder (collinearPotential q x' p) z.1 - 1 := fun z ↦ by
    obtain ⟨hdom_z, _, η, hη, hη_card⟩ := (hr₀_all z).2 r hr_pos (hr_le z)
    exact ⟨hdom_z, η, hη, fun q' hq' hnd ↦ (hη_card q' hq' hnd).2.2⟩
  obtain ⟨η₀, hη₀_all⟩ := Classical.axiomOfChoice fun z : centers ↦ (hball_spec z).2
  let η : ℝ := centers.attach.inf' hne.attach η₀
  have hη_pos : 0 < η := (Finset.lt_inf'_iff hne.attach).mpr fun z _ ↦ (hη₀_all z).1
  have hη_le : ∀ z : centers, η ≤ η₀ z := fun z ↦ Finset.inf'_le η₀ (Finset.mem_attach centers z)
  refine ⟨r, hr_pos, η, hη_pos, fun z hz ↦ (hball_spec ⟨z, hz⟩).1, hr_disj,
    fun q' hq' hMorse z hz ↦ ?_⟩
  let zc : centers := ⟨z, hz⟩
  have hnd_ball : TauCeti.HasNondegenerateCriticalPointsOn (collinearPotential q' x' p)
      (Metric.closedBall z r) :=
    TauCeti.hasNondegenerateCriticalPointsOn_iff.mpr fun w hw hfw ↦
      TauCeti.hasNondegenerateCriticalPointsOn_iff.mp hMorse ((hball_spec zc).1 hw) hfw
  exact (hη₀_all zc).2 q' (hq'.trans_le (hη_le zc)) hnd_ball

/-- **Nonsingularity of the Haar evaluation matrix** for pairwise distinct profiles
`(a j, b j) ∈ ℝ × [0, ∞)` and injective evaluation nodes `x : Fin (2 * N) → ℝ` in
`haarDomain a b`. -/
theorem det_haarEvalMatrix_ne_zero {N : ℕ} {p : ℝ} (hp : 0 < p) {a b : Fin N → ℝ}
    (hab : Pairwise fun j k ↦ (a j, b j) ≠ (a k, b k)) (hb : ∀ j, 0 ≤ b j)
    {x : Fin (2 * N) → ℝ} (hx : Function.Injective x) (hx_dom : ∀ r, x r ∈ haarDomain a b) :
    (haarEvalMatrix p a b x).det ≠ 0 := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  intro hdet
  have hdetT : (haarEvalMatrix p a b x)ᵀ.det = 0 := by rw [Matrix.det_transpose, hdet]
  obtain ⟨q₀, hq₀_ne, hq₀_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  have hker := (haarEvalMatrix_transpose_mulVec_eq_zero_iff p a b x q₀).mp hq₀_ker
  let I : Finset (Fin (2 * N)) := Finset.univ.filter fun r ↦ q₀ r ≠ 0
  let m : ℕ := I.card
  have hm_pos : 0 < m := by
    obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hq₀_ne
    exact Finset.card_pos.mpr ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀⟩⟩
  have hm_le : m ≤ 2 * N := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin (2 * N))
  let e : Fin m ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let q : Fin m → ℝ := fun s ↦ q₀ (e s).1
  let x' : Fin m → ℝ := fun s ↦ x (e s).1
  have hq_ne : ∀ s : Fin m, q s ≠ 0 := fun s ↦ (Finset.mem_filter.mp (e s).2).2
  have hx'_inj : Function.Injective x' := hx.comp (Subtype.val_injective.comp e.injective)
  have hx'_pw : Pairwise fun r s ↦ x' r ≠ x' s := fun _ _ hrs ↦ hx'_inj.ne hrs
  have hdom_pt2 : ∀ j : Fin N, pt2 (a j) (b j) ∈ collinearDomain x' :=
    (forall_mem_haarDomain_iff_forall_pt2_mem_collinearDomain a b x').mp fun s ↦ hx_dom (e s).1
  have hI_iff : ∀ r, r ∈ I ↔ q₀ r ≠ 0 := fun r ↦ by simp [I]
  have heven : ∀ j : Fin N, ∑ s : Fin m, q s * haarEvenBasis p (a j) (b j) (x' s) = 0 := fun j ↦
    (sum_restricted_eq hI_iff e (fun r ↦ haarEvenBasis p (a j) (b j) (x r))).trans (hker j).1
  have hodd : ∀ j : Fin N, ∑ s : Fin m, q s * haarOddBasis p (a j) (b j) (x' s) = 0 := fun j ↦
    (sum_restricted_eq hI_iff e (fun r ↦ haarOddBasis p (a j) (b j) (x r))).trans (hker j).2
  obtain ⟨centers, hcenters_ne, hcrit, hsum_vo⟩ :=
    profileCenters_sum_vanishingOrder_ge hN hm_pos hp hab hb hx'_pw hq_ne hdom_pt2 heven hodd
  obtain ⟨r, _, η, hη_pos, hsub_dom, hr_disj, hloc_card⟩ :=
    exists_disjoint_closedBalls_localPerturbation hm_pos hp hx'_pw hq_ne hcenters_ne hcrit
  obtain ⟨q', hq'_ball, hq'_ne, hQ', hMorse⟩ :=
    exists_morse_perturbation hm_pos hx'_pw hp hq_ne (Metric.ball_mem_nhds q hη_pos)
  have hq'_norm : ‖q' - q‖ < η := mem_ball_iff_norm.mp hq'_ball
  obtain ⟨hcrit'_fin, _, hcrit'_ncard⟩ :=
    morseCount_collinearPotential hp hx'_pw hq'_ne hQ' hMorse
  let Fcrit : Finset (EuclideanSpace ℝ (Fin 2)) := hcrit'_fin.toFinset
  have hFcrit_card : Fcrit.card = m - 1 := by
    rw [← Set.ncard_coe_finset Fcrit, hcrit'_fin.coe_toFinset, hcrit'_ncard]
  let Fball : EuclideanSpace ℝ (Fin 2) → Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun z ↦ Fcrit.filter (· ∈ Metric.closedBall z r)
  have hFball_disj : (centers : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint Fball :=
    fun z₁ hz₁ z₂ hz₂ hne ↦ Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
      Set.disjoint_left.mp (hr_disj hz₁ hz₂ hne)
        (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2
  have hFball_card : ∀ z ∈ centers,
      (Fball z).card = vanishingOrder (collinearPotential q x' p) z - 1 := fun z hz ↦ by
    have hcoe : (Fball z : Set (EuclideanSpace ℝ (Fin 2))) =
        {w ∈ Metric.closedBall z r | fderiv ℝ (collinearPotential q' x' p) w = 0} := by
      ext w
      simp only [Fball, Finset.mem_coe, Finset.mem_filter, Fcrit, Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨_, hfw⟩, hwb⟩ ↦ ⟨hwb, hfw⟩, fun ⟨hwb, hfw⟩ ↦ ⟨⟨hsub_dom z hz hwb, hfw⟩, hwb⟩⟩
    rw [← Set.ncard_coe_finset (Fball z), hcoe, hloc_card q' hq'_norm hMorse z hz]
  have hsum_le : (∑ z ∈ centers, (Fball z).card) ≤ m - 1 := by
    rw [← Finset.card_biUnion hFball_disj, ← hFcrit_card]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun z _ ↦ Finset.filter_subset _ Fcrit)
  have hsum_eq : (∑ z ∈ centers, (Fball z).card) =
      ∑ z ∈ centers, (vanishingOrder (collinearPotential q x' p) z - 1) :=
    Finset.sum_congr rfl fun z hz ↦ hFball_card z hz
  omega

@[simp] theorem haarEvenBasis_abs_snd (p a b x : ℝ) :
    haarEvenBasis p a |b| x = haarEvenBasis p a b x := by
  simp [haarEvenBasis_def]

@[simp] theorem haarOddBasis_abs_snd (p a b x : ℝ) :
    haarOddBasis p a |b| x = haarOddBasis p a b x := by
  simp [haarOddBasis_def]

private lemma haarEvalMatrix_abs_right {N : ℕ} (p : ℝ) (a b : Fin N → ℝ) (x : Fin (2 * N) → ℝ) :
    haarEvalMatrix p a (fun j ↦ |b j|) x = haarEvalMatrix p a b x := by
  ext r k
  simp [haarEvalMatrix_def]

/-- **Nonsingularity of the Haar evaluation matrix** for profiles with pairwise distinct
`(a j, |b j|)` and injective evaluation nodes `x : Fin (2 * N) → ℝ` in `haarDomain a b`. -/
theorem det_haarEvalMatrix_abs_ne_zero {N : ℕ} {p : ℝ} (hp : 0 < p) {a b : Fin N → ℝ}
    (hab : Pairwise fun j k ↦ (a j, |b j|) ≠ (a k, |b k|))
    {x : Fin (2 * N) → ℝ} (hx : Function.Injective x) (hx_dom : ∀ r, x r ∈ haarDomain a b) :
    (haarEvalMatrix p a b x).det ≠ 0 := by
  rw [← haarEvalMatrix_abs_right p a b x]
  refine det_haarEvalMatrix_ne_zero hp hab (fun j ↦ abs_nonneg (b j)) hx fun r ↦ ?_
  rw [mem_haarDomain_iff]
  exact fun j hbj ↦ (mem_haarDomain_iff a b (x r)).mp (hx_dom r) j (abs_eq_zero.mp hbj)

end EvaluationMatrix

/-! ### 2. Zero-counting bound on `haarDomain` -/

section ZeroCount

private def finTwoMulEquiv (N : ℕ) : Fin N ⊕ Fin N ≃ Fin (2 * N) where
  toFun s := match s with
    | Sum.inl j => ⟨2 * j.1, by omega⟩
    | Sum.inr j => ⟨2 * j.1 + 1, by omega⟩
  invFun k :=
    if k.1 % 2 = 0 then Sum.inl ⟨k.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    else Sum.inr ⟨k.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
  left_inv s := by
    rcases s with j | j
    · simp [Nat.mul_mod_right]
    · simp [show (2 * j.1 + 1) % 2 = 1 by omega, show (2 * j.1 + 1) / 2 = j.1 by omega]
  right_inv k := by
    rcases Nat.mod_two_eq_zero_or_one k.1 with hk | hk
    · simp only [hk, ↓reduceIte]
      exact Fin.ext (by simp; omega)
    · simp only [hk, one_ne_zero, ↓reduceIte]
      exact Fin.ext (by simp; omega)

private lemma haarEvalMatrix_mulVec_pair {N : ℕ} (p : ℝ) (a b α β : Fin N → ℝ)
    (x : Fin (2 * N) → ℝ) (r : Fin (2 * N)) :
    let c : Fin (2 * N) → ℝ := fun k ↦
      let j : Fin N := ⟨k.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
      if k.1 % 2 = 0 then α j else β j
    ((haarEvalMatrix p a b x) *ᵥ c) r =
      ∑ j : Fin N, (α j * haarEvenBasis p (a j) (b j) (x r) +
        β j * haarOddBasis p (a j) (b j) (x r)) := by
  intro c
  change (∑ k : Fin (2 * N), haarEvalMatrix p a b x r k * c k) = _
  rw [← Fintype.sum_equiv (finTwoMulEquiv N) _
    (fun k ↦ haarEvalMatrix p a b x r k * c k) (fun _ ↦ rfl),
    Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc_even : c ⟨2 * j.1, by omega⟩ = α j := by
    simp [c, Nat.mul_mod_right]
  have hc_odd : c ⟨2 * j.1 + 1, by omega⟩ = β j := by
    simp [c, show (2 * j.1 + 1) / 2 = j.1 by omega, show (2 * j.1 + 1) % 2 = 1 by omega]
  change haarEvalMatrix p a b x r ⟨2 * j.1, by omega⟩ * c ⟨2 * j.1, by omega⟩ +
      haarEvalMatrix p a b x r ⟨2 * j.1 + 1, by omega⟩ * c ⟨2 * j.1 + 1, by omega⟩ = _
  rw [haarEvalMatrix_apply_even, haarEvalMatrix_apply_odd, hc_even, hc_odd]
  ring

/-- **Zero-counting bound for the one-dimensional Haar family**: for `p > 0` and pairwise distinct
reduced profiles `(a j, |b j|)`, every nontrivial linear combination of the `2N` functions
`haarEvenBasis p (a j) (b j)` and `haarOddBasis p (a j) (b j)` has finitely many zeros in
`haarDomain a b`, of cardinality at most `2 * N - 1`. -/
theorem card_zeros_haarFamily_le {N : ℕ} {p : ℝ} (hp : 0 < p) {a b : Fin N → ℝ}
    (hab : Pairwise fun j k ↦ (a j, |b j|) ≠ (a k, |b k|)) {α β : Fin N → ℝ}
    (hnonzero : α ≠ 0 ∨ β ≠ 0) :
    let Z : Set ℝ := {x ∈ haarDomain a b |
      (∑ j : Fin N, (α j * haarEvenBasis p (a j) (b j) x +
        β j * haarOddBasis p (a j) (b j) x)) = 0}
    Z.Finite ∧ Z.ncard ≤ 2 * N - 1 := by
  classical
  intro Z
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact False.elim (hnonzero.elim (fun h ↦ h (Subsingleton.elim α 0))
        (fun h ↦ h (Subsingleton.elim β 0)))
    · exact hN
  let c : Fin (2 * N) → ℝ := fun k ↦
    let j : Fin N := ⟨k.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    if k.1 % 2 = 0 then α j else β j
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    have hα : α = 0 := by
      ext j
      have hj := congrFun hc0 ⟨2 * j.1, by omega⟩
      simpa [c, Nat.mul_mod_right] using hj
    have hβ : β = 0 := by
      ext j
      have hj := congrFun hc0 ⟨2 * j.1 + 1, by omega⟩
      simpa [c, show (2 * j.1 + 1) / 2 = j.1 by omega,
        show (2 * j.1 + 1) % 2 = 1 by omega] using hj
    exact hnonzero.elim (fun h ↦ h hα) (fun h ↦ h hβ)
  have hno_inj : ∀ x : Fin (2 * N) → ℝ, Function.Injective x → (∀ r, x r ∈ Z) → False :=
    fun x hx hxZ ↦ by
      have hdet := det_haarEvalMatrix_abs_ne_zero hp hab hx fun r ↦ (hxZ r).1
      have hmul : (haarEvalMatrix p a b x) *ᵥ c = 0 := by
        ext r
        exact (haarEvalMatrix_mulVec_pair p a b α β x r).trans (hxZ r).2
      exact hc_ne (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul)
  have hZ_fin : Z.Finite := by
    by_contra hinf
    have hZ_inf : Z.Infinite := hinf
    let emb := hZ_inf.natEmbedding
    exact hno_inj (fun r ↦ (emb r.1).1)
      (Subtype.val_injective.comp (emb.injective.comp Fin.val_injective))
      fun r ↦ (emb r.1).2
  refine ⟨hZ_fin, ?_⟩
  by_contra hgt
  have hle_card : 2 * N ≤ Fintype.card hZ_fin.toFinset := by
    rw [Fintype.card_coe, ← Set.ncard_coe_finset hZ_fin.toFinset, hZ_fin.coe_toFinset]
    omega
  let eF : hZ_fin.toFinset ≃ Fin (Fintype.card hZ_fin.toFinset) := Fintype.equivFin _
  exact hno_inj (fun r ↦ (eF.symm (Fin.castLE hle_card r)).1)
    (Subtype.val_injective.comp (eF.symm.injective.comp (Fin.castLE_injective hle_card)))
    fun r ↦ hZ_fin.mem_toFinset.mp (eF.symm (Fin.castLE hle_card r)).2

/-- Every nontrivial linear combination of the `2N` Haar basis functions is nonzero at some point
of `haarDomain a b`. -/
theorem haarLinearComb_ne_zero_on_haarDomain {N : ℕ} {p : ℝ} (hp : 0 < p) {a b : Fin N → ℝ}
    (hab : Pairwise fun j k ↦ (a j, |b j|) ≠ (a k, |b k|)) {α β : Fin N → ℝ}
    (hnonzero : α ≠ 0 ∨ β ≠ 0) :
    ∃ x ∈ haarDomain a b,
      (∑ j : Fin N, (α j * haarEvenBasis p (a j) (b j) x +
        β j * haarOddBasis p (a j) (b j) x)) ≠ 0 := by
  obtain ⟨hZ_fin, _⟩ := card_zeros_haarFamily_le hp hab hnonzero
  have hbad_fin := hZ_fin.union (Set.finite_range a)
  have hex : (Set.univ \
      ({x ∈ haarDomain a b |
          (∑ j : Fin N, (α j * haarEvenBasis p (a j) (b j) x +
            β j * haarOddBasis p (a j) (b j) x)) = 0} ∪ Set.range a)).Nonempty :=
    (Set.infinite_univ.sdiff hbad_fin).nonempty
  obtain ⟨x, _, hx_not⟩ := hex
  have hx_dom : x ∈ haarDomain a b :=
    (mem_haarDomain_iff a b x).mpr fun j _ hxa ↦ hx_not (Or.inr ⟨j, hxa.symm⟩)
  exact ⟨x, hx_dom, fun hsum ↦ hx_not (Or.inl ⟨hx_dom, hsum⟩)⟩

/-- A linear combination of the `2N` Haar basis functions vanishes identically on `haarDomain a b`
if and only if both coefficient vectors `α` and `β` are zero. -/
theorem haarLinearComb_eq_zero_on_haarDomain_iff {N : ℕ} {p : ℝ} (hp : 0 < p) {a b : Fin N → ℝ}
    (hab : Pairwise fun j k ↦ (a j, |b j|) ≠ (a k, |b k|)) (α β : Fin N → ℝ) :
    (∀ x ∈ haarDomain a b,
      (∑ j : Fin N, (α j * haarEvenBasis p (a j) (b j) x +
        β j * haarOddBasis p (a j) (b j) x)) = 0) ↔ α = 0 ∧ β = 0 := by
  refine ⟨fun hall ↦ ?_, ?_⟩
  · by_contra hnot
    have hnonzero : α ≠ 0 ∨ β ≠ 0 := by
      by_cases hα : α = 0
      · exact Or.inr fun hβ ↦ hnot ⟨hα, hβ⟩
      · exact Or.inl hα
    obtain ⟨x, hx_dom, hx_ne⟩ := haarLinearComb_ne_zero_on_haarDomain hp hab hnonzero
    exact hx_ne (hall x hx_dom)
  · rintro ⟨rfl, rfl⟩ x _
    simp

end ZeroCount

/-! ### 3. Continuous Haar system and `2N`-dimensional Haar subspace on `ℝ` -/

section ContinuousHaarSystem

/-- When `b ≠ 0`, `haarEvenBasis p a b` is continuous on `ℝ`. -/
theorem continuous_haarEvenBasis (p a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    Continuous (haarEvenBasis p a b) := by
  rw [show haarEvenBasis p a b = fun x : ℝ ↦ ((x - a) ^ 2 + b ^ 2) ^ (-(p + 2) / 2) from
    funext (haarEvenBasis_def p a b)]
  refine Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl ?_
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hpos : 0 < (x - a) ^ 2 + b ^ 2 := by linarith [sq_nonneg (x - a)]
  exact hpos.ne'

/-- When `b ≠ 0`, `haarOddBasis p a b` is continuous on `ℝ`. -/
theorem continuous_haarOddBasis (p a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    Continuous (haarOddBasis p a b) := by
  rw [show haarOddBasis p a b = fun x : ℝ ↦ (x - a) * haarEvenBasis p a b x from
    funext (haarOddBasis_eq_mul_haarEvenBasis p a b)]
  exact (continuous_id.sub continuous_const).mul (continuous_haarEvenBasis p a hb)

/-- Continuous even Haar basis function `x ↦ ((x - a) ^ 2 + b ^ 2) ^ (-(p + 2) / 2)` on `ℝ`
when `b ≠ 0`. -/
def haarEvenContMap (p a b : ℝ) (hb : b ≠ 0) : C(ℝ, ℝ) :=
  ⟨haarEvenBasis p a b, continuous_haarEvenBasis p a hb⟩

theorem haarEvenContMap_def (p a b : ℝ) (hb : b ≠ 0) :
    haarEvenContMap p a b hb = ⟨haarEvenBasis p a b, continuous_haarEvenBasis p a hb⟩ := rfl

@[simp, grind =] theorem haarEvenContMap_apply (p a b : ℝ) (hb : b ≠ 0) (x : ℝ) :
    haarEvenContMap p a b hb x = haarEvenBasis p a b x := rfl

/-- Continuous odd Haar basis function `x ↦ (x - a) * ((x - a) ^ 2 + b ^ 2) ^ (-(p + 2) / 2)`
on `ℝ` when `b ≠ 0`. -/
def haarOddContMap (p a b : ℝ) (hb : b ≠ 0) : C(ℝ, ℝ) :=
  ⟨haarOddBasis p a b, continuous_haarOddBasis p a hb⟩

theorem haarOddContMap_def (p a b : ℝ) (hb : b ≠ 0) :
    haarOddContMap p a b hb = ⟨haarOddBasis p a b, continuous_haarOddBasis p a hb⟩ := rfl

@[simp, grind =] theorem haarOddContMap_apply (p a b : ℝ) (hb : b ≠ 0) (x : ℝ) :
    haarOddContMap p a b hb x = haarOddBasis p a b x := rfl

/-- Ordered `2N`-tuple of continuous Haar basis functions on `ℝ` when `∀ j, 0 < b j`, pairing
`haarEvenContMap` at column `2 * j` with `haarOddContMap` at column `2 * j + 1`. -/
def haarFamilyContMap {N : ℕ} (p : ℝ) (a b : Fin N → ℝ) (hb : ∀ j, 0 < b j) :
    Fin (2 * N) → C(ℝ, ℝ) := fun k ↦
  let j : Fin N := ⟨k.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
  if k.1 % 2 = 0 then haarEvenContMap p (a j) (b j) (hb j).ne'
  else haarOddContMap p (a j) (b j) (hb j).ne'

theorem haarFamilyContMap_def {N : ℕ} (p : ℝ) (a b : Fin N → ℝ) (hb : ∀ j, 0 < b j) :
    haarFamilyContMap p a b hb = fun k ↦
      let j : Fin N := ⟨k.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
      if k.1 % 2 = 0 then haarEvenContMap p (a j) (b j) (hb j).ne'
      else haarOddContMap p (a j) (b j) (hb j).ne' := rfl

@[simp] theorem haarFamilyContMap_apply_even {N : ℕ} (p : ℝ) (a b : Fin N → ℝ)
    (hb : ∀ j, 0 < b j) (j : Fin N) :
    haarFamilyContMap p a b hb ⟨2 * j.1, by omega⟩ =
      haarEvenContMap p (a j) (b j) (hb j).ne' := by
  simp [haarFamilyContMap_def, Nat.mul_mod_right]

@[simp] theorem haarFamilyContMap_apply_odd {N : ℕ} (p : ℝ) (a b : Fin N → ℝ)
    (hb : ∀ j, 0 < b j) (j : Fin N) :
    haarFamilyContMap p a b hb ⟨2 * j.1 + 1, by omega⟩ =
      haarOddContMap p (a j) (b j) (hb j).ne' := by
  simp [haarFamilyContMap_def, show (2 * j.1 + 1) / 2 = j.1 by omega,
    show (2 * j.1 + 1) % 2 = 1 by omega]

/-- Linear subspace of `C(ℝ, ℝ)` spanned by `haarFamilyContMap p a b hb`. -/
def haarSubspace {N : ℕ} (p : ℝ) (a b : Fin N → ℝ) (hb : ∀ j, 0 < b j) :
    Submodule ℝ C(ℝ, ℝ) :=
  Submodule.span ℝ (Set.range (haarFamilyContMap p a b hb))

theorem haarSubspace_def {N : ℕ} (p : ℝ) (a b : Fin N → ℝ) (hb : ∀ j, 0 < b j) :
    haarSubspace p a b hb = Submodule.span ℝ (Set.range (haarFamilyContMap p a b hb)) := rfl

private lemma haarMatrix_haarFamilyContMap {N : ℕ} (p : ℝ) (a b : Fin N → ℝ)
    (hb : ∀ j, 0 < b j) (x : Fin (2 * N) → ℝ) :
    ContinuousMap.haarMatrix (haarFamilyContMap p a b hb) x = haarEvalMatrix p a b x := by
  ext r k
  rw [ContinuousMap.haarMatrix_apply, haarFamilyContMap_def, haarEvalMatrix_def, Matrix.of_apply]
  dsimp only
  split_ifs with hk <;> simp

/-- When `p > 0`, `(a j, b j)` are pairwise distinct, and `∀ j, 0 < b j`, the `2N` continuous
functions `haarFamilyContMap p a b hb` are linearly independent in `C(ℝ, ℝ)`. -/
theorem linearIndependent_haarFamilyContMap {N : ℕ} {p : ℝ} (hp : 0 < p)
    {a b : Fin N → ℝ} (hab : Pairwise fun j k ↦ (a j, b j) ≠ (a k, b k))
    (hb : ∀ j, 0 < b j) :
    LinearIndependent ℝ (haarFamilyContMap p a b hb) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  let x : Fin (2 * N) → ℝ := fun r ↦ (r.1 : ℝ)
  have hx_inj : Function.Injective x := fun r s hrs ↦ Fin.ext (Nat.cast_injective hrs)
  have hx_dom : ∀ r, x r ∈ haarDomain a b := fun r ↦
    (mem_haarDomain_iff a b (x r)).mpr fun j hbj ↦ absurd hbj (hb j).ne'
  have hdet := det_haarEvalMatrix_ne_zero hp hab (fun j ↦ (hb j).le) hx_inj hx_dom
  have hmul : (haarEvalMatrix p a b x) *ᵥ c = 0 := by
    rw [← haarMatrix_haarFamilyContMap p a b hb x]
    ext r
    have hr := DFunLike.congr_fun hc (x r)
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, ContinuousMap.zero_apply] at hr
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hr
  have hc0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  exact fun k ↦ congrFun hc0 k

/-- **Haar subspace property on `ℝ`**: when `p > 0`, `(a j, b j)` are pairwise distinct, and
`∀ j, 0 < b j`, the subspace `haarSubspace p a b hb` is a `(2 * N)`-dimensional Haar subspace of
`C(ℝ, ℝ)`. -/
theorem isHaarSubspace_haarSubspace {N : ℕ} {p : ℝ} (hp : 0 < p)
    {a b : Fin N → ℝ} (hab : Pairwise fun j k ↦ (a j, b j) ≠ (a k, b k))
    (hb : ∀ j, 0 < b j) :
    ContinuousMap.IsHaarSubspace (haarSubspace p a b hb) (2 * N) := by
  rw [haarSubspace_def]
  have hli := linearIndependent_haarFamilyContMap hp hab hb
  let B : Module.Basis (Fin (2 * N)) ℝ
      (Submodule.span ℝ (Set.range (haarFamilyContMap p a b hb))) := Module.Basis.span hli
  refine (ContinuousMap.isHaarSubspace_iff_det_haarMatrix_ne_zero B).mpr fun x hx ↦ ?_
  have hB : (fun k ↦ (B k : C(ℝ, ℝ))) = haarFamilyContMap p a b hb :=
    funext fun k ↦ by dsimp only [B]; rw [Module.Basis.span_apply]
  rw [hB, haarMatrix_haarFamilyContMap]
  exact det_haarEvalMatrix_ne_zero hp hab (fun j ↦ (hb j).le) hx fun r ↦
    (mem_haarDomain_iff a b (x r)).mpr fun j hbj ↦ absurd hbj (hb j).ne'

/-- Intended-domain non-vacuity witness for `isHaarSubspace_haarSubspace` (`N = 2`, `p = 1`,
showing a concrete `4`-dimensional Haar subspace in `C(ℝ, ℝ)`). -/
theorem nonvacuity_haarSubspace :
    let a : Fin 2 → ℝ := ![0, 1]
    let b : Fin 2 → ℝ := ![1, 2]
    let hb : ∀ j : Fin 2, 0 < b j := fun j ↦ by fin_cases j <;> norm_num [b]
    ContinuousMap.IsHaarSubspace (haarSubspace 1 a b hb) 4 := by
  intro a b hb
  have hab : Pairwise fun j k : Fin 2 ↦ (a j, b j) ≠ (a k, b k) := by
    intro j k hjk heq
    fin_cases j <;> fin_cases k
    · exact hjk rfl
    · have h0 := congrArg Prod.fst heq; norm_num [a] at h0
    · have h0 := congrArg Prod.fst heq; norm_num [a] at h0
    · exact hjk rfl
  simpa using isHaarSubspace_haarSubspace zero_lt_one hab hb

end ContinuousHaarSystem

end Papers.arxiv_2609_00336

end
