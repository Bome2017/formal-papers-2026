module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Pena, Elias Wirth, "Calculus of the
   Facial Distance", arXiv:2608.28971, https://arxiv.org/abs/2608.28971. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Polytope.NormalCone
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2608_28971.L1UnitBall

import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Upper Bound Conjecture, Odd-Simplex Bound, and Distorted $\ell_1$ Counterexample

Euclidean upper-bound conjecture for the facial-distance-to-diameter ratio, unconditional upper
bound for odd-dimensional simplices in finite-dimensional real inner product spaces, and the
three-dimensional distorted $\ell_1$ unit ball counterexample refuting vertex-insertion monotonicity
of the facial distance (pyramidal width), formalized under standard Lean axioms:

- **Upper bound conjecture**: `FacialDistUpperBoundWith` and `FacialDistUpperBoundConjecture`
  expressing the existence of $K > 0$ with
  $\Phi(\mathcal{C}) / \mathrm{diam}(\mathcal{C}) \le K / \sqrt{\dim(\mathcal{C})}$ for every
  convex polytope $\mathcal{C} \subseteq \mathbb{R}^d$ of affine dimension at least $1$.
- **Odd-dimensional simplex upper bound**: for every odd integer $n$ and every $n$-dimensional
  simplex $\mathcal{C}$ in a finite-dimensional real inner product space,
  $\Phi(\mathcal{C}) / \mathrm{diam}(\mathcal{C}) \le 2\sqrt{2} / \sqrt{n + 1} \le
  2\sqrt{2} / \sqrt{n}$, via barycentric centering, diameter normalization, and averaging over
  balanced vertex subsets of cardinality $(n + 1) / 2$.
- **Distorted $\ell_1$ unit ball and refutation of vertex-insertion monotonicity**: the 6-vertex
  polytope $\mathcal{C}_\epsilon \subseteq \mathbb{R}^3$ (`distortedL1Ball`) and its 5-vertex
  subpolytope $\mathcal{C}'_\epsilon$ (`reducedDistortedL1Ball`) of constant affine dimension $3$
  for $0 \le \epsilon < 1$, with $\mathcal{C}_0 = B_1^3$, $\Phi(\mathcal{C}_0) = 1/\sqrt{2}$,
  $\mathrm{dist}(F_\epsilon, \mathcal{C}'_\epsilon[F_\epsilon]) = 2\epsilon$,
  $\Phi(\mathcal{C}'_\epsilon) \le 2\epsilon$,
  $1/\sqrt{2} - 2\epsilon \le \Phi(\mathcal{C}_\epsilon)$, strict jump in both $\Phi$ and
  $\Phi / \mathrm{diam}$ for $0 < \epsilon < 1/8$, and refutation of
  `LacosteJulienJaggiVertexMonotonicity`.

## Main declarations

- `Papers.arxiv_2608_28971.FacialDistUpperBoundWith`,
  `Papers.arxiv_2608_28971.FacialDistUpperBoundConjecture`:
  uniform upper-bound predicate and existential conjecture on $\Phi(\mathcal{C}) /
  \mathrm{diam}(\mathcal{C})$.
- `Papers.arxiv_2608_28971.affineDim_closedSimplex`,
  `Papers.arxiv_2608_28971.facialDist_div_diam_closedSimplex_le_of_odd`,
  `Papers.arxiv_2608_28971.facialDist_div_diam_closedSimplex_le_div_sqrt_of_odd`,
  `Papers.arxiv_2608_28971.facialDist_div_diam_le_of_isSimplex_of_odd`:
  upper bounds on $\Phi(\mathcal{C}) / \mathrm{diam}(\mathcal{C})$ for odd-dimensional simplices.
- `Papers.arxiv_2608_28971.distortedL1Ball`, `Papers.arxiv_2608_28971.reducedDistortedL1Ball`,
  `Papers.arxiv_2608_28971.distortedL1Edge`, `Papers.arxiv_2608_28971.distortedL1Ball_zero`,
  `Papers.arxiv_2608_28971.facialDist_distortedL1Ball_zero`,
  `Papers.arxiv_2608_28971.extremePoints_distortedL1Ball`,
  `Papers.arxiv_2608_28971.extremePoints_reducedDistortedL1Ball`,
  `Papers.arxiv_2608_28971.affineDim_distortedL1Ball`,
  `Papers.arxiv_2608_28971.affineDim_reducedDistortedL1Ball`,
  `Papers.arxiv_2608_28971.setDist_distortedL1Edge_vertexComp`,
  `Papers.arxiv_2608_28971.facialDist_reducedDistortedL1Ball_le`,
  `Papers.arxiv_2608_28971.le_facialDist_distortedL1Ball`:
  the distorted $\ell_1$ ball family, extreme points, dimension, exact edge evaluation, and
  facial-distance bounds.
- `Papers.arxiv_2608_28971.LacosteJulienJaggiVertexMonotonicity`,
  `Papers.arxiv_2608_28971.facialDist_and_ratio_lt_distortedL1Ball`,
  `Papers.arxiv_2608_28971.not_lacosteJulienJaggiVertexMonotonicity`:
  strict increase of $\Phi$ and $\Phi / \mathrm{diam}$ under vertex insertion and formal refutation
  of vertex-insertion monotonicity.

## Source correspondence

`arxiv.tex` (`arXiv:2608.28971v1`):
- Section 7, Conjecture 7.1 (, lines 617–623): `FacialDistUpperBoundWith`,
  `FacialDistUpperBoundConjecture`.
- Section 7, Proposition 7.2 (, lines 626–701):
  `affineDim_closedSimplex`, `facialDist_div_diam_closedSimplex_le_of_odd`,
  `facialDist_div_diam_closedSimplex_le_div_sqrt_of_odd`,
  `facialDist_div_diam_le_of_isSimplex_of_odd`.
- Section 7, Example 7.4 (, lines 727–742) and Remark 7.5 (lines
  748–753): `distortedL1Ball`, `reducedDistortedL1Ball`, `distortedL1Edge`,
  `distortedL1Ball_zero`, `facialDist_distortedL1Ball_zero`,
  `distortedL1Ball_eq_convexHull_insert`, `isPolytope_distortedL1Ball`,
  `isPolytope_reducedDistortedL1Ball`, `extremePoints_distortedL1Ball`,
  `extremePoints_reducedDistortedL1Ball`, `extremePoints_reducedDistortedL1Ball_subset`,
  `ncard_extremePoints_reducedDistortedL1Ball`, `ncard_extremePoints_distortedL1Ball`,
  `affineDim_distortedL1Ball`, `affineDim_reducedDistortedL1Ball`,
  `distortedL1Edge_mem_nonemptyFaces`, `distortedL1Edge_ssubset_reducedDistortedL1Ball`,
  `setDist_distortedL1Edge_vertexComp`, `facialDist_reducedDistortedL1Ball_le`,
  `le_facialDist_distortedL1Ball`, `two_le_diam_reducedDistortedL1Ball`,
  `diam_distortedL1Ball_le`, `LacosteJulienJaggiVertexMonotonicity`,
  `facialDist_and_ratio_lt_distortedL1Ball`, `not_lacosteJulienJaggiVertexMonotonicity`.

## Formalization Notes

None.
-/

public section

open Set Finset
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2608_28971

/-! ### 1. Upper bound conjecture on the facial-distance-to-diameter ratio -/

section UpperBoundConjecture

/-- Uniform upper bound with constant `K > 0` on the Euclidean facial-distance-to-diameter ratio
`facialDist C / Metric.diam C ≤ K / Real.sqrt (Convex.affineDim C)` across all convex polytopes
`C ⊆ EuclideanSpace ℝ (Fin d)` of affine dimension at least `1`. -/
@[expose] def FacialDistUpperBoundWith (K : ℝ) : Prop :=
  0 < K ∧ ∀ (d : ℕ) (C : Set (EuclideanSpace ℝ (Fin d))),
    Convex.IsPolytope C → 1 ≤ Convex.affineDim C →
      facialDist C / Metric.diam C ≤ K / Real.sqrt (Convex.affineDim C)

/-- Definitional unfolding of `FacialDistUpperBoundWith`. -/
theorem facialDistUpperBoundWith_def (K : ℝ) :
    FacialDistUpperBoundWith K =
      (0 < K ∧ ∀ (d : ℕ) (C : Set (EuclideanSpace ℝ (Fin d))),
        Convex.IsPolytope C → 1 ≤ Convex.affineDim C →
          facialDist C / Metric.diam C ≤ K / Real.sqrt (Convex.affineDim C)) := rfl

@[simp, grind =]
theorem facialDistUpperBoundWith_iff {K : ℝ} :
    FacialDistUpperBoundWith K ↔
      0 < K ∧ ∀ (d : ℕ) (C : Set (EuclideanSpace ℝ (Fin d))),
        Convex.IsPolytope C → 1 ≤ Convex.affineDim C →
          facialDist C / Metric.diam C ≤ K / Real.sqrt (Convex.affineDim C) := Iff.rfl

/-- Monotonicity of `FacialDistUpperBoundWith` in the constant `K`. -/
theorem FacialDistUpperBoundWith.mono {K K' : ℝ} (h : FacialDistUpperBoundWith K)
    (hle : K ≤ K') : FacialDistUpperBoundWith K' :=
  ⟨h.1.trans_le hle, fun d C hC hdim ↦ (h.2 d C hC hdim).trans
    (div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _))⟩

/-- Existential upper-bound conjecture on the Euclidean facial-distance-to-diameter ratio: there
exists a constant `K > 0` satisfying `FacialDistUpperBoundWith K`. -/
@[expose] def FacialDistUpperBoundConjecture : Prop :=
  ∃ K : ℝ, FacialDistUpperBoundWith K

/-- Definitional unfolding of `FacialDistUpperBoundConjecture`. -/
theorem facialDistUpperBoundConjecture_def :
    FacialDistUpperBoundConjecture = ∃ K : ℝ, FacialDistUpperBoundWith K := rfl

@[simp, grind =]
theorem facialDistUpperBoundConjecture_iff :
    FacialDistUpperBoundConjecture ↔ ∃ K : ℝ, FacialDistUpperBoundWith K := Iff.rfl

end UpperBoundConjecture

/-! ### 2. Facial-distance-to-diameter upper bound for odd-dimensional simplices -/

section OddSimplexUpperBound

private lemma exists_perm_map_pair {α : Type*} {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ : Equiv.Perm α, σ a = c ∧ σ b = d := by
  classical
  let τ₁ : Equiv.Perm α := Equiv.swap a c
  have ha : τ₁ a = c := Equiv.swap_apply_left a c
  have hne : τ₁ b ≠ c := fun h ↦ hab (τ₁.injective (ha.trans h.symm))
  refine ⟨τ₁.trans (Equiv.swap (τ₁ b) d), ?_, Equiv.swap_apply_left (τ₁ b) d⟩
  change Equiv.swap (τ₁ b) d (τ₁ a) = c
  rw [ha, Equiv.swap_apply_of_ne_of_ne hne.symm hcd]

private lemma sq_sum_eq_diag_add_offDiag {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (a : ι → ℝ) :
    (∑ i ∈ T, a i) ^ 2 =
      (∑ i ∈ T, a i * a i) + ∑ i ∈ T, ∑ j ∈ T.erase i, a i * a j := by
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ (Finset.add_sum_erase T (fun j ↦ a i * a j) hi).symm

private lemma norm_sum_smul_sq {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [DecidableEq ι] (T : Finset ι) (w : ι → ℝ) (x : ι → E) :
    ‖∑ i ∈ T, w i • x i‖ ^ 2 =
      (∑ i ∈ T, (w i * w i) * ‖x i‖ ^ 2) +
        ∑ i ∈ T, ∑ j ∈ T.erase i, (w i * w j) * ⟪x i, x j⟫ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum]
  have hterm (j : ι) : ⟪w i • x i, w j • x j⟫ = (w i * w j) * ⟪x i, x j⟫ := by
    rw [real_inner_smul_left, real_inner_smul_right]; ring
  simp_rw [hterm]
  rw [← Finset.add_sum_erase T _ hi, real_inner_self_eq_norm_sq]

private lemma sum_powersetCard_sign_mul_eq {n m : ℕ} (hm : 1 ≤ m) (hnm : n + 1 = 2 * m) :
    let S : Finset (Finset (Fin (n + 1))) :=
      (Finset.univ : Finset (Fin (n + 1))).powersetCard m
    let ε : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ :=
      fun I i ↦ if i ∈ I then 1 else -1
    ∃ c₀ : ℝ, (n : ℝ) * c₀ = -(S.card : ℝ) ∧
      ∀ i j : Fin (n + 1), i ≠ j → (∑ I ∈ S, ε I i * ε I j) = c₀ := by
  intro S ε
  let i₀ : Fin (n + 1) := ⟨0, by omega⟩
  let i₁ : Fin (n + 1) := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  let c₀ : ℝ := ∑ I ∈ S, ε I i₀ * ε I i₁
  have hc_perm (i j : Fin (n + 1)) (hij : i ≠ j) : (∑ I ∈ S, ε I i * ε I j) = c₀ := by
    obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_map_pair hi01 hij
    symm
    refine Finset.sum_bij (fun I _ ↦ I.map σ.toEmbedding)
      (fun I hI ↦ by rw [Finset.mem_powersetCard_univ] at hI ⊢; rw [Finset.card_map, hI])
      (fun _ _ _ _ heq ↦ Finset.map_injective σ.toEmbedding heq)
      (fun J hJ ↦ ⟨J.map σ.symm.toEmbedding,
        by rw [Finset.mem_powersetCard_univ] at hJ ⊢; rw [Finset.card_map, hJ], by ext; simp⟩) ?_
    intro I _
    have hmem (k : Fin (n + 1)) : σ k ∈ I.map σ.toEmbedding ↔ k ∈ I := by simp
    simp only [ε, ← hσ0, ← hσ1, hmem]
  have hsum_zero (I : Finset (Fin (n + 1))) (hI : I ∈ S) : ∑ i : Fin (n + 1), ε I i = 0 := by
    have hIcard : I.card = m := Finset.mem_powersetCard_univ.mp hI
    have hIc_card : Iᶜ.card = m := by rw [Finset.card_compl, Fintype.card_fin, hIcard]; omega
    rw [← Finset.sum_add_sum_compl I,
      Finset.sum_congr rfl fun i hi ↦ (by simp [ε, hi] : ε I i = 1),
      Finset.sum_congr rfl fun i hi ↦ (by simp [ε, Finset.mem_compl.mp hi] : ε I i = -1),
      Finset.sum_const, Finset.sum_const, hIcard, hIc_card, nsmul_eq_mul, nsmul_eq_mul]
    ring
  have hident (I : Finset (Fin (n + 1))) (hI : I ∈ S) :
      ((n : ℝ) + 1) + ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, ε I i * ε I j = 0 := by
    have hsq := sq_sum_eq_diag_add_offDiag Finset.univ (ε I)
    rw [hsum_zero I hI, zero_pow two_ne_zero] at hsq
    have hdiag : ∑ i : Fin (n + 1), ε I i * ε I i = (n : ℝ) + 1 := by
      have h1 (i : Fin (n + 1)) : ε I i * ε I i = 1 := by dsimp [ε]; split_ifs <;> norm_num
      simp_rw [h1]; simp
    linarith
  have htot : ∑ I ∈ S,
      (((n : ℝ) + 1) + ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, ε I i * ε I j) = 0 :=
    Finset.sum_eq_zero hident
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at htot
  have hswap : (∑ I ∈ S, ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, ε I i * ε I j) =
      ((n : ℝ) + 1) * ((n : ℝ) * c₀) := by
    rw [Finset.sum_comm]
    have hinner (i : Fin (n + 1)) :
        (∑ I ∈ S, ∑ j ∈ Finset.univ.erase i, ε I i * ε I j) = (n : ℝ) * c₀ := by
      rw [Finset.sum_comm,
        Finset.sum_congr rfl fun j hj ↦ hc_perm i j (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, add_tsub_cancel_right, nsmul_eq_mul]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  rw [hswap] at htot
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlin : (S.card : ℝ) + (n : ℝ) * c₀ = 0 := by nlinarith
  exact ⟨c₀, by linarith, hc_perm⟩

private lemma exists_balanced_subset_norm_sub_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n m : ℕ} (hm : 1 ≤ m) (hnm : n + 1 = 2 * m)
    (x : Fin (n + 1) → E) (hsum : ∑ i : Fin (n + 1), x i = 0) (hnorm : ∀ i, ‖x i‖ ≤ 1) :
    ∃ I : Finset (Fin (n + 1)), I.card = m ∧
      ‖(∑ i ∈ I, x i) - ∑ j ∈ Iᶜ, x j‖ ^ 2 ≤ 2 * ((n : ℝ) + 1) := by
  let S : Finset (Finset (Fin (n + 1))) :=
    (Finset.univ : Finset (Fin (n + 1))).powersetCard m
  let ε : Finset (Fin (n + 1)) → Fin (n + 1) → ℝ := fun I i ↦ if i ∈ I then 1 else -1
  have hn1 : 1 ≤ n := by omega
  have hSne : S.Nonempty := Finset.card_pos.mp <| by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos (by omega)
  obtain ⟨c₀, hc₀_eq, hc₀_sum⟩ := sum_powersetCard_sign_mul_eq hm hnm
  have hoff_x : ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, ⟪x i, x j⟫ =
      -∑ i : Fin (n + 1), ‖x i‖ ^ 2 := by
    have h0 := norm_sum_smul_sq Finset.univ (fun _ : Fin (n + 1) ↦ (1 : ℝ)) x
    simp only [one_smul, one_mul, hsum, norm_zero, zero_pow two_ne_zero] at h0
    linarith
  have havg : (∑ I ∈ S, ‖∑ i : Fin (n + 1), ε I i • x i‖ ^ 2) =
      ((S.card : ℝ) - c₀) * ∑ i : Fin (n + 1), ‖x i‖ ^ 2 := by
    have hexp (I : Finset (Fin (n + 1))) :
        ‖∑ i : Fin (n + 1), ε I i • x i‖ ^ 2 =
          (∑ i : Fin (n + 1), ‖x i‖ ^ 2) +
            ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, (ε I i * ε I j) * ⟪x i, x j⟫ := by
      rw [norm_sum_smul_sq]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : ε I i * ε I i = 1 := by dsimp [ε]; split_ifs <;> norm_num
      rw [h1, one_mul]
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
    have hswap : (∑ i : Fin (n + 1), ∑ I ∈ S, ∑ j ∈ Finset.univ.erase i,
        (ε I i * ε I j) * ⟪x i, x j⟫) =
        c₀ * ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, ⟪x i, x j⟫ := by
      calc (∑ i : Fin (n + 1), ∑ I ∈ S, ∑ j ∈ Finset.univ.erase i,
            (ε I i * ε I j) * ⟪x i, x j⟫)
          = ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, c₀ * ⟪x i, x j⟫ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [← Finset.sum_mul, hc₀_sum i j (Finset.ne_of_mem_erase hj).symm]
        _ = c₀ * ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i, ⟪x i, x j⟫ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hswap, hoff_x]; ring
  have hc₀_ge : -(S.card : ℝ) ≤ c₀ := by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    have hSc_nn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hsum_norm_le : ∑ i : Fin (n + 1), ‖x i‖ ^ 2 ≤ (n : ℝ) + 1 := by
    calc ∑ i : Fin (n + 1), ‖x i‖ ^ 2
        ≤ ∑ _ : Fin (n + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          nlinarith [hnorm i, norm_nonneg (x i)]
      _ = (n : ℝ) + 1 := by simp
  have hsum_nn : 0 ≤ ∑ i : Fin (n + 1), ‖x i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have htot_le : (∑ I ∈ S, ‖∑ i : Fin (n + 1), ε I i • x i‖ ^ 2) ≤
      ∑ _ ∈ S, (2 * ((n : ℝ) + 1)) := by
    rw [havg, Finset.sum_const, nsmul_eq_mul]
    calc ((S.card : ℝ) - c₀) * ∑ i : Fin (n + 1), ‖x i‖ ^ 2
        ≤ (2 * (S.card : ℝ)) * ∑ i : Fin (n + 1), ‖x i‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) hsum_nn
      _ ≤ (2 * (S.card : ℝ)) * ((n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left hsum_norm_le (by positivity)
      _ = (S.card : ℝ) * (2 * ((n : ℝ) + 1)) := by ring
  obtain ⟨I, hIS, hIle⟩ := Finset.exists_le_of_sum_le hSne htot_le
  refine ⟨I, Finset.mem_powersetCard_univ.mp hIS, ?_⟩
  have hsplit : (∑ i : Fin (n + 1), ε I i • x i) = (∑ i ∈ I, x i) - ∑ j ∈ Iᶜ, x j := by
    rw [← Finset.sum_add_sum_compl I,
      Finset.sum_congr rfl fun i hi ↦ (by simp [ε, hi] : ε I i • x i = x i),
      Finset.sum_congr rfl fun j hj ↦
        (by simp [ε, Finset.mem_compl.mp hj] : ε I j • x j = -x j),
      Finset.sum_neg_distrib, sub_eq_add_neg]
  rwa [← hsplit]

variable {E : Type*}

/-- Every `n`-simplex `s : Affine.Simplex ℝ E n` has affine dimension `n`. -/
theorem affineDim_closedSimplex [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (s : Affine.Simplex ℝ E n) : Convex.affineDim s.closedSimplex = n := by
  rw [Convex.affineDim_def, Affine.Simplex.closedSimplex_def, ← direction_affineSpan,
    affineSpan_convexHull, direction_affineSpan]
  exact s.independent.finrank_vectorSpan (Fintype.card_fin (n + 1))

section InnerProductSimplex

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma closedSimplex_face_and_vertexComp {n : ℕ} (s : Affine.Simplex ℝ E n)
    (I : Finset (Fin (n + 1))) (hIne : I.Nonempty) (hIc_ne : Iᶜ.Nonempty) :
    let F := convexHull ℝ (s.points '' (I : Set (Fin (n + 1))))
    F ∈ nonemptyFaces s.closedSimplex ∧ F ⊂ s.closedSimplex ∧
      vertexComp s.closedSimplex F =
        convexHull ℝ (s.points '' (↑Iᶜ : Set (Fin (n + 1)))) := by
  intro F
  let C : Set E := s.closedSimplex
  have hF_face : Convex.IsFace C F :=
    (Convex.isFace_closedSimplex_iff s).mpr ⟨(I : Set (Fin (n + 1))), rfl⟩
  obtain ⟨i₀, hi₀⟩ := hIne
  have hF_ne : F.Nonempty := ⟨s.points i₀, subset_convexHull ℝ _ ⟨i₀, hi₀, rfl⟩⟩
  have hpt_iff (j : Fin (n + 1)) : s.points j ∈ F ↔ j ∈ I := by
    refine ⟨fun hjF ↦ ?_, fun hjI ↦ subset_convexHull ℝ _ ⟨j, hjI, rfl⟩⟩
    have hjExtF : s.points j ∈ F.extremePoints ℝ := by
      rw [hF_face.extremePoints_eq, Convex.extremePoints_closedSimplex s]
      exact ⟨⟨j, rfl⟩, hjF⟩
    obtain ⟨i, hiI, hij⟩ := extremePoints_convexHull_subset hjExtF
    exact s.independent.injective hij ▸ hiI
  obtain ⟨j₀, hj₀⟩ := hIc_ne
  have hFC : F ⊂ C := ssubset_iff_subset_not_subset.mpr ⟨hF_face.subset, fun hsub ↦ by
    have hj₀C : s.points j₀ ∈ C := by
      change s.points j₀ ∈ s.closedSimplex
      rw [Affine.Simplex.closedSimplex_def]
      exact subset_convexHull ℝ _ ⟨j₀, rfl⟩
    exact (Finset.mem_compl.mp hj₀) ((hpt_iff j₀).mp (hsub hj₀C))⟩
  have hvc : vertexComp C F = convexHull ℝ (s.points '' (↑Iᶜ : Set (Fin (n + 1)))) := by
    rw [vertexComp_def, Convex.extremePoints_closedSimplex s]
    congr 1; ext z
    simp only [Set.mem_sdiff, Set.mem_range, Set.mem_image, Finset.mem_coe, Finset.mem_compl]
    exact ⟨fun ⟨⟨j, hzj⟩, hjnotF⟩ ↦ ⟨j, fun hjI ↦ hjnotF (hzj ▸ (hpt_iff j).mpr hjI), hzj⟩,
      fun ⟨j, hjnotI, hzj⟩ ↦ ⟨⟨j, hzj⟩, fun hjF ↦ hjnotI ((hpt_iff j).mp (hzj.symm ▸ hjF))⟩⟩
  exact ⟨mem_nonemptyFaces_iff.mpr ⟨hF_face, hF_ne⟩, hFC, hvc⟩

/-- For any odd natural number `n` and any `n`-dimensional simplex `s : Affine.Simplex ℝ E n` in a
finite-dimensional real inner product space, the facial-distance-to-diameter ratio satisfies
`facialDist s.closedSimplex / Metric.diam s.closedSimplex ≤ 2 * Real.sqrt 2 / Real.sqrt (n + 1)`.
-/
theorem facialDist_div_diam_closedSimplex_le_of_odd {n : ℕ} (hn : Odd n)
    (s : Affine.Simplex ℝ E n) :
    facialDist s.closedSimplex / Metric.diam s.closedSimplex ≤
      2 * Real.sqrt 2 / Real.sqrt (n + 1 : ℝ) := by
  classical
  obtain ⟨k, hk⟩ := hn
  let m : ℕ := k + 1
  have hm1 : 1 ≤ m := by omega
  have hnm : n + 1 = 2 * m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let C : Set E := s.closedSimplex
  have hC_poly : Convex.IsPolytope C := ⟨Finset.univ.image s.points, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact s.closedSimplex_def.symm⟩
  have hs_mem (i : Fin (n + 1)) : s.points i ∈ C := by
    change s.points i ∈ s.closedSimplex
    rw [Affine.Simplex.closedSimplex_def]; exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have hC_nt : C.Nontrivial := ⟨s.points ⟨0, by omega⟩, hs_mem _,
    s.points ⟨1, by omega⟩, hs_mem _,
    fun h ↦ Nat.zero_ne_one (congrArg Fin.val (s.independent.injective h))⟩
  let d : ℝ := Metric.diam C
  have hd_pos : 0 < d := diam_pos_of_isPolytope hC_poly hC_nt
  let b : E := ((n : ℝ) + 1)⁻¹ • ∑ i : Fin (n + 1), s.points i
  let x : Fin (n + 1) → E := fun i ↦ d⁻¹ • (s.points i - b)
  have hsub_sum : ∑ i : Fin (n + 1), (s.points i - b) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    rw [hcast, smul_smul, mul_inv_cancel₀ hn1_pos.ne', one_smul, sub_self]
  have hx_sum : ∑ i : Fin (n + 1), x i = 0 := by
    dsimp [x]; rw [← Finset.smul_sum, hsub_sum, smul_zero]
  have hx_norm (i : Fin (n + 1)) : ‖x i‖ ≤ 1 := by
    let q : E := ∑ j ∈ Finset.univ.erase i, (n : ℝ)⁻¹ • s.points j
    have hqC : q ∈ C := s.convex_closedSimplex.sum_mem (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
      (by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, add_tsub_cancel_right, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne'])
      fun j _ ↦ hs_mem j
    have hdist_le : ‖s.points i - q‖ ≤ d := by
      simpa [dist_eq_norm] using
        Metric.dist_le_diam_of_mem hC_poly.isCompact.isBounded (hs_mem i) hqC
    have hqb : q - b = (n : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, (s.points j - b) := by
      dsimp [q]
      rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        add_tsub_cancel_right, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        inv_mul_cancel₀ hn_pos.ne', one_smul]
    have herase_x : ∑ j ∈ Finset.univ.erase i, x j = -x i :=
      eq_neg_of_add_eq_zero_right <| hx_sum ▸
        Finset.add_sum_erase Finset.univ x (Finset.mem_univ i)
    have hscale : d⁻¹ • (s.points i - q) = (1 + (n : ℝ)⁻¹) • x i := by
      rw [show s.points i - q = (s.points i - b) - (q - b) by abel, hqb, smul_sub,
        smul_comm d⁻¹ (n : ℝ)⁻¹, Finset.smul_sum]
      change x i - (n : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, x j = _
      rw [herase_x, smul_neg, sub_neg_eq_add, add_smul, one_smul]
    have hprod_le : (1 + (n : ℝ)⁻¹) * ‖x i‖ ≤ 1 := by
      calc (1 + (n : ℝ)⁻¹) * ‖x i‖
          = ‖(1 + (n : ℝ)⁻¹) • x i‖ := by
            symm; exact (norm_smul _ _).trans (by rw [Real.norm_of_nonneg (by positivity)])
        _ = ‖d⁻¹ • (s.points i - q)‖ := by rw [hscale]
        _ = d⁻¹ * ‖s.points i - q‖ := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le)]
        _ ≤ d⁻¹ * d := mul_le_mul_of_nonneg_left hdist_le (inv_nonneg.mpr hd_pos.le)
        _ = 1 := inv_mul_cancel₀ hd_pos.ne'
    nlinarith [norm_nonneg (x i), inv_nonneg.mpr hn_pos.le]
  obtain ⟨I, hIcard, hInorm_sq⟩ :=
    exists_balanced_subset_norm_sub_sq_le hm1 hnm x hx_sum hx_norm
  have hIc_card : Iᶜ.card = m := by rw [Finset.card_compl, Fintype.card_fin, hIcard]; omega
  obtain ⟨hF_mem, hFC, hvc⟩ := closedSimplex_face_and_vertexComp s I
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
  let F : Set E := convexHull ℝ (s.points '' (I : Set (Fin (n + 1))))
  let p : E := ∑ i ∈ I, (m : ℝ)⁻¹ • s.points i
  let q : E := ∑ j ∈ Iᶜ, (m : ℝ)⁻¹ • s.points j
  have hpF : p ∈ F :=
    (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ inv_nonneg.mpr hm_pos.le)
      (by rw [Finset.sum_const, hIcard, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne'])
      fun i hi ↦ subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  have hqVC : q ∈ vertexComp C F := hvc ▸
    (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ inv_nonneg.mpr hm_pos.le)
      (by rw [Finset.sum_const, hIc_card, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne'])
      fun j hj ↦ subset_convexHull ℝ _ ⟨j, hj, rfl⟩
  have hfd_le : facialDist C ≤ ‖p - q‖ :=
    (facialDist_le_setDist hF_mem hFC).trans (setDist_le_norm_sub hpF hqVC)
  have hp_sub_b : p - b = (m : ℝ)⁻¹ • ∑ i ∈ I, (s.points i - b) := by
    dsimp [p]; rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, hIcard, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]
  have hq_sub_b : q - b = (m : ℝ)⁻¹ • ∑ j ∈ Iᶜ, (s.points j - b) := by
    dsimp [q]; rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, hIc_card, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]
  have hscaled_pq : d⁻¹ • (p - q) = (m : ℝ)⁻¹ • ((∑ i ∈ I, x i) - ∑ j ∈ Iᶜ, x j) := by
    rw [show p - q = (p - b) - (q - b) by abel, hp_sub_b, hq_sub_b, ← smul_sub,
      smul_comm d⁻¹ (m : ℝ)⁻¹, smul_sub, Finset.smul_sum, Finset.smul_sum]
  have hnorm_sub_le : ‖(∑ i ∈ I, x i) - ∑ j ∈ Iᶜ, x j‖ ≤ Real.sqrt (2 * ((n : ℝ) + 1)) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt hInorm_sq
  have hm_cast : (m : ℝ) = ((n : ℝ) + 1) / 2 := by
    have hcast : ((n + 1 : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := congrArg Nat.cast hnm
    push_cast at hcast; linarith
  calc facialDist C / d
      ≤ ‖p - q‖ / d := div_le_div_of_nonneg_right hfd_le hd_pos.le
    _ = ‖d⁻¹ • (p - q)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), div_eq_inv_mul]
    _ = (m : ℝ)⁻¹ * ‖(∑ i ∈ I, x i) - ∑ j ∈ Iᶜ, x j‖ := by
        rw [hscaled_pq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    _ ≤ (m : ℝ)⁻¹ * Real.sqrt (2 * ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hnorm_sub_le (inv_nonneg.mpr hm_pos.le)
    _ = 2 * Real.sqrt 2 / Real.sqrt ((n : ℝ) + 1) := by
        have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn1_pos
        rw [hm_cast, inv_div, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
          eq_div_iff hsqrt_pos.ne']
        calc 2 / ((n : ℝ) + 1) * (Real.sqrt 2 * Real.sqrt ((n : ℝ) + 1)) *
              Real.sqrt ((n : ℝ) + 1)
            = 2 * Real.sqrt 2 / ((n : ℝ) + 1) *
                (Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by ring
          _ = 2 * Real.sqrt 2 := by
              rw [Real.mul_self_sqrt hn1_pos.le, div_mul_cancel₀ _ hn1_pos.ne']

/-- For any odd natural number `n` and any `n`-dimensional simplex `s : Affine.Simplex ℝ E n` in a
finite-dimensional real inner product space,
`facialDist s.closedSimplex / Metric.diam s.closedSimplex ≤ 2 * Real.sqrt 2 / Real.sqrt n`. -/
theorem facialDist_div_diam_closedSimplex_le_div_sqrt_of_odd {n : ℕ} (hn : Odd n)
    (s : Affine.Simplex ℝ E n) :
    facialDist s.closedSimplex / Metric.diam s.closedSimplex ≤
      2 * Real.sqrt 2 / Real.sqrt (n : ℝ) := by
  obtain ⟨k, hk⟩ := hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  exact (facialDist_div_diam_closedSimplex_le_of_odd ⟨k, hk⟩ s).trans
    (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hn_pos)
      (Real.sqrt_le_sqrt (by linarith)))

/-- For any full-dimensional simplex `C : Set E` (`Convex.IsSimplex C`) in a finite-dimensional
real inner product space `E` of odd dimension `Module.finrank ℝ E`,
`facialDist C / Metric.diam C ≤ 2 * Real.sqrt 2 / Real.sqrt (Module.finrank ℝ E + 1)`. -/
theorem facialDist_div_diam_le_of_isSimplex_of_odd {C : Set E} (hC : Convex.IsSimplex C)
    (hn : Odd (Module.finrank ℝ E)) :
    facialDist C / Metric.diam C ≤
      2 * Real.sqrt 2 / Real.sqrt (Module.finrank ℝ E + 1 : ℝ) := by
  rw [Convex.isSimplex_iff] at hC
  obtain ⟨s, rfl⟩ := hC
  exact facialDist_div_diam_closedSimplex_le_of_odd hn s

end InnerProductSimplex

end OddSimplexUpperBound

/-! ### 3. Distorted $\ell_1$ unit ball in $\mathbb{R}^3$ and vertex-insertion counterexample -/

section DistortedL1Ball

/-- The **distorted $\ell_1$ unit ball** in $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`), defined as
the convex hull of `e₀`, `-e₀`, `e₁ + ε • e₀`, `-e₁ + ε • e₀`, `e₂ - ε • e₀`, and `-e₂ - ε • e₀`.
-/
@[expose] noncomputable def distortedL1Ball (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  convexHull ℝ {e₀, -e₀, e₁ + ε • e₀, -e₁ + ε • e₀, e₂ - ε • e₀, -e₂ - ε • e₀}

/-- Definitional unfolding of `distortedL1Ball`. -/
theorem distortedL1Ball_def (ε : ℝ) :
    distortedL1Ball ε =
      let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
      let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
      let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
      convexHull ℝ {e₀, -e₀, e₁ + ε • e₀, -e₁ + ε • e₀, e₂ - ε • e₀, -e₂ - ε • e₀} := rfl

/-- The **reduced distorted $\ell_1$ unit ball** in $\mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`),
obtained by omitting `e₀` from the generating set of `distortedL1Ball ε`. -/
@[expose] noncomputable def reducedDistortedL1Ball (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  convexHull ℝ {-e₀, e₁ + ε • e₀, -e₁ + ε • e₀, e₂ - ε • e₀, -e₂ - ε • e₀}

/-- Definitional unfolding of `reducedDistortedL1Ball`. -/
theorem reducedDistortedL1Ball_def (ε : ℝ) :
    reducedDistortedL1Ball ε =
      let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
      let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
      let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
      convexHull ℝ {-e₀, e₁ + ε • e₀, -e₁ + ε • e₀, e₂ - ε • e₀, -e₂ - ε • e₀} := rfl

/-- The distinguished edge `segment ℝ (e₁ + ε • e₀) (-e₁ + ε • e₀)` of `reducedDistortedL1Ball ε`
exposed by the first coordinate functional when `0 < ε`. -/
@[expose] noncomputable def distortedL1Edge (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  segment ℝ (e₁ + ε • e₀) (-e₁ + ε • e₀)

/-- Definitional unfolding of `distortedL1Edge`. -/
theorem distortedL1Edge_def (ε : ℝ) :
    distortedL1Edge ε =
      let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
      let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
      segment ℝ (e₁ + ε • e₀) (-e₁ + ε • e₀) := rfl

private lemma single_apply_fin3 (k i : Fin 3) (a : ℝ) :
    (EuclideanSpace.single k a) i = if i = k then a else 0 := by
  change (Pi.single (M := fun _ ↦ ℝ) k a) i = _
  simp [Pi.single_apply, eq_comm]

private lemma norm_single_one_fin3 (k : Fin 3) :
    ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single k (1 : ℝ)‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma mem_extremePoints_convexHull_of_strict_max {V : Type*} [AddCommGroup V]
    [Module ℝ V] {S : Set V} {v : V} (hvS : v ∈ S) (f : V →ₗ[ℝ] ℝ)
    (hstrict : ∀ w ∈ S, w = v ∨ f w < f v) :
    v ∈ (convexHull ℝ S).extremePoints ℝ := by
  have hconv : Convex ℝ {x : V | x = v ∨ f x < f v} := by
    rintro x hx y hy a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [add_zero] at hab; subst hab; simpa
    rcases hx with rfl | hfx <;> rcases hy with rfl | hfy
    · left; rw [← add_smul, hab, one_smul]
    · right; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linarith [mul_lt_mul_of_pos_left hfy hb_pos,
        show a * f x + b * f x = f x by rw [← add_mul, hab, one_mul]]
    · right; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linarith [mul_lt_mul_of_pos_left hfx ha_pos,
        show a * f y + b * f y = f y by rw [← add_mul, hab, one_mul]]
    · right; rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linarith [mul_lt_mul_of_pos_left hfx ha_pos, mul_lt_mul_of_pos_left hfy hb_pos,
        show a * f v + b * f v = f v by rw [← add_mul, hab, one_mul]]
  have hsub : convexHull ℝ S ⊆ {x : V | x = v ∨ f x < f v} := convexHull_min hstrict hconv
  refine ⟨subset_convexHull ℝ S hvS, fun x hxC y hyC ⟨a, b, ha, hb, hab, hsum⟩ ↦ ?_⟩
  rcases hsub hxC with rfl | hfx
  · rfl
  · exfalso
    have hfy_le : f y ≤ f v := (hsub hyC).elim (fun h ↦ h ▸ le_rfl) le_of_lt
    have hfv := congrArg f hsum
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hfv
    linarith [mul_lt_mul_of_pos_left hfx ha, mul_le_mul_of_nonneg_left hfy_le hb.le,
      show a * f v + b * f v = f v by rw [← add_mul, hab, one_mul]]

private lemma exists_weights_of_mem_convexHull_image {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Finset ι) (f : ι → V) {x : V} (hx : x ∈ convexHull ℝ (f '' (S : Set ι))) :
    ∃ w : ι → ℝ, (∀ i ∈ S, 0 ≤ w i) ∧ (∑ i ∈ S, w i = 1) ∧ x = ∑ i ∈ S, w i • f i := by
  classical
  let M : Set V := {z : V | ∃ w : ι → ℝ,
    (∀ i ∈ S, 0 ≤ w i) ∧ (∑ i ∈ S, w i = 1) ∧ z = ∑ i ∈ S, w i • f i}
  have hgen : f '' (S : Set ι) ⊆ M := by
    rintro _ ⟨k, hkS, rfl⟩
    have hkS' : k ∈ S := Finset.mem_coe.mp hkS
    refine ⟨fun i ↦ if i = k then 1 else 0,
      fun _ _ ↦ by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
    · rw [Finset.sum_ite_eq' S k, ite_eq_left_iff.mpr fun h ↦ absurd hkS' h]
    · simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq' S k]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hkS' h]
  have hconv : Convex ℝ M := by
    rintro _ ⟨w₁, hw₁_nn, hw₁_sum, rfl⟩ _ ⟨w₂, hw₂_nn, hw₂_sum, rfl⟩ a b ha hb hab
    refine ⟨fun i ↦ a * w₁ i + b * w₂ i,
      fun i hi ↦ add_nonneg (mul_nonneg ha (hw₁_nn i hi)) (mul_nonneg hb (hw₂_nn i hi)), ?_, ?_⟩
    · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁_sum, hw₂_sum, mul_one, hab]
    · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  exact convexHull_min hgen hconv hx

private noncomputable def distortedVertex (ε : ℝ) : Fin 6 → EuclideanSpace ℝ (Fin 3)
  | ⟨0, _⟩ => EuclideanSpace.single 0 1
  | ⟨1, _⟩ => -EuclideanSpace.single 0 1
  | ⟨2, _⟩ => EuclideanSpace.single 1 1 + ε • EuclideanSpace.single 0 1
  | ⟨3, _⟩ => -EuclideanSpace.single 1 1 + ε • EuclideanSpace.single 0 1
  | ⟨4, _⟩ => EuclideanSpace.single 2 1 - ε • EuclideanSpace.single 0 1
  | ⟨5, _⟩ => -EuclideanSpace.single 2 1 - ε • EuclideanSpace.single 0 1

private noncomputable def distortedVertexDual : Fin 6 → (EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
  | ⟨0, _⟩ => EuclideanSpace.projₗ (𝕜 := ℝ) 0
  | ⟨1, _⟩ => -EuclideanSpace.projₗ (𝕜 := ℝ) 0
  | ⟨2, _⟩ => EuclideanSpace.projₗ (𝕜 := ℝ) 1
  | ⟨3, _⟩ => -EuclideanSpace.projₗ (𝕜 := ℝ) 1
  | ⟨4, _⟩ => EuclideanSpace.projₗ (𝕜 := ℝ) 2
  | ⟨5, _⟩ => -EuclideanSpace.projₗ (𝕜 := ℝ) 2

private lemma range_distortedVertex (ε : ℝ) :
    Set.range (distortedVertex ε) =
      let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
      let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
      let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
      {e₀, -e₀, e₁ + ε • e₀, -e₁ + ε • e₀, e₂ - ε • e₀, -e₂ - ε • e₀} := by
  ext x; simp only [Set.mem_range, mem_insert_iff, mem_singleton_iff]
  refine ⟨by rintro ⟨k, rfl⟩; fin_cases k <;> simp [distortedVertex], ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]

private lemma image_erase_zero_distortedVertex (ε : ℝ) :
    distortedVertex ε '' (Finset.univ.erase (0 : Fin 6) : Set (Fin 6)) =
      let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
      let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
      let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
      {-e₀, e₁ + ε • e₀, -e₁ + ε • e₀, e₂ - ε • e₀, -e₂ - ε • e₀} := by
  ext x
  simp only [Set.mem_image, Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true,
    mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨k, hk0, hkx⟩ ↦ ?_, ?_⟩
  · subst hkx; fin_cases k
    · exact False.elim (hk0 rfl)
    all_goals simp [distortedVertex]
  · rintro (rfl | rfl | rfl | rfl | rfl)
    exacts [⟨1, by decide, rfl⟩, ⟨2, by decide, rfl⟩, ⟨3, by decide, rfl⟩,
      ⟨4, by decide, rfl⟩, ⟨5, by decide, rfl⟩]

private lemma distortedL1Ball_eq_convexHull_range (ε : ℝ) :
    distortedL1Ball ε = convexHull ℝ (Set.range (distortedVertex ε)) := by
  rw [distortedL1Ball_def, range_distortedVertex]

private lemma reducedDistortedL1Ball_eq_convexHull_image (ε : ℝ) :
    reducedDistortedL1Ball ε =
      convexHull ℝ (distortedVertex ε '' (Finset.univ.erase (0 : Fin 6) : Set (Fin 6))) := by
  rw [reducedDistortedL1Ball_def, image_erase_zero_distortedVertex]

private lemma mem_distortedL1Ball_vertex (ε : ℝ) (k : Fin 6) :
    distortedVertex ε k ∈ distortedL1Ball ε := by
  rw [distortedL1Ball_eq_convexHull_range]; exact subset_convexHull ℝ _ ⟨k, rfl⟩

private lemma mem_reducedDistortedL1Ball_vertex (ε : ℝ) {k : Fin 6} (hk : k ≠ 0) :
    distortedVertex ε k ∈ reducedDistortedL1Ball ε := by
  rw [reducedDistortedL1Ball_eq_convexHull_image]
  exact subset_convexHull ℝ _ ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩, rfl⟩

private lemma distortedVertexDual_strict {ε : ℝ} (hε_gt : -1 < ε) (hε_lt : ε < 1)
    (k j : Fin 6) :
    j = k ∨ distortedVertexDual k (distortedVertex ε j) <
      distortedVertexDual k (distortedVertex ε k) := by
  fin_cases k <;> fin_cases j <;>
    simp [distortedVertexDual, distortedVertex, EuclideanSpace.projₗ] <;> linarith

private lemma distortedVertex_injective {ε : ℝ} (hε_gt : -1 < ε) (hε_lt : ε < 1) :
    Function.Injective (distortedVertex ε) := fun j k hjk ↦
  (distortedVertexDual_strict hε_gt hε_lt k j).elim id fun hlt ↦
    False.elim (lt_irrefl _ (hjk ▸ hlt))

/-- Every `distortedL1Ball ε` is a convex polytope in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isPolytope_distortedL1Ball (ε : ℝ) : Convex.IsPolytope (distortedL1Ball ε) :=
  ⟨Finset.univ.image (distortedVertex ε), by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, distortedL1Ball_eq_convexHull_range]⟩

/-- Every `reducedDistortedL1Ball ε` is a convex polytope in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isPolytope_reducedDistortedL1Ball (ε : ℝ) :
    Convex.IsPolytope (reducedDistortedL1Ball ε) :=
  ⟨(Finset.univ.erase (0 : Fin 6)).image (distortedVertex ε), by
    rw [Finset.coe_image, reducedDistortedL1Ball_eq_convexHull_image]⟩

/-- `distortedL1Ball ε` equals the convex hull of inserting `e₀` into
`reducedDistortedL1Ball ε`. -/
theorem distortedL1Ball_eq_convexHull_insert (ε : ℝ) :
    distortedL1Ball ε =
      convexHull ℝ (insert (EuclideanSpace.single 0 1) (reducedDistortedL1Ball ε)) := by
  rw [distortedL1Ball_def, reducedDistortedL1Ball_def]
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let S₅ : Set (EuclideanSpace ℝ (Fin 3)) :=
    {-e₀, EuclideanSpace.single 1 1 + ε • e₀, -EuclideanSpace.single 1 1 + ε • e₀,
      EuclideanSpace.single 2 1 - ε • e₀, -EuclideanSpace.single 2 1 - ε • e₀}
  change convexHull ℝ (insert e₀ S₅) = convexHull ℝ (insert e₀ (convexHull ℝ S₅))
  refine Subset.antisymm (convexHull_mono (insert_subset_insert (subset_convexHull ℝ S₅))) ?_
  exact convexHull_min (insert_subset (subset_convexHull ℝ _ (mem_insert e₀ S₅))
    (convexHull_mono (subset_insert e₀ S₅))) (convex_convexHull ℝ (insert e₀ S₅))

/-- Monotonicity of inclusion: `reducedDistortedL1Ball ε ⊆ distortedL1Ball ε`. -/
theorem reducedDistortedL1Ball_subset_distortedL1Ball (ε : ℝ) :
    reducedDistortedL1Ball ε ⊆ distortedL1Ball ε := by
  rw [distortedL1Ball_eq_convexHull_insert]
  exact (subset_insert _ _).trans (subset_convexHull ℝ _)

/-- At `ε = 0`, `distortedL1Ball 0` coincides with the three-dimensional Euclidean $\ell_1$ unit
ball `ConvexBody.euclideanUnitCrosspolytope 3`. -/
theorem distortedL1Ball_zero :
    distortedL1Ball 0 =
      (ConvexBody.euclideanUnitCrosspolytope 3 : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hcross := (isPolytope_euclideanUnitCrosspolytope 3).convexHull_extremePoints
  rw [extremePoints_euclideanUnitCrosspolytope (by omega : 1 ≤ 3)] at hcross
  rw [hcross, distortedL1Ball_eq_convexHull_range]
  congr 1; ext v
  simp only [Set.mem_range, mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    fin_cases k
    exacts [⟨0, true, by simp [distortedVertex]⟩, ⟨0, false, by simp [distortedVertex]⟩,
      ⟨1, true, by simp [distortedVertex]⟩, ⟨1, false, by simp [distortedVertex]⟩,
      ⟨2, true, by simp [distortedVertex]⟩, ⟨2, false, by simp [distortedVertex]⟩]
  · rintro ⟨i, b, rfl⟩
    fin_cases i <;> cases b
    exacts [⟨1, by simp [distortedVertex]⟩, ⟨0, by simp [distortedVertex]⟩,
      ⟨3, by simp [distortedVertex]⟩, ⟨2, by simp [distortedVertex]⟩,
      ⟨5, by simp [distortedVertex]⟩, ⟨4, by simp [distortedVertex]⟩]

/-- At `ε = 0`, the facial distance of `distortedL1Ball 0` is `1 / Real.sqrt 2`. -/
theorem facialDist_distortedL1Ball_zero :
    facialDist (distortedL1Ball 0) = 1 / Real.sqrt 2 := by
  rw [distortedL1Ball_zero, facialDist_euclideanUnitCrosspolytope (by omega : 2 ≤ 3)]; norm_num

/-- For `0 ≤ ε < 1`, the extreme points of `distortedL1Ball ε` are precisely its 6 generating
vertices. -/
theorem extremePoints_distortedL1Ball {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    (distortedL1Ball ε).extremePoints ℝ =
      let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
      let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
      let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
      {e₀, -e₀, e₁ + ε • e₀, -e₁ + ε • e₀, e₂ - ε • e₀, -e₂ - ε • e₀} := by
  rw [distortedL1Ball_eq_convexHull_range, ← range_distortedVertex ε]
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨k, rfl⟩
  refine mem_extremePoints_convexHull_of_strict_max ⟨k, rfl⟩ (distortedVertexDual k) ?_
  rintro _ ⟨j, rfl⟩
  exact (distortedVertexDual_strict (by linarith) hε₁ k j).imp_left (congrArg (distortedVertex ε))

private lemma extremePoints_distortedL1Ball_eq_range {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    (distortedL1Ball ε).extremePoints ℝ = Set.range (distortedVertex ε) := by
  rw [extremePoints_distortedL1Ball hε₀ hε₁, range_distortedVertex]

/-- For `0 ≤ ε < 1`, the extreme points of `reducedDistortedL1Ball ε` are precisely its 5
generating vertices. -/
theorem extremePoints_reducedDistortedL1Ball {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    (reducedDistortedL1Ball ε).extremePoints ℝ =
      let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
      let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
      let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
      {-e₀, e₁ + ε • e₀, -e₁ + ε • e₀, e₂ - ε • e₀, -e₂ - ε • e₀} := by
  rw [reducedDistortedL1Ball_eq_convexHull_image, ← image_erase_zero_distortedVertex ε]
  refine Subset.antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨k, hk, rfl⟩
  refine mem_extremePoints_convexHull_of_strict_max ⟨k, hk, rfl⟩ (distortedVertexDual k) ?_
  rintro _ ⟨j, _, rfl⟩
  exact (distortedVertexDual_strict (by linarith) hε₁ k j).imp_left (congrArg (distortedVertex ε))

/-- For `0 ≤ ε < 1`, every extreme point of `reducedDistortedL1Ball ε` remains an extreme point of
`distortedL1Ball ε`. -/
theorem extremePoints_reducedDistortedL1Ball_subset {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    (reducedDistortedL1Ball ε).extremePoints ℝ ⊆ (distortedL1Ball ε).extremePoints ℝ := by
  rw [extremePoints_reducedDistortedL1Ball hε₀ hε₁, extremePoints_distortedL1Ball hε₀ hε₁]
  exact subset_insert _ _

/-- For `0 ≤ ε < 1`, `reducedDistortedL1Ball ε` has exactly `5` extreme points. -/
theorem ncard_extremePoints_reducedDistortedL1Ball {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    ((reducedDistortedL1Ball ε).extremePoints ℝ).ncard = 5 := by
  rw [extremePoints_reducedDistortedL1Ball hε₀ hε₁, ← image_erase_zero_distortedVertex ε,
    Set.ncard_image_of_injective _ (distortedVertex_injective (by linarith) hε₁),
    Set.ncard_coe_finset]
  decide

/-- For `0 ≤ ε < 1`, `distortedL1Ball ε` has exactly `6` extreme points. -/
theorem ncard_extremePoints_distortedL1Ball {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    ((distortedL1Ball ε).extremePoints ℝ).ncard = 6 := by
  rw [extremePoints_distortedL1Ball_eq_range hε₀ hε₁, ← Set.image_univ,
    Set.ncard_image_of_injective _ (distortedVertex_injective (by linarith) hε₁),
    Set.ncard_univ, Nat.card_fin]

private lemma vectorSpan_reducedDistortedL1Ball_eq_top {ε : ℝ} (hε₀ : 0 ≤ ε) :
    vectorSpan ℝ (reducedDistortedL1Ball ε) = ⊤ := by
  let P' := reducedDistortedL1Ball ε
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hv1 : -e₀ ∈ P' := mem_reducedDistortedL1Ball_vertex ε (k := 1) (by decide)
  have hv2 : e₁ + ε • e₀ ∈ P' := mem_reducedDistortedL1Ball_vertex ε (k := 2) (by decide)
  have hv3 : -e₁ + ε • e₀ ∈ P' := mem_reducedDistortedL1Ball_vertex ε (k := 3) (by decide)
  have hv4 : e₂ - ε • e₀ ∈ P' := mem_reducedDistortedL1Ball_vertex ε (k := 4) (by decide)
  have hv5 : -e₂ - ε • e₀ ∈ P' := mem_reducedDistortedL1Ball_vertex ε (k := 5) (by decide)
  have hmid : ε • e₀ ∈ P' := by
    have hcomb := (isPolytope_reducedDistortedL1Ball ε).convex hv2 hv3
      (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    rwa [show (1 / 2 : ℝ) • (e₁ + ε • e₀) + (1 / 2 : ℝ) • (-e₁ + ε • e₀) = ε • e₀ from by
      ext i; simp; ring] at hcomb
  have he1 : e₁ ∈ vectorSpan ℝ P' := by
    have hsub : (e₁ + ε • e₀) - (-e₁ + ε • e₀) ∈ vectorSpan ℝ P' :=
      vsub_mem_vectorSpan ℝ hv2 hv3
    rw [show (e₁ + ε • e₀) - (-e₁ + ε • e₀) = (2 : ℝ) • e₁ from by ext i; simp; ring] at hsub
    simpa using (vectorSpan ℝ P').smul_mem (2 : ℝ)⁻¹ hsub
  have he2 : e₂ ∈ vectorSpan ℝ P' := by
    have hsub : (e₂ - ε • e₀) - (-e₂ - ε • e₀) ∈ vectorSpan ℝ P' :=
      vsub_mem_vectorSpan ℝ hv4 hv5
    rw [show (e₂ - ε • e₀) - (-e₂ - ε • e₀) = (2 : ℝ) • e₂ from by ext i; simp; ring] at hsub
    simpa using (vectorSpan ℝ P').smul_mem (2 : ℝ)⁻¹ hsub
  have he0 : e₀ ∈ vectorSpan ℝ P' := by
    have hsub : ε • e₀ - (-e₀) ∈ vectorSpan ℝ P' := vsub_mem_vectorSpan ℝ hmid hv1
    rw [show ε • e₀ - (-e₀) = (1 + ε) • e₀ from by ext i; simp; ring] at hsub
    have h1e : 1 + ε ≠ 0 := by linarith
    simpa [inv_smul_smul₀ h1e] using (vectorSpan ℝ P').smul_mem (1 + ε)⁻¹ hsub
  rw [eq_top_iff]; intro x _
  rw [show x = x 0 • e₀ + x 1 • e₁ + x 2 • e₂ from by ext i; fin_cases i <;> simp [e₀, e₁, e₂]]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ he0) (Submodule.smul_mem _ _ he1))
    (Submodule.smul_mem _ _ he2)

/-- For `0 ≤ ε`, `reducedDistortedL1Ball ε` has full affine dimension `3` in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem affineDim_reducedDistortedL1Ball {ε : ℝ} (hε₀ : 0 ≤ ε) :
    Convex.affineDim (reducedDistortedL1Ball ε) = 3 := by
  rw [Convex.affineDim_def, vectorSpan_reducedDistortedL1Ball_eq_top hε₀, finrank_top,
    finrank_euclideanSpace_fin]

/-- For `0 ≤ ε`, `distortedL1Ball ε` has full affine dimension `3` in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem affineDim_distortedL1Ball {ε : ℝ} (hε₀ : 0 ≤ ε) :
    Convex.affineDim (distortedL1Ball ε) = 3 := by
  have htop : vectorSpan ℝ (distortedL1Ball ε) = ⊤ := eq_top_iff.mpr <|
    vectorSpan_reducedDistortedL1Ball_eq_top hε₀ ▸
      vectorSpan_mono ℝ (reducedDistortedL1Ball_subset_distortedL1Ball ε)
  rw [Convex.affineDim_def, htop, finrank_top, finrank_euclideanSpace_fin]

private lemma inner_single_fin3 (z : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    ⟪z, EuclideanSpace.single i 1⟫ = z i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]

private lemma distortedL1Edge_eq_supportFaceSet {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    distortedL1Edge ε =
      Convex.supportFaceSet (reducedDistortedL1Ball ε) (EuclideanSpace.single 0 1) := by
  let P' := reducedDistortedL1Ball ε
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let S := Convex.supportFaceSet P' e₀
  have hle_eps : ∀ y ∈ P', y 0 ≤ ε := by
    change ∀ y ∈ reducedDistortedL1Ball ε, y 0 ≤ ε
    rw [reducedDistortedL1Ball_def]
    refine convexHull_min ?_ ((convex_Iic ε).linear_preimage (EuclideanSpace.projₗ (𝕜 := ℝ) 0))
    rintro y (rfl | rfl | rfl | rfl | rfl) <;> simp [EuclideanSpace.projₗ] <;> linarith
  have hv2P' : e₁ + ε • e₀ ∈ P' := mem_reducedDistortedL1Ball_vertex ε (k := 2) (by decide)
  have hv3P' : -e₁ + ε • e₀ ∈ P' := mem_reducedDistortedL1Ball_vertex ε (k := 3) (by decide)
  have hv2S : e₁ + ε • e₀ ∈ S := Convex.mem_supportFaceSet_iff.mpr ⟨hv2P', fun y hy ↦ by
    rw [inner_single_fin3, inner_single_fin3]; simpa [e₀, e₁] using hle_eps y hy⟩
  have hv3S : -e₁ + ε • e₀ ∈ S := Convex.mem_supportFaceSet_iff.mpr ⟨hv3P', fun y hy ↦ by
    rw [inner_single_fin3, inner_single_fin3]; simpa [e₀, e₁] using hle_eps y hy⟩
  have hSeq := Convex.IsFace.eq_convexHull_extremePoints
    (isPolytope_reducedDistortedL1Ball ε) (Convex.isFace_supportFaceSet P' e₀)
  have hinter : P'.extremePoints ℝ ∩ S = {e₁ + ε • e₀, -e₁ + ε • e₀} := by
    rw [extremePoints_reducedDistortedL1Ball hε₀.le hε₁]
    ext z; simp only [Set.mem_inter_iff, mem_insert_iff, mem_singleton_iff]
    refine ⟨?_, fun h ↦ h.elim (fun hz ↦ ⟨Or.inr (Or.inl hz), hz ▸ hv2S⟩)
      (fun hz ↦ ⟨Or.inr (Or.inr (Or.inl hz)), hz ▸ hv3S⟩)⟩
    rintro ⟨(rfl | rfl | rfl | rfl | rfl), hzS⟩
    · exfalso; have h := (Convex.mem_supportFaceSet_iff.mp hzS).2 _ hv2P'
      rw [inner_single_fin3, inner_single_fin3] at h; simp [e₀, e₁] at h; linarith
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; have h := (Convex.mem_supportFaceSet_iff.mp hzS).2 _ hv2P'
      rw [inner_single_fin3, inner_single_fin3] at h; simp [e₀, e₁] at h; linarith
    · exfalso; have h := (Convex.mem_supportFaceSet_iff.mp hzS).2 _ hv2P'
      rw [inner_single_fin3, inner_single_fin3] at h; simp [e₀, e₁] at h; linarith
  rw [hinter, convexHull_pair] at hSeq
  rw [distortedL1Edge_def]; exact hSeq.symm

/-- For `0 < ε < 1`, `distortedL1Edge ε` is a nonempty face of `reducedDistortedL1Ball ε`. -/
theorem distortedL1Edge_mem_nonemptyFaces {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    distortedL1Edge ε ∈ nonemptyFaces (reducedDistortedL1Ball ε) := by
  rw [mem_nonemptyFaces_iff]
  exact ⟨distortedL1Edge_eq_supportFaceSet hε₀ hε₁ ▸ Convex.isFace_supportFaceSet _ _,
    by rw [distortedL1Edge_def]; exact ⟨_, left_mem_segment ℝ _ _⟩⟩

/-- For `0 < ε < 1`, `distortedL1Edge ε` is a proper subset of `reducedDistortedL1Ball ε`. -/
theorem distortedL1Edge_ssubset_reducedDistortedL1Ball {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    distortedL1Edge ε ⊂ reducedDistortedL1Ball ε := by
  have hmem := distortedL1Edge_mem_nonemptyFaces hε₀ hε₁
  refine ssubset_iff_subset_not_subset.mpr ⟨subset_of_mem_nonemptyFaces hmem, fun hsub ↦ ?_⟩
  have hv1E : distortedVertex ε 1 ∈ distortedL1Edge ε :=
    hsub (mem_reducedDistortedL1Ball_vertex ε (k := 1) (by decide))
  rw [distortedL1Edge_def] at hv1E
  obtain ⟨a, b, _, _, hab, hsum⟩ := hv1E
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hsum
  simp only [distortedVertex, PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
    single_apply_fin3, ↓reduceIte, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, zero_add,
    neg_zero] at h0
  linarith [show a * (ε * 1) + b * (ε * 1) = ε by linear_combination ε * hab]

/-- For `0 < ε < 1`, the distance between `distortedL1Edge ε` and its vertex complement in
`reducedDistortedL1Ball ε` is exactly `2 * ε`. -/
theorem setDist_distortedL1Edge_vertexComp {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    setDist (distortedL1Edge ε) (vertexComp (reducedDistortedL1Ball ε) (distortedL1Edge ε)) =
      2 * ε := by
  let P' := reducedDistortedL1Ball ε
  let F := distortedL1Edge ε
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hF_mem := distortedL1Edge_mem_nonemptyFaces hε₀ hε₁
  have hF_ss := distortedL1Edge_ssubset_reducedDistortedL1Ball hε₀ hε₁
  have hF_coord0 (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ F) : x 0 = ε := by
    rw [show F = distortedL1Edge ε from rfl, distortedL1Edge_def] at hx
    obtain ⟨a, b, _, _, hab, rfl⟩ := hx
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul, single_apply_fin3,
      ↓reduceIte, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, zero_add, neg_zero]
    linear_combination ε * hab
  have hVC_sub : vertexComp P' F ⊆ {y : EuclideanSpace ℝ (Fin 3) | y 0 ≤ -ε} := by
    rw [vertexComp_def, extremePoints_reducedDistortedL1Ball hε₀.le hε₁]
    refine convexHull_min ?_ ((convex_Iic (-ε)).linear_preimage (EuclideanSpace.projₗ (𝕜 := ℝ) 0))
    rintro y ⟨(rfl | rfl | rfl | rfl | rfl), hynotF⟩
    · simp; linarith
    · exact False.elim (hynotF (by change _ ∈ distortedL1Edge ε; rw [distortedL1Edge_def]
                                   exact left_mem_segment ℝ _ _))
    · exact False.elim (hynotF (by change _ ∈ distortedL1Edge ε; rw [distortedL1Edge_def]
                                   exact right_mem_segment ℝ _ _))
    · simp
    · simp
  refine le_antisymm ?_ ?_
  · let p : EuclideanSpace ℝ (Fin 3) :=
      (1 / 2 : ℝ) • (e₁ + ε • e₀) + (1 / 2 : ℝ) • (-e₁ + ε • e₀)
    let q : EuclideanSpace ℝ (Fin 3) :=
      (1 / 2 : ℝ) • (e₂ - ε • e₀) + (1 / 2 : ℝ) • (-e₂ - ε • e₀)
    have hpF : p ∈ F := by
      rw [show F = distortedL1Edge ε from rfl, distortedL1Edge_def]
      exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hv4_vc : e₂ - ε • e₀ ∈ vertexComp P' F := subset_vertexComp ⟨by
      rw [extremePoints_reducedDistortedL1Ball hε₀.le hε₁]; simp [e₀, e₂],
      fun hF ↦ by have h0 := hF_coord0 _ hF; simp [e₀, e₂] at h0; linarith⟩
    have hv5_vc : -e₂ - ε • e₀ ∈ vertexComp P' F := subset_vertexComp ⟨by
      rw [extremePoints_reducedDistortedL1Ball hε₀.le hε₁]; simp [e₀, e₂],
      fun hF ↦ by have h0 := hF_coord0 _ hF; simp [e₀, e₂] at h0; linarith⟩
    have hqVC : q ∈ vertexComp P' F :=
      (convex_vertexComp P' F) hv4_vc hv5_vc (by norm_num) (by norm_num) (by norm_num)
    have hpq_eq : p - q = (2 * ε) • e₀ := by ext i; dsimp [p, q, e₀, e₁, e₂]; simp; ring
    have hnorm : ‖p - q‖ = 2 * ε := by
      rw [hpq_eq, norm_smul, Real.norm_of_nonneg (by positivity), norm_single_one_fin3, mul_one]
    exact hnorm ▸ setDist_le_norm_sub hpF hqVC
  · refine (le_setDist_iff (mem_nonemptyFaces_iff.mp hF_mem).2
      (vertexComp_nonempty (isPolytope_reducedDistortedL1Ball ε)
        (mem_nonemptyFaces_iff.mp hF_mem).1 hF_ss)).mpr fun x hx y hy ↦ ?_
    have hy0 : y 0 ≤ -ε := hVC_sub hy
    have hdiff0 : 2 * ε ≤ (x - y) 0 := by rw [PiLp.sub_apply, hF_coord0 x hx]; linarith
    exact hdiff0.trans ((le_abs_self _).trans (PiLp.norm_apply_le (x - y) 0))

/-- For `0 < ε < 1`, the facial distance of `reducedDistortedL1Ball ε` is at most `2 * ε`. -/
theorem facialDist_reducedDistortedL1Ball_le {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    facialDist (reducedDistortedL1Ball ε) ≤ 2 * ε := by
  rw [← setDist_distortedL1Edge_vertexComp hε₀ hε₁]
  exact facialDist_le_setDist (distortedL1Edge_mem_nonemptyFaces hε₀ hε₁)
    (distortedL1Edge_ssubset_reducedDistortedL1Ball hε₀ hε₁)

private lemma both_mem_face_of_open_combo {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {C G : Set E} (hF : Convex.IsFace C G) {a b : E} {t : ℝ}
    (ha : a ∈ C) (hb : b ∈ C) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hmem : (1 - t) • a + t • b ∈ G) :
    a ∈ G ∧ b ∈ G := by
  have ht' : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hmem' : (1 - (1 - t)) • b + (1 - t) • a ∈ G := by convert hmem using 1; module
  exact ⟨hF.mem_left_of_open_combo ha hb ht hmem, hF.mem_left_of_open_combo hb ha ht' hmem'⟩

private lemma proper_face_distortedL1Ball_antipode_free {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    {G : Set (EuclideanSpace ℝ (Fin 3))}
    (hG : G ∈ nonemptyFaces (distortedL1Ball ε)) (hGC : G ⊂ distortedL1Ball ε) :
    ¬ (distortedVertex ε 0 ∈ G ∧ distortedVertex ε 1 ∈ G) ∧
      ¬ (distortedVertex ε 2 ∈ G ∧ distortedVertex ε 3 ∈ G) ∧
      ¬ (distortedVertex ε 4 ∈ G ∧ distortedVertex ε 5 ∈ G) := by
  have hGface : Convex.IsFace (distortedL1Ball ε) G := (mem_nonemptyFaces_iff.mp hG).1
  have hGconv : Convex ℝ G := hGface.convex (isPolytope_distortedL1Ball ε).convex
  have hvC := mem_distortedL1Ball_vertex ε
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hnot01 : ¬ (distortedVertex ε 0 ∈ G ∧ distortedVertex ε 1 ∈ G) := by
    rintro ⟨h0, h1⟩
    have h23 : (1 - (1 / 2 : ℝ)) • distortedVertex ε 2 + (1 / 2 : ℝ) • distortedVertex ε 3 ∈ G := by
      have heq : (1 - (1 / 2 : ℝ)) • distortedVertex ε 2 + (1 / 2 : ℝ) • distortedVertex ε 3 =
          ((1 + ε) / 2) • distortedVertex ε 0 + ((1 - ε) / 2) • distortedVertex ε 1 := by
        ext i; fin_cases i <;> simp [distortedVertex] <;> ring
      rw [heq]; exact hGconv h0 h1 (by linarith) (by linarith) (by ring)
    obtain ⟨hv2G, hv3G⟩ := both_mem_face_of_open_combo hGface (hvC 2) (hvC 3) hhalf h23
    have h45 : (1 - (1 / 2 : ℝ)) • distortedVertex ε 4 + (1 / 2 : ℝ) • distortedVertex ε 5 ∈ G := by
      have heq : (1 - (1 / 2 : ℝ)) • distortedVertex ε 4 + (1 / 2 : ℝ) • distortedVertex ε 5 =
          ((1 - ε) / 2) • distortedVertex ε 0 + ((1 + ε) / 2) • distortedVertex ε 1 := by
        ext i; fin_cases i <;> simp [distortedVertex] <;> ring
      rw [heq]; exact hGconv h0 h1 (by linarith) (by linarith) (by ring)
    obtain ⟨hv4G, hv5G⟩ := both_mem_face_of_open_combo hGface (hvC 4) (hvC 5) hhalf h45
    have hall : Set.range (distortedVertex ε) ⊆ G := by
      rintro _ ⟨k, rfl⟩; fin_cases k <;> assumption
    exact hGC.not_subset (distortedL1Ball_eq_convexHull_range ε ▸ convexHull_min hall hGconv)
  refine ⟨hnot01, ?_, ?_⟩
  · rintro ⟨h2, h3⟩
    let t : ℝ := (1 - ε) / 2
    have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    have h01 : (1 - t) • distortedVertex ε 0 + t • distortedVertex ε 1 ∈ G := by
      have heq : (1 - t) • distortedVertex ε 0 + t • distortedVertex ε 1 =
          (1 / 2 : ℝ) • distortedVertex ε 2 + (1 / 2 : ℝ) • distortedVertex ε 3 := by
        ext i; fin_cases i <;> simp [t, distortedVertex]; ring
      rw [heq]; exact hGconv h2 h3 (by norm_num) (by norm_num) (by norm_num)
    exact hnot01 (both_mem_face_of_open_combo hGface (hvC 0) (hvC 1) ht h01)
  · rintro ⟨h4, h5⟩
    let t : ℝ := (1 + ε) / 2
    have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    have h01 : (1 - t) • distortedVertex ε 0 + t • distortedVertex ε 1 ∈ G := by
      have heq : (1 - t) • distortedVertex ε 0 + t • distortedVertex ε 1 =
          (1 / 2 : ℝ) • distortedVertex ε 4 + (1 / 2 : ℝ) • distortedVertex ε 5 := by
        ext i; fin_cases i <;> simp [t, distortedVertex]; ring
      rw [heq]; exact hGconv h4 h5 (by norm_num) (by norm_num) (by norm_num)
    exact hnot01 (both_mem_face_of_open_combo hGface (hvC 0) (hvC 1) ht h01)

private lemma antipode_free_face_distortedL1Ball_zero (I : Finset (Fin 6)) (hIne : I.Nonempty)
    (h01 : ¬ ((0 : Fin 6) ∈ I ∧ (1 : Fin 6) ∈ I))
    (h23 : ¬ ((2 : Fin 6) ∈ I ∧ (3 : Fin 6) ∈ I))
    (h45 : ¬ ((4 : Fin 6) ∈ I ∧ (5 : Fin 6) ∈ I)) :
    let G₀ := convexHull ℝ (distortedVertex 0 '' (I : Set (Fin 6)))
    G₀ ∈ nonemptyFaces (distortedL1Ball 0) ∧ G₀ ⊂ distortedL1Ball 0 ∧
      vertexComp (distortedL1Ball 0) G₀ =
        convexHull ℝ (distortedVertex 0 '' (↑Iᶜ : Set (Fin 6))) := by
  intro G₀
  let D := distortedL1Ball 0
  let u₀ : ℝ := if (0 : Fin 6) ∈ I then 1 else if (1 : Fin 6) ∈ I then -1 else 0
  let u₁ : ℝ := if (2 : Fin 6) ∈ I then 1 else if (3 : Fin 6) ∈ I then -1 else 0
  let u₂ : ℝ := if (4 : Fin 6) ∈ I then 1 else if (5 : Fin 6) ∈ I then -1 else 0
  let u : EuclideanSpace ℝ (Fin 3) :=
    u₀ • EuclideanSpace.single 0 1 + u₁ • EuclideanSpace.single 1 1 +
      u₂ • EuclideanSpace.single 2 1
  have hinner_single (i : Fin 3) : ⟪EuclideanSpace.single i (1 : ℝ), u⟫ = u i := by
    rw [real_inner_comm, inner_single_fin3]
  have hu0 : u 0 = u₀ := by simp [u]
  have hu1 : u 1 = u₁ := by simp [u]
  have hu2 : u 2 = u₂ := by simp [u]
  have hinner_one (k : Fin 6) (hk : k ∈ I) : ⟪distortedVertex 0 k, u⟫ = 1 := by
    fin_cases k <;> dsimp only [distortedVertex] at hk ⊢
    · change (0 : Fin 6) ∈ I at hk; rw [hinner_single, hu0]; dsimp only [u₀]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    · change (1 : Fin 6) ∈ I at hk
      have hnot0 : (0 : Fin 6) ∉ I := fun h0 ↦ h01 ⟨h0, hk⟩
      rw [inner_neg_left, hinner_single, hu0]; dsimp only [u₀]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot0,
        ite_eq_left_iff.mpr fun h ↦ absurd hk h]; norm_num
    · change (2 : Fin 6) ∈ I at hk
      rw [zero_smul, add_zero, hinner_single, hu1]; dsimp only [u₁]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    · change (3 : Fin 6) ∈ I at hk
      have hnot2 : (2 : Fin 6) ∉ I := fun h2 ↦ h23 ⟨h2, hk⟩
      rw [zero_smul, add_zero, inner_neg_left, hinner_single, hu1]; dsimp only [u₁]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot2,
        ite_eq_left_iff.mpr fun h ↦ absurd hk h]; norm_num
    · change (4 : Fin 6) ∈ I at hk
      rw [zero_smul, sub_zero, hinner_single, hu2]; dsimp only [u₂]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    · change (5 : Fin 6) ∈ I at hk
      have hnot4 : (4 : Fin 6) ∉ I := fun h4 ↦ h45 ⟨h4, hk⟩
      rw [zero_smul, sub_zero, inner_neg_left, hinner_single, hu2]; dsimp only [u₂]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot4,
        ite_eq_left_iff.mpr fun h ↦ absurd hk h]; norm_num
  have hinner_le_zero (k : Fin 6) (hk : k ∉ I) : ⟪distortedVertex 0 k, u⟫ ≤ 0 := by
    fin_cases k <;> dsimp only [distortedVertex] at hk ⊢
    · change (0 : Fin 6) ∉ I at hk; rw [hinner_single, hu0]; dsimp only [u₀]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]; split_ifs <;> norm_num
    · change (1 : Fin 6) ∉ I at hk; rw [inner_neg_left, hinner_single, hu0]; dsimp only [u₀]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      split_ifs <;> norm_num
    · change (2 : Fin 6) ∉ I at hk
      rw [zero_smul, add_zero, hinner_single, hu1]; dsimp only [u₁]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]; split_ifs <;> norm_num
    · change (3 : Fin 6) ∉ I at hk
      rw [zero_smul, add_zero, inner_neg_left, hinner_single, hu1]; dsimp only [u₁]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      split_ifs <;> norm_num
    · change (4 : Fin 6) ∉ I at hk
      rw [zero_smul, sub_zero, hinner_single, hu2]; dsimp only [u₂]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]; split_ifs <;> norm_num
    · change (5 : Fin 6) ∉ I at hk
      rw [zero_smul, sub_zero, inner_neg_left, hinner_single, hu2]; dsimp only [u₂]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      split_ifs <;> norm_num
  have hle_one_D : ∀ y ∈ D, ⟪y, u⟫ ≤ 1 := by
    rw [show D = distortedL1Ball 0 from rfl, distortedL1Ball_eq_convexHull_range]
    have hconv : Convex ℝ {y : EuclideanSpace ℝ (Fin 3) | ⟪y, u⟫ ≤ 1} := by
      convert (convex_Iic (1 : ℝ)).linear_preimage (innerSL ℝ u).toLinearMap using 1
      ext z; simp [real_inner_comm]
    refine convexHull_min ?_ hconv
    rintro _ ⟨k, rfl⟩
    exact if hk : k ∈ I then (hinner_one k hk).le else (hinner_le_zero k hk).trans (by norm_num)
  have hv₀D := mem_distortedL1Ball_vertex 0
  obtain ⟨k₁, hk₁I⟩ := hIne
  have hG₀_eq_supp : G₀ = Convex.supportFaceSet D u := by
    have hSeq := Convex.IsFace.eq_convexHull_extremePoints
      (isPolytope_distortedL1Ball 0) (Convex.isFace_supportFaceSet D u)
    have hinter : D.extremePoints ℝ ∩ Convex.supportFaceSet D u =
        distortedVertex 0 '' (I : Set (Fin 6)) := by
      rw [extremePoints_distortedL1Ball_eq_range le_rfl zero_lt_one]
      ext z; simp only [Set.mem_inter_iff, Set.mem_range, Convex.mem_supportFaceSet_iff,
        Set.mem_image, Finset.mem_coe]
      refine ⟨fun ⟨⟨k, hkz⟩, _, hmax⟩ ↦ ⟨k, by_contra fun hk ↦ ?_, hkz⟩,
        fun ⟨k, hkI, hkz⟩ ↦ ⟨⟨k, hkz⟩, hkz ▸ hv₀D k, fun y hy ↦ ?_⟩⟩
      · subst hkz; linarith [hinner_le_zero k hk, hinner_one k₁ hk₁I ▸ hmax _ (hv₀D k₁)]
      · subst hkz; exact (hinner_one k hkI).symm ▸ hle_one_D y hy
    rw [hinter] at hSeq; exact hSeq.symm
  have hG₀_face : Convex.IsFace D G₀ := hG₀_eq_supp ▸ Convex.isFace_supportFaceSet D u
  have hG₀_ne : G₀.Nonempty := ⟨distortedVertex 0 k₁, subset_convexHull ℝ _ ⟨k₁, hk₁I, rfl⟩⟩
  have hpt_iff (k : Fin 6) : distortedVertex 0 k ∈ G₀ ↔ k ∈ I := by
    rw [hG₀_eq_supp, Convex.mem_supportFaceSet_iff]
    refine ⟨fun ⟨_, hmax⟩ ↦ by_contra fun hk ↦ ?_, fun hkI ↦
      ⟨hv₀D k, fun y hy ↦ (hinner_one k hkI).symm ▸ hle_one_D y hy⟩⟩
    linarith [hinner_le_zero k hk, hinner_one k₁ hk₁I ▸ hmax _ (hv₀D k₁)]
  obtain ⟨k₀, hk₀_notI⟩ : ∃ k₀ : Fin 6, k₀ ∉ I :=
    if h0 : (0 : Fin 6) ∈ I then ⟨1, fun h1 ↦ h01 ⟨h0, h1⟩⟩ else ⟨0, h0⟩
  have hG₀_ss : G₀ ⊂ D := ssubset_iff_subset_not_subset.mpr
    ⟨hG₀_face.subset, fun hsub ↦ hk₀_notI ((hpt_iff k₀).mp (hsub (hv₀D k₀)))⟩
  have hvc : vertexComp D G₀ = convexHull ℝ (distortedVertex 0 '' (↑Iᶜ : Set (Fin 6))) := by
    rw [vertexComp_def, extremePoints_distortedL1Ball_eq_range le_rfl zero_lt_one]
    congr 1; ext z
    simp only [Set.mem_sdiff, Set.mem_range, Set.mem_image, Finset.mem_coe, Finset.mem_compl]
    exact ⟨fun ⟨⟨k, hkz⟩, hnotG⟩ ↦ ⟨k, fun hkI ↦ hnotG (hkz ▸ (hpt_iff k).mpr hkI), hkz⟩,
      fun ⟨k, hnotI, hkz⟩ ↦ ⟨⟨k, hkz⟩, fun hkG ↦ hnotI ((hpt_iff k).mp (hkz.symm ▸ hkG))⟩⟩
  exact ⟨mem_nonemptyFaces_iff.mpr ⟨hG₀_face, hG₀_ne⟩, hG₀_ss, hvc⟩

private lemma norm_distortedVertex_sub_zero_le {ε : ℝ} (hε₀ : 0 ≤ ε) (k : Fin 6) :
    ‖distortedVertex ε k - distortedVertex 0 k‖ ≤ ε := by
  fin_cases k <;> dsimp only [distortedVertex]
  · simp [hε₀]
  · simp [hε₀]
  · rw [zero_smul, add_zero, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε₀,
      norm_single_one_fin3, mul_one]
  · rw [zero_smul, add_zero, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε₀,
      norm_single_one_fin3, mul_one]
  · have h : EuclideanSpace.single (2 : Fin 3) (1 : ℝ) - ε • EuclideanSpace.single 0 1 -
        (EuclideanSpace.single 2 1 - (0 : ℝ) • EuclideanSpace.single 0 1) =
        -(ε • EuclideanSpace.single 0 1) := by rw [zero_smul, sub_zero]; abel
    rw [h, norm_neg, norm_smul, Real.norm_of_nonneg hε₀, norm_single_one_fin3, mul_one]
  · have h : -EuclideanSpace.single (2 : Fin 3) (1 : ℝ) - ε • EuclideanSpace.single 0 1 -
        (-EuclideanSpace.single 2 1 - (0 : ℝ) • EuclideanSpace.single 0 1) =
        -(ε • EuclideanSpace.single 0 1) := by rw [zero_smul, sub_zero]; abel
    rw [h, norm_neg, norm_smul, Real.norm_of_nonneg hε₀, norm_single_one_fin3, mul_one]

private lemma norm_sum_smul_distortedVertex_sub_le {ε : ℝ} (hε₀ : 0 ≤ ε) (T : Finset (Fin 6))
    {w : Fin 6 → ℝ} (hw_nn : ∀ i ∈ T, 0 ≤ w i) (hw_sum : ∑ i ∈ T, w i = 1) :
    ‖(∑ i ∈ T, w i • distortedVertex ε i) - ∑ i ∈ T, w i • distortedVertex 0 i‖ ≤ ε := by
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ i ∈ T, (w i • distortedVertex ε i - w i • distortedVertex 0 i)‖
      ≤ ∑ i ∈ T, ‖w i • (distortedVertex ε i - distortedVertex 0 i)‖ := by
        simpa [smul_sub] using
          norm_sum_le T (fun i ↦ w i • distortedVertex ε i - w i • distortedVertex 0 i)
    _ = ∑ i ∈ T, w i * ‖distortedVertex ε i - distortedVertex 0 i‖ :=
        Finset.sum_congr rfl fun i hi ↦ by rw [norm_smul, Real.norm_of_nonneg (hw_nn i hi)]
    _ ≤ ∑ i ∈ T, w i * ε := Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_left (norm_distortedVertex_sub_zero_le hε₀ i) (hw_nn i hi)
    _ = ε := by rw [← Finset.sum_mul, hw_sum, one_mul]

/-- Perturbation lower bound on the facial distance of `distortedL1Ball ε`: for every
`0 ≤ ε < 1`, `1 / Real.sqrt 2 - 2 * ε ≤ facialDist (distortedL1Ball ε)`. -/
theorem le_facialDist_distortedL1Ball {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    1 / Real.sqrt 2 - 2 * ε ≤ facialDist (distortedL1Ball ε) := by
  let C := distortedL1Ball ε
  have hCpoly := isPolytope_distortedL1Ball ε
  have hinj := distortedVertex_injective (by linarith : -1 < ε) hε₁
  have hCnt : C.Nontrivial := ⟨distortedVertex ε 0, mem_distortedL1Ball_vertex ε 0,
    distortedVertex ε 1, mem_distortedL1Ball_vertex ε 1,
    fun h ↦ absurd (hinj h) (by decide)⟩
  refine (le_facialDist_iff hCpoly hCnt).mpr fun G hG hGC ↦ ?_
  classical
  let I : Finset (Fin 6) := Finset.univ.filter (fun k : Fin 6 ↦ distortedVertex ε k ∈ G)
  have hGface : Convex.IsFace C G := (mem_nonemptyFaces_iff.mp hG).1
  have hG_hull : G = convexHull ℝ (distortedVertex ε '' (I : Set (Fin 6))) := by
    rw [Convex.IsFace.eq_convexHull_extremePoints hCpoly hGface,
      extremePoints_distortedL1Ball_eq_range hε₀ hε₁]
    congr 1; ext z
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_image, Finset.mem_coe, I,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨k, hkz⟩, hkG⟩ ↦ ⟨k, hkz ▸ hkG, hkz⟩,
      fun ⟨k, hkG, hkz⟩ ↦ ⟨⟨k, hkz⟩, hkz ▸ hkG⟩⟩
  have hVC_hull : vertexComp C G = convexHull ℝ (distortedVertex ε '' (↑Iᶜ : Set (Fin 6))) := by
    rw [vertexComp_def, extremePoints_distortedL1Ball_eq_range hε₀ hε₁]
    congr 1; ext z
    simp only [Set.mem_sdiff, Set.mem_range, Set.mem_image, Finset.mem_coe, Finset.mem_compl, I,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨k, hkz⟩, hnotG⟩ ↦ ⟨k, fun hkG ↦ hnotG (hkz ▸ hkG), hkz⟩,
      fun ⟨k, hnotG, hkz⟩ ↦ ⟨⟨k, hkz⟩, fun hzG ↦ hnotG (hkz.symm ▸ hzG)⟩⟩
  have hIne : I.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.coe_empty, Set.image_empty,
      convexHull_empty] at hG_hull
    exact (mem_nonemptyFaces_iff.mp hG).2.ne_empty hG_hull
  obtain ⟨h01, h23, h45⟩ := proper_face_distortedL1Ball_antipode_free hε₀ hε₁ hG hGC
  obtain ⟨hG₀_mem, hG₀_ss, hVC₀⟩ := antipode_free_face_distortedL1Ball_zero I hIne
    (by simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; exact h01)
    (by simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; exact h23)
    (by simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; exact h45)
  let G₀ := convexHull ℝ (distortedVertex 0 '' (I : Set (Fin 6)))
  have hG₀_dist : 1 / Real.sqrt 2 ≤ setDist G₀ (vertexComp (distortedL1Ball 0) G₀) :=
    facialDist_distortedL1Ball_zero ▸ facialDist_le_setDist hG₀_mem hG₀_ss
  refine (le_setDist_iff (mem_nonemptyFaces_iff.mp hG).2
    (vertexComp_nonempty hCpoly hGface hGC)).mpr fun p hp q hq ↦ ?_
  rw [hG_hull] at hp; rw [hVC_hull] at hq
  obtain ⟨α, hα_nn, hα_sum, rfl⟩ := exists_weights_of_mem_convexHull_image I (distortedVertex ε) hp
  obtain ⟨β, hβ_nn, hβ_sum, rfl⟩ :=
    exists_weights_of_mem_convexHull_image Iᶜ (distortedVertex ε) hq
  let p₀ := ∑ i ∈ I, α i • distortedVertex 0 i
  let q₀ := ∑ j ∈ Iᶜ, β j • distortedVertex 0 j
  have hp₀G₀ : p₀ ∈ G₀ :=
    (convex_convexHull ℝ _).sum_mem hα_nn hα_sum fun i hi ↦ subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  have hq₀VC₀ : q₀ ∈ vertexComp (distortedL1Ball 0) G₀ := hVC₀ ▸
    (convex_convexHull ℝ _).sum_mem hβ_nn hβ_sum fun j hj ↦ subset_convexHull ℝ _ ⟨j, hj, rfl⟩
  have hp_diff := norm_sum_smul_distortedVertex_sub_le hε₀ I hα_nn hα_sum
  have hq_diff := norm_sum_smul_distortedVertex_sub_le hε₀ Iᶜ hβ_nn hβ_sum
  have hp₀q₀ : 1 / Real.sqrt 2 ≤ ‖p₀ - q₀‖ := hG₀_dist.trans (setDist_le_norm_sub hp₀G₀ hq₀VC₀)
  let pe := ∑ i ∈ I, α i • distortedVertex ε i
  let qe := ∑ j ∈ Iᶜ, β j • distortedVertex ε j
  rw [show p₀ - q₀ = ((pe - qe) - (pe - p₀)) + (qe - q₀) by abel] at hp₀q₀
  change 1 / Real.sqrt 2 - 2 * ε ≤ ‖pe - qe‖
  linarith [norm_add_le ((pe - qe) - (pe - p₀)) (qe - q₀), norm_sub_le (pe - qe) (pe - p₀)]

/-- For every `ε : ℝ`, `2 ≤ Metric.diam (reducedDistortedL1Ball ε)`. -/
theorem two_le_diam_reducedDistortedL1Ball (ε : ℝ) :
    2 ≤ Metric.diam (reducedDistortedL1Ball ε) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  have hv2 := mem_reducedDistortedL1Ball_vertex ε (k := 2) (by decide)
  have hv3 := mem_reducedDistortedL1Ball_vertex ε (k := 3) (by decide)
  have hdist : dist (e₁ + ε • e₀) (-e₁ + ε • e₀) = 2 := by
    rw [dist_eq_norm, show (e₁ + ε • e₀) - (-e₁ + ε • e₀) = (2 : ℝ) • e₁ from by ext i; simp; ring,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), norm_single_one_fin3, mul_one]
  exact hdist ▸ Metric.dist_le_diam_of_mem
    (isPolytope_reducedDistortedL1Ball ε).isCompact.isBounded hv2 hv3

/-- For every `ε : ℝ`, `Metric.diam (distortedL1Ball ε) ≤ 2 * Real.sqrt (1 + ε ^ 2)`. -/
theorem diam_distortedL1Ball_le (ε : ℝ) :
    Metric.diam (distortedL1Ball ε) ≤ 2 * Real.sqrt (1 + ε ^ 2) := by
  let r : ℝ := Real.sqrt (1 + ε ^ 2)
  have hball : distortedL1Ball ε ⊆ Metric.closedBall 0 r := by
    rw [distortedL1Ball_eq_convexHull_range]
    refine convexHull_min ?_ (convex_closedBall 0 r)
    rintro _ ⟨k, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
    refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (by positivity : 0 ≤ 1 + ε ^ 2)]
    fin_cases k <;> simp [distortedVertex, Fin.sum_univ_three] <;> nlinarith [sq_nonneg ε]
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
  have hx_le : ‖x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hball hx
  have hy_le : ‖y‖ ≤ r := by simpa [Metric.mem_closedBall, dist_zero_right] using hball hy
  rw [dist_eq_norm]; linarith [norm_sub_le x y]

/-- The vertex-insertion monotonicity property conjectured by Lacoste-Julien and Jaggi: inserting a
new point `v` into a nontrivial convex polytope `P' ⊆ EuclideanSpace ℝ (Fin d)` cannot increase
`facialDist` whenever all extreme points of `P'` remain extreme points of
`convexHull ℝ (insert v P')`. -/
@[expose] def LacosteJulienJaggiVertexMonotonicity : Prop :=
  ∀ (d : ℕ) (P' : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)),
    Convex.IsPolytope P' → P'.Nontrivial →
      P'.extremePoints ℝ ⊆ (convexHull ℝ (insert v P')).extremePoints ℝ →
        facialDist (convexHull ℝ (insert v P')) ≤ facialDist P'

/-- Definitional unfolding of `LacosteJulienJaggiVertexMonotonicity`. -/
theorem lacosteJulienJaggiVertexMonotonicity_def :
    LacosteJulienJaggiVertexMonotonicity =
      ∀ (d : ℕ) (P' : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)),
        Convex.IsPolytope P' → P'.Nontrivial →
          P'.extremePoints ℝ ⊆ (convexHull ℝ (insert v P')).extremePoints ℝ →
            facialDist (convexHull ℝ (insert v P')) ≤ facialDist P' := rfl

@[simp, grind =]
theorem lacosteJulienJaggiVertexMonotonicity_iff :
    LacosteJulienJaggiVertexMonotonicity ↔
      ∀ (d : ℕ) (P' : Set (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)),
        Convex.IsPolytope P' → P'.Nontrivial →
          P'.extremePoints ℝ ⊆ (convexHull ℝ (insert v P')).extremePoints ℝ →
            facialDist (convexHull ℝ (insert v P')) ≤ facialDist P' := Iff.rfl

/-- Strict jump in both `facialDist` and `facialDist / Metric.diam` across the vertex insertion
`reducedDistortedL1Ball ε ↦ distortedL1Ball ε` for every `0 < ε < 1 / 8`. -/
theorem facialDist_and_ratio_lt_distortedL1Ball {ε : ℝ} (hε₀ : 0 < ε) (hε₈ : ε < 1 / 8) :
    facialDist (reducedDistortedL1Ball ε) < facialDist (distortedL1Ball ε) ∧
      facialDist (reducedDistortedL1Ball ε) / Metric.diam (reducedDistortedL1Ball ε) <
        facialDist (distortedL1Ball ε) / Metric.diam (distortedL1Ball ε) := by
  have hε₁ : ε < 1 := by linarith
  have hup := facialDist_reducedDistortedL1Ball_le hε₀ hε₁
  have hlow := le_facialDist_distortedL1Ball hε₀.le hε₁
  have hsqrt2_lt : Real.sqrt 2 < 10 / 7 := (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp <| by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hinv_sqrt2 : 7 / 10 < 1 / Real.sqrt 2 := by
    rw [div_lt_div_iff₀ (by norm_num) (Real.sqrt_pos.mpr (by norm_num))]; linarith
  have hfd_low : 9 / 20 < facialDist (distortedL1Ball ε) := by linarith
  refine ⟨by linarith, ?_⟩
  have hdiam_red := two_le_diam_reducedDistortedL1Ball ε
  have hdiam_red_pos : 0 < Metric.diam (reducedDistortedL1Ball ε) := by linarith
  have hdiam_dist_pos : 0 < Metric.diam (distortedL1Ball ε) :=
    hdiam_red_pos.trans_le (Metric.diam_mono (reducedDistortedL1Ball_subset_distortedL1Ball ε)
      (isPolytope_distortedL1Ball ε).isCompact.isBounded)
  have hsqrt_lt : Real.sqrt (1 + ε ^ 2) < 3 / 2 :=
    (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp <| by
      rw [Real.sq_sqrt (by positivity : 0 ≤ 1 + ε ^ 2)]; nlinarith
  have hdiam_dist_lt : Metric.diam (distortedL1Ball ε) < 3 := by
    linarith [diam_distortedL1Ball_le ε]
  have hrat_red : facialDist (reducedDistortedL1Ball ε) /
      Metric.diam (reducedDistortedL1Ball ε) < 1 / 8 := by
    rw [div_lt_iff₀ hdiam_red_pos]; nlinarith [facialDist_nonneg (reducedDistortedL1Ball ε)]
  have hrat_dist : 3 / 20 <
      facialDist (distortedL1Ball ε) / Metric.diam (distortedL1Ball ε) := by
    rw [lt_div_iff₀ hdiam_dist_pos]; nlinarith
  linarith

/-- Formal refutation of `LacosteJulienJaggiVertexMonotonicity`: inserting `e₀` into
`reducedDistortedL1Ball (1 / 16)` preserves all 5 existing extreme points while strictly increasing
`facialDist`. -/
theorem not_lacosteJulienJaggiVertexMonotonicity : ¬ LacosteJulienJaggiVertexMonotonicity := by
  intro hmono
  let ε : ℝ := 1 / 16
  let P' := reducedDistortedL1Ball ε
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hinj := distortedVertex_injective (ε := ε) (by norm_num) (by norm_num)
  have hP'nt : P'.Nontrivial :=
    ⟨distortedVertex ε 1, mem_reducedDistortedL1Ball_vertex ε (k := 1) (by decide),
     distortedVertex ε 2, mem_reducedDistortedL1Ball_vertex ε (k := 2) (by decide),
     fun h ↦ absurd (hinj h) (by decide)⟩
  have hext_sub : P'.extremePoints ℝ ⊆ (convexHull ℝ (insert v P')).extremePoints ℝ := by
    rw [← distortedL1Ball_eq_convexHull_insert ε]
    exact extremePoints_reducedDistortedL1Ball_subset (by norm_num) (by norm_num)
  have hle := hmono 3 P' v (isPolytope_reducedDistortedL1Ball ε) hP'nt hext_sub
  rw [← distortedL1Ball_eq_convexHull_insert ε] at hle
  linarith [(facialDist_and_ratio_lt_distortedL1Ball (ε := ε) (by norm_num) (by norm_num)).1]

end DistortedL1Ball

end Papers.arxiv_2608_28971
