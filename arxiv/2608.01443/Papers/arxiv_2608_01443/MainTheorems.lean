module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Shulga, "Nine-distance theorem and
   growth of best-approximation denominators", arXiv:2608.01443,
   https://arxiv.org/abs/2608.01443. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01443.Defs
public import Papers.arxiv_2608_01443.SumFreeAndGrowth
public import Papers.arxiv_2608_01443.StrictKissingAndDistances

import PaperLib.Geometry.SpherePacking.DensestLattice
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Algebra.Module.ZLattice.Integral

/-!
# Main Theorems and Optimal Sharpness in Dimensions 1, 2, and 3

Formalization of Sections 1 and 5 (Main Theorems and Sharpness Corollary) of Nikita Shulga,
*Nine-distance theorem and growth of best-approximation denominators* (`arXiv:2608.01443`):

- `numNearestNeighborDists_le_two_pow_add_one` (`thm:main`): dimension-uniform upper bound
  $g_N(\alpha, \mathcal{L}) \le 2^d + 1$ for every $d$-dimensional real inner-product space $V$,
  every full-rank lattice $\mathcal{L} \subset V$, every $\alpha \in V$, and every $N \ge 2$.
- `nine_distance_theorem` (`thm:nine-distance`): the three-dimensional bound
  $g_N(\alpha, \mathcal{L}) \le 9$, resolving the Haynes–Marklof conjecture.
- `stdIntLattice`, `symDist`, `ratErrSq`, `approxErr_ratVec`: standard integer lattice
  $\mathbb{Z}^d \subset \mathbb{R}^d$ and exact rational approximation error formula.
- Sharpness examples for $d = 1$ ($\alpha = 3/11, N = 5$, distances $\{1/11, 2/11, 3/11\}$),
  $d = 2$ ($\alpha = (3, 8)/29, N = 12$, five distances), and $d = 3$ (Dettmann's example
  $\alpha = (27, 97, 514)/1334, N = 58$, nine distances), yielding the unified optimal universal
  bounds `optimal_universal_bounds_dim_one_two_three` (`3, 5, 9`).
- Joint non-vacuity of `cor:growth-rate` (`stdIntLattice_one_sqrt_two_bestDen_isSome`,
  `stdIntLattice_one_sqrt_two_growth_rate`) on $\mathbb{Z} \subset \mathbb{R}$ with
  $\alpha = \sqrt{2}$.

## Main declarations

- `numNearestNeighborDists_le_two_pow_add_one` (`thm:main`, §1/§5)
- `nine_distance_theorem` (`thm:nine-distance`, §1)
- `stdIntLattice`, `minNorm_stdIntLattice`, `symDist`, `ratErrSq`, `ratVec`, `approxErr_ratVec`
- `numNearestNeighborDists_three_elevenths`, `nearestNeighborDist_three_elevenths_image`,
  `exists_numNearestNeighborDists_eq_three_dim_one`
- `numNearestNeighborDists_dim_two_example`, `exists_numNearestNeighborDists_eq_five_dim_two`
- `dettmann_example_numNearestNeighborDists_eq_nine`,
  `exists_numNearestNeighborDists_eq_nine_dim_three`
- `optimal_universal_bounds_dim_one_two_three` (Section 5 Corollary)
- `stdIntLattice_one_sqrt_two_bestDen_isSome`, `stdIntLattice_one_sqrt_two_growth_rate`

## Source correspondence

- `9distancesShulga.tex`:
  - Section 1 (`thm:main`, L439–445; `thm:nine-distance`, L450–456; Dettmann example, L458–466)
  - Section 5 (`thm:main` proof, L1113–1136; Corollary, L1138–1162)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_01443

open Metric Module Set Submodule
open scoped RealInnerProductSpace

section MainBounds

/-- **Main dimension-uniform bound** (`thm:main`, §1 and §5): for every real inner-product space
`V` of dimension `d ≥ 1`, every discrete full-rank lattice `L ⊂ V`, every `α : V`, and every
`N ≥ 2`, the number of distinct nearest-neighbour distances satisfies `g_N(α, L) ≤ 2^d + 1`. -/
theorem numNearestNeighborDists_le_two_pow_add_one {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hd : 1 ≤ Module.finrank ℝ V)
    (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] (α : V) {N : ℕ} (hN : 2 ≤ N) :
    numNearestNeighborDists L α N ≤ 2 ^ Module.finrank ℝ V + 1 := by
  by_cases hdist : distinctCosets L α N
  · have h1 := numNearestNeighborDists_le_one_add_ncard hd L α hN hdist
    have h2 := card_bestDenIdxInInterval_le_of_step L α (N := N) Nat.one_le_two_pow
      (fun n hn1 hdef ↦ bestDen_add_two_pow_ge_add hd L α hn1 hdef)
    omega
  · rw [numNearestNeighborDists_eq_one_of_not_distinctCosets L α hN hdist]
    have hpow : 1 ≤ 2 ^ Module.finrank ℝ V := Nat.one_le_two_pow
    omega

/-- **Nine-distance theorem** (`thm:nine-distance`, §1): in every three-dimensional real
inner-product space `V`, every full-rank lattice `L ⊂ V`, every `α : V`, and every `N ≥ 2`,
at most `9` distinct positive nearest-neighbour distances occur. -/
theorem nine_distance_theorem {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 3) (L : Submodule ℤ V)
    [DiscreteTopology L] [IsZLattice ℝ L] (α : V) {N : ℕ} (hN : 2 ≤ N) :
    numNearestNeighborDists L α N ≤ 9 := by
  have h := numNearestNeighborDists_le_two_pow_add_one (by omega) L α hN
  rw [hdim] at h
  norm_num at h
  exact h

end MainBounds

section StandardIntegerLattice

/-- The standard integer lattice $\mathbb{Z}^d \subset \mathbb{R}^d$, spanned over $\mathbb{Z}$
by the standard orthonormal basis `EuclideanSpace.basisFun (Fin d) ℝ`. -/
noncomputable def stdIntLattice (d : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ))

/-- Unfolding identity for `stdIntLattice`. -/
theorem stdIntLattice_def (d : ℕ) :
    stdIntLattice d = Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ)) := by rfl

/-- Membership characterization for `stdIntLattice d`: a vector lies in `stdIntLattice d` iff
each coordinate is an integer. -/
theorem mem_stdIntLattice_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ stdIntLattice d ↔ ∀ i : Fin d, ∃ k : ℤ, v i = (k : ℝ) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  constructor
  · intro hv
    rw [stdIntLattice_def] at hv
    refine Submodule.span_induction (p := fun x _ ↦ ∀ i : Fin d, ∃ k : ℤ, x i = (k : ℝ))
      ?_ ?_ ?_ ?_ hv
    · rintro x ⟨j, rfl⟩ i
      rw [EuclideanSpace.basisFun_apply, PiLp.single_apply]
      by_cases hij : i = j
      · subst hij
        exact ⟨1, by simp⟩
      · exact ⟨0, by simp [hij]⟩
    · intro i
      exact ⟨0, by simp⟩
    · rintro x y _ _ hx hy i
      obtain ⟨kx, hkx⟩ := hx i
      obtain ⟨ky, hky⟩ := hy i
      exact ⟨kx + ky, by simp [hkx, hky]⟩
    · rintro c x _ hx i
      obtain ⟨kx, hkx⟩ := hx i
      refine ⟨c * kx, ?_⟩
      simp [hkx]
  · intro hv
    choose k hk using hv
    have hv_eq : v = ∑ i : Fin d, (k i) • b i := by
      calc v = ∑ i : Fin d, ⟪b i, v⟫ • b i := (b.sum_repr' v).symm
        _ = ∑ i : Fin d, (k i) • b i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [EuclideanSpace.basisFun_inner, hk i, Int.cast_smul_eq_zsmul]
    rw [hv_eq, stdIntLattice_def]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- `stdIntLattice d` is discrete in `EuclideanSpace ℝ (Fin d)`. -/
instance instDiscreteTopologyStdIntLattice (d : ℕ) : DiscreteTopology (stdIntLattice d) := by
  have hUni := ZLattice.isUnimodular_span_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)
  exact hUni.isIntegral.discreteTopology

/-- `stdIntLattice d` is a full-rank $\mathbb{Z}$-lattice in `EuclideanSpace ℝ (Fin d)`. -/
instance instIsZLatticeStdIntLattice (d : ℕ) : IsZLattice ℝ (stdIntLattice d) := by
  have hUni := ZLattice.isUnimodular_span_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)
  exact ⟨hUni.span_eq_top⟩

/-- In positive dimension `1 ≤ d`, the minimal nonzero norm of `stdIntLattice d` is `1`. -/
@[simp]
theorem minNorm_stdIntLattice {d : ℕ} (hd : 1 ≤ d) :
    ZLattice.minNorm (stdIntLattice d) = 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact ZLattice.minNorm_span_orthonormalBasis (EuclideanSpace.basisFun (Fin d) ℝ)

end StandardIntegerLattice

section RationalApproximation

/-- Symmetric residue distance of `x : ℕ` modulo `D : ℕ`: `min (x % D) (D - x % D)`. -/
def symDist (x D : ℕ) : ℕ := min (x % D) (D - x % D)

/-- Unfolding identity for `symDist`. -/
theorem symDist_def (x D : ℕ) : symDist x D = min (x % D) (D - x % D) := by rfl

/-- Squared numerator of the Euclidean approximation error to `stdIntLattice d` for a rational
vector `a / D` at multiplier `q`. -/
def ratErrSq {d : ℕ} (a : Fin d → ℕ) (D q : ℕ) : ℕ :=
  ∑ i : Fin d, (symDist (q * a i) D) ^ 2

/-- Unfolding identity for `ratErrSq`. -/
theorem ratErrSq_def {d : ℕ} (a : Fin d → ℕ) (D q : ℕ) :
    ratErrSq a D q = ∑ i : Fin d, (symDist (q * a i) D) ^ 2 := by rfl

/-- Rational rotation vector `(a_0 / D, ..., a_{d-1} / D)` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def ratVec {d : ℕ} (a : Fin d → ℕ) (D : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (D : ℝ)⁻¹ • WithLp.toLp 2 (fun i ↦ (a i : ℝ))

/-- Unfolding identity for `ratVec`. -/
theorem ratVec_def {d : ℕ} (a : Fin d → ℕ) (D : ℕ) :
    ratVec a D = (D : ℝ)⁻¹ • WithLp.toLp 2 (fun i ↦ (a i : ℝ)) := by rfl

/-- Coordinate evaluation of `ratVec`. -/
@[simp]
theorem ratVec_apply {d : ℕ} (a : Fin d → ℕ) (D : ℕ) (i : Fin d) :
    ratVec a D i = (a i : ℝ) / (D : ℝ) := by
  simp [ratVec_def, div_eq_inv_mul]

private lemma symDist_le_natAbs_sub_mul (x D : ℕ) (hD : 1 ≤ D) (k : ℤ) :
    symDist x D ≤ ((x : ℤ) - (D : ℤ) * k).natAbs := by
  have hdiv : (x : ℤ) = (D : ℤ) * ((x / D : ℕ) : ℤ) + ((x % D : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod x D).symm
  have hmod : x % D < D := Nat.mod_lt x (by omega)
  rw [symDist_def]
  by_cases hk : k ≤ (x / D : ℕ)
  · have hnonneg : (0 : ℤ) ≤ (D : ℤ) * ((x / D : ℕ) - k) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr hk)
    have hge : ((x % D : ℕ) : ℤ) ≤ (x : ℤ) - (D : ℤ) * k := by
      calc ((x % D : ℕ) : ℤ)
          ≤ (D : ℤ) * ((x / D : ℕ) - k) + ((x % D : ℕ) : ℤ) := le_add_of_nonneg_left hnonneg
        _ = (x : ℤ) - (D : ℤ) * k := by rw [hdiv]; ring
    have hnat : x % D ≤ ((x : ℤ) - (D : ℤ) * k).natAbs := by omega
    exact (min_le_left _ _).trans hnat
  · have hk1 : ((x / D : ℕ) : ℤ) + 1 ≤ k := by omega
    have hnonneg : (0 : ℤ) ≤ (D : ℤ) * (k - ((x / D : ℕ) : ℤ) - 1) :=
      mul_nonneg (by positivity) (by omega)
    have hge : (D : ℤ) - ((x % D : ℕ) : ℤ) ≤ (D : ℤ) * k - (x : ℤ) := by
      calc (D : ℤ) - ((x % D : ℕ) : ℤ)
          ≤ (D : ℤ) * (k - ((x / D : ℕ) : ℤ) - 1) + ((D : ℤ) - ((x % D : ℕ) : ℤ)) :=
              le_add_of_nonneg_left hnonneg
        _ = (D : ℤ) * k - (x : ℤ) := by rw [hdiv]; ring
    have hnat : D - x % D ≤ ((x : ℤ) - (D : ℤ) * k).natAbs := by omega
    exact (min_le_right _ _).trans hnat

private lemma exists_int_natAbs_sub_mul_eq_symDist (x D : ℕ) (hD : 1 ≤ D) :
    ∃ k : ℤ, ((x : ℤ) - (D : ℤ) * k).natAbs = symDist x D := by
  have hdiv : (x : ℤ) = (D : ℤ) * ((x / D : ℕ) : ℤ) + ((x % D : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod x D).symm
  have hmod : x % D < D := Nat.mod_lt x (by omega)
  rw [symDist_def]
  by_cases hle : x % D ≤ D - x % D
  · refine ⟨(x / D : ℕ), ?_⟩
    have heq : (x : ℤ) - (D : ℤ) * ((x / D : ℕ) : ℤ) = ((x % D : ℕ) : ℤ) := by
      rw [hdiv]; ring
    rw [heq, Int.natAbs_natCast, min_eq_left hle]
  · refine ⟨((x / D : ℕ) : ℤ) + 1, ?_⟩
    have heq : (x : ℤ) - (D : ℤ) * (((x / D : ℕ) : ℤ) + 1) =
        -((D - x % D : ℕ) : ℤ) := by
      rw [hdiv, Nat.cast_sub hmod.le]; ring
    rw [heq, Int.natAbs_neg, Int.natAbs_natCast, min_eq_right (le_of_not_ge hle)]

/-- Exact Euclidean approximation error formula for a rational rotation vector `ratVec a D`
relative to `stdIntLattice d` (`1 ≤ D`). -/
theorem approxErr_ratVec {d : ℕ} (a : Fin d → ℕ) {D : ℕ} (hD : 1 ≤ D) (q : ℕ) :
    approxErr (stdIntLattice d) (ratVec a D) q = Real.sqrt (ratErrSq a D q : ℝ) / (D : ℝ) := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hD_ne : (D : ℝ) ≠ 0 := hD_pos.ne'
  have hmem_ex : ∀ i : Fin d,
      ∃ k : ℤ, (((q * a i : ℕ) : ℤ) - (D : ℤ) * k).natAbs = symDist (q * a i) D :=
    fun i ↦ exists_int_natAbs_sub_mul_eq_symDist (q * a i) D hD
  choose k₀ hk₀ using hmem_ex
  let p₀ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (k₀ i : ℝ))
  have hp₀_mem : p₀ ∈ stdIntLattice d := by
    rw [mem_stdIntLattice_iff]
    intro i
    exact ⟨k₀ i, by simp [p₀]⟩
  have hp₀_sq : ‖(q : ℤ) • ratVec a D - p₀‖ ^ 2 = (ratErrSq a D q : ℝ) / (D : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖((q : ℤ) • ratVec a D - p₀) i‖ ^ 2
        = ∑ i : Fin d, (((symDist (q * a i) D : ℝ) ^ 2) / (D : ℝ) ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hdiff : ((q : ℤ) • ratVec a D - p₀) i =
              ((((q * a i : ℕ) : ℤ) - (D : ℤ) * k₀ i : ℤ) : ℝ) / (D : ℝ) := by
            simp [p₀, ratVec_apply]
            field_simp [hD_ne]
          rw [hdiff, Real.norm_eq_abs, sq_abs, div_pow]
          congr 1
          have hsq : (((((q * a i : ℕ) : ℤ) - (D : ℤ) * k₀ i : ℤ) : ℝ) ^ 2) =
              (((((q * a i : ℕ) : ℤ) - (D : ℤ) * k₀ i).natAbs : ℕ) : ℝ) ^ 2 := by
            rw [← sq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          rw [hsq, hk₀ i]
      _ = (ratErrSq a D q : ℝ) / (D : ℝ) ^ 2 := by
          rw [← Finset.sum_div, ratErrSq_def]
          push_cast
          rfl
  have hp₀_norm : ‖(q : ℤ) • ratVec a D - p₀‖ = Real.sqrt (ratErrSq a D q : ℝ) / (D : ℝ) := by
    have hsqrt := congrArg Real.sqrt hp₀_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (Nat.cast_nonneg _),
      Real.sqrt_sq hD_pos.le] at hsqrt
    exact hsqrt
  refine le_antisymm ?_ ?_
  · exact hp₀_norm ▸ approxErr_le (ratVec a D) q hp₀_mem
  · rw [approxErr_def]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨⟨p, hpL⟩, rfl⟩
    have hmem_p := mem_stdIntLattice_iff.mp hpL
    choose k hk using hmem_p
    have hsq_le : (ratErrSq a D q : ℝ) / (D : ℝ) ^ 2 ≤ ‖(q : ℤ) • ratVec a D - p‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ratErrSq_def]
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hdiff : ((q : ℤ) • ratVec a D - p) i =
          ((((q * a i : ℕ) : ℤ) - (D : ℤ) * k i : ℤ) : ℝ) / (D : ℝ) := by
        simp [ratVec_apply, hk i]
        field_simp [hD_ne]
      rw [hdiff, Real.norm_eq_abs, sq_abs, div_pow]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have hnat : symDist (q * a i) D ≤ (((q * a i : ℕ) : ℤ) - (D : ℤ) * k i).natAbs :=
        symDist_le_natAbs_sub_mul (q * a i) D hD (k i)
      have hreal : (symDist (q * a i) D : ℝ) ≤
          (((((q * a i : ℕ) : ℤ) - (D : ℤ) * k i).natAbs : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hreal 2
      have hsq : (((((q * a i : ℕ) : ℤ) - (D : ℤ) * k i).natAbs : ℕ) : ℝ) ^ 2 =
          ((((q * a i : ℕ) : ℤ) - (D : ℤ) * k i : ℤ) : ℝ) ^ 2 := by
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, sq_abs]
      exact hsq ▸ hpow
    have hsqrt_le := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq hD_pos.le,
      Real.sqrt_sq (norm_nonneg _)] at hsqrt_le

private lemma approxErr_ratVec_lt_iff {d : ℕ} (a : Fin d → ℕ) {D : ℕ} (hD : 1 ≤ D)
    (q₁ q₂ : ℕ) :
    approxErr (stdIntLattice d) (ratVec a D) q₁ < approxErr (stdIntLattice d) (ratVec a D) q₂ ↔
      ratErrSq a D q₁ < ratErrSq a D q₂ := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  rw [approxErr_ratVec a hD q₁, approxErr_ratVec a hD q₂, div_lt_div_iff_of_pos_right hD_pos,
    Real.sqrt_lt_sqrt_iff (Nat.cast_nonneg _)]
  exact Nat.cast_lt

private lemma approxErr_ratVec_le_iff {d : ℕ} (a : Fin d → ℕ) {D : ℕ} (hD : 1 ≤ D)
    (q₁ q₂ : ℕ) :
    approxErr (stdIntLattice d) (ratVec a D) q₁ ≤ approxErr (stdIntLattice d) (ratVec a D) q₂ ↔
      ratErrSq a D q₁ ≤ ratErrSq a D q₂ := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  rw [approxErr_ratVec a hD q₁, approxErr_ratVec a hD q₂, div_le_div_iff_of_pos_right hD_pos,
    Real.sqrt_le_sqrt_iff (Nat.cast_nonneg _)]
  exact Nat.cast_le

private lemma approxErr_ratVec_lt_one_iff {d : ℕ} (a : Fin d → ℕ) {D : ℕ} (hD : 1 ≤ D) (q : ℕ) :
    approxErr (stdIntLattice d) (ratVec a D) q < 1 ↔ ratErrSq a D q < D ^ 2 := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  rw [approxErr_ratVec a hD q, div_lt_one hD_pos, Real.sqrt_lt' hD_pos]
  exact_mod_cast Iff.rfl

private theorem numNearestNeighborDists_ratVec_eq_of_recordList {d D N : ℕ} (hd : 1 ≤ d)
    (hD : 1 ≤ D) (hN : 2 ≤ N) (a : Fin d → ℕ) (qs : List ℕ) (hne : qs ≠ [])
    (hhead : qs[0]'(List.length_pos_iff.mpr hne) = 1)
    (hdistinct : ∀ q ∈ Finset.Icc 1 (N - 1), 0 < ratErrSq a D q)
    (hchain : ∀ i : Fin qs.length, ∀ hi : i.1 + 1 < qs.length,
      qs[i.1] < qs[i.1 + 1] ∧
      ratErrSq a D qs[i.1 + 1] < ratErrSq a D qs[i.1] ∧
      ∀ t ∈ Finset.Ioo qs[i.1] qs[i.1 + 1], ratErrSq a D qs[i.1] ≤ ratErrSq a D t)
    (htail : ∀ t ∈ Finset.Ioc (qs.getLast hne) (N - 1),
      ratErrSq a D (qs.getLast hne) ≤ ratErrSq a D t) :
    numNearestNeighborDists (stdIntLattice d) (ratVec a D) N =
      1 + ((Finset.range qs.length).filter
        (fun i ↦ N / 2 < qs[i]! ∧ qs[i]! ≤ N - 1 ∧ ratErrSq a D qs[i]! < D ^ 2)).card := by
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa using hd
  have hdist : distinctCosets (stdIntLattice d) (ratVec a D) N := by
    rw [distinctCosets_iff]
    intro m n hm1 hmN hn1 hnN hne_mn hmem
    let t : ℕ := ((m : ℤ) - (n : ℤ)).natAbs
    have ht1 : 1 ≤ t := Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne_mn))
    have htN : t ≤ N - 1 := by dsimp [t]; omega
    have ht_pos : 0 < ratErrSq a D t := hdistinct t (Finset.mem_Icc.mpr ⟨ht1, htN⟩)
    have ht_mem : (t : ℤ) • ratVec a D ∈ stdIntLattice d := by
      rcases Int.natAbs_eq ((m : ℤ) - (n : ℤ)) with hpos | hneg
      · have heq : (t : ℤ) = (m : ℤ) - (n : ℤ) := hpos.symm
        rwa [heq]
      · have heq : (t : ℤ) = -((m : ℤ) - (n : ℤ)) := by omega
        rw [heq, neg_zsmul]
        exact (stdIntLattice d).neg_mem hmem
    have herr0 : approxErr (stdIntLattice d) (ratVec a D) t = 0 :=
      (approxErr_eq_zero_iff (stdIntLattice d) (ratVec a D) t).mpr ht_mem
    rw [approxErr_ratVec a hD t] at herr0
    have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast (by omega : D ≠ 0)
    have hsqrt0 : Real.sqrt (ratErrSq a D t : ℝ) = 0 :=
      (div_eq_zero_iff.mp herr0).resolve_right hD_ne
    have hzero : (ratErrSq a D t : ℝ) = 0 :=
      (Real.sqrt_eq_zero (Nat.cast_nonneg _)).mp hsqrt0
    have hnat0 : ratErrSq a D t = 0 := by exact_mod_cast hzero
    omega
  have hchain_err : ∀ i (hi : i + 1 < qs.length),
      qs[i] < qs[i + 1] ∧
      approxErr (stdIntLattice d) (ratVec a D) qs[i + 1] <
        approxErr (stdIntLattice d) (ratVec a D) qs[i] ∧
      ∀ t, qs[i] < t → t < qs[i + 1] →
        approxErr (stdIntLattice d) (ratVec a D) qs[i] ≤
          approxErr (stdIntLattice d) (ratVec a D) t := by
    intro i hi
    obtain ⟨hlt, hdec, hmid⟩ := hchain ⟨i, Nat.lt_of_succ_lt hi⟩ hi
    refine ⟨hlt, (approxErr_ratVec_lt_iff a hD _ _).mpr hdec, fun t ht1 ht2 ↦ ?_⟩
    exact (approxErr_ratVec_le_iff a hD _ _).mpr (hmid t (Finset.mem_Ioo.mpr ⟨ht1, ht2⟩))
  have htail_err : ∀ t, qs.getLast hne < t → t ≤ N - 1 →
      approxErr (stdIntLattice d) (ratVec a D) (qs.getLast hne) ≤
        approxErr (stdIntLattice d) (ratVec a D) t := by
    intro t ht1 ht2
    exact (approxErr_ratVec_le_iff a hD _ _).mpr (htail t (Finset.mem_Ioc.mpr ⟨ht1, ht2⟩))
  let J : Finset ℕ := (Finset.range qs.length).filter
    (fun i ↦ N / 2 < qs[i]! ∧ qs[i]! ≤ N - 1 ∧ ratErrSq a D qs[i]! < D ^ 2)
  have hset : bestDenStrictIdxInInterval (stdIntLattice d) (ratVec a D) N =
      (fun i : ℕ ↦ i + 1) '' (J : Set ℕ) := by
    ext j
    simp only [mem_bestDenStrictIdxInInterval_iff, Set.mem_image, Finset.mem_coe, J,
      Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj1, q, hqj, hq_lo, hq_hi, herr⟩
      obtain ⟨_, hjl, hq_eq⟩ := bestDen_mem_of_strictRecordList_le qs hne hhead hchain_err
        htail_err hqj hq_hi
      have hbang : qs[j - 1]! = q := by
        rw [getElem!_pos qs (j - 1) hjl, hq_eq]
      have herr_lt : ratErrSq a D q < D ^ 2 := by
        rw [bestDenErr_def, bestDenVal_eq_of_eq_some hqj, minNorm_stdIntLattice hd] at herr
        exact (approxErr_ratVec_lt_one_iff a hD q).mp herr
      refine ⟨j - 1, ⟨hjl, ?_⟩, by omega⟩
      rw [hbang]
      exact ⟨hq_lo, hq_hi, herr_lt⟩
    · rintro ⟨i, ⟨hi_len, hi_lo, hi_hi, hi_err⟩, rfl⟩
      have hbang : qs[i]! = qs[i] := getElem!_pos qs i hi_len
      rw [hbang] at hi_lo hi_hi hi_err
      have hbest : bestDen (stdIntLattice d) (ratVec a D) (i + 1) = some qs[i] :=
        bestDen_eq_of_strictRecordList qs hne hhead hchain_err i hi_len
      refine ⟨by omega, qs[i], hbest, hi_lo, hi_hi, ?_⟩
      rw [bestDenErr_def, bestDenVal_eq_of_eq_some hbest, minNorm_stdIntLattice hd]
      exact (approxErr_ratVec_lt_one_iff a hD qs[i]).mpr hi_err
  rw [numNearestNeighborDists_eq_one_add_ncard hdim (stdIntLattice d) (ratVec a D) hN hdist,
    hset, Set.ncard_image_of_injective _ Nat.succ_injective, Set.ncard_coe_finset]

end RationalApproximation

section SharpnessExamples

/-- In dimension `1`, for `α = 3 / 11` and `N = 5`, `numNearestNeighborDists` equals `3`. -/
theorem numNearestNeighborDists_three_elevenths :
    numNearestNeighborDists (stdIntLattice 1) (WithLp.toLp 2 ![(3 : ℝ) / 11]) 5 = 3 := by
  have hvec : ratVec ![3] 11 = WithLp.toLp 2 ![(3 : ℝ) / 11] := by
    ext i
    fin_cases i
    simp [ratVec_apply]
  rw [← hvec]
  have h := numNearestNeighborDists_ratVec_eq_of_recordList (d := 1) (D := 11) (N := 5)
    (by omega) (by omega) (by omega) ![3] [1, 3, 4] (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hcard : ((Finset.range ([1, 3, 4] : List ℕ).length).filter
      (fun i ↦ 5 / 2 < ([1, 3, 4] : List ℕ)[i]! ∧ ([1, 3, 4] : List ℕ)[i]! ≤ 5 - 1 ∧
        ratErrSq ![3] 11 ([1, 3, 4] : List ℕ)[i]! < 11 ^ 2)).card = 2 := by
    decide
  rw [h, hcard]

/-- In dimension `1`, for `α = 3 / 11` and `N = 5`, the exact set of nearest-neighbour distances
is `{1 / 11, 2 / 11, 3 / 11}` (Section 5 Corollary proof). -/
theorem nearestNeighborDist_three_elevenths_image :
    (nearestNeighborDist (stdIntLattice 1) (WithLp.toLp 2 ![(3 : ℝ) / 11]) 5) '' Set.Icc 1 5 =
      {(1 : ℝ) / 11, 2 / 11, 3 / 11} := by
  let α : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(3 : ℝ) / 11]
  have hvec : ratVec ![3] 11 = α := by
    ext i
    fin_cases i
    simp [α, ratVec_apply]
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by
    simp
  have hdist : distinctCosets (stdIntLattice 1) α 5 := by
    rw [distinctCosets_iff]
    intro m n hm1 hm5 hn1 hn5 hne_mn hmem
    let t : ℕ := ((m : ℤ) - (n : ℤ)).natAbs
    have ht1 : 1 ≤ t := Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne_mn))
    have ht4 : t ≤ 4 := by dsimp [t]; omega
    have ht_mem : (t : ℤ) • α ∈ stdIntLattice 1 := by
      rcases Int.natAbs_eq ((m : ℤ) - (n : ℤ)) with hpos | hneg
      · have heq : (t : ℤ) = (m : ℤ) - (n : ℤ) := hpos.symm
        rwa [heq]
      · have heq : (t : ℤ) = -((m : ℤ) - (n : ℤ)) := by omega
        rw [heq, neg_zsmul]
        exact (stdIntLattice 1).neg_mem hmem
    have herr0 : approxErr (stdIntLattice 1) α t = 0 :=
      (approxErr_eq_zero_iff (stdIntLattice 1) α t).mpr ht_mem
    rw [← hvec, approxErr_ratVec ![3] (by omega : 1 ≤ 11) t] at herr0
    have hsqrt0 : Real.sqrt (ratErrSq ![3] 11 t : ℝ) = 0 := by
      exact (div_eq_zero_iff.mp herr0).resolve_right (by norm_num)
    have hnat0 : ratErrSq ![3] 11 t = 0 := by
      exact_mod_cast (Real.sqrt_eq_zero (Nat.cast_nonneg _)).mp hsqrt0
    have hpos : ∀ q ∈ Finset.Icc 1 4, 0 < ratErrSq ![3] 11 q := by decide
    have := hpos t (Finset.mem_Icc.mpr ⟨ht1, ht4⟩)
    omega
  have herr_eval : ∀ q : ℕ, approxErr (stdIntLattice 1) α q =
      Real.sqrt (ratErrSq ![3] 11 q : ℝ) / 11 := fun q ↦ by
    rw [← hvec]
    simpa using approxErr_ratVec ![3] (by omega : 1 ≤ 11) q
  have h1 : approxErr (stdIntLattice 1) α 1 = 3 / 11 := by
    rw [herr_eval 1]
    have : ratErrSq ![3] 11 1 = 9 := by decide
    rw [this]
    push_cast
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h2 : approxErr (stdIntLattice 1) α 2 = 5 / 11 := by
    rw [herr_eval 2]
    have : ratErrSq ![3] 11 2 = 25 := by decide
    rw [this]
    push_cast
    rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h3 : approxErr (stdIntLattice 1) α 3 = 2 / 11 := by
    rw [herr_eval 3]
    have : ratErrSq ![3] 11 3 = 4 := by decide
    rw [this]
    push_cast
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h4 : approxErr (stdIntLattice 1) α 4 = 1 / 11 := by
    rw [herr_eval 4]
    have : ratErrSq ![3] 11 4 = 1 := by decide
    rw [this]
    norm_num
  have ht2 : truncMinErr (stdIntLattice 1) α 2 = 3 / 11 := by
    refine le_antisymm (h1 ▸ truncMinErr_le (by omega) (by omega)) ?_
    obtain ⟨q, hq, hqeq⟩ := exists_mem_truncMinErr_eq (stdIntLattice 1) α (by omega : 1 ≤ 2)
    rw [← hqeq]
    have hq1 := hq.1
    have hq2 := hq.2
    interval_cases q
    · rw [h1]
    · rw [h2]; norm_num
  have ht3 : truncMinErr (stdIntLattice 1) α 3 = 2 / 11 := by
    refine le_antisymm (h3 ▸ truncMinErr_le (by omega) (by omega)) ?_
    obtain ⟨q, hq, hqeq⟩ := exists_mem_truncMinErr_eq (stdIntLattice 1) α (by omega : 1 ≤ 3)
    rw [← hqeq]
    have hq1 := hq.1
    have hq2 := hq.2
    interval_cases q
    · rw [h1]; norm_num
    · rw [h2]; norm_num
    · rw [h3]
  have ht4 : truncMinErr (stdIntLattice 1) α 4 = 1 / 11 := by
    refine le_antisymm (h4 ▸ truncMinErr_le (by omega) (by omega)) ?_
    obtain ⟨q, hq, hqeq⟩ := exists_mem_truncMinErr_eq (stdIntLattice 1) α (by omega : 1 ≤ 4)
    rw [← hqeq]
    have hq1 := hq.1
    have hq2 := hq.2
    interval_cases q
    · rw [h1]; norm_num
    · rw [h2]; norm_num
    · rw [h3]; norm_num
    · rw [h4]
  have hnn : ∀ i ∈ Set.Icc 1 5, nearestNeighborDist (stdIntLattice 1) α 5 i =
      if i = 1 ∨ i = 5 then (1 : ℝ) / 11 else if i = 2 ∨ i = 4 then 2 / 11 else 3 / 11 := by
    intro i hi
    rw [nearestNeighborDist_eq_min hdim (stdIntLattice 1) α (by omega) hdist hi.1 hi.2,
      minNorm_stdIntLattice (by omega)]
    have hi1 := hi.1
    have hi5 := hi.2
    interval_cases i
    · rw [show max (1 - 1) (5 - 1) = 4 by omega, ht4]; norm_num
    · rw [show max (2 - 1) (5 - 2) = 3 by omega, ht3]; norm_num
    · rw [show max (3 - 1) (5 - 3) = 2 by omega, ht2]; norm_num
    · rw [show max (4 - 1) (5 - 4) = 3 by omega, ht3]; norm_num
    · rw [show max (5 - 1) (5 - 5) = 4 by omega, ht4]; norm_num
  ext r
  simp only [Set.mem_image, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [hnn i hi]
    have hi1 := hi.1
    have hi5 := hi.2
    interval_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, ⟨by omega, by omega⟩, by rw [hnn 1 ⟨by omega, by omega⟩]; simp⟩
    · exact ⟨2, ⟨by omega, by omega⟩, by rw [hnn 2 ⟨by omega, by omega⟩]; simp⟩
    · exact ⟨3, ⟨by omega, by omega⟩, by rw [hnn 3 ⟨by omega, by omega⟩]; simp⟩

/-- Dimension-`1` sharpness witness: there exist `α` and `N ≥ 2` on `stdIntLattice 1` with `3`
distinct nearest-neighbour distances. -/
theorem exists_numNearestNeighborDists_eq_three_dim_one :
    ∃ (α : EuclideanSpace ℝ (Fin 1)) (N : ℕ),
      2 ≤ N ∧ numNearestNeighborDists (stdIntLattice 1) α N = 3 :=
  ⟨WithLp.toLp 2 ![(3 : ℝ) / 11], 5, by omega, numNearestNeighborDists_three_elevenths⟩

/-- In dimension `2`, for `α = (3, 8) / 29` and `N = 12`, `numNearestNeighborDists` equals `5`.
-/
theorem numNearestNeighborDists_dim_two_example :
    numNearestNeighborDists (stdIntLattice 2) ((29 : ℝ)⁻¹ • WithLp.toLp 2 ![3, 8]) 12 = 5 := by
  have hvec : ratVec ![3, 8] 29 = (29 : ℝ)⁻¹ • WithLp.toLp 2 ![3, 8] := by
    ext i
    fin_cases i <;> simp [div_eq_inv_mul]
  rw [← hvec]
  have h := numNearestNeighborDists_ratVec_eq_of_recordList (d := 2) (D := 29) (N := 12)
    (by omega) (by omega) (by omega) ![3, 8] [1, 7, 8, 10, 11] (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hcard : ((Finset.range ([1, 7, 8, 10, 11] : List ℕ).length).filter
      (fun i ↦ 12 / 2 < ([1, 7, 8, 10, 11] : List ℕ)[i]! ∧
        ([1, 7, 8, 10, 11] : List ℕ)[i]! ≤ 12 - 1 ∧
        ratErrSq ![3, 8] 29 ([1, 7, 8, 10, 11] : List ℕ)[i]! < 29 ^ 2)).card = 4 := by
    decide
  rw [h, hcard]

/-- Dimension-`2` sharpness witness: there exist `α` and `N ≥ 2` on `stdIntLattice 2` with `5`
distinct nearest-neighbour distances. -/
theorem exists_numNearestNeighborDists_eq_five_dim_two :
    ∃ (α : EuclideanSpace ℝ (Fin 2)) (N : ℕ),
      2 ≤ N ∧ numNearestNeighborDists (stdIntLattice 2) α N = 5 :=
  ⟨(29 : ℝ)⁻¹ • WithLp.toLp 2 ![3, 8], 12, by omega, numNearestNeighborDists_dim_two_example⟩

/-- **Dettmann's three-dimensional sharpness example** (§1 and §5): on the cubic three-torus
`ℝ^3 / ℤ^3`, the rotation vector `α = (27, 97, 514) / 1334` and `N = 58` yield `9` distinct
nearest-neighbour distances. -/
theorem dettmann_example_numNearestNeighborDists_eq_nine :
    numNearestNeighborDists (stdIntLattice 3)
      ((1334 : ℝ)⁻¹ • WithLp.toLp 2 ![27, 97, 514]) 58 = 9 := by
  have hvec : ratVec ![27, 97, 514] 1334 = (1334 : ℝ)⁻¹ • WithLp.toLp 2 ![27, 97, 514] := by
    ext i
    fin_cases i <;> simp [div_eq_inv_mul]
  rw [← hvec]
  let qs : List ℕ := [1, 2, 13, 39, 41, 42, 44, 52, 54, 55, 57]
  have h := numNearestNeighborDists_ratVec_eq_of_recordList (d := 3) (D := 1334) (N := 58)
    (by omega) (by omega) (by omega) ![27, 97, 514] qs (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have hcard : ((Finset.range qs.length).filter
      (fun i ↦ 58 / 2 < qs[i]! ∧ qs[i]! ≤ 58 - 1 ∧
        ratErrSq ![27, 97, 514] 1334 qs[i]! < 1334 ^ 2)).card = 8 := by
    decide
  rw [h, hcard]

/-- Dimension-`3` sharpness witness: there exist `α` and `N ≥ 2` on `stdIntLattice 3` with `9`
distinct nearest-neighbour distances. -/
theorem exists_numNearestNeighborDists_eq_nine_dim_three :
    ∃ (α : EuclideanSpace ℝ (Fin 3)) (N : ℕ),
      2 ≤ N ∧ numNearestNeighborDists (stdIntLattice 3) α N = 9 :=
  ⟨(1334 : ℝ)⁻¹ • WithLp.toLp 2 ![27, 97, 514], 58, by omega,
    dettmann_example_numNearestNeighborDists_eq_nine⟩

/-- **Unified Section 5 Corollary**: the optimal universal upper bounds on
`numNearestNeighborDists L α N` in dimensions `1`, `2`, and `3` are `3`, `5`, and `9`,
respectively. -/
theorem optimal_universal_bounds_dim_one_two_three :
    IsGreatest {k : ℕ | ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 1))) (_ : DiscreteTopology L)
      (_ : IsZLattice ℝ L) (α : EuclideanSpace ℝ (Fin 1)) (N : ℕ),
      2 ≤ N ∧ numNearestNeighborDists L α N = k} 3 ∧
    IsGreatest {k : ℕ | ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) (_ : DiscreteTopology L)
      (_ : IsZLattice ℝ L) (α : EuclideanSpace ℝ (Fin 2)) (N : ℕ),
      2 ≤ N ∧ numNearestNeighborDists L α N = k} 5 ∧
    IsGreatest {k : ℕ | ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))) (_ : DiscreteTopology L)
      (_ : IsZLattice ℝ L) (α : EuclideanSpace ℝ (Fin 3)) (N : ℕ),
      2 ≤ N ∧ numNearestNeighborDists L α N = k} 9 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨α, N, hN, h3⟩ := exists_numNearestNeighborDists_eq_three_dim_one
    exact ⟨stdIntLattice 1, inferInstance, inferInstance, α, N, hN, h3⟩
  · rintro k ⟨L, hD, hZ, α, N, hN, rfl⟩
    have h := numNearestNeighborDists_le_two_pow_add_one (by simp) L α hN
    simpa using h
  · obtain ⟨α, N, hN, h5⟩ := exists_numNearestNeighborDists_eq_five_dim_two
    exact ⟨stdIntLattice 2, inferInstance, inferInstance, α, N, hN, h5⟩
  · rintro k ⟨L, hD, hZ, α, N, hN, rfl⟩
    have h := numNearestNeighborDists_le_two_pow_add_one (by simp) L α hN
    simpa using h
  · obtain ⟨α, N, hN, h9⟩ := exists_numNearestNeighborDists_eq_nine_dim_three
    exact ⟨stdIntLattice 3, inferInstance, inferInstance, α, N, hN, h9⟩
  · rintro k ⟨L, hD, hZ, α, N, hN, rfl⟩
    exact nine_distance_theorem (by simp) L α hN

end SharpnessExamples

section NonVacuity

/-- For `stdIntLattice 1` and `α = √2`, every best approximation denominator `q_n` (`n ≥ 1`) is
defined, verifying joint non-vacuity of the infinite-sequence hypothesis `hinf` in
`cor:growth-rate`. -/
theorem stdIntLattice_one_sqrt_two_bestDen_isSome :
    ∀ n : ℕ, 1 ≤ n → (bestDen (stdIntLattice 1) (WithLp.toLp 2 ![Real.sqrt 2]) n).isSome := by
  let L := stdIntLattice 1
  let α : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![Real.sqrt 2]
  have hirr : ∀ q : ℕ, 1 ≤ q → (q : ℤ) • α ∉ L := by
    intro q hq1 hmem
    obtain ⟨k, hk⟩ := (mem_stdIntLattice_iff.mp hmem) 0
    have hk_eq : (q : ℝ) * Real.sqrt 2 = (k : ℝ) := by simpa [α] using hk
    have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hsqrt_eq : Real.sqrt 2 = (((k : ℚ) / (q : ℚ) : ℚ) : ℝ) := by
      push_cast
      exact (eq_div_iff hq_ne).mpr (by linarith)
    exact irrational_sqrt_two.ne_rat ((k : ℚ) / (q : ℚ)) hsqrt_eq
  have hpos_err : ∀ q : ℕ, 1 ≤ q → 0 < approxErr L α q := fun q hq1 ↦
    (approxErr_pos_iff L α q).mpr (hirr q hq1)
  have hstep : ∀ q : ℕ, 1 ≤ q → ∃ q' : ℕ, q < q' ∧ approxErr L α q' < approxErr L α q := by
    intro q hq1
    obtain ⟨t₀, ht₀, ht₀_eq⟩ := exists_mem_truncMinErr_eq L α hq1
    have htrunc_pos : 0 < truncMinErr L α q := ht₀_eq ▸ hpos_err t₀ ht₀.1
    obtain ⟨m, hm_lt⟩ := exists_nat_one_div_lt htrunc_pos
    have hm_pos : 0 < m + 1 := Nat.succ_pos m
    obtain ⟨j, k, hk_pos, _, hk_le⟩ := Real.exists_int_int_abs_mul_sub_le (Real.sqrt 2) hm_pos
    let q' : ℕ := k.natAbs
    have hq'1 : 1 ≤ q' := Int.natAbs_pos.mpr hk_pos.ne'
    have hq'_int : (q' : ℤ) = k := Int.natAbs_of_nonneg hk_pos.le
    let p : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(j : ℝ)]
    have hp_mem : p ∈ L := by
      rw [mem_stdIntLattice_iff]
      intro i
      fin_cases i
      exact ⟨j, by simp [p]⟩
    have hnorm_eq : ‖(q' : ℤ) • α - p‖ = |(k : ℝ) * Real.sqrt 2 - (j : ℝ)| := by
      have hsq : ‖(q' : ℤ) • α - p‖ ^ 2 = |(k : ℝ) * Real.sqrt 2 - (j : ℝ)| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [α, p, hq'_int, Real.norm_eq_abs]
      nlinarith [norm_nonneg ((q' : ℤ) • α - p), abs_nonneg ((k : ℝ) * Real.sqrt 2 - (j : ℝ))]
    have hlt_trunc : approxErr L α q' < truncMinErr L α q := by
      have h1 : approxErr L α q' ≤ ‖(q' : ℤ) • α - p‖ := approxErr_le α q' hp_mem
      have h2 : 1 / (((m + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        push_cast
        linarith
      rw [hnorm_eq] at h1
      exact h1.trans_lt (hk_le.trans_lt (h2.trans_lt hm_lt))
    have herr_lt_all : ∀ t : ℕ, 1 ≤ t → t ≤ q → approxErr L α q' < approxErr L α t :=
      fun t ht1 htq ↦ hlt_trunc.trans_le (truncMinErr_le ht1 htq)
    have hq_lt_q' : q < q' := by
      by_contra hle
      have hq'_le : q' ≤ q := not_lt.mp hle
      exact (lt_irrefl _) (herr_lt_all q' hq'1 hq'_le)
    exact ⟨q', hq_lt_q', herr_lt_all q hq1 le_rfl⟩
  intro n hn1
  induction n, hn1 using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
      obtain ⟨qk, hqk⟩ := Option.isSome_iff_exists.mp ih
      have hqk1 : 1 ≤ qk := one_le_of_bestDen_eq_some hk hqk
      exact (bestDen_succ_isSome_iff hk hqk).mpr (hstep qk hqk1)

/-- Joint non-vacuity check for `liminf_bestDen_rpow_ge` (`cor:growth-rate`) on `stdIntLattice 1`
with rotation vector `√2`: all hypotheses of `liminf_bestDen_rpow_ge` hold simultaneously and
yield `liminf q_n^{1/n} ≥ (1 + √5) / 2`. -/
theorem stdIntLattice_one_sqrt_two_growth_rate :
    (((1 + Real.sqrt 5) / 2 : ℝ) : EReal) ≤
      Filter.liminf (fun n : ℕ ↦
        (((bestDenVal (stdIntLattice 1) (WithLp.toLp 2 ![Real.sqrt 2]) n : ℝ) ^
          ((n : ℝ)⁻¹) : ℝ) : EReal)) Filter.atTop := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := by
    simp
  have h := liminf_bestDen_rpow_ge (by omega : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)))
    (stdIntLattice 1) (WithLp.toLp 2 ![Real.sqrt 2]) stdIntLattice_one_sqrt_two_bestDen_isSome
  simpa [hdim] using h

end NonVacuity

end Papers.arxiv_2608_01443
