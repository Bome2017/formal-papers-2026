module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingbo Dou, Yunyun Hu, and Keqing Peng,
   "Classification of solutions to the Liouville equation with a nonlinear Robin boundary
   condition on the unit disk", arXiv:2609.12847, https://arxiv.org/abs/2609.12847. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Fourier.Hardy.Multiplier
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Basic

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Hardy Spectral Majorization and Moment Identities

This module develops vector-valued inner multipliers on boundary Hardy space `TauCeti.HardySpace`,
establishes the Hardy spectral majorization principle for partial and monotone-weighted Taylor
coefficient sums, constructs the disk-algebra bridge from functions holomorphic on the open unit
disk and continuous (or smooth) up to the closed unit disk into `TauCeti.HardySpace` and
`TauCeti.hardyMultiplierAlgebra`, and proves the first and second Euler-operator moment identities
for smooth spinor-outer factorizations on the unit disk.

## Main declarations

* `Papers.arxiv_2609_12847.IsColumnInnerMultiplier`: predicate stating that a tuple
  `X : Fin m → TauCeti.hardyMultiplierAlgebra` has Euclidean norm `1` almost everywhere on
  `UnitAddCircle`.
* `Papers.arxiv_2609_12847.mulVecHardy`: componentwise action `j ↦ M_{X_j} f` of a tuple of
  bounded analytic multipliers on `TauCeti.HardySpace`.
* `Papers.arxiv_2609_12847.truncHardy`: orthogonal projection $P_N$ onto Fourier modes of degree
  at most `N` in `TauCeti.HardySpace`.
* `Papers.arxiv_2609_12847.sum_inner_mulVecHardy`,
  `Papers.arxiv_2609_12847.sum_norm_sq_mulVecHardy`: isometric preservation of inner products and
  squared $H^2$ norms under column inner multipliers.
* `Papers.arxiv_2609_12847.parseval_hardySpace`,
  `Papers.arxiv_2609_12847.inner_eq_tsum_hardyBasis_repr`: Parseval norm-square and inner-product
  identities in `TauCeti.hardyBasis` coordinates.
* `Papers.arxiv_2609_12847.hardyBasis_repr_mulVecHardy_eq_of_le`: triangularity
  $P_N M_X = P_N M_X P_N$ on modes $n \le N$.
* `Papers.arxiv_2609_12847.spectral_majorization_partial`,
  `Papers.arxiv_2609_12847.spectral_majorization_weighted`,
  `Papers.arxiv_2609_12847.spectral_majorization_eq_partial`: Hardy spectral majorization for
  partial sums, monotone-weighted series, and equality rigidity.
* `Papers.arxiv_2609_12847.taylorCoeff`, `Papers.arxiv_2609_12847.hardyOfDiskCont`,
  `Papers.arxiv_2609_12847.multiplierOfDiskCont`: Taylor coefficients at `0` and canonical
  boundary embeddings of disk-algebra functions into `TauCeti.HardySpace` and
  `TauCeti.hardyMultiplierAlgebra`.
* `Papers.arxiv_2609_12847.tsum_sum_norm_taylorCoeff_sq_eq_one`,
  `Papers.arxiv_2609_12847.taylorCoeff_mul`,
  `Papers.arxiv_2609_12847.exists_pow_mul_norm_taylorCoeff_le`,
  `Papers.arxiv_2609_12847.summable_pow_mul_norm_taylorCoeff_sq`: Parseval identity for
  unit-sphere disk tuples, Cauchy product of Taylor coefficients, and rapid polynomial decay for
  $A^\infty(\mathbb{D})$.
* `Papers.arxiv_2609_12847.first_moment_identity`,
  `Papers.arxiv_2609_12847.second_moment_identity`: first and second Hardy moment identities for
  solutions of $z^2 (g X_j)'' = a z g' X_j$.
* `Papers.arxiv_2609_12847.spectral_majorization_partial_disk`,
  `Papers.arxiv_2609_12847.spectral_majorization_weighted_disk`,
  `Papers.arxiv_2609_12847.spectral_majorization_eq_partial_disk`: disk-algebra specializations of
  Hardy spectral majorization.

## Source correspondence

* Subsection 2.3 (isometry of $M_X$): `Papers.arxiv_2609_12847.IsColumnInnerMultiplier`,
  `Papers.arxiv_2609_12847.mulVecHardy`, `Papers.arxiv_2609_12847.sum_norm_sq_mulVecHardy`,
  `Papers.arxiv_2609_12847.sum_inner_mulVecHardy`.
* Lemma 2.9: `Papers.arxiv_2609_12847.spectral_majorization_partial`,
  `Papers.arxiv_2609_12847.spectral_majorization_weighted`,
  `Papers.arxiv_2609_12847.spectral_majorization_eq_partial`,
  `Papers.arxiv_2609_12847.spectral_majorization_partial_disk`,
  `Papers.arxiv_2609_12847.spectral_majorization_weighted_disk`,
  `Papers.arxiv_2609_12847.spectral_majorization_eq_partial_disk`.
* Proposition 2.10: `Papers.arxiv_2609_12847.first_moment_identity`,
  `Papers.arxiv_2609_12847.second_moment_identity`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Real

namespace Papers.arxiv_2609_12847

/-! ### Vector-valued inner multipliers on boundary Hardy space -/

/-- A tuple `X : Fin m → TauCeti.hardyMultiplierAlgebra` of bounded analytic multipliers is a
column inner multiplier if the sum of squared moduli of its boundary traces equals `1` almost
everywhere on `UnitAddCircle`. -/
def IsColumnInnerMultiplier {m : ℕ} (X : Fin m → TauCeti.hardyMultiplierAlgebra) : Prop :=
  ∀ᵐ t ∂(AddCircle.haarAddCircle (T := 1)),
    ∑ j : Fin m, ‖((X j : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) t)‖ ^ 2 = 1

theorem isColumnInnerMultiplier_def {m : ℕ} (X : Fin m → TauCeti.hardyMultiplierAlgebra) :
    IsColumnInnerMultiplier X =
      (∀ᵐ t ∂(AddCircle.haarAddCircle (T := 1)),
        ∑ j : Fin m, ‖((X j : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) t)‖ ^ 2 = 1) := by
  rfl

theorem isColumnInnerMultiplier_iff {m : ℕ} (X : Fin m → TauCeti.hardyMultiplierAlgebra) :
    IsColumnInnerMultiplier X ↔
      ∀ᵐ t ∂(AddCircle.haarAddCircle (T := 1)),
        ∑ j : Fin m, ‖((X j : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) t)‖ ^ 2 = 1 := by
  rfl

/-- Componentwise action of a tuple of bounded analytic multipliers `X` on a scalar boundary Hardy
function `f`, yielding the vector-valued Hardy tuple `j ↦ M_{X_j} f`. -/
def mulVecHardy {m : ℕ} (X : Fin m → TauCeti.hardyMultiplierAlgebra)
    (f : TauCeti.HardySpace) : Fin m → TauCeti.HardySpace :=
  fun j ↦ TauCeti.hardyMultiplierHom (X j) f

theorem mulVecHardy_def {m : ℕ} (X : Fin m → TauCeti.hardyMultiplierAlgebra)
    (f : TauCeti.HardySpace) :
    mulVecHardy X f = fun j ↦ TauCeti.hardyMultiplierHom (X j) f := by
  rfl

@[simp]
theorem mulVecHardy_apply {m : ℕ} (X : Fin m → TauCeti.hardyMultiplierAlgebra)
    (f : TauCeti.HardySpace) (j : Fin m) :
    mulVecHardy X f j = TauCeti.hardyMultiplierHom (X j) f := by
  rfl

@[simp]
theorem mulVecHardy_zero_right {m : ℕ} (X : Fin m → TauCeti.hardyMultiplierAlgebra) :
    mulVecHardy X 0 = 0 := by
  ext j
  simp

@[simp]
theorem mulVecHardy_add_right {m : ℕ} (X : Fin m → TauCeti.hardyMultiplierAlgebra)
    (f₁ f₂ : TauCeti.HardySpace) :
    mulVecHardy X (f₁ + f₂) = mulVecHardy X f₁ + mulVecHardy X f₂ := by
  ext j
  simp

@[simp]
theorem mulVecHardy_smul_right {m : ℕ} (X : Fin m → TauCeti.hardyMultiplierAlgebra)
    (c : ℂ) (f : TauCeti.HardySpace) :
    mulVecHardy X (c • f) = c • mulVecHardy X f := by
  ext j
  simp

/-- Orthogonal projection $P_N$ on `TauCeti.HardySpace` retaining Fourier modes of degree at most
`N`. -/
def truncHardy (N : ℕ) : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  TauCeti.hardyBasis.finiteProjection N

theorem truncHardy_def (N : ℕ) : truncHardy N = TauCeti.hardyBasis.finiteProjection N := by
  rfl

@[simp]
theorem hardyBasis_repr_truncHardy (N : ℕ) (f : TauCeti.HardySpace) (n : ℕ) :
    TauCeti.hardyBasis.repr (truncHardy N f) n =
      if n ≤ N then TauCeti.hardyBasis.repr f n else 0 := by
  rw [truncHardy_def, HilbertBasis.repr_finiteProjection]
  congr 1
  exact propext Nat.lt_succ_iff

/-- The finite-degree projection `truncHardy N` has operator norm at most `1`. -/
theorem norm_truncHardy_le_one (N : ℕ) : ‖truncHardy N‖ ≤ 1 := by
  rw [truncHardy_def]
  exact TauCeti.hardyBasis.norm_finiteProjection_le N

/-- Applying `truncHardy N` does not increase the Hardy norm. -/
theorem norm_truncHardy_apply_le (N : ℕ) (f : TauCeti.HardySpace) :
    ‖truncHardy N f‖ ≤ ‖f‖ :=
  (ContinuousLinearMap.le_opNorm (truncHardy N) f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (norm_truncHardy_le_one N))

/-- Column inner multipliers preserve inner products on `TauCeti.HardySpace`. -/
theorem sum_inner_mulVecHardy {m : ℕ} {X : Fin m → TauCeti.hardyMultiplierAlgebra}
    (hX : IsColumnInnerMultiplier X) (f₁ f₂ : TauCeti.HardySpace) :
    ∑ j : Fin m, inner ℂ (mulVecHardy X f₁ j) (mulVecHardy X f₂ j) = inner ℂ f₁ f₂ := by
  let μ := AddCircle.haarAddCircle (T := 1)
  have hcoe : ∀ (f : TauCeti.HardySpace) (j : Fin m),
      (mulVecHardy X f j : Lp ℂ 2 μ) = Lp.multiplicationOperator (X j : Lp ℂ ∞ μ) f := fun f j ↦ by
    rw [mulVecHardy_apply, TauCeti.hardyMultiplierHom_apply]
    exact TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra (X j).property f
  have hterm : ∀ j : Fin m,
      inner ℂ (mulVecHardy X f₁ j) (mulVecHardy X f₂ j) =
        inner ℂ (f₁ : Lp ℂ 2 μ)
          (Lp.multiplicationOperator (star (X j : Lp ℂ ∞ μ))
            (Lp.multiplicationOperator (X j : Lp ℂ ∞ μ) (f₂ : Lp ℂ 2 μ))) := fun j ↦ by
    rw [← TauCeti.hardySubmodule.subtypeₗᵢ.inner_map_map, Submodule.coe_subtypeₗᵢ,
      Submodule.subtype_apply, Submodule.subtype_apply, hcoe f₁ j, hcoe f₂ j,
      ← ContinuousLinearMap.adjoint_inner_right, Lp.adjoint_multiplicationOperator]
  have hcoe_sum : ∀ (s : Finset (Fin m)) (u : Fin m → Lp ℂ 2 μ),
      (⇑(∑ j ∈ s, u j)) =ᵐ[μ] fun t ↦ ∑ j ∈ s, u j t := by
    intro s u
    classical
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℂ 2 μ] with t ht
      rw [Finset.sum_empty, Finset.sum_empty, ht, Pi.zero_apply]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (u a) (∑ j ∈ s, u j), ih] with t hadd hs
      rw [hadd, Pi.add_apply, hs, Finset.sum_insert ha]
  let u : Fin m → Lp ℂ 2 μ := fun j ↦
    Lp.multiplicationOperator (star (X j : Lp ℂ ∞ μ))
      (Lp.multiplicationOperator (X j : Lp ℂ ∞ μ) (f₂ : Lp ℂ 2 μ))
  have hsum_eq : ∑ j : Fin m, u j = (f₂ : Lp ℂ 2 μ) := by
    apply Lp.ext
    have hu_ae : ∀ᵐ t ∂μ, ∀ j : Fin m,
        u j t = ((‖(X j : Lp ℂ ∞ μ) t‖ ^ 2 : ℝ) : ℂ) * (f₂ : Lp ℂ 2 μ) t := by
      refine ae_all_iff.mpr fun j ↦ ?_
      filter_upwards [
        Lp.multiplicationOperator_ae (star (X j : Lp ℂ ∞ μ))
          (Lp.multiplicationOperator (X j : Lp ℂ ∞ μ) (f₂ : Lp ℂ 2 μ)),
        Lp.multiplicationOperator_ae (X j : Lp ℂ ∞ μ) (f₂ : Lp ℂ 2 μ),
        Lp.coeFn_star (X j : Lp ℂ ∞ μ)] with t h1 h2 hst
      rw [h1, h2, hst, Pi.star_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        RCLike.star_def, Complex.conj_mul']
      push_cast
      ring
    filter_upwards [hcoe_sum Finset.univ u, hu_ae, hX] with t hcs hu htX
    rw [hcs]
    simp_rw [hu, ← Finset.sum_mul, ← Complex.ofReal_sum, htX, Complex.ofReal_one, one_mul]
  simp_rw [hterm]
  change ∑ j : Fin m, inner ℂ (f₁ : Lp ℂ 2 μ) (u j) = inner ℂ f₁ f₂
  rw [← inner_sum, hsum_eq, ← TauCeti.hardySubmodule.subtypeₗᵢ.inner_map_map,
    Submodule.coe_subtypeₗᵢ, Submodule.subtype_apply, Submodule.subtype_apply]

/-- Column inner multipliers act isometrically from scalar `TauCeti.HardySpace` into the
Euclidean-normed $m$-component Hardy space. -/
theorem sum_norm_sq_mulVecHardy {m : ℕ} {X : Fin m → TauCeti.hardyMultiplierAlgebra}
    (hX : IsColumnInnerMultiplier X) (f : TauCeti.HardySpace) :
    ∑ j : Fin m, ‖mulVecHardy X f j‖ ^ 2 = ‖f‖ ^ 2 := by
  have h := congrArg RCLike.re (sum_inner_mulVecHardy hX f f)
  simpa only [map_sum, norm_sq_eq_re_inner (𝕜 := ℂ)] using h

/-- Parseval's identity in norm-square `HasSum` form for `TauCeti.HardySpace`. -/
theorem parseval_hardySpace (f : TauCeti.HardySpace) :
    HasSum (fun n : ℕ ↦ ‖TauCeti.hardyBasis.repr f n‖ ^ 2) (‖f‖ ^ 2) := by
  simpa only [HilbertBasis.repr_apply_apply] using TauCeti.hardyBasis.hasSum_norm_sq_inner f

/-- Parseval's identity for the inner product on `TauCeti.HardySpace` in `TauCeti.hardyBasis`
coordinates. -/
theorem inner_eq_tsum_hardyBasis_repr (f₁ f₂ : TauCeti.HardySpace) :
    inner ℂ f₁ f₂ =
      ∑' n : ℕ, starRingEnd ℂ (TauCeti.hardyBasis.repr f₁ n) * TauCeti.hardyBasis.repr f₂ n := by
  rw [← TauCeti.hardyBasis.repr.inner_map_map f₁ f₂, lp.inner_eq_tsum]
  congr 1
  funext n
  simp [mul_comm]

/-- Squared Hardy norm of the degree-`N` projection `truncHardy N f` as the partial sum of squared
Fourier coefficients up to `N`. -/
theorem norm_sq_truncHardy (N : ℕ) (f : TauCeti.HardySpace) :
    ‖truncHardy N f‖ ^ 2 = ∑ n ∈ Finset.range (N + 1), ‖TauCeti.hardyBasis.repr f n‖ ^ 2 := by
  rw [← (parseval_hardySpace (truncHardy N f)).tsum_eq,
    tsum_eq_sum (s := Finset.range (N + 1)) fun n hn ↦ by
      have hgt : ¬ n ≤ N := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hn
      simp [hgt]]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hle : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  simp [hle]

/-- Cauchy-convolution formula for the `n`-th Hardy coordinate of `hardyMultiplierHom a f`. -/
private lemma hardyBasis_repr_hardyMultiplierHom (a : TauCeti.hardyMultiplierAlgebra)
    (f : TauCeti.HardySpace) (n : ℕ) :
    TauCeti.hardyBasis.repr (TauCeti.hardyMultiplierHom a f) n =
      ∑ k ∈ Finset.range (n + 1),
        TauCeti.hardyBasis.repr f k *
          fourierCoeff (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) ((n - k : ℕ) : ℤ) := by
  let φ : TauCeti.HardySpace →L[ℂ] ℂ :=
    (innerSL ℂ (TauCeti.hardyBasis n)).comp (TauCeti.hardyMultiplierHom a)
  have hsum := φ.hasSum (TauCeti.hardyBasis.hasSum_repr f)
  have hterm : (fun k : ℕ ↦ φ (TauCeti.hardyBasis.repr f k • TauCeti.hardyBasis k)) =
      fun k : ℕ ↦ TauCeti.hardyBasis.repr f k *
        fourierCoeff (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) ((n : ℤ) - k) := by
    funext k
    simp only [φ, ContinuousLinearMap.comp_apply, map_smul, innerSL_apply_apply,
      TauCeti.hardyMultiplierHom_apply, smul_eq_mul, TauCeti.inner_hardyBasis_toeplitz_hardyBasis]
  rw [hterm] at hsum
  have hval : φ f = TauCeti.hardyBasis.repr (TauCeti.hardyMultiplierHom a f) n := by
    simp [φ, HilbertBasis.repr_apply_apply]
  rw [hval] at hsum
  have hfin : HasSum (fun k : ℕ ↦ TauCeti.hardyBasis.repr f k *
      fourierCoeff (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) ((n : ℤ) - k))
      (∑ k ∈ Finset.range (n + 1), TauCeti.hardyBasis.repr f k *
        fourierCoeff (a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) ((n : ℤ) - k)) := by
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    have hlt : (n : ℤ) - k < 0 := by
      simp only [Finset.mem_range, not_lt] at hk
      omega
    rw [(TauCeti.mem_hardyMultiplierAlgebra_iff _).mp a.property _ hlt, mul_zero]
  rw [hsum.unique hfin]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.cast_sub hle]

/-- Triangularity $P_N M_X = P_N M_X P_N$: for $n \le N$, the $n$-th Hardy coordinate of
`mulVecHardy X f j` depends only on the truncation `truncHardy N f`. -/
theorem hardyBasis_repr_mulVecHardy_eq_of_le {m : ℕ}
    (X : Fin m → TauCeti.hardyMultiplierAlgebra) (f : TauCeti.HardySpace) (j : Fin m)
    {n N : ℕ} (hn : n ≤ N) :
    TauCeti.hardyBasis.repr (mulVecHardy X f j) n =
      TauCeti.hardyBasis.repr (mulVecHardy X (truncHardy N f) j) n := by
  rw [mulVecHardy_apply, mulVecHardy_apply, hardyBasis_repr_hardyMultiplierHom,
    hardyBasis_repr_hardyMultiplierHom]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hn
  simp [hkN]

/-! ### Hardy spectral majorization -/

/-- Partial-sum Hardy spectral majorization: for any column inner multiplier `X`, `f ∈ H^2`, and
degree `N`, the partial sum of squared Taylor/Fourier norms of `X f` up to `N` is bounded above by
that of `f`. -/
theorem spectral_majorization_partial {m : ℕ} {X : Fin m → TauCeti.hardyMultiplierAlgebra}
    (hX : IsColumnInnerMultiplier X) (f : TauCeti.HardySpace) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1),
        (∑ j : Fin m, ‖TauCeti.hardyBasis.repr (mulVecHardy X f j) n‖ ^ 2) ≤
      ∑ n ∈ Finset.range (N + 1), ‖TauCeti.hardyBasis.repr f n‖ ^ 2 := by
  rw [Finset.sum_comm]
  calc
    ∑ j : Fin m, ∑ n ∈ Finset.range (N + 1),
        ‖TauCeti.hardyBasis.repr (mulVecHardy X f j) n‖ ^ 2
      = ∑ j : Fin m, ∑ n ∈ Finset.range (N + 1),
          ‖TauCeti.hardyBasis.repr (mulVecHardy X (truncHardy N f) j) n‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n hn ↦ ?_
        rw [hardyBasis_repr_mulVecHardy_eq_of_le X f j
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
    _ = ∑ j : Fin m, ‖truncHardy N (mulVecHardy X (truncHardy N f) j)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_sq_truncHardy]
    _ ≤ ∑ j : Fin m, ‖mulVecHardy X (truncHardy N f) j‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_truncHardy_apply_le N _) 2
    _ = ‖truncHardy N f‖ ^ 2 := sum_norm_sq_mulVecHardy hX (truncHardy N f)
    _ = ∑ n ∈ Finset.range (N + 1), ‖TauCeti.hardyBasis.repr f n‖ ^ 2 := norm_sq_truncHardy N f

/-- Finite Abel summation by parts for the partial deficits
`δ N = ∑_{n ≤ N} (β n - α n)`. -/
private lemma sum_sub_eq_abel (w α β : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), w n * (α n - β n) =
      (∑ N ∈ Finset.range M,
        (w (N + 1) - w N) * (∑ n ∈ Finset.range (N + 1), (β n - α n))) -
        w M * (∑ n ∈ Finset.range (M + 1), (β n - α n)) := by
  let δ : ℕ → ℝ := fun k ↦ ∑ n ∈ Finset.range (k + 1), (β n - α n)
  change ∑ n ∈ Finset.range (M + 1), w n * (α n - β n) =
    (∑ N ∈ Finset.range M, (w (N + 1) - w N) * δ N) - w M * δ M
  induction M with
  | zero =>
    simp only [δ, zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.sum_empty, zero_sub]
    ring
  | succ M ih =>
    have hδ : δ (M + 1) = δ M + (β (M + 1) - α (M + 1)) :=
      Finset.sum_range_succ (fun n ↦ β n - α n) (M + 1)
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, hδ]
    ring

/-- Infinite Abel summation identity for two nonnegative sequences `α, β` with equal `HasSum`,
nonnegative partial deficits `∑_{n ≤ N} (β n - α n) ≥ 0`, and summable weighted series under a
nonnegative monotone weight `w`. -/
private lemma hasSum_abel_of_majorized {α β w : ℕ → ℝ} {S : ℝ}
    (hα_nonneg : ∀ n, 0 ≤ α n) (hβ_nonneg : ∀ n, 0 ≤ β n)
    (hα_sum : HasSum α S) (hβ_sum : HasSum β S)
    (hpart : ∀ N, ∑ n ∈ Finset.range (N + 1), α n ≤ ∑ n ∈ Finset.range (N + 1), β n)
    (hw_nonneg : ∀ n, 0 ≤ w n) (hw_mono : Monotone w)
    (hwα : Summable (fun n ↦ w n * α n)) (hwβ : Summable (fun n ↦ w n * β n)) :
    HasSum (fun N : ℕ ↦ (w (N + 1) - w N) * (∑ n ∈ Finset.range (N + 1), (β n - α n)))
      ((∑' n : ℕ, w n * α n) - ∑' n : ℕ, w n * β n) := by
  let δ : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.range (N + 1), (β n - α n)
  have hδ_nonneg : ∀ N, 0 ≤ δ N := fun N ↦ by
    simp only [δ, Finset.sum_sub_distrib, sub_nonneg]
    exact hpart N
  have hc_nonneg : ∀ N, 0 ≤ (w (N + 1) - w N) * δ N := fun N ↦
    mul_nonneg (sub_nonneg.mpr (hw_mono (Nat.le_succ N))) (hδ_nonneg N)
  rw [hasSum_iff_tendsto_nat_of_nonneg hc_nonneg]
  have htail_bound : ∀ M : ℕ,
      w M * δ M ≤ ∑' k : ℕ, w (k + (M + 1)) * α (k + (M + 1)) := fun M ↦ by
    have hshift_α : Summable (fun k : ℕ ↦ α (k + (M + 1))) :=
      (summable_nat_add_iff (M + 1)).mpr hα_sum.summable
    have hshift_β : Summable (fun k : ℕ ↦ β (k + (M + 1))) :=
      (summable_nat_add_iff (M + 1)).mpr hβ_sum.summable
    have hα_split : (∑ n ∈ Finset.range (M + 1), α n) + ∑' k : ℕ, α (k + (M + 1)) = S :=
      hα_sum.unique hshift_α.hasSum.sum_range_add |>.symm
    have hβ_split : (∑ n ∈ Finset.range (M + 1), β n) + ∑' k : ℕ, β (k + (M + 1)) = S :=
      hβ_sum.unique hshift_β.hasSum.sum_range_add |>.symm
    have hδ_eq : δ M = (∑' k : ℕ, α (k + (M + 1))) - ∑' k : ℕ, β (k + (M + 1)) := by
      simp only [δ, Finset.sum_sub_distrib]
      linarith
    have hβ_tail_nonneg : 0 ≤ ∑' k : ℕ, β (k + (M + 1)) :=
      tsum_nonneg fun k ↦ hβ_nonneg (k + (M + 1))
    have hδ_le : δ M ≤ ∑' k : ℕ, α (k + (M + 1)) := by linarith
    have hshift_wα : Summable (fun k : ℕ ↦ w (k + (M + 1)) * α (k + (M + 1))) :=
      (summable_nat_add_iff (M + 1)).mpr hwα
    calc
      w M * δ M ≤ w M * ∑' k : ℕ, α (k + (M + 1)) :=
        mul_le_mul_of_nonneg_left hδ_le (hw_nonneg M)
      _ = ∑' k : ℕ, w M * α (k + (M + 1)) := (tsum_mul_left).symm
      _ ≤ ∑' k : ℕ, w (k + (M + 1)) * α (k + (M + 1)) := by
        refine Summable.tsum_le_tsum (fun k ↦ ?_) (hshift_α.mul_left (w M)) hshift_wα
        exact mul_le_mul_of_nonneg_right (hw_mono (by omega)) (hα_nonneg _)
  have hupper_tendsto :
      Tendsto (fun M : ℕ ↦ (∑' n : ℕ, w n * α n) - ∑ n ∈ Finset.range (M + 1), w n * α n)
        atTop (𝓝 0) := by
    have hp := hwα.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    simpa only [sub_self, Function.comp_def] using
      (tendsto_const_nhds (x := ∑' n : ℕ, w n * α n)).sub hp
  have htail_zero : Tendsto (fun M : ℕ ↦ w M * δ M) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_tendsto
      (fun M ↦ mul_nonneg (hw_nonneg M) (hδ_nonneg M)) fun M ↦ ?_
    have hshift_wα : Summable (fun k : ℕ ↦ w (k + (M + 1)) * α (k + (M + 1))) :=
      (summable_nat_add_iff (M + 1)).mpr hwα
    have hsplit : (∑ n ∈ Finset.range (M + 1), w n * α n) +
        ∑' k : ℕ, w (k + (M + 1)) * α (k + (M + 1)) = ∑' n : ℕ, w n * α n :=
      hwα.hasSum.unique hshift_wα.hasSum.sum_range_add |>.symm
    linarith [htail_bound M]
  have hdiff_tendsto :
      Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.range (M + 1), w n * (α n - β n)) atTop
        (𝓝 ((∑' n : ℕ, w n * α n) - ∑' n : ℕ, w n * β n)) := by
    have hsub : HasSum (fun n : ℕ ↦ w n * (α n - β n))
        ((∑' n : ℕ, w n * α n) - ∑' n : ℕ, w n * β n) := by
      simpa only [mul_sub] using hwα.hasSum.sub hwβ.hasSum
    exact hsub.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hcomb := hdiff_tendsto.add htail_zero
  rw [add_zero] at hcomb
  refine hcomb.congr fun M ↦ ?_
  have hab := sum_sub_eq_abel w α β M
  dsimp only [δ]
  linarith

/-- Monotone-weighted Hardy spectral majorization: for any nonnegative nondecreasing weight `w`
such that both weighted series converge, multiplication by a column inner multiplier `X` increases
the `w`-weighted Taylor energy. -/
theorem spectral_majorization_weighted {m : ℕ} {X : Fin m → TauCeti.hardyMultiplierAlgebra}
    (hX : IsColumnInnerMultiplier X) (f : TauCeti.HardySpace) {w : ℕ → ℝ}
    (hw_nonneg : ∀ n, 0 ≤ w n) (hw_mono : Monotone w)
    (hA_sum : Summable (fun n : ℕ ↦
      w n * ∑ j : Fin m, ‖TauCeti.hardyBasis.repr (mulVecHardy X f j) n‖ ^ 2))
    (hb_sum : Summable (fun n : ℕ ↦ w n * ‖TauCeti.hardyBasis.repr f n‖ ^ 2)) :
    ∑' n : ℕ, w n * ‖TauCeti.hardyBasis.repr f n‖ ^ 2 ≤
      ∑' n : ℕ, w n * (∑ j : Fin m, ‖TauCeti.hardyBasis.repr (mulVecHardy X f j) n‖ ^ 2) := by
  have hα_sum : HasSum
      (fun n : ℕ ↦ ∑ j : Fin m, ‖TauCeti.hardyBasis.repr (mulVecHardy X f j) n‖ ^ 2)
      (‖f‖ ^ 2) := by
    rw [← sum_norm_sq_mulVecHardy hX f]
    exact hasSum_sum fun j _ ↦ parseval_hardySpace (mulVecHardy X f j)
  have habel := hasSum_abel_of_majorized
    (fun n ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    (fun n ↦ sq_nonneg _)
    hα_sum (parseval_hardySpace f) (spectral_majorization_partial hX f)
    hw_nonneg hw_mono hA_sum hb_sum
  have hnonneg := habel.nonneg fun N ↦
    mul_nonneg (sub_nonneg.mpr (hw_mono (Nat.le_succ N))) (by
      rw [Finset.sum_sub_distrib, sub_nonneg]
      exact spectral_majorization_partial hX f N)
  linarith

/-- Equality case of monotone-weighted Hardy spectral majorization: if equality holds in the
`w`-weighted majorization inequality, then the partial sums up to `N` coincide at every strict
increase step `w N < w (N + 1)`. -/
theorem spectral_majorization_eq_partial {m : ℕ} {X : Fin m → TauCeti.hardyMultiplierAlgebra}
    (hX : IsColumnInnerMultiplier X) (f : TauCeti.HardySpace) {w : ℕ → ℝ}
    (hw_nonneg : ∀ n, 0 ≤ w n) (hw_mono : Monotone w)
    (hA_sum : Summable (fun n : ℕ ↦
      w n * ∑ j : Fin m, ‖TauCeti.hardyBasis.repr (mulVecHardy X f j) n‖ ^ 2))
    (hb_sum : Summable (fun n : ℕ ↦ w n * ‖TauCeti.hardyBasis.repr f n‖ ^ 2))
    (heq : ∑' n : ℕ, w n * (∑ j : Fin m, ‖TauCeti.hardyBasis.repr (mulVecHardy X f j) n‖ ^ 2) =
      ∑' n : ℕ, w n * ‖TauCeti.hardyBasis.repr f n‖ ^ 2)
    {N : ℕ} (hwN : w N < w (N + 1)) :
    ∑ n ∈ Finset.range (N + 1),
        (∑ j : Fin m, ‖TauCeti.hardyBasis.repr (mulVecHardy X f j) n‖ ^ 2) =
      ∑ n ∈ Finset.range (N + 1), ‖TauCeti.hardyBasis.repr f n‖ ^ 2 := by
  have hα_sum : HasSum
      (fun n : ℕ ↦ ∑ j : Fin m, ‖TauCeti.hardyBasis.repr (mulVecHardy X f j) n‖ ^ 2)
      (‖f‖ ^ 2) := by
    rw [← sum_norm_sq_mulVecHardy hX f]
    exact hasSum_sum fun j _ ↦ parseval_hardySpace (mulVecHardy X f j)
  have habel := hasSum_abel_of_majorized
    (fun n ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    (fun n ↦ sq_nonneg _)
    hα_sum (parseval_hardySpace f) (spectral_majorization_partial hX f)
    hw_nonneg hw_mono hA_sum hb_sum
  rw [heq, sub_self] at habel
  let c : ℕ → ℝ := fun k ↦ (w (k + 1) - w k) *
    (∑ n ∈ Finset.range (k + 1),
      (‖TauCeti.hardyBasis.repr f n‖ ^ 2 -
        ∑ j : Fin m, ‖TauCeti.hardyBasis.repr (mulVecHardy X f j) n‖ ^ 2))
  have hc_nonneg : ∀ k, 0 ≤ c k := fun k ↦
    mul_nonneg (sub_nonneg.mpr (hw_mono (Nat.le_succ k))) (by
      rw [Finset.sum_sub_distrib, sub_nonneg]
      exact spectral_majorization_partial hX f k)
  have hcN_eq : c N = 0 := le_antisymm (le_hasSum habel N fun k _ ↦ hc_nonneg k) (hc_nonneg N)
  have hdiff_zero :
      ∑ n ∈ Finset.range (N + 1),
        (‖TauCeti.hardyBasis.repr f n‖ ^ 2 -
          ∑ j : Fin m, ‖TauCeti.hardyBasis.repr (mulVecHardy X f j) n‖ ^ 2) = 0 :=
    (mul_eq_zero.mp hcN_eq).resolve_left (sub_ne_zero.mpr hwN.ne')
  rw [Finset.sum_sub_distrib, sub_eq_zero] at hdiff_zero
  exact hdiff_zero.symm

/-! ### Disk-algebra and $A^\infty(\mathbb{D})$ bridge -/

/-- The `n`-th Taylor coefficient `f^{(n)}(0) / n!` of `f : ℂ → ℂ` at the origin. -/
def taylorCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 / (n.factorial : ℂ)

theorem taylorCoeff_def (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeff f n = iteratedDeriv n f 0 / (n.factorial : ℂ) := by
  rfl

@[simp]
theorem taylorCoeff_zero (f : ℂ → ℂ) : taylorCoeff f 0 = f 0 := by
  simp [taylorCoeff_def]

@[simp]
theorem taylorCoeff_one (f : ℂ → ℂ) : taylorCoeff f 1 = deriv f 0 := by
  simp [taylorCoeff_def]

/-- Coefficients of a formal power series representing `f` around `0` agree with `taylorCoeff f`. -/
private lemma coeff_eq_taylorCoeff_of_hasFPowerSeriesOnBall {f : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p 0 r) (n : ℕ) :
    p.coeff n = taylorCoeff f n := by
  have hfact := hf.factorial_smul (1 : ℂ) n
  have happ : p n (fun _ ↦ (1 : ℂ)) = p.coeff n := by simp
  rw [happ, nsmul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv] at hfact
  rw [taylorCoeff_def, eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero n), mul_comm]
  exact hfact

/-- Power series expansion of a holomorphic function on the open unit disk in terms of
`taylorCoeff`. -/
theorem hasSum_taylorCoeff_mul_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeff f n * z ^ n) (f z) := by
  have hz1 : ‖z‖ < 1 := by simpa using hz
  let R : NNReal := ⟨(‖z‖ + 1) / 2, by positivity⟩
  have hR0 : 0 < R := by
    change (0 : ℝ) < (‖z‖ + 1) / 2
    positivity
  have hR1 : (R : ℝ) < 1 := by
    change (‖z‖ + 1) / 2 < 1
    linarith
  have hzR : z ∈ Metric.eball (0 : ℂ) R := by
    rw [Metric.eball_coe, mem_ball_zero_iff]
    change ‖z‖ < (‖z‖ + 1) / 2
    linarith
  have hps : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 R) 0 R :=
    (hf.mono (closedBall_subset_ball hR1)).hasFPowerSeriesOnBall hR0
  have hsum := hps.hasSum hzR
  rw [zero_add] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [(cauchyPowerSeries f 0 R).apply_eq_pow_smul_coeff,
    coeff_eq_taylorCoeff_of_hasFPowerSeriesOnBall hps n, smul_eq_mul, mul_comm]

/-- Continuous boundary trace of a function continuous on the closed unit disk, parametrized on
`UnitAddCircle`. -/
private def diskBoundaryTrace (f : ℂ → ℂ) (hf_cont : ContinuousOn f (closedBall (0 : ℂ) 1)) :
    C(UnitAddCircle, ℂ) where
  toFun t := f (AddCircle.toCircle t)
  continuous_toFun := hf_cont.comp_continuous
    (continuous_subtype_val.comp AddCircle.continuous_toCircle) fun t ↦ by
      simp [Circle.norm_coe]

/-- Fourier coefficients of `t ↦ f (AddCircle.toCircle t)` expressed as angular integrals over
`0..2π`. -/
private lemma fourierCoeff_toCircle_comp (f : ℂ → ℂ) (m : ℤ) :
    fourierCoeff (fun t : UnitAddCircle ↦ f (AddCircle.toCircle t)) m =
      (2 * π : ℂ)⁻¹ • ∫ θ in (0 : ℝ)..2 * π, circleMap 0 1 θ ^ (-m) • f (circleMap 0 1 θ) := by
  have hfun : (fun t : UnitAddCircle ↦ fourier (-m) t • f (AddCircle.toCircle t)) =
      fun t : UnitAddCircle ↦
        ((1 : ℝ) * (AddCircle.toCircle t : ℂ) + 0) ^ (-m) •
          f ((1 : ℝ) * (AddCircle.toCircle t : ℂ) + 0) := by
    funext t
    rw [fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow]
    simp
  rw [fourierCoeff, hfun,
    AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (fun z : ℂ ↦ z ^ (-m) • f z) 0 1,
    Real.circleAverage_def, ← Complex.coe_smul]
  simp only [circleMap_zero, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Negative Fourier coefficients of the boundary trace vanish when `f` is holomorphic on `ball 0 1`
and continuous on `closedBall 0 1`. -/
private lemma fourierCoeff_diskBoundaryTrace_neg {f : ℂ → ℂ}
    (hf_holo : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_cont : ContinuousOn f (closedBall (0 : ℂ) 1)) {m : ℤ} (hm : m < 0) :
    fourierCoeff (⇑(diskBoundaryTrace f hf_cont)) m = 0 := by
  have hdc : DiffContOnCl ℂ f (ball (0 : ℂ) 1) :=
    ⟨hf_holo, by rwa [closure_ball (0 : ℂ) one_ne_zero]⟩
  change fourierCoeff (fun t : UnitAddCircle ↦ f (AddCircle.toCircle t)) m = 0
  rw [fourierCoeff_toCircle_comp,
    hdc.intervalIntegral_circleMap_zpow_smul_eq_zero zero_lt_one (by omega : 0 < -m), smul_zero]

/-- Nonnegative Fourier coefficients of the boundary trace equal the Taylor coefficients at `0`. -/
private lemma fourierCoeff_diskBoundaryTrace_natCast {f : ℂ → ℂ}
    (hf_holo : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_cont : ContinuousOn f (closedBall (0 : ℂ) 1)) (n : ℕ) :
    fourierCoeff (⇑(diskBoundaryTrace f hf_cont)) (n : ℤ) = taylorCoeff f n := by
  have hdc : DiffContOnCl ℂ f (ball (0 : ℂ) 1) :=
    ⟨hf_holo, by rwa [closure_ball (0 : ℂ) one_ne_zero]⟩
  have hps : HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 (1 : NNReal)) 0 (1 : NNReal) :=
    hdc.hasFPowerSeriesOnBall (by norm_num : (0 : NNReal) < 1)
  change fourierCoeff (fun t : UnitAddCircle ↦ f (AddCircle.toCircle t)) (n : ℤ) = taylorCoeff f n
  rw [fourierCoeff_toCircle_comp, ← TauCeti.coeff_cauchyPowerSeries f 0 one_ne_zero n]
  exact coeff_eq_taylorCoeff_of_hasFPowerSeriesOnBall hps n

/-- Canonical boundary Hardy element associated to a function `f` holomorphic on the open unit disk
and continuous on the closed unit disk. -/
def hardyOfDiskCont (f : ℂ → ℂ) (hf_holo : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_cont : ContinuousOn f (closedBall (0 : ℂ) 1)) : TauCeti.HardySpace :=
  ⟨ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 1)) ℂ (diskBoundaryTrace f hf_cont), by
    rw [TauCeti.mem_hardySubmodule_iff]
    intro m hm
    rw [fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
      (AddCircle.haarAddCircle (T := 1)) (diskBoundaryTrace f hf_cont))]
    exact fourierCoeff_diskBoundaryTrace_neg hf_holo hf_cont hm⟩

theorem hardyOfDiskCont_def (f : ℂ → ℂ) (hf_holo : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_cont : ContinuousOn f (closedBall (0 : ℂ) 1)) :
    (hardyOfDiskCont f hf_holo hf_cont : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 1)) ℂ
        ⟨fun t ↦ f (AddCircle.toCircle t), hf_cont.comp_continuous
          (continuous_subtype_val.comp AddCircle.continuous_toCircle) fun t ↦ by
            simp [Circle.norm_coe]⟩ := by
  rfl

/-- The `n`-th Hardy coordinate of `hardyOfDiskCont f` equals `taylorCoeff f n`. -/
@[simp]
theorem hardyBasis_repr_hardyOfDiskCont (f : ℂ → ℂ)
    (hf_holo : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_cont : ContinuousOn f (closedBall (0 : ℂ) 1)) (n : ℕ) :
    TauCeti.hardyBasis.repr (hardyOfDiskCont f hf_holo hf_cont) n = taylorCoeff f n := by
  rw [TauCeti.hardyBasis_repr]
  change fourierCoeff
    (ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 1)) ℂ (diskBoundaryTrace f hf_cont))
    (n : ℤ) = taylorCoeff f n
  rw [fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
    (AddCircle.haarAddCircle (T := 1)) (diskBoundaryTrace f hf_cont))]
  exact fourierCoeff_diskBoundaryTrace_natCast hf_holo hf_cont n

/-- Canonical bounded analytic multiplier associated to a function `f` holomorphic on the open unit
disk and continuous on the closed unit disk. -/
def multiplierOfDiskCont (f : ℂ → ℂ) (hf_holo : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_cont : ContinuousOn f (closedBall (0 : ℂ) 1)) : TauCeti.hardyMultiplierAlgebra :=
  ⟨ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ (diskBoundaryTrace f hf_cont), by
    rw [TauCeti.mem_hardyMultiplierAlgebra_iff]
    intro m hm
    rw [fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ)
      (AddCircle.haarAddCircle (T := 1)) (diskBoundaryTrace f hf_cont))]
    exact fourierCoeff_diskBoundaryTrace_neg hf_holo hf_cont hm⟩

theorem multiplierOfDiskCont_def (f : ℂ → ℂ) (hf_holo : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_cont : ContinuousOn f (closedBall (0 : ℂ) 1)) :
    (multiplierOfDiskCont f hf_holo hf_cont : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) =
      ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ
        ⟨fun t ↦ f (AddCircle.toCircle t), hf_cont.comp_continuous
          (continuous_subtype_val.comp AddCircle.continuous_toCircle) fun t ↦ by
            simp [Circle.norm_coe]⟩ := by
  rfl

/-- Multiplication of `hardyOfDiskCont g` by `multiplierOfDiskCont f` corresponds to pointwise
multiplication `z ↦ f z * g z` on the closed unit disk. -/
theorem hardyMultiplierHom_multiplierOfDiskCont (f : ℂ → ℂ)
    (hf_holo : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_cont : ContinuousOn f (closedBall (0 : ℂ) 1))
    (g : ℂ → ℂ) (hg_holo : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_cont : ContinuousOn g (closedBall (0 : ℂ) 1)) :
    TauCeti.hardyMultiplierHom (multiplierOfDiskCont f hf_holo hf_cont)
        (hardyOfDiskCont g hg_holo hg_cont) =
      hardyOfDiskCont (fun z ↦ f z * g z) (hf_holo.mul hg_holo) (hf_cont.mul hg_cont) := by
  let μ := AddCircle.haarAddCircle (T := 1)
  apply Subtype.ext
  rw [TauCeti.hardyMultiplierHom_apply,
    TauCeti.coe_toeplitz_apply_of_mem_hardyMultiplierAlgebra
      (multiplierOfDiskCont f hf_holo hf_cont).property]
  apply Lp.ext
  filter_upwards [
    Lp.multiplicationOperator_ae (multiplierOfDiskCont f hf_holo hf_cont : Lp ℂ ∞ μ)
      (hardyOfDiskCont g hg_holo hg_cont : Lp ℂ 2 μ),
    ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ (diskBoundaryTrace f hf_cont),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (diskBoundaryTrace g hg_cont),
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ
      (diskBoundaryTrace (fun z ↦ f z * g z) (hf_cont.mul hg_cont))] with t hmul hf hg hfg
  rw [hmul, smul_eq_mul]
  change (ContinuousMap.toLp ∞ μ ℂ (diskBoundaryTrace f hf_cont)) t *
      (ContinuousMap.toLp 2 μ ℂ (diskBoundaryTrace g hg_cont)) t =
    (ContinuousMap.toLp 2 μ ℂ (diskBoundaryTrace (fun z ↦ f z * g z) (hf_cont.mul hg_cont))) t
  rw [hf, hg, hfg]
  rfl

/-- A disk-algebra tuple `X : ℂ → Fin m → ℂ` taking unit-sphere values on `sphere 0 1` induces a
column inner multiplier. -/
theorem isColumnInnerMultiplier_multiplierOfDiskCont {m : ℕ} {X : ℂ → Fin m → ℂ}
    (hX_holo : ∀ j, DifferentiableOn ℂ (fun z ↦ X z j) (ball (0 : ℂ) 1))
    (hX_cont : ∀ j, ContinuousOn (fun z ↦ X z j) (closedBall (0 : ℂ) 1))
    (hX_unit : ∀ z ∈ sphere (0 : ℂ) 1, ∑ j : Fin m, ‖X z j‖ ^ 2 = 1) :
    IsColumnInnerMultiplier
      (fun j ↦ multiplierOfDiskCont (fun z ↦ X z j) (hX_holo j) (hX_cont j)) := by
  let μ := AddCircle.haarAddCircle (T := 1)
  rw [isColumnInnerMultiplier_iff]
  have hae : ∀ᵐ t ∂μ, ∀ j : Fin m,
      ((multiplierOfDiskCont (fun z ↦ X z j) (hX_holo j) (hX_cont j) : Lp ℂ ∞ μ) t) =
        X (AddCircle.toCircle t) j :=
    ae_all_iff.mpr fun j ↦
      ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ
        (diskBoundaryTrace (fun z ↦ X z j) (hX_cont j))
  filter_upwards [hae] with t ht
  simp_rw [ht]
  exact hX_unit (AddCircle.toCircle t) (by simp [Circle.norm_coe])

/-- Parseval identity for a disk-algebra tuple `X : ℂ → Fin m → ℂ` with Euclidean norm `1` on the
unit circle: the sum over all degrees and components of `‖taylorCoeff (X · j) n‖ ^ 2` equals `1`. -/
theorem tsum_sum_norm_taylorCoeff_sq_eq_one {m : ℕ} {X : ℂ → Fin m → ℂ}
    (hX_holo : ∀ j, DifferentiableOn ℂ (fun z ↦ X z j) (ball (0 : ℂ) 1))
    (hX_cont : ∀ j, ContinuousOn (fun z ↦ X z j) (closedBall (0 : ℂ) 1))
    (hX_unit : ∀ z ∈ sphere (0 : ℂ) 1, ∑ j : Fin m, ‖X z j‖ ^ 2 = 1) :
    ∑' n : ℕ, ∑ j : Fin m, ‖taylorCoeff (fun z ↦ X z j) n‖ ^ 2 = 1 := by
  let Xm : Fin m → TauCeti.hardyMultiplierAlgebra :=
    fun j ↦ multiplierOfDiskCont (fun z ↦ X z j) (hX_holo j) (hX_cont j)
  let e0 : TauCeti.HardySpace :=
    hardyOfDiskCont (fun _ ↦ 1) (differentiableOn_const 1) continuousOn_const
  have he0_norm : ‖e0‖ ^ 2 = 1 := by
    rw [← (parseval_hardySpace e0).tsum_eq, tsum_eq_single 0 fun n hn ↦ by
      simp [e0, taylorCoeff_def, iteratedDeriv_const, hn]]
    simp [e0]
  have hmul_j : ∀ j : Fin m,
      mulVecHardy Xm e0 j = hardyOfDiskCont (fun z ↦ X z j) (hX_holo j) (hX_cont j) := fun j ↦ by
    rw [mulVecHardy_apply, hardyMultiplierHom_multiplierOfDiskCont]
    congr 1
    funext z
    exact mul_one (X z j)
  have hsum : HasSum (fun n : ℕ ↦ ∑ j : Fin m, ‖taylorCoeff (fun z ↦ X z j) n‖ ^ 2) 1 := by
    rw [← he0_norm, ← sum_norm_sq_mulVecHardy
      (isColumnInnerMultiplier_multiplierOfDiskCont hX_holo hX_cont hX_unit) e0]
    refine hasSum_sum fun j _ ↦ ?_
    rw [hmul_j j]
    simpa only [hardyBasis_repr_hardyOfDiskCont] using
      parseval_hardySpace (hardyOfDiskCont (fun z ↦ X z j) (hX_holo j) (hX_cont j))
  exact hsum.tsum_eq

/-- Cauchy-product formula for Taylor coefficients at the origin of the product of two functions
holomorphic on the open unit disk. -/
theorem taylorCoeff_mul {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (n : ℕ) :
    taylorCoeff (fun z ↦ f z * g z) n =
      ∑ k ∈ Finset.range (n + 1), taylorCoeff f k * taylorCoeff g (n - k) := by
  have hf_cd : ContDiffAt ℂ n f 0 :=
    (hf.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hg_cd : ContDiffAt ℂ n g 0 :=
    (hg.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  rw [taylorCoeff_def, iteratedDeriv_fun_mul hf_cd hg_cd, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfact : (n.factorial : ℂ) =
      (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hle).symm
  have hchoose_ne : (n.choose k : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hle).ne'
  have hk_ne : (k.factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero k
  have hnk_ne : ((n - k).factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (n - k)
  rw [taylorCoeff_def, taylorCoeff_def, hfact]
  field_simp

/-- Rapid polynomial decay of Taylor coefficients of a function holomorphic on `ball 0 1` and
smooth ($C^\infty$) up to `closedBall 0 1`. -/
theorem exists_pow_mul_norm_taylorCoeff_le {f : ℂ → ℂ}
    (hf_holo : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_smooth : ContDiffOn ℝ ∞ f (closedBall (0 : ℂ) 1)) (k : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, (n : ℝ) ^ k * ‖taylorCoeff f n‖ ≤ C := by
  let γ : ℝ → ℂ := fun x ↦ Complex.exp (((2 * π * x : ℝ) : ℂ) * Complex.I)
  have hγ_smooth : ContDiff ℝ (k : WithTop ℕ∞) γ :=
    Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
  have hγ_mem : ∀ x : ℝ, γ x ∈ closedBall (0 : ℂ) 1 := fun x ↦ by
    dsimp only [γ]
    rw [mem_closedBall_zero_iff, Complex.norm_exp_ofReal_mul_I]
  have hcomp : ContDiff ℝ k (fun x : ℝ ↦
      (diskBoundaryTrace f hf_smooth.continuousOn) (x : UnitAddCircle)) := by
    have hle : (k : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by exact_mod_cast le_top
    have h := (hf_smooth.of_le hle).comp_contDiff hγ_smooth hγ_mem
    have heq : f ∘ γ = fun x : ℝ ↦
        (diskBoundaryTrace f hf_smooth.continuousOn) (x : UnitAddCircle) := by
      funext x
      simp [diskBoundaryTrace, γ, AddCircle.toCircle_apply_mk]
    rwa [heq] at h
  obtain ⟨C, hC⟩ := TauCeti.exists_abs_pow_mul_norm_fourierCoeff_le (T := 1) hcomp
  refine ⟨C, fun n ↦ ?_⟩
  have hn := hC (n : ℤ)
  rwa [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n),
    fourierCoeff_diskBoundaryTrace_natCast hf_holo hf_smooth.continuousOn n] at hn

/-- Polynomial moments `n ^ k * ‖taylorCoeff f n‖ ^ 2` are summable for every `k : ℕ` whenever `f`
is holomorphic on `ball 0 1` and $C^\infty$ on `closedBall 0 1`. -/
theorem summable_pow_mul_norm_taylorCoeff_sq {f : ℂ → ℂ}
    (hf_holo : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf_smooth : ContDiffOn ℝ ∞ f (closedBall (0 : ℂ) 1)) (k : ℕ) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ k * ‖taylorCoeff f n‖ ^ 2) := by
  obtain ⟨C₁, hC₁⟩ := exists_pow_mul_norm_taylorCoeff_le hf_holo hf_smooth (k + 1)
  obtain ⟨C₂, hC₂⟩ := exists_pow_mul_norm_taylorCoeff_le hf_holo hf_smooth 1
  set M := max C₁ 0 * max C₂ 0
  rw [← summable_nat_add_iff 1]
  have hp : Summable (fun m : ℕ ↦ M * (1 / ((m + 1 : ℕ) : ℝ) ^ 2)) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left M
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hp
  set n := m + 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hb₁ : (n : ℝ) ^ (k + 1) * ‖taylorCoeff f n‖ ≤ max C₁ 0 :=
    (hC₁ n).trans (le_max_left _ _)
  have hb₂ : (n : ℝ) * ‖taylorCoeff f n‖ ≤ max C₂ 0 := by
    simpa only [pow_one] using (hC₂ n).trans (le_max_left _ _)
  have hprod : ((n : ℝ) ^ k * ‖taylorCoeff f n‖ ^ 2) * (n : ℝ) ^ 2 ≤ M := by
    calc
      ((n : ℝ) ^ k * ‖taylorCoeff f n‖ ^ 2) * (n : ℝ) ^ 2
        = ((n : ℝ) ^ (k + 1) * ‖taylorCoeff f n‖) * ((n : ℝ) * ‖taylorCoeff f n‖) := by ring
      _ ≤ max C₁ 0 * max C₂ 0 :=
        mul_le_mul hb₁ hb₂ (by positivity) (le_max_right _ _)
  calc
    (n : ℝ) ^ k * ‖taylorCoeff f n‖ ^ 2
      = (((n : ℝ) ^ k * ‖taylorCoeff f n‖ ^ 2) * (n : ℝ) ^ 2) * (1 / (n : ℝ) ^ 2) := by
        field_simp
    _ ≤ M * (1 / (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hprod (by positivity)

/-! ### Euler-operator Taylor formulas and moment identities -/

/-- The `n`-th Taylor coefficient of the Euler derivative `z ↦ z * deriv f z` is
`n * taylorCoeff f n`. -/
private lemma taylorCoeff_euler {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (n : ℕ) :
    taylorCoeff (fun z ↦ z * deriv f z) n = (n : ℂ) * taylorCoeff f n := by
  rcases n with _ | m
  · simp
  · have hid_cd : ContDiffAt ℂ (m + 1) (fun z : ℂ ↦ z) 0 := contDiffAt_id
    have hdf_cd : ContDiffAt ℂ (m + 1) (deriv f) 0 :=
      ((hf.deriv isOpen_ball).contDiffOn isOpen_ball).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    rw [taylorCoeff_def, iteratedDeriv_fun_mul hid_cd hdf_cd]
    simp_rw [iteratedDeriv_fun_id_zero]
    rw [Finset.sum_eq_single 1 (fun k _ hk ↦ by simp [hk])
      (fun h1 ↦ absurd (Finset.mem_range.mpr (by omega : 1 < m + 2)) h1)]
    simp only [↓reduceIte, Nat.choose_one_right, Nat.cast_add, Nat.cast_one, mul_one,
      Nat.add_sub_cancel, ← iteratedDeriv_succ', taylorCoeff_def]
    rw [mul_div_assoc]

/-- The `n`-th Taylor coefficient of `z ↦ z ^ 2 * iteratedDeriv 2 f z` is
`n * (n - 1) * taylorCoeff f n`. -/
private lemma taylorCoeff_sq_mul_iteratedDeriv_two {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (n : ℕ) :
    taylorCoeff (fun z ↦ z ^ 2 * iteratedDeriv 2 f z) n =
      (n : ℂ) * ((n : ℂ) - 1) * taylorCoeff f n := by
  have hd2_holo : DifferentiableOn ℂ (iteratedDeriv 2 f) (ball (0 : ℂ) 1) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (hf.deriv isOpen_ball).deriv isOpen_ball
  match n with
  | 0 => simp
  | 1 =>
    have hsq_cd : ContDiffAt ℂ 1 (fun z : ℂ ↦ z ^ 2) 0 := contDiffAt_id.pow 2
    have hd2_cd : ContDiffAt ℂ 1 (iteratedDeriv 2 f) 0 :=
      (hd2_holo.contDiffOn isOpen_ball).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    rw [taylorCoeff_def, iteratedDeriv_fun_mul hsq_cd hd2_cd]
    simp_rw [iteratedDeriv_fun_pow_zero]
    rw [Finset.sum_eq_zero fun k hk ↦ by
      have hk2 : k ≠ 2 := by
        have := Finset.mem_range.mp hk
        omega
      simp [hk2]]
    simp
  | m + 2 =>
    have hsq_cd : ContDiffAt ℂ (m + 2) (fun z : ℂ ↦ z ^ 2) 0 := contDiffAt_id.pow 2
    have hd2_cd : ContDiffAt ℂ (m + 2) (iteratedDeriv 2 f) 0 :=
      (hd2_holo.contDiffOn isOpen_ball).contDiffAt
        (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    rw [taylorCoeff_def, iteratedDeriv_fun_mul hsq_cd hd2_cd]
    simp_rw [iteratedDeriv_fun_pow_zero]
    rw [Finset.sum_eq_single 2 (fun k _ hk ↦ by simp [hk])
      (fun h2 ↦ absurd (Finset.mem_range.mpr (by omega : 2 < m + 3)) h2)]
    have hiter : iteratedDeriv m (iteratedDeriv 2 f) 0 = iteratedDeriv (m + 2) f 0 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one,
        ← iteratedDeriv_succ', ← iteratedDeriv_succ']
    have hchoose : ((m + 2).choose 2 : ℂ) * ((2 : ℕ).factorial : ℂ) =
        ((m + 2 : ℕ) : ℂ) * (((m + 2 : ℕ) : ℂ) - 1) := by
      have hnat : (m + 2).choose 2 * 2 = (m + 2) * (m + 1) :=
        Nat.choose_two_right (m + 2) ▸ Nat.div_mul_cancel (even_iff_two_dvd.mp
          (Nat.even_mul_pred_self (m + 2)))
      have hcast : (((m + 2).choose 2 * 2 : ℕ) : ℂ) = (((m + 2) * (m + 1) : ℕ) : ℂ) :=
        congrArg Nat.cast hnat
      push_cast [Nat.factorial_two] at hcast ⊢
      linear_combination hcast
    simp only [↓reduceIte, Nat.add_sub_cancel_right, hiter, hchoose, taylorCoeff_def]
    push_cast
    ring

/-- Core Hardy-space realization of the exact Euler equation $z^2 (g X_j)'' = a z g' X_j$: both
`Dg` and `D(D - 1)Y_j` define elements of `TauCeti.HardySpace` satisfying
`D(D - 1)Y_j = a • mulVecHardy X_mult Dg j`. -/
private lemma exists_euler_hardy_identity {m : ℕ} {a : ℝ} {g : ℂ → ℂ} {X : ℂ → Fin m → ℂ}
    (hg_holo : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_smooth : ContDiffOn ℝ ∞ g (closedBall (0 : ℂ) 1))
    (hX_holo : ∀ j, DifferentiableOn ℂ (fun z ↦ X z j) (ball (0 : ℂ) 1))
    (hX_smooth : ∀ j, ContDiffOn ℝ ∞ (fun z ↦ X z j) (closedBall (0 : ℂ) 1))
    (hODE : ∀ z ∈ ball (0 : ℂ) 1, ∀ j : Fin m,
      z ^ 2 * iteratedDeriv 2 (fun w ↦ g w * X w j) z = (a : ℂ) * z * deriv g z * X z j) :
    ∃ (Dg : TauCeti.HardySpace) (DD1Y : Fin m → TauCeti.HardySpace),
      (∀ n : ℕ, TauCeti.hardyBasis.repr Dg n = (n : ℂ) * taylorCoeff g n) ∧
      (∀ j : Fin m, ∀ n : ℕ, TauCeti.hardyBasis.repr (DD1Y j) n =
        (n : ℂ) * ((n : ℂ) - 1) * taylorCoeff (fun w ↦ g w * X w j) n) ∧
      (∀ j : Fin m, DD1Y j = (a : ℂ) • mulVecHardy
        (fun i ↦ multiplierOfDiskCont (fun z ↦ X z i) (hX_holo i) (hX_smooth i).continuousOn)
        Dg j) := by
  have hDg_lp : Memℓp (fun n : ℕ ↦ (n : ℂ) * taylorCoeff g n) 2 := by
    refine memℓp_gen ?_
    have h := summable_pow_mul_norm_taylorCoeff_sq hg_holo hg_smooth 2
    refine h.congr fun n ↦ ?_
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_natCast, mul_pow]
  have hDD1Y_lp : ∀ j : Fin m, Memℓp
      (fun n : ℕ ↦ (n : ℂ) * ((n : ℂ) - 1) * taylorCoeff (fun w ↦ g w * X w j) n) 2 := fun j ↦ by
    have hY_holo : DifferentiableOn ℂ (fun w ↦ g w * X w j) (ball (0 : ℂ) 1) :=
      hg_holo.mul (hX_holo j)
    have hY_smooth : ContDiffOn ℝ ∞ (fun w ↦ g w * X w j) (closedBall (0 : ℂ) 1) :=
      hg_smooth.mul (hX_smooth j)
    refine memℓp_gen ?_
    have h4 := summable_pow_mul_norm_taylorCoeff_sq hY_holo hY_smooth 4
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) h4
    rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, norm_mul, Complex.norm_natCast,
      show ‖((n : ℂ) - 1)‖ = |(n : ℝ) - 1| by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
      have habs : |(n : ℝ) - 1| ≤ n := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      calc
        ((n : ℝ) * |(n : ℝ) - 1| * ‖taylorCoeff (fun w ↦ g w * X w j) n‖) ^ 2
          = (n : ℝ) ^ 2 * |(n : ℝ) - 1| ^ 2 * ‖taylorCoeff (fun w ↦ g w * X w j) n‖ ^ 2 := by ring
        _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 * ‖taylorCoeff (fun w ↦ g w * X w j) n‖ ^ 2 := by
          gcongr
        _ = (n : ℝ) ^ 4 * ‖taylorCoeff (fun w ↦ g w * X w j) n‖ ^ 2 := by ring
  let Dg : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm ⟨_, hDg_lp⟩
  let DD1Y : Fin m → TauCeti.HardySpace :=
    fun j ↦ TauCeti.hardyBasis.repr.symm ⟨_, hDD1Y_lp j⟩
  have hDg_repr : ∀ n : ℕ, TauCeti.hardyBasis.repr Dg n = (n : ℂ) * taylorCoeff g n := fun n ↦ by
    simp [Dg]
  have hDD1Y_repr : ∀ j : Fin m, ∀ n : ℕ, TauCeti.hardyBasis.repr (DD1Y j) n =
      (n : ℂ) * ((n : ℂ) - 1) * taylorCoeff (fun w ↦ g w * X w j) n := fun j n ↦ by
    simp [DD1Y]
  refine ⟨Dg, DD1Y, hDg_repr, hDD1Y_repr, fun j ↦ ?_⟩
  apply TauCeti.hardyBasis.repr.injective
  ext n
  rw [hDD1Y_repr j n, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mulVecHardy_apply,
    hardyBasis_repr_hardyMultiplierHom]
  have hfour : ∀ k : ℕ,
      fourierCoeff (multiplierOfDiskCont (fun z ↦ X z j) (hX_holo j)
        (hX_smooth j).continuousOn : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))) (k : ℤ) =
        taylorCoeff (fun z ↦ X z j) k := fun k ↦ by
    change fourierCoeff (ContinuousMap.toLp ∞ (AddCircle.haarAddCircle (T := 1)) ℂ
      (diskBoundaryTrace (fun z ↦ X z j) (hX_smooth j).continuousOn)) (k : ℤ) = _
    rw [fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ)
      (AddCircle.haarAddCircle (T := 1))
      (diskBoundaryTrace (fun z ↦ X z j) (hX_smooth j).continuousOn))]
    exact fourierCoeff_diskBoundaryTrace_natCast (hX_holo j) (hX_smooth j).continuousOn k
  simp_rw [hDg_repr, hfour, ← taylorCoeff_euler hg_holo]
  have hzg_holo : DifferentiableOn ℂ (fun z ↦ z * deriv g z) (ball (0 : ℂ) 1) :=
    differentiableOn_id.mul (hg_holo.deriv isOpen_ball)
  rw [← taylorCoeff_mul hzg_holo (hX_holo j) n]
  have heq_on : EqOn (fun z ↦ z ^ 2 * iteratedDeriv 2 (fun w ↦ g w * X w j) z)
      (fun z ↦ (a : ℂ) * ((z * deriv g z) * X z j)) (ball (0 : ℂ) 1) := fun z hz ↦ by
    simpa only [mul_assoc] using hODE z hz j
  have hcoeff_eq : taylorCoeff (fun z ↦ z ^ 2 * iteratedDeriv 2 (fun w ↦ g w * X w j) z) n =
      (a : ℂ) * taylorCoeff (fun z ↦ (z * deriv g z) * X z j) n := by
    rw [taylorCoeff_def, heq_on.iteratedDeriv_of_isOpen isOpen_ball n (mem_ball_self zero_lt_one),
      iteratedDeriv_const_mul_field, taylorCoeff_def, mul_div_assoc]
  have hY_holo : DifferentiableOn ℂ (fun w ↦ g w * X w j) (ball (0 : ℂ) 1) :=
    hg_holo.mul (hX_holo j)
  rw [← hcoeff_eq, taylorCoeff_sq_mul_iteratedDeriv_two hY_holo n]

/-- **First Hardy moment identity**: for smooth functions `g` and `X` on the closed unit disk,
holomorphic on the open unit disk, with `∑ j, ‖X z j‖ ^ 2 = 1` on the unit circle and
`z ^ 2 * (g * X_j)''(z) = a * z * g'(z) * X_j(z)` on `ball 0 1`, the Taylor coefficients
`b n = taylorCoeff g n` and `A n j = taylorCoeff (g * X_j) n` satisfy
`∑' n, n * (n - 1) * ∑ j, ‖A n j‖ ^ 2 = a * ∑' n, n * ‖b n‖ ^ 2`. -/
theorem first_moment_identity {m : ℕ} {a : ℝ} {g : ℂ → ℂ} {X : ℂ → Fin m → ℂ}
    (hg_holo : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_smooth : ContDiffOn ℝ ∞ g (closedBall (0 : ℂ) 1))
    (hX_holo : ∀ j, DifferentiableOn ℂ (fun z ↦ X z j) (ball (0 : ℂ) 1))
    (hX_smooth : ∀ j, ContDiffOn ℝ ∞ (fun z ↦ X z j) (closedBall (0 : ℂ) 1))
    (hX_unit : ∀ z ∈ sphere (0 : ℂ) 1, ∑ j : Fin m, ‖X z j‖ ^ 2 = 1)
    (hODE : ∀ z ∈ ball (0 : ℂ) 1, ∀ j : Fin m,
      z ^ 2 * iteratedDeriv 2 (fun w ↦ g w * X w j) z = (a : ℂ) * z * deriv g z * X z j) :
    ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) *
        (∑ j : Fin m, ‖taylorCoeff (fun w ↦ g w * X w j) n‖ ^ 2) =
      a * ∑' n : ℕ, (n : ℝ) * ‖taylorCoeff g n‖ ^ 2 := by
  obtain ⟨Dg, DD1Y, hDg_repr, hDD1Y_repr, hDD1Y_eq⟩ :=
    exists_euler_hardy_identity hg_holo hg_smooth hX_holo hX_smooth hODE
  let Xm : Fin m → TauCeti.hardyMultiplierAlgebra :=
    fun j ↦ multiplierOfDiskCont (fun z ↦ X z j) (hX_holo j) (hX_smooth j).continuousOn
  have hXm : IsColumnInnerMultiplier Xm :=
    isColumnInnerMultiplier_multiplierOfDiskCont hX_holo (fun j ↦ (hX_smooth j).continuousOn)
      hX_unit
  let gh : TauCeti.HardySpace := hardyOfDiskCont g hg_holo hg_smooth.continuousOn
  have hY_eq : ∀ j : Fin m,
      mulVecHardy Xm gh j =
        hardyOfDiskCont (fun w ↦ g w * X w j) (hg_holo.mul (hX_holo j))
          (hg_smooth.continuousOn.mul (hX_smooth j).continuousOn) := fun j ↦ by
    rw [mulVecHardy_apply, hardyMultiplierHom_multiplierOfDiskCont]
    congr 1
    funext w
    exact mul_comm (X w j) (g w)
  have hinner_eq : ∑ j : Fin m, inner ℂ (DD1Y j) (mulVecHardy Xm gh j) =
      (a : ℂ) * inner ℂ Dg gh := by
    have hj : ∀ j : Fin m, inner ℂ (DD1Y j) (mulVecHardy Xm gh j) =
        (a : ℂ) * inner ℂ (mulVecHardy Xm Dg j) (mulVecHardy Xm gh j) := fun j ↦ by
      rw [hDD1Y_eq j, inner_smul_left (𝕜 := ℂ) (E := TauCeti.HardySpace), Complex.conj_ofReal]
    simp_rw [hj, ← Finset.mul_sum, sum_inner_mulVecHardy hXm Dg gh]
  have hlhs : ∑ j : Fin m, inner ℂ (DD1Y j) (mulVecHardy Xm gh j) =
      ((∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) *
        (∑ j : Fin m, ‖taylorCoeff (fun w ↦ g w * X w j) n‖ ^ 2) : ℝ) : ℂ) := by
    have hsum_j : ∀ j : Fin m,
        inner ℂ (DD1Y j) (mulVecHardy Xm gh j) =
          ((∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) *
            ‖taylorCoeff (fun w ↦ g w * X w j) n‖ ^ 2 : ℝ) : ℂ) := fun j ↦ by
      rw [inner_eq_tsum_hardyBasis_repr, Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      rw [hDD1Y_repr j n, hY_eq j, hardyBasis_repr_hardyOfDiskCont, map_mul, map_mul, map_sub,
        map_one, Complex.conj_natCast, mul_assoc, Complex.conj_mul']
      push_cast
      ring
    have hsummable_j : ∀ j : Fin m,
        Summable (fun n : ℕ ↦
          (n : ℝ) * ((n : ℝ) - 1) * ‖taylorCoeff (fun w ↦ g w * X w j) n‖ ^ 2) := fun j ↦ by
      have hY_holo : DifferentiableOn ℂ (fun w ↦ g w * X w j) (ball (0 : ℂ) 1) :=
        hg_holo.mul (hX_holo j)
      have hY_smooth : ContDiffOn ℝ ∞ (fun w ↦ g w * X w j) (closedBall (0 : ℂ) 1) :=
        hg_smooth.mul (hX_smooth j)
      have h2 := summable_pow_mul_norm_taylorCoeff_sq hY_holo hY_smooth 2
      have h1 := summable_pow_mul_norm_taylorCoeff_sq hY_holo hY_smooth 1
      refine (h2.sub h1).congr fun n ↦ ?_
      ring
    simp_rw [hsum_j, ← Complex.ofReal_sum,
      ← Summable.tsum_finsetSum fun j _ ↦ hsummable_j j, ← Finset.mul_sum]
  have hrhs : (a : ℂ) * inner ℂ Dg gh =
      ((a * ∑' n : ℕ, (n : ℝ) * ‖taylorCoeff g n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, inner_eq_tsum_hardyBasis_repr, Complex.ofReal_tsum]
    congr 1
    refine tsum_congr fun n ↦ ?_
    rw [hDg_repr n, show TauCeti.hardyBasis.repr gh n = taylorCoeff g n from
      hardyBasis_repr_hardyOfDiskCont g hg_holo hg_smooth.continuousOn n,
      map_mul, Complex.conj_natCast, mul_assoc, Complex.conj_mul']
    push_cast
    ring
  apply Complex.ofReal_injective
  rw [← hlhs, ← hrhs, hinner_eq]

/-- **Second Hardy moment identity**: under the same smooth spinor-outer factorization and exact
Euler ODE `z ^ 2 * (g * X_j)''(z) = a * z * g'(z) * X_j(z)` on `ball 0 1`, the Taylor coefficients
satisfy `∑' n, n ^ 2 * (n - 1) ^ 2 * ∑ j, ‖A n j‖ ^ 2 = a ^ 2 * ∑' n, n ^ 2 * ‖b n‖ ^ 2`. -/
theorem second_moment_identity {m : ℕ} {a : ℝ} {g : ℂ → ℂ} {X : ℂ → Fin m → ℂ}
    (hg_holo : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_smooth : ContDiffOn ℝ ∞ g (closedBall (0 : ℂ) 1))
    (hX_holo : ∀ j, DifferentiableOn ℂ (fun z ↦ X z j) (ball (0 : ℂ) 1))
    (hX_smooth : ∀ j, ContDiffOn ℝ ∞ (fun z ↦ X z j) (closedBall (0 : ℂ) 1))
    (hX_unit : ∀ z ∈ sphere (0 : ℂ) 1, ∑ j : Fin m, ‖X z j‖ ^ 2 = 1)
    (hODE : ∀ z ∈ ball (0 : ℂ) 1, ∀ j : Fin m,
      z ^ 2 * iteratedDeriv 2 (fun w ↦ g w * X w j) z = (a : ℂ) * z * deriv g z * X z j) :
    ∑' n : ℕ, (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 *
        (∑ j : Fin m, ‖taylorCoeff (fun w ↦ g w * X w j) n‖ ^ 2) =
      a ^ 2 * ∑' n : ℕ, (n : ℝ) ^ 2 * ‖taylorCoeff g n‖ ^ 2 := by
  obtain ⟨Dg, DD1Y, hDg_repr, hDD1Y_repr, hDD1Y_eq⟩ :=
    exists_euler_hardy_identity hg_holo hg_smooth hX_holo hX_smooth hODE
  let Xm : Fin m → TauCeti.hardyMultiplierAlgebra :=
    fun j ↦ multiplierOfDiskCont (fun z ↦ X z j) (hX_holo j) (hX_smooth j).continuousOn
  have hXm : IsColumnInnerMultiplier Xm :=
    isColumnInnerMultiplier_multiplierOfDiskCont hX_holo (fun j ↦ (hX_smooth j).continuousOn)
      hX_unit
  have hnorm_eq : ∑ j : Fin m, ‖DD1Y j‖ ^ 2 = a ^ 2 * ‖Dg‖ ^ 2 := by
    have hterm : ∀ j : Fin m, ‖DD1Y j‖ ^ 2 = a ^ 2 * ‖mulVecHardy Xm Dg j‖ ^ 2 := fun j ↦ by
      rw [hDD1Y_eq j, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [sum_norm_sq_mulVecHardy hXm Dg]
  have hlhs : HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 *
      (∑ j : Fin m, ‖taylorCoeff (fun w ↦ g w * X w j) n‖ ^ 2))
      (∑ j : Fin m, ‖DD1Y j‖ ^ 2) := by
    have hj : ∀ j : Fin m, HasSum (fun n : ℕ ↦
        (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 * ‖taylorCoeff (fun w ↦ g w * X w j) n‖ ^ 2)
        (‖DD1Y j‖ ^ 2) := fun j ↦ by
      refine (parseval_hardySpace (DD1Y j)).congr_fun fun n ↦ ?_
      rw [hDD1Y_repr j n, norm_mul, norm_mul, Complex.norm_natCast,
        show ‖((n : ℂ) - 1)‖ = |(n : ℝ) - 1| by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs],
        mul_pow, mul_pow, sq_abs]
    simpa only [Finset.mul_sum] using hasSum_sum fun j _ ↦ hj j
  have hrhs : HasSum (fun n : ℕ ↦ (n : ℝ) ^ 2 * ‖taylorCoeff g n‖ ^ 2) (‖Dg‖ ^ 2) := by
    refine (parseval_hardySpace Dg).congr_fun fun n ↦ ?_
    rw [hDg_repr n, norm_mul, Complex.norm_natCast, mul_pow]
  rw [hlhs.tsum_eq, hrhs.tsum_eq, hnorm_eq]

/-! ### Disk-algebra specializations of Hardy spectral majorization -/

/-- Hardy basis coordinates of `mulVecHardy` applied to `multiplierOfDiskCont X_j` and
`hardyOfDiskCont g` equal the Taylor coefficients of `z ↦ g z * X z j`. -/
private lemma hardyBasis_repr_mulVecHardy_diskCont {m : ℕ} {g : ℂ → ℂ} {X : ℂ → Fin m → ℂ}
    (hg_holo : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_cont : ContinuousOn g (closedBall (0 : ℂ) 1))
    (hX_holo : ∀ j, DifferentiableOn ℂ (fun z ↦ X z j) (ball (0 : ℂ) 1))
    (hX_cont : ∀ j, ContinuousOn (fun z ↦ X z j) (closedBall (0 : ℂ) 1))
    (j : Fin m) (n : ℕ) :
    TauCeti.hardyBasis.repr
        (mulVecHardy (fun i ↦ multiplierOfDiskCont (fun z ↦ X z i) (hX_holo i) (hX_cont i))
          (hardyOfDiskCont g hg_holo hg_cont) j) n =
      taylorCoeff (fun z ↦ g z * X z j) n := by
  rw [mulVecHardy_apply, hardyMultiplierHom_multiplierOfDiskCont, hardyBasis_repr_hardyOfDiskCont]
  congr 1
  funext z
  exact mul_comm (X z j) (g z)

/-- Disk-algebra partial-sum Hardy spectral majorization in terms of `taylorCoeff g` and
`taylorCoeff (fun w ↦ g w * X w j)`. -/
theorem spectral_majorization_partial_disk {m : ℕ} {g : ℂ → ℂ} {X : ℂ → Fin m → ℂ}
    (hg_holo : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_cont : ContinuousOn g (closedBall (0 : ℂ) 1))
    (hX_holo : ∀ j, DifferentiableOn ℂ (fun z ↦ X z j) (ball (0 : ℂ) 1))
    (hX_cont : ∀ j, ContinuousOn (fun z ↦ X z j) (closedBall (0 : ℂ) 1))
    (hX_unit : ∀ z ∈ sphere (0 : ℂ) 1, ∑ j : Fin m, ‖X z j‖ ^ 2 = 1) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1),
        (∑ j : Fin m, ‖taylorCoeff (fun w ↦ g w * X w j) n‖ ^ 2) ≤
      ∑ n ∈ Finset.range (N + 1), ‖taylorCoeff g n‖ ^ 2 := by
  have h := spectral_majorization_partial
    (isColumnInnerMultiplier_multiplierOfDiskCont hX_holo hX_cont hX_unit)
    (hardyOfDiskCont g hg_holo hg_cont) N
  simpa only [hardyBasis_repr_mulVecHardy_diskCont, hardyBasis_repr_hardyOfDiskCont] using h

/-- Disk-algebra monotone-weighted Hardy spectral majorization in terms of `taylorCoeff g` and
`taylorCoeff (fun z ↦ g z * X z j)`. -/
theorem spectral_majorization_weighted_disk {m : ℕ} {g : ℂ → ℂ} {X : ℂ → Fin m → ℂ}
    (hg_holo : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_cont : ContinuousOn g (closedBall (0 : ℂ) 1))
    (hX_holo : ∀ j, DifferentiableOn ℂ (fun z ↦ X z j) (ball (0 : ℂ) 1))
    (hX_cont : ∀ j, ContinuousOn (fun z ↦ X z j) (closedBall (0 : ℂ) 1))
    (hX_unit : ∀ z ∈ sphere (0 : ℂ) 1, ∑ j : Fin m, ‖X z j‖ ^ 2 = 1)
    {w : ℕ → ℝ} (hw_nonneg : ∀ n, 0 ≤ w n) (hw_mono : Monotone w)
    (hA_sum : Summable (fun n : ℕ ↦
      w n * ∑ j : Fin m, ‖taylorCoeff (fun z ↦ g z * X z j) n‖ ^ 2))
    (hb_sum : Summable (fun n : ℕ ↦ w n * ‖taylorCoeff g n‖ ^ 2)) :
    ∑' n : ℕ, w n * ‖taylorCoeff g n‖ ^ 2 ≤
      ∑' n : ℕ, w n * (∑ j : Fin m, ‖taylorCoeff (fun z ↦ g z * X z j) n‖ ^ 2) := by
  have h := spectral_majorization_weighted
    (isColumnInnerMultiplier_multiplierOfDiskCont hX_holo hX_cont hX_unit)
    (hardyOfDiskCont g hg_holo hg_cont) hw_nonneg hw_mono
    (by simpa only [hardyBasis_repr_mulVecHardy_diskCont] using hA_sum)
    (by simpa only [hardyBasis_repr_hardyOfDiskCont] using hb_sum)
  simpa only [hardyBasis_repr_mulVecHardy_diskCont, hardyBasis_repr_hardyOfDiskCont] using h

/-- Equality case of disk-algebra monotone-weighted Hardy spectral majorization: equality in the
`w`-weighted series forces partial-sum equality up to `N` whenever `w N < w (N + 1)`. -/
theorem spectral_majorization_eq_partial_disk {m : ℕ} {g : ℂ → ℂ} {X : ℂ → Fin m → ℂ}
    (hg_holo : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_cont : ContinuousOn g (closedBall (0 : ℂ) 1))
    (hX_holo : ∀ j, DifferentiableOn ℂ (fun z ↦ X z j) (ball (0 : ℂ) 1))
    (hX_cont : ∀ j, ContinuousOn (fun z ↦ X z j) (closedBall (0 : ℂ) 1))
    (hX_unit : ∀ z ∈ sphere (0 : ℂ) 1, ∑ j : Fin m, ‖X z j‖ ^ 2 = 1)
    {w : ℕ → ℝ} (hw_nonneg : ∀ n, 0 ≤ w n) (hw_mono : Monotone w)
    (hA_sum : Summable (fun n : ℕ ↦
      w n * ∑ j : Fin m, ‖taylorCoeff (fun z ↦ g z * X z j) n‖ ^ 2))
    (hb_sum : Summable (fun n : ℕ ↦ w n * ‖taylorCoeff g n‖ ^ 2))
    (heq : ∑' n : ℕ, w n * (∑ j : Fin m, ‖taylorCoeff (fun z ↦ g z * X z j) n‖ ^ 2) =
      ∑' n : ℕ, w n * ‖taylorCoeff g n‖ ^ 2)
    {N : ℕ} (hwN : w N < w (N + 1)) :
    ∑ n ∈ Finset.range (N + 1),
        (∑ j : Fin m, ‖taylorCoeff (fun z ↦ g z * X z j) n‖ ^ 2) =
      ∑ n ∈ Finset.range (N + 1), ‖taylorCoeff g n‖ ^ 2 := by
  have h := spectral_majorization_eq_partial
    (isColumnInnerMultiplier_multiplierOfDiskCont hX_holo hX_cont hX_unit)
    (hardyOfDiskCont g hg_holo hg_cont) hw_nonneg hw_mono
    (by simpa only [hardyBasis_repr_mulVecHardy_diskCont] using hA_sum)
    (by simpa only [hardyBasis_repr_hardyOfDiskCont] using hb_sum)
    (by
      simpa only [hardyBasis_repr_mulVecHardy_diskCont, hardyBasis_repr_hardyOfDiskCont] using heq)
    hwN
  simpa only [hardyBasis_repr_mulVecHardy_diskCont, hardyBasis_repr_hardyOfDiskCont] using h

end Papers.arxiv_2609_12847
