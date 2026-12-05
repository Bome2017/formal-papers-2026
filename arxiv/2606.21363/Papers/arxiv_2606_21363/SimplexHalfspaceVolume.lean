module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicent Ribas, "Zombie Compositions in
   Assembly Algebras and an Upper Bound on the Size of Chemical Space", arXiv:2606.21363,
   https://arxiv.org/abs/2606.21363. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Hyperbolic.Simplex.Divergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Papers.arxiv_2606_21363.PolytopeAsymptotics
public import Papers.arxiv_2606_21363.ZombiePolytope

import PaperLib.Combinatorics.LatticePolytope.NormalizedVolume
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simplex-Halfspace Volume Fractions: Base Cases, Symmetry, and Marginal Reduction

Foundational geometry of the normalized simplex-halfspace volume fraction
`simplexHalfFrac w := Vol(stdSimplexSet k ∩ {u | ∑ w_j baryCoord u j ≤ 0}) / Vol(stdSimplexSet k)`
for `arXiv:2606.21363v1`, proved under standard Lean axioms:

1. Base cases: `1` when all `w_j ≤ 0`, and `0` when all `w_j ≥ 0` with some `w_j₀ > 0`.
2. Permutation invariance under `Equiv.Perm (Fin (k + 1))` via barycentric affine automorphisms.
3. Zero-weight marginal reduction `simplexHalfFrac (Fin.cons 0 w') = simplexHalfFrac w'`,
   proved via exact Ehrhart lattice-point enumeration and Cesàro power-sum convergence.

Varsi's slicing step and linear-time rational dynamic program `varsiDP` are formalized in
`VarsiAlgorithm`.

## Main declarations

* `halfSimplexSet`, `simplexHalfFrac`, `mem_halfSimplexSet`, `simplexHalfFrac_def`.
* `projectedConeSimplex_eq_halfSimplexSet`, `asymptoticZombieFraction_eq_one_sub_simplexHalfFrac`.
* `simplexHalfFrac_of_all_nonpos`, `simplexHalfFrac_of_all_nonneg_exists_pos`.
* `simplexHalfFrac_comp_perm`: invariance under coordinate permutations.
* `simplexHalfFrac_cons_zero`: zero-weight marginal reduction.

## Source correspondence (`skeleton.tex`)

* `\label{thm:zombie}` (2), `\label{cor:zombies-cronin}` (2), `\label{tab:zombie-fractions}`:
  provides the core simplex-halfspace volume ratio `1 - z_∞` for arbitrary `ValenceSchema`
  coefficients.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Pointwise Topology

namespace Papers.arxiv_2606_21363

/-! ### Section 1: Simplex-Halfspace Slices and Base Cases -/

section BaseCases

/-- Simplex slice `{u ∈ stdSimplexSet k | ∑ j, w j * baryCoord u j ≤ 0}`. -/
@[expose] def halfSimplexSet {k : ℕ} (w : Fin (k + 1) → ℝ) : Set (Fin k → ℝ) :=
  {u ∈ TauCeti.Hyperboloid.stdSimplexSet k |
    ∑ j : Fin (k + 1), w j * TauCeti.Hyperboloid.baryCoord u j ≤ 0}

@[simp, grind =]
theorem mem_halfSimplexSet {k : ℕ} {w : Fin (k + 1) → ℝ} {u : Fin k → ℝ} :
    u ∈ halfSimplexSet w ↔
      u ∈ TauCeti.Hyperboloid.stdSimplexSet k ∧
        ∑ j : Fin (k + 1), w j * TauCeti.Hyperboloid.baryCoord u j ≤ 0 := Iff.rfl

/-- Normalized Lebesgue volume fraction `Vol(halfSimplexSet w) / Vol(stdSimplexSet k)`. -/
@[expose] noncomputable def simplexHalfFrac {k : ℕ} (w : Fin (k + 1) → ℝ) : ℝ :=
  MeasureTheory.Measure.real MeasureTheory.volume (halfSimplexSet w) /
    MeasureTheory.Measure.real MeasureTheory.volume (TauCeti.Hyperboloid.stdSimplexSet k)

/-- Definitional unfolding of `simplexHalfFrac`. -/
theorem simplexHalfFrac_def {k : ℕ} (w : Fin (k + 1) → ℝ) :
    simplexHalfFrac w =
      MeasureTheory.Measure.real MeasureTheory.volume (halfSimplexSet w) /
        MeasureTheory.Measure.real MeasureTheory.volume (TauCeti.Hyperboloid.stdSimplexSet k) :=
  rfl

/-- For any `V : ValenceSchema p (n + 1)`,
`projectedConeSimplex V = halfSimplexSet (linearCoeff V)`. -/
theorem projectedConeSimplex_eq_halfSimplexSet {p n : ℕ} (V : ValenceSchema p (n + 1)) :
    projectedConeSimplex V = halfSimplexSet (linearCoeff V) := rfl

/-- `asymptoticZombieFraction V = 1 - simplexHalfFrac (linearCoeff V)`. -/
theorem asymptoticZombieFraction_eq_one_sub_simplexHalfFrac {p n : ℕ}
    (V : ValenceSchema p (n + 1)) :
    asymptoticZombieFraction V = 1 - simplexHalfFrac (linearCoeff V) := rfl

private lemma halfSimplexFun_eq_linear {k : ℕ} (w : Fin (k + 1) → ℝ) (u : Fin k → ℝ) :
    (∑ j : Fin (k + 1), w j * TauCeti.Hyperboloid.baryCoord u j) =
      w 0 + ∑ i : Fin k, (w i.succ - w 0) * u i := by
  rw [Fin.sum_univ_succ, TauCeti.Hyperboloid.baryCoord_zero]
  simp only [TauCeti.Hyperboloid.baryCoord_succ]
  have hsub : w 0 * (1 - ∑ i : Fin k, u i) = w 0 - ∑ i : Fin k, w 0 * u i := by
    rw [mul_sub, mul_one, Finset.mul_sum]
  rw [hsub, sub_add_eq_add_sub, add_sub_assoc, ← Finset.sum_sub_distrib]
  exact congrArg (w 0 + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)

private lemma halfSimplexFun_affine_comb {k : ℕ} (w : Fin (k + 1) → ℝ) {a b : ℝ}
    (hab : a + b = 1) (u v : Fin k → ℝ) :
    (∑ j : Fin (k + 1), w j * TauCeti.Hyperboloid.baryCoord (a • u + b • v) j) =
      a * (∑ j : Fin (k + 1), w j * TauCeti.Hyperboloid.baryCoord u j) +
        b * (∑ j : Fin (k + 1), w j * TauCeti.Hyperboloid.baryCoord v j) := by
  simp only [halfSimplexFun_eq_linear, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hc : a * w 0 + b * w 0 = w 0 := by rw [← add_mul, hab, one_mul]
  calc
    w 0 + ∑ i : Fin k, (w i.succ - w 0) * (a * u i + b * v i)
      = (a * w 0 + b * w 0) +
          ∑ i : Fin k, (a * ((w i.succ - w 0) * u i) + b * ((w i.succ - w 0) * v i)) := by
          rw [hc]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = a * (w 0 + ∑ i : Fin k, (w i.succ - w 0) * u i) +
          b * (w 0 + ∑ i : Fin k, (w i.succ - w 0) * v i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

private lemma continuous_halfSimplexFun {k : ℕ} (w : Fin (k + 1) → ℝ) :
    Continuous (fun u : Fin k → ℝ ↦ ∑ j : Fin (k + 1), w j * TauCeti.Hyperboloid.baryCoord u j) :=
  have := TauCeti.Hyperboloid.continuous_baryCoord k
  by fun_prop

theorem convex_halfSimplexSet {k : ℕ} (w : Fin (k + 1) → ℝ) : Convex ℝ (halfSimplexSet w) := by
  intro u hu v hv a b ha hb hab
  rw [mem_halfSimplexSet] at hu hv ⊢
  refine ⟨convex_stdSimplexSet k hu.1 hv.1 ha hb hab, ?_⟩
  rw [halfSimplexFun_affine_comb w hab]
  calc
    a * (∑ j : Fin (k + 1), w j * TauCeti.Hyperboloid.baryCoord u j) +
        b * (∑ j : Fin (k + 1), w j * TauCeti.Hyperboloid.baryCoord v j) ≤ a * 0 + b * 0 :=
      add_le_add (mul_le_mul_of_nonneg_left hu.2 ha) (mul_le_mul_of_nonneg_left hv.2 hb)
    _ = 0 := by ring

theorem isClosed_halfSimplexSet {k : ℕ} (w : Fin (k + 1) → ℝ) : IsClosed (halfSimplexSet w) :=
  (TauCeti.Hyperboloid.isClosed_stdSimplexSet k).inter
    (isClosed_le (continuous_halfSimplexFun w) continuous_const)

theorem isCompact_halfSimplexSet {k : ℕ} (w : Fin (k + 1) → ℝ) : IsCompact (halfSimplexSet w) :=
  IsCompact.of_isClosed_subset (TauCeti.Hyperboloid.isCompact_stdSimplexSet k)
    (isClosed_halfSimplexSet w) fun _ h ↦ h.1

theorem measurableSet_halfSimplexSet {k : ℕ} (w : Fin (k + 1) → ℝ) :
    MeasurableSet (halfSimplexSet w) :=
  (isClosed_halfSimplexSet w).measurableSet

private lemma volume_real_stdSimplexSet_pos (k : ℕ) :
    0 < MeasureTheory.Measure.real MeasureTheory.volume (TauCeti.Hyperboloid.stdSimplexSet k) := by
  rw [Measure.real_def, TauCeti.Hyperboloid.volume_stdSimplexSet]; positivity

/-- When all weights satisfy `w j ≤ 0`, `simplexHalfFrac w = 1`. -/
theorem simplexHalfFrac_of_all_nonpos {k : ℕ} {w : Fin (k + 1) → ℝ}
    (hle : ∀ j : Fin (k + 1), w j ≤ 0) : simplexHalfFrac w = 1 := by
  have heq : halfSimplexSet w = TauCeti.Hyperboloid.stdSimplexSet k := by
    ext u; rw [mem_halfSimplexSet]
    refine ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, Finset.sum_nonpos fun j _ ↦ ?_⟩⟩
    exact mul_nonpos_of_nonpos_of_nonneg (hle j) (TauCeti.Hyperboloid.baryCoord_nonneg_of_mem hu j)
  rw [simplexHalfFrac_def, heq, div_self (volume_real_stdSimplexSet_pos k).ne']

/-- When all weights satisfy `0 ≤ w j` and at least one weight is strictly positive,
`simplexHalfFrac w = 0`. -/
theorem simplexHalfFrac_of_all_nonneg_exists_pos {k : ℕ} {w : Fin (k + 1) → ℝ}
    (hnn : ∀ j : Fin (k + 1), 0 ≤ w j) (hpos : ∃ j₀ : Fin (k + 1), 0 < w j₀) :
    simplexHalfFrac w = 0 := by
  rcases hpos with ⟨j₀, hj₀⟩
  have hsub : halfSimplexSet w ⊆ {u : Fin k → ℝ | TauCeti.Hyperboloid.baryCoord u j₀ = 0} := by
    intro u hu
    rw [mem_halfSimplexSet] at hu
    have hge : 0 ≤ ∑ j : Fin (k + 1), w j * TauCeti.Hyperboloid.baryCoord u j :=
      Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hnn j) (TauCeti.Hyperboloid.baryCoord_nonneg_of_mem hu.1 j)
    have hsum0 : ∑ j : Fin (k + 1), w j * TauCeti.Hyperboloid.baryCoord u j = 0 :=
      le_antisymm hu.2 hge
    have hterm0 : w j₀ * TauCeti.Hyperboloid.baryCoord u j₀ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hnn j) (TauCeti.Hyperboloid.baryCoord_nonneg_of_mem hu.1 j)).mp
        hsum0 j₀ (Finset.mem_univ j₀)
    exact (mul_eq_zero.mp hterm0).resolve_left hj₀.ne'
  cases k with
  | zero =>
    have hj0 : j₀ = 0 := Fin.eq_zero j₀
    have hemp : halfSimplexSet w = ∅ := Set.eq_empty_of_subset_empty fun u hu ↦ by
      have h0 := hsub hu
      rw [Set.mem_ofPred_eq, hj0, TauCeti.Hyperboloid.baryCoord_zero] at h0
      simp at h0
    rw [simplexHalfFrac_def, hemp, measureReal_empty, zero_div]
  | succ m =>
    have hmeas0 : MeasureTheory.volume
        {u : Fin (m + 1) → ℝ | TauCeti.Hyperboloid.baryCoord u j₀ = 0} = 0 := by
      cases j₀ using Fin.cases with
      | zero =>
        let φ : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun u ↦ ∑ i : Fin (m + 1), u i
            map_add' := fun u v ↦ by simp [Finset.sum_add_distrib]
            map_smul' := fun r u ↦ by simp [Finset.mul_sum] }
        let p0 : Fin (m + 1) → ℝ := Pi.single 0 (1 : ℝ)
        have hp0 : φ p0 = 1 := by simp [φ, p0]
        let A : AffineSubspace ℝ (Fin (m + 1) → ℝ) := AffineSubspace.mk' p0 (LinearMap.ker φ)
        have hAne : A ≠ ⊤ := fun htop ↦ by
          have hm : (0 : Fin (m + 1) → ℝ) ∈ A := by rw [htop]; trivial
          rw [AffineSubspace.mem_mk', vsub_eq_sub, zero_sub, LinearMap.mem_ker, map_neg, hp0] at hm
          norm_num at hm
        refine measure_mono_null (fun u hu ↦ ?_) (Measure.addHaar_affineSubspace volume A hAne)
        rw [Set.mem_ofPred_eq, TauCeti.Hyperboloid.baryCoord_zero] at hu
        change u ∈ A
        rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, hp0]
        change φ u - 1 = 0
        dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk]; linarith
      | succ i₀ =>
        let φ : (Fin (m + 1) → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun u ↦ u i₀
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        let A : AffineSubspace ℝ (Fin (m + 1) → ℝ) := AffineSubspace.mk' 0 (LinearMap.ker φ)
        have hAne : A ≠ ⊤ := fun htop ↦ by
          have hm : Pi.single i₀ (1 : ℝ) ∈ A := by rw [htop]; trivial
          rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, LinearMap.mem_ker] at hm
          dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at hm
          simp at hm
        refine measure_mono_null (fun u hu ↦ ?_) (Measure.addHaar_affineSubspace volume A hAne)
        rw [Set.mem_ofPred_eq, TauCeti.Hyperboloid.baryCoord_succ] at hu
        change u ∈ A
        rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, LinearMap.mem_ker]
        exact hu
    have hvol0 : MeasureTheory.volume (halfSimplexSet w) = 0 := measure_mono_null hsub hmeas0
    rw [simplexHalfFrac_def, Measure.real_def, hvol0, ENNReal.toReal_zero, zero_div]

end BaseCases

/-! ### Section 2: Permutation Invariance via Barycentric Affine Equivalence -/

section PermutationInvariance

private lemma volume_real_affineEquiv_image {k : ℕ} (f : (Fin k → ℝ) ≃ᵃ[ℝ] (Fin k → ℝ))
    (S : Set (Fin k → ℝ)) :
    MeasureTheory.Measure.real MeasureTheory.volume (f '' S) =
      |LinearMap.det (f.linear : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ))| *
        MeasureTheory.Measure.real MeasureTheory.volume S := by
  have hfeq : ∀ u : Fin k → ℝ, f u = f 0 + f.linear u := fun u ↦ by
    have h := f.toAffineMap.linear_apply_vsub u 0
    simp only [AffineEquiv.coe_toAffineMap, vsub_eq_sub, sub_zero] at h
    exact eq_add_of_sub_eq' h.symm
  have himg : f '' S = f 0 +ᵥ (f.linear.symm ⁻¹' S) := by
    ext x; simp only [Set.mem_image, Set.mem_vadd_set, Set.mem_preimage, vadd_eq_add]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨f.linear y, by simpa using hy, hyx ▸ (hfeq y).symm⟩,
      fun ⟨v, hv, hvx⟩ ↦ ⟨f.linear.symm v, hv, by rw [hfeq, LinearEquiv.apply_symm_apply, hvx]⟩⟩
  rw [Measure.real_def, Measure.real_def, himg, measure_vadd,
    Measure.addHaar_preimage_linearEquiv volume f.linear.symm S, LinearEquiv.symm_symm,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

private def baryDiffLin (k : ℕ) : (Fin k → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) where
  toFun u := Fin.cases (-∑ i : Fin k, u i) u
  map_add' u v := funext fun j ↦ by
    cases j using Fin.cases with
    | zero => simp [Finset.sum_add_distrib]; ring
    | succ i => simp
  map_smul' r u := funext fun j ↦ by
    cases j using Fin.cases with
    | zero => simp [Finset.mul_sum]
    | succ i => simp

private lemma baryDiffLin_sum {k : ℕ} (u : Fin k → ℝ) :
    ∑ j : Fin (k + 1), baryDiffLin k u j = 0 := by
  rw [Fin.sum_univ_succ]; simp [baryDiffLin]

private lemma baryCoord_eq_zero_add_baryDiffLin {k : ℕ} (u : Fin k → ℝ) :
    TauCeti.Hyperboloid.baryCoord u =
      TauCeti.Hyperboloid.baryCoord 0 + baryDiffLin k u := by
  ext j; cases j using Fin.cases with
  | zero => simp [baryDiffLin, TauCeti.Hyperboloid.baryCoord_zero, sub_eq_add_neg]
  | succ i => simp [baryDiffLin, TauCeti.Hyperboloid.baryCoord_succ]

private def baryPermFun {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (u : Fin k → ℝ) : Fin k → ℝ :=
  fun i ↦ TauCeti.Hyperboloid.baryCoord u (σ i.succ)

private lemma baryCoord_baryPermFun {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (u : Fin k → ℝ) :
    TauCeti.Hyperboloid.baryCoord (baryPermFun σ u) =
      (TauCeti.Hyperboloid.baryCoord u) ∘ σ := by
  have hsum : ∑ j : Fin (k + 1), TauCeti.Hyperboloid.baryCoord u (σ j) = 1 :=
    (Equiv.sum_comp σ (TauCeti.Hyperboloid.baryCoord u)).trans
      (TauCeti.Hyperboloid.sum_baryCoord u)
  rw [Fin.sum_univ_succ] at hsum
  ext j; cases j using Fin.cases with
  | zero =>
    rw [TauCeti.Hyperboloid.baryCoord_zero]
    simp only [Function.comp_apply, baryPermFun]
    linarith
  | succ i => simp [baryPermFun, TauCeti.Hyperboloid.baryCoord_succ]

private def baryPermLinMap {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun u := fun i ↦ baryDiffLin k u (σ i.succ)
  map_add' u v := funext fun i ↦ by simp [map_add]
  map_smul' r u := funext fun i ↦ by simp [map_smul]

private lemma baryDiffLin_baryPermLinMap {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) (u : Fin k → ℝ) :
    baryDiffLin k (baryPermLinMap σ u) = (baryDiffLin k u) ∘ σ := by
  have hsum : ∑ j : Fin (k + 1), baryDiffLin k u (σ j) = 0 :=
    (Equiv.sum_comp σ (baryDiffLin k u)).trans (baryDiffLin_sum u)
  rw [Fin.sum_univ_succ] at hsum
  ext j; cases j using Fin.cases with
  | zero =>
    change -(∑ i : Fin k, baryDiffLin k u (σ i.succ)) = baryDiffLin k u (σ 0)
    linarith
  | succ i => rfl

private noncomputable def baryPermLinEquiv {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
  LinearEquiv.ofLinearMap (baryPermLinMap σ) (baryPermLinMap σ.symm)
    (LinearMap.ext fun u ↦ funext fun i ↦ by
      change baryDiffLin k (baryPermLinMap σ.symm u) (σ i.succ) = u i
      rw [baryDiffLin_baryPermLinMap]
      simp [baryDiffLin])
    (LinearMap.ext fun u ↦ funext fun i ↦ by
      change baryDiffLin k (baryPermLinMap σ u) (σ.symm i.succ) = u i
      rw [baryDiffLin_baryPermLinMap]
      simp [baryDiffLin])

private noncomputable def baryPermEquiv {k : ℕ} (σ : Equiv.Perm (Fin (k + 1))) :
    (Fin k → ℝ) ≃ᵃ[ℝ] (Fin k → ℝ) where
  toFun := baryPermFun σ
  invFun := baryPermFun σ.symm
  left_inv u := funext fun i ↦ by
    change TauCeti.Hyperboloid.baryCoord (baryPermFun σ u) (σ.symm i.succ) = u i
    rw [baryCoord_baryPermFun]; simp [TauCeti.Hyperboloid.baryCoord_succ]
  right_inv u := funext fun i ↦ by
    change TauCeti.Hyperboloid.baryCoord (baryPermFun σ.symm u) (σ i.succ) = u i
    rw [baryCoord_baryPermFun]; simp [TauCeti.Hyperboloid.baryCoord_succ]
  linear := baryPermLinEquiv σ
  map_vadd' p v := funext fun i ↦ by
    simp only [vadd_eq_add, baryPermLinEquiv,
      LinearEquiv.coe_ofLinearMap, Pi.add_apply]
    change TauCeti.Hyperboloid.baryCoord (v + p) (σ i.succ) =
      baryDiffLin k v (σ i.succ) + TauCeti.Hyperboloid.baryCoord p (σ i.succ)
    rw [baryCoord_eq_zero_add_baryDiffLin (v + p), baryCoord_eq_zero_add_baryDiffLin p,
      map_add]
    simp only [Pi.add_apply]; ring

private lemma mem_stdSimplexSet_of_baryPerm {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    {u : Fin k → ℝ} (hu : u ∈ TauCeti.Hyperboloid.stdSimplexSet k) :
    baryPermFun σ u ∈ TauCeti.Hyperboloid.stdSimplexSet k := by
  rw [TauCeti.Hyperboloid.mem_stdSimplexSet]
  refine ⟨fun i ↦ TauCeti.Hyperboloid.baryCoord_nonneg_of_mem hu (σ i.succ), ?_⟩
  have hsum := TauCeti.Hyperboloid.sum_baryCoord (baryPermFun σ u)
  rw [Fin.sum_univ_succ, baryCoord_baryPermFun] at hsum
  have h0 : 0 ≤ TauCeti.Hyperboloid.baryCoord u (σ 0) :=
    TauCeti.Hyperboloid.baryCoord_nonneg_of_mem hu (σ 0)
  have htail : (∑ i : Fin k, TauCeti.Hyperboloid.baryCoord (baryPermFun σ u) i.succ) =
      ∑ i : Fin k, baryPermFun σ u i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [TauCeti.Hyperboloid.baryCoord_succ]
  have h0eq : TauCeti.Hyperboloid.baryCoord (baryPermFun σ u) 0 =
      TauCeti.Hyperboloid.baryCoord u (σ 0) := by
    rw [baryCoord_baryPermFun]; rfl
  simp only [Function.comp_apply] at hsum
  have hsum' : TauCeti.Hyperboloid.baryCoord u (σ 0) + ∑ i : Fin k, baryPermFun σ u i = 1 := by
    calc
      TauCeti.Hyperboloid.baryCoord u (σ 0) + ∑ i : Fin k, baryPermFun σ u i
        = TauCeti.Hyperboloid.baryCoord u (σ 0) +
            ∑ i : Fin k, TauCeti.Hyperboloid.baryCoord u (σ i.succ) := rfl
      _ = 1 := hsum
  linarith

/-- Permutation invariance: `simplexHalfFrac (w ∘ σ) = simplexHalfFrac w` for every permutation
`σ : Equiv.Perm (Fin (k + 1))`. -/
theorem simplexHalfFrac_comp_perm {k : ℕ} (w : Fin (k + 1) → ℝ)
    (σ : Equiv.Perm (Fin (k + 1))) :
    simplexHalfFrac (w ∘ σ) = simplexHalfFrac w := by
  let f : (Fin k → ℝ) ≃ᵃ[ℝ] (Fin k → ℝ) := baryPermEquiv σ.symm
  have himg_simp : f '' TauCeti.Hyperboloid.stdSimplexSet k =
      TauCeti.Hyperboloid.stdSimplexSet k := by
    ext v; simp only [Set.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact mem_stdSimplexSet_of_baryPerm σ.symm hu
    · intro hv
      refine ⟨f.symm v, mem_stdSimplexSet_of_baryPerm σ hv, f.apply_symm_apply v⟩
  have hvol_det : |LinearMap.det (f.linear : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ))| = 1 := by
    have hvol := volume_real_affineEquiv_image f (TauCeti.Hyperboloid.stdSimplexSet k)
    rw [himg_simp] at hvol
    have hpos := volume_real_stdSimplexSet_pos k
    exact mul_left_cancel₀ hpos.ne' (by linarith)
  have himg_half : f '' halfSimplexSet (w ∘ σ) = halfSimplexSet w := by
    ext v; simp only [Set.mem_image, mem_halfSimplexSet]
    constructor
    · rintro ⟨u, ⟨hu_s, hu_l⟩, rfl⟩
      refine ⟨himg_simp ▸ ⟨u, hu_s, rfl⟩, ?_⟩
      change ∑ j : Fin (k + 1), w j * TauCeti.Hyperboloid.baryCoord (baryPermFun σ.symm u) j ≤ 0
      rw [baryCoord_baryPermFun]
      dsimp only [Function.comp_apply]
      have hsum_eq : (∑ j : Fin (k + 1), w j * TauCeti.Hyperboloid.baryCoord u (σ.symm j)) =
          ∑ j : Fin (k + 1), w (σ j) * TauCeti.Hyperboloid.baryCoord u j := by
        simpa only [Equiv.symm_apply_apply] using
          (Equiv.sum_comp σ fun j ↦ w j * TauCeti.Hyperboloid.baryCoord u (σ.symm j)).symm
      rw [hsum_eq]
      exact hu_l
    · rintro ⟨hv_s, hv_l⟩
      have hv_pre : f.symm v ∈ TauCeti.Hyperboloid.stdSimplexSet k := by
        obtain ⟨u, hu, rfl⟩ := himg_simp ▸ hv_s
        simpa using hu
      refine ⟨f.symm v, ⟨hv_pre, ?_⟩, f.apply_symm_apply v⟩
      change ∑ j : Fin (k + 1), w (σ j) *
          TauCeti.Hyperboloid.baryCoord (baryPermFun σ v) j ≤ 0
      rw [baryCoord_baryPermFun]
      simpa only [Function.comp_apply] using
        (Equiv.sum_comp σ fun j ↦ w j * TauCeti.Hyperboloid.baryCoord v j).trans_le hv_l
  have hvol_half := volume_real_affineEquiv_image f (halfSimplexSet (w ∘ σ))
  rw [himg_half, hvol_det, one_mul] at hvol_half
  rw [simplexHalfFrac_def, simplexHalfFrac_def, hvol_half]

end PermutationInvariance

/-! ### Section 3: Zero-Weight Marginal Reduction via Ehrhart Enumeration -/

section ZeroWeightReduction

private lemma ehrCount_halfSimplexSet_cons_zero {m : ℕ} (w' : Fin (m + 1) → ℝ) (N : ℕ) :
    LatticePolytope.ehrCount (halfSimplexSet (Fin.cons 0 w')) N =
      1 + ∑ s ∈ Finset.Icc 1 N, LatticePolytope.ehrCount (halfSimplexSet w') s := by
  let K := halfSimplexSet (Fin.cons (0 : ℝ) w')
  let Sm := halfSimplexSet w'
  have h0K : (0 : Fin (m + 1) → ℝ) ∈ K := by
    refine ⟨TauCeti.Hyperboloid.zero_mem_stdSimplexSet (m + 1), ?_⟩
    rw [Fin.sum_univ_succ, TauCeti.Hyperboloid.baryCoord_zero]
    simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ]
    exact (Finset.sum_eq_zero fun i _ ↦ by simp [TauCeti.Hyperboloid.baryCoord_succ]).le
  have hK_mem : ∀ {M : ℕ} (hM : 0 < M) {z : Fin (m + 1) → ℤ},
      z ∈ LatticePolytope.latticeSet K M ↔
        (∀ i : Fin (m + 1), 0 ≤ z i) ∧ ∑ i : Fin (m + 1), z i ≤ (M : ℤ) ∧
          ∑ i : Fin (m + 1), w' i * (z i : ℝ) ≤ 0 := fun {M} hM {z} ↦ by
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    rw [LatticePolytope.mem_latticeSet, Set.mem_smul_set]
    constructor
    · rintro ⟨u, ⟨hu_s, hu_l⟩, hMu⟩
      have hz_nn : ∀ i : Fin (m + 1), 0 ≤ z i := fun i ↦ by
        have hi : (M : ℝ) * u i = (z i : ℝ) := congrFun hMu i
        exact_mod_cast (hi ▸ mul_nonneg hMpos.le
          ((TauCeti.Hyperboloid.mem_stdSimplexSet.mp hu_s).1 i) : (0 : ℝ) ≤ (z i : ℝ))
      have hz_sum : ∑ i : Fin (m + 1), z i ≤ (M : ℤ) := by
        have hs : (∑ i : Fin (m + 1), (z i : ℝ)) = (M : ℝ) * ∑ i, u i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ (congrFun hMu i).symm
        have hsle : ((∑ i : Fin (m + 1), z i : ℤ) : ℝ) ≤ (M : ℝ) := by
          rw [Int.cast_sum, hs]
          exact mul_le_of_le_one_right hMpos.le
            (TauCeti.Hyperboloid.mem_stdSimplexSet.mp hu_s).2
        exact_mod_cast hsle
      have hz_lin : ∑ i : Fin (m + 1), w' i * (z i : ℝ) ≤ 0 := by
        rw [Fin.sum_univ_succ] at hu_l
        simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ,
          TauCeti.Hyperboloid.baryCoord_succ] at hu_l
        have heq : (∑ i : Fin (m + 1), w' i * (z i : ℝ)) =
            (M : ℝ) * ∑ i : Fin (m + 1), w' i * u i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi : (M : ℝ) * u i = (z i : ℝ) := congrFun hMu i
          rw [← hi]; ring
        rw [heq]; exact mul_nonpos_of_nonneg_of_nonpos hMpos.le hu_l
      exact ⟨hz_nn, hz_sum, hz_lin⟩
    · rintro ⟨hnn, hsum, hlin⟩
      refine ⟨fun i ↦ (z i : ℝ) / (M : ℝ), ⟨TauCeti.Hyperboloid.mem_stdSimplexSet.mpr
        ⟨fun i ↦ div_nonneg (by exact_mod_cast hnn i) hMpos.le, ?_⟩, ?_⟩,
        funext fun i ↦ ?_⟩
      · rw [← Finset.sum_div, div_le_one hMpos, ← Int.cast_sum]; exact_mod_cast hsum
      · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ,
          TauCeti.Hyperboloid.baryCoord_succ]
        have heq : (∑ i : Fin (m + 1), w' i * ((z i : ℝ) / (M : ℝ))) =
            (∑ i : Fin (m + 1), w' i * (z i : ℝ)) / (M : ℝ) := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [heq]; exact div_nonpos_of_nonpos_of_nonneg hlin hMpos.le
      · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_div_cancel₀ _ hMpos.ne'
  have hS_mem : ∀ {s : ℕ} (hs : 0 < s) {z : Fin (m + 1) → ℤ},
      (∀ i, 0 ≤ z i) → ∑ i, z i = (s : ℤ) →
        ((fun l : Fin m ↦ z l.succ) ∈ LatticePolytope.latticeSet Sm s ↔
          ∑ i : Fin (m + 1), w' i * (z i : ℝ) ≤ 0) := fun {s} hs {z} hnn hsum ↦ by
    have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    let u : Fin m → ℝ := fun l ↦ (z l.succ : ℝ) / (s : ℝ)
    have hu_simp : u ∈ TauCeti.Hyperboloid.stdSimplexSet m := by
      rw [TauCeti.Hyperboloid.mem_stdSimplexSet]
      refine ⟨fun l ↦ div_nonneg (by exact_mod_cast hnn l.succ) hspos.le, ?_⟩
      rw [← Finset.sum_div, div_le_one hspos, ← Int.cast_sum]
      have hle : ∑ l : Fin m, z l.succ ≤ (s : ℤ) := by
        rw [← hsum, Fin.sum_univ_succ]; linarith [hnn 0]
      exact_mod_cast hle
    have hbary : ∀ j : Fin (m + 1), TauCeti.Hyperboloid.baryCoord u j = (z j : ℝ) / (s : ℝ) := by
      intro j; cases j using Fin.cases with
      | zero =>
        rw [TauCeti.Hyperboloid.baryCoord_zero]
        have hsumR : ∑ l : Fin m, u l = ((∑ l : Fin m, z l.succ : ℤ) : ℝ) / (s : ℝ) := by
          simp [u, Finset.sum_div, Int.cast_sum]
        rw [hsumR, one_sub_div hspos.ne']
        congr 1
        have h0 : (s : ℤ) - ∑ l : Fin m, z l.succ = z 0 := by
          rw [← hsum, Fin.sum_univ_succ]; ring
        exact_mod_cast congrArg (Int.cast (R := ℝ)) h0
      | succ l => simp [u, TauCeti.Hyperboloid.baryCoord_succ]
    have hlin_iff : (∑ j : Fin (m + 1), w' j * TauCeti.Hyperboloid.baryCoord u j ≤ 0) ↔
        ∑ j : Fin (m + 1), w' j * (z j : ℝ) ≤ 0 := by
      have heq : (∑ j : Fin (m + 1), w' j * TauCeti.Hyperboloid.baryCoord u j) =
          (∑ j : Fin (m + 1), w' j * (z j : ℝ)) / (s : ℝ) := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hbary j]; ring
      rw [heq]; exact ⟨fun h ↦ by linarith [(div_le_iff₀ hspos).mp h],
        fun h ↦ div_nonpos_of_nonpos_of_nonneg h hspos.le⟩
    rw [LatticePolytope.mem_latticeSet, Set.mem_smul_set]
    constructor
    · rintro ⟨v, ⟨_, hv_l⟩, hsv⟩
      have hvu : v = u := funext fun l ↦ by
        have hl : (s : ℝ) * v l = (z l.succ : ℝ) := congrFun hsv l
        dsimp only [u]; rw [← hl, mul_div_cancel_left₀ _ hspos.ne']
      exact hlin_iff.mp (hvu ▸ hv_l)
    · intro hlin
      exact ⟨u, ⟨hu_simp, hlin_iff.mpr hlin⟩, funext fun l ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, u]; exact mul_div_cancel₀ _ hspos.ne'⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0K' : (halfSimplexSet (Fin.cons (0 : ℝ) w')).Nonempty := ⟨0, h0K⟩
    rw [LatticePolytope.ehrCount_zero h0K']
    simp
  · have hfinK := LatticePolytope.finite_latticeSet_of_isBounded
      ((TauCeti.Hyperboloid.isBounded_stdSimplexSet (m + 1)).subset
        (fun u (hu : u ∈ halfSimplexSet (Fin.cons (0 : ℝ) w')) ↦
          (mem_halfSimplexSet.mp hu).1)) N
    have h0_mem : (0 : Fin (m + 1) → ℤ) ∈ LatticePolytope.latticeSet K N :=
      (hK_mem hN).mpr ⟨fun _ ↦ le_rfl, by simp, by simp⟩
    let LK := hfinK.toFinset
    let LKnz := LK.filter (· ≠ 0)
    have hsplit : LK.card = 1 + LKnz.card := by
      have h0in : (0 : Fin (m + 1) → ℤ) ∈ LK := hfinK.mem_toFinset.mpr h0_mem
      have hu : {0} ∪ LKnz = LK := by
        ext z; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, LKnz]
        exact ⟨fun h ↦ h.elim (fun h0 ↦ h0 ▸ h0in) (·.1),
          fun hz ↦ (eq_or_ne z 0).imp id fun hne ↦ ⟨hz, hne⟩⟩
      have hd : Disjoint ({0} : Finset (Fin (m + 1) → ℤ)) LKnz :=
        Finset.disjoint_singleton_left.mpr (by simp [LKnz])
      rw [← hu, Finset.card_union_of_disjoint hd, Finset.card_singleton]
    have hz'_bounds : ∀ {s : ℕ} (hs : 0 < s) {z' : Fin m → ℤ},
        z' ∈ LatticePolytope.latticeSet Sm s →
          (∀ l : Fin m, 0 ≤ z' l) ∧ ∑ l : Fin m, z' l ≤ (s : ℤ) := fun {s} hs {z'} hz' ↦ by
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
      rcases LatticePolytope.mem_latticeSet.mp hz' with ⟨u, hu, hsu⟩
      have hz'_nn : ∀ l : Fin m, 0 ≤ z' l := fun l ↦ by
        have hl : (s : ℝ) * u l = (z' l : ℝ) := congrFun hsu l
        exact_mod_cast (hl ▸ mul_nonneg hs_pos.le
          ((TauCeti.Hyperboloid.mem_stdSimplexSet.mp hu.1).1 l) : (0 : ℝ) ≤ (z' l : ℝ))
      have hz'_sum : ∑ l : Fin m, z' l ≤ (s : ℤ) := by
        have hl : (∑ l : Fin m, (z' l : ℝ)) = (s : ℝ) * ∑ l, u l := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ (congrFun hsu l).symm
        exact_mod_cast (show ((∑ l : Fin m, z' l : ℤ) : ℝ) ≤ (s : ℝ) by
          rw [Int.cast_sum, hl]
          exact mul_le_of_le_one_right hs_pos.le
            (TauCeti.Hyperboloid.mem_stdSimplexSet.mp hu.1).2)
      exact ⟨hz'_nn, hz'_sum⟩
    have hbij : {z : Fin (m + 1) → ℤ // z ∈ LKnz} ≃
        Σ s : Finset.Icc 1 N, LatticePolytope.latticeSet Sm s.1 :=
      { toFun := fun ⟨z, hz⟩ ↦
          have hz' := Finset.mem_filter.mp hz
          have hzm := (hK_mem hN).mp (hfinK.mem_toFinset.mp hz'.1)
          have hsum_pos : 0 < ∑ i : Fin (m + 1), z i := by
            by_contra hle; push Not at hle
            have hs0 : ∑ i : Fin (m + 1), z i = 0 :=
              le_antisymm hle (Finset.sum_nonneg fun i _ ↦ hzm.1 i)
            exact hz'.2 (funext fun i ↦
              le_antisymm ((Finset.single_le_sum (fun j _ ↦ hzm.1 j) (Finset.mem_univ i)).trans
                hs0.le) (hzm.1 i))
          let s := (∑ i : Fin (m + 1), z i).toNat
          have hs_mem : s ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by
            have : (s : ℤ) = ∑ i : Fin (m + 1), z i := Int.toNat_of_nonneg hsum_pos.le
            omega⟩
          have hs_eq : ∑ i : Fin (m + 1), z i = (s : ℤ) :=
            (Int.toNat_of_nonneg hsum_pos.le).symm
          ⟨⟨s, hs_mem⟩, ⟨fun l ↦ z l.succ,
            (hS_mem (Finset.mem_Icc.mp hs_mem).1 hzm.1 hs_eq).mpr hzm.2.2⟩⟩
        invFun := fun ⟨⟨s, hs⟩, ⟨z', hz'⟩⟩ ↦
          have hs_bd := Finset.mem_Icc.mp hs
          have hz'S := hz'_bounds hs_bd.1 hz'
          let z : Fin (m + 1) → ℤ := Fin.cons ((s : ℤ) - ∑ l : Fin m, z' l) z'
          have hz_nn : ∀ i : Fin (m + 1), 0 ≤ z i := fun i ↦ by
            cases i using Fin.cases with
            | zero => simp only [z, Fin.cons_zero]; omega
            | succ l => simp only [z, Fin.cons_succ]; exact hz'S.1 l
          have hz_sum : ∑ i : Fin (m + 1), z i = (s : ℤ) := by
            rw [Fin.sum_univ_succ]; simp [z]
          have hz_lin : ∑ i : Fin (m + 1), w' i * (z i : ℝ) ≤ 0 :=
            (hS_mem hs_bd.1 hz_nn hz_sum).mp (by simpa [z] using hz')
          have hz_K : z ∈ LK := hfinK.mem_toFinset.mpr ((hK_mem hN).mpr ⟨hz_nn, by omega, hz_lin⟩)
          have hz_ne : z ≠ 0 := fun h0 ↦ by
            have := congrArg (∑ i : Fin (m + 1), · i) h0
            simp only [hz_sum, Pi.zero_apply, Finset.sum_const_zero] at this
            omega
          ⟨z, Finset.mem_filter.mpr ⟨hz_K, hz_ne⟩⟩
        left_inv := fun ⟨z, hz⟩ ↦ Subtype.ext (funext fun i ↦ by
          dsimp only
          cases i using Fin.cases with
          | zero =>
            have hz' := Finset.mem_filter.mp hz
            have hzm := (hK_mem hN).mp (hfinK.mem_toFinset.mp hz'.1)
            have hnn : 0 ≤ ∑ j : Fin (m + 1), z j := Finset.sum_nonneg fun j _ ↦ hzm.1 j
            simp only [Fin.cons_zero]
            rw [Int.toNat_of_nonneg hnn, Fin.sum_univ_succ]; simp
          | succ l => simp)
        right_inv := fun ⟨⟨s, hs⟩, ⟨z', hz'⟩⟩ ↦ by
          dsimp only
          have hs_bd := Finset.mem_Icc.mp hs
          have hz_sum : (∑ i : Fin (m + 1),
              (Fin.cons ((s : ℤ) - ∑ l : Fin m, z' l) z' : Fin (m + 1) → ℤ) i) = (s : ℤ) := by
            rw [Fin.sum_univ_succ]; simp
          have hseq : (∑ i : Fin (m + 1),
              (Fin.cons ((s : ℤ) - ∑ l : Fin m, z' l) z' : Fin (m + 1) → ℤ) i).toNat = s := by
            rw [hz_sum]; exact Int.toNat_natCast s
          exact Sigma.subtype_ext (Subtype.ext hseq) (funext fun l ↦ by simp) }
    have hfinS : ∀ s : ℕ, (LatticePolytope.latticeSet Sm s).Finite := fun s ↦
      LatticePolytope.finite_latticeSet_of_isBounded
        ((TauCeti.Hyperboloid.isBounded_stdSimplexSet m).subset
          (fun u (hu : u ∈ halfSimplexSet w') ↦ (mem_halfSimplexSet.mp hu).1)) s
    rw [LatticePolytope.ehrCount_def,
      Set.ncard_eq_toFinset_card (LatticePolytope.latticeSet K N) hfinK]
    change LK.card = _
    rw [hsplit]
    congr 1
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr hbij,
      @Nat.card_sigma (Finset.Icc 1 N)
        (fun s ↦ ↥(LatticePolytope.latticeSet Sm s.1)) inferInstance
        (fun s ↦ (hfinS s.1).to_subtype),
      Finset.sum_coe_sort (Finset.Icc 1 N)
        (fun s ↦ Nat.card (LatticePolytope.latticeSet Sm s))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Nat.card_coe_set_eq, ← LatticePolytope.ehrCount_def]

private lemma tendsto_sum_Icc_pow_div (m : ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦ (∑ s ∈ Finset.Icc 1 N, (s : ℝ) ^ m) / (N : ℝ) ^ (m + 1))
      Filter.atTop (nhds (1 / ((m : ℝ) + 1))) := by
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  cases m with
  | zero =>
    simp only [Nat.cast_zero, zero_add, div_one]
    refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simp [Nat.card_Icc, div_self hN0]
  | succ d =>
    let C : ℝ := ∑ j ∈ Finset.range (d + 1), ((d + 2).choose j : ℝ)
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg _
    have hpow_diff : ∀ s : ℕ, ((s + 1 : ℝ) ^ (d + 2) - (s : ℝ) ^ (d + 2)) =
        ((d : ℝ) + 2) * (s : ℝ) ^ (d + 1) +
          ∑ j ∈ Finset.range (d + 1), ((d + 2).choose j : ℝ) * (s : ℝ) ^ j := fun s ↦ by
      rw [add_pow (s : ℝ) 1 (d + 2), Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one,
        Nat.choose_succ_self_right, Nat.cast_add]
      ring
    have hsum_err : ∀ N : ℕ, 1 ≤ N →
        0 ≤ ((N + 1 : ℝ) ^ (d + 2) - ((d : ℝ) + 2) * ∑ s ∈ Finset.Icc 1 N, (s : ℝ) ^ (d + 1)) ∧
          ((N + 1 : ℝ) ^ (d + 2) - ((d : ℝ) + 2) * ∑ s ∈ Finset.Icc 1 N, (s : ℝ) ^ (d + 1)) ≤
            ((N : ℝ) + 1) * C * (N : ℝ) ^ d := fun N hN ↦ by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hsum_range : ∑ s ∈ Finset.range (N + 1), (s : ℝ) ^ (d + 1) =
          ∑ s ∈ Finset.Icc 1 N, (s : ℝ) ^ (d + 1) := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N)]
        have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [hIco]; simp
      have htel : ∑ s ∈ Finset.range (N + 1), ((s + 1 : ℝ) ^ (d + 2) - (s : ℝ) ^ (d + 2)) =
          (N + 1 : ℝ) ^ (d + 2) := by
        have h := Finset.sum_range_sub (fun s : ℕ ↦ (s : ℝ) ^ (d + 2)) (N + 1)
        simpa [Nat.cast_add, Nat.cast_one] using h
      have hsum_id : (N + 1 : ℝ) ^ (d + 2) =
          ((d : ℝ) + 2) * ∑ s ∈ Finset.Icc 1 N, (s : ℝ) ^ (d + 1) +
            ∑ s ∈ Finset.range (N + 1),
              ∑ j ∈ Finset.range (d + 1), ((d + 2).choose j : ℝ) * (s : ℝ) ^ j := by
        rw [← htel, Finset.sum_congr rfl fun s _ ↦ hpow_diff s, Finset.sum_add_distrib,
          ← Finset.mul_sum, hsum_range]
      have hdiff_eq : (N + 1 : ℝ) ^ (d + 2) -
          ((d : ℝ) + 2) * ∑ s ∈ Finset.Icc 1 N, (s : ℝ) ^ (d + 1) =
          ∑ s ∈ Finset.range (N + 1),
            ∑ j ∈ Finset.range (d + 1), ((d + 2).choose j : ℝ) * (s : ℝ) ^ j := by
        linarith [hsum_id]
      rw [hdiff_eq]
      refine ⟨Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity, ?_⟩
      have hterm : ∀ s ∈ Finset.range (N + 1),
          (∑ j ∈ Finset.range (d + 1), ((d + 2).choose j : ℝ) * (s : ℝ) ^ j) ≤
            C * (N : ℝ) ^ d := fun s hs ↦ by
        have hsle : (s : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hpow_le : ∀ j ∈ Finset.range (d + 1), (s : ℝ) ^ j ≤ (N : ℝ) ^ d := fun j hj ↦ by
          have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact ((pow_le_pow_left₀ (Nat.cast_nonneg s) hsle j)).trans
            (pow_le_pow_right₀ hN1 hjd)
        calc
          ∑ j ∈ Finset.range (d + 1), ((d + 2).choose j : ℝ) * (s : ℝ) ^ j
            ≤ ∑ j ∈ Finset.range (d + 1), ((d + 2).choose j : ℝ) * (N : ℝ) ^ d :=
                Finset.sum_le_sum fun j hj ↦
                  mul_le_mul_of_nonneg_left (hpow_le j hj) (Nat.cast_nonneg _)
          _ = C * (N : ℝ) ^ d := by rw [← Finset.sum_mul]
      calc
        ∑ s ∈ Finset.range (N + 1),
            ∑ j ∈ Finset.range (d + 1), ((d + 2).choose j : ℝ) * (s : ℝ) ^ j
          ≤ ∑ _s ∈ Finset.range (N + 1), C * (N : ℝ) ^ d := Finset.sum_le_sum hterm
        _ = ((N : ℝ) + 1) * C * (N : ℝ) ^ d := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hmain_lim : Filter.Tendsto
        (fun N : ℕ ↦ ((N + 1 : ℝ) ^ (d + 2)) / (((d : ℝ) + 2) * (N : ℝ) ^ (d + 2)))
        Filter.atTop (nhds (1 / ((d : ℝ) + 2))) := by
      have h1 : Filter.Tendsto (fun N : ℕ ↦ (1 + (N : ℝ)⁻¹) ^ (d + 2) / ((d : ℝ) + 2))
          Filter.atTop (nhds ((1 + (0 : ℝ)) ^ (d + 2) / ((d : ℝ) + 2))) :=
        (((tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).pow
          (d + 2)).div_const _)
      rw [add_zero, one_pow] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have heq : (N + 1 : ℝ) / (N : ℝ) = 1 + (N : ℝ)⁻¹ := by field_simp [hN0]
      rw [← heq, div_pow, div_div, mul_comm ((N : ℝ) ^ (d + 2))]
    have herr_lim : Filter.Tendsto
        (fun N : ℕ ↦ ((N : ℝ) + 1) * C * (N : ℝ) ^ d / (((d : ℝ) + 2) * (N : ℝ) ^ (d + 2)))
        Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto
          (fun N : ℕ ↦ (C / ((d : ℝ) + 2)) * ((N : ℝ)⁻¹ + ((N : ℝ)⁻¹) ^ 2))
          Filter.atTop (nhds ((C / ((d : ℝ) + 2)) * (0 + 0 ^ 2))) :=
        tendsto_const_nhds.mul
          ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).add
            ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).pow 2))
      rw [zero_pow (by decide), add_zero, mul_zero] at h0
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
      have hexp : (N : ℝ) ^ (d + 2) = (N : ℝ) ^ d * (N : ℝ) ^ 2 := by ring
      rw [hexp]; field_simp [hN0, hd2, pow_ne_zero d hN0]
    have hdiff_lim : Filter.Tendsto (fun N : ℕ ↦
        ((N + 1 : ℝ) ^ (d + 2) - ((d : ℝ) + 2) * ∑ s ∈ Finset.Icc 1 N, (s : ℝ) ^ (d + 1)) /
          (((d : ℝ) + 2) * (N : ℝ) ^ (d + 2)))
        Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_lim ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with N hN
        exact div_nonneg (hsum_err N hN).1 (by positivity)
      · filter_upwards [eventually_ge_atTop 1] with N hN
        exact div_le_div_of_nonneg_right (hsum_err N hN).2 (by positivity)
    have hsub := hmain_lim.sub hdiff_lim
    rw [sub_zero, show (1 : ℝ) / ((d : ℝ) + 2) = 1 / (((d + 1 : ℕ) : ℝ) + 1) by
      push_cast; ring] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hd2, pow_ne_zero (d + 2) hN0]
    ring

private lemma tendsto_sum_Icc_cesaro {m : ℕ} {f : ℕ → ℝ} {L : ℝ}
    (hf : Filter.Tendsto (fun s : ℕ ↦ f s / (s : ℝ) ^ m) Filter.atTop (nhds L)) :
    Filter.Tendsto
      (fun N : ℕ ↦ (1 + ∑ s ∈ Finset.Icc 1 N, f s) / (N : ℝ) ^ (m + 1))
      Filter.atTop (nhds (L / ((m : ℝ) + 1))) := by
  have hbase := (tendsto_sum_Icc_pow_div m).const_mul L
  rw [mul_one_div] at hbase
  rw [Metric.tendsto_atTop] at hf hbase ⊢
  intro ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨M₀, hM₀⟩ := hf (δ / 2) (by positivity)
  let M : ℕ := max M₀ 1
  have hM_bound : ∀ s : ℕ, M ≤ s → |f s - L * (s : ℝ) ^ m| ≤ (δ / 2) * (s : ℝ) ^ m := by
    intro s hs
    have hs_pos : 0 < (s : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr (by omega)) m
    have hds := hM₀ s ((le_max_left M₀ 1).trans hs)
    rw [Real.dist_eq] at hds
    have hmul : (f s / (s : ℝ) ^ m - L) * (s : ℝ) ^ m = f s - L * (s : ℝ) ^ m := by
      rw [sub_mul, div_mul_cancel₀ _ hs_pos.ne']
    have heq : |f s - L * (s : ℝ) ^ m| = |f s / (s : ℝ) ^ m - L| * (s : ℝ) ^ m := by
      rw [← hmul, abs_mul, abs_of_pos hs_pos]
    rw [heq]; exact mul_le_mul_of_nonneg_right hds.le hs_pos.le
  obtain ⟨N₁, hN₁⟩ := hbase (ε / 2) (by positivity)
  let Kconst : ℝ := 1 + ∑ s ∈ Finset.Icc 1 (M - 1), |f s - L * (s : ℝ) ^ m|
  have hK_nn : 0 ≤ Kconst :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun s _ ↦ abs_nonneg _)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (Kconst / (δ / 2))
  refine ⟨max M (max N₁ (max N₂ 1)), fun N hN ↦ ?_⟩
  have hNM : M ≤ N := (le_max_left _ _).trans hN
  have hNN1 : N₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNN2 : max N₂ 1 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pow_pos : 0 < (N : ℝ) ^ (m + 1) := pow_pos hN_pos (m + 1)
  have h1N : (1 : ℝ) ≤ (N : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ N))
  have hN_pow1 : (N : ℝ) ≤ (N : ℝ) ^ (m + 1) := by
    rw [pow_succ']; exact le_mul_of_one_le_right hN_pos.le h1N
  have hK_div : Kconst / (N : ℝ) ^ (m + 1) ≤ δ / 2 := by
    have hlt : Kconst / (δ / 2) < (N : ℝ) :=
      hN₂.trans_le (by exact_mod_cast (le_max_left N₂ 1).trans hNN2)
    have hlt2 : Kconst < (δ / 2) * (N : ℝ) := by
      have := (div_lt_iff₀ (by positivity : 0 < δ / 2)).mp hlt; linarith
    exact (div_le_iff₀ hN_pow_pos).mpr
      (hlt2.le.trans (mul_le_mul_of_nonneg_left hN_pow1 (by positivity)))
  have hpow_sum_le : (∑ s ∈ Finset.Icc 1 N, (s : ℝ) ^ m) / (N : ℝ) ^ (m + 1) ≤ 1 := by
    rw [div_le_one hN_pow_pos, pow_succ']
    calc
      ∑ s ∈ Finset.Icc 1 N, (s : ℝ) ^ m
        ≤ ∑ _s ∈ Finset.Icc 1 N, (N : ℝ) ^ m := Finset.sum_le_sum fun s hs ↦
            pow_le_pow_left₀ (Nat.cast_nonneg s)
              (by exact_mod_cast (Finset.mem_Icc.mp hs).2) m
      _ = (N : ℝ) * (N : ℝ) ^ m := by simp [Nat.card_Icc]
  have hsplit_sum : 1 + ∑ s ∈ Finset.Icc 1 N, f s -
      L * ∑ s ∈ Finset.Icc 1 N, (s : ℝ) ^ m =
      1 + (∑ s ∈ Finset.Icc 1 (M - 1), (f s - L * (s : ℝ) ^ m)) +
        ∑ s ∈ Finset.Icc M N, (f s - L * (s : ℝ) ^ m) := by
    have hpart : Finset.Icc 1 N = Finset.Icc 1 (M - 1) ∪ Finset.Icc M N := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (M - 1)) (Finset.Icc M N) :=
      Finset.disjoint_left.mpr fun s h1 h2 ↦ by
        simp only [Finset.mem_Icc] at h1 h2; omega
    rw [Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib, hpart, Finset.sum_union hdisj]
    ring
  have herr_main : |1 + ∑ s ∈ Finset.Icc 1 N, f s - L * ∑ s ∈ Finset.Icc 1 N, (s : ℝ) ^ m| ≤
      Kconst + (δ / 2) * ∑ s ∈ Finset.Icc 1 N, (s : ℝ) ^ m := by
    rw [hsplit_sum]
    have htri := abs_add_le
      (1 + ∑ s ∈ Finset.Icc 1 (M - 1), (f s - L * (s : ℝ) ^ m))
      (∑ s ∈ Finset.Icc M N, (f s - L * (s : ℝ) ^ m))
    have h1 : |1 + ∑ s ∈ Finset.Icc 1 (M - 1), (f s - L * (s : ℝ) ^ m)| ≤ Kconst := by
      have hsum_abs : |∑ s ∈ Finset.Icc 1 (M - 1), (f s - L * (s : ℝ) ^ m)| ≤
          ∑ s ∈ Finset.Icc 1 (M - 1), |f s - L * (s : ℝ) ^ m| := Finset.abs_sum_le_sum_abs _ _
      have hadd := abs_add_le (1 : ℝ) (∑ s ∈ Finset.Icc 1 (M - 1), (f s - L * (s : ℝ) ^ m))
      rw [abs_one] at hadd
      dsimp only [Kconst]
      linarith
    have h2 : |∑ s ∈ Finset.Icc M N, (f s - L * (s : ℝ) ^ m)| ≤
        (δ / 2) * ∑ s ∈ Finset.Icc 1 N, (s : ℝ) ^ m := by
      calc
        |∑ s ∈ Finset.Icc M N, (f s - L * (s : ℝ) ^ m)|
          ≤ ∑ s ∈ Finset.Icc M N, |f s - L * (s : ℝ) ^ m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s ∈ Finset.Icc M N, (δ / 2) * (s : ℝ) ^ m :=
              Finset.sum_le_sum fun s hs ↦ hM_bound s (Finset.mem_Icc.mp hs).1
        _ ≤ ∑ s ∈ Finset.Icc 1 N, (δ / 2) * (s : ℝ) ^ m := Finset.sum_le_sum_of_subset_of_nonneg
              (fun s hs ↦ Finset.mem_Icc.mpr ⟨(le_max_right M₀ 1).trans (Finset.mem_Icc.mp hs).1,
                (Finset.mem_Icc.mp hs).2⟩) fun _ _ _ ↦ by positivity
        _ = (δ / 2) * ∑ s ∈ Finset.Icc 1 N, (s : ℝ) ^ m := by rw [← Finset.mul_sum]
    linarith
  have hd1 : dist ((1 + ∑ s ∈ Finset.Icc 1 N, f s) / (N : ℝ) ^ (m + 1))
      (L * (∑ s ∈ Finset.Icc 1 N, (s : ℝ) ^ m) / (N : ℝ) ^ (m + 1)) < ε / 2 := by
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hN_pow_pos, div_lt_iff₀ hN_pow_pos]
    have hd_half : Kconst / (N : ℝ) ^ (m + 1) < δ / 2 := by
      have hlt : Kconst / (δ / 2) < (N : ℝ) :=
        hN₂.trans_le (by exact_mod_cast (le_max_left N₂ 1).trans hNN2)
      have hlt2 : Kconst < (δ / 2) * (N : ℝ) := by
        have := (div_lt_iff₀ (by positivity : 0 < δ / 2)).mp hlt; linarith
      exact (div_lt_iff₀ hN_pow_pos).mpr
        (hlt2.trans_le (mul_le_mul_of_nonneg_left hN_pow1 (by positivity)))
    have hsum_le : ((δ / 2) * ∑ s ∈ Finset.Icc 1 N, (s : ℝ) ^ m) ≤
        (δ / 2) * (N : ℝ) ^ (m + 1) :=
      mul_le_mul_of_nonneg_left ((div_le_one hN_pow_pos).mp hpow_sum_le) (by positivity)
    have hk_lt : Kconst < (δ / 2) * (N : ℝ) ^ (m + 1) := (div_lt_iff₀ hN_pow_pos).mp hd_half
    have h1 : Kconst + (δ / 2) * ∑ s ∈ Finset.Icc 1 N, (s : ℝ) ^ m <
        δ * (N : ℝ) ^ (m + 1) := by linarith
    have h2 : δ * (N : ℝ) ^ (m + 1) = (ε / 2) * (N : ℝ) ^ (m + 1) := rfl
    linarith
  have hd2 := hN₁ N hNN1
  rw [mul_div_assoc] at hd1
  exact (dist_triangle _ (L * ((∑ s ∈ Finset.Icc 1 N, (s : ℝ) ^ m) / (N : ℝ) ^ (m + 1))) _).trans_lt
    (by linarith)

/-- **Zero-weight marginal reduction**: dropping a zero weight reduces dimension by `1` while
preserving `simplexHalfFrac`. -/
theorem simplexHalfFrac_cons_zero {m : ℕ} (w' : Fin (m + 1) → ℝ) :
    simplexHalfFrac (Fin.cons 0 w') = simplexHalfFrac w' := by
  let K := halfSimplexSet (Fin.cons (0 : ℝ) w')
  let Sm := halfSimplexSet w'
  have hK_lim : Filter.Tendsto
      (fun N : ℕ ↦ (LatticePolytope.ehrCount K N : ℝ) / (N : ℝ) ^ (m + 1))
      Filter.atTop (nhds (MeasureTheory.Measure.real MeasureTheory.volume K)) := by
    simpa only [Fintype.card_fin] using LatticePolytope.tendsto_ehrCount_div_pow_volume
      (isCompact_halfSimplexSet (Fin.cons 0 w')) (convex_halfSimplexSet (Fin.cons 0 w'))
  have hSm_lim : Filter.Tendsto
      (fun s : ℕ ↦ (LatticePolytope.ehrCount Sm s : ℝ) / (s : ℝ) ^ m)
      Filter.atTop (nhds (MeasureTheory.Measure.real MeasureTheory.volume Sm)) := by
    simpa only [Fintype.card_fin] using LatticePolytope.tendsto_ehrCount_div_pow_volume
      (isCompact_halfSimplexSet w') (convex_halfSimplexSet w')
  have hces : Filter.Tendsto
      (fun N : ℕ ↦ (LatticePolytope.ehrCount K N : ℝ) / (N : ℝ) ^ (m + 1))
      Filter.atTop
      (nhds (MeasureTheory.Measure.real MeasureTheory.volume Sm / ((m : ℝ) + 1))) :=
    (tendsto_sum_Icc_cesaro hSm_lim).congr fun N ↦ by
      dsimp only [K, Sm]
      rw [ehrCount_halfSimplexSet_cons_zero w' N]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  have hvol_eq : MeasureTheory.Measure.real MeasureTheory.volume K =
      MeasureTheory.Measure.real MeasureTheory.volume Sm / ((m : ℝ) + 1) :=
    tendsto_nhds_unique hK_lim hces
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [simplexHalfFrac_def, simplexHalfFrac_def, hvol_eq]
  dsimp only [Sm]
  simp only [Measure.real_def, TauCeti.Hyperboloid.volume_stdSimplexSet,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hm1_pos.ne', (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne']

end ZeroWeightReduction

end Papers.arxiv_2606_21363
