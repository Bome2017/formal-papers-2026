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

public import PaperLib.Geometry.Convex.DifferenceBody
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Papers.arxiv_2608_28971.Preliminaries

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Product Calculus Rules for Facial Distance and Euclidean Cube Specializations

Calculus rules for the diameter and facial distance of Cartesian products of convex polytopes
under reasonable coordinate-aggregating norms, together with specializations to Euclidean product
polytopes and the symmetric hypercube $[-1, 1]^n$:

- **Reasonable coordinate norms, dual norms, and product normed spaces**: definite and reasonable
  seminorms on $\mathbb{R}^k$ (`IsDefiniteSeminorm`, `IsReasonableSeminorm`), the dual coordinate
  norm $\vertiii{w}^* = \sup_{\vertiii{z} \le 1} \sum_i w_i z_i$ (`dualCoordNorm`,
  `dualCoordSeminorm`), generalized Hölder inequality, biduality, equivalence of reasonableness
  between $\vertiii{\cdot}$ and $\vertiii{\cdot}^*$, concrete $\ell_p$ ($1 \le p \le \infty$) and
  self-dual Euclidean $\ell_2$ coordinate norms (`lpCoordSeminorm`, `euclideanCoordSeminorm`), and
  the canonical normed product space `ProdNormSpace ν E`.
- **Product polytopes, faces, extreme points, and affine dimension**: product sets `prodSet e S`
  along any linear equivalence `e : P ≃ₗ[ℝ] ∀ i : Fin k, E i`, preservation of convex hulls,
  polytopality, extreme points, nonempty faces, converse factorwise decomposition of faces of a
  product polytope, single-coordinate updates into vertex-complements, and additivity of
  `Convex.affineDim`.
- **Product calculus for diameter and facial distance**: exact coordinate-norm formula for the
  diameter of a product polytope (`diam_prodSet`) and exact dual-norm formula for the reciprocal
  facial distance (`inv_facialDistFrom_prodSet`, `facialDistFrom_prodSet`,
  `inv_facialDist_prodSet`, `facialDist_prodSet`).
- **Euclidean products and the $\ell_\infty$ unit ball**: Euclidean ratio identity
  (`diam_div_facialDist_piLp_two`), dimension-root upper-bound propagation across Euclidean
  products (`facialDist_div_diam_piLp_two_le`, `facialDist_div_diam_piLp_two_le_of_affineDim`),
  and exact polytopality, diameter $2\sqrt{n}$, facial distance $2/\sqrt{n}$, and ratio $1/n$ for
  `Convex.symmUnitCube n` (`isPolytope_symmUnitCube`, `diam_symmUnitCube`,
  `facialDist_symmUnitCube`, `facialDist_div_diam_symmUnitCube`).

## Main declarations

- `IsDefiniteSeminorm`, `IsReasonableSeminorm`, `dualCoordNorm`, `dualCoordSeminorm`,
  `isReasonableSeminorm_dualCoordSeminorm_iff`: definite and reasonable coordinate norms on
  `Fin k → ℝ`, dual coordinate norm, and dual reasonableness equivalence.
- `lpCoordSeminorm`, `euclideanCoordSeminorm`, `dualCoordNorm_euclideanCoordSeminorm`,
  `ProdNormSpace`: $\ell_p$ and Euclidean coordinate norms and the composite-norm product space.
- `prodSet`, `isPolytope_prodSet`, `extremePoints_prodSet`, `mem_nonemptyFaces_prodSet`,
  `eq_prodSet_of_mem_nonemptyFaces_prodSet`, `affineDim_prodSet`: product sets, polytopality,
  vertex/face decompositions, and affine-dimension additivity.
- `diam_prodSet`, `inv_facialDistFrom_prodSet`, `facialDistFrom_prodSet`, `inv_facialDist_prodSet`,
  `facialDist_prodSet`: product diameter and facial distance formulas.
- `diam_div_facialDist_piLp_two`, `facialDist_div_diam_piLp_two_le`,
  `facialDist_div_diam_piLp_two_le_of_affineDim`, `isPolytope_symmUnitCube`, `diam_symmUnitCube`,
  `facialDist_symmUnitCube`, `facialDist_div_diam_symmUnitCube`: Euclidean product ratio bounds and
  exact evaluations for the symmetric unit cube $[-1, 1]^n$.

## Source correspondence

`arxiv.tex` (`arXiv:2608.28971v1`, formalized under standard Lean
axioms):
- Section 3 (, lines 128–141): `IsDefiniteSeminorm`, `IsReasonableSeminorm`,
  `dualCoordNorm`, `dualCoordSeminorm`, `isReasonableSeminorm_dualCoordSeminorm_iff`,
  `lpCoordSeminorm`, `euclideanCoordSeminorm`, `ProdNormSpace`.
- Section 3, Theorem 3.1 (, lines 146–150, 207–302):
  `inv_facialDistFrom_prodSet`, `one_div_facialDistFrom_prodSet`, `facialDistFrom_prodSet`,
  `inv_facialDist_prodSet`, `facialDist_prodSet`, `inv_facialDistFrom_prodNormSpace`,
  `facialDist_prodNormSpace`.
- Section 3, Proposition 3.2 (, lines 155–172): `diam_prodSet`,
  `diam_prodNormSpace`.
- Section 6, Example 6.3 ($\ell_\infty$ unit ball, lines 529–540) and Section 7 (line 615):
  `isPolytope_symmUnitCube`, `diam_symmUnitCube`, `facialDist_symmUnitCube`,
  `facialDist_div_diam_symmUnitCube`.
- Section 7, Proposition 7.3 (lines 703–723): `affineDim_prodSet`,
  `diam_div_facialDist_piLp_two`, `facialDist_div_diam_piLp_two_le`,
  `facialDist_div_diam_piLp_two_le_of_affineDim`.

## Formalization Notes

None. Routine non-degeneracy conditions (`[NeZero k]` for nonempty factor indexing and
`F i ⊂ C i ∨ (C i).Nontrivial`, in particular `(C i).Nontrivial`) are stated explicitly so that
every factor facial distance $\Phi(F_i, \mathcal{C}_i)$ and the product facial distance
$\Phi(F, \mathcal{C})$ range over nonempty collections of proper faces and are strictly positive.
-/

public section

open Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2608_28971

/-! ### Reasonable coordinate norms, dual norms, and product normed spaces -/

section CoordNorms

/-- A seminorm `ν` on `Fin k → ℝ` is **definite** (hence a genuine norm) if `ν x = 0` implies
`x = 0`. -/
@[expose] def IsDefiniteSeminorm {k : ℕ} (ν : Seminorm ℝ (Fin k → ℝ)) : Prop :=
  ∀ x : Fin k → ℝ, ν x = 0 → x = 0
theorem isDefiniteSeminorm_def {k : ℕ} (ν : Seminorm ℝ (Fin k → ℝ)) :
    IsDefiniteSeminorm ν = (∀ x : Fin k → ℝ, ν x = 0 → x = 0) := rfl
@[simp, grind =] theorem isDefiniteSeminorm_iff {k : ℕ} {ν : Seminorm ℝ (Fin k → ℝ)} :
    IsDefiniteSeminorm ν ↔ ∀ x : Fin k → ℝ, ν x = 0 → x = 0 := Iff.rfl
theorem IsDefiniteSeminorm.apply_eq_zero_iff {k : ℕ} {ν : Seminorm ℝ (Fin k → ℝ)}
    (hν : IsDefiniteSeminorm ν) {x : Fin k → ℝ} : ν x = 0 ↔ x = 0 :=
  ⟨hν x, fun h ↦ h ▸ map_zero ν⟩
theorem IsDefiniteSeminorm.apply_pos_of_ne_zero {k : ℕ} {ν : Seminorm ℝ (Fin k → ℝ)}
    (hν : IsDefiniteSeminorm ν) {x : Fin k → ℝ} (hx : x ≠ 0) : 0 < ν x :=
  lt_of_le_of_ne (apply_nonneg ν x) fun h ↦ hx (hν x h.symm)

/-- A coordinate seminorm `ν` on `Fin k → ℝ` is **reasonable** (monotonic / absolute) if
`ν x ≤ ν y` whenever `|x i| ≤ |y i|` for every coordinate `i`. -/
@[expose] def IsReasonableSeminorm {k : ℕ} (ν : Seminorm ℝ (Fin k → ℝ)) : Prop :=
  ∀ x y : Fin k → ℝ, (∀ i, |x i| ≤ |y i|) → ν x ≤ ν y
theorem isReasonableSeminorm_def {k : ℕ} (ν : Seminorm ℝ (Fin k → ℝ)) :
    IsReasonableSeminorm ν = (∀ x y : Fin k → ℝ, (∀ i, |x i| ≤ |y i|) → ν x ≤ ν y) := rfl
@[simp, grind =] theorem isReasonableSeminorm_iff {k : ℕ} {ν : Seminorm ℝ (Fin k → ℝ)} :
    IsReasonableSeminorm ν ↔ ∀ x y : Fin k → ℝ, (∀ i, |x i| ≤ |y i|) → ν x ≤ ν y := Iff.rfl
/-- A reasonable seminorm is invariant under taking coordinatewise absolute values. -/
theorem IsReasonableSeminorm.apply_abs_eq {k : ℕ} {ν : Seminorm ℝ (Fin k → ℝ)}
    (hr : IsReasonableSeminorm ν) (x : Fin k → ℝ) : ν (fun i ↦ |x i|) = ν x :=
  le_antisymm (hr _ _ fun i ↦ by simp) (hr _ _ fun i ↦ by simp)
/-- Monotonicity of a reasonable seminorm on coordinatewise nonnegative vectors. -/
theorem IsReasonableSeminorm.mono_nonneg {k : ℕ} {ν : Seminorm ℝ (Fin k → ℝ)}
    (hr : IsReasonableSeminorm ν) {x y : Fin k → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hxy : ∀ i, x i ≤ y i) : ν x ≤ ν y :=
  hr x y fun i ↦ by
    rw [abs_of_nonneg (hx i), abs_of_nonneg ((hx i).trans (hxy i))]; exact hxy i

private lemma seminorm_sum_le {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) (s : Finset ι) (f : ι → E) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add p _ _).trans (add_le_add_right ih _)

private lemma eq_sum_smul_single {k : ℕ} (x : Fin k → ℝ) :
    x = ∑ i : Fin k, x i • Pi.single i (1 : ℝ) := by
  ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne' hij])
    (fun h ↦ False.elim (h (Finset.mem_univ j))), Pi.single_eq_same, mul_one]

private lemma seminorm_le_sum_mul_norm {k : ℕ} (ν : Seminorm ℝ (Fin k → ℝ)) (x : Fin k → ℝ) :
    ν x ≤ (∑ i : Fin k, ν (Pi.single i 1)) * ‖x‖ := by
  calc ν x = ν (∑ i : Fin k, x i • Pi.single i (1 : ℝ)) := congrArg ν (eq_sum_smul_single x)
    _ ≤ ∑ i : Fin k, ν (x i • Pi.single i (1 : ℝ)) := seminorm_sum_le ν _ _
    _ = ∑ i : Fin k, ‖x i‖ * ν (Pi.single i 1) :=
        Finset.sum_congr rfl fun i _ ↦ map_smul_eq_mul ν _ _
    _ ≤ ∑ i : Fin k, ‖x‖ * ν (Pi.single i 1) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (norm_le_pi_norm x i) (apply_nonneg ν _)
    _ = (∑ i : Fin k, ν (Pi.single i 1)) * ‖x‖ := by rw [← Finset.mul_sum, mul_comm]

/-- Every seminorm on `Fin k → ℝ` is continuous with respect to the standard topology. -/
theorem continuous_coordSeminorm {k : ℕ} (ν : Seminorm ℝ (Fin k → ℝ)) : Continuous ν := by
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
  let M : ℝ := ∑ i : Fin k, ν (Pi.single i 1) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ ↦ apply_nonneg ν _) zero_lt_one
  refine ⟨ε / M, div_pos hε hM, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 : |ν y - ν x| ≤ ν (y - x) := by simpa [Real.norm_eq_abs] using ν.norm_sub_map_le_sub y x
  have h2 := seminorm_le_sum_mul_norm ν (y - x)
  have h3 : (∑ i : Fin k, ν (Pi.single i 1)) * ‖y - x‖ ≤ M * dist y x := by
    rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)
  have h4 : M * dist y x < ε := by
    have := mul_lt_mul_of_pos_left hy hM; rwa [mul_div_cancel₀ _ hM.ne'] at this
  linarith

/-- Any definite seminorm on `Fin k → ℝ` dominates a positive multiple of the `ℓ_∞` norm. -/
theorem IsDefiniteSeminorm.exists_pos_mul_norm_le {k : ℕ} {ν : Seminorm ℝ (Fin k → ℝ)}
    (hν : IsDefiniteSeminorm ν) : ∃ c : ℝ, 0 < c ∧ ∀ z : Fin k → ℝ, c * ‖z‖ ≤ ν z := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, zero_lt_one, fun z ↦ by rw [Subsingleton.elim z 0, norm_zero, mul_zero, map_zero]⟩
  · let e₀ : Fin k → ℝ := Pi.single ⟨0, hk⟩ 1
    have he₀_norm : ‖e₀‖ = 1 := le_antisymm
      (pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun i ↦ by
        dsimp [e₀]; by_cases h : i = ⟨0, hk⟩ <;> simp [h])
      (by simpa [e₀] using norm_le_pi_norm e₀ ⟨0, hk⟩)
    obtain ⟨z₀, hz₀S, hz₀min⟩ := (isCompact_sphere (0 : Fin k → ℝ) 1).exists_isMinOn
      ⟨e₀, by simp [he₀_norm]⟩ (continuous_coordSeminorm ν).continuousOn
    have hz₀_ne : z₀ ≠ 0 := fun h ↦ by have := mem_sphere_zero_iff_norm.mp hz₀S; simp [h] at this
    refine ⟨ν z₀, hν.apply_pos_of_ne_zero hz₀_ne, fun z ↦ ?_⟩
    by_cases hz : z = 0
    · simp [hz]
    · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hle : ν z₀ ≤ ν (‖z‖⁻¹ • z) := hz₀min (by simp [norm_smul, inv_mul_cancel₀ hzn.ne'])
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hzn.le)] at hle
      rw [mul_comm]; exact (le_inv_mul_iff₀ hzn).mp hle

/-- The closed unit ball `{z | ν z ≤ 1}` of a definite seminorm on `Fin k → ℝ` is compact. -/
theorem IsDefiniteSeminorm.isCompact_unitBall {k : ℕ} {ν : Seminorm ℝ (Fin k → ℝ)}
    (hν : IsDefiniteSeminorm ν) : IsCompact {z : Fin k → ℝ | ν z ≤ 1} := by
  obtain ⟨c, hc, hbound⟩ := hν.exists_pos_mul_norm_le
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (continuous_coordSeminorm ν) continuous_const)
    (Metric.isBounded_closedBall (x := (0 : Fin k → ℝ)) (r := 1 / c) |>.subset fun z hz ↦ ?_)
  rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hc, mul_comm]
  exact (hbound z).trans hz

private lemma unitBall_nonempty {k : ℕ} (ν : Seminorm ℝ (Fin k → ℝ)) :
    {z : Fin k → ℝ | ν z ≤ 1}.Nonempty := ⟨0, by simp⟩

/-- The **dual coordinate norm** $\vertiii{w}^* = \sup \{ \sum_i w_i z_i \mid \vertiii{z} \le 1 \}$
associated with a seminorm `ν` on `Fin k → ℝ`. -/
@[expose] noncomputable def dualCoordNorm {k : ℕ} (ν : Seminorm ℝ (Fin k → ℝ))
    (w : Fin k → ℝ) : ℝ :=
  sSup ((fun z : Fin k → ℝ ↦ ∑ i, w i * z i) '' {z | ν z ≤ 1})
theorem dualCoordNorm_def {k : ℕ} (ν : Seminorm ℝ (Fin k → ℝ)) (w : Fin k → ℝ) :
    dualCoordNorm ν w = sSup ((fun z : Fin k → ℝ ↦ ∑ i, w i * z i) '' {z | ν z ≤ 1}) := rfl
private lemma continuous_dot_left {k : ℕ} (w : Fin k → ℝ) :
    Continuous (fun z : Fin k → ℝ ↦ ∑ i, w i * z i) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)
private lemma bddAbove_dot_unitBall {k : ℕ} {ν : Seminorm ℝ (Fin k → ℝ)}
    (hν : IsDefiniteSeminorm ν) (w : Fin k → ℝ) :
    BddAbove ((fun z : Fin k → ℝ ↦ ∑ i, w i * z i) '' {z | ν z ≤ 1}) :=
  (hν.isCompact_unitBall.image (continuous_dot_left w)).bddAbove

/-- Compact attainment of `dualCoordNorm ν w` on `{z | ν z ≤ 1}` when `ν` is definite. -/
theorem IsDefiniteSeminorm.exists_mem_unitBall_eq_dualCoordNorm {k : ℕ}
    {ν : Seminorm ℝ (Fin k → ℝ)} (hν : IsDefiniteSeminorm ν) (w : Fin k → ℝ) :
    ∃ z : Fin k → ℝ, ν z ≤ 1 ∧ (∑ i, w i * z i) = dualCoordNorm ν w := by
  have himg_comp := hν.isCompact_unitBall.image (continuous_dot_left w)
  obtain ⟨z, hz, heq⟩ := himg_comp.isClosed.csSup_mem ((unitBall_nonempty ν).image _)
    himg_comp.bddAbove
  exact ⟨z, hz, heq⟩

theorem sum_mul_le_dualCoordNorm_of_le_one {k : ℕ} {ν : Seminorm ℝ (Fin k → ℝ)}
    (hν : IsDefiniteSeminorm ν) (w : Fin k → ℝ) {z : Fin k → ℝ} (hz : ν z ≤ 1) :
    ∑ i, w i * z i ≤ dualCoordNorm ν w :=
  le_csSup (bddAbove_dot_unitBall hν w) ⟨z, hz, rfl⟩

/-- Least-upper-bound characterization of `dualCoordNorm ν w`. -/
theorem dualCoordNorm_le_iff {k : ℕ} {ν : Seminorm ℝ (Fin k → ℝ)}
    (hν : IsDefiniteSeminorm ν) {w : Fin k → ℝ} {C : ℝ} :
    dualCoordNorm ν w ≤ C ↔ ∀ z : Fin k → ℝ, ν z ≤ 1 → ∑ i, w i * z i ≤ C := by
  rw [dualCoordNorm_def, csSup_le_iff (bddAbove_dot_unitBall hν w) ((unitBall_nonempty ν).image _)]
  exact ⟨fun h z hz ↦ h _ ⟨z, hz, rfl⟩, by rintro h _ ⟨z, hz, rfl⟩; exact h z hz⟩

theorem dualCoordNorm_nonneg {k : ℕ} {ν : Seminorm ℝ (Fin k → ℝ)}
    (hν : IsDefiniteSeminorm ν) (w : Fin k → ℝ) : 0 ≤ dualCoordNorm ν w := by
  simpa using sum_mul_le_dualCoordNorm_of_le_one hν w (z := 0) (by simp)
theorem dualCoordNorm_zero {k : ℕ} {ν : Seminorm ℝ (Fin k → ℝ)}
    (hν : IsDefiniteSeminorm ν) : dualCoordNorm ν 0 = 0 :=
  le_antisymm ((dualCoordNorm_le_iff hν).mpr fun _ _ ↦ by simp) (dualCoordNorm_nonneg hν 0)

/-- **Generalized Hölder inequality** for `ν` and `dualCoordNorm ν`: for all `w, z : Fin k → ℝ`,
`∑ i, w i * z i ≤ dualCoordNorm ν w * ν z`. -/
theorem sum_mul_le_dualCoordNorm_mul {k : ℕ} {ν : Seminorm ℝ (Fin k → ℝ)}
    (hν : IsDefiniteSeminorm ν) (w z : Fin k → ℝ) :
    ∑ i, w i * z i ≤ dualCoordNorm ν w * ν z := by
  by_cases hz : z = 0
  · simp [hz]
  · have hpos : 0 < ν z := hν.apply_pos_of_ne_zero hz
    have hunit : ν ((ν z)⁻¹ • z) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hle := sum_mul_le_dualCoordNorm_of_le_one hν w hunit
    have hsum : ∑ i, w i * ((ν z)⁻¹ • z) i = (ν z)⁻¹ * ∑ i, w i * z i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_left_comm]
    rwa [hsum, inv_mul_le_iff₀ hpos, mul_comm] at hle

/-- Bundled `Seminorm ℝ (Fin k → ℝ)` induced by `dualCoordNorm ν` when `ν` is definite. -/
@[expose] noncomputable def dualCoordSeminorm {k : ℕ} (ν : Seminorm ℝ (Fin k → ℝ))
    (hν : IsDefiniteSeminorm ν) : Seminorm ℝ (Fin k → ℝ) :=
  Seminorm.ofSMulLE (dualCoordNorm ν) (dualCoordNorm_zero hν)
    (fun w₁ w₂ ↦ (dualCoordNorm_le_iff hν).mpr fun z hz ↦ by
      rw [show ∑ i, (w₁ + w₂) i * z i = (∑ i, w₁ i * z i) + ∑ i, w₂ i * z i by
        simp [add_mul, Finset.sum_add_distrib]]
      exact add_le_add (sum_mul_le_dualCoordNorm_of_le_one hν w₁ hz)
        (sum_mul_le_dualCoordNorm_of_le_one hν w₂ hz))
    (fun r w ↦ (dualCoordNorm_le_iff hν).mpr fun z hz ↦ by
      let s : ℝ := if 0 ≤ r then 1 else -1
      have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
      have hrs : r = |r| * s := by
        dsimp [s]; split_ifs with hr0
        · rw [abs_of_nonneg hr0, mul_one]
        · rw [abs_of_neg (lt_of_not_ge hr0), mul_neg_one, neg_neg]
      have hsz : ν (s • z) ≤ 1 := by
        rw [map_smul_eq_mul, Real.norm_eq_abs, hs_abs, one_mul]; exact hz
      have hrew : ∑ i, (r • w) i * z i = ‖r‖ * ∑ i, w i * (s • z) i := by
        rw [Real.norm_eq_abs, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul]; conv_lhs => rw [hrs]
        ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (sum_mul_le_dualCoordNorm_of_le_one hν w hsz) (norm_nonneg r))
theorem dualCoordSeminorm_def {k : ℕ} (ν : Seminorm ℝ (Fin k → ℝ))
    (hν : IsDefiniteSeminorm ν) (w : Fin k → ℝ) :
    dualCoordSeminorm ν hν w = dualCoordNorm ν w := rfl

@[simp, grind =]
theorem dualCoordSeminorm_apply {k : ℕ} (ν : Seminorm ℝ (Fin k → ℝ))
    (hν : IsDefiniteSeminorm ν) (w : Fin k → ℝ) :
    dualCoordSeminorm ν hν w = dualCoordNorm ν w := rfl

/-- The dual coordinate seminorm of a definite seminorm is again definite. -/
theorem isDefiniteSeminorm_dualCoordSeminorm {k : ℕ} {ν : Seminorm ℝ (Fin k → ℝ)}
    (hν : IsDefiniteSeminorm ν) : IsDefiniteSeminorm (dualCoordSeminorm ν hν) := by
  intro w hw; rw [dualCoordSeminorm_apply] at hw
  by_contra hw0
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw0
  have hsq_pos : 0 < ∑ i : Fin k, w i * w i := Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (w i))
    ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  have hle := sum_mul_le_dualCoordNorm_mul hν w w
  rw [hw, zero_mul] at hle; linarith

/-- **Biduality** on `Fin k → ℝ`: the dual norm of `dualCoordSeminorm ν hν` recovers `ν`. -/
theorem dualCoordNorm_dualCoordSeminorm {k : ℕ} {ν : Seminorm ℝ (Fin k → ℝ)}
    (hν : IsDefiniteSeminorm ν) (x : Fin k → ℝ) :
    dualCoordNorm (dualCoordSeminorm ν hν) x = ν x := by
  have hν' := isDefiniteSeminorm_dualCoordSeminorm hν
  refine le_antisymm ((dualCoordNorm_le_iff hν').mpr fun w hw ↦ ?_) ?_
  · rw [dualCoordSeminorm_apply] at hw
    calc ∑ i, x i * w i = ∑ i, w i * x i := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ ≤ dualCoordNorm ν w * ν x := sum_mul_le_dualCoordNorm_mul hν w x
      _ ≤ 1 * ν x := mul_le_mul_of_nonneg_right hw (apply_nonneg ν x)
      _ = ν x := one_mul _
  · by_cases hx0 : x = 0
    · simp [hx0, dualCoordNorm_zero hν']
    · have hpos : 0 < ν x := hν.apply_pos_of_ne_zero hx0
      let x₀ : Fin k → ℝ := (ν x)⁻¹ • x
      have hx₀ : ν x₀ = 1 := by
        dsimp [x₀]
        rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      let U : Set (Fin k → ℝ) := {z : Fin k → ℝ | ν z < 1}
      have hU_open : IsOpen U := isOpen_lt (continuous_coordSeminorm ν) continuous_const
      have hU_conv : Convex ℝ U := by simpa [U, ν.ball_zero_eq] using ν.convex_ball 0 1
      obtain ⟨f, u, hfU, hfx₀⟩ := geometric_hahn_banach_open hU_conv hU_open
        (convex_singleton x₀) (Set.disjoint_singleton_right.mpr (by simp [U, hx₀]))
      have hfx₀_pos : 0 < f x₀ :=
        (by simpa using hfU 0 (by simp [U]) : 0 < u).trans_le (hfx₀ x₀ (mem_singleton x₀))
      let g : StrongDual ℝ (Fin k → ℝ) := (f x₀)⁻¹ • f
      let w : Fin k → ℝ := fun i ↦ g (Pi.single i 1)
      have hgz_eq (z : Fin k → ℝ) : g z = ∑ i : Fin k, w i * z i := by
        conv_lhs => rw [eq_sum_smul_single z]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [w, map_smul, smul_eq_mul, mul_comm]
      have hw_le : dualCoordSeminorm ν hν w ≤ 1 := by
        rw [dualCoordSeminorm_apply, dualCoordNorm_le_iff hν]
        intro z hz; rw [← hgz_eq z]
        by_contra hgt; push Not at hgt
        let t : ℝ := 2 / (1 + g z)
        have ht_pos : 0 < t := div_pos zero_lt_two (by linarith)
        have ht_lt1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        have htz_mem : t • z ∈ U := by
          change ν (t • z) < 1; rw [map_smul_eq_mul, Real.norm_of_nonneg ht_pos.le]; nlinarith
        have hgtz : g (t • z) < 1 := by
          dsimp [g]; rw [smul_apply, smul_eq_mul, inv_mul_lt_iff₀ hfx₀_pos, mul_one]
          exact (hfU _ htz_mem).trans_le (hfx₀ x₀ (mem_singleton x₀))
        have hgtz_eq : g (t • z) = 2 * g z / (1 + g z) := by
          rw [map_smul, smul_eq_mul]; dsimp [t]; ring
        have hgt1 : 1 < 2 * g z / (1 + g z) := (one_lt_div (by linarith)).mpr (by linarith)
        linarith
      have hwx : ∑ i, x i * w i = ν x := by
        have hgx₀ : g x₀ = 1 := by
          dsimp [g]; rw [smul_apply, smul_eq_mul, inv_mul_cancel₀ hfx₀_pos.ne']
        calc ∑ i, x i * w i = g x := by
              rw [hgz_eq x]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          _ = ν x * g x₀ := by
              dsimp [x₀]; rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
          _ = ν x := by rw [hgx₀, mul_one]
      exact hwx ▸ sum_mul_le_dualCoordNorm_of_le_one hν' x hw_le

/-- If `ν` is definite and reasonable, its dual seminorm `dualCoordSeminorm ν hν` is reasonable. -/
theorem IsReasonableSeminorm.dualCoordSeminorm {k : ℕ} {ν : Seminorm ℝ (Fin k → ℝ)}
    (hν : IsDefiniteSeminorm ν) (hr : IsReasonableSeminorm ν) :
    IsReasonableSeminorm (dualCoordSeminorm ν hν) := by
  intro u v huv; simp only [dualCoordSeminorm_apply]
  refine (dualCoordNorm_le_iff hν).mpr fun z hz ↦ ?_
  let z' : Fin k → ℝ := fun i ↦ (if 0 ≤ v i then (1 : ℝ) else -1) * |z i|
  have hz'_abs (i : Fin k) : |z' i| = |z i| := by
    dsimp [z']; rw [abs_mul, abs_abs]; split_ifs <;> norm_num
  have hvz' (i : Fin k) : v i * z' i = |v i| * |z i| := by
    dsimp [z']; split_ifs with hv0
    · rw [one_mul, abs_of_nonneg hv0]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hv0), mul_neg, neg_mul]
  calc ∑ i, u i * z i ≤ ∑ i, |u i * z i| := Finset.sum_le_sum fun i _ ↦ le_abs_self _
    _ = ∑ i, |u i| * |z i| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
    _ ≤ ∑ i, |v i| * |z i| :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (huv i) (abs_nonneg _)
    _ = ∑ i, v i * z' i := Finset.sum_congr rfl fun i _ ↦ (hvz' i).symm
    _ ≤ dualCoordNorm ν v :=
        sum_mul_le_dualCoordNorm_of_le_one hν v ((hr z' z fun i ↦ (hz'_abs i).le).trans hz)

/-- A definite coordinate seminorm `ν` is reasonable if and only if its dual seminorm
`dualCoordSeminorm ν hν` is reasonable. -/
theorem isReasonableSeminorm_dualCoordSeminorm_iff {k : ℕ} {ν : Seminorm ℝ (Fin k → ℝ)}
    (hν : IsDefiniteSeminorm ν) :
    IsReasonableSeminorm (dualCoordSeminorm ν hν) ↔ IsReasonableSeminorm ν := by
  refine ⟨fun hrd ↦ ?_, IsReasonableSeminorm.dualCoordSeminorm hν⟩
  have hdd := hrd.dualCoordSeminorm (isDefiniteSeminorm_dualCoordSeminorm hν)
  have heq : dualCoordSeminorm (dualCoordSeminorm ν hν)
      (isDefiniteSeminorm_dualCoordSeminorm hν) = ν := by
    ext x; exact dualCoordNorm_dualCoordSeminorm hν x
  rwa [heq] at hdd

/-- For `[NeZero k]`, a definite reasonable seminorm `ν`, and `w : Fin k → ℝ` with `∀ i, 0 < w i`,
`0 < dualCoordNorm ν w` and there exists a coordinatewise nonnegative vector `z` with
`∑ i, w i * z i = 1` and `ν z = (dualCoordNorm ν w)⁻¹`. -/
theorem exists_nonneg_sum_mul_eq_one_and_apply_eq_inv_dualCoordNorm {k : ℕ} [NeZero k]
    {ν : Seminorm ℝ (Fin k → ℝ)} (hν : IsDefiniteSeminorm ν) (hr : IsReasonableSeminorm ν)
    {w : Fin k → ℝ} (hw : ∀ i, 0 < w i) :
    0 < dualCoordNorm ν w ∧
      ∃ z : Fin k → ℝ, (∀ i, 0 ≤ z i) ∧ (∑ i, w i * z i = 1) ∧
        ν z = (dualCoordNorm ν w)⁻¹ := by
  let i₀ : Fin k := ⟨0, NeZero.pos k⟩
  let e₀ : Fin k → ℝ := Pi.single i₀ 1
  have he₀_pos : 0 < ν e₀ := hν.apply_pos_of_ne_zero fun h ↦ by
    have := congrFun h i₀; simp [e₀] at this
  have hwe₀ : ∑ i, w i * e₀ i = w i₀ := Finset.sum_eq_single i₀
    (fun j _ hj ↦ by simp [e₀, hj]) (fun h ↦ False.elim (h (Finset.mem_univ i₀))) |>.trans
    (by simp [e₀])
  have hd_pos : 0 < dualCoordNorm ν w := pos_of_mul_pos_left
    ((hw i₀).trans_le (hwe₀ ▸ sum_mul_le_dualCoordNorm_mul hν w e₀)) he₀_pos.le
  obtain ⟨z₀, hz₀_le, hz₀_sum⟩ := hν.exists_mem_unitBall_eq_dualCoordNorm w
  let z₁ : Fin k → ℝ := fun i ↦ |z₀ i|
  have hz₁_le : ν z₁ ≤ 1 := (hr.apply_abs_eq z₀).trans_le hz₀_le
  have hz₁_sum : ∑ i, w i * z₁ i = dualCoordNorm ν w := le_antisymm
    (sum_mul_le_dualCoordNorm_of_le_one hν w hz₁_le)
    (hz₀_sum ▸ Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le_abs_self _) (hw i).le)
  have hz₁_norm : ν z₁ = 1 := le_antisymm hz₁_le
    ((le_mul_iff_one_le_right hd_pos).mp (hz₁_sum ▸ sum_mul_le_dualCoordNorm_mul hν w z₁))
  let z : Fin k → ℝ := (dualCoordNorm ν w)⁻¹ • z₁
  refine ⟨hd_pos, z, fun i ↦ mul_nonneg (inv_nonneg.mpr hd_pos.le) (abs_nonneg _), ?_, ?_⟩
  · rw [show ∑ i, w i * z i = (dualCoordNorm ν w)⁻¹ * ∑ i, w i * z₁ i from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [z]; ring,
      hz₁_sum, inv_mul_cancel₀ hd_pos.ne']
  · dsimp [z]
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), hz₁_norm, mul_one]

/-- The **$\ell_p$ coordinate norm** ($1 \le p \le \infty$) on `Fin k → ℝ`, bundled as a
`Seminorm ℝ (Fin k → ℝ)`. -/
@[expose] noncomputable def lpCoordSeminorm (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Seminorm ℝ (Fin k → ℝ) :=
  Seminorm.of (fun x ↦ ‖WithLp.toLp p x‖)
    (fun x y ↦ by rw [WithLp.toLp_add]; exact norm_add_le _ _)
    (fun a x ↦ by rw [WithLp.toLp_smul, norm_smul])
theorem lpCoordSeminorm_def (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Fin k → ℝ) :
    lpCoordSeminorm k p x = ‖WithLp.toLp p x‖ := rfl
@[simp, grind =] theorem lpCoordSeminorm_apply (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : Fin k → ℝ) :
    lpCoordSeminorm k p x = ‖WithLp.toLp p x‖ := rfl

/-- Every $\ell_p$ coordinate norm ($1 \le p \le \infty$) is definite. -/
theorem isDefiniteSeminorm_lpCoordSeminorm (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsDefiniteSeminorm (lpCoordSeminorm k p) := fun x hx ↦ by
  rwa [lpCoordSeminorm_apply, norm_eq_zero, WithLp.toLp_eq_zero] at hx

/-- Every $\ell_p$ coordinate norm ($1 \le p \le \infty$) is reasonable. -/
theorem isReasonableSeminorm_lpCoordSeminorm (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsReasonableSeminorm (lpCoordSeminorm k p) := by
  intro x y hxy; simp only [lpCoordSeminorm_apply]
  by_cases hp : p = ∞
  · subst hp; rw [PiLp.norm_toLp, PiLp.norm_toLp]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun i ↦ ?_
    exact (Real.norm_eq_abs (x i)).trans_le ((hxy i).trans
      ((Real.norm_eq_abs (y i)).symm.trans_le (norm_le_pi_norm y i)))
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
    rw [← coe_nnNorm, ← coe_nnNorm, NNReal.coe_le_coe,
      PiLp.nnNorm_eq_sum hp, PiLp.nnNorm_eq_sum hp]
    gcongr with i
    rw [← NNReal.coe_le_coe]; simpa [Real.norm_eq_abs] using hxy i

instance instFactIsDefiniteLpCoordSeminorm (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Fact (IsDefiniteSeminorm (lpCoordSeminorm k p)) := ⟨isDefiniteSeminorm_lpCoordSeminorm k p⟩
instance instFactIsReasonableLpCoordSeminorm (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Fact (IsReasonableSeminorm (lpCoordSeminorm k p)) := ⟨isReasonableSeminorm_lpCoordSeminorm k p⟩

/-- The **Euclidean ($\ell_2$) coordinate norm** on `Fin k → ℝ`, bundled as a
`Seminorm ℝ (Fin k → ℝ)`. -/
@[expose] noncomputable def euclideanCoordSeminorm (k : ℕ) : Seminorm ℝ (Fin k → ℝ) :=
  lpCoordSeminorm k 2
theorem euclideanCoordSeminorm_def (k : ℕ) : euclideanCoordSeminorm k = lpCoordSeminorm k 2 := rfl
@[simp, grind =] theorem euclideanCoordSeminorm_apply (k : ℕ) (x : Fin k → ℝ) :
    euclideanCoordSeminorm k x = ‖WithLp.toLp 2 x‖ := rfl
theorem isDefiniteSeminorm_euclideanCoordSeminorm (k : ℕ) :
    IsDefiniteSeminorm (euclideanCoordSeminorm k) := isDefiniteSeminorm_lpCoordSeminorm k 2
theorem isReasonableSeminorm_euclideanCoordSeminorm (k : ℕ) :
    IsReasonableSeminorm (euclideanCoordSeminorm k) := isReasonableSeminorm_lpCoordSeminorm k 2

private lemma sum_mul_le_norm_toLp_two_mul {k : ℕ} (u v : Fin k → ℝ) :
    ∑ i : Fin k, u i * v i ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  have hcs := real_inner_le_norm (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k))
    (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin k))
  rw [PiLp.inner_apply] at hcs; simpa [mul_comm] using hcs

/-- Self-duality of the Euclidean coordinate norm:
`dualCoordNorm (euclideanCoordSeminorm k) w = ‖WithLp.toLp 2 w‖`. -/
theorem dualCoordNorm_euclideanCoordSeminorm (k : ℕ) (w : Fin k → ℝ) :
    dualCoordNorm (euclideanCoordSeminorm k) w = ‖WithLp.toLp 2 w‖ := by
  have hν := isDefiniteSeminorm_euclideanCoordSeminorm k
  refine le_antisymm ((dualCoordNorm_le_iff hν).mpr fun z hz ↦ ?_) ?_
  · rw [euclideanCoordSeminorm_apply] at hz
    exact (sum_mul_le_norm_toLp_two_mul w z).trans
      ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans (mul_one _).le)
  · by_cases hw0 : w = 0
    · simp [hw0, dualCoordNorm_zero hν]
    · have hwn : 0 < ‖WithLp.toLp 2 w‖ :=
        norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).not.mpr hw0)
      let z : Fin k → ℝ := (‖WithLp.toLp 2 w‖)⁻¹ • w
      have hz_le : euclideanCoordSeminorm k z ≤ 1 := by
        rw [euclideanCoordSeminorm_apply]; dsimp [z]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
      have hwz : ∑ i, w i * z i = ‖WithLp.toLp 2 w‖ := by
        have hpull : ∑ i, w i * z i = (‖WithLp.toLp 2 w‖)⁻¹ * ∑ i, ‖(WithLp.toLp 2 w) i‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp [z]; rw [sq_abs]; ring
        rw [hpull, ← PiLp.norm_sq_eq_of_L2, sq, inv_mul_cancel_left₀ hwn.ne']
      exact hwz ▸ sum_mul_le_dualCoordNorm_of_le_one hν w hz_le

/-- Concrete product carrier $\prod_{i=1}^k E_i$ endowed with the reasonable composite norm
$\|x\| = \nu(\|x_1\|, \dots, \|x_k\|)$. -/
structure ProdNormSpace {k : ℕ} (ν : Seminorm ℝ (Fin k → ℝ)) (E : Fin k → Type*) where
  /-- Construct an element of `ProdNormSpace ν E` from its coordinate tuple. -/
  ofPi ::
  /-- Underlying coordinate tuple of an element of `ProdNormSpace ν E`. -/
  toPi : ∀ i : Fin k, E i

attribute [ext] ProdNormSpace

namespace ProdNormSpace

section Algebraic

variable {k : ℕ} {ν : Seminorm ℝ (Fin k → ℝ)} {E : Fin k → Type*} [∀ i, AddCommGroup (E i)]

instance instAddCommGroup : AddCommGroup (ProdNormSpace ν E) where
  zero := ⟨0⟩; add x y := ⟨x.toPi + y.toPi⟩; neg x := ⟨-x.toPi⟩; sub x y := ⟨x.toPi - y.toPi⟩
  nsmul n x := ⟨n • x.toPi⟩; zsmul n x := ⟨n • x.toPi⟩
  add_assoc _ _ _ := by ext i; exact add_assoc _ _ _
  zero_add _ := by ext i; exact zero_add _
  add_zero _ := by ext i; exact add_zero _
  nsmul_zero _ := by ext i; exact zero_smul ℕ _
  nsmul_succ _ _ := by ext i; exact succ_nsmul _ _
  sub_eq_add_neg _ _ := by ext i; exact sub_eq_add_neg _ _
  zsmul_zero' _ := by ext i; exact zero_smul ℤ _
  zsmul_succ' _ _ := by ext i; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext i; exact SubNegMonoid.zsmul_neg' _ _
  neg_add_cancel _ := by ext i; exact neg_add_cancel _
  add_comm _ _ := by ext i; exact add_comm _ _

@[simp] theorem toPi_zero : (0 : ProdNormSpace ν E).toPi = 0 := rfl
@[simp] theorem toPi_add (x y : ProdNormSpace ν E) : (x + y).toPi = x.toPi + y.toPi := rfl
@[simp] theorem toPi_neg (x : ProdNormSpace ν E) : (-x).toPi = -x.toPi := rfl
@[simp] theorem toPi_sub (x y : ProdNormSpace ν E) : (x - y).toPi = x.toPi - y.toPi := rfl

section Module
variable [∀ i, Module ℝ (E i)]

instance instModule : Module ℝ (ProdNormSpace ν E) where
  smul r x := ⟨r • x.toPi⟩
  one_smul _ := by ext i; exact one_smul ℝ _
  mul_smul _ _ _ := by ext i; exact mul_smul _ _ _
  smul_zero _ := by ext i; exact smul_zero _
  smul_add _ _ _ := by ext i; exact smul_add _ _ _
  add_smul _ _ _ := by ext i; exact add_smul _ _ _
  zero_smul _ := by ext i; exact zero_smul ℝ _

@[simp] theorem toPi_smul (r : ℝ) (x : ProdNormSpace ν E) : (r • x).toPi = r • x.toPi := rfl

/-- Canonical `ℝ`-linear equivalence `ProdNormSpace ν E ≃ₗ[ℝ] ∀ i : Fin k, E i`. -/
@[expose] def linearEquiv (ν : Seminorm ℝ (Fin k → ℝ)) (E : Fin k → Type*)
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] :
    ProdNormSpace ν E ≃ₗ[ℝ] ∀ i : Fin k, E i where
  toFun := ProdNormSpace.toPi; invFun := ProdNormSpace.ofPi
  map_add' _ _ := rfl; map_smul' _ _ := rfl; left_inv _ := rfl; right_inv _ := rfl

@[simp, grind =] theorem linearEquiv_apply (x : ProdNormSpace ν E) : linearEquiv ν E x = x.toPi :=
  rfl
@[simp, grind =] theorem linearEquiv_symm_apply (f : ∀ i : Fin k, E i) :
    (linearEquiv ν E).symm f = ofPi f := rfl

instance instFiniteDimensional [∀ i, FiniteDimensional ℝ (E i)] :
    FiniteDimensional ℝ (ProdNormSpace ν E) := Module.Finite.equiv (linearEquiv ν E).symm

end Module
end Algebraic

section Normed

variable {k : ℕ} {ν : Seminorm ℝ (Fin k → ℝ)} {E : Fin k → Type*}
  [Fact (IsDefiniteSeminorm ν)] [Fact (IsReasonableSeminorm ν)] [∀ i, NormedAddCommGroup (E i)]

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (ProdNormSpace ν E) where
  norm x := ν (fun i ↦ ‖x.toPi i‖)
  dist x y := ν (fun i ↦ ‖(-x + y).toPi i‖)
  dist_eq _ _ := rfl
  dist_self x := by rw [show (fun i ↦ ‖(-x + x).toPi i‖) = 0 by ext i; simp, map_zero]
  dist_comm x y := by
    congr 1; ext i; simp only [toPi_add, toPi_neg, Pi.add_apply, Pi.neg_apply]
    rw [← norm_neg (-x.toPi i + y.toPi i), neg_add, neg_neg, add_comm]
  dist_triangle x y z :=
    (Fact.out : IsReasonableSeminorm ν).mono_nonneg (fun _ ↦ norm_nonneg _) (fun i ↦ by
      simpa [Pi.add_apply, add_assoc] using
        norm_add_le (-x.toPi i + y.toPi i) (-y.toPi i + z.toPi i)) |>.trans (map_add_le_add ν _ _)
  eq_of_dist_eq_zero {x y} h := by
    have h0 := (Fact.out : IsDefiniteSeminorm ν) _ h
    ext i; exact neg_add_eq_zero.mp (norm_eq_zero.mp (congrFun h0 i))

theorem norm_def (x : ProdNormSpace ν E) : ‖x‖ = ν (fun i ↦ ‖x.toPi i‖) := rfl

@[simp, grind =] theorem norm_eq [∀ i, NormedSpace ℝ (E i)] (x : ProdNormSpace ν E) :
    ‖x‖ = ν (fun i ↦ ‖linearEquiv ν E x i‖) := rfl

noncomputable instance instNormedSpace [∀ i, NormedSpace ℝ (E i)] :
    NormedSpace ℝ (ProdNormSpace ν E) where
  norm_smul_le a x := by
    change ν (fun i ↦ ‖a • x.toPi i‖) ≤ ‖a‖ * ν (fun i ↦ ‖x.toPi i‖)
    rw [show (fun i ↦ ‖a • x.toPi i‖) = ‖a‖ • fun i ↦ ‖x.toPi i‖ by ext i; simp [norm_smul],
      map_smul_eq_mul, Real.norm_of_nonneg (norm_nonneg a)]

end Normed
end ProdNormSpace
end CoordNorms

/-! ### Product polytopes, faces, vertex-complements, and affine dimension -/

section ProductStructure
section Linear

variable {k : ℕ} {E : Fin k → Type*} {P : Type*}
  [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [AddCommGroup P] [Module ℝ P]

/-- The **Cartesian product subset** $\mathcal{S}_1 \times \cdots \times \mathcal{S}_k \subseteq P$
transported along a linear equivalence `e : P ≃ₗ[ℝ] ∀ i : Fin k, E i`. -/
@[expose] def prodSet (e : P ≃ₗ[ℝ] ∀ i : Fin k, E i) (S : ∀ i, Set (E i)) : Set P :=
  e.symm '' Set.univ.pi S

theorem prodSet_def (e : P ≃ₗ[ℝ] ∀ i : Fin k, E i) (S : ∀ i, Set (E i)) :
    prodSet e S = e.symm '' Set.univ.pi S := rfl

@[simp, grind =]
theorem mem_prodSet_iff {e : P ≃ₗ[ℝ] ∀ i : Fin k, E i} {S : ∀ i, Set (E i)} {x : P} :
    x ∈ prodSet e S ↔ ∀ i, e x i ∈ S i := by
  rw [prodSet_def]
  exact ⟨by rintro ⟨y, hy, rfl⟩ i; simpa using hy i trivial,
    fun hx ↦ ⟨e x, fun i _ ↦ hx i, e.symm_apply_apply x⟩⟩

theorem symm_mem_prodSet_iff {e : P ≃ₗ[ℝ] ∀ i : Fin k, E i} {S : ∀ i, Set (E i)}
    {f : ∀ i, E i} : e.symm f ∈ prodSet e S ↔ ∀ i, f i ∈ S i := by simp [mem_prodSet_iff]

private lemma update_mem_prodSet [DecidableEq (Fin k)] {e : P ≃ₗ[ℝ] ∀ i : Fin k, E i}
    {S : ∀ i, Set (E i)} {f : ∀ i, E i} (hf : ∀ i, f i ∈ S i) (i : Fin k) {x : E i}
    (hx : x ∈ S i) : e.symm (Function.update f i x) ∈ prodSet e S :=
  symm_mem_prodSet_iff.mpr fun j ↦ by
    by_cases hj : j = i
    · subst hj; rwa [Function.update_self]
    · rw [Function.update_of_ne hj]; exact hf j

theorem prodSet_nonempty_iff {e : P ≃ₗ[ℝ] ∀ i : Fin k, E i} {S : ∀ i, Set (E i)} :
    (prodSet e S).Nonempty ↔ ∀ i, (S i).Nonempty := by
  rw [prodSet_def, image_nonempty, univ_pi_nonempty_iff]

theorem prodSet_subset_iff {e : P ≃ₗ[ℝ] ∀ i : Fin k, E i} {S T : ∀ i, Set (E i)}
    (hne : ∀ i, (S i).Nonempty) :
    prodSet e S ⊆ prodSet e T ↔ ∀ i, S i ⊆ T i := by
  refine ⟨fun h i x hx ↦ ?_, fun h z hz ↦ mem_prodSet_iff.mpr fun i ↦ h i (mem_prodSet_iff.mp hz i)⟩
  classical
  choose p hp using hne
  simpa using mem_prodSet_iff.mp (h (update_mem_prodSet hp i hx)) i

theorem prodSet_ssubset_iff {e : P ≃ₗ[ℝ] ∀ i : Fin k, E i} {S T : ∀ i, Set (E i)}
    (hne : ∀ i, (S i).Nonempty) :
    prodSet e S ⊂ prodSet e T ↔ (∀ i, S i ⊆ T i) ∧ ∃ i, S i ⊂ T i := by
  rw [ssubset_iff_subset_not_subset, prodSet_subset_iff hne]
  refine and_congr_right fun hsub ↦ ?_
  rw [prodSet_subset_iff fun i ↦ (hne i).mono (hsub i)]; push Not
  exact exists_congr fun i ↦ ⟨fun hnot ↦ ssubset_iff_subset_not_subset.mpr ⟨hsub i, hnot⟩,
    fun hss ↦ hss.2⟩

theorem convex_prodSet (e : P ≃ₗ[ℝ] ∀ i : Fin k, E i) {S : ∀ i, Set (E i)}
    (hS : ∀ i, Convex ℝ (S i)) : Convex ℝ (prodSet e S) :=
  (convex_pi fun i _ ↦ hS i).linear_image e.symm.toLinearMap

private lemma univ_pi_convexHull (S : ∀ i : Fin k, Set (E i)) :
    (Set.univ.pi fun i ↦ convexHull ℝ (S i)) = convexHull ℝ (Set.univ.pi S) := by
  classical
  refine Subset.antisymm ?_
    (convexHull_min (Set.pi_mono fun i _ ↦ subset_convexHull ℝ (S i))
      (convex_pi fun i _ ↦ convex_convexHull ℝ (S i)))
  suffices hstep : ∀ (J : Finset (Fin k)) (x : ∀ i, E i),
      (∀ i ∈ J, x i ∈ convexHull ℝ (S i)) → (∀ i ∉ J, x i ∈ S i) →
        x ∈ convexHull ℝ (Set.univ.pi S) from
    fun x hx ↦ hstep Finset.univ x (fun i _ ↦ hx i trivial)
      (fun i hi ↦ False.elim (hi (Finset.mem_univ i)))
  intro J
  induction J using Finset.induction_on with
  | empty => exact fun x _ hxS ↦ subset_convexHull ℝ _ fun i _ ↦ hxS i (Finset.notMem_empty i)
  | insert j J hj ih =>
    intro x hxJ hxS
    let K : Set (E j) := {y : E j | Function.update x j y ∈ convexHull ℝ (Set.univ.pi S)}
    have hK_conv : Convex ℝ K := fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
      have hcomb : a • Function.update x j y₁ + b • Function.update x j y₂ =
          Function.update x j (a • y₁ + b • y₂) := by
        ext i; by_cases hi : i = j
        · subst hi; simp
        · simp [hi, ← add_smul, hab]
      change Function.update x j (a • y₁ + b • y₂) ∈ convexHull ℝ (Set.univ.pi S)
      exact hcomb ▸ (convex_convexHull ℝ _) hy₁ hy₂ ha hb hab
    have hSj_sub : S j ⊆ K := fun y hy ↦ ih (Function.update x j y)
      (fun i hi ↦ by
        have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        simpa [hij] using hxJ i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ by
        by_cases hij : i = j
        · subst hij; simpa using hy
        · simpa [hij] using hxS i fun h ↦ (Finset.mem_insert.mp h).elim hij hi)
    simpa [K] using convexHull_min hSj_sub hK_conv (hxJ j (Finset.mem_insert_self j J))

/-- Convex hull commutes with `prodSet e`. -/
theorem prodSet_convexHull (e : P ≃ₗ[ℝ] ∀ i : Fin k, E i) (S : ∀ i, Set (E i)) :
    prodSet e (fun i ↦ convexHull ℝ (S i)) = convexHull ℝ (prodSet e S) := by
  rw [prodSet_def, prodSet_def, univ_pi_convexHull]
  simpa using e.symm.toLinearMap.image_convexHull (Set.univ.pi S)

/-- A product of convex polytopes is a convex polytope. -/
theorem isPolytope_prodSet (e : P ≃ₗ[ℝ] ∀ i : Fin k, E i) {C : ∀ i, Set (E i)}
    (hC : ∀ i, Convex.IsPolytope (C i)) : Convex.IsPolytope (prodSet e C) := by
  classical
  choose T hT using fun i ↦ Convex.isPolytope_iff.mp (hC i)
  let T_prod : Finset P := (Fintype.piFinset T).image e.symm
  refine Convex.isPolytope_iff.mpr ⟨T_prod, ?_⟩
  have hcoe : (T_prod : Set P) = prodSet e (fun i ↦ (T i : Set (E i))) := by
    simp [T_prod, prodSet_def, Finset.coe_image, Fintype.coe_piFinset]
  rw [hcoe, ← prodSet_convexHull]; congr 1; ext i x; rw [← hT i]

/-- Extreme points of a product set equal the product of the extreme points of its factors. -/
theorem extremePoints_prodSet (e : P ≃ₗ[ℝ] ∀ i : Fin k, E i) (C : ∀ i, Set (E i)) :
    (prodSet e C).extremePoints ℝ = prodSet e (fun i ↦ (C i).extremePoints ℝ) := by
  classical
  ext z; simp only [mem_prodSet_iff]
  refine ⟨fun hz i ↦ ⟨mem_prodSet_iff.mp hz.1 i, fun x_i hx_i y_i hy_i hseg ↦ ?_⟩,
    fun hz ↦ ⟨mem_prodSet_iff.mpr fun i ↦ (hz i).1, fun x hx y hy ⟨a, b, ha, hb, hab, hc⟩ ↦ ?_⟩⟩
  · obtain ⟨a, b, ha, hb, hab, hc⟩ := hseg
    let x : P := e.symm (Function.update (e z) i x_i)
    let y : P := e.symm (Function.update (e z) i y_i)
    have hz_seg : z ∈ openSegment ℝ x y := ⟨a, b, ha, hb, hab, e.injective (by
      ext j; simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, x, y,
        LinearEquiv.apply_symm_apply]
      by_cases hj : j = i
      · subst hj; simpa using hc
      · simp [hj, ← add_smul, hab])⟩
    simpa [x] using congrFun (congrArg e (hz.2 (update_mem_prodSet (mem_prodSet_iff.mp hz.1) i hx_i)
      (update_mem_prodSet (mem_prodSet_iff.mp hz.1) i hy_i) hz_seg)) i
  · refine e.injective (funext fun i ↦ (hz i).2 (mem_prodSet_iff.mp hx i)
      (mem_prodSet_iff.mp hy i) ⟨a, b, ha, hb, hab, ?_⟩)
    simpa using (congrFun (congrArg e hc.symm) i).symm

/-- Coordinate projection maps `affineSpan ℝ (prodSet e S)` into `affineSpan ℝ (S i)` for every
coordinate `i`. -/
theorem coord_mem_affineSpan_of_mem_affineSpan_prodSet (e : P ≃ₗ[ℝ] ∀ i : Fin k, E i)
    {S : ∀ i, Set (E i)} {x : P} (hx : x ∈ affineSpan ℝ (prodSet e S)) (i : Fin k) :
    e x i ∈ affineSpan ℝ (S i) := by
  let π_i : P →ᵃ[ℝ] E i := ((LinearMap.proj i).comp e.toLinearMap).toAffineMap
  have himg : π_i x ∈ (affineSpan ℝ (prodSet e S)).map π_i := ⟨x, hx, rfl⟩
  rw [AffineSubspace.map_span] at himg
  exact affineSpan_mono ℝ (by rintro _ ⟨u, hu, rfl⟩; exact mem_prodSet_iff.mp hu i) himg

/-- Affine dimension is additive across nonempty product sets in finite dimensions. -/
theorem affineDim_prodSet [∀ i, FiniteDimensional ℝ (E i)]
    (e : P ≃ₗ[ℝ] ∀ i : Fin k, E i) {C : ∀ i, Set (E i)} (hne : ∀ i, (C i).Nonempty) :
    Convex.affineDim (prodSet e C) = ∑ i : Fin k, Convex.affineDim (C i) := by
  classical
  simp only [Convex.affineDim_def]
  have hmap : (vectorSpan ℝ (prodSet e C)).map e.toLinearMap =
      Submodule.pi Set.univ (fun i ↦ vectorSpan ℝ (C i)) := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩ i -
      simp only [SetLike.mem_coe, LinearEquiv.coe_coe, vsub_eq_sub, map_sub, Pi.sub_apply]
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ (mem_prodSet_iff.mp hx i)
        (mem_prodSet_iff.mp hy i)
    · choose c₀ hc₀ using hne
      intro v hv
      have hv_eq : v = ∑ i : Fin k, Pi.single i (v i) := by
        ext j; rw [Finset.sum_apply, Finset.sum_eq_single j
          (fun i _ hij ↦ Pi.single_eq_of_ne' hij _)
          (fun h ↦ False.elim (h (Finset.mem_univ j))), Pi.single_eq_same]
      rw [hv_eq]; refine Submodule.sum_mem _ fun i _ ↦ ?_
      let L_i : E i →ₗ[ℝ] ∀ j, E j := LinearMap.single ℝ E i
      suffices hsub : vectorSpan ℝ (C i) ≤
          ((vectorSpan ℝ (prodSet e C)).map e.toLinearMap).comap L_i from hsub (hv i trivial)
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x_i, hx_i, y_i, hy_i, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_map]
      let x : P := e.symm (Function.update c₀ i x_i)
      let y : P := e.symm (Function.update c₀ i y_i)
      have hxy : x - y ∈ vectorSpan ℝ (prodSet e C) := vsub_eq_sub x y ▸
        vsub_mem_vectorSpan ℝ (update_mem_prodSet hc₀ i hx_i) (update_mem_prodSet hc₀ i hy_i)
      refine ⟨x - y, hxy, ?_⟩
      ext j; simp only [LinearEquiv.coe_coe, map_sub, x, y, LinearEquiv.apply_symm_apply,
        Pi.sub_apply, vsub_eq_sub, L_i, LinearMap.single_apply]
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
  let eqv₁ := e.submoduleMap (vectorSpan ℝ (prodSet e C))
  let eqv₂ : Submodule.pi Set.univ (fun i ↦ vectorSpan ℝ (C i)) ≃ₗ[ℝ]
      ∀ i : Fin k, vectorSpan ℝ (C i) :=
    { toFun := fun x i ↦ ⟨x.1 i, x.2 i trivial⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i _ ↦ (f i).2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  calc Module.finrank ℝ (vectorSpan ℝ (prodSet e C))
      = Module.finrank ℝ ((vectorSpan ℝ (prodSet e C)).map e.toLinearMap) := eqv₁.finrank_eq
    _ = Module.finrank ℝ (Submodule.pi Set.univ (fun i ↦ vectorSpan ℝ (C i))) := by rw [hmap]
    _ = Module.finrank ℝ (∀ i : Fin k, vectorSpan ℝ (C i)) := eqv₂.finrank_eq
    _ = ∑ i : Fin k, Module.finrank ℝ (vectorSpan ℝ (C i)) := Module.finrank_pi_fintype ℝ

end Linear

section NormedFaces

variable {k : ℕ} {E : Fin k → Type*} {P : Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

private noncomputable def coordCLM [FiniteDimensional ℝ P]
    (e : P ≃ₗ[ℝ] ∀ i : Fin k, E i) (i : Fin k) : P →L[ℝ] E i :=
  ((LinearMap.proj i).comp e.toLinearMap).toContinuousLinearMap

@[simp]
private lemma coordCLM_apply [FiniteDimensional ℝ P]
    (e : P ≃ₗ[ℝ] ∀ i : Fin k, E i) (i : Fin k) (x : P) : coordCLM e i x = e x i := rfl

/-- A product of nonempty faces is a nonempty face of the product set. -/
theorem mem_nonemptyFaces_prodSet [FiniteDimensional ℝ P]
    (e : P ≃ₗ[ℝ] ∀ i : Fin k, E i) {C F : ∀ i, Set (E i)}
    (hF : ∀ i, F i ∈ nonemptyFaces (C i)) :
    prodSet e F ∈ nonemptyFaces (prodSet e C) := by
  classical
  refine ⟨Convex.isFace_iff.mpr fun _ ↦ ?_, prodSet_nonempty_iff.mpr fun i ↦ (hF i).2⟩
  choose l hl using fun i ↦ Convex.isFace_iff.mp (hF i).1 (hF i).2
  let L : StrongDual ℝ P := ∑ i : Fin k, (l i).comp (coordCLM e i)
  have hL_apply (u : P) : L u = ∑ i : Fin k, l i (e u i) := by simp [L]
  refine ⟨L, Subset.antisymm (fun x hx ↦ ?_) (fun x ⟨hxC, hxmax⟩ ↦ ?_)⟩
  · refine ⟨mem_prodSet_iff.mpr fun i ↦ (hF i).1.subset (mem_prodSet_iff.mp hx i), fun y hy ↦ ?_⟩
    rw [hL_apply, hL_apply]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hxi : e x i ∈ F i := mem_prodSet_iff.mp hx i
    rw [hl i] at hxi; exact hxi.2 (e y i) (mem_prodSet_iff.mp hy i)
  · rw [mem_prodSet_iff]; intro i; rw [hl i]
    refine ⟨mem_prodSet_iff.mp hxC i, fun y_i hy_i ↦ ?_⟩
    let y : P := e.symm (Function.update (e x) i y_i)
    have hle := hxmax y (update_mem_prodSet (mem_prodSet_iff.mp hxC) i hy_i)
    rw [hL_apply, hL_apply] at hle
    have hsum_y : ∑ j : Fin k, l j (e y j) = l i y_i + ∑ j ∈ Finset.univ.erase i, l j (e x j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; congr 1
      · simp [y]
      · exact Finset.sum_congr rfl fun j hj ↦ by simp [y, Finset.ne_of_mem_erase hj]
    have hsum_x := (Finset.add_sum_erase Finset.univ (fun j ↦ l j (e x j)) (Finset.mem_univ i)).symm
    linarith

/-- **Converse decomposition of product faces**: every nonempty face `G'` of a product polytope
`prodSet e F` equals `prodSet e G'_i`, where `G'_i = (fun x ↦ e x i) '' G'` is a nonempty face of
`F i` for each `i`. -/
theorem eq_prodSet_of_mem_nonemptyFaces_prodSet
    [∀ i, FiniteDimensional ℝ (E i)]
    (e : P ≃ₗ[ℝ] ∀ i : Fin k, E i) {F : ∀ i, Set (E i)} (hF : ∀ i, Convex.IsPolytope (F i))
    {G' : Set P} (hG' : G' ∈ nonemptyFaces (prodSet e F)) :
    G' = prodSet e (fun i ↦ (fun x ↦ e x i) '' G') ∧
      ∀ i, ((fun x ↦ e x i) '' G') ∈ nonemptyFaces (F i) := by
  classical
  let G'_i : ∀ i, Set (E i) := fun i ↦ (fun x ↦ e x i) '' G'
  have hG'_conv : Convex ℝ G' := hG'.1.convex (isPolytope_prodSet e hF).convex
  have hG'_sub : G' ⊆ prodSet e F := hG'.1.subset
  have hG'_eq : G' = prodSet e G'_i := by
    refine Subset.antisymm (fun x hx ↦ mem_prodSet_iff.mpr fun i ↦ ⟨x, hx, rfl⟩) ?_
    obtain ⟨g₀, hg₀⟩ := hG'.2
    intro z hz
    suffices hstep : ∀ J : Finset (Fin k),
        e.symm (fun j ↦ if j ∈ J then e z j else e g₀ j) ∈ G' by simpa using hstep Finset.univ
    intro J
    induction J using Finset.induction_on with
    | empty => simpa using hg₀
    | insert i J hi ih =>
      let g' : P := e.symm (fun j ↦ if j ∈ J then e z j else e g₀ j)
      have hg'G' : g' ∈ G' := ih
      obtain ⟨h, hhG', hhi⟩ := mem_prodSet_iff.mp hz i
      let u : P := e.symm (Function.update (e g') i (e h i))
      let v : P := e.symm (Function.update (e h) i (e g' i))
      have huF : u ∈ prodSet e F := update_mem_prodSet (mem_prodSet_iff.mp (hG'_sub hg'G')) i
        (mem_prodSet_iff.mp (hG'_sub hhG') i)
      have hvF : v ∈ prodSet e F := update_mem_prodSet (mem_prodSet_iff.mp (hG'_sub hhG')) i
        (mem_prodSet_iff.mp (hG'_sub hg'G') i)
      have hmid_eq : (1 - (1 / 2 : ℝ)) • u + (1 / 2 : ℝ) • v =
          (1 / 2 : ℝ) • g' + (1 / 2 : ℝ) • h := by
        norm_num; refine e.injective (by
          ext j; simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, u, v,
            LinearEquiv.apply_symm_apply]
          by_cases hj : j = i
          · subst hj; simp [add_comm]
          · simp [hj])
      have huG' : u ∈ G' := hG'.1.mem_left_of_open_combo huF hvF ⟨by norm_num, by norm_num⟩
        (hmid_eq ▸ hG'_conv hg'G' hhG' (by norm_num) (by norm_num) (by norm_num))
      have hu_eq : u = e.symm (fun j ↦ if j ∈ insert i J then e z j else e g₀ j) := by
        dsimp [u]; congr 1; ext j; by_cases hj : j = i
        · subst hj; simp [hhi]
        · simp [hj, g']
      rwa [← hu_eq]
  refine ⟨hG'_eq, fun i ↦ ?_⟩
  rw [mem_nonemptyFaces_iff, (hF i).isFace_iff_convex_and_isExtreme]
  refine ⟨⟨hG'_conv.linear_image ((LinearMap.proj i).comp e.toLinearMap), ⟨?_, ?_⟩⟩, hG'.2.image _⟩
  · rintro _ ⟨x, hx, rfl⟩; exact mem_prodSet_iff.mp (hG'_sub hx) i
  · obtain ⟨g₀, hg₀⟩ := hG'.2
    intro x_i hx_i y_i hy_i z_i hz_i ⟨a, b, ha, hb, hab, hc⟩
    let x : P := e.symm (Function.update (e g₀) i x_i)
    let y : P := e.symm (Function.update (e g₀) i y_i)
    let z : P := e.symm (Function.update (e g₀) i z_i)
    have hzG' : z ∈ G' := by
      rw [hG'_eq, symm_mem_prodSet_iff]; intro j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact hz_i
      · rw [Function.update_of_ne hj]; exact ⟨g₀, hg₀, rfl⟩
    have hz_seg : z ∈ openSegment ℝ x y := ⟨a, b, ha, hb, hab, e.injective (by
      ext j; simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, x, y, z,
        LinearEquiv.apply_symm_apply]
      by_cases hj : j = i
      · subst hj; simpa using hc
      · simp [hj, ← add_smul, hab])⟩
    have hxG' : x ∈ G' := hG'.1.isExtreme.left_mem_of_mem_openSegment
      (update_mem_prodSet (mem_prodSet_iff.mp (hG'_sub hg₀)) i hx_i)
      (update_mem_prodSet (mem_prodSet_iff.mp (hG'_sub hg₀)) i hy_i) hzG' hz_seg
    rw [hG'_eq] at hxG'
    have hxi : e x i ∈ G'_i i := mem_prodSet_iff.mp hxG' i
    rwa [show e x i = x_i by simp [x]] at hxi

/-- **Single-coordinate update into `vertexComp`**: replacing coordinate `i` of `p ∈ prodSet e G`
by `q_i ∈ vertexComp (C i) (G i)` yields a point of `vertexComp (prodSet e C) (prodSet e G)`. -/
theorem update_mem_vertexComp_prodSet (e : P ≃ₗ[ℝ] ∀ i : Fin k, E i)
    {C G : ∀ i, Set (E i)} (hC : ∀ i, Convex.IsPolytope (C i))
    (hGC : ∀ i, G i ⊆ C i) {p : ∀ i, E i} (hp : ∀ i, p i ∈ G i)
    (i : Fin k) {q_i : E i} (hq_i : q_i ∈ vertexComp (C i) (G i)) :
    e.symm (Function.update p i q_i) ∈ vertexComp (prodSet e C) (prodSet e G) := by
  classical
  let S : ∀ j, Set (E j) := fun j ↦
    if j = i then (C j).extremePoints ℝ \ G j else (C j).extremePoints ℝ
  have hS_sub : prodSet e S ⊆ (prodSet e C).extremePoints ℝ \ prodSet e G := fun v hv ↦ by
    rw [Set.mem_sdiff, extremePoints_prodSet, mem_prodSet_iff, mem_prodSet_iff]
    refine ⟨fun j ↦ ?_, fun hvG ↦ ?_⟩
    · have hj := mem_prodSet_iff.mp hv j; dsimp [S] at hj
      split_ifs at hj with hji; exacts [hj.1, hj]
    · have hi := mem_prodSet_iff.mp hv i; simp only [S, ↓reduceIte] at hi
      exact hi.2 (hvG i)
  have hconv_sub : prodSet e (fun j ↦ convexHull ℝ (S j)) ⊆
      vertexComp (prodSet e C) (prodSet e G) := by
    rw [prodSet_convexHull, vertexComp_def]; exact convexHull_mono hS_sub
  refine hconv_sub (symm_mem_prodSet_iff.mpr fun j ↦ ?_)
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self, S, ↓reduceIte]; rwa [← vertexComp_def]
  · simp only [Function.update_of_ne hj, S, hj, ↓reduceIte]
    rw [← (hC j).convexHull_extremePoints]; exact hGC j (hp j)

end NormedFaces

end ProductStructure

/-! ### Product diameter and facial distance calculus rules -/

section ProductCalculus

variable {k : ℕ} {E : Fin k → Type*} {P : Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

omit [∀ i, FiniteDimensional ℝ (E i)] [FiniteDimensional ℝ P] in
/-- **Product diameter identity**: if `ν` is a reasonable coordinate seminorm and the norm on `P`
is given by `‖x‖ = ν (fun i ↦ ‖e x i‖)`, then for nonempty convex polytopes `C i ⊆ E i`,
`Metric.diam (prodSet e C) = ν (fun i ↦ Metric.diam (C i))`. -/
theorem diam_prodSet {ν : Seminorm ℝ (Fin k → ℝ)} (hr : IsReasonableSeminorm ν)
    (e : P ≃ₗ[ℝ] ∀ i : Fin k, E i) (hnorm : ∀ x : P, ‖x‖ = ν (fun i ↦ ‖e x i‖))
    {C : ∀ i, Set (E i)} (hC : ∀ i, Convex.IsPolytope (C i)) (hne : ∀ i, (C i).Nonempty) :
    Metric.diam (prodSet e C) = ν (fun i ↦ Metric.diam (C i)) := by
  have hC_prod : Convex.IsPolytope (prodSet e C) := isPolytope_prodSet e hC
  refine le_antisymm (Metric.diam_le_of_forall_dist_le_of_nonempty
    (prodSet_nonempty_iff.mpr hne) fun x hx y hy ↦ ?_) ?_
  · rw [dist_eq_norm, hnorm]
    refine hr.mono_nonneg (fun _ ↦ norm_nonneg _) fun i ↦ ?_
    simp only [map_sub, Pi.sub_apply, ← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem (hC i).isCompact.isBounded
      (mem_prodSet_iff.mp hx i) (mem_prodSet_iff.mp hy i)
  · choose x_i hx_i y_i hy_i hdiam_i using
      fun i ↦ exists_mem_norm_sub_eq_diam (hC i).isCompact (hne i)
    have hxy : ν (fun i ↦ Metric.diam (C i)) = dist (e.symm x_i) (e.symm y_i) := by
      rw [dist_eq_norm, hnorm]; congr 1; ext i; simp [hdiam_i i]
    rw [hxy]
    exact Metric.dist_le_diam_of_mem hC_prod.isCompact.isBounded
      (symm_mem_prodSet_iff.mpr hx_i) (symm_mem_prodSet_iff.mpr hy_i)

omit [∀ i, FiniteDimensional ℝ (E i)] in
/-- Specialization of `diam_prodSet` to `ProdNormSpace ν E`. -/
theorem diam_prodNormSpace {ν : Seminorm ℝ (Fin k → ℝ)}
    [Fact (IsDefiniteSeminorm ν)] [Fact (IsReasonableSeminorm ν)]
    {C : ∀ i, Set (E i)} (hC : ∀ i, Convex.IsPolytope (C i)) (hne : ∀ i, (C i).Nonempty) :
    Metric.diam (prodSet (ProdNormSpace.linearEquiv ν E) C) =
      ν (fun i ↦ Metric.diam (C i)) :=
  diam_prodSet Fact.out (ProdNormSpace.linearEquiv ν E) ProdNormSpace.norm_eq hC hne

/-- **Product facial distance identity (reciprocal form)**: for `[NeZero k]`, a definite reasonable
coordinate norm `ν`, composite norm `‖x‖ = ν (fun i ↦ ‖e x i‖)` on `P`, convex polytopes `C i`,
and nonempty faces `F i ∈ nonemptyFaces (C i)` with `F i ⊂ C i ∨ (C i).Nontrivial`,
`(facialDistFrom (prodSet e F) (prodSet e C))⁻¹ =
dualCoordNorm ν (fun i ↦ (facialDistFrom (F i) (C i))⁻¹)`. -/
theorem inv_facialDistFrom_prodSet [NeZero k] {ν : Seminorm ℝ (Fin k → ℝ)}
    (hν : IsDefiniteSeminorm ν) (hr : IsReasonableSeminorm ν)
    (e : P ≃ₗ[ℝ] ∀ i : Fin k, E i) (hnorm : ∀ x : P, ‖x‖ = ν (fun i ↦ ‖e x i‖))
    {C F : ∀ i, Set (E i)} (hC : ∀ i, Convex.IsPolytope (C i))
    (hF : ∀ i, F i ∈ nonemptyFaces (C i))
    (hproper : ∀ i, F i ⊂ C i ∨ (C i).Nontrivial) :
    (facialDistFrom (prodSet e F) (prodSet e C))⁻¹ =
      dualCoordNorm ν (fun i ↦ (facialDistFrom (F i) (C i))⁻¹) := by
  classical
  let δ : Fin k → ℝ := fun i ↦ facialDistFrom (F i) (C i)
  have hδ_pos : ∀ i, 0 < δ i := fun i ↦ facialDistFrom_pos (hC i) (hF i) (hproper i)
  let w : Fin k → ℝ := fun i ↦ (δ i)⁻¹
  have hw_pos : ∀ i, 0 < w i := fun i ↦ inv_pos.mpr (hδ_pos i)
  obtain ⟨hd_pos, z, hz_nn, hsum_wz, hz_ν⟩ :=
    exists_nonneg_sum_mul_eq_one_and_apply_eq_inv_dualCoordNorm hν hr hw_pos
  have hC_prod : Convex.IsPolytope (prodSet e C) := isPolytope_prodSet e hC
  have hF_prod : prodSet e F ∈ nonemptyFaces (prodSet e C) := mem_nonemptyFaces_prodSet e hF
  choose G hGF hGC hGdist using
    fun i ↦ exists_mem_properNonemptyFaces_eq_facialDistFrom (hC i) (hF i) (hproper i)
  have hGC_face : ∀ i, G i ∈ nonemptyFaces (C i) :=
    fun i ↦ mem_nonemptyFaces_trans (hC i) (hF i) (hGF i)
  choose p hpG q hqV hpq using fun i ↦ exists_mem_norm_sub_eq_setDist_of_isCompact
    ((hC i).of_isFace (hGC_face i).1).isCompact (hGF i).2
    (isCompact_vertexComp (hC i) (G i)) (vertexComp_nonempty (hC i) (hGC_face i).1 (hGC i))
  have hpq_δ : ∀ i, ‖p i - q i‖ = δ i := fun i ↦ (hpq i).trans (hGdist i)
  have hG_prod_F : prodSet e G ∈ nonemptyFaces (prodSet e F) := mem_nonemptyFaces_prodSet e hGF
  have hG_prod_ss : prodSet e G ⊂ prodSet e C := (prodSet_ssubset_iff fun i ↦ (hGF i).2).mpr
    ⟨fun i ↦ (hGC i).subset, ⟨0, NeZero.pos k⟩, hGC ⟨0, NeZero.pos k⟩⟩
  have hC_prod_nt : (prodSet e C).Nontrivial :=
    nontrivial_of_mem_nonemptyFaces_of_ssubset
      (mem_nonemptyFaces_trans hC_prod hF_prod hG_prod_F) hG_prod_ss
  let lam : Fin k → ℝ := fun i ↦ w i * z i
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i ↦ mul_nonneg (hw_pos i).le (hz_nn i)
  let P_pt : P := e.symm p
  let Q_pt : Fin k → P := fun i ↦ e.symm (Function.update p i (q i))
  let Q : P := ∑ i : Fin k, lam i • Q_pt i
  have hQ_mem : Q ∈ vertexComp (prodSet e C) (prodSet e G) :=
    (convex_vertexComp _ _).sum_mem (fun i _ ↦ hlam_nn i) hsum_wz fun i _ ↦
      update_mem_vertexComp_prodSet e hC (fun j ↦ (hGC j).subset) hpG i (hqV i)
  have hdiff_coord (j : Fin k) : e (P_pt - Q) j = lam j • (p j - q j) := by
    have hsub_sum : P_pt - Q = ∑ i : Fin k, lam i • (P_pt - Q_pt i) := by
      conv_lhs => rw [show P_pt = ∑ i : Fin k, lam i • P_pt by
        rw [← Finset.sum_smul, hsum_wz, one_smul]]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (smul_sub (lam i) P_pt (Q_pt i)).symm
    rw [hsub_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · simp [P_pt, Q_pt]
    · intro i _ hij; simp [P_pt, Q_pt, hij.symm]
    · intro h; exact False.elim (h (Finset.mem_univ j))
  have hPQ_norm : ‖P_pt - Q‖ = (dualCoordNorm ν w)⁻¹ := by
    rw [hnorm, ← hz_ν]; congr 1; ext j
    rw [hdiff_coord j, norm_smul, Real.norm_of_nonneg (hlam_nn j), hpq_δ j]
    dsimp [lam, w]; rw [inv_mul_eq_div, div_mul_cancel₀ _ (hδ_pos j).ne']
  have hFD_le : facialDistFrom (prodSet e F) (prodSet e C) ≤ (dualCoordNorm ν w)⁻¹ :=
    (facialDistFrom_le_setDist hG_prod_F hG_prod_ss).trans
      (hPQ_norm ▸ setDist_le_norm_sub (symm_mem_prodSet_iff.mpr hpG) hQ_mem)
  have hle_FD : (dualCoordNorm ν w)⁻¹ ≤ facialDistFrom (prodSet e F) (prodSet e C) := by
    rw [facialDistFrom_eq_sInf_setDist_affineSpan hC_prod hF_prod (Or.inr hC_prod_nt)]
    have hbdd : BddBelow ((fun G' : Set P ↦
        setDist (affineSpan ℝ G' : Set P) (vertexComp (prodSet e C) G')) ''
        {G' ∈ nonemptyFaces (prodSet e F) | G' ⊂ prodSet e C}) :=
      ⟨0, by rintro _ ⟨_, -, rfl⟩; exact setDist_nonneg _ _⟩
    refine (le_csInf_iff hbdd
      ((properNonemptyFaces_nonempty hC_prod hF_prod (Or.inr hC_prod_nt)).image _)).mpr ?_
    rintro _ ⟨G', ⟨hG'F, hG'ss⟩, rfl⟩
    obtain ⟨hG'_eq, hG'i_F⟩ := eq_prodSet_of_mem_nonemptyFaces_prodSet e
      (fun i ↦ (hC i).of_isFace (hF i).1) hG'F
    let G'_i : ∀ i, Set (E i) := fun i ↦ (fun x ↦ e x i) '' G'
    have hG'i_C : ∀ i, G'_i i ∈ nonemptyFaces (C i) :=
      fun i ↦ mem_nonemptyFaces_trans (hC i) (hF i) (hG'i_F i)
    let S : Finset (Fin k) := Finset.univ.filter (fun i ↦ G'_i i ⊂ C i)
    let δ' : Fin k → ℝ := fun i ↦ setDist (affineSpan ℝ (G'_i i) : Set (E i))
      (vertexComp (C i) (G'_i i))
    have hδ'_ge_δ : ∀ i ∈ S, δ i ≤ δ' i := fun i hi ↦ by
      dsimp [δ, δ']; rw [facialDistFrom_eq_sInf_setDist_affineSpan (hC i) (hF i) (hproper i)]
      exact csInf_le ⟨0, by rintro _ ⟨_, -, rfl⟩; exact setDist_nonneg _ _⟩
        ⟨G'_i i, ⟨hG'i_F i, (Finset.mem_filter.mp hi).2⟩, rfl⟩
    have hδ'_pos : ∀ i ∈ S, 0 < δ' i := fun i hi ↦ (hδ_pos i).trans_le (hδ'_ge_δ i hi)
    have hex_a : ∀ i : Fin k, ∃ a : StrongDual ℝ (E i), i ∈ S → ‖a‖ = 1 ∧
        (∀ x₁ ∈ affineSpan ℝ (G'_i i), ∀ x₂ ∈ affineSpan ℝ (G'_i i), a x₁ = a x₂) ∧
        ∀ x ∈ affineSpan ℝ (G'_i i), ∀ y ∈ vertexComp (C i) (G'_i i), δ' i ≤ a (y - x) := fun i ↦
      if hi : i ∈ S then
        let ⟨a, ha1, _, hac, has⟩ := exists_strongDual_norm_one_affineSpan_sep
          (hC i) (hG'i_C i) (Finset.mem_filter.mp hi).2
        ⟨a, fun _ ↦ ⟨ha1, hac, has⟩⟩
      else ⟨0, fun h ↦ False.elim (hi h)⟩
    choose a ha using hex_a
    let ℓ : P →ₗ[ℝ] ℝ := ∑ i ∈ S, (δ' i)⁻¹ • ((a i).toLinearMap.comp
      ((LinearMap.proj i).comp e.toLinearMap))
    have hℓ_apply (u : P) : ℓ u = ∑ i ∈ S, (δ' i)⁻¹ * a i (e u i) := by
      simp [ℓ, LinearMap.sum_apply, smul_eq_mul]
    have hG'_faceC := mem_nonemptyFaces_trans hC_prod hF_prod hG'F
    refine (le_setDist_iff (hG'F.2.mono (subset_affineSpan ℝ G'))
      (vertexComp_nonempty hC_prod hG'_faceC.1 hG'ss)).mpr fun x hxA y hyV ↦ ?_
    have hx_coord : ∀ i, e x i ∈ affineSpan ℝ (G'_i i) := fun i ↦
      coord_mem_affineSpan_of_mem_affineSpan_prodSet e (hG'_eq ▸ hxA) i
    have hℓ_ge_one : 1 ≤ ℓ (y - x) := by
      have hK_conv : Convex ℝ {u : P | 1 ≤ ℓ (u - x)} := fun u₁ hu₁ u₂ hu₂ c₁ c₂ hc₁ hc₂ hsum ↦ by
        change 1 ≤ ℓ ((c₁ • u₁ + c₂ • u₂) - x)
        have hlin : (c₁ • u₁ + c₂ • u₂) - x = c₁ • (u₁ - x) + c₂ • (u₂ - x) := by
          conv_lhs => rw [show x = c₁ • x + c₂ • x by rw [← add_smul, hsum, one_smul]]
          simp only [smul_sub]; abel
        rw [hlin, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        linarith [mul_le_mul_of_nonneg_left hu₁ hc₁, mul_le_mul_of_nonneg_left hu₂ hc₂]
      refine convexHull_min (fun v hv ↦ ?_) hK_conv hyV
      have hv_ext : ∀ i, e v i ∈ (C i).extremePoints ℝ :=
        mem_prodSet_iff.mp ((extremePoints_prodSet e C) ▸ hv.1)
      have hv_not : ¬ ∀ i, e v i ∈ G'_i i := fun hall ↦
        hv.2 (hG'_eq.symm ▸ mem_prodSet_iff.mpr hall)
      push Not at hv_not; obtain ⟨i₀, hi₀_not⟩ := hv_not
      have hi₀S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i₀,
        ssubset_iff_subset_not_subset.mpr ⟨(hG'i_C i₀).1.subset,
          fun hsub ↦ hi₀_not (hsub (extremePoints_subset (hv_ext i₀)))⟩⟩
      have hterm_nn : ∀ i ∈ S, 0 ≤ (δ' i)⁻¹ * a i (e (v - x) i) := fun i hi ↦ by
        obtain ⟨-, haconst, hasep⟩ := ha i hi
        rw [map_sub e, Pi.sub_apply]
        by_cases hvi : e v i ∈ G'_i i
        · rw [map_sub, haconst (e v i) (subset_affineSpan ℝ _ hvi) (e x i) (hx_coord i),
            sub_self, mul_zero]
        · exact mul_nonneg (inv_nonneg.mpr (hδ'_pos i hi).le) ((hδ'_pos i hi).le.trans
            (hasep (e x i) (hx_coord i) (e v i) (subset_vertexComp ⟨hv_ext i, hvi⟩)))
      have hterm_i₀ : 1 ≤ (δ' i₀)⁻¹ * a i₀ (e (v - x) i₀) := by
        obtain ⟨-, -, hasep⟩ := ha i₀ hi₀S
        rw [map_sub e, Pi.sub_apply]
        exact (one_le_inv_mul₀ (hδ'_pos i₀ hi₀S)).mpr
          (hasep (e x i₀) (hx_coord i₀) (e v i₀) (subset_vertexComp ⟨hv_ext i₀, hi₀_not⟩))
      change 1 ≤ ℓ (v - x); rw [hℓ_apply]
      exact hterm_i₀.trans (Finset.single_le_sum hterm_nn hi₀S)
    have hℓ_le : ℓ (y - x) ≤ dualCoordNorm ν w * ‖x - y‖ := by
      rw [hℓ_apply]
      calc ∑ i ∈ S, (δ' i)⁻¹ * a i (e (y - x) i)
          ≤ ∑ i ∈ S, (δ' i)⁻¹ * ‖e (y - x) i‖ := Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸
              (a i).le_opNorm (e (y - x) i) |>.trans (by rw [(ha i hi).1, one_mul])))
              (inv_nonneg.mpr (hδ'_pos i hi).le)
        _ ≤ ∑ i ∈ S, w i * ‖e (y - x) i‖ := Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_right (inv_anti₀ (hδ_pos i) (hδ'_ge_δ i hi)) (norm_nonneg _)
        _ ≤ ∑ i : Fin k, w i * ‖e (y - x) i‖ :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦ mul_nonneg (hw_pos i).le (norm_nonneg _)
        _ ≤ dualCoordNorm ν w * ν (fun i ↦ ‖e (y - x) i‖) := sum_mul_le_dualCoordNorm_mul hν w _
        _ = dualCoordNorm ν w * ‖x - y‖ := by rw [← hnorm (y - x), norm_sub_rev]
    exact (inv_le_iff_one_le_mul₀' hd_pos).mpr (hℓ_ge_one.trans hℓ_le)
  rw [le_antisymm hFD_le hle_FD, inv_inv]

/-- Equivalent `1 / ·` formulation of `inv_facialDistFrom_prodSet`. -/
theorem one_div_facialDistFrom_prodSet [NeZero k] {ν : Seminorm ℝ (Fin k → ℝ)}
    (hν : IsDefiniteSeminorm ν) (hr : IsReasonableSeminorm ν) (e : P ≃ₗ[ℝ] ∀ i : Fin k, E i)
    (hnorm : ∀ x : P, ‖x‖ = ν (fun i ↦ ‖e x i‖)) {C F : ∀ i, Set (E i)}
    (hC : ∀ i, Convex.IsPolytope (C i)) (hF : ∀ i, F i ∈ nonemptyFaces (C i))
    (hproper : ∀ i, F i ⊂ C i ∨ (C i).Nontrivial) :
    1 / facialDistFrom (prodSet e F) (prodSet e C) =
      dualCoordNorm ν (fun i ↦ 1 / facialDistFrom (F i) (C i)) := by
  simpa only [one_div] using inv_facialDistFrom_prodSet hν hr e hnorm hC hF hproper

/-- Explicit value of `facialDistFrom (prodSet e F) (prodSet e C)` under a reasonable norm. -/
theorem facialDistFrom_prodSet [NeZero k] {ν : Seminorm ℝ (Fin k → ℝ)}
    (hν : IsDefiniteSeminorm ν) (hr : IsReasonableSeminorm ν) (e : P ≃ₗ[ℝ] ∀ i : Fin k, E i)
    (hnorm : ∀ x : P, ‖x‖ = ν (fun i ↦ ‖e x i‖)) {C F : ∀ i, Set (E i)}
    (hC : ∀ i, Convex.IsPolytope (C i)) (hF : ∀ i, F i ∈ nonemptyFaces (C i))
    (hproper : ∀ i, F i ⊂ C i ∨ (C i).Nontrivial) :
    facialDistFrom (prodSet e F) (prodSet e C) =
      (dualCoordNorm ν (fun i ↦ (facialDistFrom (F i) (C i))⁻¹))⁻¹ := by
  rw [← inv_facialDistFrom_prodSet hν hr e hnorm hC hF hproper, inv_inv]

/-- Reciprocal facial distance of a product of nontrivial polytopes. -/
theorem inv_facialDist_prodSet [NeZero k] {ν : Seminorm ℝ (Fin k → ℝ)}
    (hν : IsDefiniteSeminorm ν) (hr : IsReasonableSeminorm ν) (e : P ≃ₗ[ℝ] ∀ i : Fin k, E i)
    (hnorm : ∀ x : P, ‖x‖ = ν (fun i ↦ ‖e x i‖)) {C : ∀ i, Set (E i)}
    (hC : ∀ i, Convex.IsPolytope (C i)) (hCn : ∀ i, (C i).Nontrivial) :
    (facialDist (prodSet e C))⁻¹ = dualCoordNorm ν (fun i ↦ (facialDist (C i))⁻¹) := by
  simp only [facialDist_def]
  exact inv_facialDistFrom_prodSet hν hr e hnorm hC
    (fun i ↦ self_mem_nonemptyFaces (hCn i).nonempty) (fun i ↦ Or.inr (hCn i))

/-- Facial distance of a product of nontrivial polytopes under a reasonable norm. -/
theorem facialDist_prodSet [NeZero k] {ν : Seminorm ℝ (Fin k → ℝ)}
    (hν : IsDefiniteSeminorm ν) (hr : IsReasonableSeminorm ν) (e : P ≃ₗ[ℝ] ∀ i : Fin k, E i)
    (hnorm : ∀ x : P, ‖x‖ = ν (fun i ↦ ‖e x i‖)) {C : ∀ i, Set (E i)}
    (hC : ∀ i, Convex.IsPolytope (C i)) (hCn : ∀ i, (C i).Nontrivial) :
    facialDist (prodSet e C) = (dualCoordNorm ν (fun i ↦ (facialDist (C i))⁻¹))⁻¹ := by
  rw [← inv_facialDist_prodSet hν hr e hnorm hC hCn, inv_inv]

/-- Specialization of `inv_facialDistFrom_prodSet` to `ProdNormSpace ν E`. -/
theorem inv_facialDistFrom_prodNormSpace [NeZero k] {ν : Seminorm ℝ (Fin k → ℝ)}
    [Fact (IsDefiniteSeminorm ν)] [Fact (IsReasonableSeminorm ν)] {C F : ∀ i, Set (E i)}
    (hC : ∀ i, Convex.IsPolytope (C i)) (hF : ∀ i, F i ∈ nonemptyFaces (C i))
    (hproper : ∀ i, F i ⊂ C i ∨ (C i).Nontrivial) :
    (facialDistFrom (prodSet (ProdNormSpace.linearEquiv ν E) F)
      (prodSet (ProdNormSpace.linearEquiv ν E) C))⁻¹ =
      dualCoordNorm ν (fun i ↦ (facialDistFrom (F i) (C i))⁻¹) :=
  inv_facialDistFrom_prodSet Fact.out Fact.out (ProdNormSpace.linearEquiv ν E)
    ProdNormSpace.norm_eq hC hF hproper

/-- Specialization of `facialDist_prodSet` to `ProdNormSpace ν E`. -/
theorem facialDist_prodNormSpace [NeZero k] {ν : Seminorm ℝ (Fin k → ℝ)}
    [Fact (IsDefiniteSeminorm ν)] [Fact (IsReasonableSeminorm ν)] {C : ∀ i, Set (E i)}
    (hC : ∀ i, Convex.IsPolytope (C i)) (hCn : ∀ i, (C i).Nontrivial) :
    facialDist (prodSet (ProdNormSpace.linearEquiv ν E) C) =
      (dualCoordNorm ν (fun i ↦ (facialDist (C i))⁻¹))⁻¹ :=
  facialDist_prodSet Fact.out Fact.out (ProdNormSpace.linearEquiv ν E)
    ProdNormSpace.norm_eq hC hCn

end ProductCalculus

/-! ### Euclidean product polytopes and the $\ell_\infty$ unit ball -/

section EuclideanProducts
section PiLpTwo

variable {k : ℕ} {E : Fin k → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

omit [∀ i, NormedSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] in
private lemma norm_piLp_two_eq_euclideanCoordSeminorm [∀ i, NormedSpace ℝ (E i)] (x : PiLp 2 E) :
    ‖x‖ = euclideanCoordSeminorm k (fun i ↦ ‖WithLp.linearEquiv 2 ℝ (∀ i, E i) x i‖) := by
  rw [euclideanCoordSeminorm_apply, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp

private lemma finiteDimensional_piLp_two : FiniteDimensional ℝ (PiLp 2 E) :=
  Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (∀ i, E i)).symm

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hs0 := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- **Euclidean product diameter-to-facial-distance ratio**: for nontrivial polytopes
`C i ⊆ E i` in `PiLp 2 E`,
`Metric.diam C / facialDist C =
‖WithLp.toLp 2 (fun i ↦ Metric.diam (C i))‖ * ‖WithLp.toLp 2 (fun i ↦ (facialDist (C i))⁻¹)‖`. -/
theorem diam_div_facialDist_piLp_two [NeZero k] {C : ∀ i, Set (E i)}
    (hC : ∀ i, Convex.IsPolytope (C i)) (hCn : ∀ i, (C i).Nontrivial) :
    let e := WithLp.linearEquiv 2 ℝ (∀ i, E i)
    Metric.diam (prodSet e C) / facialDist (prodSet e C) =
      ‖WithLp.toLp 2 (fun i ↦ Metric.diam (C i))‖ *
        ‖WithLp.toLp 2 (fun i ↦ (facialDist (C i))⁻¹)‖ := by
  have := finiteDimensional_piLp_two (E := E)
  intro e
  rw [div_eq_mul_inv, diam_prodSet (isReasonableSeminorm_euclideanCoordSeminorm k) e
    norm_piLp_two_eq_euclideanCoordSeminorm hC (fun i ↦ (hCn i).nonempty),
    inv_facialDist_prodSet (isDefiniteSeminorm_euclideanCoordSeminorm k)
      (isReasonableSeminorm_euclideanCoordSeminorm k) e
      norm_piLp_two_eq_euclideanCoordSeminorm hC hCn,
    euclideanCoordSeminorm_apply, dualCoordNorm_euclideanCoordSeminorm]

/-- **Euclidean product ratio bound propagation**: if `0 < K`, `0 < n i` for each `i`, and
`facialDist (C i) / Metric.diam (C i) ≤ K / Real.sqrt (n i)`, then the Euclidean product polytope
satisfies `facialDist C / Metric.diam C ≤ K / Real.sqrt (∑ i, n i)`. -/
theorem facialDist_div_diam_piLp_two_le [NeZero k] {C : ∀ i, Set (E i)}
    (hC : ∀ i, Convex.IsPolytope (C i)) (hCn : ∀ i, (C i).Nontrivial)
    {K : ℝ} (hK : 0 < K) {n : Fin k → ℕ} (hn : ∀ i, 0 < n i)
    (hbound : ∀ i, facialDist (C i) / Metric.diam (C i) ≤ K / Real.sqrt (n i)) :
    let e := WithLp.linearEquiv 2 ℝ (∀ i, E i)
    facialDist (prodSet e C) / Metric.diam (prodSet e C) ≤
      K / Real.sqrt (∑ i : Fin k, (n i : ℝ)) := by
  have := finiteDimensional_piLp_two (E := E)
  intro e
  have hC_prod : Convex.IsPolytope (prodSet e C) := isPolytope_prodSet e hC
  have hCn_prod : (prodSet e C).Nontrivial := by
    let i₀ : Fin k := ⟨0, NeZero.pos k⟩
    obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := hCn i₀
    choose c hc using fun i ↦ (hCn i).nonempty
    classical
    exact ⟨e.symm (Function.update c i₀ x₀), update_mem_prodSet hc i₀ hx₀,
      e.symm (Function.update c i₀ y₀), update_mem_prodSet hc i₀ hy₀,
      fun heq ↦ hxy₀ (by simpa using congrFun (congrArg e heq) i₀)⟩
  have hfd_prod_pos := facialDist_pos hC_prod hCn_prod
  have hdiam_prod_pos := diam_pos_of_isPolytope hC_prod hCn_prod
  have hterm_le : ∀ i, Real.sqrt (n i) / K ≤ Metric.diam (C i) * (facialDist (C i))⁻¹ := fun i ↦ by
    have hfd_i := facialDist_pos (hC i) (hCn i)
    have hdiam_i := diam_pos_of_isPolytope (hC i) (hCn i)
    have hsq_i : 0 < Real.sqrt (n i) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hn i))
    rw [← div_eq_mul_inv, div_le_div_iff₀ hK hfd_i]
    linarith [(div_le_div_iff₀ hdiam_i hsq_i).mp (hbound i)]
  have hsqrt_sum : Real.sqrt (∑ i : Fin k, (n i : ℝ)) ≤ ∑ i : Fin k, Real.sqrt (n i) :=
    Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ ↦ Real.sqrt_nonneg _,
      (Finset.sum_congr rfl fun i _ ↦ (Real.sq_sqrt (Nat.cast_nonneg (n i))).symm).trans_le
        (sum_sq_le_sq_sum Finset.univ fun _ _ ↦ Real.sqrt_nonneg _)⟩
  have hratio_ge : Real.sqrt (∑ i : Fin k, (n i : ℝ)) / K ≤
      Metric.diam (prodSet e C) / facialDist (prodSet e C) := by
    calc Real.sqrt (∑ i : Fin k, (n i : ℝ)) / K
        ≤ (∑ i : Fin k, Real.sqrt (n i)) / K := div_le_div_of_nonneg_right hsqrt_sum hK.le
      _ = ∑ i : Fin k, Real.sqrt (n i) / K := Finset.sum_div _ _ _
      _ ≤ ∑ i : Fin k, Metric.diam (C i) * (facialDist (C i))⁻¹ :=
          Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ ≤ ‖WithLp.toLp 2 (fun i ↦ Metric.diam (C i))‖ *
            ‖WithLp.toLp 2 (fun i ↦ (facialDist (C i))⁻¹)‖ := sum_mul_le_norm_toLp_two_mul _ _
      _ = Metric.diam (prodSet e C) / facialDist (prodSet e C) :=
          (diam_div_facialDist_piLp_two hC hCn).symm
  have hsq_tot_pos : 0 < Real.sqrt (∑ i : Fin k, (n i : ℝ)) := Real.sqrt_pos.mpr
    (lt_of_lt_of_le (Nat.cast_pos.mpr (hn ⟨0, NeZero.pos k⟩))
      (Finset.single_le_sum (fun i _ ↦ Nat.cast_nonneg (n i)) (Finset.mem_univ _)))
  rw [div_le_div_iff₀ hdiam_prod_pos hsq_tot_pos]
  linarith [(div_le_div_iff₀ hK hfd_prod_pos).mp hratio_ge]

/-- Specialization of `facialDist_div_diam_piLp_two_le` directly to `Convex.affineDim`. -/
theorem facialDist_div_diam_piLp_two_le_of_affineDim [NeZero k] {C : ∀ i, Set (E i)}
    (hC : ∀ i, Convex.IsPolytope (C i)) (hCn : ∀ i, (C i).Nontrivial)
    {K : ℝ} (hK : 0 < K)
    (hbound : ∀ i, facialDist (C i) / Metric.diam (C i) ≤
      K / Real.sqrt (Convex.affineDim (C i))) :
    let e := WithLp.linearEquiv 2 ℝ (∀ i, E i)
    facialDist (prodSet e C) / Metric.diam (prodSet e C) ≤
      K / Real.sqrt (Convex.affineDim (prodSet e C)) := by
  have := finiteDimensional_piLp_two (E := E)
  intro e
  have hdim_pos : ∀ i, 0 < Convex.affineDim (C i) := fun i ↦
    Nat.pos_of_ne_zero fun h0 ↦
      (Set.not_subsingleton_iff.mpr (hCn i)) (Convex.affineDim_eq_zero_iff_subsingleton.mp h0)
  have hle := facialDist_div_diam_piLp_two_le hC hCn hK hdim_pos hbound
  have hdim_eq := affineDim_prodSet e fun i ↦ (hCn i).nonempty
  simpa [e, hdim_eq, Nat.cast_sum] using hle

end PiLpTwo

section SymmUnitCube

/-- `Convex.symmUnitCube n` equals the product of `n` copies of `[-1, 1]` in
`EuclideanSpace ℝ (Fin n)`. -/
theorem symmUnitCube_eq_prodSet (n : ℕ) :
    Convex.symmUnitCube n =
      prodSet (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) (fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) := by
  ext x; simp only [Convex.mem_symmUnitCube_iff, mem_prodSet_iff, mem_Icc, abs_le]; rfl

/-- For every `n : ℕ`, the symmetric unit cube `Convex.symmUnitCube n` is a convex polytope. -/
theorem isPolytope_symmUnitCube (n : ℕ) : Convex.IsPolytope (Convex.symmUnitCube n) := by
  rw [symmUnitCube_eq_prodSet]
  exact isPolytope_prodSet _ fun _ ↦ isPolytope_Icc (by norm_num : (-1 : ℝ) ≤ 1)

/-- The Euclidean diameter of `Convex.symmUnitCube n` is `2 * Real.sqrt n`. -/
theorem diam_symmUnitCube (n : ℕ) : Metric.diam (Convex.symmUnitCube n) = 2 * Real.sqrt n := by
  rw [symmUnitCube_eq_prodSet]
  have hdiam := diam_prodSet (isReasonableSeminorm_euclideanCoordSeminorm n)
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) norm_piLp_two_eq_euclideanCoordSeminorm
    (C := fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1)
    (fun _ ↦ isPolytope_Icc (by norm_num)) (fun _ ↦ ⟨0, by norm_num⟩)
  have h2 : Metric.diam (Set.Icc (-1 : ℝ) 1) = 2 := by rw [diam_Icc (by norm_num)]; norm_num
  rw [hdiam, euclideanCoordSeminorm_apply]
  simp only [h2, PiLp.norm_eq_of_L2]
  rw [show (∑ _ : Fin n, ‖(2 : ℝ)‖ ^ 2) = (2 : ℝ) ^ 2 * (n : ℝ) by simp [mul_comm],
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

/-- For `0 < n`, the Euclidean facial distance of `Convex.symmUnitCube n` is `2 / Real.sqrt n`. -/
theorem facialDist_symmUnitCube {n : ℕ} (hn : 0 < n) :
    facialDist (Convex.symmUnitCube n) = 2 / Real.sqrt n := by
  have : NeZero n := ⟨hn.ne'⟩
  have hnt : ∀ _ : Fin n, (Set.Icc (-1 : ℝ) 1).Nontrivial :=
    fun _ ↦ ⟨-1, by norm_num, 1, by norm_num, by norm_num⟩
  rw [symmUnitCube_eq_prodSet]
  have hfd := facialDist_prodSet (isDefiniteSeminorm_euclideanCoordSeminorm n)
    (isReasonableSeminorm_euclideanCoordSeminorm n)
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) norm_piLp_two_eq_euclideanCoordSeminorm
    (C := fun _ : Fin n ↦ Set.Icc (-1 : ℝ) 1) (fun _ ↦ isPolytope_Icc (by norm_num)) hnt
  rw [hfd, dualCoordNorm_euclideanCoordSeminorm]
  simp only [facialDist_Icc_neg_one_one, PiLp.norm_eq_of_L2]
  rw [show (∑ _ : Fin n, ‖(2⁻¹ : ℝ)‖ ^ 2) = (2⁻¹ : ℝ) ^ 2 * (n : ℝ) by simp [mul_comm],
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), inv_mul_eq_div, inv_div]

/-- For `0 < n`, the facial-distance-to-diameter ratio of `Convex.symmUnitCube n` is `1 / n`. -/
theorem facialDist_div_diam_symmUnitCube {n : ℕ} (hn : 0 < n) :
    facialDist (Convex.symmUnitCube n) / Metric.diam (Convex.symmUnitCube n) = 1 / n := by
  rw [facialDist_symmUnitCube hn, diam_symmUnitCube]
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  calc (2 / Real.sqrt n) / (2 * Real.sqrt n)
      = 1 / (Real.sqrt n * Real.sqrt n) := by field_simp
    _ = 1 / n := by rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]

end SymmUnitCube

end EuclideanProducts

end Papers.arxiv_2608_28971
