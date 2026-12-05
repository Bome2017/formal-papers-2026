module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Tinarrage, "Sharp approximate
   Carathéodory theorem and application to iterated Delaunay refinement", arXiv:2606.25854 (v1),
   https://arxiv.org/abs/2606.25854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25854.GramOptimality
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Without-Replacement Central Point Covering and Regular Simplex Sharpness

Sharp without-replacement barycenter approximation bound $S_{d,r} = \sqrt{(d + 1 - r) / (r d)}$ for
central points ($\lambda_i \le 1 / r$) of simplices in $B^d \subset \mathbb{R}^d$ (Lemma 7),
canonical regular spherical simplices in $\mathbb{R}^d$, and attainment of $S_{d,r}$ at the origin
for every regular spherical simplex (Remark 7) in `arXiv:2606.25854v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_25854.regularSimplexVertices`,
  `Papers.arxiv_2606_25854.norm_regularSimplexVertices`,
  `Papers.arxiv_2606_25854.inner_regularSimplexVertices_ne`,
  `Papers.arxiv_2606_25854.sum_regularSimplexVertices`,
  `Papers.arxiv_2606_25854.affineIndependent_regularSimplexVertices`:
  canonical regular spherical simplex in $S^{d-1} \subset \mathbb{R}^d$ ($d \ge 1$).
- `Papers.arxiv_2606_25854.exists_finset_card_norm_barycenter_sub_le_centralBound`,
  `Papers.arxiv_2606_25854.exists_finset_card_norm_barycenter_sub_le_centralBound_ball`:
  without-replacement $r$-element barycenter approximation bound $S_{d,r}$ in the unit ball and in
  any closed ball of radius $\delta \ge 0$.
- `Papers.arxiv_2606_25854.regularSimplex_zero_mem_convexHull`,
  `Papers.arxiv_2606_25854.regularSimplex_norm_barycenter_eq_centralBound`,
  `Papers.arxiv_2606_25854.regularSimplexVertices_norm_barycenter_eq_centralBound`:
  sharpness of $S_{d,r}$ on arbitrary and canonical regular simplices in $S^{d-1}$.

## Source correspondence

- `delaunay_refinement.tex` (`arXiv:2606.25854v1`):
  - `\label{lem:covering_without_repetitions}`:
    `exists_finset_card_norm_barycenter_sub_le_centralBound`,
    `exists_finset_card_norm_barycenter_sub_le_centralBound_ball`.
  - `\label{rem:covering_without_repetitions}`:
    `regularSimplexVertices`, `norm_regularSimplexVertices`, `inner_regularSimplexVertices_ne`,
    `sum_regularSimplexVertices`, `affineIndependent_regularSimplexVertices`,
    `regularSimplex_zero_mem_convexHull`, `regularSimplex_norm_barycenter_eq_centralBound`,
    `regularSimplexVertices_norm_barycenter_eq_centralBound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_25854

open Set Finset Filter Topology
open scoped RealInnerProductSpace Matrix

/-! ### Canonical Regular Spherical Simplex and Remark 7 -/

private noncomputable def sumCoordLinearMap (d : ℕ) : EucSpace (d + 1) →ₗ[ℝ] ℝ where
  toFun x := ∑ k : Fin (d + 1), x.ofLp k
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]

private noncomputable def zeroSumHyperplane (d : ℕ) : Submodule ℝ (EucSpace (d + 1)) :=
  LinearMap.ker (sumCoordLinearMap d)

private theorem finrank_zeroSumHyperplane (d : ℕ) :
    Module.finrank ℝ (zeroSumHyperplane d) = d := by
  have hsurj : Function.Surjective (sumCoordLinearMap d) := by
    intro r
    refine ⟨WithLp.toLp 2 (Pi.single 0 r), ?_⟩
    simp [sumCoordLinearMap]
  have hrn := LinearMap.finrank_range_add_finrank_ker (sumCoordLinearMap d)
  have hran : LinearMap.range (sumCoordLinearMap d) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  rw [hran, finrank_top, Module.finrank_self, finrank_euclideanSpace, Fintype.card_fin] at hrn
  change 1 + Module.finrank ℝ (zeroSumHyperplane d) = d + 1 at hrn
  omega

private noncomputable def eucPadIso {m n : ℕ} (h : m ≤ n) : EucSpace m →ₗᵢ[ℝ] EucSpace n :=
  let padFun : EucSpace m → EucSpace n :=
    fun x ↦ WithLp.toLp 2 fun j : Fin n ↦ if hj : (j : ℕ) < m then x.ofLp ⟨j, hj⟩ else 0
  { toFun := padFun
    map_add' := fun x y ↦ by
      ext j
      simp only [padFun, WithLp.ofLp_add, Pi.add_apply]
      split_ifs <;> simp
    map_smul' := fun r x ↦ by
      ext j
      simp only [padFun, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> simp
    norm_map' := fun x ↦ by
      change ‖padFun x‖ = ‖x‖
      have hsq : ‖padFun x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq x, PiLp.inner_apply,
          PiLp.inner_apply]
        simp only [padFun, RCLike.inner_apply, conj_trivial]
        let g : Fin n → ℝ := fun j ↦
          (if hj : (j : ℕ) < m then x.ofLp ⟨j, hj⟩ else 0) *
            (if hj : (j : ℕ) < m then x.ofLp ⟨j, hj⟩ else 0)
        let emb : Fin m ↪ Fin n :=
          ⟨fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 h⟩, fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
        change ∑ j : Fin n, g j = ∑ i : Fin m, x.ofLp i * x.ofLp i
        have hrhs : (∑ i : Fin m, x.ofLp i * x.ofLp i) = ∑ i : Fin m, g (emb i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change x.ofLp i * x.ofLp i =
            (if hj : (i : ℕ) < m then x.ofLp ⟨i, hj⟩ else 0) *
              (if hj : (i : ℕ) < m then x.ofLp ⟨i, hj⟩ else 0)
          rw [dite_eq_left i.2]
        rw [hrhs, ← Finset.sum_map Finset.univ emb]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
        by_cases hjm : (j : ℕ) < m
        · exact False.elim (hj_not (Finset.mem_map.mpr ⟨⟨j, hjm⟩, Finset.mem_univ _, rfl⟩))
        · simp [g, hjm]
      nlinarith [norm_nonneg (padFun x), norm_nonneg x] }

private noncomputable def centeredBasisVec (d : ℕ) (i : Fin (d + 1)) : zeroSumHyperplane d :=
  ⟨WithLp.toLp 2 fun k : Fin (d + 1) ↦ (if k = i then (1 : ℝ) else 0) - 1 / ((d : ℝ) + 1), by
    rw [zeroSumHyperplane, LinearMap.mem_ker]
    simp only [sumCoordLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring⟩

private theorem inner_centeredBasisVec (d : ℕ) (i j : Fin (d + 1)) :
    ⟪centeredBasisVec d i, centeredBasisVec d j⟫ =
      (if i = j then (1 : ℝ) else 0) - 1 / ((d : ℝ) + 1) := by
  rw [Submodule.coe_inner, PiLp.inner_apply]
  simp only [centeredBasisVec, RCLike.inner_apply, conj_trivial]
  let c : ℝ := 1 / ((d : ℝ) + 1)
  have hc : ((d : ℝ) + 1) * c = 1 := by
    dsimp only [c]; have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hexp :
      (∑ k : Fin (d + 1),
        ((if k = j then (1 : ℝ) else 0) - c) * ((if k = i then (1 : ℝ) else 0) - c)) =
      (∑ k : Fin (d + 1), (if k = j then (1 : ℝ) else 0) * (if k = i then (1 : ℝ) else 0)) -
        c * (∑ k : Fin (d + 1), if k = j then (1 : ℝ) else 0) -
        c * (∑ k : Fin (d + 1), if k = i then (1 : ℝ) else 0) + ((d : ℝ) + 1) * c ^ 2 := by
    have hconst : (∑ _k : Fin (d + 1), c ^ 2) = ((d : ℝ) + 1) * c ^ 2 := by simp [nsmul_eq_mul]
    rw [← hconst]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  change (∑ k : Fin (d + 1),
      ((if k = j then (1 : ℝ) else 0) - c) * ((if k = i then (1 : ℝ) else 0) - c)) =
    (if i = j then (1 : ℝ) else 0) - c
  rw [hexp]
  have hprod :
      (∑ k : Fin (d + 1), (if k = j then (1 : ℝ) else 0) * (if k = i then (1 : ℝ) else 0)) =
        if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
      simp
    · rw [Finset.sum_eq_zero fun k _ ↦ ?_, ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
      by_cases hkj : k = j
      · subst hkj; simp [Ne.symm hij]
      · simp [hkj]
  rw [hprod]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
  have hc2 : ((d : ℝ) + 1) * c ^ 2 = c := by linear_combination c * hc
  linarith

/-- Canonical regular spherical simplex vertices $v_0, \dots, v_d \in S^{d-1} \subset \mathbb{R}^d$
for $d \ge 1$, obtained by isometrically identifying the zero-sum hyperplane in $\mathbb{R}^{d+1}$
with $\mathbb{R}^d$ and rescaling the centered standard basis vectors by $\sqrt{(d + 1) / d}$. -/
noncomputable def regularSimplexVertices {d : ℕ} (_hd : 1 ≤ d) : Fin (d + 1) → EucSpace d :=
  let ι : zeroSumHyperplane d →ₗᵢ[ℝ] EucSpace d :=
    (eucPadIso (finrank_zeroSumHyperplane d).le).comp
      (stdOrthonormalBasis ℝ (zeroSumHyperplane d)).repr.toLinearIsometry
  fun i ↦ ι (Real.sqrt (((d : ℝ) + 1) / (d : ℝ)) • centeredBasisVec d i)

/-- Every vertex of `regularSimplexVertices hd` lies on the unit sphere $S^{d-1}$. -/
theorem norm_regularSimplexVertices {d : ℕ} (hd : 1 ≤ d) (i : Fin (d + 1)) :
    ‖regularSimplexVertices hd i‖ = 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq : ‖regularSimplexVertices hd i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [regularSimplexVertices]
    rw [LinearIsometry.inner_map_map, real_inner_smul_left, real_inner_smul_right,
      inner_centeredBasisVec]
    simp only [↓reduceIte]
    have hs := Real.mul_self_sqrt (show 0 ≤ ((d : ℝ) + 1) / (d : ℝ) by positivity)
    calc
      Real.sqrt (((d : ℝ) + 1) / d) *
          (Real.sqrt (((d : ℝ) + 1) / d) * (1 - 1 / ((d : ℝ) + 1)))
        = (((d : ℝ) + 1) / d) * (1 - 1 / ((d : ℝ) + 1)) := by
          linear_combination (1 - 1 / ((d : ℝ) + 1)) * hs
      _ = 1 := by field_simp; ring
  nlinarith [norm_nonneg (regularSimplexVertices hd i)]

/-- Distinct vertices of `regularSimplexVertices hd` have inner product $-1 / d$. -/
theorem inner_regularSimplexVertices_ne {d : ℕ} (hd : 1 ≤ d) {i j : Fin (d + 1)} (hij : i ≠ j) :
    ⟪regularSimplexVertices hd i, regularSimplexVertices hd j⟫ = -(1 : ℝ) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  dsimp only [regularSimplexVertices]
  rw [LinearIsometry.inner_map_map, real_inner_smul_left, real_inner_smul_right,
    inner_centeredBasisVec, ite_eq_right_iff.mpr fun h ↦ (hij h).elim]
  have hs := Real.mul_self_sqrt (show 0 ≤ ((d : ℝ) + 1) / (d : ℝ) by positivity)
  calc
    Real.sqrt (((d : ℝ) + 1) / d) *
        (Real.sqrt (((d : ℝ) + 1) / d) * (0 - 1 / ((d : ℝ) + 1)))
      = (((d : ℝ) + 1) / d) * (-1 / ((d : ℝ) + 1)) := by
        linear_combination (-1 / ((d : ℝ) + 1)) * hs
    _ = -(1 : ℝ) / (d : ℝ) := by field_simp

/-- The vertices of `regularSimplexVertices hd` sum to zero. -/
theorem sum_regularSimplexVertices {d : ℕ} (hd : 1 ≤ d) :
    ∑ i : Fin (d + 1), regularSimplexVertices hd i = 0 := by
  dsimp only [regularSimplexVertices]
  rw [← map_sum, ← Finset.smul_sum]
  have hsum_zero : ∑ i : Fin (d + 1), centeredBasisVec d i = 0 := by
    ext k
    rw [Submodule.coe_sum, WithLp.ofLp_sum]
    simp only [ZeroMemClass.coe_zero, WithLp.ofLp_zero, Pi.zero_apply, centeredBasisVec,
      Finset.sum_apply, WithLp.ofLp_toLp, Finset.sum_sub_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [hsum_zero, smul_zero, map_zero]

/-- Any regular spherical simplex in $\mathbb{R}^d$ ($d \ge 1$) is affinely independent. -/
theorem affineIndependent_of_regularSimplex {d : ℕ} (hd : 1 ≤ d) {v : Fin (d + 1) → EucSpace d}
    (hunit : ∀ i, ‖v i‖ = 1) (hinner : ∀ {i j}, i ≠ j → ⟪v i, v j⟫ = -(1 : ℝ) / (d : ℝ)) :
    AffineIndependent ℝ v := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [affineIndependent_iff_of_fintype]
  intro c hc_sum hc_vsub
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hc_sum (0 : EucSpace d),
    Finset.weightedVSubOfPoint_apply] at hc_vsub
  simp only [vsub_eq_sub, sub_zero] at hc_vsub
  intro j
  have hin : ⟪∑ i : Fin (d + 1), c i • v i, v j⟫ = 0 := by rw [hc_vsub, inner_zero_left]
  rw [sum_inner, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hin
  have hself : ⟪c j • v j, v j⟫ = c j := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hunit j, one_pow, mul_one]
  have herase :
      (∑ i ∈ Finset.univ.erase j, ⟪c i • v i, v j⟫) =
        (-(1 : ℝ) / (d : ℝ)) * ∑ i ∈ Finset.univ.erase j, c i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [real_inner_smul_left, hinner (Finset.ne_of_mem_erase hi), mul_comm]
  have hsum_erase : ∑ i ∈ Finset.univ.erase j, c i = -c j := by
    have hs := hc_sum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hs
    linarith
  rw [hself, herase, hsum_erase] at hin
  have hmul : c j * (((d : ℝ) + 1) / (d : ℝ)) = 0 := by
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    field_simp at hin ⊢
    linarith
  exact (mul_eq_zero.mp hmul).resolve_right (by positivity)

/-- `regularSimplexVertices hd` is affinely independent over $\mathbb{R}$. -/
theorem affineIndependent_regularSimplexVertices {d : ℕ} (hd : 1 ≤ d) :
    AffineIndependent ℝ (regularSimplexVertices hd) :=
  affineIndependent_of_regularSimplex hd (norm_regularSimplexVertices hd)
    fun hij ↦ inner_regularSimplexVertices_ne hd hij

/-- For any regular spherical simplex $v_0, \dots, v_d \in S^{d-1}$ ($d \ge 1$), the vertices sum
to zero. -/
theorem sum_eq_zero_of_regularSimplex {d : ℕ} (hd : 1 ≤ d) {v : Fin (d + 1) → EucSpace d}
    (hunit : ∀ i, ‖v i‖ = 1) (hinner : ∀ {i j}, i ≠ j → ⟪v i, v j⟫ = -(1 : ℝ) / (d : ℝ)) :
    ∑ i : Fin (d + 1), v i = 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hnorm_sq : ‖∑ i : Fin (d + 1), v i‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    have hrow : ∀ i : Fin (d + 1), ⟪v i, ∑ j : Fin (d + 1), v j⟫ = 0 := by
      intro i
      rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hself : ⟪v i, v i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hunit i, one_pow]
      have herase :
          (∑ j ∈ Finset.univ.erase i, ⟪v i, v j⟫) = ∑ _j ∈ Finset.univ.erase i, (-(1 : ℝ) / d) :=
        Finset.sum_congr rfl fun j hj ↦ hinner (Finset.ne_of_mem_erase hj).symm
      rw [hself, herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      field_simp
      ring
    simp [hrow]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)

/-- Remark 7 (origin membership): for any regular spherical simplex $v_0, \dots, v_d \in S^{d-1}$
($d \ge 1$), the origin equals the uniform barycenter $\frac{1}{d + 1}\sum_i v_i$ and hence lies in
$\mathrm{conv}(\mathrm{range}\,v)$ with barycentric weights $1 / (d + 1) \le 1 / r$ for every
$r \le d + 1$. -/
theorem regularSimplex_zero_mem_convexHull {d : ℕ} (hd : 1 ≤ d) {v : Fin (d + 1) → EucSpace d}
    (hunit : ∀ i, ‖v i‖ = 1) (hinner : ∀ {i j}, i ≠ j → ⟪v i, v j⟫ = -(1 : ℝ) / (d : ℝ)) :
    (0 : EucSpace d) ∈ convexHull ℝ (Set.range v) := by
  let w : Fin (d + 1) → ℝ := fun _ ↦ 1 / ((d : ℝ) + 1)
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))), 0 ≤ w i := fun _ _ ↦ by
    dsimp only [w]
    positivity
  have hw1 : ∑ i ∈ (Finset.univ : Finset (Fin (d + 1))), w i = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]
    have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hcm := Finset.univ.centerMass_mem_convexHull hw0 (by linarith)
    (fun i _ ↦ Set.mem_range_self (f := v) i)
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
  have hzero : (∑ i : Fin (d + 1), w i • v i) = 0 := by
    simp only [w, ← Finset.smul_sum, sum_eq_zero_of_regularSimplex hd hunit hinner, smul_zero]
  rwa [hzero] at hcm

/-- Remark 7: for any regular spherical simplex
$v_0, \dots, v_d \in S^{d-1}$ ($d \ge 1$) and any $r$-element subset $R \subseteq \{0, \dots, d\}$
($1 \le r \le d + 1$), the $r$-fold barycenter has norm equal to
$S_{d,r} = \mathrm{centralBound}\, d\, r$. -/
theorem regularSimplex_norm_barycenter_eq_centralBound {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (hrd : r ≤ d + 1) {v : Fin (d + 1) → EucSpace d} (hunit : ∀ i, ‖v i‖ = 1)
    (hinner : ∀ {i j}, i ≠ j → ⟪v i, v j⟫ = -(1 : ℝ) / (d : ℝ))
    {R : Finset (Fin (d + 1))} (hR : R.card = r) :
    ‖(r : ℝ)⁻¹ • ∑ i ∈ R, v i‖ = centralBound d r := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hsum_sq : ‖∑ i ∈ R, v i‖ ^ 2 = (r : ℝ) - (r : ℝ) * ((r : ℝ) - 1) / (d : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    have hrow : ∀ i ∈ R, ⟪v i, ∑ j ∈ R, v j⟫ = 1 - ((r : ℝ) - 1) / (d : ℝ) := by
      intro i hi
      rw [inner_sum, ← Finset.add_sum_erase _ _ hi]
      have hself : ⟪v i, v i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hunit i, one_pow]
      have herase :
          (∑ j ∈ R.erase i, ⟪v i, v j⟫) = ∑ _j ∈ R.erase i, (-(1 : ℝ) / (d : ℝ)) :=
        Finset.sum_congr rfl fun j hj ↦ hinner (Finset.ne_of_mem_erase hj).symm
      have hcard_erase : ((R.erase i).card : ℝ) = (r : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hi, hR, Nat.cast_sub hr, Nat.cast_one]
      rw [hself, herase, Finset.sum_const, nsmul_eq_mul, hcard_erase]
      ring
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, hR, nsmul_eq_mul]
    ring
  have hcast_sub : ((d + 1 - r : ℕ) : ℝ) = (d : ℝ) + 1 - (r : ℝ) := by
    rw [Nat.cast_sub hrd, Nat.cast_add, Nat.cast_one]
  have hnorm_sq : ‖(r : ℝ)⁻¹ • ∑ i ∈ R, v i‖ ^ 2 =
      ((d + 1 - r : ℕ) : ℝ) / ((r : ℝ) * (d : ℝ)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos), mul_pow, hsum_sq, hcast_sub]
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
    field_simp
    ring
  rw [centralBound_def, ← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Instantiation of Remark 7 on `regularSimplexVertices hd`. -/
theorem regularSimplexVertices_norm_barycenter_eq_centralBound {d r : ℕ} (hd : 1 ≤ d)
    (hr : 1 ≤ r) (hrd : r ≤ d + 1) {R : Finset (Fin (d + 1))} (hR : R.card = r) :
    ‖(r : ℝ)⁻¹ • ∑ i ∈ R, regularSimplexVertices hd i‖ = centralBound d r :=
  regularSimplex_norm_barycenter_eq_centralBound hd hr hrd (norm_regularSimplexVertices hd)
    (fun hij ↦ inner_regularSimplexVertices_ne hd hij) hR

/-! ### Elementary Cases and Dimension-Reduction Helpers for Lemma 7 -/

private noncomputable def baryCoord {d : ℕ} (r : ℕ) (R : Finset (Fin (d + 1))) :
    Fin (d + 1) → ℝ :=
  fun i ↦ if i ∈ R then (1 : ℝ) / (r : ℝ) else 0

private theorem baryCoord_mem_distinctBarycenterCoords {d r : ℕ}
    {R : Finset (Fin (d + 1))} (hR : R.card = r) :
    baryCoord r R ∈ distinctBarycenterCoords d r :=
  mem_distinctBarycenterCoords_iff.mpr ⟨R, hR, rfl⟩

private theorem vertexComb_baryCoord {d r : ℕ} (v : Fin (d + 1) → EucSpace d)
    (R : Finset (Fin (d + 1))) :
    vertexComb v (baryCoord r R) = (r : ℝ)⁻¹ • ∑ i ∈ R, v i := by
  rw [vertexComb_apply, Finset.smul_sum]
  have h1 :
      (∑ i : Fin (d + 1), baryCoord r R i • v i) =
        ∑ i : Fin (d + 1), if i ∈ R then (r : ℝ)⁻¹ • v i else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [baryCoord, one_div]
    split_ifs <;> simp
  rw [h1, ← Finset.sum_filter]
  have hfilt : (Finset.univ : Finset (Fin (d + 1))).filter (· ∈ R) = R := by
    ext i
    simp
  rw [hfilt]

private theorem distinctBarycenterCoords_nonempty {d r : ℕ} (hrd : r ≤ d + 1) :
    (distinctBarycenterCoords d r).Nonempty := by
  obtain ⟨R, _, hR⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (d + 1))))
      (by simpa using hrd)
  exact ⟨baryCoord r R, baryCoord_mem_distinctBarycenterCoords hR⟩

private theorem distinctBarycenterCoords_subset_stdSimplex {d r : ℕ} (hr : 1 ≤ r) :
    (distinctBarycenterCoords d r : Set (Fin (d + 1) → ℝ)) ⊆ Geometry.stdSimplex d := by
  intro α hα
  obtain ⟨R, hR, rfl⟩ := mem_distinctBarycenterCoords_iff.mp hα
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [Geometry.mem_stdSimplex_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · split_ifs
    · positivity
    · exact le_rfl
  · rw [← Finset.sum_filter]
    have hfilt : (Finset.univ : Finset (Fin (d + 1))).filter (· ∈ R) = R := by
      ext i
      simp
    rw [hfilt, Finset.sum_const, hR, nsmul_eq_mul]
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
    field_simp

private theorem exists_vertex_norm_sub_le_one {d : ℕ} (v : Fin (d + 1) → EucSpace d)
    (hv : ∀ i, ‖v i‖ ≤ 1) {ν : Fin (d + 1) → ℝ} (hν : ν ∈ Geometry.stdSimplex d) :
    ∃ i : Fin (d + 1), ‖v i - vertexComb v ν‖ ≤ 1 := by
  obtain ⟨hν0, hν1⟩ := Geometry.mem_stdSimplex_iff.mp hν
  let z := vertexComb v ν
  have hvar : ∑ i : Fin (d + 1), ν i * ‖v i - z‖ ^ 2 ≤ 1 := by
    have hexp : ∀ i : Fin (d + 1),
        ν i * ‖v i - z‖ ^ 2 = ν i * ‖v i‖ ^ 2 - 2 * ⟪ν i • v i, z⟫ + ν i * ‖z‖ ^ 2 := fun i ↦ by
      rw [norm_sub_sq_real, real_inner_smul_left]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← sum_inner, ← vertexComb_apply, ← Finset.sum_mul, hν1, one_mul]
    have hzz : ⟪vertexComb v ν, z⟫ = ‖z‖ ^ 2 := real_inner_self_eq_norm_sq z
    rw [hzz]
    have hv_le : ∑ i : Fin (d + 1), ν i * ‖v i‖ ^ 2 ≤ ∑ i : Fin (d + 1), ν i * 1 :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (by nlinarith [hv i, norm_nonneg (v i)]) (hν0 i)
    rw [← Finset.sum_mul, hν1, one_mul] at hv_le
    nlinarith [sq_nonneg ‖z‖]
  by_contra hall; push Not at hall
  obtain ⟨i₀, hi₀_pos⟩ : ∃ i₀ : Fin (d + 1), 0 < ν i₀ := by
    by_contra h0; push Not at h0
    have h0_eq : ∀ i, ν i = 0 := fun i ↦ le_antisymm (h0 i) (hν0 i)
    simp [h0_eq] at hν1
  have hgt : 1 < ∑ i : Fin (d + 1), ν i * ‖v i - z‖ ^ 2 := by
    refine hν1.symm.trans_lt (Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩)
    · have hi : 1 ≤ ‖v i - z‖ ^ 2 := by dsimp only [z]; nlinarith [hall i]
      nlinarith [hν0 i]
    · have hi₀ : 1 < ‖v i₀ - z‖ ^ 2 := by dsimp only [z]; nlinarith [hall i₀]
      nlinarith
  linarith

private theorem covering_case_r_eq_one {d : ℕ} (hd : 1 ≤ d)
    (v : Fin (d + 1) → EucSpace d) (hv : ∀ i, ‖v i‖ ≤ 1)
    {lam : Fin (d + 1) → ℝ} (hlam : lam ∈ Geometry.stdSimplex d) :
    ∃ R : Finset (Fin (d + 1)), R.card = 1 ∧
      ‖(1 : ℝ)⁻¹ • (∑ i ∈ R, v i) - vertexComb v lam‖ ≤ centralBound d 1 := by
  obtain ⟨i₀, hi₀⟩ := exists_vertex_norm_sub_le_one v hv hlam
  refine ⟨{i₀}, Finset.card_singleton i₀, ?_⟩
  have hcb : centralBound d 1 = 1 := by
    rw [centralBound_def]
    simp [(Nat.cast_pos.mpr hd).ne']
  simpa [hcb] using hi₀

private theorem covering_case_r_eq_succ {d : ℕ} (v : Fin (d + 1) → EucSpace d)
    {lam : Fin (d + 1) → ℝ} (hlam : lam ∈ Geometry.stdSimplex d)
    (hle : ∀ i, lam i ≤ 1 / ((d + 1 : ℕ) : ℝ)) :
    ∃ R : Finset (Fin (d + 1)), R.card = d + 1 ∧
      ‖((d + 1 : ℕ) : ℝ)⁻¹ • (∑ i ∈ R, v i) - vertexComb v lam‖ ≤
        centralBound d (d + 1) := by
  obtain ⟨_, hlam1⟩ := Geometry.mem_stdSimplex_iff.mp hlam
  have hlam_eq : ∀ i : Fin (d + 1), lam i = ((d + 1 : ℕ) : ℝ)⁻¹ := by
    by_contra hne; push Not at hne; obtain ⟨i₀, hi₀_ne⟩ := hne
    have hsum_lt : ∑ i : Fin (d + 1), lam i < ∑ _i : Fin (d + 1), (1 / ((d + 1 : ℕ) : ℝ)) :=
      Finset.sum_lt_sum (fun i _ ↦ hle i)
        ⟨i₀, Finset.mem_univ i₀, lt_of_le_of_ne (hle i₀) (by simpa [one_div] using hi₀_ne)⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
    rw [mul_one_div_cancel (by positivity), hlam1] at hsum_lt
    exact lt_irrefl 1 hsum_lt
  refine ⟨Finset.univ, by simp, ?_⟩
  have hzero : ((d + 1 : ℕ) : ℝ)⁻¹ • (∑ i ∈ Finset.univ, v i) - vertexComb v lam = 0 := by
    rw [vertexComb_apply]; simp_rw [hlam_eq, ← Finset.smul_sum, sub_self]
  rw [hzero, norm_zero, centralBound_def]
  exact Real.sqrt_nonneg _

private theorem covering_case_r_eq_d {d : ℕ} (hd : 1 ≤ d)
    (v : Fin (d + 1) → EucSpace d) (hv : ∀ i, ‖v i‖ ≤ 1)
    {lam : Fin (d + 1) → ℝ} (hlam : lam ∈ Geometry.stdSimplex d)
    (hle : ∀ i, lam i ≤ 1 / (d : ℝ)) :
    ∃ R : Finset (Fin (d + 1)), R.card = d ∧
      ‖(d : ℝ)⁻¹ • (∑ i ∈ R, v i) - vertexComb v lam‖ ≤ centralBound d d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  obtain ⟨_, hlam1⟩ := Geometry.mem_stdSimplex_iff.mp hlam
  let ν : Fin (d + 1) → ℝ := fun i ↦ 1 - (d : ℝ) * lam i
  have hν : ν ∈ Geometry.stdSimplex d := by
    rw [Geometry.mem_stdSimplex_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_left (hle i) hd_pos.le
      rw [mul_one_div_cancel hd_ne] at hmul; dsimp only [ν]; linarith
    · simp only [ν, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum, hlam1, Nat.cast_add, Nat.cast_one]; ring
  obtain ⟨i₀, hi₀⟩ := exists_vertex_norm_sub_le_one v hv hν
  refine ⟨Finset.univ.erase i₀, by simp, ?_⟩
  have hdiff : (d : ℝ)⁻¹ • (∑ j ∈ Finset.univ.erase i₀, v j) - vertexComb v lam =
      (d : ℝ)⁻¹ • (vertexComb v ν - v i₀) := by
    have herase : (∑ j ∈ Finset.univ.erase i₀, v j) = (∑ j : Fin (d + 1), v j) - v i₀ :=
      eq_sub_of_add_eq' (Finset.add_sum_erase Finset.univ v (Finset.mem_univ i₀))
    have hcomb_ν : vertexComb v ν = (∑ j : Fin (d + 1), v j) - (d : ℝ) • vertexComb v lam := by
      simp only [vertexComb_apply, ν, sub_smul, one_smul, mul_smul, Finset.sum_sub_distrib,
        ← Finset.smul_sum]
    simp only [herase, hcomb_ν, smul_sub, inv_smul_smul₀ hd_ne]; abel
  have hcb : centralBound d d = (d : ℝ)⁻¹ := by
    rw [centralBound_def, show d + 1 - d = 1 by omega, Nat.cast_one, ← sq, one_div, Real.sqrt_inv,
      Real.sqrt_sq hd_pos.le]
  rw [hdiff, hcb, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd_pos), norm_sub_rev]
  exact mul_le_of_le_one_right (inv_pos.mpr hd_pos).le hi₀

private theorem exists_lower_dim_ball_tuple {d : ℕ} (hd : 1 ≤ d)
    (w : Fin d → EucSpace d) (hw : ∀ j, ‖w j‖ ≤ 1) :
    ∃ w' : Fin d → EucSpace (d - 1),
      (∀ j, ‖w' j‖ ≤ 1) ∧
      ∀ β : Fin d → ℝ, ∑ j, β j = 0 → ‖vertexComb w' β‖ = ‖vertexComb w β‖ := by
  let j₀ : Fin d := ⟨0, hd⟩
  let W : Submodule ℝ (EucSpace d) := vectorSpan ℝ (Set.range w)
  have hdim_W : Module.finrank ℝ W ≤ d - 1 := by
    have hcard : Fintype.card (Fin d) = (d - 1) + 1 := by
      rw [Fintype.card_fin]
      omega
    exact finrank_vectorSpan_range_le ℝ w hcard
  let p₀ : EucSpace d := w j₀ - W.starProjection (w j₀)
  have hsub_mem : ∀ j : Fin d, w j - p₀ ∈ W := by
    intro j
    have hdiff : w j - w j₀ ∈ W :=
      vsub_mem_vectorSpan ℝ (Set.mem_range_self j) (Set.mem_range_self j₀)
    have hproj : W.starProjection (w j₀) ∈ W := Submodule.starProjection_apply_mem W (w j₀)
    have heq : w j - p₀ = (w j - w j₀) + W.starProjection (w j₀) := by
      dsimp only [p₀]
      abel
    rw [heq]
    exact W.add_mem hdiff hproj
  have hp₀_orth : ∀ u ∈ W, ⟪p₀, u⟫ = 0 := fun u hu ↦
    Submodule.starProjection_inner_eq_zero (w j₀) u hu
  let ι : W →ₗᵢ[ℝ] EucSpace (d - 1) :=
    (eucPadIso hdim_W).comp (stdOrthonormalBasis ℝ W).repr.toLinearIsometry
  let w' : Fin d → EucSpace (d - 1) := fun j ↦ ι ⟨w j - p₀, hsub_mem j⟩
  refine ⟨w', ?_, ?_⟩
  · intro j
    dsimp only [w']
    rw [LinearIsometry.norm_map, ← Submodule.norm_coe]
    have hpyth : ‖p₀ + (w j - p₀)‖ ^ 2 = ‖p₀‖ ^ 2 + 2 * ⟪p₀, w j - p₀⟫ + ‖w j - p₀‖ ^ 2 :=
      norm_add_sq_real p₀ (w j - p₀)
    rw [add_sub_cancel, hp₀_orth _ (hsub_mem j)] at hpyth
    have hw_sq : ‖w j‖ ^ 2 ≤ 1 := by nlinarith [hw j, norm_nonneg (w j)]
    have hsub_sq : ‖w j - p₀‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖p₀‖]
    nlinarith [norm_nonneg (w j - p₀)]
  · intro β hβ
    have hw'_comb :
        vertexComb w' β = ι (∑ j : Fin d, β j • (⟨w j - p₀, hsub_mem j⟩ : W)) := by
      simp only [vertexComb_apply, w', ← map_smul, ← map_sum]
    rw [hw'_comb, LinearIsometry.norm_map, ← Submodule.norm_coe]
    congr 1
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, smul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_smul, hβ, zero_smul, sub_zero, vertexComb_apply]

/-! ### Case 3 Boundary Reductions (Subcases 3a and 3b) and Affine Full-Dimensionality -/

private theorem subcase_3a_coord_zero {m r : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ r) (hrm : r ≤ m)
    (ih : ∀ (w' : Fin (m + 1) → EucSpace m), (∀ j, ‖w' j‖ ≤ 1) →
      ∀ μ ∈ Geometry.stdSimplex m, (∀ j, μ j ≤ 1 / (r : ℝ)) →
        ∃ R₀ : Finset (Fin (m + 1)), R₀.card = r ∧
          ‖(r : ℝ)⁻¹ • (∑ j ∈ R₀, w' j) - vertexComb w' μ‖ ≤ centralBound m r)
    {hA : (distinctBarycenterCoords (m + 1) r).Nonempty}
    (v : Fin (m + 1 + 1) → EucSpace (m + 1)) (hv : ∀ i, ‖v i‖ ≤ 1)
    {lam : Fin (m + 1 + 1) → ℝ} (hlam : lam ∈ Geometry.stdSimplex (m + 1))
    (hle : ∀ i, lam i ≤ 1 / (r : ℝ)) {i₀ : Fin (m + 1 + 1)} (hi₀ : lam i₀ = 0) :
    minDistSq (distinctBarycenterCoords (m + 1) r) hA v lam ≤ centralBound (m + 1) r ^ 2 := by
  obtain ⟨hlam0, hlam1⟩ := Geometry.mem_stdSimplex_iff.mp hlam
  let emb : Fin (m + 1) ↪ Fin (m + 1 + 1) := i₀.succAboveEmb
  let w : Fin (m + 1) → EucSpace (m + 1) := fun j ↦ v (emb j)
  let μ : Fin (m + 1) → ℝ := fun j ↦ lam (emb j)
  have hμ : μ ∈ Geometry.stdSimplex m := by
    rw [Geometry.mem_stdSimplex_iff]
    refine ⟨fun j ↦ hlam0 (emb j), ?_⟩
    have hs := Fin.sum_univ_succAbove lam i₀
    dsimp only [μ, emb]
    simp only [Fin.coe_succAboveEmb]
    linarith
  obtain ⟨w', hw', hiso⟩ := exists_lower_dim_ball_tuple (by omega : 1 ≤ m + 1) w
    (fun j ↦ hv (emb j))
  obtain ⟨R₀, hR₀_card, hR₀_dist⟩ := ih w' hw' μ hμ (fun j ↦ hle (emb j))
  let R : Finset (Fin (m + 1 + 1)) := R₀.map emb
  have hR_card : R.card = r := by rw [Finset.card_map, hR₀_card]
  have hi₀_notMem : i₀ ∉ R := by
    simp only [R, Finset.mem_map, emb, Fin.coe_succAboveEmb, not_exists, not_and]
    intro j _ h_eq
    exact Fin.succAbove_ne i₀ j h_eq
  let β : Fin (m + 1) → ℝ := μ - baryCoord r R₀
  have hβ_sum : ∑ j : Fin (m + 1), β j = 0 := by
    have hμ_sum : ∑ j, μ j = 1 := (Geometry.mem_stdSimplex_iff.mp hμ).2
    have hb_sum : ∑ j, baryCoord r R₀ j = 1 :=
      (Geometry.mem_stdSimplex_iff.mp
        (distinctBarycenterCoords_subset_stdSimplex (by omega : 1 ≤ r)
          (baryCoord_mem_distinctBarycenterCoords hR₀_card))).2
    simp [β, Pi.sub_apply, Finset.sum_sub_distrib, hμ_sum, hb_sum]
  have hcomb_eq : vertexComb v (lam - baryCoord r R) = vertexComb w β := by
    rw [vertexComb_apply, Fin.sum_univ_succAbove _ i₀]
    have h0 : (lam - baryCoord r R) i₀ • v i₀ = 0 := by
      simp [baryCoord, hi₀, hi₀_notMem]
    rw [h0, zero_add, vertexComb_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmem_iff : i₀.succAbove j ∈ R ↔ j ∈ R₀ := by
      simp [R, emb]
    simp [β, μ, w, emb, baryCoord, hmem_iff]
  have hnorm_le : ‖vertexComb v (lam - baryCoord r R)‖ ≤ centralBound m r := by
    rw [hcomb_eq, ← hiso β hβ_sum]
    have hw'_sub : vertexComb w' β = vertexComb w' μ - (r : ℝ)⁻¹ • ∑ j ∈ R₀, w' j := by
      rw [← vertexComb_baryCoord, vertexComb_apply, vertexComb_apply, vertexComb_apply]
      simp [β, sub_smul, Finset.sum_sub_distrib]
    rw [hw'_sub, norm_sub_rev]
    exact hR₀_dist
  have hcb_le : centralBound m r ^ 2 ≤ centralBound (m + 1) r ^ 2 := by
    have hm_pos : (0 : ℝ) < m := by positivity
    have hr_pos : (0 : ℝ) < r := by positivity
    rw [centralBound_def, centralBound_def, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Nat.cast_sub (by omega : r ≤ m + 1),
      Nat.cast_sub (by omega : r ≤ m + 1 + 1)]
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp
    have hrm_real : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrm
    have hr2_real : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    nlinarith
  have hmin := minDistSq_le hA v lam (baryCoord_mem_distinctBarycenterCoords hR_card)
  have hsq_le : ‖vertexComb v (lam - baryCoord r R)‖ ^ 2 ≤ centralBound m r ^ 2 := by
    nlinarith [norm_nonneg (vertexComb v (lam - baryCoord r R))]
  exact hmin.trans (hsq_le.trans hcb_le)

private theorem subcase_3b_coord_inv_r {m r : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ r) (hrm : r ≤ m)
    (ih : ∀ (w' : Fin (m + 1) → EucSpace m), (∀ j, ‖w' j‖ ≤ 1) →
      ∀ μ ∈ Geometry.stdSimplex m, (∀ j, μ j ≤ 1 / ((r - 1 : ℕ) : ℝ)) →
        ∃ R₀ : Finset (Fin (m + 1)), R₀.card = r - 1 ∧
          ‖((r - 1 : ℕ) : ℝ)⁻¹ • (∑ j ∈ R₀, w' j) - vertexComb w' μ‖ ≤
            centralBound m (r - 1))
    {hA : (distinctBarycenterCoords (m + 1) r).Nonempty}
    (v : Fin (m + 1 + 1) → EucSpace (m + 1)) (hv : ∀ i, ‖v i‖ ≤ 1)
    {lam : Fin (m + 1 + 1) → ℝ} (hlam : lam ∈ Geometry.stdSimplex (m + 1))
    (hle : ∀ i, lam i ≤ 1 / (r : ℝ)) {i₀ : Fin (m + 1 + 1)} (hi₀ : lam i₀ = 1 / (r : ℝ)) :
    minDistSq (distinctBarycenterCoords (m + 1) r) hA v lam ≤ centralBound (m + 1) r ^ 2 := by
  obtain ⟨hlam0, hlam1⟩ := Geometry.mem_stdSimplex_iff.mp hlam
  have hr_pos : (0 : ℝ) < r := by positivity
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
    linarith
  have hr1_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  let emb : Fin (m + 1) ↪ Fin (m + 1 + 1) := i₀.succAboveEmb
  let w : Fin (m + 1) → EucSpace (m + 1) := fun j ↦ v (emb j)
  let μ : Fin (m + 1) → ℝ := fun j ↦ ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) * lam (emb j)
  have hμ : μ ∈ Geometry.stdSimplex m := by
    rw [Geometry.mem_stdSimplex_iff]
    refine ⟨fun j ↦ mul_nonneg (by positivity) (hlam0 (emb j)), ?_⟩
    have hs := Fin.sum_univ_succAbove lam i₀
    rw [hi₀] at hs
    dsimp only [μ, emb]
    simp only [Fin.coe_succAboveEmb, ← Finset.mul_sum]
    have hrem : ∑ j : Fin (m + 1), lam (i₀.succAbove j) = 1 - 1 / (r : ℝ) := by linarith
    rw [hrem, hr1_cast]
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
    have hr1_ne : (r : ℝ) - 1 ≠ 0 := by linarith [hr1_pos, hr1_cast]
    field_simp
  have hμ_le : ∀ j : Fin (m + 1), μ j ≤ 1 / ((r - 1 : ℕ) : ℝ) := by
    intro j
    have hj := hle (emb j)
    dsimp only [μ]
    calc
      ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) * lam (emb j) ≤
          ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) * (1 / (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hj (by positivity)
      _ = 1 / ((r - 1 : ℕ) : ℝ) := by
        have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
        field_simp
  obtain ⟨w', hw', hiso⟩ := exists_lower_dim_ball_tuple (by omega : 1 ≤ m + 1) w
    (fun j ↦ hv (emb j))
  obtain ⟨R₀, hR₀_card, hR₀_dist⟩ := ih w' hw' μ hμ hμ_le
  have hi₀_notMem : i₀ ∉ R₀.map emb := by
    simp only [Finset.mem_map, emb, Fin.coe_succAboveEmb, not_exists, not_and]
    intro j _ h_eq
    exact Fin.succAbove_ne i₀ j h_eq
  let R : Finset (Fin (m + 1 + 1)) := insert i₀ (R₀.map emb)
  have hR_card : R.card = r := by
    rw [Finset.card_insert_of_notMem hi₀_notMem, Finset.card_map, hR₀_card]
    omega
  let β : Fin (m + 1) → ℝ := μ - baryCoord (r - 1) R₀
  have hβ_sum : ∑ j : Fin (m + 1), β j = 0 := by
    have hμ_sum : ∑ j, μ j = 1 := (Geometry.mem_stdSimplex_iff.mp hμ).2
    have hb_sum : ∑ j, baryCoord (r - 1) R₀ j = 1 :=
      (Geometry.mem_stdSimplex_iff.mp
        (distinctBarycenterCoords_subset_stdSimplex (by omega : 1 ≤ r - 1)
          (baryCoord_mem_distinctBarycenterCoords hR₀_card))).2
    simp [β, Pi.sub_apply, Finset.sum_sub_distrib, hμ_sum, hb_sum]
  have hcomb_eq :
      vertexComb v (lam - baryCoord r R) = (((r - 1 : ℕ) : ℝ) / (r : ℝ)) • vertexComb w β := by
    rw [vertexComb_apply, Fin.sum_univ_succAbove _ i₀]
    have h0 : (lam - baryCoord r R) i₀ • v i₀ = 0 := by
      simp [R, baryCoord, hi₀]
    rw [h0, zero_add, vertexComb_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hne : i₀.succAbove j ≠ i₀ := Fin.succAbove_ne i₀ j
    have hmem_iff : i₀.succAbove j ∈ R ↔ j ∈ R₀ := by
      simp [R, emb, hne]
    rw [smul_smul]
    congr 1
    simp only [Pi.sub_apply, baryCoord, hmem_iff, β, μ, emb, Fin.coe_succAboveEmb]
    have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
    have hr1_ne : ((r - 1 : ℕ) : ℝ) ≠ 0 := hr1_pos.ne'
    split_ifs
    · field_simp
    · field_simp; ring
  have hnorm_le :
      ‖vertexComb v (lam - baryCoord r R)‖ ≤
        (((r - 1 : ℕ) : ℝ) / (r : ℝ)) * centralBound m (r - 1) := by
    rw [hcomb_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← hiso β hβ_sum]
    have hw'_sub :
        vertexComb w' β = vertexComb w' μ - ((r - 1 : ℕ) : ℝ)⁻¹ • ∑ j ∈ R₀, w' j := by
      rw [← vertexComb_baryCoord, vertexComb_apply, vertexComb_apply, vertexComb_apply]
      simp [β, sub_smul, Finset.sum_sub_distrib]
    rw [hw'_sub, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left hR₀_dist (by positivity)
  have hcb_le :
      ((((r - 1 : ℕ) : ℝ) / (r : ℝ)) * centralBound m (r - 1)) ^ 2 ≤
        centralBound (m + 1) r ^ 2 := by
    have hm_pos : (0 : ℝ) < m := by positivity
    rw [mul_pow, centralBound_def, centralBound_def, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    have hsub1 : m + 1 - (r - 1) = m + 2 - r := by omega
    have hsub2 : m + 1 + 1 - r = m + 2 - r := by omega
    rw [hsub1, hsub2, hr1_cast]
    simp only [Nat.cast_add, Nat.cast_one]
    have hm2r : (0 : ℝ) ≤ ((m + 2 - r : ℕ) : ℝ) := by positivity
    have hr1_ne : (r : ℝ) - 1 ≠ 0 := by linarith [hr1_pos, hr1_cast]
    field_simp
    have hrm_real : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hrm
    have hpoly :
        (r : ℝ) * ((m + 2 - r : ℕ) : ℝ) * (m : ℝ) -
          ((r : ℝ) - 1) * ((m + 2 - r : ℕ) : ℝ) * ((m : ℝ) + 1) =
        ((m + 2 - r : ℕ) : ℝ) * ((m : ℝ) + 1 - (r : ℝ)) := by ring
    have hnn : 0 ≤ ((m + 2 - r : ℕ) : ℝ) * ((m : ℝ) + 1 - (r : ℝ)) :=
      mul_nonneg hm2r (by linarith)
    linarith
  have hmin := minDistSq_le hA v lam (baryCoord_mem_distinctBarycenterCoords hR_card)
  have hsq_le :
      ‖vertexComb v (lam - baryCoord r R)‖ ^ 2 ≤
        ((((r - 1 : ℕ) : ℝ) / (r : ℝ)) * centralBound m (r - 1)) ^ 2 := by
    nlinarith [norm_nonneg (vertexComb v (lam - baryCoord r R)),
      show (0 : ℝ) ≤ (((r - 1 : ℕ) : ℝ) / (r : ℝ)) * centralBound m (r - 1) by
        rw [centralBound_def]; positivity]
  exact hmin.trans (hsq_le.trans hcb_le)

private theorem affineIndependent_of_interior_violation {d r : ℕ}
    {hA : (distinctBarycenterCoords d r).Nonempty}
    {v : Fin (d + 1) → EucSpace d} {lam : Fin (d + 1) → ℝ}
    (hlam : lam ∈ Geometry.stdSimplex d)
    (hint : ∀ i, 0 < lam i ∧ lam i < 1 / (r : ℝ))
    (hgt : centralBound d r ^ 2 < minDistSq (distinctBarycenterCoords d r) hA v lam)
    (hno_bdry : ∀ μ ∈ Geometry.stdSimplex d, (∀ i, μ i ≤ 1 / (r : ℝ)) →
      (∃ i₀, μ i₀ = 0 ∨ μ i₀ = 1 / (r : ℝ)) →
        minDistSq (distinctBarycenterCoords d r) hA v μ ≤ centralBound d r ^ 2) :
    AffineIndependent ℝ v := by
  by_contra hnot
  rw [affineIndependent_iff_of_fintype] at hnot
  push Not at hnot
  obtain ⟨c, hc_sum, hc_vsub, i₁, hci₁⟩ := hnot
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hc_sum (0 : EucSpace d),
    Finset.weightedVSubOfPoint_apply] at hc_vsub
  simp only [vsub_eq_sub, sub_zero] at hc_vsub
  let S_nz : Finset (Fin (d + 1)) := Finset.univ.filter fun i ↦ c i ≠ 0
  have hS_ne : S_nz.Nonempty := ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hci₁⟩⟩
  let step : Fin (d + 1) → ℝ := fun i ↦
    if 0 < c i then (1 / (r : ℝ) - lam i) / c i else -lam i / c i
  have hstep_pos : ∀ i ∈ S_nz, 0 < step i := by
    intro i hi
    have hci : c i ≠ 0 := (Finset.mem_filter.mp hi).2
    obtain ⟨h0, h1⟩ := hint i
    dsimp only [step]
    split_ifs with hpos
    · exact div_pos (by linarith) hpos
    · have hneg : c i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hci
      exact div_pos_of_neg_of_neg (by linarith) hneg
  let tStar : ℝ := (S_nz.image step).min' (hS_ne.image step)
  obtain ⟨iStar, hiStar_mem, htStar_eq⟩ :=
    Finset.mem_image.mp (Finset.min'_mem (S_nz.image step) (hS_ne.image step))
  have htStar_pos : 0 < tStar := by
    dsimp only [tStar]
    rw [← htStar_eq]
    exact hstep_pos iStar hiStar_mem
  let μ : Fin (d + 1) → ℝ := fun i ↦ lam i + tStar * c i
  have hμ_bounds : ∀ i : Fin (d + 1), 0 ≤ μ i ∧ μ i ≤ 1 / (r : ℝ) := by
    intro i
    obtain ⟨h0, h1⟩ := hint i
    by_cases hci : c i = 0
    · dsimp only [μ]
      rw [hci, mul_zero, add_zero]
      exact ⟨h0.le, h1.le⟩
    · have hi_mem : i ∈ S_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
      have ht_le : tStar ≤ step i :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem step hi_mem)
      by_cases hpos : 0 < c i
      · have hstep_eq : step i = (1 / (r : ℝ) - lam i) / c i :=
          ite_eq_left_iff.mpr fun h ↦ (h hpos).elim
        rw [hstep_eq, le_div_iff₀ hpos] at ht_le
        refine ⟨?_, ?_⟩ <;> dsimp only [μ] <;> nlinarith
      · have hneg : c i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hci
        have hstep_eq : step i = -lam i / c i := ite_eq_right_iff.mpr fun h ↦ (hpos h).elim
        rw [hstep_eq, le_div_iff_of_neg hneg] at ht_le
        refine ⟨?_, ?_⟩ <;> dsimp only [μ] <;> nlinarith
  have hμ_simp : μ ∈ Geometry.stdSimplex d := by
    rw [Geometry.mem_stdSimplex_iff]
    refine ⟨fun i ↦ (hμ_bounds i).1, ?_⟩
    simp only [μ, Finset.sum_add_distrib, ← Finset.mul_sum,
      (Geometry.mem_stdSimplex_iff.mp hlam).2, hc_sum, mul_zero, add_zero]
  have hμ_bdry : μ iStar = 0 ∨ μ iStar = 1 / (r : ℝ) := by
    have hci : c iStar ≠ 0 := (Finset.mem_filter.mp hiStar_mem).2
    dsimp only [μ, tStar]
    rw [← htStar_eq]
    dsimp only [step]
    split_ifs with hpos
    · right
      rw [div_mul_cancel₀ _ hci]
      ring
    · left
      rw [div_mul_cancel₀ _ hci]
      ring
  have hmin_eq :
      minDistSq (distinctBarycenterCoords d r) hA v μ =
        minDistSq (distinctBarycenterCoords d r) hA v lam := by
    simp only [minDistSq_def]
    congr 1
    refine Finset.image_congr fun α _ ↦ ?_
    have hv_eq : vertexComb v (μ - α) = vertexComb v (lam - α) := by
      simp only [vertexComb_apply, μ, Pi.sub_apply]
      have hexp :
          ∀ i : Fin (d + 1),
            (lam i + tStar * c i - α i) • v i =
              (lam i - α i) • v i + tStar • (c i • v i) := fun i ↦ by
        rw [sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg, add_smul, mul_smul]
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.smul_sum, hc_vsub, smul_zero, add_zero]
    rw [hv_eq]
  have hle_bdry := hno_bdry μ hμ_simp (fun i ↦ (hμ_bounds i).2) ⟨iStar, hμ_bdry⟩
  linarith

/-! ### Subcase 3c: Interior Gram-Optimality Contradiction and Proof of Lemma 7 -/

private theorem subcase_3c_interior_contradiction {d r : ℕ} (hd : 3 ≤ d) (hr : 2 ≤ r)
    (hrd : r ≤ d - 1) {hA : (distinctBarycenterCoords d r).Nonempty}
    {v : Fin (d + 1) → EucSpace d} (hunit : ∀ i, ‖v i‖ = 1) (hv : AffineIndependent ℝ v)
    {lam : Fin (d + 1) → ℝ} (hlam : lam ∈ Geometry.stdSimplex d)
    (hint : ∀ i, 0 < lam i ∧ lam i < 1 / (r : ℝ))
    (hmax : ∀ μ ∈ Geometry.stdSimplex d, (∀ i, μ i ≤ 1 / (r : ℝ)) →
      ∀ v' : Fin (d + 1) → EucSpace d, (∀ i, ‖v' i‖ = 1) →
        minDistSq (distinctBarycenterCoords d r) hA v' μ ≤
          minDistSq (distinctBarycenterCoords d r) hA v lam)
    (hgt : centralBound d r ^ 2 < minDistSq (distinctBarycenterCoords d r) hA v lam) :
    False := by
  let A := distinctBarycenterCoords d r
  let Φstar := minDistSq A hA v lam
  have hd_pos : (0 : ℝ) < d := by positivity
  have hr_pos : (0 : ℝ) < r := by positivity
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  have hcb_gt_inv_sq : 1 / ((r : ℝ) ^ 2) < centralBound d r ^ 2 := by
    rw [centralBound_def, Real.sq_sqrt (by positivity), Nat.cast_sub (by omega : r ≤ d + 1)]
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp
    have hr2 : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
    have hrd_real : (r : ℝ) + 1 ≤ d := by exact_mod_cast (show r + 1 ≤ d by omega)
    nlinarith
  have hΦ_gt_inv_sq : 1 / ((r : ℝ) ^ 2) < Φstar := hcb_gt_inv_sq.trans hgt
  have hΦ_pos : 0 < Φstar := lt_trans (by positivity) hΦ_gt_inv_sq
  have hr2Φ_gt_one : 1 < (r : ℝ) ^ 2 * Φstar := by
    have h := mul_lt_mul_of_pos_left hΦ_gt_inv_sq (sq_pos_of_pos hr_pos)
    rwa [mul_one_div_cancel (sq_pos_of_pos hr_pos).ne'] at h
  have hsqrtΦ_pos : 0 < Real.sqrt Φstar := Real.sqrt_pos.mpr hΦ_pos
  have hrΦ_gt_sqrtΦ : Real.sqrt Φstar < (r : ℝ) * Φstar := by
    have hsq : Φstar < ((r : ℝ) * Φstar) ^ 2 := by nlinarith
    have h1 := Real.sqrt_lt_sqrt hΦ_pos.le hsq
    rwa [Real.sqrt_sq (by positivity)] at h1
  let U : Set (Fin (d + 1) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) (1 / (r : ℝ))
  have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hlamU : lam ∈ U := fun i _ ↦ hint i
  have hmax_U : ∀ μ ∈ U ∩ Geometry.stdSimplex d,
      ∀ v' : Fin (d + 1) → EucSpace d, (∀ i, ‖v' i‖ = 1) →
        minDistSq A hA v' μ ≤ Φstar := fun μ ⟨hμU, hμS⟩ v' hv' ↦
    hmax μ hμS (fun i ↦ (hμU i trivial).2.le) v' hv'
  obtain ⟨⟨w, hw_nonneg, _, hw_sum, hm₁, hM₂⟩, hτ_nonneg⟩ :=
    gram_optimality_conditions (by omega : 1 ≤ d) hA
      (distinctBarycenterCoords_subset_stdSimplex (by omega : 1 ≤ r)) hunit hv hlam
      (fun i ↦ (hint i).1) hU_open hlamU hmax_U hΦ_pos
  let A₀ := activeBarycenters A hA v lam
  let τ := tauVec hv
  have hα_vals : ∀ α ∈ A₀, ∀ i, (0 ≤ α i) ∧ α i ^ 2 = (1 / (r : ℝ)) * α i := by
    intro α hα i
    have hαA := activeBarycenters_subset A hA v lam hα
    obtain ⟨R, _, rfl⟩ := mem_distinctBarycenterCoords_iff.mp hαA
    by_cases hi : i ∈ R
    · simp only [hi, ↓reduceIte]
      exact ⟨by positivity, by ring⟩
    · simp [hi]
  have hw_deg1 : ∀ i : Fin (d + 1), ∑ α ∈ A₀, w α * α i = lam i := by
    intro i
    have hi := congr_fun hm₁ i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul,
      mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul] at hi
    linarith
  have hw_deg2 : ∀ i : Fin (d + 1), ∑ α ∈ A₀, w α * α i ^ 2 = (1 / (r : ℝ)) * lam i := by
    intro i
    have heq :
        (∑ α ∈ A₀, w α * α i ^ 2) = (1 / (r : ℝ)) * ∑ α ∈ A₀, w α * α i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [(hα_vals α hα i).2]
      ring
    rw [heq, hw_deg1 i]
  have heq19 : ∀ i : Fin (d + 1), lam i * (1 / (r : ℝ) - lam i) = Φstar * (τ i * (1 - τ i)) := by
    intro i
    have hii := congr_fun₂ hM₂ i i
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.sub_apply,
      Matrix.diagonal_apply_eq, Pi.sub_apply, smul_eq_mul] at hii
    have hexp :
        (∑ α ∈ A₀, w α * ((lam i - α i) * (lam i - α i))) =
          lam i ^ 2 * (∑ α ∈ A₀, w α) - 2 * lam i * (∑ α ∈ A₀, w α * α i) +
            ∑ α ∈ A₀, w α * α i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ ↦ by ring
    rw [hexp, hw_sum, hw_deg1 i, hw_deg2 i] at hii
    linarith
  have hτ_bounds : ∀ i : Fin (d + 1), 0 < τ i ∧ τ i < 1 := by
    intro i
    obtain ⟨hl0, hl1⟩ := hint i
    have hprod_pos : 0 < Φstar * (τ i * (1 - τ i)) := by
      rw [← heq19 i]
      exact mul_pos hl0 (by linarith)
    have hτ1 : 0 < τ i * (1 - τ i) := pos_of_mul_pos_right hprod_pos hΦ_pos.le
    refine ⟨?_, ?_⟩
    · by_contra hle0
      push Not at hle0
      have h0 : τ i = 0 := le_antisymm hle0 (hτ_nonneg i)
      simp [h0] at hτ1
    · by_contra hge1
      push Not at hge1
      nlinarith [hτ_nonneg i]
  let t : Fin (d + 1) → ℝ := fun i ↦ lam i / τ i
  have ht_pos : ∀ i, 0 < t i := fun i ↦ div_pos (hint i).1 (hτ_bounds i).1
  have hlam_eq_tτ : ∀ i, lam i = τ i * t i := fun i ↦ by
    dsimp only [t]
    rw [mul_div_cancel₀ _ (hτ_bounds i).1.ne']
  have hrel_t : ∀ i, τ i * (t i ^ 2 - Φstar) = t i / (r : ℝ) - Φstar := by
    intro i
    have h := heq19 i
    rw [hlam_eq_tτ i] at h
    have hτ_ne : τ i ≠ 0 := (hτ_bounds i).1.ne'
    have hmul : τ i * (τ i * (t i ^ 2 - Φstar) - (t i / (r : ℝ) - Φstar)) = 0 := by
      calc
        τ i * (τ i * (t i ^ 2 - Φstar) - (t i / (r : ℝ) - Φstar)) =
            Φstar * (τ i * (1 - τ i)) - τ i * t i * (1 / (r : ℝ) - τ i * t i) := by ring
        _ = 0 := by rw [← h, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hτ_ne)
  have ht_sq_ne : ∀ i, t i ^ 2 ≠ Φstar := by
    intro i hsq
    have hti : t i = Real.sqrt Φstar := by
      rw [← hsq, Real.sqrt_sq (ht_pos i).le]
    have hrhs := hrel_t i
    rw [hsq, sub_self, mul_zero, hti] at hrhs
    have : Real.sqrt Φstar = (r : ℝ) * Φstar := by
      field_simp at hrhs
      linarith
    linarith
  have heq20 : ∀ i, τ i = (t i / (r : ℝ) - Φstar) / (t i ^ 2 - Φstar) := fun i ↦
    eq_div_of_mul_eq (sub_ne_zero.mpr (ht_sq_ne i)) (hrel_t i)
  have heq21 : ∀ {i j : Fin (d + 1)}, i ≠ j → Φstar ≤ t i * t j := by
    intro i j hij
    have hij_entry := congr_fun₂ hM₂ i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.sub_apply,
      Matrix.diagonal_apply_ne _ hij, Pi.sub_apply, smul_eq_mul, zero_sub, mul_neg] at hij_entry
    have hexp :
        (∑ α ∈ A₀, w α * ((lam i - α i) * (lam j - α j))) =
          lam i * lam j * (∑ α ∈ A₀, w α) - lam i * (∑ α ∈ A₀, w α * α j) -
            lam j * (∑ α ∈ A₀, w α * α i) + ∑ α ∈ A₀, w α * α i * α j := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ ↦ by ring
    rw [hexp, hw_sum, hw_deg1 j, hw_deg1 i] at hij_entry
    have hsum_nonneg : 0 ≤ ∑ α ∈ A₀, w α * α i * α j :=
      Finset.sum_nonneg fun α hα ↦
        mul_nonneg (mul_nonneg (hw_nonneg α hα) (hα_vals α hα i).1) (hα_vals α hα j).1
    have hprod_ge : Φstar * (τ i * τ j) ≤ lam i * lam j := by linarith
    rw [hlam_eq_tτ i, hlam_eq_tτ j] at hprod_ge
    have hτij_pos : 0 < τ i * τ j := mul_pos (hτ_bounds i).1 (hτ_bounds j).1
    exact le_of_mul_le_mul_left (by linarith) hτij_pos
  have hlam_sum : ∑ i, lam i = 1 := (Geometry.mem_stdSimplex_iff.mp hlam).2
  have hτ_sum : ∑ i, τ i = 1 := sum_tauVec hv
  by_cases hlow : ∃ i₀ : Fin (d + 1), t i₀ < Real.sqrt Φstar
  · -- Subcase 3c(ii): some t_{i₀} < √Φ*
    obtain ⟨i₀, hi₀_lt⟩ := hlow
    have hden₀_neg : t i₀ ^ 2 - Φstar < 0 := by
      have hsq : t i₀ ^ 2 < (Real.sqrt Φstar) ^ 2 :=
        sq_lt_sq' (by linarith [ht_pos i₀]) hi₀_lt
      rw [Real.sq_sqrt hΦ_pos.le] at hsq
      linarith
    have ht₀_lt_inv_r : t i₀ < 1 / (r : ℝ) := by
      have hτ0_lt1 : (t i₀ / (r : ℝ) - Φstar) / (t i₀ ^ 2 - Φstar) < 1 := by
        rw [← heq20 i₀]
        exact (hτ_bounds i₀).2
      have hnum_gt : t i₀ ^ 2 - Φstar < t i₀ / (r : ℝ) - Φstar :=
        (div_lt_one_of_neg hden₀_neg).mp hτ0_lt1
      have ht0_pos := ht_pos i₀
      have hdiv : t i₀ * (1 / (r : ℝ)) = t i₀ / (r : ℝ) := mul_one_div (t i₀) (r : ℝ)
      have hmul : t i₀ * t i₀ < t i₀ * (1 / (r : ℝ)) := by nlinarith
      exact lt_of_mul_lt_mul_left hmul ht0_pos.le
    have h1_sub_rt₀_pos : 0 < 1 - (r : ℝ) * t i₀ := by
      have h := mul_lt_mul_of_pos_left ht₀_lt_inv_r hr_pos
      rw [mul_one_div_cancel hr_ne] at h
      linarith
    have hrt₀_sub_1_ne : (r : ℝ) * t i₀ - 1 ≠ 0 := by linarith
    let c₀ : ℝ := (t i₀ - (r : ℝ) * Φstar) / ((r : ℝ) * t i₀ - 1)
    have hj_ineq : ∀ j ∈ (Finset.univ : Finset (Fin (d + 1))).erase i₀,
        1 / (r : ℝ) ≤ lam j + c₀ * τ j := by
      intro j hj
      have hji : i₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hprod_ij : Φstar ≤ t i₀ * t j := heq21 hji
      have htj_gt : Real.sqrt Φstar < t j := by
        by_contra hle
        push Not at hle
        have hmul_lt : t i₀ * t j < Real.sqrt Φstar * Real.sqrt Φstar :=
          mul_lt_mul'' hi₀_lt (lt_of_le_of_ne hle fun heq ↦ ht_sq_ne j (by
            rw [heq, Real.sq_sqrt hΦ_pos.le])) (ht_pos i₀).le (ht_pos j).le
        rw [Real.mul_self_sqrt hΦ_pos.le] at hmul_lt
        linarith
      have hdenj_pos : 0 < t j ^ 2 - Φstar := by
        have hsq : (Real.sqrt Φstar) ^ 2 < t j ^ 2 :=
          sq_lt_sq' (by linarith [hsqrtΦ_pos]) htj_gt
        rw [Real.sq_sqrt hΦ_pos.le] at hsq
        linarith
      have hident :
          lam j + c₀ * τ j - 1 / (r : ℝ) =
            ((t i₀ * t j - Φstar) * ((r : ℝ) ^ 2 * Φstar - 1)) /
              ((r : ℝ) * (t j ^ 2 - Φstar) * (1 - (r : ℝ) * t i₀)) := by
        rw [hlam_eq_tτ j, heq20 j]
        dsimp only [c₀]
        have hdenj_ne : t j ^ 2 - Φstar ≠ 0 := hdenj_pos.ne'
        have h1_ne : 1 - (r : ℝ) * t i₀ ≠ 0 := h1_sub_rt₀_pos.ne'
        field_simp
        ring
      have hrhs_nonneg :
          0 ≤ ((t i₀ * t j - Φstar) * ((r : ℝ) ^ 2 * Φstar - 1)) /
            ((r : ℝ) * (t j ^ 2 - Φstar) * (1 - (r : ℝ) * t i₀)) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
      linarith
    have hsum_erase_ge :
        (d : ℝ) / (r : ℝ) ≤
          (∑ j ∈ Finset.univ.erase i₀, lam j) + c₀ * (∑ j ∈ Finset.univ.erase i₀, τ j) := by
      have hsum := Finset.sum_le_sum hj_ineq
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      rwa [div_eq_mul_one_div]
    have hlam_erase : ∑ j ∈ Finset.univ.erase i₀, lam j = 1 - τ i₀ * t i₀ := by
      have hs := Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 1))) lam
        (Finset.mem_univ i₀)
      rw [hlam_sum, hlam_eq_tτ i₀] at hs
      linarith
    have hτ_erase : ∑ j ∈ Finset.univ.erase i₀, τ j = 1 - τ i₀ := by
      have hs := Finset.add_sum_erase (Finset.univ : Finset (Fin (d + 1))) τ
        (Finset.mem_univ i₀)
      linarith
    have hc₀_id : c₀ * (1 - τ i₀) = τ i₀ * t i₀ := by
      rw [heq20 i₀]
      dsimp only [c₀]
      have hden0_ne : t i₀ ^ 2 - Φstar ≠ 0 := hden₀_neg.ne
      have hrt₀_ne : t i₀ * (r : ℝ) - 1 ≠ 0 := by linarith
      have hrw : (r : ℝ) * t i₀ - 1 = t i₀ * (r : ℝ) - 1 := by ring
      rw [hrw]
      field_simp [hden0_ne, hrt₀_ne]
      ring
    rw [hlam_erase, hτ_erase, hc₀_id] at hsum_erase_ge
    have hdr_le : (d : ℝ) ≤ (r : ℝ) := by
      have h1 : (d : ℝ) / (r : ℝ) ≤ 1 := by linarith
      exact (div_le_one hr_pos).mp h1
    have hdr_nat : d ≤ r := Nat.cast_le.mp hdr_le
    omega
  · -- Subcase 3c(i): ∀ i, t_i > √Φ*, hence t_i > r Φ*
    push Not at hlow
    have ht_gt_rΦ : ∀ i : Fin (d + 1), (r : ℝ) * Φstar < t i := by
      intro i
      have hti_gt : Real.sqrt Φstar < t i :=
        lt_of_le_of_ne (hlow i) fun heq ↦ ht_sq_ne i (by rw [← heq, Real.sq_sqrt hΦ_pos.le])
      have hden_pos : 0 < t i ^ 2 - Φstar := by
        have hsq : (Real.sqrt Φstar) ^ 2 < t i ^ 2 := sq_lt_sq' (by linarith) hti_gt
        rw [Real.sq_sqrt hΦ_pos.le] at hsq
        linarith
      have hτ_pos := (hτ_bounds i).1
      rw [heq20 i] at hτ_pos
      have hnum_pos : 0 < t i / (r : ℝ) - Φstar :=
        (div_pos_iff_of_pos_right hden_pos).mp hτ_pos
      have hmul := mul_lt_mul_of_pos_left (show Φstar < t i / (r : ℝ) by linarith) hr_pos
      rwa [mul_div_cancel₀ _ hr_ne] at hmul
    have hrΦ_lt_one : (r : ℝ) * Φstar < 1 := by
      calc
        (r : ℝ) * Φstar = ∑ i : Fin (d + 1), τ i * ((r : ℝ) * Φstar) := by
          rw [← Finset.sum_mul, hτ_sum, one_mul]
        _ < ∑ i : Fin (d + 1), τ i * t i :=
          Finset.sum_lt_sum
            (fun i _ ↦ mul_le_mul_of_nonneg_left (ht_gt_rΦ i).le (hτ_bounds i).1.le)
            ⟨0, Finset.mem_univ 0, mul_lt_mul_of_pos_left (ht_gt_rΦ 0) (hτ_bounds 0).1⟩
        _ = 1 := by simp_rw [← hlam_eq_tτ, hlam_sum]
    have h1_sub_rΦ_pos : 0 < 1 - (r : ℝ) * Φstar := by linarith
    let hfun : ℝ → ℝ := fun x ↦ (r : ℝ) * (x ^ 2 - Φstar) / (x - (r : ℝ) * Φstar)
    let slope1 : ℝ := (r : ℝ) * (1 - 2 * (r : ℝ) * Φstar + Φstar) / (1 - (r : ℝ) * Φstar) ^ 2
    have hτ_hfun : ∀ i : Fin (d + 1), τ i * hfun (t i) = 1 := by
      intro i
      dsimp only [hfun]
      have hden_ne : t i - (r : ℝ) * Φstar ≠ 0 := (sub_pos.mpr (ht_gt_rΦ i)).ne'
      rw [mul_div_assoc', mul_left_comm, hrel_t i]
      field_simp
    have hjensen_pt : ∀ i : Fin (d + 1),
        hfun 1 + slope1 * (t i - 1) ≤ hfun (t i) := by
      intro i
      have hden_pos : 0 < t i - (r : ℝ) * Φstar := sub_pos.mpr (ht_gt_rΦ i)
      have hident :
          hfun (t i) - (hfun 1 + slope1 * (t i - 1)) =
            ((r : ℝ) * Φstar * ((r : ℝ) ^ 2 * Φstar - 1) * (t i - 1) ^ 2) /
              ((t i - (r : ℝ) * Φstar) * (1 - (r : ℝ) * Φstar) ^ 2) := by
        dsimp only [hfun, slope1]
        have hden_ne : t i - (r : ℝ) * Φstar ≠ 0 := hden_pos.ne'
        have h1_ne : 1 - (r : ℝ) * Φstar ≠ 0 := h1_sub_rΦ_pos.ne'
        field_simp
        ring
      have hrhs_nonneg :
          0 ≤ ((r : ℝ) * Φstar * ((r : ℝ) ^ 2 * Φstar - 1) * (t i - 1) ^ 2) /
            ((t i - (r : ℝ) * Φstar) * (1 - (r : ℝ) * Φstar) ^ 2) :=
        div_nonneg
          (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _))
          (by positivity)
      linarith
    have hjensen_sum :
        hfun 1 ≤ ((d : ℝ) + 1) := by
      have hmul_le : ∀ i : Fin (d + 1),
          τ i * hfun 1 + slope1 * (τ i * t i - τ i) ≤ 1 := by
        intro i
        have hi := mul_le_mul_of_nonneg_left (hjensen_pt i) (hτ_bounds i).1.le
        rw [hτ_hfun i] at hi
        linarith
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hmul_le i
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, hτ_sum, one_mul, ← hlam_eq_tτ, hlam_sum, sub_self, mul_zero,
        add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_one] at hsum
      linarith
    dsimp only [hfun] at hjensen_sum
    rw [one_pow, div_le_iff₀ h1_sub_rΦ_pos] at hjensen_sum
    have hΦ_le_cb : Φstar ≤ centralBound d r ^ 2 := by
      rw [centralBound_def, Real.sq_sqrt (by positivity), Nat.cast_sub (by omega : r ≤ d + 1)]
      simp only [Nat.cast_add, Nat.cast_one]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith

private theorem continuous_fin_sum {X M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] {n : ℕ} (f : Fin n → X → M)
    (hf : ∀ i, Continuous (f i)) :
    Continuous fun x ↦ ∑ i : Fin n, f i x := by
  induction n with
  | zero =>
    simpa [Fin.sum_univ_zero] using (continuous_const : Continuous fun _ : X ↦ (0 : M))
  | succ m ih =>
    have heq : (fun x ↦ ∑ i : Fin (m + 1), f i x) =
        fun x ↦ f 0 x + ∑ j : Fin m, f j.succ x := by
      ext x
      exact Fin.sum_univ_succ fun i ↦ f i x
    rw [heq]
    exact (hf 0).add (ih (fun j ↦ f j.succ) fun j ↦ hf j.succ)

private theorem continuous_finset_inf' {X ι α : Type*} [TopologicalSpace X] [LinearOrder α]
    [TopologicalSpace α] [OrderClosedTopology α] (s : Finset ι) (hs : s.Nonempty)
    (f : ι → X → α) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ s.inf' hs (fun i ↦ f i x) := by
  induction s using Finset.cons_induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | cons a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using hf a (Finset.mem_cons_self a ∅)
    · have hfn :
          (fun x ↦ (Finset.cons a t hat).inf' hs (fun i ↦ f i x)) =
            fun x ↦ min (f a x) (t.inf' ht (fun i ↦ f i x)) := by
        ext x
        exact Finset.inf'_cons ht (fun i ↦ f i x)
      rw [hfn]
      exact (hf a (Finset.mem_cons_self a t)).min
        (ih ht fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi)))

private noncomputable def coordsToEuc {d : ℕ} (M : Fin (d + 1) → Fin d → ℝ) :
    Fin (d + 1) → EucSpace d :=
  fun i ↦ WithLp.toLp 2 (M i)

private theorem continuous_minDistSq_coords {d : ℕ} (A : Finset (Fin (d + 1) → ℝ))
    (hA : A.Nonempty) :
    Continuous fun p : (Fin (d + 1) → Fin d → ℝ) × (Fin (d + 1) → ℝ) ↦
      minDistSq A hA (coordsToEuc p.1) p.2 := by
  have heq :
      (fun p : (Fin (d + 1) → Fin d → ℝ) × (Fin (d + 1) → ℝ) ↦
          minDistSq A hA (coordsToEuc p.1) p.2) =
        fun p ↦ A.inf' hA (fun α ↦ ‖vertexComb (coordsToEuc p.1) (p.2 - α)‖ ^ 2) := by
    ext p
    rw [minDistSq_def]
    apply le_antisymm
    · rw [Finset.le_inf'_iff]
      intro α hα
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hα)
    · rw [Finset.inf'_le_iff]
      have hy_mem := Finset.min'_mem
        (A.image fun α ↦ ‖vertexComb (coordsToEuc p.1) (p.2 - α)‖ ^ 2) (hA.image _)
      obtain ⟨α, hα, hval⟩ := Finset.mem_image.mp hy_mem
      exact ⟨α, hα, hval.le⟩
  rw [heq]
  refine continuous_finset_inf' A hA _ fun α _ ↦ ?_
  have hfn :
      (fun p : (Fin (d + 1) → Fin d → ℝ) × (Fin (d + 1) → ℝ) ↦
          ‖vertexComb (coordsToEuc p.1) (p.2 - α)‖ ^ 2) =
        fun p ↦ ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          (p.2 i - α i) * (∑ k : Fin d, p.1 j k * p.1 i k) * (p.2 j - α j) := by
    ext p
    rw [norm_vertexComb_sq]
    have hdot :
        dotProduct (p.2 - α) (gramMatrix (coordsToEuc p.1) *ᵥ (p.2 - α)) =
          ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            (p.2 i - α i) * gramMatrix (coordsToEuc p.1) i j * (p.2 j - α j) := by
      simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdot]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [gramMatrix_apply, coordsToEuc, PiLp.inner_apply]
  rw [hfn]
  refine continuous_fin_sum _ fun i ↦ continuous_fin_sum _ fun j ↦ ?_
  have hci : Continuous fun p : (Fin (d + 1) → Fin d → ℝ) × (Fin (d + 1) → ℝ) ↦
      p.2 i - α i := ((continuous_apply i).comp continuous_snd).sub continuous_const
  have hcj : Continuous fun p : (Fin (d + 1) → Fin d → ℝ) × (Fin (d + 1) → ℝ) ↦
      p.2 j - α j := ((continuous_apply j).comp continuous_snd).sub continuous_const
  have hinner : Continuous fun p : (Fin (d + 1) → Fin d → ℝ) × (Fin (d + 1) → ℝ) ↦
      ∑ k : Fin d, p.1 j k * p.1 i k := by
    refine continuous_fin_sum _ fun k ↦ ?_
    have hk : ∀ m : Fin (d + 1),
        Continuous fun p : (Fin (d + 1) → Fin d → ℝ) × (Fin (d + 1) → ℝ) ↦ p.1 m k :=
      fun m ↦ (continuous_apply k).comp ((continuous_apply m).comp continuous_fst)
    exact (hk j).mul (hk i)
  exact (hci.mul hinner).mul hcj

private theorem spherical_maximizer_le_centralBound_sq {m r : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m + 1)
    (ih : ∀ m' < m + 2, ∀ r', 1 ≤ r' → r' ≤ m' + 1 →
      ∀ (w' : Fin (m' + 1) → EucSpace m'), (∀ j, ‖w' j‖ ≤ 1) →
        ∀ μ ∈ Geometry.stdSimplex m', (∀ j, μ j ≤ 1 / (r' : ℝ)) →
          ∃ R₀ : Finset (Fin (m' + 1)), R₀.card = r' ∧
            ‖(r' : ℝ)⁻¹ • (∑ j ∈ R₀, w' j) - vertexComb w' μ‖ ≤ centralBound m' r')
    {hA : (distinctBarycenterCoords (m + 2) r).Nonempty}
    {v : Fin (m + 2 + 1) → EucSpace (m + 2)} (hv_unit : ∀ i, ‖v i‖ = 1)
    {lam : Fin (m + 2 + 1) → ℝ} (hlam_simp : lam ∈ Geometry.stdSimplex (m + 2))
    (hlam_le : ∀ i, lam i ≤ 1 / (r : ℝ))
    (hmax_sph : ∀ μ ∈ Geometry.stdSimplex (m + 2), (∀ i, μ i ≤ 1 / (r : ℝ)) →
      ∀ v' : Fin (m + 2 + 1) → EucSpace (m + 2), (∀ i, ‖v' i‖ = 1) →
        minDistSq (distinctBarycenterCoords (m + 2) r) hA v' μ ≤
          minDistSq (distinctBarycenterCoords (m + 2) r) hA v lam) :
    minDistSq (distinctBarycenterCoords (m + 2) r) hA v lam ≤ centralBound (m + 2) r ^ 2 := by
  by_contra hnot
  push Not at hnot
  have hm : 2 ≤ m + 1 := by omega
  have hno_bdry : ∀ μ ∈ Geometry.stdSimplex (m + 1 + 1), (∀ i, μ i ≤ 1 / (r : ℝ)) →
      (∃ i₀, μ i₀ = 0 ∨ μ i₀ = 1 / (r : ℝ)) →
        minDistSq (distinctBarycenterCoords (m + 1 + 1) r) hA v μ ≤
          centralBound (m + 1 + 1) r ^ 2 := by
    rintro μ hμ hμ_le ⟨i₀, hi₀ | hi₀⟩
    · exact subcase_3a_coord_zero hm hr hrm
        (fun w' hw' ν hν hν_le ↦ ih (m + 1) (by omega) r (by omega) (by omega) w' hw' ν hν hν_le)
        v (fun i ↦ (hv_unit i).le) hμ hμ_le hi₀
    · exact subcase_3b_coord_inv_r hm hr hrm
        (fun w' hw' ν hν hν_le ↦
          ih (m + 1) (by omega) (r - 1) (by omega) (by omega) w' hw' ν hν hν_le)
        v (fun i ↦ (hv_unit i).le) hμ hμ_le hi₀
  have hint : ∀ i : Fin (m + 1 + 1 + 1), 0 < lam i ∧ lam i < 1 / (r : ℝ) := by
    intro i
    have h0 : 0 ≤ lam i := (Geometry.mem_stdSimplex_iff.mp hlam_simp).1 i
    have h1 : lam i ≤ 1 / (r : ℝ) := hlam_le i
    refine ⟨lt_of_le_of_ne h0 fun heq ↦ ?_, lt_of_le_of_ne h1 fun heq ↦ ?_⟩
    · linarith [hno_bdry lam hlam_simp hlam_le ⟨i, Or.inl heq.symm⟩]
    · linarith [hno_bdry lam hlam_simp hlam_le ⟨i, Or.inr heq⟩]
  have hv_aff : AffineIndependent ℝ v :=
    affineIndependent_of_interior_violation hlam_simp hint hnot hno_bdry
  exact subcase_3c_interior_contradiction (by omega : 3 ≤ m + 2) hr (by omega : r ≤ m + 2 - 1)
    hv_unit hv_aff hlam_simp hint hmax_sph hnot

private theorem covering_case_three {m r : ℕ} (hr : 2 ≤ r) (hrm : r ≤ m + 1)
    (ih : ∀ m' < m + 2, ∀ r', 1 ≤ r' → r' ≤ m' + 1 →
      ∀ (w' : Fin (m' + 1) → EucSpace m'), (∀ j, ‖w' j‖ ≤ 1) →
        ∀ μ ∈ Geometry.stdSimplex m', (∀ j, μ j ≤ 1 / (r' : ℝ)) →
          ∃ R₀ : Finset (Fin (m' + 1)), R₀.card = r' ∧
            ‖(r' : ℝ)⁻¹ • (∑ j ∈ R₀, w' j) - vertexComb w' μ‖ ≤ centralBound m' r')
    (v₀ : Fin (m + 2 + 1) → EucSpace (m + 2)) (hv₀ : ∀ i, ‖v₀ i‖ ≤ 1)
    {lam₀ : Fin (m + 2 + 1) → ℝ} (hlam₀ : lam₀ ∈ Geometry.stdSimplex (m + 2))
    (hle₀ : ∀ i, lam₀ i ≤ 1 / (r : ℝ)) :
    ∃ R : Finset (Fin (m + 2 + 1)), R.card = r ∧
      ‖(r : ℝ)⁻¹ • (∑ i ∈ R, v₀ i) - vertexComb v₀ lam₀‖ ≤ centralBound (m + 2) r := by
  let d := m + 2
  have hA : (distinctBarycenterCoords d r).Nonempty := distinctBarycenterCoords_nonempty (by omega)
  let A := distinctBarycenterCoords d r
  let C_prod : Set (Fin (d + 1) → Fin d → ℝ) :=
    (Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1) ∩
      (⋂ i : Fin (d + 1), {M | ∑ k : Fin d, (M i k) ^ 2 ≤ 1})
  let K : Set (Fin (d + 1) → ℝ) :=
    (Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) (1 / (r : ℝ))) ∩ {μ | ∑ i, μ i = 1}
  have hK_iff : ∀ {μ : Fin (d + 1) → ℝ},
      μ ∈ K ↔ μ ∈ Geometry.stdSimplex d ∧ ∀ i, μ i ≤ 1 / (r : ℝ) := by
    intro μ
    simp only [K, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left,
      Set.mem_ofPred_eq, Geometry.mem_stdSimplex_iff]
    exact ⟨fun ⟨hb, hs⟩ ↦ ⟨⟨fun i ↦ (hb i).1, hs⟩, fun i ↦ (hb i).2⟩,
      fun ⟨⟨h0, hs⟩, h1⟩ ↦ ⟨fun i ↦ ⟨h0 i, h1 i⟩, hs⟩⟩
  have hmem_C : ∀ {v' : Fin (d + 1) → EucSpace d}, (∀ i, ‖v' i‖ ≤ 1) →
      (fun i ↦ (v' i).ofLp) ∈ C_prod := by
    intro v' hv'
    have hsq : ∀ i, ∑ k : Fin d, ((v' i).ofLp k) ^ 2 ≤ 1 := fun i ↦ by
      have hn : ‖v' i‖ ^ 2 = ∑ k : Fin d, ((v' i).ofLp k) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [sq]
      nlinarith [hv' i, norm_nonneg (v' i)]
    refine ⟨fun i _ k _ ↦ ?_, Set.mem_iInter.mpr hsq⟩
    have hk : ((v' i).ofLp k) ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans (hsq i)
    exact ⟨by nlinarith, by nlinarith⟩
  have hC_comp : IsCompact C_prod := by
    refine (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right ?_
    refine isClosed_iInter fun i ↦ isClosed_le (continuous_fin_sum _ fun k ↦ ?_) continuous_const
    exact ((continuous_apply k).comp (continuous_apply i)).pow 2
  have hK_comp : IsCompact K := (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_eq (continuous_fin_sum _ fun i ↦ continuous_apply i) continuous_const)
  have hp₀_mem : (fun i ↦ (v₀ i).ofLp, lam₀) ∈ C_prod ×ˢ K :=
    ⟨hmem_C hv₀, hK_iff.mpr ⟨hlam₀, hle₀⟩⟩
  obtain ⟨⟨M₁, lam⟩, ⟨hM₁_C, hlam_K⟩, hmax_prod⟩ :=
    (hC_comp.prod hK_comp).exists_isMaxOn ⟨(fun i ↦ (v₀ i).ofLp, lam₀), hp₀_mem⟩
      (continuous_minDistSq_coords A hA).continuousOn
  rw [isMaxOn_iff] at hmax_prod
  obtain ⟨hlam_simp, hlam_le⟩ := hK_iff.mp hlam_K
  have hv₁_ball : ∀ i, ‖coordsToEuc M₁ i‖ ≤ 1 := by
    intro i
    have hsq : ‖coordsToEuc M₁ i‖ ^ 2 = ∑ k : Fin d, (M₁ i k) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [coordsToEuc, sq]
    have hle1 : ∑ k : Fin d, (M₁ i k) ^ 2 ≤ 1 := Set.mem_iInter.mp hM₁_C.2 i
    nlinarith [norm_nonneg (coordsToEuc M₁ i)]
  obtain ⟨v, hv_unit, hv_lift⟩ :=
    exists_spherical_configuration_minDistSq_ge (by omega : 1 ≤ d) hA
      (distinctBarycenterCoords_subset_stdSimplex (by omega : 1 ≤ r)) (coordsToEuc M₁) hv₁_ball
      hlam_simp
  have hmax_all : ∀ (v' : Fin (d + 1) → EucSpace d), (∀ i, ‖v' i‖ ≤ 1) →
      ∀ μ ∈ Geometry.stdSimplex d, (∀ i, μ i ≤ 1 / (r : ℝ)) →
        minDistSq A hA v' μ ≤ minDistSq A hA v lam := fun v' hv' μ hμ hμ_le ↦ by
    have h1 := hmax_prod (fun i ↦ (v' i).ofLp, μ) ⟨hmem_C hv', hK_iff.mpr ⟨hμ, hμ_le⟩⟩
    exact h1.trans hv_lift
  have hopt_le : minDistSq A hA v lam ≤ centralBound d r ^ 2 :=
    spherical_maximizer_le_centralBound_sq hr hrm ih hv_unit hlam_simp hlam_le
      (fun μ hμ hμ_le v' hv' ↦ hmax_all v' (fun i ↦ (hv' i).le) μ hμ hμ_le)
  have hv₀_le : minDistSq A hA v₀ lam₀ ≤ centralBound d r ^ 2 :=
    (hmax_all v₀ hv₀ lam₀ hlam₀ hle₀).trans hopt_le
  obtain ⟨α, hαA, hα_eq⟩ := exists_mem_eq_minDistSq A hA v₀ lam₀
  obtain ⟨R, hR_card, rfl⟩ := mem_distinctBarycenterCoords_iff.mp hαA
  refine ⟨R, hR_card, ?_⟩
  have hsq : ‖(r : ℝ)⁻¹ • (∑ i ∈ R, v₀ i) - vertexComb v₀ lam₀‖ ^ 2 ≤ centralBound d r ^ 2 := by
    have hv_sub : (r : ℝ)⁻¹ • (∑ i ∈ R, v₀ i) - vertexComb v₀ lam₀ =
        -(vertexComb v₀ (lam₀ - baryCoord r R)) := by
      rw [← vertexComb_baryCoord, vertexComb_apply, vertexComb_apply, vertexComb_apply]
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      abel
    have hb_eq : baryCoord r R = fun i ↦ if i ∈ R then (1 : ℝ) / (r : ℝ) else 0 := rfl
    rw [hv_sub, norm_neg, hb_eq, hα_eq]
    exact hv₀_le
  have hcb_nonneg : 0 ≤ centralBound d r := by rw [centralBound_def]; exact Real.sqrt_nonneg _
  nlinarith [norm_nonneg ((r : ℝ)⁻¹ • (∑ i ∈ R, v₀ i) - vertexComb v₀ lam₀)]

/-- Lemma 7 (`\label{lem:covering_without_repetitions}`, unit-ball form): for any dimension $d$,
any integer $1 \le r \le d + 1$, any vertices $v_0, \dots, v_d \in B^d \subset \mathbb{R}^d$ with
$\lVert v_i \rVert \le 1$, and any barycentric weights $\lambda \in \Delta_d$ satisfying
$\lambda_i \le 1 / r$ for all $i$, there exists an $r$-element subset
$R \subseteq \{0, \dots, d\}$ such that
$\left\lVert \frac{1}{r} \sum_{i \in R} v_i - V \lambda \right\rVert \le S_{d,r}$. -/
theorem exists_finset_card_norm_barycenter_sub_le_centralBound {d r : ℕ} (hr : 1 ≤ r)
    (hrd : r ≤ d + 1) (v : Fin (d + 1) → EucSpace d) (hv : ∀ i, ‖v i‖ ≤ 1)
    {lam : Fin (d + 1) → ℝ} (hlam : lam ∈ Geometry.stdSimplex d)
    (hle : ∀ i, lam i ≤ 1 / (r : ℝ)) :
    ∃ R : Finset (Fin (d + 1)), R.card = r ∧
      ‖(r : ℝ)⁻¹ • (∑ i ∈ R, v i) - vertexComb v lam‖ ≤ centralBound d r := by
  induction d using Nat.strong_induction_on generalizing r with
  | ind d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hr1 : r = 1 := by omega
      subst hr1
      refine ⟨{0}, Finset.card_singleton 0, ?_⟩
      have hzero : ((1 : ℕ) : ℝ)⁻¹ • (∑ i ∈ ({0} : Finset (Fin 1)), v i) - vertexComb v lam = 0 :=
        Subsingleton.elim _ _
      rw [hzero, norm_zero, centralBound_def]
      exact Real.sqrt_nonneg _
    · by_cases hr1 : r = 1
      · subst hr1
        simpa only [Nat.cast_one] using covering_case_r_eq_one hd_pos v hv hlam
      · by_cases hr_succ : r = d + 1
        · subst hr_succ
          exact covering_case_r_eq_succ v hlam hle
        · by_cases hr_d : r = d
          · subst hr_d
            exact covering_case_r_eq_d hd_pos v hv hlam hle
          · rcases d with _ | _ | m
            · omega
            · omega
            · exact covering_case_three (by omega) (by omega)
                (fun m' hm' r' hr' hr'm w' hw' μ hμ hμ_le ↦
                  ih m' hm' hr' hr'm w' hw' hμ hμ_le)
                v hv hlam hle

/-- Lemma 7 (`\label{lem:covering_without_repetitions}`, closed-ball form): if
$v_0, \dots, v_d \in \mathbb{R}^d$ lie in a closed ball $\overline{B}(c_0, \delta)$ ($\delta \ge 0$)
and $\lambda \in \Delta_d$ satisfies $\lambda_i \le 1 / r$ ($1 \le r \le d + 1$), then there exists
an $r$-element subset $R \subseteq \{0, \dots, d\}$ such that
$\left\lVert \frac{1}{r} \sum_{i \in R} v_i - V \lambda \right\rVert \le S_{d,r}\,\delta$. -/
theorem exists_finset_card_norm_barycenter_sub_le_centralBound_ball {d r : ℕ} (hr : 1 ≤ r)
    (hrd : r ≤ d + 1) (v : Fin (d + 1) → EucSpace d) (c₀ : EucSpace d) {δ : ℝ} (hδ : 0 ≤ δ)
    (hv : ∀ i, ‖v i - c₀‖ ≤ δ) {lam : Fin (d + 1) → ℝ} (hlam : lam ∈ Geometry.stdSimplex d)
    (hle : ∀ i, lam i ≤ 1 / (r : ℝ)) :
    ∃ R : Finset (Fin (d + 1)), R.card = r ∧
      ‖(r : ℝ)⁻¹ • (∑ i ∈ R, v i) - vertexComb v lam‖ ≤ centralBound d r * δ := by
  have hlam_sum : ∑ i, lam i = 1 := (Geometry.mem_stdSimplex_iff.mp hlam).2
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hsum_c₀ : ∀ {R : Finset (Fin (d + 1))}, R.card = r →
      (r : ℝ)⁻¹ • (∑ _i ∈ R, c₀) = c₀ := by
    intro R hR_card
    have h1 : (∑ _i ∈ R, c₀) = (∑ _i ∈ R, (1 : ℝ)) • c₀ := by
      rw [Finset.sum_smul]
      simp
    have h2 : (∑ _i ∈ R, (1 : ℝ)) = (r : ℝ) := by
      rw [Finset.sum_const, hR_card, nsmul_eq_mul, mul_one]
    rw [h1, h2, inv_smul_smul₀ hr_pos.ne']
  rcases hδ.eq_or_lt with rfl | hδ_pos
  · obtain ⟨R, _, hR_card⟩ :=
      Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (d + 1))))
        (by simpa using hrd)
    refine ⟨R, hR_card, ?_⟩
    have hv_eq : ∀ i, v i = c₀ := fun i ↦ sub_eq_zero.mp (norm_le_zero_iff.mp (hv i))
    have hdiff_zero : (r : ℝ)⁻¹ • (∑ i ∈ R, v i) - vertexComb v lam = 0 := by
      simp only [vertexComb_apply, hv_eq, ← Finset.sum_smul, hlam_sum, one_smul]
      rw [hsum_c₀ hR_card, sub_self]
    rw [hdiff_zero, norm_zero, mul_zero]
  · let u : Fin (d + 1) → EucSpace d := fun i ↦ δ⁻¹ • (v i - c₀)
    have hu_ball : ∀ i, ‖u i‖ ≤ 1 := fun i ↦ by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ_pos)]
      exact (inv_mul_le_one₀ hδ_pos).mpr (hv i)
    obtain ⟨R, hR_card, hR_dist⟩ :=
      exists_finset_card_norm_barycenter_sub_le_centralBound hr hrd u hu_ball hlam hle
    refine ⟨R, hR_card, ?_⟩
    have hscale :
        (r : ℝ)⁻¹ • (∑ i ∈ R, v i) - vertexComb v lam =
          δ • ((r : ℝ)⁻¹ • (∑ i ∈ R, u i) - vertexComb u lam) := by
      have hv_u : ∀ i, v i = δ • u i + c₀ := fun i ↦ by
        dsimp only [u]
        rw [smul_inv_smul₀ hδ_pos.ne', sub_add_cancel]
      have hbar :
          (r : ℝ)⁻¹ • (∑ i ∈ R, v i) = δ • ((r : ℝ)⁻¹ • ∑ i ∈ R, u i) + c₀ := by
        simp_rw [hv_u, Finset.sum_add_distrib, ← Finset.smul_sum, smul_add,
          smul_comm (r : ℝ)⁻¹ δ]
        rw [hsum_c₀ hR_card]
      have hcomb : vertexComb v lam = δ • vertexComb u lam + c₀ := by
        simp only [vertexComb_apply, hv_u, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
          hlam_sum, one_smul, smul_comm _ δ, ← Finset.smul_sum]
      rw [hbar, hcomb, add_sub_add_right_eq_sub, smul_sub]
    rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right hR_dist hδ_pos.le

end Papers.arxiv_2606_25854
