module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. H. Hai, V. S. T. Long, N. M. Nam, and
   N. D. Yen, "Stability Analysis of Generalized Multi-Source Weber Problems",
   arXiv:2609.16703 (v1), https://arxiv.org/abs/2609.16703v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_16703.LocalStability

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Convex.Gauge.Basic

/-!
# Planar Euclidean Fermat-Torricelli Benchmarks for Local Solution Stability

Planar Euclidean Fermat-Torricelli geometry and two-facility benchmarks for the local optimal
solution mapping of the generalized multi-source Weber problem (GMWP) from N. H. Hai, V. S. T.
Long, N. M. Nam, and N. D. Yen, *Stability Analysis of Generalized Multi-Source Weber Problems*
(`arXiv:2609.16703v1`), including the inactive-facility witness for the clustering proof, the
four-point benchmark with facility-demand coincidence $\bar{x}^2 \in \bar{A}$, and a seven-point
repaired configuration satisfying non-collinearity on all active attraction sets.

## Main declarations

- `MultiSourceWeber.euc2`, `MultiSourceWeber.norm_euc2_sq`, `MultiSourceWeber.ex59UnitBall`,
  `MultiSourceWeber.strictConvex_ex59UnitBall`: planar Euclidean coordinates and strict convexity of
  the closed unit ball $\mathbb{B}[0; 1] \subseteq \mathbb{R}^2$.
- `MultiSourceWeber.ex57UnattractiveData`, `MultiSourceWeber.ex57UnattractiveWitness`,
  `MultiSourceWeber.injective_ex57UnattractiveData`,
  `MultiSourceWeber.ex57Unattractive_mem_graph_gmwpLocalSol`,
  `MultiSourceWeber.pairwise_disjoint_attractionSet_ex57Unattractive`,
  `MultiSourceWeber.not_collinear_active_attractionSet_ex57Unattractive`,
  `MultiSourceWeber.not_isGMWPStrictLocalMin_ex57Unattractive`: $3$-demand, $2$-facility planar
  witness with an inactive facility ($\widehat{J} = \{0\} \ne J$) where local optimality is
  non-strict while $S_{\mathrm{loc}}$ remains inner semicontinuous.
- `MultiSourceWeber.ex59BaseData`, `MultiSourceWeber.ex59Witness`,
  `MultiSourceWeber.gmwpObj_ex59_lt_of_mem_ball_one_div_100`,
  `MultiSourceWeber.isGMWPStrictLocalMin_ex59`, `MultiSourceWeber.ex59Witness_mem_gmwpLocalSol`,
  `MultiSourceWeber.attractionSet_ex59_zero`, `MultiSourceWeber.attractionSet_ex59_one`,
  `MultiSourceWeber.pairwise_disjoint_attractionSet_ex59`,
  `MultiSourceWeber.not_collinear_attractionSet_ex59_zero`,
  `MultiSourceWeber.nonempty_and_collinear_attractionSet_ex59_one`,
  `MultiSourceWeber.not_strictConvexOn_ball_norm_sub_ex59_three`,
  `MultiSourceWeber.isInnerSemicontinuousAt_gmwpLocalSol_ex59`,
  `MultiSourceWeber.ex59Witness_one_mem_range_ex59BaseData`: $4$-demand planar benchmark with
  $\varepsilon = 1/100$ strict local optimality, inner semicontinuity, and $\bar{x}^2 \in \bar{A}$.
- `MultiSourceWeber.ex59RepairedData`, `MultiSourceWeber.ex59RepairedWitness`,
  `MultiSourceWeber.injective_ex59RepairedData`,
  `MultiSourceWeber.ex59Repaired_mem_graph_gmwpLocalSol`,
  `MultiSourceWeber.pairwise_disjoint_attractionSet_ex59Repaired`,
  `MultiSourceWeber.not_collinear_active_attractionSet_ex59Repaired`,
  `MultiSourceWeber.isInnerSemicontinuousAt_gmwpLocalSol_ex59Repaired`,
  `MultiSourceWeber.ex59RepairedWitness_one_mem_range_ex59RepairedData`: $7$-demand repaired planar
  configuration satisfying pairwise disjointness and non-collinearity on all active facilities with
  $\bar{x}_{\mathrm{rep}}^2 \in \bar{A}_{\mathrm{rep}}$.

## Source correspondence

Source preprint: `arXiv:2609.16703v1` (`HLNY-GMWP-260915.tex`, Section 5, `\label{sec5}`).

- `\label{main_result_3}` (inactive-facility proof-step analysis): `ex57UnattractiveData`,
  `ex57UnattractiveWitness`, `injective_ex57UnattractiveData`,
  `ex57Unattractive_mem_graph_gmwpLocalSol`, `pairwise_disjoint_attractionSet_ex57Unattractive`,
  `not_collinear_active_attractionSet_ex57Unattractive`,
  `not_isGMWPStrictLocalMin_ex57Unattractive`.
- `\label{phanvd}`: `euc2`, `norm_euc2_sq`, `ex59UnitBall`, `strictConvex_ex59UnitBall`,
  `ex59BaseData`, `ex59Witness`, `gmwpObj_ex59_lt_of_mem_ball_one_div_100`,
  `isGMWPStrictLocalMin_ex59`, `ex59Witness_mem_gmwpLocalSol`, `attractionSet_ex59_zero`,
  `attractionSet_ex59_one`, `pairwise_disjoint_attractionSet_ex59`,
  `not_collinear_attractionSet_ex59_zero`, `nonempty_and_collinear_attractionSet_ex59_one`,
  `not_strictConvexOn_ball_norm_sub_ex59_three`, `isInnerSemicontinuousAt_gmwpLocalSol_ex59`,
  `ex59Witness_one_mem_range_ex59BaseData`, `ex59RepairedData`, `ex59RepairedWitness`,
  `injective_ex59RepairedData`, `ex59Repaired_mem_graph_gmwpLocalSol`,
  `pairwise_disjoint_attractionSet_ex59Repaired`,
  `not_collinear_active_attractionSet_ex59Repaired`,
  `isInnerSemicontinuousAt_gmwpLocalSol_ex59Repaired`,
  `ex59RepairedWitness_one_mem_range_ex59RepairedData`.
-/

@[expose] public section

open Set

namespace Papers.arxiv_2609_16703.MultiSourceWeber

private lemma norm_coord_sub_le_piLp {n r : ℕ}
    (u v : PiLp 2 (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin n))) (q : Fin r) :
    ‖u q - v q‖ ≤ ‖u - v‖ := by
  rw [← PiLp.sub_apply, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    PiLp.norm_sq_eq_of_L2 _ (u - v)]
  exact Finset.single_le_sum (fun s _ ↦ sq_nonneg ‖(u - v) s‖) (Finset.mem_univ q)

/-! ### Two-dimensional Euclidean Weber geometry and Fermat-Torricelli benchmarks -/

/-- Canonical constructor for $(u, v) \in \mathbb{R}^2$ in `EuclideanSpace ℝ (Fin 2)`. -/
def euc2 (u v : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![u, v]
theorem euc2_def (u v : ℝ) : euc2 u v = WithLp.toLp 2 ![u, v] := rfl
@[simp, grind =] theorem euc2_zero (u v : ℝ) : euc2 u v 0 = u := rfl
@[simp, grind =] theorem euc2_one (u v : ℝ) : euc2 u v 1 = v := rfl
/-- Squared Euclidean norm identity $\|(u, v)\|^2 = u^2 + v^2$ on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =] theorem norm_euc2_sq (u v : ℝ) : ‖euc2 u v‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, euc2_zero, euc2_one, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]

private lemma norm_sub_euc2_sq (z : EuclideanSpace ℝ (Fin 2)) (u v : ℝ) :
    ‖z - euc2 u v‖ ^ 2 = (z 0 - u) ^ 2 + (z 1 - v) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.sub_apply, PiLp.sub_apply, euc2_zero, euc2_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
private lemma abs_first_le_norm (w : EuclideanSpace ℝ (Fin 2)) : |w 0| ≤ ‖w‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  linarith [sq_nonneg ‖w 1‖]
private lemma sqrt_three_lt_two : Real.sqrt 3 < 2 := by
  rw [← sq_lt_sq₀ (Real.sqrt_nonneg 3) (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num

/-- Two-dimensional closed Euclidean unit ball $\mathbb{B}[0; 1] \subseteq \mathbb{R}^2$. -/
noncomputable def ex59UnitBall : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
theorem ex59UnitBall_def :
    ex59UnitBall = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := rfl
@[simp, grind =] theorem mem_ex59UnitBall_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ ex59UnitBall ↔ ‖x‖ ≤ 1 := mem_closedBall_zero_iff
/-- Strict convexity of the closed Euclidean unit ball $\mathbb{B}[0; 1] \subseteq \mathbb{R}^2$. -/
theorem strictConvex_ex59UnitBall : StrictConvex ℝ ex59UnitBall :=
  strictConvex_closedBall ℝ (0 : EuclideanSpace ℝ (Fin 2)) 1
private lemma isCompact_ex59UnitBall : IsCompact ex59UnitBall :=
  isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
private lemma zero_mem_interior_ex59UnitBall :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior ex59UnitBall :=
  mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 zero_lt_one)
@[simp, grind =] private lemma gauge_ex59UnitBall (w : EuclideanSpace ℝ (Fin 2)) :
    gauge ex59UnitBall w = ‖w‖ := by rw [ex59UnitBall_def, gauge_closedBall zero_le_one, div_one]

private noncomputable def triVert (s : ℝ) : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![euc2 (s - 1) 0, euc2 (s + 1) 0, euc2 s (Real.sqrt 3)]
private noncomputable def triCenter (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  euc2 s (Real.sqrt 3 / 3)

private lemma not_collinear_of_triVert_subset (s : ℝ) {S : Set (EuclideanSpace ℝ (Fin 2))}
    (h0 : euc2 (s - 1) 0 ∈ S) (h1 : euc2 (s + 1) 0 ∈ S) (h2 : euc2 s (Real.sqrt 3) ∈ S) :
    ¬ Collinear ℝ S := by
  intro hcoll; obtain ⟨v, hv⟩ := (collinear_iff_of_mem h0).mp hcoll
  obtain ⟨r₁, hr₁⟩ := hv (euc2 (s + 1) 0) h1
  obtain ⟨r₂, hr₂⟩ := hv (euc2 s (Real.sqrt 3)) h2
  have h10 : s + 1 = r₁ * v 0 + (s - 1) := by
    simpa only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euc2_zero] using
      congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hr₁
  have h11 : (0 : ℝ) = r₁ * v 1 + 0 := by
    simpa only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euc2_one] using
      congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hr₁
  have h21 : Real.sqrt 3 = r₂ * v 1 + 0 := by
    simpa only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euc2_one] using
      congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hr₂
  have hr₁_ne : r₁ ≠ 0 := fun h0_r ↦ by rw [h0_r, zero_mul] at h10; linarith
  have hv1_zero : v 1 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hr₁_ne
  rw [hv1_zero, mul_zero, add_zero] at h21
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]

private lemma norm_triCenter_sub_triVert (s : ℝ) (i : Fin 3) :
    ‖triCenter s - triVert s i‖ = 2 * Real.sqrt 3 / 3 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity)]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · change ‖euc2 s (Real.sqrt 3 / 3) - euc2 (s - 1) 0‖ ^ 2 = _
    rw [norm_sub_euc2_sq, euc2_zero, euc2_one]; nlinarith [hsq3]
  · change ‖euc2 s (Real.sqrt 3 / 3) - euc2 (s + 1) 0‖ ^ 2 = _
    rw [norm_sub_euc2_sq, euc2_zero, euc2_one]; nlinarith [hsq3]
  · change ‖euc2 s (Real.sqrt 3 / 3) - euc2 s (Real.sqrt 3)‖ ^ 2 = _
    rw [norm_sub_euc2_sq, euc2_zero, euc2_one]; nlinarith [hsq3]

private lemma sum_triVert_at_triCenter (s : ℝ) :
    ∑ i : Fin 3, ‖triCenter s - triVert s i‖ = 2 * Real.sqrt 3 := by
  rw [Fin.sum_univ_three, norm_triCenter_sub_triVert, norm_triCenter_sub_triVert,
    norm_triCenter_sub_triVert]; ring

private lemma two_mul_sqrt_three_le_sum_triVert (s : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    2 * Real.sqrt 3 ≤ ∑ i : Fin 3, ‖z - triVert s i‖ := by
  let u₀ : EuclideanSpace ℝ (Fin 2) := euc2 (Real.sqrt 3 / 2) (1 / 2)
  let u₁ : EuclideanSpace ℝ (Fin 2) := euc2 (-Real.sqrt 3 / 2) (1 / 2)
  let u₂ : EuclideanSpace ℝ (Fin 2) := euc2 0 (-1)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu₀ : ‖u₀‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_euc2_sq]; nlinarith [hsq3]
  have hu₁ : ‖u₁‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_euc2_sq]; nlinarith [hsq3]
  have hu₂ : ‖u₂‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_euc2_sq]; norm_num
  have hcs0 : inner ℝ u₀ (z - triVert s 0) ≤ ‖z - triVert s 0‖ := by
    simpa only [hu₀, one_mul] using real_inner_le_norm u₀ (z - triVert s 0)
  have hcs1 : inner ℝ u₁ (z - triVert s 1) ≤ ‖z - triVert s 1‖ := by
    simpa only [hu₁, one_mul] using real_inner_le_norm u₁ (z - triVert s 1)
  have hcs2 : inner ℝ u₂ (z - triVert s 2) ≤ ‖z - triVert s 2‖ := by
    simpa only [hu₂, one_mul] using real_inner_le_norm u₂ (z - triVert s 2)
  have hsum_inner : inner ℝ u₀ (z - triVert s 0) + inner ℝ u₁ (z - triVert s 1) +
      inner ℝ u₂ (z - triVert s 2) = 2 * Real.sqrt 3 := by
    simp only [u₀, u₁, u₂, triVert, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      conj_trivial, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, euc2_zero, euc2_one]; ring
  rw [Fin.sum_univ_three]; linarith

private lemma two_mul_sqrt_three_lt_sum_triVert_of_ne (s : ℝ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ≠ triCenter s) : 2 * Real.sqrt 3 < ∑ i : Fin 3, ‖z - triVert s i‖ := by
  have hnc : ¬ Collinear ℝ (range (triVert s)) :=
    not_collinear_of_triVert_subset s ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩
  have hstrict_norm : StrictConvexOn ℝ univ (fun w ↦ ∑ i : Fin 3, ‖w - triVert s i‖) := by
    simpa only [gauge_ex59UnitBall] using strictConvexOn_sum_gauge_sub convex_univ
      isCompact_ex59UnitBall strictConvex_ex59UnitBall zero_mem_interior_ex59UnitBall hnc
  have hlt_mid := (strictConvexOn_iff_Ioo convex_univ).mp hstrict_norm
    (triCenter s) trivial z trivial hz.symm (1 / 2) ⟨by norm_num, by norm_num⟩
  have hle_mid :=
    two_mul_sqrt_three_le_sum_triVert s ((1 / 2 : ℝ) • triCenter s + (1 - 1 / 2 : ℝ) • z)
  rw [sum_triVert_at_triCenter s] at hlt_mid; linarith

private lemma minFacilityGauge_ex59UnitBall_fin2
    (x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))) (p : EuclideanSpace ℝ (Fin 2)) :
    minFacilityGauge ex59UnitBall x p = min ‖x 0 - p‖ ‖x 1 - p‖ := by
  rw [minFacilityGauge_eq_inf' ex59UnitBall x p (by decide)]
  refine le_antisymm (le_min ?_ ?_) ?_
  · exact (Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq (gauge_ex59UnitBall _)
  · exact (Finset.inf'_le _ (Finset.mem_univ 1)).trans_eq (gauge_ex59UnitBall _)
  · rw [Finset.le_inf'_iff]; intro j _
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl <;> rw [gauge_ex59UnitBall]
    · exact min_le_left _ _
    · exact min_le_right _ _

private lemma norm_sub_lt_of_coord_gap {c_near c_far u v p : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u - c_near‖ < 1) (hv : ‖v - c_far‖ < 1) (hnear : ‖c_near - p‖ < 2)
    (hgap : 99 ≤ |c_far 0 - p 0|) : ‖u - p‖ < ‖v - p‖ := by
  have h1 : ‖u - p‖ < 3 := by
    have hvec : u - p = (u - c_near) + (c_near - p) := by abel
    have htri := norm_add_le (u - c_near) (c_near - p); rw [← hvec] at htri; linarith
  have hv0 : |v 0 - c_far 0| < 1 := (abs_first_le_norm (v - c_far)).trans_lt hv
  have hvp : |v 0 - p 0| ≤ ‖v - p‖ := abs_first_le_norm (v - p)
  have htri_abs : |c_far 0 - p 0| ≤ |c_far 0 - v 0| + |v 0 - p 0| := abs_sub_le _ _ _
  rw [abs_sub_comm (c_far 0) (v 0)] at htri_abs
  linarith

section TwoClusterSeparation
variable {m : ℕ} {a : PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin 2))}
  {x₀ : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))}

private lemma mem_att_zero_iff_of_split {r : ℕ}
    (hL : ∀ i : Fin m, i.val < r → ‖x₀ 0 - a i‖ < ‖x₀ 1 - a i‖)
    (hR : ∀ i : Fin m, r ≤ i.val → ‖x₀ 1 - a i‖ < ‖x₀ 0 - a i‖) (i : Fin m) :
    a i ∈ attractionSet ex59UnitBall a x₀ 0 ↔ i.val < r := by
  rw [mem_attractionSet_iff, gauge_ex59UnitBall, minFacilityGauge_ex59UnitBall_fin2]
  refine ⟨fun ⟨_, hmin⟩ ↦ by_contra fun hge ↦ ?_,
    fun hi ↦ ⟨mem_range_self i, (min_eq_left (hL i hi).le).symm⟩⟩
  have hlt := hR i (Nat.le_of_not_lt hge)
  exact hlt.ne ((min_eq_right hlt.le).symm.trans hmin.symm)

private lemma mem_att_one_iff_of_split {r : ℕ}
    (hL : ∀ i : Fin m, i.val < r → ‖x₀ 0 - a i‖ < ‖x₀ 1 - a i‖)
    (hR : ∀ i : Fin m, r ≤ i.val → ‖x₀ 1 - a i‖ < ‖x₀ 0 - a i‖) (i : Fin m) :
    a i ∈ attractionSet ex59UnitBall a x₀ 1 ↔ r ≤ i.val := by
  rw [mem_attractionSet_iff, gauge_ex59UnitBall, minFacilityGauge_ex59UnitBall_fin2]
  refine ⟨fun ⟨_, hmin⟩ ↦ by_contra fun hlt_r ↦ ?_,
    fun hi ↦ ⟨mem_range_self i, (min_eq_right (hR i hi).le).symm⟩⟩
  have hlt := hL i (Nat.lt_of_not_ge hlt_r)
  exact hlt.ne ((min_eq_left hlt.le).symm.trans hmin.symm)

private lemma pairwise_disjoint_of_split {r : ℕ}
    (hL : ∀ i : Fin m, i.val < r → ‖x₀ 0 - a i‖ < ‖x₀ 1 - a i‖)
    (hR : ∀ i : Fin m, r ≤ i.val → ‖x₀ 1 - a i‖ < ‖x₀ 0 - a i‖) :
    Pairwise (Function.onFun Disjoint (attractionSet ex59UnitBall a x₀)) := by
  have hd : Disjoint (attractionSet ex59UnitBall a x₀ 0) (attractionSet ex59UnitBall a x₀ 1) :=
    Set.disjoint_left.mpr fun p hp0 hp1 ↦ by
      obtain ⟨i, rfl⟩ := hp0.1
      have := (mem_att_zero_iff_of_split hL hR i).mp hp0
      have := (mem_att_one_iff_of_split hL hR i).mp hp1; omega
  intro j₁ j₂ hj
  have hj₁ : j₁ = 0 ∨ j₁ = 1 := by omega
  have hj₂ : j₂ = 0 ∨ j₂ = 1 := by omega
  rcases hj₁ with rfl | rfl <;> rcases hj₂ with rfl | rfl
  · exact (hj rfl).elim
  · exact hd
  · exact hd.symm
  · exact (hj rfl).elim
end TwoClusterSeparation

/-! #### Counterexample witness for inactive facilities in the clustering proof -/

/-- Three-demand equilateral configuration $\bar{a} = ((-1, 0), (1, 0), (0, \sqrt{3}))$ in
$(\mathbb{R}^2)^3$. -/
noncomputable def ex57UnattractiveData : PiLp 2 (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 ![euc2 (-1) 0, euc2 1 0, euc2 0 (Real.sqrt 3)]
theorem ex57UnattractiveData_def :
    ex57UnattractiveData = WithLp.toLp 2 ![euc2 (-1) 0, euc2 1 0, euc2 0 (Real.sqrt 3)] := rfl
@[simp, grind =] theorem ex57UnattractiveData_zero : ex57UnattractiveData 0 = euc2 (-1) 0 := rfl
@[simp, grind =] theorem ex57UnattractiveData_one : ex57UnattractiveData 1 = euc2 1 0 := rfl
@[simp, grind =] theorem ex57UnattractiveData_two :
    ex57UnattractiveData 2 = euc2 0 (Real.sqrt 3) := rfl

/-- Pairwise distinctness of the three demand points of `ex57UnattractiveData`. -/
theorem injective_ex57UnattractiveData : Function.Injective ex57UnattractiveData := by
  intro i p hip
  have h0 : (ex57UnattractiveData i) 0 = (ex57UnattractiveData p) 0 := congr_arg (· 0) hip
  fin_cases i <;> fin_cases p <;> simp at h0 ⊢ <;> linarith

/-- Two-facility witness $\bar{x} = ((0, \sqrt{3}/3), (100, 0))$ in $(\mathbb{R}^2)^2$ whose
second facility is inactive ($\widehat{J} = \{0\} \ne J$). -/
noncomputable def ex57UnattractiveWitness : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 ![euc2 0 (Real.sqrt 3 / 3), euc2 100 0]
theorem ex57UnattractiveWitness_def :
    ex57UnattractiveWitness = WithLp.toLp 2 ![euc2 0 (Real.sqrt 3 / 3), euc2 100 0] := rfl
@[simp, grind =] theorem ex57UnattractiveWitness_zero :
    ex57UnattractiveWitness 0 = euc2 0 (Real.sqrt 3 / 3) := rfl
@[simp, grind =] theorem ex57UnattractiveWitness_one :
    ex57UnattractiveWitness 1 = euc2 100 0 := rfl

private lemma ex57_eq_triVert (i : Fin 3) : ex57UnattractiveData i = triVert 0 i := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> simp [triVert]

private lemma ex57_left_lt {x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))}
    (hx : x ∈ Metric.ball ex57UnattractiveWitness 1) (i : Fin 3) :
    ‖x 0 - ex57UnattractiveData i‖ < ‖x 1 - ex57UnattractiveData i‖ := by
  have hx_norm : ‖x - ex57UnattractiveWitness‖ < 1 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  refine norm_sub_lt_of_coord_gap
    ((norm_coord_sub_le_piLp x ex57UnattractiveWitness 0).trans_lt hx_norm)
    ((norm_coord_sub_le_piLp x ex57UnattractiveWitness 1).trans_lt hx_norm) ?_ ?_
  · change ‖triCenter 0 - ex57UnattractiveData i‖ < 2
    rw [ex57_eq_triVert i, norm_triCenter_sub_triVert 0 i]; linarith [sqrt_three_lt_two]
  · have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> norm_num [euc2_zero]

private lemma gmwpObj_ex57_on_ball_one {x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))}
    (hx : x ∈ Metric.ball ex57UnattractiveWitness 1) :
    gmwpObj ex59UnitBall x ex57UnattractiveData = ∑ i : Fin 3, ‖x 0 - triVert 0 i‖ := by
  rw [gmwpObj_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [minFacilityGauge_ex59UnitBall_fin2, min_eq_left (ex57_left_lt hx i).le, ex57_eq_triVert i]

/-- Local optimality `(ex57UnattractiveData, ex57UnattractiveWitness) ∈ gph(S_loc)`. -/
theorem ex57Unattractive_mem_graph_gmwpLocalSol :
    (ex57UnattractiveData, ex57UnattractiveWitness) ∈
      setValuedGraph (gmwpLocalSol ex59UnitBall) := by
  rw [mem_setValuedGraph_gmwpLocalSol_iff, isGMWPLocalMin_iff]
  refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
  rw [gmwpObj_ex57_on_ball_one (Metric.mem_ball_self zero_lt_one), gmwpObj_ex57_on_ball_one hx]
  change ∑ i : Fin 3, ‖triCenter 0 - triVert 0 i‖ ≤ ∑ i : Fin 3, ‖x 0 - triVert 0 i‖
  rw [sum_triVert_at_triCenter 0]; exact two_mul_sqrt_three_le_sum_triVert 0 (x 0)

/-- Pairwise disjointness of the attraction sets of `ex57UnattractiveWitness`. -/
theorem pairwise_disjoint_attractionSet_ex57Unattractive :
    Pairwise (Function.onFun Disjoint
      (attractionSet ex59UnitBall ex57UnattractiveData ex57UnattractiveWitness)) :=
  pairwise_disjoint_of_split (r := 3)
    (fun i _ ↦ ex57_left_lt (Metric.mem_ball_self zero_lt_one) i) (fun _ hi ↦ by omega)

/-- Every active attraction set of `ex57UnattractiveWitness` is non-collinear. -/
theorem not_collinear_active_attractionSet_ex57Unattractive :
    ∀ j ∈ activeFacilities ex59UnitBall ex57UnattractiveData ex57UnattractiveWitness,
      ¬ Collinear ℝ
        (attractionSet ex59UnitBall ex57UnattractiveData ex57UnattractiveWitness j) := by
  have hL : ∀ i : Fin 3, i.val < 3 →
      ‖ex57UnattractiveWitness 0 - ex57UnattractiveData i‖ <
        ‖ex57UnattractiveWitness 1 - ex57UnattractiveData i‖ :=
    fun i _ ↦ ex57_left_lt (Metric.mem_ball_self zero_lt_one) i
  have hR : ∀ i : Fin 3, 3 ≤ i.val →
      ‖ex57UnattractiveWitness 1 - ex57UnattractiveData i‖ <
        ‖ex57UnattractiveWitness 0 - ex57UnattractiveData i‖ := fun _ hi ↦ by omega
  intro j hj
  have hj_or : j = 0 ∨ j = 1 := by omega
  rcases hj_or with rfl | rfl
  · exact not_collinear_of_triVert_subset 0
      (by simpa using (mem_att_zero_iff_of_split hL hR 0).mpr (by decide))
      (by simpa using (mem_att_zero_iff_of_split hL hR 1).mpr (by decide))
      (by simpa using (mem_att_zero_iff_of_split hL hR 2).mpr (by decide))
  · obtain ⟨_, ⟨i, rfl⟩, hi_mem⟩ := mem_activeFacilities_iff.mp hj
    have := (mem_att_one_iff_of_split hL hR i).mp ⟨mem_range_self i, hi_mem⟩; omega

/-- `ex57UnattractiveWitness` is not a strict local optimal solution because shifting the inactive
facility $(100, 0)$ leaves the objective constant near $\bar{x}$. -/
theorem not_isGMWPStrictLocalMin_ex57Unattractive :
    ¬ IsGMWPStrictLocalMin ex59UnitBall ex57UnattractiveData ex57UnattractiveWitness := by
  intro hstrict
  obtain ⟨ε, hε, hlt⟩ := isGMWPStrictLocalMin_iff.mp hstrict
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  let y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 ![euc2 0 (Real.sqrt 3 / 3), euc2 (100 + δ) 0]
  have hy_norm : ‖y - ex57UnattractiveWitness‖ = δ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hδ_pos.le, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have h0 : (y - ex57UnattractiveWitness) 0 = 0 := by ext c; fin_cases c <;> simp [y]
    have h1 : (y - ex57UnattractiveWitness) 1 = euc2 δ 0 := by ext c; fin_cases c <;> simp [y]
    rw [h0, h1, norm_zero, norm_euc2_sq]; ring
  have hy_ball_ε : y ∈ Metric.ball ex57UnattractiveWitness ε := by
    rw [Metric.mem_ball, dist_eq_norm, hy_norm]; exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have hy_ball_1 : y ∈ Metric.ball ex57UnattractiveWitness 1 := by
    rw [Metric.mem_ball, dist_eq_norm, hy_norm]; exact (min_le_right _ _).trans_lt (by norm_num)
  have hy_ne : y ≠ ex57UnattractiveWitness := fun h_eq ↦ by
    have h0 : ‖y - ex57UnattractiveWitness‖ = 0 := by rw [h_eq, sub_self, norm_zero]
    linarith [hy_norm]
  have heq_obj : gmwpObj ex59UnitBall y ex57UnattractiveData =
      gmwpObj ex59UnitBall ex57UnattractiveWitness ex57UnattractiveData := by
    rw [gmwpObj_ex57_on_ball_one hy_ball_1,
      gmwpObj_ex57_on_ball_one (Metric.mem_ball_self zero_lt_one)]; rfl
  exact (hlt y hy_ball_ε hy_ne).ne heq_obj.symm

/-! #### Four-point Euclidean Fermat-Torricelli benchmark with facility-demand coincidence -/

/-- Base $4$-point demand configuration $\bar{a} = ((-1, 0), (1, 0), (0, \sqrt{3}), (100, 0))$ in
$(\mathbb{R}^2)^4$. -/
noncomputable def ex59BaseData : PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 ![euc2 (-1) 0, euc2 1 0, euc2 0 (Real.sqrt 3), euc2 100 0]
theorem ex59BaseData_def :
    ex59BaseData =
      WithLp.toLp 2 ![euc2 (-1) 0, euc2 1 0, euc2 0 (Real.sqrt 3), euc2 100 0] := rfl
@[simp, grind =] theorem ex59BaseData_zero : ex59BaseData 0 = euc2 (-1) 0 := rfl
@[simp, grind =] theorem ex59BaseData_one : ex59BaseData 1 = euc2 1 0 := rfl
@[simp, grind =] theorem ex59BaseData_two : ex59BaseData 2 = euc2 0 (Real.sqrt 3) := rfl
@[simp, grind =] theorem ex59BaseData_three : ex59BaseData 3 = euc2 100 0 := rfl
/-- Local optimal facility configuration $\bar{x} = ((0, \sqrt{3}/3), (100, 0))$ in
$(\mathbb{R}^2)^2$. -/
noncomputable def ex59Witness : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 ![euc2 0 (Real.sqrt 3 / 3), euc2 100 0]
theorem ex59Witness_def :
    ex59Witness = WithLp.toLp 2 ![euc2 0 (Real.sqrt 3 / 3), euc2 100 0] := rfl
@[simp, grind =] theorem ex59Witness_zero : ex59Witness 0 = euc2 0 (Real.sqrt 3 / 3) := rfl
@[simp, grind =] theorem ex59Witness_one : ex59Witness 1 = euc2 100 0 := rfl

private lemma ex59_left_lt {x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))}
    (hx : x ∈ Metric.ball ex59Witness 1) {i : Fin 4} (hi : i.val < 3) :
    ‖x 0 - ex59BaseData i‖ < ‖x 1 - ex59BaseData i‖ := by
  have hx_norm : ‖x - ex59Witness‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have hlt2 : 2 * Real.sqrt 3 / 3 < 2 := by linarith [sqrt_three_lt_two]
  refine norm_sub_lt_of_coord_gap ((norm_coord_sub_le_piLp x ex59Witness 0).trans_lt hx_norm)
    ((norm_coord_sub_le_piLp x ex59Witness 1).trans_lt hx_norm) ?_ ?_
  · have hi_or : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_or with rfl | rfl | rfl
    · simpa [triVert, triCenter] using (norm_triCenter_sub_triVert 0 0).trans_lt hlt2
    · simpa [triVert, triCenter] using (norm_triCenter_sub_triVert 0 1).trans_lt hlt2
    · simpa [triVert, triCenter] using (norm_triCenter_sub_triVert 0 2).trans_lt hlt2
  · have hi_or : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_or with rfl | rfl | rfl <;> norm_num [euc2_zero]

private lemma ex59_right_lt {x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))}
    (hx : x ∈ Metric.ball ex59Witness 1) :
    ‖x 1 - ex59BaseData 3‖ < ‖x 0 - ex59BaseData 3‖ := by
  have hx_norm : ‖x - ex59Witness‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
  exact norm_sub_lt_of_coord_gap ((norm_coord_sub_le_piLp x ex59Witness 1).trans_lt hx_norm)
    ((norm_coord_sub_le_piLp x ex59Witness 0).trans_lt hx_norm) (by simp) (by norm_num [euc2_zero])

private lemma gmwpObj_ex59_on_ball_one {x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))}
    (hx : x ∈ Metric.ball ex59Witness 1) :
    gmwpObj ex59UnitBall x ex59BaseData =
      (∑ i : Fin 3, ‖x 0 - triVert 0 i‖) + ‖x 1 - euc2 100 0‖ := by
  rw [gmwpObj_def, Fin.sum_univ_castSucc]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [minFacilityGauge_ex59UnitBall_fin2, min_eq_left (ex59_left_lt hx i.isLt).le]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> simp [triVert]
  · change minFacilityGauge ex59UnitBall x (ex59BaseData 3) = ‖x 1 - euc2 100 0‖
    rw [minFacilityGauge_ex59UnitBall_fin2, min_eq_right (ex59_right_lt hx).le, ex59BaseData_three]

/-- Explicit $\varepsilon = 1/100$ strict local optimality inequality
$f(\bar{x}, \bar{a}) < f(x, \bar{a})$ for $x \in \mathbb{B}(\bar{x}; 1/100) \setminus
\{\bar{x}\}$. -/
theorem gmwpObj_ex59_lt_of_mem_ball_one_div_100
    {x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))}
    (hx : x ∈ Metric.ball ex59Witness (1 / 100)) (hne : x ≠ ex59Witness) :
    gmwpObj ex59UnitBall ex59Witness ex59BaseData < gmwpObj ex59UnitBall x ex59BaseData := by
  have hx1 : x ∈ Metric.ball ex59Witness 1 := Metric.ball_subset_ball (by norm_num) hx
  rw [gmwpObj_ex59_on_ball_one (Metric.mem_ball_self zero_lt_one), gmwpObj_ex59_on_ball_one hx1]
  have hw0 : ex59Witness 0 = triCenter 0 := rfl
  rw [hw0, sum_triVert_at_triCenter 0, ex59Witness_one, sub_self, norm_zero, add_zero]
  by_cases hx0 : x 0 = triCenter 0
  · have hx1_ne : x 1 ≠ euc2 100 0 := fun h1 ↦ hne (PiLp.ext fun j ↦ by
      have hj_or : j = 0 ∨ j = 1 := by omega
      rcases hj_or with rfl | rfl
      · exact hx0
      · exact h1)
    have hpos : 0 < ‖x 1 - euc2 100 0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx1_ne)
    rw [hx0, sum_triVert_at_triCenter 0]; linarith
  · linarith [two_mul_sqrt_three_lt_sum_triVert_of_ne 0 hx0, norm_nonneg (x 1 - euc2 100 0)]

/-- Strict local optimality of $\bar{x} = ((0, \sqrt{3}/3), (100, 0))$ at $\bar{a}$. -/
theorem isGMWPStrictLocalMin_ex59 : IsGMWPStrictLocalMin ex59UnitBall ex59BaseData ex59Witness :=
  isGMWPStrictLocalMin_iff.mpr
    ⟨1 / 100, by norm_num, fun _ hx hne ↦ gmwpObj_ex59_lt_of_mem_ball_one_div_100 hx hne⟩
/-- Membership $\bar{x} \in S_{\mathrm{loc}}(\bar{a})$ for the $4$-point Euclidean benchmark. -/
theorem ex59Witness_mem_gmwpLocalSol :
    ex59Witness ∈ gmwpLocalSol (k := 2) ex59UnitBall ex59BaseData :=
  mem_gmwpLocalSol_iff.mpr isGMWPStrictLocalMin_ex59.isGMWPLocalMin

private lemma ex59_hR : ∀ i : Fin 4, 3 ≤ i.val →
    ‖ex59Witness 1 - ex59BaseData i‖ < ‖ex59Witness 0 - ex59BaseData i‖ := fun i hi ↦ by
  have hi3 : i = 3 := by omega
  subst hi3; exact ex59_right_lt (Metric.mem_ball_self zero_lt_one)

/-- Exact attraction set $\bar{A}[\bar{x}^1] = \{(-1, 0), (1, 0), (0, \sqrt{3})\}$ in the $4$-point
Euclidean benchmark. -/
theorem attractionSet_ex59_zero :
    attractionSet ex59UnitBall ex59BaseData ex59Witness 0 =
      {euc2 (-1) 0, euc2 1 0, euc2 0 (Real.sqrt 3)} := by
  have h0 := mem_att_zero_iff_of_split (r := 3)
    (fun _ hi ↦ ex59_left_lt (Metric.mem_ball_self zero_lt_one) hi) ex59_hR
  ext p; refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := hp.1
    have hi := (h0 i).mp hp
    have hi_or : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_or with rfl | rfl | rfl <;> simp
  · rcases hp with rfl | rfl | rfl
    · exact (h0 0).mpr (by decide)
    · exact (h0 1).mpr (by decide)
    · exact (h0 2).mpr (by decide)

/-- Exact attraction set $\bar{A}[\bar{x}^2] = \{(100, 0)\}$ in the $4$-point Euclidean
benchmark. -/
theorem attractionSet_ex59_one :
    attractionSet ex59UnitBall ex59BaseData ex59Witness 1 = {euc2 100 0} := by
  have h1 := mem_att_one_iff_of_split (r := 3)
    (fun _ hi ↦ ex59_left_lt (Metric.mem_ball_self zero_lt_one) hi) ex59_hR
  ext p; refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := hp.1
    have hi : i = 3 := by have := (h1 i).mp hp; omega
    subst hi; simp
  · rw [mem_singleton_iff] at hp; subst hp; exact (h1 3).mpr (by decide)

/-- Pairwise disjointness of $\bar{A}[\bar{x}^1]$ and $\bar{A}[\bar{x}^2]$. -/
theorem pairwise_disjoint_attractionSet_ex59 :
    Pairwise (Function.onFun Disjoint (attractionSet ex59UnitBall ex59BaseData ex59Witness)) :=
  pairwise_disjoint_of_split (r := 3)
    (fun _ hi ↦ ex59_left_lt (Metric.mem_ball_self zero_lt_one) hi) ex59_hR

/-- Non-collinearity of $\bar{A}[\bar{x}^1]$ in the $4$-point Euclidean benchmark. -/
theorem not_collinear_attractionSet_ex59_zero :
    ¬ Collinear ℝ (attractionSet ex59UnitBall ex59BaseData ex59Witness 0) := by
  rw [attractionSet_ex59_zero]
  exact not_collinear_of_triVert_subset 0 (by simp) (by simp) (by simp)

/-- The second attraction set $\bar{A}[\bar{x}^2] = \{(100, 0)\}$ is nonempty and collinear. -/
theorem nonempty_and_collinear_attractionSet_ex59_one :
    (attractionSet ex59UnitBall ex59BaseData ex59Witness 1).Nonempty ∧
      Collinear ℝ (attractionSet ex59UnitBall ex59BaseData ex59Witness 1) := by
  rw [attractionSet_ex59_one]; exact ⟨singleton_nonempty _, collinear_singleton ℝ (euc2 100 0)⟩

/-- Along the horizontal ray from $(100, 0)$, $z \mapsto \|z - (100, 0)\|$ is not strictly convex
on $\mathbb{B}((100, 0); 1/100)$. -/
theorem not_strictConvexOn_ball_norm_sub_ex59_three :
    ¬ StrictConvexOn ℝ (Metric.ball (ex59Witness 1) (1 / 100))
      (fun z ↦ ‖z - ex59BaseData 3‖) := by
  intro hsc
  let y : EuclideanSpace ℝ (Fin 2) := euc2 (100 + 1 / 200) 0
  have hy_norm : ‖y - euc2 100 0‖ = 1 / 200 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), norm_sub_euc2_sq]; simp [y]
  have hy_mem : y ∈ Metric.ball (ex59Witness 1) (1 / 100) := by
    rw [Metric.mem_ball, dist_eq_norm, ex59Witness_one, hy_norm]; norm_num
  have hy_ne : ex59Witness 1 ≠ y := fun h ↦ by
    have hc := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h; simp [y] at hc
  have hlt := (strictConvexOn_iff_Ioo (convex_ball _ _)).mp hsc
    (ex59Witness 1) (Metric.mem_ball_self (by norm_num)) y hy_mem hy_ne (1 / 2)
    ⟨by norm_num, by norm_num⟩
  have hmid :
      ‖((1 / 2 : ℝ) • ex59Witness 1 + (1 - 1 / 2 : ℝ) • y) - ex59BaseData 3‖ = 1 / 400 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), ex59BaseData_three, norm_sub_euc2_sq]
    simp [y]; ring_nf
  rw [hmid, ex59Witness_one, ex59BaseData_three, sub_self, norm_zero, hy_norm] at hlt
  norm_num at hlt

/-- Inner semicontinuity of $S_{\mathrm{loc}}$ at $(\bar{a}, \bar{x})$ for the $4$-point Euclidean
benchmark. -/
theorem isInnerSemicontinuousAt_gmwpLocalSol_ex59 :
    IsInnerSemicontinuousAt (gmwpLocalSol (k := 2) ex59UnitBall) ex59BaseData ex59Witness :=
  isInnerSemicontinuousAt_gmwpLocalSol_of_isGMWPStrictLocalMin isCompact_ex59UnitBall
    strictConvex_ex59UnitBall.convex zero_mem_interior_ex59UnitBall isGMWPStrictLocalMin_ex59
/-- Coincidence $\bar{x}^2 \in \bar{A}$ for the $4$-point Euclidean benchmark. -/
theorem ex59Witness_one_mem_range_ex59BaseData : ex59Witness 1 ∈ range ex59BaseData :=
  ⟨3, by simp⟩

/-! #### Seven-point repaired benchmark satisfying non-collinearity on all active facilities -/

/-- Repaired $7$-point demand configuration in $(\mathbb{R}^2)^7$ pairing $(-1, 0), (1, 0),
(0, \sqrt{3})$ with $(99, 0), (101, 0), (100, \sqrt{3}), (100, \sqrt{3}/3)$. -/
noncomputable def ex59RepairedData : PiLp 2 (fun _ : Fin 7 ↦ EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 ![euc2 (-1) 0, euc2 1 0, euc2 0 (Real.sqrt 3),
    euc2 99 0, euc2 101 0, euc2 100 (Real.sqrt 3), euc2 100 (Real.sqrt 3 / 3)]
theorem ex59RepairedData_def :
    ex59RepairedData = WithLp.toLp 2 ![euc2 (-1) 0, euc2 1 0, euc2 0 (Real.sqrt 3),
      euc2 99 0, euc2 101 0, euc2 100 (Real.sqrt 3), euc2 100 (Real.sqrt 3 / 3)] := rfl

/-- Pairwise distinctness of the $7$ demand points of `ex59RepairedData`. -/
theorem injective_ex59RepairedData : Function.Injective ex59RepairedData := by
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  intro i p hip
  have h0 : (ex59RepairedData i) 0 = (ex59RepairedData p) 0 := congr_arg (· 0) hip
  have h1 : (ex59RepairedData i) 1 = (ex59RepairedData p) 1 := congr_arg (· 1) hip
  fin_cases i <;> fin_cases p <;> simp [ex59RepairedData_def] at h0 h1 ⊢ <;> linarith

/-- Local optimal facility witness $\bar{x}_{\mathrm{rep}} = ((0, \sqrt{3}/3), (100, \sqrt{3}/3))$
for `ex59RepairedData`. -/
noncomputable def ex59RepairedWitness : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) :=
  WithLp.toLp 2 ![euc2 0 (Real.sqrt 3 / 3), euc2 100 (Real.sqrt 3 / 3)]
theorem ex59RepairedWitness_def :
    ex59RepairedWitness = WithLp.toLp 2 ![euc2 0 (Real.sqrt 3 / 3), euc2 100 (Real.sqrt 3 / 3)] :=
  rfl
@[simp, grind =] theorem ex59RepairedWitness_zero :
    ex59RepairedWitness 0 = euc2 0 (Real.sqrt 3 / 3) := rfl
@[simp, grind =] theorem ex59RepairedWitness_one :
    ex59RepairedWitness 1 = euc2 100 (Real.sqrt 3 / 3) := rfl

private lemma ex59Repaired_left_lt {x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))}
    (hx : x ∈ Metric.ball ex59RepairedWitness 1) {i : Fin 7} (hi : i.val < 3) :
    ‖x 0 - ex59RepairedData i‖ < ‖x 1 - ex59RepairedData i‖ := by
  have hx_norm : ‖x - ex59RepairedWitness‖ < 1 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have hlt2 : 2 * Real.sqrt 3 / 3 < 2 := by linarith [sqrt_three_lt_two]
  refine norm_sub_lt_of_coord_gap
    ((norm_coord_sub_le_piLp x ex59RepairedWitness 0).trans_lt hx_norm)
    ((norm_coord_sub_le_piLp x ex59RepairedWitness 1).trans_lt hx_norm) ?_ ?_
  · have hi_or : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_or with rfl | rfl | rfl
    · simpa [ex59RepairedData_def, triVert, triCenter] using
        (norm_triCenter_sub_triVert 0 0).trans_lt hlt2
    · simpa [ex59RepairedData_def, triVert, triCenter] using
        (norm_triCenter_sub_triVert 0 1).trans_lt hlt2
    · simpa [ex59RepairedData_def, triVert, triCenter] using
        (norm_triCenter_sub_triVert 0 2).trans_lt hlt2
  · have hi_or : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_or with rfl | rfl | rfl <;> norm_num [ex59RepairedData_def, euc2_zero]

private lemma ex59Repaired_right_lt {x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))}
    (hx : x ∈ Metric.ball ex59RepairedWitness 1) {i : Fin 7} (hi : 3 ≤ i.val) :
    ‖x 1 - ex59RepairedData i‖ < ‖x 0 - ex59RepairedData i‖ := by
  have hx_norm : ‖x - ex59RepairedWitness‖ < 1 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have hlt2 : 2 * Real.sqrt 3 / 3 < 2 := by linarith [sqrt_three_lt_two]
  have h99 : (99 : ℝ) = 100 - 1 := by norm_num
  have h101 : (101 : ℝ) = 100 + 1 := by norm_num
  refine norm_sub_lt_of_coord_gap
    ((norm_coord_sub_le_piLp x ex59RepairedWitness 1).trans_lt hx_norm)
    ((norm_coord_sub_le_piLp x ex59RepairedWitness 0).trans_lt hx_norm) ?_ ?_
  · have hi_or : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases hi_or with rfl | rfl | rfl | rfl
    · simpa [ex59RepairedData_def, triVert, triCenter, ← h99] using
        (norm_triCenter_sub_triVert 100 0).trans_lt hlt2
    · simpa [ex59RepairedData_def, triVert, triCenter, ← h101] using
        (norm_triCenter_sub_triVert 100 1).trans_lt hlt2
    · change ‖triCenter 100 - triVert 100 2‖ < 2
      rw [norm_triCenter_sub_triVert]; exact hlt2
    · change ‖euc2 100 (Real.sqrt 3 / 3) - euc2 100 (Real.sqrt 3 / 3)‖ < 2; simp
  · have hi_or : i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases hi_or with rfl | rfl | rfl | rfl
    · norm_num [ex59RepairedData_def, euc2_zero]
    · norm_num [ex59RepairedData_def, euc2_zero]
    · change 99 ≤ |0 - (euc2 100 (Real.sqrt 3)) 0|; norm_num [euc2_zero]
    · change 99 ≤ |0 - (euc2 100 (Real.sqrt 3 / 3)) 0|; norm_num [euc2_zero]

private lemma gmwpObj_ex59Repaired_on_ball_one
    {x : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2))}
    (hx : x ∈ Metric.ball ex59RepairedWitness 1) :
    gmwpObj ex59UnitBall x ex59RepairedData =
      (∑ i : Fin 3, ‖x 0 - triVert 0 i‖) + (∑ i : Fin 3, ‖x 1 - triVert 100 i‖) +
        ‖x 1 - triCenter 100‖ := by
  have hleft : ∀ (i : Fin 7) (hi : i.val < 3),
      minFacilityGauge ex59UnitBall x (ex59RepairedData i) = ‖x 0 - ex59RepairedData i‖ :=
    fun i hi ↦ by
      rw [minFacilityGauge_ex59UnitBall_fin2, min_eq_left (ex59Repaired_left_lt hx hi).le]
  have hright : ∀ (i : Fin 7) (hi : 3 ≤ i.val),
      minFacilityGauge ex59UnitBall x (ex59RepairedData i) = ‖x 1 - ex59RepairedData i‖ :=
    fun i hi ↦ by
      rw [minFacilityGauge_ex59UnitBall_fin2, min_eq_right (ex59Repaired_right_lt hx hi).le]
  have h99 : (99 : ℝ) = 100 - 1 := by norm_num
  have h101 : (101 : ℝ) = 100 + 1 := by norm_num
  rw [gmwpObj_def, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue]
  change minFacilityGauge ex59UnitBall x (ex59RepairedData 0) +
    (minFacilityGauge ex59UnitBall x (ex59RepairedData 1) +
    (minFacilityGauge ex59UnitBall x (ex59RepairedData 2) +
    (minFacilityGauge ex59UnitBall x (ex59RepairedData 3) +
    (minFacilityGauge ex59UnitBall x (ex59RepairedData 4) +
    (minFacilityGauge ex59UnitBall x (ex59RepairedData 5) +
     minFacilityGauge ex59UnitBall x (ex59RepairedData 6)))))) = _
  rw [hleft 0 (by decide), hleft 1 (by decide), hleft 2 (by decide), hright 3 (by decide),
    hright 4 (by decide), hright 5 (by decide), hright 6 (by decide)]
  have d0 : ex59RepairedData 0 = triVert 0 0 := by simp [ex59RepairedData_def, triVert]
  have d1 : ex59RepairedData 1 = triVert 0 1 := by simp [ex59RepairedData_def, triVert]
  have d2 : ex59RepairedData 2 = triVert 0 2 := by simp [ex59RepairedData_def, triVert]
  have d3 : ex59RepairedData 3 = triVert 100 0 := by simp [ex59RepairedData_def, triVert, h99]
  have d4 : ex59RepairedData 4 = triVert 100 1 := by simp [ex59RepairedData_def, triVert, h101]
  have d5 : ex59RepairedData 5 = triVert 100 2 := rfl
  have d6 : ex59RepairedData 6 = triCenter 100 := rfl
  rw [d0, d1, d2, d3, d4, d5, d6]; ring

/-- Graph membership `(ex59RepairedData, ex59RepairedWitness) ∈ gph(S_loc)`. -/
theorem ex59Repaired_mem_graph_gmwpLocalSol :
    (ex59RepairedData, ex59RepairedWitness) ∈ setValuedGraph (gmwpLocalSol ex59UnitBall) := by
  rw [mem_setValuedGraph_gmwpLocalSol_iff, isGMWPLocalMin_iff]
  refine ⟨1, zero_lt_one, fun x hx ↦ ?_⟩
  rw [gmwpObj_ex59Repaired_on_ball_one (Metric.mem_ball_self zero_lt_one),
    gmwpObj_ex59Repaired_on_ball_one hx]
  have hw0 : ex59RepairedWitness 0 = triCenter 0 := rfl
  have hw1 : ex59RepairedWitness 1 = triCenter 100 := rfl
  rw [hw0, hw1, sum_triVert_at_triCenter 0, sum_triVert_at_triCenter 100, sub_self, norm_zero,
    add_zero]
  linarith [two_mul_sqrt_three_le_sum_triVert 0 (x 0), two_mul_sqrt_three_le_sum_triVert 100 (x 1),
    norm_nonneg (x 1 - triCenter 100)]

/-- Pairwise disjointness of the attraction sets of `ex59RepairedWitness`. -/
theorem pairwise_disjoint_attractionSet_ex59Repaired :
    Pairwise (Function.onFun Disjoint
      (attractionSet ex59UnitBall ex59RepairedData ex59RepairedWitness)) :=
  pairwise_disjoint_of_split (r := 3)
    (fun _ hi ↦ ex59Repaired_left_lt (Metric.mem_ball_self zero_lt_one) hi)
    (fun _ hi ↦ ex59Repaired_right_lt (Metric.mem_ball_self zero_lt_one) hi)

/-- Every active attraction set of `ex59RepairedWitness` is non-collinear. -/
theorem not_collinear_active_attractionSet_ex59Repaired :
    ∀ j ∈ activeFacilities ex59UnitBall ex59RepairedData ex59RepairedWitness,
      ¬ Collinear ℝ (attractionSet ex59UnitBall ex59RepairedData ex59RepairedWitness j) := by
  have h0 := mem_att_zero_iff_of_split (r := 3)
    (fun _ hi ↦ ex59Repaired_left_lt (Metric.mem_ball_self zero_lt_one) hi)
    (fun _ hi ↦ ex59Repaired_right_lt (Metric.mem_ball_self zero_lt_one) hi)
  have h1 := mem_att_one_iff_of_split (r := 3)
    (fun _ hi ↦ ex59Repaired_left_lt (Metric.mem_ball_self zero_lt_one) hi)
    (fun _ hi ↦ ex59Repaired_right_lt (Metric.mem_ball_self zero_lt_one) hi)
  intro j _; have hj_or : j = 0 ∨ j = 1 := by omega
  rcases hj_or with rfl | rfl
  · refine not_collinear_of_triVert_subset 0 ?_ ?_ ?_
    · simpa [ex59RepairedData_def] using (h0 0).mpr (by decide)
    · simpa [ex59RepairedData_def] using (h0 1).mpr (by decide)
    · simpa [ex59RepairedData_def] using (h0 2).mpr (by decide)
  · refine not_collinear_of_triVert_subset 100 ?_ ?_ ?_
    · have h99 : (100 : ℝ) - 1 = 99 := by norm_num
      rw [h99]; exact (h1 3).mpr (by decide)
    · have h101 : (100 : ℝ) + 1 = 101 := by norm_num
      rw [h101]; exact (h1 4).mpr (by decide)
    · exact (h1 5).mpr (by decide)

/-- Inner semicontinuity of $S_{\mathrm{loc}}$ at `(ex59RepairedData, ex59RepairedWitness)`,
deduced directly from `isInnerSemicontinuousAt_gmwpLocalSol_of_disjoint_nonCollinear`. -/
theorem isInnerSemicontinuousAt_gmwpLocalSol_ex59Repaired :
    IsInnerSemicontinuousAt (gmwpLocalSol (k := 2) ex59UnitBall)
      ex59RepairedData ex59RepairedWitness :=
  isInnerSemicontinuousAt_gmwpLocalSol_of_disjoint_nonCollinear
    isCompact_ex59UnitBall strictConvex_ex59UnitBall zero_mem_interior_ex59UnitBall
    ex59Repaired_mem_graph_gmwpLocalSol pairwise_disjoint_attractionSet_ex59Repaired
    not_collinear_active_attractionSet_ex59Repaired
/-- Coincidence $\bar{x}_{\mathrm{rep}}^2 \in \mathrm{range}(a_{\mathrm{rep}})$ for the $7$-point
repaired configuration. -/
theorem ex59RepairedWitness_one_mem_range_ex59RepairedData :
    ex59RepairedWitness 1 ∈ range ex59RepairedData :=
  ⟨6, by simp [ex59RepairedData_def]⟩

end Papers.arxiv_2609_16703.MultiSourceWeber
