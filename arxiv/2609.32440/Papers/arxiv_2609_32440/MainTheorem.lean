module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Deza, David Mart\u00ednez-Rubio, Javier
   Pe\u00f1a, Elias Wirth, "Facial distance and diameter", arXiv:2609.32440,
   https://arxiv.org/abs/2609.32440. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32440.Defs
public import Papers.arxiv_2609_32440.FaceNesting

import PaperLib.Geometry.Convex.Polytope.NormalCone
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Sharp Upper Bound on Facial Distance to Diameter and Local Corollary

Formalization of Theorem 1.1 and Corollary 2.2 of
Deza, Mart\'inez-Rubio, Pe\~na, and Wirth, *Facial distance and diameter* (`arXiv:2609.32440`):

- `localFacialDistance_le_facialDistance`: monotonicity $\Phi(F, P) \le \Phi(F)$ for a nonempty
  face $F$ of a polytope $P$ with $\dim(F) \ge 1$.
- `diam_eq_of_isRegularKSimplex`, `facialDistance_of_isRegularKSimplex`, and
  `facialDistance_div_diam_of_isRegularKSimplex`: exact diameter $\ell$, facial distance
  $\ell\sqrt{(d+1)/(2\lfloor(d+1)^2/4\rfloor)}$, and ratio for a regular $d$-simplex of edge
  length $\ell > 0$.
- `facialDistance_div_diam_le` and `facialDistance_div_diam_eq_iff` (Theorem 1.1): for every
  $d$-dimensional polytope $P$ ($d \ge 2$),
  $\Phi(P) / \mathrm{diam}(P) \le \sqrt{(d+1)/(2\lfloor(d+1)^2/4\rfloor)}$, with equality if and
  only if $P$ is a regular $d$-simplex.
- `localFacialDistance_div_diam_le` (Corollary 2.2): for every $i$-dimensional face $F$ of $P$
  ($i \ge 1$), $\Phi(F, P) / \mathrm{diam}(F) \le \sqrt{(i+1)/(2\lfloor(i+1)^2/4\rfloor)}$.

## Main declarations

- `Papers.arxiv_2609_32440.localFacialDistance_le_facialDistance`
- `Papers.arxiv_2609_32440.diam_eq_of_isRegularKSimplex`
- `Papers.arxiv_2609_32440.facialDistance_of_isRegularKSimplex`
- `Papers.arxiv_2609_32440.facialDistance_div_diam_of_isRegularKSimplex`
- `Papers.arxiv_2609_32440.facialDistance_div_diam_le`
- `Papers.arxiv_2609_32440.facialDistance_div_diam_eq_iff`
- `Papers.arxiv_2609_32440.localFacialDistance_div_diam_le`

## Source correspondence

- `facial-distance-diameterArXiv.tex` (, lines 111–119):
  `facialDistance_div_diam_le`, `facialDistance_div_diam_eq_iff`.
- `facial-distance-diameterArXiv.tex` (, lines 167–334):
  Case 1 (odd $d$), Case 2 (even $d$), and regular simplex characterization.
- `facial-distance-diameterArXiv.tex` (, lines 346–353):
  `localFacialDistance_div_diam_le`.

## Formalization Notes

None. All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Set Finset Metric
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2609_32440

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ### Local facial distance vs. intrinsic facial distance -/

omit [FiniteDimensional ℝ E] in
private lemma extremePoints_sdiff_nonempty_of_properFace {P G : Set E}
    (hP : Convex.IsPolytope P) (hG : Convex.IsFace P G) (hGP : G ≠ P) :
    (P.extremePoints ℝ \ G).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
  have hPG : P ⊆ G := by
    rw [hP.convexHull_extremePoints]
    exact convexHull_min hemp (hG.convex hP.convex)
  exact hGP (Subset.antisymm hG.subset hPG)

/-- For a nonempty face $F$ of a polytope $P$ with $\dim(F) \ge 1$, the local facial distance
$\Phi(F, P)$ is bounded above by the intrinsic facial distance $\Phi(F)$. -/
theorem localFacialDistance_le_facialDistance {P F : Set E} (hP : Convex.IsPolytope P)
    (hF : Convex.IsFace P F) (hdim : 1 ≤ Convex.affineDim F) :
    localFacialDistance F P ≤ facialDistance F := by
  have hFpoly : Convex.IsPolytope F := hP.of_isFace hF
  obtain ⟨G, hGF_face, hGne, hGF_ne, hPhiF⟩ := exists_properFace_facialDistance hFpoly hdim
  rw [hPhiF]
  have hGP_face : Convex.IsFace P G := hF.trans hP hGF_face
  have hGP_ne : G ≠ P := fun hEq ↦
    hGF_ne (Subset.antisymm hGF_face.subset (hEq ▸ hF.subset))
  refine (localFacialDistance_le hGP_face hGne hGP_ne hGF_face.subset).trans ?_
  have hdiff_ne : (F.extremePoints ℝ \ G).Nonempty :=
    extremePoints_sdiff_nonempty_of_properFace hFpoly hGF_face hGF_ne
  refine le_setDist hGne hdiff_ne.convexHull fun x hx y hy ↦ setDist_le_dist hx ?_
  have hsub : F.extremePoints ℝ \ G ⊆ P.extremePoints ℝ \ G := by
    rw [hF.extremePoints_eq]
    exact Set.sdiff_subset_sdiff_left inter_subset_left
  exact convexHull_mono hsub hy

/-! ### Diameter and facial distance of a regular $d$-simplex -/

omit [FiniteDimensional ℝ E] in
private lemma isPolytope_closedSimplex {d : ℕ} (s : Affine.Simplex ℝ E d) :
    Convex.IsPolytope s.closedSimplex := by
  classical
  exact ⟨Finset.univ.image s.points, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Affine.Simplex.closedSimplex_def]⟩

omit [FiniteDimensional ℝ E] in
private lemma affineDim_closedSimplex {d : ℕ} (s : Affine.Simplex ℝ E d) :
    Convex.affineDim s.closedSimplex = d := by
  rw [Convex.affineDim_def, Affine.Simplex.closedSimplex_def, ← direction_affineSpan,
    affineSpan_convexHull, direction_affineSpan]
  exact s.independent.finrank_vectorSpan (Fintype.card_fin (d + 1))

omit [FiniteDimensional ℝ E] in
/-- The diameter of a regular $d$-simplex ($d \ge 1$) of edge length $\ell > 0$ equals $\ell$. -/
theorem diam_eq_of_isRegularKSimplex {d : ℕ} {S : Set E} (s : Affine.Simplex ℝ E d)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hS : S = s.closedSimplex)
    (hdist : ∀ i j, i ≠ j → dist (s.points i) (s.points j) = ℓ) (hd : 1 ≤ d) :
    Metric.diam S = ℓ := by
  have hSpoly : Convex.IsPolytope S := hS ▸ isPolytope_closedSimplex s
  have hSbdd : Bornology.IsBounded S := hSpoly.isCompact.isBounded
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le hℓ.le fun x hx y hy ↦ ?_
    have hy_all : ∀ j : Fin (d + 1), dist y (s.points j) ≤ ℓ := by
      intro j
      have hsub : S ⊆ Metric.closedBall (s.points j) ℓ := by
        rw [hS, Affine.Simplex.closedSimplex_def]
        refine convexHull_min ?_ (convex_closedBall _ _)
        rintro _ ⟨i, rfl⟩
        rw [Metric.mem_closedBall]
        rcases eq_or_ne i j with rfl | hij
        · simp [hℓ.le]
        · exact (hdist i j hij).le
      exact Metric.mem_closedBall.mp (hsub hy)
    have hx_all : S ⊆ Metric.closedBall y ℓ := by
      rw [hS, Affine.Simplex.closedSimplex_def]
      refine convexHull_min ?_ (convex_closedBall _ _)
      rintro _ ⟨j, rfl⟩
      rw [Metric.mem_closedBall, dist_comm]
      exact hy_all j
    exact Metric.mem_closedBall.mp (hx_all hx)
  · let i₀ : Fin (d + 1) := ⟨0, by omega⟩
    let i₁ : Fin (d + 1) := ⟨1, by omega⟩
    have hne : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; simp [i₀, i₁] at this
    have hi₀ : s.points i₀ ∈ S := by
      rw [hS, Affine.Simplex.closedSimplex_def]
      exact subset_convexHull ℝ _ (Set.mem_range_self i₀)
    have hi₁ : s.points i₁ ∈ S := by
      rw [hS, Affine.Simplex.closedSimplex_def]
      exact subset_convexHull ℝ _ (Set.mem_range_self i₁)
    rw [← hdist i₀ i₁ hne]
    exact Metric.dist_le_diam_of_mem hSbdd hi₀ hi₁

omit [FiniteDimensional ℝ E] in
private lemma inner_simplex_sub {d : ℕ} (s : Affine.Simplex ℝ E d) {ℓ : ℝ}
    (hdist : ∀ i j, i ≠ j → dist (s.points i) (s.points j) = ℓ) (i₀ a b : Fin (d + 1)) :
    ⟪s.points a - s.points i₀, s.points b - s.points i₀⟫ =
      (if a = i₀ then 0 else ℓ ^ 2 / 2) + (if b = i₀ then 0 else ℓ ^ 2 / 2) -
        (if a = b then 0 else ℓ ^ 2 / 2) := by
  have hnorm_sq : ∀ x y : Fin (d + 1),
      ‖s.points x - s.points y‖ ^ 2 = if x = y then 0 else ℓ ^ 2 := by
    intro x y
    rcases eq_or_ne x y with rfl | hxy
    · simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxy), ← dist_eq_norm, hdist x y hxy]
  have hsub_eq : (s.points a - s.points i₀) - (s.points b - s.points i₀) =
      s.points a - s.points b := by abel
  have hpol := norm_sub_sq_real (s.points a - s.points i₀) (s.points b - s.points i₀)
  rw [hsub_eq, hnorm_sq a i₀, hnorm_sq b i₀, hnorm_sq a b] at hpol
  split_ifs at hpol ⊢ <;> linarith

omit [FiniteDimensional ℝ E] in
private lemma mem_convexHull_image_simplex_iff {d : ℕ} (s : Affine.Simplex ℝ E d)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hdist : ∀ i j, i ≠ j → dist (s.points i) (s.points j) = ℓ)
    (I : Finset (Fin (d + 1))) (j : Fin (d + 1)) :
    s.points j ∈ convexHull ℝ (s.points '' (I : Set (Fin (d + 1)))) ↔ j ∈ I := by
  refine ⟨fun hmem ↦ ?_, fun hj ↦ subset_convexHull ℝ _ (Set.mem_image_of_mem _ hj)⟩
  by_contra hjI
  classical
  have hcoe : (s.points '' (I : Set (Fin (d + 1)))) = ((I.image s.points : Finset E) : Set E) := by
    rw [Finset.coe_image]
  rw [hcoe] at hmem
  rcases Finset.mem_convexHull'.mp hmem with ⟨w, _, hw_sum, hw_eq⟩
  have hinj : Set.InjOn s.points (I : Set (Fin (d + 1))) := fun a _ b _ h ↦
    s.independent.injective h
  rw [Finset.sum_image hinj] at hw_sum hw_eq
  let α : Fin (d + 1) → ℝ := fun i ↦ w (s.points i)
  have hsum_α : ∑ i ∈ I, α i = 1 := hw_sum
  have hzero : ∑ i ∈ I, α i • (s.points i - s.points j) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum_α, one_smul]
    exact sub_eq_zero.mpr hw_eq
  have hnorm_zero : ‖∑ i ∈ I, α i • (s.points i - s.points j)‖ ^ 2 = 0 := by
    rw [hzero, norm_zero, sq, mul_zero]
  rw [← real_inner_self_eq_norm_sq, sum_inner] at hnorm_zero
  have hexpand : ∑ i ∈ I, ⟪α i • (s.points i - s.points j),
      ∑ k ∈ I, α k • (s.points k - s.points j)⟫ =
      (ℓ ^ 2 / 2) * (1 + ∑ i ∈ I, α i ^ 2) := by
    have hterm : ∀ i ∈ I, ⟪α i • (s.points i - s.points j),
        ∑ k ∈ I, α k • (s.points k - s.points j)⟫ =
        (ℓ ^ 2 / 2) * (α i + α i ^ 2) := by
      intro i hi
      have hij : i ≠ j := fun h ↦ hjI (h ▸ hi)
      rw [inner_sum]
      have hinner : ∀ k ∈ I, ⟪α i • (s.points i - s.points j),
          α k • (s.points k - s.points j)⟫ =
          α i * α k * ((ℓ ^ 2 / 2) + if i = k then ℓ ^ 2 / 2 else 0) := by
        intro k hk
        have hkj : k ≠ j := fun h ↦ hjI (h ▸ hk)
        rw [real_inner_smul_left, real_inner_smul_right, inner_simplex_sub s hdist j i k,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hkj)]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hinner]
      have hsplit : ∑ k ∈ I, α i * α k * ((ℓ ^ 2 / 2) + if i = k then ℓ ^ 2 / 2 else 0) =
          α i * (ℓ ^ 2 / 2) * (∑ k ∈ I, α k) +
            ∑ k ∈ I, (if i = k then α i ^ 2 * (ℓ ^ 2 / 2) else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hik
        · subst hik; ring
        · ring
      rw [hsplit, hsum_α, Finset.sum_ite_eq I i, ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib, hsum_α]
  have hsum_nn : 0 ≤ ∑ i ∈ I, α i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (α i)
  have hpos : 0 < (ℓ ^ 2 / 2) * (1 + ∑ i ∈ I, α i ^ 2) :=
    mul_pos (half_pos (sq_pos_of_pos hℓ)) (by linarith)
  linarith

omit [FiniteDimensional ℝ E] in
private lemma setDist_barycenter_simplex {d : ℕ} (s : Affine.Simplex ℝ E d)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hdist : ∀ i j, i ≠ j → dist (s.points i) (s.points j) = ℓ)
    {I : Finset (Fin (d + 1))} (hI_pos : 1 ≤ I.card) (hI_le : I.card ≤ d) :
    setDist (convexHull ℝ (s.points '' (I : Set (Fin (d + 1)))))
        (convexHull ℝ (s.points '' ((Finset.univ \ I : Finset (Fin (d + 1))) :
          Set (Fin (d + 1))))) =
      ℓ * Real.sqrt ((d + 1 : ℝ) / (2 * ((I.card : ℝ) * ((d + 1 - I.card : ℕ) : ℝ)))) := by
  classical
  let J : Finset (Fin (d + 1)) := Finset.univ \ I
  let r : ℕ := I.card
  let m : ℕ := d + 1 - r
  have hm_eq : J.card = m := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  let pI : E := (r : ℝ)⁻¹ • ∑ i ∈ I, s.points i
  let qI : E := (m : ℝ)⁻¹ • ∑ j ∈ J, s.points j
  let i₀ : Fin (d + 1) := ⟨0, by omega⟩
  have hpI_mem : pI ∈ convexHull ℝ (s.points '' (I : Set (Fin (d + 1)))) := by
    dsimp [pI]
    rw [Finset.smul_sum]
    refine (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ inv_nonneg.mpr hr_pos.le) ?_
      (fun i hi ↦ subset_convexHull ℝ _ (Set.mem_image_of_mem _ hi))
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hr_pos.ne']
  have hqI_mem : qI ∈ convexHull ℝ (s.points '' (J : Set (Fin (d + 1)))) := by
    dsimp [qI]
    rw [Finset.smul_sum]
    refine (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ inv_nonneg.mpr hm_pos.le) ?_
      (fun j hj ↦ subset_convexHull ℝ _ (Set.mem_image_of_mem _ hj))
    rw [Finset.sum_const, hm_eq, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne']
  have hinner_vert : ∀ a ∈ I, ∀ b ∈ J,
      ⟪pI - qI, s.points a - s.points b⟫ = (ℓ ^ 2 / 2) * ((r : ℝ)⁻¹ + (m : ℝ)⁻¹) := by
    intro a ha b hb
    have haJ : a ∉ J := fun h ↦ (Finset.mem_sdiff.mp h).2 ha
    have hbI : b ∉ I := (Finset.mem_sdiff.mp hb).2
    have hpI_sub : pI - s.points i₀ = (r : ℝ)⁻¹ • ∑ i ∈ I, (s.points i - s.points i₀) := by
      dsimp [pI, r]
      rw [Finset.sum_sub_distrib, Finset.sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ (#I),
        smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
    have hqI_sub : qI - s.points i₀ = (m : ℝ)⁻¹ • ∑ j ∈ J, (s.points j - s.points i₀) := by
      dsimp [qI]
      rw [Finset.sum_sub_distrib, Finset.sum_const, hm_eq, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ m,
        smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]
    have hpq : pI - qI = (pI - s.points i₀) - (qI - s.points i₀) := by abel
    have hab : s.points a - s.points b =
        (s.points a - s.points i₀) - (s.points b - s.points i₀) := by abel
    rw [hpq, hab, inner_sub_left, hpI_sub, hqI_sub, real_inner_smul_left, real_inner_smul_left,
      sum_inner, sum_inner]
    have hsumI : ∑ i ∈ I, ⟪s.points i - s.points i₀,
        (s.points a - s.points i₀) - (s.points b - s.points i₀)⟫ =
        (r : ℝ) * ((if a = i₀ then 0 else ℓ ^ 2 / 2) - (if b = i₀ then 0 else ℓ ^ 2 / 2)) +
          ℓ ^ 2 / 2 := by
      have hterm : ∀ i ∈ I, ⟪s.points i - s.points i₀,
          (s.points a - s.points i₀) - (s.points b - s.points i₀)⟫ =
          ((if a = i₀ then 0 else ℓ ^ 2 / 2) - (if b = i₀ then 0 else ℓ ^ 2 / 2)) +
            (if i = a then ℓ ^ 2 / 2 else 0) := by
        intro i hi
        have hib : i ≠ b := fun h ↦ hbI (h ▸ hi)
        rw [inner_sub_right, inner_simplex_sub s hdist i₀ i a, inner_simplex_sub s hdist i₀ i b,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hib)]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_ite_eq' I a, ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]
    have hsumJ : ∑ j ∈ J, ⟪s.points j - s.points i₀,
        (s.points a - s.points i₀) - (s.points b - s.points i₀)⟫ =
        (m : ℝ) * ((if a = i₀ then 0 else ℓ ^ 2 / 2) - (if b = i₀ then 0 else ℓ ^ 2 / 2)) -
          ℓ ^ 2 / 2 := by
      have hterm : ∀ j ∈ J, ⟪s.points j - s.points i₀,
          (s.points a - s.points i₀) - (s.points b - s.points i₀)⟫ =
          ((if a = i₀ then 0 else ℓ ^ 2 / 2) - (if b = i₀ then 0 else ℓ ^ 2 / 2)) -
            (if j = b then ℓ ^ 2 / 2 else 0) := by
        intro j hj
        have hja : j ≠ a := fun h ↦ haJ (h ▸ hj)
        rw [inner_sub_right, inner_simplex_sub s hdist i₀ j a, inner_simplex_sub s hdist i₀ j b,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hja)]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, hm_eq,
        nsmul_eq_mul, Finset.sum_ite_eq' J b, ite_eq_left_iff.mpr (fun h ↦ absurd hb h)]
    rw [hsumI, hsumJ]
    field_simp [hr_pos.ne', hm_pos.ne']
    ring
  have hinner_all : ∀ x ∈ convexHull ℝ (s.points '' (I : Set (Fin (d + 1)))),
      ∀ y ∈ convexHull ℝ (s.points '' (J : Set (Fin (d + 1)))),
      ⟪pI - qI, x - y⟫ = (ℓ ^ 2 / 2) * ((r : ℝ)⁻¹ + (m : ℝ)⁻¹) := by
    intro x hx y hy
    have hconv_y : Convex ℝ {y' : E |
        ⟪pI - qI, x - y'⟫ = (ℓ ^ 2 / 2) * ((r : ℝ)⁻¹ + (m : ℝ)⁻¹)} := by
      intro y₁ hy₁ y₂ hy₂ a b _ _ hab
      change ⟪pI - qI, x - (a • y₁ + b • y₂)⟫ = _
      have hlin : x - (a • y₁ + b • y₂) = a • (x - y₁) + b • (x - y₂) := by
        calc x - (a • y₁ + b • y₂) = (a + b) • x - (a • y₁ + b • y₂) := by rw [hab, one_smul]
          _ = a • (x - y₁) + b • (x - y₂) := by module
      rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right, hy₁, hy₂]
      calc a * ((ℓ ^ 2 / 2) * ((r : ℝ)⁻¹ + (m : ℝ)⁻¹)) +
              b * ((ℓ ^ 2 / 2) * ((r : ℝ)⁻¹ + (m : ℝ)⁻¹))
          = (a + b) * ((ℓ ^ 2 / 2) * ((r : ℝ)⁻¹ + (m : ℝ)⁻¹)) := by ring
        _ = (ℓ ^ 2 / 2) * ((r : ℝ)⁻¹ + (m : ℝ)⁻¹) := by rw [hab, one_mul]
    refine convexHull_min ?_ hconv_y hy
    rintro _ ⟨b, hb, rfl⟩
    have hconv_x : Convex ℝ {x' : E |
        ⟪pI - qI, x' - s.points b⟫ = (ℓ ^ 2 / 2) * ((r : ℝ)⁻¹ + (m : ℝ)⁻¹)} := by
      intro x₁ hx₁ x₂ hx₂ a b₀ _ _ hab
      change ⟪pI - qI, (a • x₁ + b₀ • x₂) - s.points b⟫ = _
      have hlin : (a • x₁ + b₀ • x₂) - s.points b =
          a • (x₁ - s.points b) + b₀ • (x₂ - s.points b) := by
        calc (a • x₁ + b₀ • x₂) - s.points b
            = (a • x₁ + b₀ • x₂) - (a + b₀) • s.points b := by rw [hab, one_smul]
          _ = a • (x₁ - s.points b) + b₀ • (x₂ - s.points b) := by module
      rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right, hx₁, hx₂]
      calc a * ((ℓ ^ 2 / 2) * ((r : ℝ)⁻¹ + (m : ℝ)⁻¹)) +
              b₀ * ((ℓ ^ 2 / 2) * ((r : ℝ)⁻¹ + (m : ℝ)⁻¹))
          = (a + b₀) * ((ℓ ^ 2 / 2) * ((r : ℝ)⁻¹ + (m : ℝ)⁻¹)) := by ring
        _ = (ℓ ^ 2 / 2) * ((r : ℝ)⁻¹ + (m : ℝ)⁻¹) := by rw [hab, one_mul]
    refine convexHull_min ?_ hconv_x hx
    rintro _ ⟨a, ha, rfl⟩
    exact hinner_vert a ha b hb
  have hnorm_sq : ‖pI - qI‖ ^ 2 = (ℓ ^ 2 / 2) * ((r : ℝ)⁻¹ + (m : ℝ)⁻¹) := by
    rw [← real_inner_self_eq_norm_sq]
    exact hinner_all pI hpI_mem qI hqI_mem
  have hnorm_pos : 0 < ‖pI - qI‖ := by
    have hsq_pos : 0 < ‖pI - qI‖ ^ 2 := by
      rw [hnorm_sq]
      exact mul_pos (half_pos (sq_pos_of_pos hℓ))
        (add_pos (inv_pos.mpr hr_pos) (inv_pos.mpr hm_pos))
    nlinarith [norm_nonneg (pI - qI)]
  have hsetDist_eq : setDist (convexHull ℝ (s.points '' (I : Set (Fin (d + 1)))))
      (convexHull ℝ (s.points '' (J : Set (Fin (d + 1))))) = ‖pI - qI‖ := by
    refine le_antisymm ?_ ?_
    · rw [← dist_eq_norm]
      exact setDist_le_dist hpI_mem hqI_mem
    · refine le_setDist ⟨pI, hpI_mem⟩ ⟨qI, hqI_mem⟩ fun x hx y hy ↦ ?_
      have hcs := real_inner_le_norm (pI - qI) (x - y)
      rw [hinner_all x hx y hy, ← hnorm_sq, sq] at hcs
      rw [dist_eq_norm]
      exact le_of_mul_le_mul_left hcs hnorm_pos
  rw [hsetDist_eq]
  have hval_sq : ‖pI - qI‖ ^ 2 =
      (ℓ * Real.sqrt ((d + 1 : ℝ) / (2 * ((r : ℝ) * (m : ℝ))))) ^ 2 := by
    have hm_cast : (m : ℝ) = (d + 1 : ℝ) - (r : ℝ) := by
      dsimp [m]; rw [Nat.cast_sub (by omega : r ≤ d + 1), Nat.cast_add, Nat.cast_one]
    have hnonneg : 0 ≤ (d + 1 : ℝ) / (2 * ((r : ℝ) * (m : ℝ))) := by positivity
    rw [hnorm_sq, mul_pow, Real.sq_sqrt hnonneg]
    field_simp [hr_pos.ne', hm_pos.ne']
    linarith
  have hrhs_nonneg : 0 ≤ ℓ * Real.sqrt ((d + 1 : ℝ) / (2 * ((r : ℝ) * (m : ℝ)))) := by positivity
  nlinarith

/-- The facial distance of a regular $d$-simplex ($d \ge 1$) of edge length $\ell > 0$ equals
$\ell \sqrt{(d+1) / (2\lfloor(d+1)^2/4\rfloor)}$. -/
theorem facialDistance_of_isRegularKSimplex {d : ℕ} {S : Set E} (s : Affine.Simplex ℝ E d)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hS : S = s.closedSimplex)
    (hdist : ∀ i j, i ≠ j → dist (s.points i) (s.points j) = ℓ) (hd : 1 ≤ d) :
    facialDistance S =
      ℓ * Real.sqrt ((d + 1 : ℝ) / (2 * (((d + 1) ^ 2 / 4 : ℕ) : ℝ))) := by
  classical
  have hSpoly : Convex.IsPolytope S := hS ▸ isPolytope_closedSimplex s
  have hSdim : 1 ≤ Convex.affineDim S := by
    rw [hS, affineDim_closedSimplex]; omega
  obtain ⟨F, hF, hFne, hFS, hPhi⟩ := exists_properFace_facialDistance hSpoly hSdim
  have hextr_eq : S.extremePoints ℝ = Set.range s.points := by
    rw [hS, Convex.extremePoints_closedSimplex]
  have hsdiff_eq : ∀ I : Finset (Fin (d + 1)),
      S.extremePoints ℝ \ convexHull ℝ (s.points '' (I : Set (Fin (d + 1)))) =
        s.points '' ((Finset.univ \ I : Finset (Fin (d + 1))) : Set (Fin (d + 1))) := by
    intro I
    ext x
    simp only [hextr_eq, Set.mem_sdiff, Set.mem_range, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨i, rfl⟩, hnot⟩
      refine ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hi ↦ hnot ?_⟩, rfl⟩
      exact (mem_convexHull_image_simplex_iff s hℓ hdist I i).mpr hi
    · rintro ⟨i, hi, rfl⟩
      refine ⟨⟨i, rfl⟩, fun hmem ↦ (Finset.mem_sdiff.mp hi).2 ?_⟩
      exact (mem_convexHull_image_simplex_iff s hℓ hdist I i).mp hmem
  have hquad_le : ∀ r : ℕ, r ≤ d + 1 → r * (d + 1 - r) ≤ (d + 1) ^ 2 / 4 := by
    intro r hr
    refine (Nat.le_div_iff_mul_le (by norm_num : 0 < 4)).mpr ?_
    zify [hr]
    nlinarith [sq_nonneg ((r : ℤ) - ((d + 1 : ℤ) - (r : ℤ)))]
  have hquad_mid : ((d + 1) / 2) * (d + 1 - (d + 1) / 2) = (d + 1) ^ 2 / 4 := by
    rcases Nat.even_or_odd (d + 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk]
      have h1 : (k + k) / 2 = k := by omega
      have h2 : k + k - k = k := by omega
      have h3 : (k + k) ^ 2 / 4 = k * k := by
        have : (k + k) ^ 2 = (k * k) * 4 := by ring
        rw [this, Nat.mul_div_cancel _ (by norm_num : 0 < 4)]
      rw [h1, h2, h3]
    · rw [hk]
      have h1 : (2 * k + 1) / 2 = k := by omega
      have h2 : 2 * k + 1 - k = k + 1 := by omega
      have h3 : (2 * k + 1) ^ 2 / 4 = k * (k + 1) := by
        have : (2 * k + 1) ^ 2 = (k * (k + 1)) * 4 + 1 := by ring
        rw [this]
        omega
      rw [h1, h2, h3]
  refine le_antisymm ?_ ?_
  · let r₀ : ℕ := (d + 1) / 2
    let emb : Fin r₀ → Fin (d + 1) := fun j ↦ ⟨j.1, by omega⟩
    let I₀ : Finset (Fin (d + 1)) := Finset.univ.image emb
    have hI₀_card : I₀.card = r₀ := by
      dsimp only [I₀]
      rw [Finset.card_image_of_injective Finset.univ (f := emb)
        (fun a b h ↦ Fin.ext (@congrArg (Fin (d + 1)) ℕ (emb a) (emb b) Fin.val h)),
        Finset.card_univ, Fintype.card_fin]
    have hI₀_pos : 1 ≤ I₀.card := by rw [hI₀_card]; omega
    have hI₀_le : I₀.card ≤ d := by rw [hI₀_card]; omega
    let F₀ : Set E := convexHull ℝ (s.points '' (I₀ : Set (Fin (d + 1))))
    have hF₀_face : Convex.IsFace S F₀ := by
      rw [hS]
      exact (Convex.isFace_closedSimplex_iff s).mpr ⟨(I₀ : Set (Fin (d + 1))), rfl⟩
    have hF₀_ne : F₀.Nonempty := by
      have hI₀ne : (I₀ : Set (Fin (d + 1))).Nonempty :=
        Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega))
      exact (hI₀ne.image s.points).convexHull
    have hF₀_ne_S : F₀ ≠ S := by
      intro hEq
      have hnot : (Finset.univ \ I₀).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Fintype.card_fin]
        omega
      obtain ⟨j, hj⟩ := hnot
      have hj_mem : s.points j ∈ S := by
        rw [hS, Affine.Simplex.closedSimplex_def]
        exact subset_convexHull ℝ _ (Set.mem_range_self j)
      rw [← hEq] at hj_mem
      exact (Finset.mem_sdiff.mp hj).2
        ((mem_convexHull_image_simplex_iff s hℓ hdist I₀ j).mp hj_mem)
    refine (facialDistance_le hF₀_face hF₀_ne hF₀_ne_S).trans ?_
    rw [hsdiff_eq I₀, setDist_barycenter_simplex s hℓ hdist hI₀_pos hI₀_le, hI₀_card]
    dsimp only [r₀]
    norm_cast
    rw [hquad_mid]
  · rw [hPhi]
    obtain ⟨Iset, hFeq⟩ := (Convex.isFace_closedSimplex_iff s).mp (hS ▸ hF)
    let I : Finset (Fin (d + 1)) := Iset.toFinite.toFinset
    have hIcoe : (I : Set (Fin (d + 1))) = Iset := Iset.toFinite.coe_toFinset
    have hF_eq_I : F = convexHull ℝ (s.points '' (I : Set (Fin (d + 1)))) := by
      rw [hIcoe, hFeq]
    have hI_pos : 1 ≤ I.card := by
      by_contra hemp
      have hIempty : I = ∅ := Finset.card_eq_zero.mp (by omega)
      have hIset_empty : Iset = ∅ := by rw [← hIcoe, hIempty]; simp
      rw [hFeq, hIset_empty, Set.image_empty, convexHull_empty] at hFne
      exact hFne.ne_empty rfl
    have hI_le : I.card ≤ d := by
      by_contra hgt
      have hle_univ : I.card ≤ d + 1 := by simpa using Finset.card_le_univ I
      have huniv : I = Finset.univ := Finset.eq_univ_of_card _ (by
        rw [Fintype.card_fin]; omega)
      apply hFS
      rw [hF_eq_I, huniv, Finset.coe_univ, image_univ, hS, Affine.Simplex.closedSimplex_def]
    rw [hF_eq_I, hsdiff_eq I, setDist_barycenter_simplex s hℓ hdist hI_pos hI_le]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hℓ.le
    have hq := hquad_le I.card (by omega)
    have hpos_den : (0 : ℝ) < 2 * ((I.card : ℝ) * ((d + 1 - I.card : ℕ) : ℝ)) := by
      have : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (by omega)
      have : (0 : ℝ) < ((d + 1 - I.card : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    refine div_le_div_of_nonneg_left (by positivity) hpos_den ?_
    have hcast : ((I.card * (d + 1 - I.card) : ℕ) : ℝ) ≤ (((d + 1) ^ 2 / 4 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hq
    push_cast at hcast
    linarith

/-- The ratio $\Phi(S) / \mathrm{diam}(S)$ for any regular $d$-simplex ($d \ge 1$) equals
$\sqrt{(d+1) / (2\lfloor(d+1)^2/4\rfloor)}$. -/
theorem facialDistance_div_diam_of_isRegularKSimplex {d : ℕ} {S : Set E}
    (hS : IsRegularKSimplex d S) (hd : 1 ≤ d) :
    facialDistance S / Metric.diam S =
      Real.sqrt ((d + 1 : ℝ) / (2 * (((d + 1) ^ 2 / 4 : ℕ) : ℝ))) := by
  obtain ⟨s, ℓ, hℓ, hSeq, hdist⟩ := hS
  rw [facialDistance_of_isRegularKSimplex s hℓ hSeq hdist hd,
    diam_eq_of_isRegularKSimplex s hℓ hSeq hdist hd, mul_div_cancel_left₀ _ hℓ.ne']

/-! ### Sharp upper bound and characterization of equality (Theorem 1.1) -/

omit [FiniteDimensional ℝ E] in
private lemma exists_extremePoint_mem_sdiff_of_ssubset {U F G : Set E}
    (hU : Convex.IsPolytope U) (hF : Convex.IsFace U F) (hG : Convex.IsFace U G) (hFG : F ⊂ G) :
    ∃ c ∈ U.extremePoints ℝ, c ∈ G \ F := by
  by_contra hnone
  push Not at hnone
  have hsub : U.extremePoints ℝ ∩ G ⊆ F := fun x ⟨hxU, hxG⟩ ↦
    by_contra fun hxF ↦ hnone x hxU ⟨hxG, hxF⟩
  have hGF : G ⊆ F := by
    rw [hG.eq_convexHull_extremePoints hU]
    exact convexHull_min hsub (hF.convex hU.convex)
  exact hFG.not_subset hGF

private lemma isRegularKSimplex_of_minVertexDist_eq_diam {P : Set E} {d : ℕ}
    (hP : Convex.IsPolytope P) (hdim : Convex.affineDim P = d) (hd : 1 ≤ d)
    (heq : minVertexDist P = Metric.diam P) : IsRegularKSimplex d P := by
  classical
  let ℓ : ℝ := Metric.diam P
  have hℓ : 0 < ℓ := by
    dsimp only [ℓ]
    rw [← heq]
    exact minVertexDist_pos hP (by omega)
  have hPbdd : Bornology.IsBounded P := hP.isCompact.isBounded
  have hdist_all : ∀ u ∈ P.extremePoints ℝ, ∀ v ∈ P.extremePoints ℝ,
      u ≠ v → dist u v = ℓ := by
    intro u hu v hv huv
    refine le_antisymm ?_ ?_
    · exact Metric.dist_le_diam_of_mem hPbdd (extremePoints_subset hu) (extremePoints_subset hv)
    · dsimp only [ℓ]
      rw [← heq]
      exact minVertexDist_le_dist hu hv huv
  let V : Finset E := hP.extremePoints_finite.toFinset
  have hV_coe : (V : Set E) = P.extremePoints ℝ := hP.extremePoints_finite.coe_toFinset
  have hV_ne : V.Nonempty := by
    rw [← Finset.coe_nonempty, hV_coe]
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hPempty : P = ∅ := by rw [hP.convexHull_extremePoints, hemp, convexHull_empty]
    rw [hPempty, Convex.affineDim_empty] at hdim
    omega
  let k : ℕ := V.card - 1
  have hk : k + 1 = V.card := Nat.sub_add_cancel hV_ne.card_pos
  let e : Fin (k + 1) ≃ V := (finCongr hk).trans V.equivFin.symm
  let pts : Fin (k + 1) → E := fun i ↦ (e i).1
  have hpts_dist : ∀ i j, i ≠ j → dist (pts i) (pts j) = ℓ := by
    intro i j hij
    have heij : pts i ≠ pts j := fun h ↦ hij (e.injective (Subtype.ext h))
    exact hdist_all (pts i) (hV_coe ▸ (e i).2) (pts j) (hV_coe ▸ (e j).2) heij
  have hind : AffineIndependent ℝ pts := by
    rw [affineIndependent_iff]
    intro S w hw_sum hw_zero i hi
    have hinner_zero : ∑ a ∈ S, ∑ b ∈ S, w a * w b * (2 * ⟪pts a, pts b⟫) = 0 := by
      have : 2 * ⟪∑ a ∈ S, w a • pts a, ∑ b ∈ S, w b • pts b⟫ = 0 := by
        rw [hw_zero, inner_zero_left, mul_zero]
      rw [← this, sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    have hpol : ∀ a b : Fin (k + 1),
        2 * ⟪pts a, pts b⟫ = ‖pts a‖ ^ 2 + ‖pts b‖ ^ 2 - (if a = b then 0 else ℓ ^ 2) := by
      intro a b
      have h := norm_sub_sq_real (pts a) (pts b)
      rcases eq_or_ne a b with rfl | hab
      · simp
        ring
      · rw [← dist_eq_norm, hpts_dist a b hab] at h
        rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hab)]
        linarith
    have hexpand : ∑ a ∈ S, ∑ b ∈ S, w a * w b * (2 * ⟪pts a, pts b⟫) =
        ℓ ^ 2 * ∑ a ∈ S, w a ^ 2 := by
      simp_rw [hpol]
      have h1 : ∑ a ∈ S, ∑ b ∈ S, w a * w b * ‖pts a‖ ^ 2 = 0 := by
        have : ∀ a ∈ S, ∑ b ∈ S, w a * w b * ‖pts a‖ ^ 2 =
            (w a * ‖pts a‖ ^ 2) * ∑ b ∈ S, w b := fun a _ ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
        rw [Finset.sum_congr rfl this, hw_sum]
        simp
      have h2 : ∑ a ∈ S, ∑ b ∈ S, w a * w b * ‖pts b‖ ^ 2 = 0 := by
        have : ∀ a ∈ S, ∑ b ∈ S, w a * w b * ‖pts b‖ ^ 2 =
            w a * ∑ b ∈ S, w b * ‖pts b‖ ^ 2 := fun a _ ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
        rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hw_sum, zero_mul]
      have h3 : ∑ a ∈ S, ∑ b ∈ S, w a * w b * (if a = b then 0 else ℓ ^ 2) =
          -ℓ ^ 2 * ∑ a ∈ S, w a ^ 2 := by
        have : ∀ a ∈ S, ∑ b ∈ S, w a * w b * (if a = b then 0 else ℓ ^ 2) =
            w a * ℓ ^ 2 * (∑ b ∈ S, w b) - w a ^ 2 * ℓ ^ 2 := by
          intro a ha
          have hsub : ∑ b ∈ S, w a * w b * (if a = b then 0 else ℓ ^ 2) =
              ∑ b ∈ S, (w a * w b * ℓ ^ 2 - if a = b then w a ^ 2 * ℓ ^ 2 else 0) := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            split_ifs with hab
            · subst hab; ring
            · ring
          rw [hsub, Finset.sum_sub_distrib, Finset.sum_ite_eq S a,
            ite_eq_left_iff.mpr (fun h ↦ absurd ha h), Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun b _ ↦ by ring
        rw [Finset.sum_congr rfl this, hw_sum]
        simp [← Finset.sum_mul]
        ring
      have hsplit : ∑ a ∈ S, ∑ b ∈ S,
          w a * w b * (‖pts a‖ ^ 2 + ‖pts b‖ ^ 2 - (if a = b then 0 else ℓ ^ 2)) =
          (∑ a ∈ S, ∑ b ∈ S, w a * w b * ‖pts a‖ ^ 2) +
            (∑ a ∈ S, ∑ b ∈ S, w a * w b * ‖pts b‖ ^ 2) -
            (∑ a ∈ S, ∑ b ∈ S, w a * w b * (if a = b then 0 else ℓ ^ 2)) := by
        simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [hsplit, h1, h2, h3]
      ring
    rw [hexpand] at hinner_zero
    have hsum_zero : ∑ a ∈ S, w a ^ 2 = 0 :=
      (mul_eq_zero.mp hinner_zero).resolve_left (sq_pos_of_pos hℓ).ne'
    have hsq_zero : w i ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a _ ↦ sq_nonneg (w a))).mp hsum_zero i hi
    exact sq_eq_zero_iff.mp hsq_zero
  let s : Affine.Simplex ℝ E k := ⟨pts, hind⟩
  have hrange : Set.range s.points = P.extremePoints ℝ := by
    rw [← hV_coe]
    ext x
    simp only [s, pts, Set.mem_range, Finset.mem_coe]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  have hPs : P = s.closedSimplex := by
    rw [hP.convexHull_extremePoints, ← hrange, Affine.Simplex.closedSimplex_def]
  have hkd : k = d := by
    rw [← hdim, hPs, affineDim_closedSimplex]
  subst hkd
  exact ⟨s, ℓ, hℓ, hPs, hpts_dist⟩

omit [FiniteDimensional ℝ E] in
private lemma avg_balancing_bound {P L U_t : Set E} {t : ℕ} (ht : 0 < t)
    (hPconv : Convex ℝ P) (hL_face : Convex.IsFace P L)
    (hdiam_nn : 0 ≤ Metric.diam P) {p q : Fin t → E}
    (hp_mem : ∀ r : Fin t, p r ∈ P.extremePoints ℝ ∧ p r ∈ L)
    (hq_mem : ∀ r : Fin t, q r ∈ P.extremePoints ℝ ∧ q r ∉ U_t)
    (hdist0 : dist (p ⟨0, ht⟩) (q ⟨0, ht⟩) = minVertexDist P)
    (hdist_bounds : ∀ r : Fin t,
      minVertexDist P ≤ dist (p r) (q r) ∧ dist (p r) (q r) ≤ Metric.diam P)
    (hnorm_sq : ‖∑ r : Fin t, (p r - q r)‖ ^ 2 ≤ ∑ r : Fin t, ‖p r - q r‖ ^ 2) :
    ((t : ℝ)⁻¹ • ∑ r : Fin t, p r) ∈ L ∧
    ((t : ℝ)⁻¹ • ∑ r : Fin t, q r) ∈ convexHull ℝ (P.extremePoints ℝ \ U_t) ∧
    ‖((t : ℝ)⁻¹ • ∑ r : Fin t, p r) - ((t : ℝ)⁻¹ • ∑ r : Fin t, q r)‖ ^ 2 ≤
      (minVertexDist P ^ 2 + ((t : ℝ) - 1) * Metric.diam P ^ 2) / (t : ℝ) ^ 2 := by
  have hT_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.smul_sum]
    refine (hL_face.convex hPconv).sum_mem (fun _ _ ↦ inv_nonneg.mpr hT_pos.le) ?_
      (fun r _ ↦ (hp_mem r).2)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hT_pos.ne']
  · rw [Finset.smul_sum]
    refine (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ inv_nonneg.mpr hT_pos.le) ?_
      (fun r _ ↦ subset_convexHull ℝ _ ⟨(hq_mem r).1, (hq_mem r).2⟩)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hT_pos.ne']
  · have hpq_diff : ((t : ℝ)⁻¹ • ∑ r : Fin t, p r) - ((t : ℝ)⁻¹ • ∑ r : Fin t, q r) =
        (t : ℝ)⁻¹ • ∑ r : Fin t, (p r - q r) := by
      rw [Finset.sum_sub_distrib, smul_sub]
    rw [hpq_diff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hT_pos.le), mul_pow,
      inv_pow, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg (t : ℝ)))
    refine hnorm_sq.trans ?_
    let r₀ : Fin t := ⟨0, ht⟩
    rw [← Finset.add_sum_erase Finset.univ (fun r : Fin t ↦ ‖p r - q r‖ ^ 2) (Finset.mem_univ r₀)]
    have h0 : ‖p r₀ - q r₀‖ ^ 2 = minVertexDist P ^ 2 := by
      rw [← dist_eq_norm, hdist0]
    have hrest : ∑ r ∈ Finset.univ.erase r₀, ‖p r - q r‖ ^ 2 ≤
        ((t : ℝ) - 1) * Metric.diam P ^ 2 := by
      have hterm : ∀ r ∈ Finset.univ.erase r₀, ‖p r - q r‖ ^ 2 ≤ Metric.diam P ^ 2 := by
        intro r _
        rw [← dist_eq_norm]
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg dist_nonneg, abs_of_nonneg hdiam_nn]
          exact (hdist_bounds r).2)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub ht, Nat.cast_one]
    linarith

omit [FiniteDimensional ℝ E] in
private lemma variance_bound_sum_elim {P : Set E} (hPbdd : Bornology.IsBounded P)
    (hrho_pos : 0 < minVertexDist P) (hdiam_pos : 0 < Metric.diam P)
    {t : ℕ} (ht : 0 < t) {p q : Fin t → E}
    (hp_ext : ∀ r : Fin t, p r ∈ P.extremePoints ℝ)
    (hq_ext : ∀ r : Fin t, q r ∈ P.extremePoints ℝ)
    (hp_inj : Function.Injective p) (hq_inj : Function.Injective q)
    (hpq_ne : ∀ r₁ r₂ : Fin t, p r₁ ≠ q r₂)
    {c : E} (hc_ext : c ∈ P.extremePoints ℝ) :
    ‖((2 : ℝ)⁻¹) • (((t : ℝ)⁻¹ • ∑ r : Fin t, p r) + ((t : ℝ)⁻¹ • ∑ r : Fin t, q r)) - c‖ ^ 2 +
        ((2 * (t : ℝ) - 1) / (4 * (t : ℝ))) * minVertexDist P ^ 2 ≤
      Metric.diam P ^ 2 := by
  classical
  have hT_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  let mAvg : E := ((2 : ℝ)⁻¹) • (((t : ℝ)⁻¹ • ∑ r : Fin t, p r) + ((t : ℝ)⁻¹ • ∑ r : Fin t, q r))
  let v : Fin t ⊕ Fin t → E := Sum.elim p q
  have hv_ext : ∀ x, v x ∈ P.extremePoints ℝ := by
    rintro (r | r)
    · exact hp_ext r
    · exact hq_ext r
  have hv_inj : Function.Injective v := by
    rintro (r₁ | r₁) (r₂ | r₂) h
    · exact congrArg Sum.inl (hp_inj h)
    · exact False.elim (hpq_ne r₁ r₂ h)
    · exact False.elim (hpq_ne r₂ r₁ h.symm)
    · exact congrArg Sum.inr (hq_inj h)
  have hsum_v : ∑ x : Fin t ⊕ Fin t, v x = (2 * (t : ℝ)) • mAvg := by
    rw [Fintype.sum_sum_type]
    dsimp [v, mAvg]
    rw [← smul_add, smul_smul, smul_smul]
    have hcoeff : 2 * (t : ℝ) * (2 : ℝ)⁻¹ * (t : ℝ)⁻¹ = 1 := by
      field_simp [hT_pos.ne']
    rw [hcoeff, one_smul]
  have hsum_center : ∑ x : Fin t ⊕ Fin t, (v x - mAvg) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, hsum_v, add_nsmul, ← Nat.cast_smul_eq_nsmul ℝ t mAvg]
    module
  have hdecomp_c : ∑ x : Fin t ⊕ Fin t, ‖v x - c‖ ^ 2 =
      (∑ x : Fin t ⊕ Fin t, ‖v x - mAvg‖ ^ 2) + (2 * (t : ℝ)) * ‖mAvg - c‖ ^ 2 := by
    have hterm : ∀ x ∈ (Finset.univ : Finset (Fin t ⊕ Fin t)), ‖v x - c‖ ^ 2 =
        ‖v x - mAvg‖ ^ 2 + 2 * ⟪v x - mAvg, mAvg - c⟫ + ‖mAvg - c‖ ^ 2 := by
      intro x _
      have : v x - c = (v x - mAvg) + (mAvg - c) := by abel
      rw [this, norm_add_sq_real]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← sum_inner, hsum_center, inner_zero_left, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, two_mul]
  have hdecomp_pair : ∑ x : Fin t ⊕ Fin t, ∑ y : Fin t ⊕ Fin t, ‖v x - v y‖ ^ 2 =
      2 * (2 * (t : ℝ)) * ∑ x : Fin t ⊕ Fin t, ‖v x - mAvg‖ ^ 2 := by
    have hterm : ∀ x y : Fin t ⊕ Fin t, ‖v x - v y‖ ^ 2 =
        ‖v x - mAvg‖ ^ 2 - 2 * ⟪v x - mAvg, v y - mAvg⟫ + ‖v y - mAvg‖ ^ 2 := by
      intro x y
      have : v x - v y = (v x - mAvg) - (v y - mAvg) := by abel
      rw [this, norm_sub_sq_real]
    have hcross : ∑ x : Fin t ⊕ Fin t, ∑ y : Fin t ⊕ Fin t, ⟪v x - mAvg, v y - mAvg⟫ = 0 := by
      simp_rw [← inner_sum, hsum_center, inner_zero_right, Finset.sum_const_zero]
    have h1 : ∑ x : Fin t ⊕ Fin t, ∑ y : Fin t ⊕ Fin t, ‖v x - mAvg‖ ^ 2 =
        (2 * (t : ℝ)) * ∑ x : Fin t ⊕ Fin t, ‖v x - mAvg‖ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, ← Finset.mul_sum, two_mul]
    have h2 : ∑ x : Fin t ⊕ Fin t, ∑ y : Fin t ⊕ Fin t, ‖v y - mAvg‖ ^ 2 =
        (2 * (t : ℝ)) * ∑ x : Fin t ⊕ Fin t, ‖v x - mAvg‖ ^ 2 := by
      rw [Finset.sum_comm]
      exact h1
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, h2, hcross]
    ring
  have hpair_lb : (2 * (t : ℝ)) * (2 * (t : ℝ) - 1) * minVertexDist P ^ 2 ≤
      ∑ x : Fin t ⊕ Fin t, ∑ y : Fin t ⊕ Fin t, ‖v x - v y‖ ^ 2 := by
    have hterm : ∀ z ∈ (Finset.univ : Finset (Fin t ⊕ Fin t)).offDiag,
        minVertexDist P ^ 2 ≤ ‖v z.1 - v z.2‖ ^ 2 := by
      intro z hz
      have hne : z.1 ≠ z.2 := (Finset.mem_offDiag.mp hz).2.2
      rw [← dist_eq_norm]
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg hrho_pos.le, abs_of_nonneg dist_nonneg]
        exact minVertexDist_le_dist (hv_ext z.1) (hv_ext z.2) (hv_inj.ne hne))
    have hoff : (2 * (t : ℝ)) * (2 * (t : ℝ) - 1) * minVertexDist P ^ 2 ≤
        ∑ z ∈ (Finset.univ : Finset (Fin t ⊕ Fin t)).offDiag, ‖v z.1 - v z.2‖ ^ 2 := by
      calc (2 * (t : ℝ)) * (2 * (t : ℝ) - 1) * minVertexDist P ^ 2
          = ∑ _z ∈ (Finset.univ : Finset (Fin t ⊕ Fin t)).offDiag, minVertexDist P ^ 2 := by
              rw [Finset.sum_const, Finset.offDiag_card, Finset.card_univ, Fintype.card_sum,
                Fintype.card_fin, nsmul_eq_mul]
              congr 1
              rw [Nat.cast_sub (by nlinarith : t + t ≤ (t + t) * (t + t)), Nat.cast_mul,
                Nat.cast_add]
              ring
        _ ≤ ∑ z ∈ (Finset.univ : Finset (Fin t ⊕ Fin t)).offDiag, ‖v z.1 - v z.2‖ ^ 2 :=
              Finset.sum_le_sum hterm
    calc (2 * (t : ℝ)) * (2 * (t : ℝ) - 1) * minVertexDist P ^ 2
        ≤ ∑ z ∈ (Finset.univ : Finset (Fin t ⊕ Fin t)).offDiag, ‖v z.1 - v z.2‖ ^ 2 := hoff
      _ ≤ ∑ z ∈ (Finset.univ : Finset (Fin t ⊕ Fin t)) ×ˢ Finset.univ, ‖v z.1 - v z.2‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ ↦ sq_nonneg _)
      _ = ∑ x : Fin t ⊕ Fin t, ∑ y : Fin t ⊕ Fin t, ‖v x - v y‖ ^ 2 :=
          Finset.sum_product' Finset.univ Finset.univ (fun x y ↦ ‖v x - v y‖ ^ 2)
  have hsum_c_ub : ∑ x : Fin t ⊕ Fin t, ‖v x - c‖ ^ 2 ≤
      (2 * (t : ℝ)) * Metric.diam P ^ 2 := by
    have hterm : ∀ x ∈ (Finset.univ : Finset (Fin t ⊕ Fin t)),
        ‖v x - c‖ ^ 2 ≤ Metric.diam P ^ 2 := by
      intro x _
      rw [← dist_eq_norm]
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg dist_nonneg, abs_of_nonneg hdiam_pos.le]
        exact Metric.dist_le_diam_of_mem hPbdd
          (extremePoints_subset (hv_ext x)) (extremePoints_subset hc_ext))
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, two_mul]
  rw [hdecomp_c] at hsum_c_ub
  rw [hdecomp_pair] at hpair_lb
  have h2T_pos : (0 : ℝ) < 2 * (t : ℝ) := by positivity
  have h1 : ‖mAvg - c‖ ^ 2 + (2 * (t : ℝ))⁻¹ * ∑ x : Fin t ⊕ Fin t, ‖v x - mAvg‖ ^ 2 ≤
      Metric.diam P ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsum_c_ub (inv_nonneg.mpr h2T_pos.le)
    have hcancel : (2 * (t : ℝ))⁻¹ * ((2 * (t : ℝ)) * ‖mAvg - c‖ ^ 2) = ‖mAvg - c‖ ^ 2 := by
      field_simp [h2T_pos.ne']
    have hrhs_c : (2 * (t : ℝ))⁻¹ * ((2 * (t : ℝ)) * Metric.diam P ^ 2) = Metric.diam P ^ 2 := by
      field_simp [h2T_pos.ne']
    rw [mul_add, hcancel, hrhs_c, add_comm] at hmul
    exact hmul
  have h2 : ((2 * (t : ℝ) - 1) / (4 * (t : ℝ))) * minVertexDist P ^ 2 ≤
      (2 * (t : ℝ))⁻¹ * ∑ x : Fin t ⊕ Fin t, ‖v x - mAvg‖ ^ 2 := by
    have hden_pos : (0 : ℝ) < 2 * (2 * (t : ℝ)) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpair_lb (inv_nonneg.mpr hden_pos.le)
    have hlhs : (2 * (2 * (t : ℝ)) ^ 2)⁻¹ * ((2 * (t : ℝ)) * (2 * (t : ℝ) - 1) *
        minVertexDist P ^ 2) = ((2 * (t : ℝ) - 1) / (4 * (t : ℝ))) * minVertexDist P ^ 2 := by
      field_simp [hT_pos.ne']; ring
    have hrhs : (2 * (2 * (t : ℝ)) ^ 2)⁻¹ * (2 * (2 * (t : ℝ)) *
        ∑ x : Fin t ⊕ Fin t, ‖v x - mAvg‖ ^ 2) =
        (2 * (t : ℝ))⁻¹ * ∑ x : Fin t ⊕ Fin t, ‖v x - mAvg‖ ^ 2 := by
      field_simp [hT_pos.ne']
    rw [hlhs, hrhs] at hmul
    exact hmul
  dsimp [mAvg] at h1 h2
  linarith

private lemma facialDistance_sq_bound_and_rigidity {P : Set E} {d : ℕ}
    (hP : Convex.IsPolytope P) (hdim : Convex.affineDim P = d) (hd : 2 ≤ d) :
    facialDistance P ^ 2 ≤
      ((d + 1 : ℝ) / (2 * (((d + 1) ^ 2 / 4 : ℕ) : ℝ))) * Metric.diam P ^ 2 ∧
    (facialDistance P ^ 2 =
      ((d + 1 : ℝ) / (2 * (((d + 1) ^ 2 / 4 : ℕ) : ℝ))) * Metric.diam P ^ 2 →
      minVertexDist P = Metric.diam P) := by
  have hPconv : Convex ℝ P := hP.convex
  have hPbdd : Bornology.IsBounded P := hP.isCompact.isBounded
  have hdim1 : 1 ≤ Convex.affineDim P := by omega
  have hrho_pos : 0 < minVertexDist P := minVertexDist_pos hP hdim1
  have hrho_le_diam : minVertexDist P ≤ Metric.diam P := by
    obtain ⟨u, hu, v, hv, _, huv⟩ := exists_extremePoints_dist_eq_minVertexDist hP hdim1
    rw [← huv]
    exact Metric.dist_le_diam_of_mem hPbdd (extremePoints_subset hu) (extremePoints_subset hv)
  have hdiam_pos : 0 < Metric.diam P := lt_of_lt_of_le hrho_pos hrho_le_diam
  rcases Nat.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
  · -- Case 2: `d = 2 * k` is even
    let t : ℕ := k
    have ht_pos : 0 < t := by omega
    obtain ⟨L, U_t, p, q, hL_face, hUt_face, hLUt, hdim_L, hdim_Ut, _, hpos,
      hp_mem, hq_mem, hp_inj, hq_inj, hpq_ne, hdist0, hdist_bounds, hnorm_sq⟩ :=
      exists_face_nesting_chain hP hdim1 (by omega : 2 * t ≤ Convex.affineDim P + 1)
    obtain ⟨hLne, hUtne⟩ := hpos ht_pos
    have hUt_ne_P : U_t ≠ P := fun hEq ↦
      (hq_mem ⟨0, ht_pos⟩).2 (hEq ▸ extremePoints_subset (hq_mem ⟨0, ht_pos⟩).1)
    have hL_ne_P : L ≠ P := fun hEq ↦ hUt_ne_P (Subset.antisymm hUt_face.subset (hEq ▸ hLUt))
    have hL_ssubset_Ut : L ⊂ U_t := by
      refine hLUt.ssubset_of_ne fun hEq ↦ ?_
      rw [hEq, hdim_Ut, hdim, hk] at hdim_L
      omega
    obtain ⟨c, hc_ext, hc_Ut, hc_not_L⟩ :=
      exists_extremePoint_mem_sdiff_of_ssubset hP hL_face hUt_face hL_ssubset_Ut
    obtain ⟨hpAvg_L, hqAvg_U, hbal⟩ := avg_balancing_bound ht_pos hPconv hL_face hdiam_pos.le
      hp_mem hq_mem (hdist0 ht_pos) hdist_bounds hnorm_sq
    let pAvg : E := (t : ℝ)⁻¹ • ∑ r : Fin t, p r
    let qAvg : E := (t : ℝ)⁻¹ • ∑ r : Fin t, q r
    let mAvg : E := ((2 : ℝ)⁻¹) • (pAvg + qAvg)
    have hqAvg_L : qAvg ∈ convexHull ℝ (P.extremePoints ℝ \ L) :=
      convexHull_mono (Set.sdiff_subset_sdiff_right hLUt) hqAvg_U
    have hvar : ‖mAvg - c‖ ^ 2 + ((2 * (t : ℝ) - 1) / (4 * (t : ℝ))) * minVertexDist P ^ 2 ≤
        Metric.diam P ^ 2 :=
      variance_bound_sum_elim hPbdd hrho_pos hdiam_pos ht_pos
        (fun r ↦ (hp_mem r).1) (fun r ↦ (hq_mem r).1) hp_inj hq_inj hpq_ne hc_ext
    have hT_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
    have hTp1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    let wL : E := ((t : ℝ) + 1)⁻¹ • ((t : ℝ) • qAvg + c)
    let wU : E := ((t : ℝ) + 1)⁻¹ • ((t : ℝ) • pAvg + c)
    have hwL_mem : wL ∈ convexHull ℝ (P.extremePoints ℝ \ L) := by
      have hwL_eq : wL = ((t : ℝ) / ((t : ℝ) + 1)) • qAvg + ((1 : ℝ) / ((t : ℝ) + 1)) • c := by
        dsimp [wL]; rw [smul_add, smul_smul]; congr 1 <;> congr 1 <;> field_simp [hTp1_pos.ne']
      rw [hwL_eq]
      refine (convex_convexHull ℝ _) hqAvg_L (subset_convexHull ℝ _ ⟨hc_ext, hc_not_L⟩)
        (by positivity) (by positivity) ?_
      field_simp [hTp1_pos.ne']
    have hwU_mem : wU ∈ U_t := by
      have hwU_eq : wU = ((t : ℝ) / ((t : ℝ) + 1)) • pAvg + ((1 : ℝ) / ((t : ℝ) + 1)) • c := by
        dsimp [wU]; rw [smul_add, smul_smul]; congr 1 <;> congr 1 <;> field_simp [hTp1_pos.ne']
      rw [hwU_eq]
      refine (hUt_face.convex hPconv) (hLUt hpAvg_L) hc_Ut (by positivity) (by positivity) ?_
      field_simp [hTp1_pos.ne']
    have hcand : facialDistance P ^ 2 ≤
        ((2 * (t : ℝ) + 1) ^ 2 / (4 * ((t : ℝ) + 1) ^ 2)) * ‖pAvg - qAvg‖ ^ 2 +
          (1 / ((t : ℝ) + 1) ^ 2) * ‖mAvg - c‖ ^ 2 := by
      let u : E := ((2 * (t : ℝ) + 1) / 2) • (pAvg - qAvg)
      let w : E := mAvg - c
      have hp_wL : pAvg - wL = ((t : ℝ) + 1)⁻¹ • (u + w) := by
        have h1 : ((t : ℝ) + 1) • (pAvg - wL) = u + w := by
          dsimp [wL, u, w, mAvg]; rw [smul_sub, smul_inv_smul₀ hTp1_pos.ne']; module
        rw [← h1, inv_smul_smul₀ hTp1_pos.ne']
      have hq_wU : qAvg - wU = ((t : ℝ) + 1)⁻¹ • (-u + w) := by
        have h1 : ((t : ℝ) + 1) • (qAvg - wU) = -u + w := by
          dsimp [wU, u, w, mAvg]; rw [smul_sub, smul_inv_smul₀ hTp1_pos.ne']; module
        rw [← h1, inv_smul_smul₀ hTp1_pos.ne']
      have hpar : ‖pAvg - wL‖ ^ 2 + ‖qAvg - wU‖ ^ 2 =
          ((t : ℝ) + 1)⁻¹ ^ 2 * (2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2) := by
        rw [hp_wL, hq_wU, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hTp1_pos.le),
          mul_pow, mul_pow]
        have h1 := norm_add_sq_real u w
        have h2 := norm_sub_sq_real u w
        have hneg : -u + w = w - u := by abel
        rw [hneg, norm_sub_rev w u]
        calc ((t : ℝ) + 1)⁻¹ ^ 2 * ‖u + w‖ ^ 2 + ((t : ℝ) + 1)⁻¹ ^ 2 * ‖u - w‖ ^ 2
            = ((t : ℝ) + 1)⁻¹ ^ 2 * (‖u + w‖ ^ 2 + ‖u - w‖ ^ 2) := by ring
          _ = ((t : ℝ) + 1)⁻¹ ^ 2 * (2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2) := by rw [h1, h2]; ring
      have hu_norm : ‖u‖ ^ 2 = ((2 * (t : ℝ) + 1) / 2) ^ 2 * ‖pAvg - qAvg‖ ^ 2 := by
        dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      have hsq1 : facialDistance P ^ 2 ≤ ‖pAvg - wL‖ ^ 2 := by
        refine sq_le_sq.mpr ?_
        rw [abs_of_nonneg (facialDistance_nonneg P), abs_of_nonneg (norm_nonneg _), ← dist_eq_norm]
        exact facialDistance_le_dist hL_face hLne hL_ne_P hpAvg_L hwL_mem
      have hsq2 : facialDistance P ^ 2 ≤ ‖qAvg - wU‖ ^ 2 := by
        refine sq_le_sq.mpr ?_
        rw [abs_of_nonneg (facialDistance_nonneg P), abs_of_nonneg (norm_nonneg _),
          ← dist_eq_norm, dist_comm]
        exact facialDistance_le_dist hUt_face hUtne hUt_ne_P hwU_mem hqAvg_U
      have havg : facialDistance P ^ 2 ≤ (1 / 2 : ℝ) * (‖pAvg - wL‖ ^ 2 + ‖qAvg - wU‖ ^ 2) := by
        linarith
      rw [hpar, hu_norm] at havg
      have halg : (1 / 2 : ℝ) * (((t : ℝ) + 1)⁻¹ ^ 2 *
            (2 * (((2 * (t : ℝ) + 1) / 2) ^ 2 * ‖pAvg - qAvg‖ ^ 2) + 2 * ‖w‖ ^ 2)) =
          ((2 * (t : ℝ) + 1) ^ 2 / (4 * ((t : ℝ) + 1) ^ 2)) * ‖pAvg - qAvg‖ ^ 2 +
            (1 / ((t : ℝ) + 1) ^ 2) * ‖w‖ ^ 2 := by
        field_simp [hTp1_pos.ne']; ring
      linarith
    have hcomb : facialDistance P ^ 2 ≤
        ((2 * (t : ℝ) + 1) / (2 * (t : ℝ) * ((t : ℝ) + 1))) * Metric.diam P ^ 2 -
          ((2 * (t : ℝ) ^ 2 + 5 * (t : ℝ) + 1) / (4 * (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2)) *
            (Metric.diam P ^ 2 - minVertexDist P ^ 2) := by
      have c1_nn : 0 ≤ (2 * (t : ℝ) + 1) ^ 2 / (4 * ((t : ℝ) + 1) ^ 2) := by positivity
      have c2_nn : 0 ≤ 1 / ((t : ℝ) + 1) ^ 2 := by positivity
      have hsub := add_le_add (mul_le_mul_of_nonneg_left hbal c1_nn)
        (mul_le_mul_of_nonneg_left (by linarith : ‖mAvg - c‖ ^ 2 ≤
          Metric.diam P ^ 2 - ((2 * (t : ℝ) - 1) / (4 * (t : ℝ))) * minVertexDist P ^ 2) c2_nn)
      have halg : ((2 * (t : ℝ) + 1) ^ 2 / (4 * ((t : ℝ) + 1) ^ 2)) *
            ((minVertexDist P ^ 2 + ((t : ℝ) - 1) * Metric.diam P ^ 2) / (t : ℝ) ^ 2) +
          (1 / ((t : ℝ) + 1) ^ 2) *
            (Metric.diam P ^ 2 - ((2 * (t : ℝ) - 1) / (4 * (t : ℝ))) * minVertexDist P ^ 2) =
          ((2 * (t : ℝ) + 1) / (2 * (t : ℝ) * ((t : ℝ) + 1))) * Metric.diam P ^ 2 -
            ((2 * (t : ℝ) ^ 2 + 5 * (t : ℝ) + 1) / (4 * (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2)) *
              (Metric.diam P ^ 2 - minVertexDist P ^ 2) := by
        field_simp [hT_pos.ne', hTp1_pos.ne']; ring
      linarith
    have hcoeff_even : ((d + 1 : ℝ) / (2 * (((d + 1) ^ 2 / 4 : ℕ) : ℝ))) =
        (2 * (t : ℝ) + 1) / (2 * (t : ℝ) * ((t : ℝ) + 1)) := by
      have hdiv : (d + 1) ^ 2 / 4 = t * (t + 1) := by
        have : (d + 1) ^ 2 = (t * (t + 1)) * 4 + 1 := by dsimp [t]; nlinarith
        rw [this]; omega
      rw [hdiv]
      have hd1 : (d + 1 : ℝ) = 2 * (t : ℝ) + 1 := by
        dsimp [t]; exact_mod_cast (by omega : d + 1 = 2 * t + 1)
      rw [hd1]; push_cast; ring
    rw [hcoeff_even]
    have hgap_nn : 0 ≤ Metric.diam P ^ 2 - minVertexDist P ^ 2 := by nlinarith
    have hpen_pos : 0 < (2 * (t : ℝ) ^ 2 + 5 * (t : ℝ) + 1) /
        (4 * (t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2) := by positivity
    refine ⟨by nlinarith, fun heq ↦ ?_⟩
    have hgap_zero : Metric.diam P ^ 2 - minVertexDist P ^ 2 = 0 := by nlinarith
    nlinarith
  · -- Case 1: `d = 2 * k + 1` is odd
    let t : ℕ := k + 1
    have ht_pos : 0 < t := by omega
    obtain ⟨L, U_t, p, q, hL_face, hUt_face, hLUt, hdim_L, hdim_Ut, _, hpos,
      hp_mem, hq_mem, _, _, _, hdist0, hdist_bounds, hnorm_sq⟩ :=
      exists_face_nesting_chain hP hdim1 (by omega : 2 * t ≤ Convex.affineDim P + 1)
    obtain ⟨hLne, _⟩ := hpos ht_pos
    have hL_eq_Ut : L = U_t := by
      by_contra hne
      have hlt := faceDim_lt_of_ssubset hP hL_face hUt_face (hLUt.ssubset_of_ne hne)
      rw [hdim_L, hdim_Ut, hdim, hk] at hlt
      dsimp [t] at hlt
      omega
    have hL_ne_P : L ≠ P := fun hEq ↦
      (hq_mem ⟨0, ht_pos⟩).2 (hL_eq_Ut ▸ hEq ▸ extremePoints_subset (hq_mem ⟨0, ht_pos⟩).1)
    obtain ⟨hpAvg_L, hqAvg_U, hbal⟩ := avg_balancing_bound ht_pos hPconv hL_face hdiam_pos.le
      hp_mem hq_mem (hdist0 ht_pos) hdist_bounds hnorm_sq
    let pAvg : E := (t : ℝ)⁻¹ • ∑ r : Fin t, p r
    let qAvg : E := (t : ℝ)⁻¹ • ∑ r : Fin t, q r
    have hPhi_le : facialDistance P ≤ ‖pAvg - qAvg‖ := by
      rw [← dist_eq_norm]
      exact facialDistance_le_dist hL_face hLne hL_ne_P hpAvg_L (hL_eq_Ut ▸ hqAvg_U)
    have hT_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
    have hcoeff_odd : ((d + 1 : ℝ) / (2 * (((d + 1) ^ 2 / 4 : ℕ) : ℝ))) = (t : ℝ)⁻¹ := by
      have hdiv : (d + 1) ^ 2 / 4 = t ^ 2 := by
        have : (d + 1) ^ 2 = (t ^ 2) * 4 := by dsimp [t]; nlinarith
        rw [this, Nat.mul_div_cancel _ (by norm_num : 0 < 4)]
      rw [hdiv]
      have hd1 : (d + 1 : ℝ) = 2 * (t : ℝ) := by
        dsimp [t]; exact_mod_cast (by omega : d + 1 = 2 * t)
      rw [hd1]; push_cast; field_simp [hT_pos.ne']
    rw [hcoeff_odd]
    have hPhi_sq : facialDistance P ^ 2 ≤
        (minVertexDist P ^ 2 + ((t : ℝ) - 1) * Metric.diam P ^ 2) / (t : ℝ) ^ 2 := by
      have hsq : facialDistance P ^ 2 ≤ ‖pAvg - qAvg‖ ^ 2 := by
        refine sq_le_sq.mpr ?_
        rw [abs_of_nonneg (facialDistance_nonneg P), abs_of_nonneg (norm_nonneg _)]
        exact hPhi_le
      exact hsq.trans hbal
    have hrho_sq_le : minVertexDist P ^ 2 ≤ Metric.diam P ^ 2 := by nlinarith
    have hub : (minVertexDist P ^ 2 + ((t : ℝ) - 1) * Metric.diam P ^ 2) / (t : ℝ) ^ 2 ≤
        (t : ℝ)⁻¹ * Metric.diam P ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hT_pos)]
      have : (t : ℝ)⁻¹ * Metric.diam P ^ 2 * (t : ℝ) ^ 2 = (t : ℝ) * Metric.diam P ^ 2 := by
        field_simp [hT_pos.ne']
      linarith
    refine ⟨hPhi_sq.trans hub, fun heq ↦ ?_⟩
    have h1 : (minVertexDist P ^ 2 + ((t : ℝ) - 1) * Metric.diam P ^ 2) / (t : ℝ) ^ 2 =
        (t : ℝ)⁻¹ * Metric.diam P ^ 2 := le_antisymm hub (heq ▸ hPhi_sq)
    rw [div_eq_iff (sq_pos_of_pos hT_pos).ne'] at h1
    have h2 : (t : ℝ)⁻¹ * Metric.diam P ^ 2 * (t : ℝ) ^ 2 = (t : ℝ) * Metric.diam P ^ 2 := by
      field_simp [hT_pos.ne']
    nlinarith

/-- **Theorem 1.1** (, upper bound): for every $d$-dimensional convex polytope
$P$ ($d \ge 2$),
$$\frac{\Phi(P)}{\mathrm{diam}(P)} \le \sqrt{\frac{d+1}{2\lfloor(d+1)^2/4\rfloor}}.$$ -/
theorem facialDistance_div_diam_le {P : Set E} {d : ℕ} (hP : Convex.IsPolytope P)
    (hdim : Convex.affineDim P = d) (hd : 2 ≤ d) :
    facialDistance P / Metric.diam P ≤
      Real.sqrt ((d + 1 : ℝ) / (2 * (((d + 1) ^ 2 / 4 : ℕ) : ℝ))) := by
  have hdiam_pos : 0 < Metric.diam P := by
    have hrho_pos : 0 < minVertexDist P := minVertexDist_pos hP (by omega)
    obtain ⟨u, hu, v, hv, _, huv⟩ := exists_extremePoints_dist_eq_minVertexDist hP (by omega)
    exact lt_of_lt_of_le (huv ▸ hrho_pos)
      (Metric.dist_le_diam_of_mem hP.isCompact.isBounded
        (extremePoints_subset hu) (extremePoints_subset hv))
  have hsq := (facialDistance_sq_bound_and_rigidity hP hdim hd).1
  have hdiv_sq : (facialDistance P / Metric.diam P) ^ 2 ≤
      (d + 1 : ℝ) / (2 * (((d + 1) ^ 2 / 4 : ℕ) : ℝ)) := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos hdiam_pos)]
    exact hsq
  calc facialDistance P / Metric.diam P
      ≤ Real.sqrt ((facialDistance P / Metric.diam P) ^ 2) :=
        (Real.sqrt_sq (div_nonneg (facialDistance_nonneg P) hdiam_pos.le)).ge
    _ ≤ Real.sqrt ((d + 1 : ℝ) / (2 * (((d + 1) ^ 2 / 4 : ℕ) : ℝ))) :=
        Real.sqrt_le_sqrt hdiv_sq

/-- **Theorem 1.1** (, equality characterization): equality holds in
$\Phi(P) / \mathrm{diam}(P) \le \sqrt{(d+1)/(2\lfloor(d+1)^2/4\rfloor)}$ if and only if $P$ is
a regular $d$-simplex. -/
theorem facialDistance_div_diam_eq_iff {P : Set E} {d : ℕ} (hP : Convex.IsPolytope P)
    (hdim : Convex.affineDim P = d) (hd : 2 ≤ d) :
    facialDistance P / Metric.diam P =
      Real.sqrt ((d + 1 : ℝ) / (2 * (((d + 1) ^ 2 / 4 : ℕ) : ℝ))) ↔ IsRegularKSimplex d P := by
  refine ⟨fun heq ↦ ?_, fun hS ↦ facialDistance_div_diam_of_isRegularKSimplex hS (by omega)⟩
  have hdiam_pos : 0 < Metric.diam P := by
    have hrho_pos : 0 < minVertexDist P := minVertexDist_pos hP (by omega)
    obtain ⟨u, hu, v, hv, _, huv⟩ := exists_extremePoints_dist_eq_minVertexDist hP (by omega)
    exact lt_of_lt_of_le (huv ▸ hrho_pos)
      (Metric.dist_le_diam_of_mem hP.isCompact.isBounded
        (extremePoints_subset hu) (extremePoints_subset hv))
  have hnonneg : 0 ≤ (d + 1 : ℝ) / (2 * (((d + 1) ^ 2 / 4 : ℕ) : ℝ)) := by positivity
  have hsq : facialDistance P ^ 2 =
      ((d + 1 : ℝ) / (2 * (((d + 1) ^ 2 / 4 : ℕ) : ℝ))) * Metric.diam P ^ 2 := by
    have h1 := congrArg (· ^ 2) heq
    rw [div_pow, Real.sq_sqrt hnonneg, div_eq_iff (sq_pos_of_pos hdiam_pos).ne'] at h1
    exact h1
  exact isRegularKSimplex_of_minVertexDist_eq_diam hP hdim (by omega)
    ((facialDistance_sq_bound_and_rigidity hP hdim hd).2 hsq)

/-! ### Local facial distance bound on $i$-dimensional faces (Corollary 2.2) -/

/-- **Corollary 2.2** (, Section 2): for any $i$-dimensional face $F$ of a
polytope $P$ with $i \ge 1$,
$$\frac{\Phi(F, P)}{\mathrm{diam}(F)} \le \sqrt{\frac{i+1}{2\lfloor(i+1)^2/4\rfloor}}.$$ -/
theorem localFacialDistance_div_diam_le {P F : Set E} {i : ℕ} (hP : Convex.IsPolytope P)
    (hF : Convex.IsKFace P i F) (hi : 1 ≤ i) :
    localFacialDistance F P / Metric.diam F ≤
      Real.sqrt ((i + 1 : ℝ) / (2 * (((i + 1) ^ 2 / 4 : ℕ) : ℝ))) := by
  rw [Convex.isKFace_iff] at hF
  obtain ⟨hF_face, _, hFdim⟩ := hF
  have hFpoly : Convex.IsPolytope F := hP.of_isFace hF_face
  rcases eq_or_lt_of_le hi with rfl | hi2
  · obtain ⟨L, U₁, p, q, hL_in_F, _, hLUt, _, _, _, _, hp_mem, hq_mem, _, _, hpq_ne, _, _⟩ :=
      exists_face_nesting_chain hFpoly (by omega) (by omega : 2 * 1 ≤ Convex.affineDim F + 1)
    let r₀ : Fin 1 := ⟨0, Nat.zero_lt_one⟩
    have hL_in_P : Convex.IsFace P L := hF_face.trans hP hL_in_F
    have hLne : L.Nonempty := ⟨p r₀, (hp_mem r₀).2⟩
    have hq_not_L : q r₀ ∉ L := fun hmem ↦ (hq_mem r₀).2 (hLUt hmem)
    have hL_ne_P : L ≠ P := fun hEq ↦
      hq_not_L (hEq ▸ hF_face.subset (extremePoints_subset (hq_mem r₀).1))
    have hq_in_diff : q r₀ ∈ convexHull ℝ (P.extremePoints ℝ \ L) := by
      refine subset_convexHull ℝ _ ⟨?_, hq_not_L⟩
      have hsub := hF_face.extremePoints_eq
      exact (hsub ▸ (hq_mem r₀).1).1
    have hloc_le : localFacialDistance F P ≤ dist (p r₀) (q r₀) :=
      (localFacialDistance_le hL_in_P hLne hL_ne_P hL_in_F.subset).trans
        (setDist_le_dist (hp_mem r₀).2 hq_in_diff)
    have hdist_le_diam : dist (p r₀) (q r₀) ≤ Metric.diam F :=
      Metric.dist_le_diam_of_mem hFpoly.isCompact.isBounded
        (extremePoints_subset (hp_mem r₀).1) (extremePoints_subset (hq_mem r₀).1)
    have hdiam_pos : 0 < Metric.diam F :=
      lt_of_lt_of_le (dist_pos.mpr (hpq_ne r₀ r₀)) hdist_le_diam
    have hdiv_le_one : localFacialDistance F P / Metric.diam F ≤ 1 := by
      rw [div_le_one hdiam_pos]
      exact hloc_le.trans hdist_le_diam
    have hsqrt_one :
        Real.sqrt (((1 : ℕ) + 1 : ℝ) / (2 * ((((1 : ℕ) + 1) ^ 2 / 4 : ℕ) : ℝ))) = 1 := by
      norm_num
    rw [hsqrt_one]
    exact hdiv_le_one
  · have h1 : localFacialDistance F P ≤ facialDistance F :=
      localFacialDistance_le_facialDistance hP hF_face (by omega)
    have h2 : facialDistance F / Metric.diam F ≤
        Real.sqrt ((i + 1 : ℝ) / (2 * (((i + 1) ^ 2 / 4 : ℕ) : ℝ))) :=
      facialDistance_div_diam_le hFpoly hFdim (by omega)
    exact (div_le_div_of_nonneg_right h1 Metric.diam_nonneg).trans h2

end Papers.arxiv_2609_32440
