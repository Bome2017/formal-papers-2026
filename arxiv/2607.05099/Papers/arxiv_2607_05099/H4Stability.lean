module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Jun Ge and Zixiang Xu,
   "The sharp asymptotic density of zero-sum-free spherical sets", arXiv:2607.05099 (v2),
   https://arxiv.org/abs/2607.05099v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Papers.arxiv_2607_05099.AsymptoticBound
public import Papers.arxiv_2607_05099.H4Subsystems
public import Papers.arxiv_2607_05099.Monotonicity

/-!
# $H_4$ Stability Bound $|S| \le 71$ and Improved Spherical Density in Dimensions $4$ and $5$

Formalizes the finite stability analysis on the $120$-point normalized $H_4$ root system
$\Phi \subseteq \mathbb{S}^3$ and the resulting improved spherical
density bound $\sigma_{d-1}(A) \le 71 / 120$ for $d \in \{4, 5\}$ from
Hong-Jun Ge and Zixiang Xu, *The sharp asymptotic density of zero-sum-free spherical sets*
(`arXiv:2607.05099v2`):

1. **Directed-Mantel $A_4$-subsystem bound and $|S| \le 72$ (`\eqref{eq:H4-C-bound}`)**:
   for any zero-sum-free $S \subseteq \Phi$, every $A_4$-subsystem $C \in \mathcal{C}$ contains at
   most $\lfloor 5^2 / 2 \rfloor = 12$ points of $S$, and double-counting over the $60$ subsystems
   yields $10 |S| \le 720$, hence $|S| \le 72$.
2. **Spectral elimination of $|S| = 72$ (`\eqref{eq:H4-A-polynomial-z}`,
   `\eqref{eq:H4-neighbor-weight}`)**:
   if $|S| = 72$, then every $A_4$-subsystem meets $S$ in $12$ roots, so $B^\top z = 0$ for
   $z = w - \frac{6}{5}\mathbf{1}$; multiplying by $B$ gives
   $A_\Gamma(-A_\Gamma^2 + 25 A_\Gamma + 80 I)z = 0$, and diagonalizing the real symmetric matrix
   $A_\Gamma$ over its orthonormal eigenbasis (`Matrix.IsHermitian.eigenvectorBasis`) with spectrum
   in $\{20, 5, 0, -4\}$ yields $A_\Gamma z = 0$, hence $\sum_{M \sim L} w(M) = 24$ for every line
   $L \in \mathcal{L}$.
3. **Edge-counting vs $A_2$-completion contradiction**:
   splitting $\mathcal{L}$ into weight-$2$, weight-$1$, and weight-$0$ sets $D, O, Z$ gives
   $d_D(L) - d_Z(L) = 4$, $|D| = b + 12$ ($b = |Z|$), and $2 e_D = 2 e_Z + 8 b + 48$, while unique
   $A_2$-completion maps every $D$-edge into $Z$ with at most $d_D(T) / 2$ edges completed by each
   $T \in Z$, yielding $2 e_D \le e_{DZ} = 2 e_Z + 4 b$, contradiction; hence $|S| \le 71$.
4. **Improved spherical bounds for $d \in \{4, 5\}$**:
   finite averaging over $\Phi$ yields $m_4 \le 71 / 120$, dimensional monotonicity propagates the
   estimate to $m_5 \le 71 / 120$, and an explicit open-hemisphere witness on $\mathbb{S}^3$
   establishes joint intended-domain non-vacuity.

## Main declarations

* `Papers.arxiv_2607_05099.lineWeight`,
  `Papers.arxiv_2607_05099.sum_lineWeight_eq_ncard`,
  `Papers.arxiv_2607_05099.sum_lineWeight_a4Subsystem_le_twelve`,
  `Papers.arxiv_2607_05099.ncard_le_72_of_subset_h4Roots_of_isZeroSumFreeSphere`:
  line weights $w(L) \in \{0, 1, 2\}$, the $A_4$-subsystem bound $\sum_{L \in C} w(L) \le 12$, and
  the double-counting bound $|S| \le 72$.
* `Papers.arxiv_2607_05099.h4Graph_eigenvalue_mem`,
  `Papers.arxiv_2607_05099.h4Graph_adjMatrix_mulVec_eq_zero_of_cubic_eq_zero`,
  `Papers.arxiv_2607_05099.ncard_le_71_of_subset_h4Roots_of_isZeroSumFreeSphere`:
  spectral elimination of $-t^2 + 25t + 80$ on $\{20, 5, 0, -4\}$ and the stability theorem
  $|S| \le 71$.
* `Papers.arxiv_2607_05099.uniformSphereMeasure_real_finFour_le_71_div_120`,
  `Papers.arxiv_2607_05099.maxZeroSumFreeSphereDensity_four_le_71_div_120`,
  `Papers.arxiv_2607_05099.maxZeroSumFreeSphereDensity_five_le_71_div_120`,
  `Papers.arxiv_2607_05099.uniformSphereMeasure_real_le_71_div_120`,
  `Papers.arxiv_2607_05099.uniformSphereMeasure_le_71_div_120`,
  `Papers.arxiv_2607_05099.openHemisphere_finFour_zeroSumFree_witness`:
  $\sigma_{d-1}(A) \le 71 / 120$ and $m_d \le 71 / 120$ for $d \in \{4, 5\}$, plus joint
  non-vacuity on $\mathbb{S}^3$.

## Source correspondence

* `v2v2.tex` (`arXiv:2607.05099v2`):
  - Section 1 and Section 3 (`\label{lem:H4-independent}`,
    `\eqref{eq:H4-C-bound}`, `\eqref{eq:H4-equality-all-C}`, `\eqref{eq:H4-A-polynomial-z}`,
    `\eqref{eq:H4-neighbor-weight}`):
    `lineWeight`, `sum_lineWeight_a4Subsystem_le_twelve`,
    `ncard_le_72_of_subset_h4Roots_of_isZeroSumFreeSphere`,
    `h4Graph_adjMatrix_mulVec_eq_zero_of_cubic_eq_zero`,
    `ncard_le_71_of_subset_h4Roots_of_isZeroSumFreeSphere`,
    `uniformSphereMeasure_real_le_71_div_120`,
    `maxZeroSumFreeSphereDensity_four_le_71_div_120`,
    `maxZeroSumFreeSphereDensity_five_le_71_div_120`,
    `openHemisphere_finFour_zeroSumFree_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_05099

open Finset Matrix MeasureTheory Metric Set SimpleGraph
open scoped ENNReal InnerProductSpace

/-! ### 1. Line Weights, $A_4$-Subsystem Mantel Bound, and $|S| \le 72$ -/

section LineWeightsAnd72

/-- Weight $w(L_i) = |S \cap L_i|$ of line `i : Fin 60` with respect to a spherical subset `S`. -/
noncomputable def lineWeight (S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (i : Fin 60) : ℕ :=
  (S ∩ h4Line i).ncard

/-- Definitional unfolding of `lineWeight`. -/
theorem lineWeight_apply (S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (i : Fin 60) :
    lineWeight S i = (S ∩ h4Line i).ncard := by
  rfl

private lemma finite_h4Line (i : Fin 60) : (h4Line i).Finite := by
  rw [h4Line_def]
  exact (Set.finite_singleton (-lineVec i)).insert (lineVec i)

/-- Every line weight `lineWeight S i` is at most `2`. -/
theorem lineWeight_le_two (S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (i : Fin 60) :
    lineWeight S i ≤ 2 := by
  rw [lineWeight_apply]
  calc (S ∩ h4Line i).ncard ≤ (h4Line i).ncard :=
        Set.ncard_le_ncard Set.inter_subset_right (finite_h4Line i)
    _ = 2 := ncard_h4Line i

/-- `lineWeight S i = 2` if and only if both `lineVec i` and `-lineVec i` belong to `S`. -/
theorem lineWeight_eq_two_iff {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {i : Fin 60} :
    lineWeight S i = 2 ↔ lineVec i ∈ S ∧ -lineVec i ∈ S := by
  have hfin : (h4Line i).Finite := finite_h4Line i
  constructor
  · intro h2
    rw [lineWeight_apply] at h2
    have heq : S ∩ h4Line i = h4Line i :=
      Set.eq_of_subset_of_ncard_le Set.inter_subset_right (by rw [h2, ncard_h4Line]) hfin
    have hsub : h4Line i ⊆ S := fun x hx ↦ (heq ▸ hx).1
    exact ⟨hsub (by simp [h4Line_def]), hsub (by simp [h4Line_def])⟩
  · rintro ⟨hp, hn⟩
    have heq : S ∩ h4Line i = h4Line i :=
      Set.Subset.antisymm Set.inter_subset_right fun x hx ↦ by
        rcases mem_h4Line_iff.mp hx with rfl | rfl
        · exact ⟨hp, hx⟩
        · exact ⟨hn, hx⟩
    rw [lineWeight_apply, heq, ncard_h4Line]

/-- `lineWeight S i = 0` if and only if neither root of `h4Line i` belongs to `S`. -/
theorem lineWeight_eq_zero_iff {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {i : Fin 60} :
    lineWeight S i = 0 ↔ ∀ x ∈ h4Line i, x ∉ S := by
  have hfin : (S ∩ h4Line i).Finite := (finite_h4Line i).subset Set.inter_subset_right
  rw [lineWeight_apply, Set.ncard_eq_zero hfin, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h x hx hxS ↦ h x ⟨hxS, hx⟩, fun h x ⟨hxS, hx⟩ ↦ h x hx hxS⟩

/-- For any `C : Finset (Fin 60)`, the sum of `lineWeight S i` over `i ∈ C` equals the cardinality
of `S ∩ rootsOfLines C`. -/
theorem sum_lineWeight_finset (S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (C : Finset (Fin 60)) :
    ∑ i ∈ C, lineWeight S i = (S ∩ rootsOfLines (C : Set (Fin 60))).ncard := by
  classical
  induction C using Finset.induction with
  | empty => simp [rootsOfLines_def]
  | @insert a s ha ih =>
    have heq :
        S ∩ rootsOfLines ((insert a s : Finset (Fin 60)) : Set (Fin 60)) =
          (S ∩ h4Line a) ∪ (S ∩ rootsOfLines (s : Set (Fin 60))) := by
      ext x
      simp only [Finset.coe_insert, rootsOfLines_def, mem_inter_iff, mem_union, mem_iUnion]
      constructor
      · rintro ⟨hxS, i, rfl | his, hxi⟩
        · exact Or.inl ⟨hxS, hxi⟩
        · exact Or.inr ⟨hxS, i, his, hxi⟩
      · rintro (⟨hxS, hxa⟩ | ⟨hxS, i, his, hxi⟩)
        · exact ⟨hxS, a, Or.inl rfl, hxa⟩
        · exact ⟨hxS, i, Or.inr his, hxi⟩
    have hdisj : Disjoint (S ∩ h4Line a) (S ∩ rootsOfLines (s : Set (Fin 60))) := by
      rw [Set.disjoint_left]
      intro x ⟨_, hxa⟩ ⟨_, hxs⟩
      rw [rootsOfLines_def] at hxs
      obtain ⟨b, hbs, hxb⟩ := mem_iUnion₂.mp hxs
      have hab : a ≠ b := fun h ↦ ha (h ▸ hbs)
      exact Set.disjoint_left.mp (disjoint_h4Line hab) hxa hxb
    have hfa : (S ∩ h4Line a).Finite := (finite_h4Line a).subset Set.inter_subset_right
    have hfs : (S ∩ rootsOfLines (s : Set (Fin 60))).Finite :=
      (finite_rootsOfLines _).subset Set.inter_subset_right
    rw [Finset.sum_insert ha, ih, heq, Set.ncard_union_eq hdisj hfa hfs, lineWeight_apply]

/-- For `S ⊆ h4Roots`, the sum of `lineWeight S i` over all `60` lines equals `S.ncard`. -/
theorem sum_lineWeight_eq_ncard {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hS : S ⊆ h4Roots) :
    ∑ i : Fin 60, lineWeight S i = S.ncard := by
  rw [sum_lineWeight_finset]
  have huniv : rootsOfLines ((Finset.univ : Finset (Fin 60)) : Set (Fin 60)) = h4Roots := by
    rw [h4Roots_eq_biUnion_h4Line, rootsOfLines_def]
    simp
  rw [huniv, Set.inter_eq_self_of_subset_left hS]

private lemma isometryEquiv_preserve_inner_root5 {C : Set (Fin 60)}
    (φ : ↥(rootsOfLines C) ≃ᵢ ↥(rootConfigA 5)) (x y : ↥(rootsOfLines C)) :
    ⟪(φ x : EuclideanSpace ℝ (Fin 5)), (φ y : EuclideanSpace ℝ (Fin 5))⟫_ℝ =
      ⟪(x.1 : EuclideanSpace ℝ (Fin 4)), (y.1 : EuclideanSpace ℝ (Fin 4))⟫_ℝ := by
  have hx1 : ‖(x.1 : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.mp x.1.2
  have hy1 : ‖(y.1 : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.mp y.1.2
  obtain ⟨ax, bx, haxbx, hvecx⟩ := mem_rootConfigA.mp (φ x).2
  obtain ⟨ay, by_, hayby, hvecy⟩ := mem_rootConfigA.mp (φ y).2
  have hpx1 : ‖(φ x : EuclideanSpace ℝ (Fin 5))‖ = 1 := by rw [← hvecx, norm_rootVecA haxbx]
  have hpy1 : ‖(φ y : EuclideanSpace ℝ (Fin 5))‖ = 1 := by rw [← hvecy, norm_rootVecA hayby]
  have hd_coe :
      dist (φ x : EuclideanSpace ℝ (Fin 5)) (φ y : EuclideanSpace ℝ (Fin 5)) =
        dist (x.1 : EuclideanSpace ℝ (Fin 4)) (y.1 : EuclideanSpace ℝ (Fin 4)) := by
    simpa [Subtype.dist_eq] using φ.dist_eq x y
  have hdist_x :
      dist (x.1 : EuclideanSpace ℝ (Fin 4)) (y.1 : EuclideanSpace ℝ (Fin 4)) ^ 2 =
        2 - 2 * ⟪(x.1 : EuclideanSpace ℝ (Fin 4)), (y.1 : EuclideanSpace ℝ (Fin 4))⟫_ℝ := by
    rw [dist_eq_norm, norm_sub_sq_real, hx1, hy1]
    ring
  have hdist_p :
      dist (φ x : EuclideanSpace ℝ (Fin 5)) (φ y : EuclideanSpace ℝ (Fin 5)) ^ 2 =
        2 - 2 * ⟪(φ x : EuclideanSpace ℝ (Fin 5)), (φ y : EuclideanSpace ℝ (Fin 5))⟫_ℝ := by
    rw [dist_eq_norm, norm_sub_sq_real, hpx1, hpy1]
    ring
  rw [hd_coe] at hdist_p
  linarith

/-- **$A_4$-subsystem Directed-Mantel bound (`\eqref{eq:H4-C-bound}`)**: for any zero-sum-free
spherical set `S` and any $A_4$-subsystem `C`, the total line weight on `C` is at most
`5 ^ 2 / 2 = 12`. -/
theorem sum_lineWeight_a4Subsystem_le_twelve {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hS_zsf : IsZeroSumFreeSphere S) {C : Finset (Fin 60)}
    (hC : IsA4Subsystem (C : Set (Fin 60))) :
    ∑ i ∈ C, lineWeight S i ≤ 12 := by
  classical
  obtain ⟨-, ⟨φ⟩⟩ := isA4Subsystem_iff.mp hC
  rw [sum_lineWeight_finset]
  let P : Fin 5 → Fin 5 → Prop := fun i j ↦
    ∀ hij : i ≠ j, (φ.symm ⟨rootVecA i j, mem_rootConfigA.mpr ⟨i, j, hij, rfl⟩⟩).1 ∈ S
  let D : Digraph (Fin 5) := arcDigraph P
  have hloop : D.IsLoopless := isLoopless_arcDigraph P
  have htri : D.IsDirectedTriangleFree := by
    rw [hloop.isDirectedTriangleFree_iff]
    rintro a b c ⟨hab_d, hbc_d, hca_d⟩
    obtain ⟨hab, habS⟩ := (arcDigraph_adj P a b).mp hab_d
    obtain ⟨hbc, hbcS⟩ := (arcDigraph_adj P b c).mp hbc_d
    obtain ⟨hca, hcaS⟩ := (arcDigraph_adj P c a).mp hca_d
    let rab : ↥(rootConfigA 5) := ⟨rootVecA a b, mem_rootConfigA.mpr ⟨a, b, hab, rfl⟩⟩
    let rbc : ↥(rootConfigA 5) := ⟨rootVecA b c, mem_rootConfigA.mpr ⟨b, c, hbc, rfl⟩⟩
    let rca : ↥(rootConfigA 5) := ⟨rootVecA c a, mem_rootConfigA.mpr ⟨c, a, hca, rfl⟩⟩
    let x := φ.symm rab
    let y := φ.symm rbc
    let z := φ.symm rca
    have hxS : x.1 ∈ S := habS hab
    have hyS : y.1 ∈ S := hbcS hbc
    have hzS : z.1 ∈ S := hcaS hca
    have hrsum :
        (rab.1 : EuclideanSpace ℝ (Fin 5)) + rbc.1 + rca.1 = 0 := rootVecA_add_cyclic a b c
    have hisph_rab : rab.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 :=
      mem_sphere_zero_iff_norm.mpr (norm_rootVecA hab)
    have hisph_rbc : rbc.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 :=
      mem_sphere_zero_iff_norm.mpr (norm_rootVecA hbc)
    have hisph_rca : rca.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 :=
      mem_sphere_zero_iff_norm.mpr (norm_rootVecA hca)
    obtain ⟨hi1, hi2, hi3⟩ :=
      (add_eq_zero_iff_inner_eq_neg_one_half
        (x := ⟨rab.1, hisph_rab⟩) (y := ⟨rbc.1, hisph_rbc⟩) (z := ⟨rca.1, hisph_rca⟩)).mp hrsum
    have hxy : ⟪(x.1 : EuclideanSpace ℝ (Fin 4)), (y.1 : EuclideanSpace ℝ (Fin 4))⟫_ℝ = -1 / 2 := by
      rw [← isometryEquiv_preserve_inner_root5 φ x y, φ.apply_symm_apply, φ.apply_symm_apply]
      exact hi1
    have hyz : ⟪(y.1 : EuclideanSpace ℝ (Fin 4)), (z.1 : EuclideanSpace ℝ (Fin 4))⟫_ℝ = -1 / 2 := by
      rw [← isometryEquiv_preserve_inner_root5 φ y z, φ.apply_symm_apply, φ.apply_symm_apply]
      exact hi2
    have hzx : ⟪(z.1 : EuclideanSpace ℝ (Fin 4)), (x.1 : EuclideanSpace ℝ (Fin 4))⟫_ℝ = -1 / 2 := by
      rw [← isometryEquiv_preserve_inner_root5 φ z x, φ.apply_symm_apply, φ.apply_symm_apply]
      exact hi3
    exact isZeroSumFreeSphere_iff.mp hS_zsf hxS hyS hzS
      (add_eq_zero_iff_inner_eq_neg_one_half.mpr ⟨hxy, hyz, hzx⟩)
  have hmantel : D.arcCount ≤ 12 := by
    have hm := arcCount_fin_le_sq_div_two_of_isDirectedTriangleFree hloop htri
    omega
  have harc : (S ∩ rootsOfLines (C : Set (Fin 60))).ncard = D.arcCount := by
    rw [Digraph.arcCount_eq_ncard]
    let f : {p : Fin 5 × Fin 5 // p ∈ D.arcSet} →
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 //
          x ∈ S ∩ rootsOfLines (C : Set (Fin 60))} := fun p ↦
      let hp := (arcDigraph_adj P p.1.1 p.1.2).mp (Digraph.mem_arcSet_iff.mp p.2)
      ⟨(φ.symm ⟨rootVecA p.1.1 p.1.2, mem_rootConfigA.mpr ⟨p.1.1, p.1.2, hp.1, rfl⟩⟩).1,
        ⟨hp.2 hp.1, (φ.symm _).2⟩⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨a₁, b₁⟩, hp₁⟩ ⟨⟨a₂, b₂⟩, hp₂⟩ heq
        have h₁ := ((arcDigraph_adj P a₁ b₁).mp (Digraph.mem_arcSet_iff.mp hp₁)).1
        have h₂ := ((arcDigraph_adj P a₂ b₂).mp (Digraph.mem_arcSet_iff.mp hp₂)).1
        have hv :
            (φ.symm ⟨rootVecA a₁ b₁, mem_rootConfigA.mpr ⟨a₁, b₁, h₁, rfl⟩⟩).1 =
              (φ.symm ⟨rootVecA a₂ b₂, mem_rootConfigA.mpr ⟨a₂, b₂, h₂, rfl⟩⟩).1 :=
          congrArg
            (fun u : {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 //
              x ∈ S ∩ rootsOfLines (C : Set (Fin 60))} ↦ u.1) heq
        have hsub :
            φ.symm ⟨rootVecA a₁ b₁, mem_rootConfigA.mpr ⟨a₁, b₁, h₁, rfl⟩⟩ =
              φ.symm ⟨rootVecA a₂ b₂, mem_rootConfigA.mpr ⟨a₂, b₂, h₂, rfl⟩⟩ :=
          Subtype.ext hv
        have hr := congrArg Subtype.val (φ.symm.injective hsub)
        obtain ⟨rfl, rfl⟩ := (rootVecA_eq_rootVecA_iff h₁ h₂).mp hr
        rfl
      · rintro ⟨x, hxS, hxC⟩
        let rx := φ ⟨x, hxC⟩
        obtain ⟨a, b, hab, hrab⟩ := mem_rootConfigA.mp rx.2
        have hr_eq : (⟨rootVecA a b, mem_rootConfigA.mpr ⟨a, b, hab, rfl⟩⟩ : ↥(rootConfigA 5)) =
            rx := Subtype.ext hrab
        have hsymm_eq :
            φ.symm ⟨rootVecA a b, mem_rootConfigA.mpr ⟨a, b, hab, rfl⟩⟩ = ⟨x, hxC⟩ := by
          rw [hr_eq, φ.symm_apply_apply]
        have hp_mem : (a, b) ∈ D.arcSet := by
          rw [Digraph.mem_arcSet_iff, arcDigraph_adj]
          refine ⟨hab, fun _ ↦ ?_⟩
          rw [hsymm_eq]
          exact hxS
        refine ⟨⟨(a, b), hp_mem⟩, Subtype.ext ?_⟩
        change (φ.symm ⟨rootVecA a b, mem_rootConfigA.mpr ⟨a, b, hab, rfl⟩⟩).1 = x
        rw [hsymm_eq]
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr (Equiv.ofBijective f hf_bij)).symm
  rwa [harc]

private lemma sum_a4Subsystems_sum_lineWeight
    (S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∑ C ∈ a4SubsystemsFinset, ∑ i ∈ C, lineWeight S i =
      10 * ∑ i : Fin 60, lineWeight S i := by
  calc ∑ C ∈ a4SubsystemsFinset, ∑ i ∈ C, lineWeight S i
      = ∑ C ∈ a4SubsystemsFinset,
          ∑ i : Fin 60, if i ∈ C then lineWeight S i else 0 := by
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = ∑ i : Fin 60,
          ∑ C ∈ a4SubsystemsFinset, if i ∈ C then lineWeight S i else 0 :=
        Finset.sum_comm
    _ = ∑ i : Fin 60, 10 * lineWeight S i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, card_a4Subsystems_mem_eq_ten]
    _ = 10 * ∑ i : Fin 60, lineWeight S i := (Finset.mul_sum _ _ _).symm

/-- Preliminary incidence bound: every zero-sum-free subset `S ⊆ h4Roots` has cardinality at most
`72`. -/
theorem ncard_le_72_of_subset_h4Roots_of_isZeroSumFreeSphere
    {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hS_sub : S ⊆ h4Roots) (hS_zsf : IsZeroSumFreeSphere S) :
    S.ncard ≤ 72 := by
  have h10 : 10 * S.ncard ≤ 720 := by
    rw [← sum_lineWeight_eq_ncard hS_sub, ← sum_a4Subsystems_sum_lineWeight S]
    calc ∑ C ∈ a4SubsystemsFinset, ∑ i ∈ C, lineWeight S i
        ≤ ∑ _C ∈ a4SubsystemsFinset, 12 :=
          Finset.sum_le_sum fun C hC ↦
            sum_lineWeight_a4Subsystem_le_twelve hS_zsf (mem_a4SubsystemsFinset.mp hC)
      _ = 720 := by rw [Finset.sum_const, a4SubsystemsFinset_card, smul_eq_mul]
  omega

end LineWeightsAnd72

/-! ### 2. Spectral Elimination of $|S| = 72$ and Stability Bound $|S| \le 71$ -/

section SpectralAndStability

/-- Every eigenvalue of the real symmetric matrix `h4Graph.adjMatrix ℝ` belongs to
`{0, 5, -4, 20}`. -/
theorem h4Graph_eigenvalue_mem (k : Fin 60) :
    let hH := h4Graph.isHermitian_adjMatrix ℝ
    hH.eigenvalues k = 0 ∨ hH.eigenvalues k = 5 ∨
      hH.eigenvalues k = -4 ∨ hH.eigenvalues k = 20 := by
  intro hH
  set A : Matrix (Fin 60) (Fin 60) ℝ := h4Graph.adjMatrix ℝ
  set μ : ℝ := hH.eigenvalues k
  set u : Fin 60 → ℝ := ⇑(hH.eigenvectorBasis k)
  have hu_eig : A *ᵥ u = μ • u := hH.mulVec_eigenvectorBasis k
  have hm_smul (c : ℝ) : (A - c • (1 : Matrix (Fin 60) (Fin 60) ℝ)) *ᵥ u = (μ - c) • u := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, hu_eig, sub_smul]
  have hp_smul (c : ℝ) : (A + c • (1 : Matrix (Fin 60) (Fin 60) ℝ)) *ᵥ u = (μ + c) • u := by
    rw [add_mulVec, smul_mulVec, one_mulVec, hu_eig, add_smul]
  have hpoly :
      (A * (A - (5 : ℝ) • 1) * (A + (4 : ℝ) • 1) * (A - (20 : ℝ) • 1)) *ᵥ u =
        (μ * (μ - 5) * (μ + 4) * (μ - 20)) • u := by
    calc (A * (A - (5 : ℝ) • 1) * (A + (4 : ℝ) • 1) * (A - (20 : ℝ) • 1)) *ᵥ u
        = (A * (A - (5 : ℝ) • 1) * (A + (4 : ℝ) • 1)) *ᵥ ((A - (20 : ℝ) • 1) *ᵥ u) :=
          (mulVec_mulVec _ _ _).symm
      _ = (μ - 20) • ((A * (A - (5 : ℝ) • 1)) *ᵥ ((A + (4 : ℝ) • 1) *ᵥ u)) := by
          rw [hm_smul 20, mulVec_smul, ← mulVec_mulVec]
      _ = (μ - 20) • ((μ + 4) • (A *ᵥ ((A - (5 : ℝ) • 1) *ᵥ u))) := by
          rw [hp_smul 4, mulVec_smul, ← mulVec_mulVec]
      _ = (μ - 20) • ((μ + 4) • ((μ - 5) • (μ • u))) := by
          rw [hm_smul 5, mulVec_smul, hu_eig]
      _ = (μ * (μ - 5) * (μ + 4) * (μ - 20)) • u := by
          rw [smul_smul, smul_smul, smul_smul]
          congr 1
          ring
  have hzero_mat : A * (A - (5 : ℝ) • 1) * (A + (4 : ℝ) • 1) * (A - (20 : ℝ) • 1) = 0 :=
    h4Graph_adjMatrix_minpoly
  rw [hzero_mat, zero_mulVec] at hpoly
  have hu_ne : (hH.eigenvectorBasis k : EuclideanSpace ℝ (Fin 60)) ≠ 0 := by
    intro h0
    have hnorm := hH.eigenvectorBasis.orthonormal.1 k
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  have hu_fun_ne : u ≠ 0 := fun h0 ↦ hu_ne (PiLp.ext fun i ↦ congrFun h0 i)
  have hscal : μ * (μ - 5) * (μ + 4) * (μ - 20) = 0 :=
    (smul_eq_zero.mp hpoly.symm).resolve_right hu_fun_ne
  rcases mul_eq_zero.mp hscal with h123 | h4
  · rcases mul_eq_zero.mp h123 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.mp h4)))

/-- **Spectral elimination step (`\eqref{eq:H4-A-polynomial-z}`)**: if `z : Fin 60 → ℝ` satisfies
`(-A^3 + 25•A^2 + 80•A) *ᵥ z = 0` for `A = h4Graph.adjMatrix ℝ`, then `A *ᵥ z = 0`. -/
theorem h4Graph_adjMatrix_mulVec_eq_zero_of_cubic_eq_zero {z : Fin 60 → ℝ}
    (hz : (-(h4Graph.adjMatrix ℝ) ^ 3 + (25 : ℝ) • (h4Graph.adjMatrix ℝ) ^ 2 +
      (80 : ℝ) • h4Graph.adjMatrix ℝ) *ᵥ z = 0) :
    (h4Graph.adjMatrix ℝ) *ᵥ z = 0 := by
  let hH := h4Graph.isHermitian_adjMatrix ℝ
  set A : Matrix (Fin 60) (Fin 60) ℝ := h4Graph.adjMatrix ℝ
  set b := hH.eigenvectorBasis
  let zE : EuclideanSpace ℝ (Fin 60) := WithLp.toLp 2 z
  have hz_sum : z = ∑ k : Fin 60, (b.repr zE k) • ⇑(b k) := by
    have hrepr := (b.sum_repr zE).symm
    ext i
    simpa [zE] using congrArg (fun v : EuclideanSpace ℝ (Fin 60) ↦ v i) hrepr
  let M : Matrix (Fin 60) (Fin 60) ℝ := -A ^ 3 + (25 : ℝ) • A ^ 2 + (80 : ℝ) • A
  have hM_eig (k : Fin 60) :
      M *ᵥ ⇑(b k) =
        (hH.eigenvalues k * (-(hH.eigenvalues k) ^ 2 + 25 * hH.eigenvalues k + 80)) •
          ⇑(b k) := by
    set μ := hH.eigenvalues k
    have h1 : A *ᵥ ⇑(b k) = μ • ⇑(b k) := hH.mulVec_eigenvectorBasis k
    have h2 : (A ^ 2) *ᵥ ⇑(b k) = (μ ^ 2) • ⇑(b k) := by
      rw [sq, ← mulVec_mulVec, h1, mulVec_smul, h1, smul_smul, ← sq]
    have h3 : (A ^ 3) *ᵥ ⇑(b k) = (μ ^ 3) • ⇑(b k) := by
      rw [pow_succ', ← mulVec_mulVec, h2, mulVec_smul, h1, smul_smul, ← pow_succ]
    simp only [M, add_mulVec, neg_mulVec, smul_mulVec, h1, h2, h3, smul_smul]
    ext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hMz :
      ∑ k : Fin 60,
          (b.repr zE k *
            (hH.eigenvalues k * (-(hH.eigenvalues k) ^ 2 + 25 * hH.eigenvalues k + 80))) •
            b k = 0 := by
    have h0 : M *ᵥ z = 0 := hz
    rw [hz_sum, mulVec_sum] at h0
    ext i
    have h0i : (∑ x : Fin 60, M *ᵥ (b.repr zE x • ⇑(b x))) i = 0 := congrFun h0 i
    simp only [Finset.sum_apply, mulVec_smul, hM_eig, Pi.smul_apply, smul_eq_mul, mul_assoc] at h0i
    simpa [PiLp.smul_apply, smul_eq_mul, mul_assoc] using h0i
  have hcoeff_zero (k : Fin 60) : b.repr zE k * hH.eigenvalues k = 0 := by
    have hinner := congrArg (fun v : EuclideanSpace ℝ (Fin 60) ↦ ⟪b k, v⟫_ℝ) hMz
    simp only [inner_zero_right, inner_sum, inner_smul_right] at hinner
    have horth : ∀ j : Fin 60, ⟪b k, b j⟫_ℝ = if k = j then 1 else 0 := fun j ↦ by
      split_ifs with hkj
      · subst hkj
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow]
      · exact b.orthonormal.2 hkj
    simp only [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte] at hinner
    have hquad_ne : -(hH.eigenvalues k) ^ 2 + 25 * hH.eigenvalues k + 80 ≠ 0 := by
      rcases h4Graph_eigenvalue_mem k with h | h | h | h <;> rw [h] <;> norm_num
    rw [← mul_assoc] at hinner
    exact (mul_eq_zero.mp hinner).resolve_right hquad_ne
  rw [hz_sum, mulVec_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [mulVec_smul, hH.mulVec_eigenvectorBasis k, smul_smul, hcoeff_zero k, zero_smul]

/-- **$H_4$ stability lemma**: every zero-sum-free subset
`S ⊆ h4Roots` has cardinality at most `71`. -/
theorem ncard_le_71_of_subset_h4Roots_of_isZeroSumFreeSphere
    {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hS_sub : S ⊆ h4Roots) (hS_zsf : IsZeroSumFreeSphere S) :
    S.ncard ≤ 71 := by
  classical
  have hle72 : S.ncard ≤ 72 :=
    ncard_le_72_of_subset_h4Roots_of_isZeroSumFreeSphere hS_sub hS_zsf
  by_contra hgt71
  have hS72 : S.ncard = 72 := by omega
  have hsum_w : ∑ i : Fin 60, lineWeight S i = 72 :=
    (sum_lineWeight_eq_ncard hS_sub).trans hS72
  -- Step 1: Equality `∑ i ∈ C, lineWeight S i = 12` holds on every `C ∈ a4SubsystemsFinset`.
  have hall_C : ∀ C ∈ a4SubsystemsFinset, ∑ i ∈ C, lineWeight S i = 12 := by
    intro C hC
    have hle := sum_lineWeight_a4Subsystem_le_twelve hS_zsf (mem_a4SubsystemsFinset.mp hC)
    by_contra hne
    have hlt : ∑ i ∈ C, lineWeight S i < 12 := lt_of_le_of_ne hle hne
    have htot_lt :
        ∑ C' ∈ a4SubsystemsFinset, ∑ i ∈ C', lineWeight S i <
          ∑ _C' ∈ a4SubsystemsFinset, 12 :=
      Finset.sum_lt_sum
        (fun C' hC' ↦ sum_lineWeight_a4Subsystem_le_twelve hS_zsf (mem_a4SubsystemsFinset.mp hC'))
        ⟨C, hC, hlt⟩
    rw [sum_a4Subsystems_sum_lineWeight S, hsum_w, Finset.sum_const, a4SubsystemsFinset_card,
      smul_eq_mul] at htot_lt
    omega
  -- Step 2: Set `z i = w i - 6 / 5` and deduce `Bᵀ *ᵥ z = 0`, hence `A *ᵥ z = 0`.
  let wR : Fin 60 → ℝ := fun i ↦ (lineWeight S i : ℝ)
  let z : Fin 60 → ℝ := fun i ↦ wR i - 6 / 5
  have hBTz : a4IncidenceMatrixᵀ *ᵥ z = 0 := by
    ext C
    rw [Pi.zero_apply, mulVec, dotProduct]
    have hterm : ∀ i : Fin 60,
        a4IncidenceMatrixᵀ C i * z i = if i ∈ C.1 then z i else 0 := fun i ↦ by
      simp only [Matrix.transpose_apply, a4IncidenceMatrix_apply]
      by_cases hi : i ∈ C.1 <;> simp [hi]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hsumC : ∑ i ∈ C.1, wR i = 12 := by
      have hc : ((∑ i ∈ C.1, lineWeight S i : ℕ) : ℝ) = (12 : ℝ) := by
        rw [hall_C C.1 C.2]
        norm_num
      rwa [Nat.cast_sum] at hc
    have hcardC : (C.1.card : ℝ) = 10 := by
      exact_mod_cast card_eq_ten_of_mem_a4SubsystemsFinset C.2
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsumC, hcardC]
    norm_num
  have hBBTz : (a4IncidenceMatrix * a4IncidenceMatrixᵀ) *ᵥ z = 0 := by
    rw [← mulVec_mulVec, hBTz, mulVec_zero]
  have hcubic :
      (-(h4Graph.adjMatrix ℝ) ^ 3 + (25 : ℝ) • (h4Graph.adjMatrix ℝ) ^ 2 +
        (80 : ℝ) • h4Graph.adjMatrix ℝ) *ᵥ z = 0 := by
    rw [a4IncidenceMatrix_mul_transpose, smul_mulVec] at hBBTz
    exact (smul_eq_zero.mp hBBTz).resolve_left (by norm_num)
  have hAz : (h4Graph.adjMatrix ℝ) *ᵥ z = 0 :=
    h4Graph_adjMatrix_mulVec_eq_zero_of_cubic_eq_zero hcubic
  -- Step 3: Neighbor weight sum equals `24` around every line `i : Fin 60`.
  have hneigh_w (i : Fin 60) :
      ∑ j ∈ h4Graph.neighborFinset i, lineWeight S j = 24 := by
    have hAz_i : ((h4Graph.adjMatrix ℝ) *ᵥ z) i = 0 := congrFun hAz i
    rw [mulVec, dotProduct] at hAz_i
    have hterm : ∀ j : Fin 60,
        h4Graph.adjMatrix ℝ i j * z j = if j ∈ h4Graph.neighborFinset i then z j else 0 :=
      fun j ↦ by
        rw [SimpleGraph.adjMatrix_apply]
        by_cases hj : h4Graph.Adj i j
        · have hmem : j ∈ h4Graph.neighborFinset i := (h4Graph.mem_neighborFinset i j).mpr hj
          simp [hj, hmem]
        · have hmem : j ∉ h4Graph.neighborFinset i :=
            fun hm ↦ hj ((h4Graph.mem_neighborFinset i j).mp hm)
          simp [hj, hmem]
    simp_rw [hterm] at hAz_i
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at hAz_i
    have hdeg : ((h4Graph.neighborFinset i).card : ℝ) = 20 := by
      rw [h4Graph.card_neighborFinset_eq_degree, h4Graph_degree_eq]
      norm_num
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hdeg] at hAz_i
    have hreal : ((∑ j ∈ h4Graph.neighborFinset i, lineWeight S j : ℕ) : ℝ) = (24 : ℕ) := by
      push_cast
      change ∑ j ∈ h4Graph.neighborFinset i, wR j = 24
      linarith
    exact Nat.cast_injective hreal
  -- Step 4: Partition `Fin 60` into `D` (`w = 2`), `O` (`w = 1`), and `Z` (`w = 0`).
  let D : Finset (Fin 60) := Finset.univ.filter fun i ↦ lineWeight S i = 2
  let O : Finset (Fin 60) := Finset.univ.filter fun i ↦ lineWeight S i = 1
  let Z : Finset (Fin 60) := Finset.univ.filter fun i ↦ lineWeight S i = 0
  have hw_cases (i : Fin 60) :
      lineWeight S i = 0 ∨ lineWeight S i = 1 ∨ lineWeight S i = 2 := by
    have := lineWeight_le_two S i
    omega
  have hpart_all : D.card + O.card + Z.card = 60 := by
    have hunion : (D ∪ O) ∪ Z = Finset.univ := by
      ext i
      simp only [D, O, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      rcases hw_cases i with h0 | h1 | h2
      · exact Or.inr h0
      · exact Or.inl (Or.inr h1)
      · exact Or.inl (Or.inl h2)
    have hDO : Disjoint D O := Finset.disjoint_left.mpr fun i hiD hiO ↦ by
      have h2 := (Finset.mem_filter.mp hiD).2; have h1 := (Finset.mem_filter.mp hiO).2; omega
    have hDOZ : Disjoint (D ∪ O) Z := Finset.disjoint_left.mpr fun i hiDO hiZ ↦ by
      have h0 := (Finset.mem_filter.mp hiZ).2
      rcases Finset.mem_union.mp hiDO with hiD | hiO
      · have h2 := (Finset.mem_filter.mp hiD).2; omega
      · have h1 := (Finset.mem_filter.mp hiO).2; omega
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hDOZ, Finset.card_union_of_disjoint hDO,
      Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hweight_all : 2 * D.card + O.card = 72 := by
    have hsplit :
        ∀ i : Fin 60, lineWeight S i =
          (if i ∈ D then 2 else 0) + (if i ∈ O then 1 else 0) := fun i ↦ by
      simp only [D, O, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hw_cases i with h0 | h1 | h2
      · simp [h0]
      · simp [h1]
      · simp [h2]
    have hs := hsum_w
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one] at hs
    linarith
  let dD (i : Fin 60) : ℕ := ((h4Graph.neighborFinset i).filter (· ∈ D)).card
  let dO (i : Fin 60) : ℕ := ((h4Graph.neighborFinset i).filter (· ∈ O)).card
  let dZ (i : Fin 60) : ℕ := ((h4Graph.neighborFinset i).filter (· ∈ Z)).card
  have hd_rel (i : Fin 60) : dD i = dZ i + 4 := by
    have hdeg_split : dD i + dO i + dZ i = 20 := by
      have hunion :
          (((h4Graph.neighborFinset i).filter (· ∈ D)) ∪
              ((h4Graph.neighborFinset i).filter (· ∈ O))) ∪
            ((h4Graph.neighborFinset i).filter (· ∈ Z)) =
            h4Graph.neighborFinset i := by
        ext j
        simp only [D, O, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ((⟨hj, _⟩ | ⟨hj, _⟩) | ⟨hj, _⟩) <;> exact hj
        · intro hj
          rcases hw_cases j with h0 | h1 | h2
          · exact Or.inr ⟨hj, h0⟩
          · exact Or.inl (Or.inr ⟨hj, h1⟩)
          · exact Or.inl (Or.inl ⟨hj, h2⟩)
      have h12 : Disjoint ((h4Graph.neighborFinset i).filter (· ∈ D))
          ((h4Graph.neighborFinset i).filter (· ∈ O)) :=
        Finset.disjoint_left.mpr fun j hjD hjO ↦ by
          have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hjD).2).2
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hjO).2).2
          omega
      have h123 : Disjoint
          (((h4Graph.neighborFinset i).filter (· ∈ D)) ∪
            ((h4Graph.neighborFinset i).filter (· ∈ O)))
          ((h4Graph.neighborFinset i).filter (· ∈ Z)) :=
        Finset.disjoint_left.mpr fun j hjDO hjZ ↦ by
          have h0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hjZ).2).2
          rcases Finset.mem_union.mp hjDO with hjD | hjO
          · have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hjD).2).2; omega
          · have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hjO).2).2; omega
      have hc := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint h123, Finset.card_union_of_disjoint h12,
        h4Graph.card_neighborFinset_eq_degree, h4Graph_degree_eq] at hc
      exact hc
    have hw_deg : 2 * dD i + dO i = 24 := by
      have hsplit : ∀ j ∈ h4Graph.neighborFinset i,
          lineWeight S j = (if j ∈ D then 2 else 0) + (if j ∈ O then 1 else 0) := fun j _ ↦ by
        simp only [D, O, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hw_cases j with h0 | h1 | h2
        · simp [h0]
        · simp [h1]
        · simp [h2]
      have hn := hneigh_w i
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_filter,
        ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
        mul_one] at hn
      change dD i * 2 + dO i = 24 at hn
      linarith
    omega
  -- Directed edge counts (twice the undirected edge counts inside `D`, inside `Z`, and `D-Z`).
  let two_eD : ℕ := ∑ i ∈ D, dD i
  let two_eZ : ℕ := ∑ i ∈ Z, dZ i
  let eDZ_Z : ℕ := ∑ t ∈ Z, dD t
  let eDZ_D : ℕ := ∑ i ∈ D, dZ i
  have heDZ_symm : eDZ_Z = eDZ_D := by
    have hcard_inter (B : Finset (Fin 60)) (u : Fin 60) :
        ((h4Graph.neighborFinset u).filter (· ∈ B)).card =
          ∑ v ∈ B, if h4Graph.Adj u v then 1 else 0 := by
      have hset : (h4Graph.neighborFinset u).filter (· ∈ B) =
          B.filter fun v ↦ h4Graph.Adj u v := by
        ext v
        simp only [Finset.mem_filter, mem_neighborFinset, and_comm]
      rw [hset, Finset.card_eq_sum_ones, Finset.sum_filter]
    calc eDZ_Z
        = ∑ t ∈ Z, ∑ i ∈ D, if h4Graph.Adj t i then 1 else 0 :=
          Finset.sum_congr rfl fun t _ ↦ hcard_inter D t
      _ = ∑ i ∈ D, ∑ t ∈ Z, if h4Graph.Adj t i then 1 else 0 := Finset.sum_comm
      _ = ∑ i ∈ D, ∑ t ∈ Z, if h4Graph.Adj i t then 1 else 0 :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun t _ ↦ by
            by_cases h : h4Graph.Adj t i
            · simp [h, h.symm]
            · have h' : ¬ h4Graph.Adj i t := fun hi ↦ h hi.symm
              simp [h, h']
      _ = eDZ_D :=
          (Finset.sum_congr rfl fun i _ ↦ hcard_inter Z i).symm
  have hsum_Z : eDZ_Z = two_eZ + 4 * Z.card := by
    calc eDZ_Z = ∑ t ∈ Z, (dZ t + 4) := Finset.sum_congr rfl fun t _ ↦ hd_rel t
      _ = two_eZ + 4 * Z.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_D : two_eD = eDZ_D + 4 * D.card := by
    calc two_eD = ∑ i ∈ D, (dZ i + 4) := Finset.sum_congr rfl fun i _ ↦ hd_rel i
      _ = eDZ_D + 4 * D.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Step 5: Every adjacent pair `(i, j)` in `D` has its unique `A₂`-completion partner in `Z`.
  have hcomp_in_Z {i j : Fin 60} (hiD : i ∈ D) (hjD : j ∈ D) (hadj : h4Graph.Adj i j) :
      a2Partner hadj ∈ Z := by
    obtain ⟨x, hx, y, hy, zc, hzc, hxyz⟩ := isA2Triple_iff.mp (isA2Triple_a2Partner hadj)
    obtain ⟨hip, hin⟩ := lineWeight_eq_two_iff.mp (Finset.mem_filter.mp hiD).2
    obtain ⟨hjp, hjn⟩ := lineWeight_eq_two_iff.mp (Finset.mem_filter.mp hjD).2
    have hxS : x ∈ S ∧ -x ∈ S := by
      rcases mem_h4Line_iff.mp hx with rfl | rfl
      · exact ⟨hip, hin⟩
      · exact ⟨hin, by simpa using hip⟩
    have hyS : y ∈ S ∧ -y ∈ S := by
      rcases mem_h4Line_iff.mp hy with rfl | rfl
      · exact ⟨hjp, hjn⟩
      · exact ⟨hjn, by simpa using hjp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, lineWeight_eq_zero_iff.mpr ?_⟩
    intro u hu huS
    have hzc_alt : u = zc ∨ u = -zc := by
      rcases mem_h4Line_iff.mp hzc with rfl | rfl <;>
        rcases mem_h4Line_iff.mp hu with rfl | rfl <;> simp
    rcases hzc_alt with rfl | rfl
    · exact isZeroSumFreeSphere_iff.mp hS_zsf hxS.1 hyS.1 huS hxyz
    · apply isZeroSumFreeSphere_iff.mp hS_zsf hxS.2 hyS.2 huS
      simp only [coe_neg_sphere]
      calc -(x : EuclideanSpace ℝ (Fin 4)) + -(y : EuclideanSpace ℝ (Fin 4)) +
            -(zc : EuclideanSpace ℝ (Fin 4))
          = -((x : EuclideanSpace ℝ (Fin 4)) + y + zc) := by abel
        _ = 0 := by rw [hxyz, neg_zero]
  -- Step 6: For each `t ∈ Z`, the number of ordered `D`-edges completed by `t` is at most `dD t`.
  let dEdges : Finset (Fin 60 × Fin 60) :=
    (D ×ˢ D).filter fun p ↦ h4Graph.Adj p.1 p.2
  have htwo_eD_eq : dEdges.card = two_eD := by
    have hfib : dEdges = D.biUnion fun i ↦
        ((h4Graph.neighborFinset i).filter (· ∈ D)).map
          ⟨fun j ↦ (i, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
      ext ⟨i, j⟩
      simp only [dEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map,
        mem_neighborFinset]
      constructor
      · rintro ⟨⟨hi, hj⟩, hadj⟩
        exact ⟨i, hi, j, ⟨hadj, hj⟩, rfl⟩
      · rintro ⟨i', hi', j', ⟨hadj, hj'⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨⟨hi', hj'⟩, hadj⟩
    rw [hfib, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.card_map _
    · intro i₁ _ i₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
      rcases Finset.mem_map.mp hp₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_map.mp hp₂ with ⟨j₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hdEdges_le_sum_Z : dEdges.card ≤ eDZ_Z := by
    let complOf : {e // e ∈ dEdges} → Fin 60 := fun e ↦
      a2Partner (Finset.mem_filter.mp e.2).2
    have hcompl_Z : ∀ e : {e // e ∈ dEdges}, complOf e ∈ Z := fun e ↦ by
      obtain ⟨hDD, hadj⟩ := Finset.mem_filter.mp e.2
      obtain ⟨hiD, hjD⟩ := Finset.mem_product.mp hDD
      exact hcomp_in_Z hiD hjD hadj
    -- Map each `e = (i, j)` in the fiber over `t` injectively to `i ∈ N(t) ∩ D`.
    have hfiber_le (t : Fin 60) :
        ((Finset.univ : Finset {e // e ∈ dEdges}).filter fun e ↦ complOf e = t).card ≤ dD t := by
      let proj1 : {e : {e // e ∈ dEdges} //
          e ∈ (Finset.univ : Finset {e // e ∈ dEdges}).filter fun e ↦ complOf e = t} →
          {u // u ∈ (h4Graph.neighborFinset t).filter (· ∈ D)} := fun x ↦
        let i₀ : Fin 60 := x.1.1.1
        let j₀ : Fin 60 := x.1.1.2
        let he := Finset.mem_filter.mp x.1.2
        let hiD : i₀ ∈ D := (Finset.mem_product.mp he.1).1
        let hadj₀ : h4Graph.Adj i₀ j₀ := he.2
        let hct : a2Partner hadj₀ = t := (Finset.mem_filter.mp x.2).2
        have htri : IsA2Triple i₀ j₀ t :=
          Eq.ndrec (motive := fun k ↦ IsA2Triple i₀ j₀ k) (isA2Triple_a2Partner hadj₀) hct
        ⟨i₀, Finset.mem_filter.mpr
          ⟨(h4Graph.mem_neighborFinset t i₀).mpr htri.adj13.symm, hiD⟩⟩
      have hproj_inj : Function.Injective proj1 := by
        rintro ⟨⟨⟨i₁, j₁⟩, he₁⟩, hx₁⟩ ⟨⟨⟨i₂, j₂⟩, he₂⟩, hx₂⟩ h
        have hi_eq : i₁ = i₂ := congrArg Subtype.val h
        subst hi_eq
        have hadj₁ : h4Graph.Adj i₁ j₁ := (Finset.mem_filter.mp he₁).2
        have hadj₂ : h4Graph.Adj i₁ j₂ := (Finset.mem_filter.mp he₂).2
        have hct₁ : a2Partner hadj₁ = t := (Finset.mem_filter.mp hx₁).2
        have hct₂ : a2Partner hadj₂ = t := (Finset.mem_filter.mp hx₂).2
        have htri₁ : IsA2Triple i₁ t j₁ :=
          (Eq.ndrec (motive := fun k ↦ IsA2Triple i₁ j₁ k) (isA2Triple_a2Partner hadj₁) hct₁).symm23
        have htri₂ : IsA2Triple i₁ t j₂ :=
          (Eq.ndrec (motive := fun k ↦ IsA2Triple i₁ j₂ k) (isA2Triple_a2Partner hadj₂) hct₂).symm23
        have hit : h4Graph.Adj i₁ t := htri₁.adj12
        have hj_eq : j₁ = j₂ :=
          (eq_a2Partner_of_isA2Triple hit htri₁).trans
            (eq_a2Partner_of_isA2Triple hit htri₂).symm
        subst hj_eq
        rfl
      have hle_card := Fintype.card_le_of_injective proj1 hproj_inj
      simpa only [Fintype.card_coe, dD] using hle_card
    have hfib_sum := Finset.card_eq_sum_card_fiberwise (f := complOf)
      (s := (Finset.univ : Finset {e // e ∈ dEdges})) (t := Z) fun e _ ↦ hcompl_Z e
    rw [Finset.card_univ, Fintype.card_coe] at hfib_sum
    rw [hfib_sum]
    exact Finset.sum_le_sum fun t _ ↦ hfiber_le t
  rw [htwo_eD_eq] at hdEdges_le_sum_Z
  omega

end SpectralAndStability

/-! ### 3. Improved Spherical Density Bound in Dimensions $4$ and $5$ -/

section Dimension4And5Bound

private lemma finite_h4Roots : h4Roots.Finite := by
  rw [h4Roots_eq_biUnion_h4Line]
  exact Set.finite_iUnion finite_h4Line

/-- Every Borel measurable zero-sum-free subset `A ⊆ 𝕊³` has normalized surface measure at most
`71 / 120`. -/
theorem uniformSphereMeasure_real_finFour_le_71_div_120
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hA_meas : MeasurableSet A) (hA_zsf : IsZeroSumFreeSphere A) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4))).real A ≤
      71 / 120 := by
  have h := uniformSphereMeasure_real_le_of_finite_zeroSumFree finite_h4Roots h4Roots_nonempty
    (fun _ hS_sub hS_zsf ↦ ncard_le_71_of_subset_h4Roots_of_isZeroSumFreeSphere hS_sub hS_zsf)
    hA_meas hA_zsf
  rw [ncard_h4Roots] at h
  norm_num at h
  exact h

/-- In ambient dimension `4` (`𝕊³`), `maxZeroSumFreeSphereDensity 4 ≤ 71 / 120`. -/
theorem maxZeroSumFreeSphereDensity_four_le_71_div_120 :
    maxZeroSumFreeSphereDensity 4 ≤ 71 / 120 :=
  maxZeroSumFreeSphereDensity_le_iff.mpr fun _ hA_meas hA_zsf ↦
    uniformSphereMeasure_real_finFour_le_71_div_120 hA_meas hA_zsf

/-- Propagation to all dimensions `d ≥ 4`: `maxZeroSumFreeSphereDensity d ≤ 71 / 120`. -/
theorem maxZeroSumFreeSphereDensity_le_71_div_120_of_four_le {d : ℕ} (hd : 4 ≤ d) :
    maxZeroSumFreeSphereDensity d ≤ 71 / 120 :=
  maxZeroSumFreeSphereDensity_le_of_le (by decide : 1 ≤ 4)
    maxZeroSumFreeSphereDensity_four_le_71_div_120 hd

/-- In ambient dimension `5` (`𝕊⁴`), `maxZeroSumFreeSphereDensity 5 ≤ 71 / 120`. -/
theorem maxZeroSumFreeSphereDensity_five_le_71_div_120 :
    maxZeroSumFreeSphereDensity 5 ≤ 71 / 120 :=
  maxZeroSumFreeSphereDensity_le_71_div_120_of_four_le (by decide)

/-- **Improved zero-sum-free spherical density bound in dimensions `4` and `5`**: for `d ∈ ({4,
5} : Set ℕ)` and every Borel measurable zero-sum-free
subset `A ⊆ 𝕊^{d-1}`, `σ_{d-1}(A) ≤ 71 / 120`. -/
theorem uniformSphereMeasure_real_le_71_div_120 {d : ℕ} (hd : d ∈ ({4, 5} : Set ℕ))
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hA_meas : MeasurableSet A) (hA_zsf : IsZeroSumFreeSphere A) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))).real A ≤
      71 / 120 := by
  have hd4 : 4 ≤ d := by
    rcases hd with rfl | rfl <;> omega
  exact (le_maxZeroSumFreeSphereDensity hA_meas hA_zsf).trans
    (maxZeroSumFreeSphereDensity_le_71_div_120_of_four_le hd4)

/-- `ℝ≥0∞`-valued measure form of `\label{thm:S3-H4-bound}` for `d ∈ ({4, 5} : Set ℕ)`. -/
theorem uniformSphereMeasure_le_71_div_120 {d : ℕ} (hd : d ∈ ({4, 5} : Set ℕ))
    {A : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hA_meas : MeasurableSet A) (hA_zsf : IsZeroSumFreeSphere A) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) A ≤ 71 / 120 := by
  have hd4 : 4 ≤ d := by
    rcases hd with rfl | rfl <;> omega
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    let i₀ : Fin d := ⟨0, by omega⟩
    refine ⟨⟨EuclideanSpace.single i₀ (1 : ℝ), 0, fun h ↦ ?_⟩⟩
    have h0 : (EuclideanSpace.single i₀ (1 : ℝ) : EuclideanSpace ℝ (Fin d)) i₀ = 0 := by simp [h]
    simp at h0
  have hreal := uniformSphereMeasure_real_le_71_div_120 hd hA_meas hA_zsf
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ A)]
  have hof := ENNReal.ofReal_le_ofReal hreal
  have hrhs : ENNReal.ofReal (71 / 120 : ℝ) = (71 / 120 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rwa [hrhs] at hof

/-- Intended-domain joint non-vacuity witness on $\mathbb{S}^3 \subseteq \mathbb{R}^4$: the open
hemisphere `Metric.openHemisphere (EuclideanSpace.single 0 1)` simultaneously satisfies all
hypotheses of `\label{thm:S3-H4-bound}` (`4 ∈ {4, 5}`, Borel measurability, and
`IsZeroSumFreeSphere`), achieves exact normalized surface measure `1 / 2`, and obeys the improved
stability bound `71 / 120`. -/
theorem openHemisphere_finFour_zeroSumFree_witness :
    let A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      openHemisphere (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
    (4 : ℕ) ∈ ({4, 5} : Set ℕ) ∧
      MeasurableSet A ∧
      IsZeroSumFreeSphere A ∧
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4))).real A = 1 / 2 ∧
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 4))).real A ≤ 71 / 120 := by
  dsimp only
  let u : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single (0 : Fin 4) (1 : ℝ)
  have hd_mem : (4 : ℕ) ∈ ({4, 5} : Set ℕ) := by simp
  have hu : u ≠ 0 := by
    intro h0
    have h1 : u 0 = 0 := by simp [h0]
    simp [u] at h1
  have hmeas : MeasurableSet (openHemisphere u) := (isOpen_openHemisphere u).measurableSet
  have hzsf : IsZeroSumFreeSphere (openHemisphere u) := isZeroSumFreeSphere_openHemisphere u
  exact ⟨hd_mem, hmeas, hzsf, uniformSphereMeasure_real_openHemisphere (by decide) hu,
    uniformSphereMeasure_real_le_71_div_120 hd_mem hmeas hzsf⟩

end Dimension4And5Bound

end Papers.arxiv_2607_05099
