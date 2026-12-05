module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Steier, "Adjacency Spectral Radius
   Under Laplacian Sparsification: Deterministic and Probabilistic Bounds",
   arXiv:2606.07459 (v1), https://arxiv.org/abs/2606.07459. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07459.SparsifierDefs

/-!
# Deterministic, Reweighting, and Quadratic-Form Bounds on Adjacency Spectral Radius

Deterministic, reweighting, and refined quadratic-form bounds (`\label{sec:deterministic}`, and
`\label{sec:refined-det}`) of Joshua Steier, *Adjacency Spectral
Radius Under Laplacian Sparsification: Deterministic and Probabilistic Bounds*
(`arXiv:2606.07459`), formalized in Lean under standard Lean axioms (the star-graph
$\gamma$ calculation `\label{prop:star-gamma}` is formalized in `GraphSpectra.lean`).

## Main declarations
- **Deterministic degree & spectral bounds**:
  `degree_bounds_of_lapMatrix_le`, `degree_bounds_of_isLaplacianSparsifier`,
  `degMatrix_bounds_of_lapMatrix_le`, `degMatrix_bounds_of_isLaplacianSparsifier`,
  `adjSpectralRadius_ge_one_sub_gamma`, `adjSpectralRadius_le_one_sub_add_two_maxDegree`,
  `abs_adjSpectralRadius_sub_le_two_maxDegree_sub`, `mul_two_maxDegree_sub_adjSpectralRadius_le`,
  `abs_adjSpectralRadius_sub_le_two_maxDegree`, `sqrt_maxDegreeNat_le_adjSpectralRadius`,
  `abs_adjSpectralRadius_sub_div_le`, `nimfaThreshold`, `networkNimfaThreshold`,
  `one_sub_mul_eigenvectorDegreeGamma_pos`, `adjSpectralRadius_pos_of_isLaplacianSparsifier`,
  `nimfaThreshold_ratio_bounds`, `adjSpectralRadius_le_integral_ssSparsifier`.
- **Sharp Perron–Frobenius bounds for reweighting & tree sparsifiers**:
  `IsReweightingSparsifier`, `isLaplacianSparsifier_scale_resistorNetwork_one`,
  `isReweightingSparsifier_scale_resistorNetwork_one`,
  `adjSpectralRadius_bounds_of_isReweightingSparsifier`,
  `abs_adjSpectralRadius_sub_le_of_isReweightingSparsifier`, `isTree_isLaplacianSparsifier_iff`,
  `isTree_isLaplacianSparsifier_iff_isReweightingSparsifier`,
  `conductance_pos_of_isTree_isLaplacianSparsifier`, `abs_adjSpectralRadius_sub_le_of_isTree`.
- **Refined eigenvector-weighted deterministic bounds**:
  `vecDegreeAlpha`, `vecDegreeAlpha_le_maxDegreeNat`, `vecDegreeAlpha_le_of_abs_le`,
  `adjSpectralRadius_sub_le_two_mul_vecDegreeAlpha`,
  `adjSpectralRadius_sub_ge_neg_two_mul_eigenvectorDegreeAlpha`,
  `eigenvector_weighted_deterministic_bounds`,
  `exists_nonuniform_tree_isReweightingSparsifier_pathGraph_three`.

## Source correspondence
- `\label{sec:deterministic}`, `\label{lem:degree}`: `degree_bounds_of_lapMatrix_le`,
  `degMatrix_bounds_of_lapMatrix_le`, `degree_bounds_of_isLaplacianSparsifier`,
  `degMatrix_bounds_of_isLaplacianSparsifier`.
- `\label{thm:gamma-lower}`: `adjSpectralRadius_ge_one_sub_gamma`.
- `\label{thm:det-upper}`: `adjSpectralRadius_le_one_sub_add_two_maxDegree`.
- `\label{thm:abs-det}`: `abs_adjSpectralRadius_sub_le_two_maxDegree_sub`,
  `mul_two_maxDegree_sub_adjSpectralRadius_le`, `abs_adjSpectralRadius_sub_le_two_maxDegree`.
- `\label{cor:relative}`: `sqrt_maxDegreeNat_le_adjSpectralRadius`,
  `abs_adjSpectralRadius_sub_div_le`.
- `\label{cor:epidemic}`: `nimfaThreshold`, `networkNimfaThreshold`,
  `one_sub_mul_eigenvectorDegreeGamma_pos`, `adjSpectralRadius_pos_of_isLaplacianSparsifier`,
  `nimfaThreshold_ratio_bounds`.
- `\label{thm:jensen}`: `adjSpectralRadius_le_integral_ssSparsifier`.
- `\label{sec:reweight}`, `\label{def:reweight}`: `IsReweightingSparsifier`,
  `isReweightingSparsifier_def`, `isReweightingSparsifier_iff`,
  `isLaplacianSparsifier_scale_resistorNetwork_one`,
  `isReweightingSparsifier_scale_resistorNetwork_one`.
- `\label{thm:pf-sharp}`: `adjSpectralRadius_bounds_of_isReweightingSparsifier`,
  `abs_adjSpectralRadius_sub_le_of_isReweightingSparsifier`.
- `\label{prop:tree}`: `isTree_isLaplacianSparsifier_iff`,
  `isTree_isLaplacianSparsifier_iff_isReweightingSparsifier`,
  `conductance_pos_of_isTree_isLaplacianSparsifier`.
- `\label{cor:tree-sharp}`: `abs_adjSpectralRadius_sub_le_of_isTree`.
- `\label{sec:refined-det}`, `\label{thm:refined-det}`: `vecDegreeAlpha`,
  `vecDegreeAlpha_le_maxDegreeNat`, `vecDegreeAlpha_le_of_abs_le`,
  `adjSpectralRadius_sub_le_two_mul_vecDegreeAlpha`,
  `adjSpectralRadius_sub_ge_neg_two_mul_eigenvectorDegreeAlpha`,
  `eigenvector_weighted_deterministic_bounds`.

## Formalization Notes
None in `\label{sec:deterministic}`, or `\label{sec:refined-det}`.
-/

public section

open ElectricalNetwork Finset MeasureTheory
open scoped BigOperators Matrix MatrixOrder

namespace Papers.arxiv_2606_07459

/-! ### 1. Private Matrix and Degenerate-Graph Helpers -/

section Helpers

variable {V : Type*} [Fintype V]

private lemma real_symm_loewner_iff_dotProduct {A B : Matrix V V ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ≤ B ↔ ∀ x : V → ℝ, x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ B *ᵥ x := by
  rw [Matrix.le_iff]
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · have hnn := h.dotProduct_mulVec_nonneg x
    rwa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnn
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hB.sub hA) fun x ↦ ?_
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
    exact h x

private lemma single_one_dotProduct_mulVec [DecidableEq V] (M : Matrix V V ℝ) (u v : V) :
    (Pi.single u 1 : V → ℝ) ⬝ᵥ M *ᵥ (Pi.single v 1 : V → ℝ) = M u v := by
  rw [dotProduct, Matrix.mulVec_single_one]
  simp [Pi.single_apply]

private lemma dotProduct_networkAdjMatrix_mulVec_le_networkDegMatrix (H : ResistorNetwork V)
    (x : V → ℝ) :
    x ⬝ᵥ networkAdjMatrix H *ᵥ x ≤ x ⬝ᵥ networkDegMatrix H *ᵥ x := by
  have hnn := (posSemidef_networkLapMatrix H).dotProduct_mulVec_nonneg x
  rwa [star_trivial, networkLapMatrix_eq_sub, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnn

private lemma dotProduct_degMatrixReal_mulVec_le_maxDegreeNat (G : SimpleGraph V) (x : V → ℝ) :
    x ⬝ᵥ degMatrixReal G *ᵥ x ≤ (maxDegreeNat G : ℝ) * (x ⬝ᵥ x) := by
  rw [dotProduct_degMatrixReal_mulVec]
  calc ∑ v : V, (degreeNat G v : ℝ) * x v ^ 2
      ≤ ∑ v : V, (maxDegreeNat G : ℝ) * x v ^ 2 := Finset.sum_le_sum fun v _ ↦
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (degreeNat_le_maxDegreeNat G v)) (sq_nonneg _)
    _ = (maxDegreeNat G : ℝ) * (x ⬝ᵥ x) := by
        rw [← Finset.mul_sum]; congr 1; simp [dotProduct, sq]

private lemma networkAdjSpectralRadius_eq_zero_of_subsingleton [Subsingleton V]
    (H : ResistorNetwork V) : networkAdjSpectralRadius H = 0 := by
  have hzero : networkAdjMatrix H = 0 := by
    ext u v
    rw [networkAdjMatrix_apply, Subsingleton.elim u v, H.conductance_self, Matrix.zero_apply]
  rw [networkAdjSpectralRadius_def, hzero, Matrix.realSpectralRadius_zero]

private lemma simpleGraph_adjSpectralRadius_eq_zero_of_subsingleton [Subsingleton V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius = 0 ∧ maxDegreeNat G = 0 := by
  have hmax : maxDegreeNat G = 0 := by
    rw [maxDegreeNat_eq, G.maxDegree_of_subsingleton]
  have hle := adjSpectralRadius_le_maxDegreeNat G
  rw [hmax, Nat.cast_zero] at hle
  exact ⟨le_antisymm hle G.adjSpectralRadius_nonneg, hmax⟩

private lemma zero_of_maxDegreeNat_eq_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmax : maxDegreeNat G = 0) {H : ResistorNetwork V} {ε : ℝ}
    (hsp : IsLaplacianSparsifier G H ε) :
    G.adjSpectralRadius = 0 ∧ networkAdjSpectralRadius H = 0 := by
  have hleG := adjSpectralRadius_le_maxDegreeNat G
  rw [hmax, Nat.cast_zero] at hleG
  have hG0 : G.adjSpectralRadius = 0 := le_antisymm hleG G.adjSpectralRadius_nonneg
  have hsupp := ((isLaplacianSparsifier_iff G H ε).mp hsp).1
  have hH_mat : networkAdjMatrix H = 0 := by
    ext u v
    rw [networkAdjMatrix_apply, Matrix.zero_apply]
    refine hsupp u v fun hadj ↦ ?_
    have hpos : 0 < degreeNat G u := by
      rw [degreeNat_eq]; exact hadj.degree_pos_left
    have hle := degreeNat_le_maxDegreeNat G u
    omega
  refine ⟨hG0, ?_⟩
  rw [networkAdjSpectralRadius_def, hH_mat, Matrix.realSpectralRadius_zero]

end Helpers

/-! ### 2. Deterministic Degree, Spectral, NIMFA, and Jensen Bounds -/

section DeterministicDegrees

variable {V : Type*} [Fintype V]

/-- **Degree preservation under two-sided Laplacian comparison**:
if $(1 - \varepsilon) L_G \preceq L_H \preceq (1 + \varepsilon) L_G$, then every vertex degree of
`H` lies between $(1 - \varepsilon) d_v(G)$ and $(1 + \varepsilon) d_v(G)$. -/
theorem degree_bounds_of_lapMatrix_le {G : SimpleGraph V} {H : ResistorNetwork V} {ε : ℝ}
    (hlo : (1 - ε) • lapMatrixReal G ≤ networkLapMatrix H)
    (hhi : networkLapMatrix H ≤ (1 + ε) • lapMatrixReal G) (v : V) :
    (1 - ε) * (degreeNat G v : ℝ) ≤ networkDegree H v ∧
      networkDegree H v ≤ (1 + ε) * (degreeNat G v : ℝ) := by
  classical
  have hLG_herm : (lapMatrixReal G).IsHermitian := isHermitian_lapMatrixReal G
  have hsmul_herm : ∀ c : ℝ, (c • lapMatrixReal G).IsHermitian := fun c ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hLG_herm.eq]
  have hlo_dot :=
    (real_symm_loewner_iff_dotProduct (hsmul_herm _) (isHermitian_networkLapMatrix H)).mp hlo
  have hhi_dot :=
    (real_symm_loewner_iff_dotProduct (isHermitian_networkLapMatrix H) (hsmul_herm _)).mp hhi
  let x : V → ℝ := Pi.single v 1
  have hxG : x ⬝ᵥ lapMatrixReal G *ᵥ x = (degreeNat G v : ℝ) := by
    rw [single_one_dotProduct_mulVec, ← resistorNetwork_one_networkLapMatrix,
      networkLapMatrix_apply_same, resistorNetwork_one_networkDegree]
  have hxH : x ⬝ᵥ networkLapMatrix H *ᵥ x = networkDegree H v := by
    rw [single_one_dotProduct_mulVec, networkLapMatrix_apply_same]
  have h1 := hlo_dot x
  have h2 := hhi_dot x
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hxG, hxH] at h1 h2
  exact ⟨h1, h2⟩

/-- **Degree preservation under Laplacian sparsification**: if `H` is a
$(1 \pm \varepsilon)$-Laplacian sparsifier of `G`, then every vertex degree of `H` lies between
$(1 - \varepsilon) d_v(G)$ and $(1 + \varepsilon) d_v(G)$. -/
theorem degree_bounds_of_isLaplacianSparsifier {G : SimpleGraph V} {H : ResistorNetwork V}
    {ε : ℝ} (hsp : IsLaplacianSparsifier G H ε) (v : V) :
    (1 - ε) * (degreeNat G v : ℝ) ≤ networkDegree H v ∧
      networkDegree H v ≤ (1 + ε) * (degreeNat G v : ℝ) :=
  let h := (isLaplacianSparsifier_iff G H ε).mp hsp
  degree_bounds_of_lapMatrix_le h.2.1 h.2.2 v

/-- Loewner-order degree matrix bounds $(1 - \varepsilon) D_G \preceq D_H \preceq
(1 + \varepsilon) D_G$ from the two-sided Laplacian comparison
$(1 - \varepsilon) L_G \preceq L_H \preceq (1 + \varepsilon) L_G$. -/
theorem degMatrix_bounds_of_lapMatrix_le {G : SimpleGraph V} {H : ResistorNetwork V} {ε : ℝ}
    (hlo : (1 - ε) • lapMatrixReal G ≤ networkLapMatrix H)
    (hhi : networkLapMatrix H ≤ (1 + ε) • lapMatrixReal G) :
    (1 - ε) • degMatrixReal G ≤ networkDegMatrix H ∧
      networkDegMatrix H ≤ (1 + ε) • degMatrixReal G := by
  have hDG_herm : (degMatrixReal G).IsHermitian := by
    rw [← resistorNetwork_one_networkDegMatrix]
    exact isHermitian_networkDegMatrix (G.resistorNetwork 1)
  have hsmul_herm : ∀ c : ℝ, (c • degMatrixReal G).IsHermitian := fun c ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hDG_herm.eq]
  rw [real_symm_loewner_iff_dotProduct (hsmul_herm _) (isHermitian_networkDegMatrix H),
    real_symm_loewner_iff_dotProduct (isHermitian_networkDegMatrix H) (hsmul_herm _)]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_degMatrixReal_mulVec,
      dotProduct_networkDegMatrix_mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (degree_bounds_of_lapMatrix_le hlo hhi v).1 (sq_nonneg _)
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_degMatrixReal_mulVec,
      dotProduct_networkDegMatrix_mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (degree_bounds_of_lapMatrix_le hlo hhi v).2 (sq_nonneg _)

/-- Loewner-order degree matrix bounds $(1 - \varepsilon) D_G \preceq D_H \preceq
(1 + \varepsilon) D_G$ for any $(1 \pm \varepsilon)$-Laplacian sparsifier `H` of `G`. -/
theorem degMatrix_bounds_of_isLaplacianSparsifier {G : SimpleGraph V} {H : ResistorNetwork V}
    {ε : ℝ} (hsp : IsLaplacianSparsifier G H ε) :
    (1 - ε) • degMatrixReal G ≤ networkDegMatrix H ∧
      networkDegMatrix H ≤ (1 + ε) • degMatrixReal G :=
  let h := (isLaplacianSparsifier_iff G H ε).mp hsp
  degMatrix_bounds_of_lapMatrix_le h.2.1 h.2.2

private lemma nonneg_of_isLaplacianSparsifier_of_maxDegree_pos {G : SimpleGraph V}
    (hpos : 0 < maxDegreeNat G) {H : ResistorNetwork V} {ε : ℝ}
    (hsp : IsLaplacianSparsifier G H ε) : 0 ≤ ε := by
  classical
  have hV : Nonempty V := by
    by_contra! hemp
    rw [maxDegreeNat_eq, G.maxDegree_of_subsingleton] at hpos
    omega
  obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
  have hd_pos : 0 < (degreeNat G v₀ : ℝ) := by
    rw [degreeNat_eq, ← hv₀, ← maxDegreeNat_eq]
    exact Nat.cast_pos.mpr hpos
  obtain ⟨h1, h2⟩ := degree_bounds_of_isLaplacianSparsifier hsp v₀
  linarith [le_of_mul_le_mul_right (h1.trans h2) hd_pos]

end DeterministicDegrees

section DeterministicSpectralBounds

variable {V : Type*} [Fintype V]

/-- **Deterministic $\gamma$-lower bound**: for any connected finite simple graph `G` and any
$(1 \pm \varepsilon)$-Laplacian sparsifier `H` of `G`,
$\lambda_1(A_H) \ge \lambda_1(A_G) (1 - \varepsilon \gamma(G))$. -/
theorem adjSpectralRadius_ge_one_sub_gamma {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {H : ResistorNetwork V} {ε : ℝ} (hsp : IsLaplacianSparsifier G H ε) :
    G.adjSpectralRadius * (1 - ε * eigenvectorDegreeGamma G) ≤ networkAdjSpectralRadius H := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · rw [(simpleGraph_adjSpectralRadius_eq_zero_of_subsingleton G).1, zero_mul]
    exact networkAdjSpectralRadius_nonneg H
  · have hpos : 0 < G.adjSpectralRadius := adjSpectralRadius_pos hG
    let v₁ : V → ℝ := perronVec G
    have hv1 : v₁ ⬝ᵥ v₁ = 1 := perronVec_dotProduct_self hG
    have hv1_ne : v₁ ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    have hAG : v₁ ⬝ᵥ adjMatrixReal G *ᵥ v₁ = G.adjSpectralRadius := by
      rw [adjMatrixReal_mulVec_perronVec hG, dotProduct_smul, smul_eq_mul, hv1, mul_one]
    have hLG : v₁ ⬝ᵥ lapMatrixReal G *ᵥ v₁ = eigenvectorDegreeAlpha G - G.adjSpectralRadius := by
      rw [lapMatrixReal_def, Matrix.sub_mulVec, dotProduct_sub, ← eigenvectorDegreeAlpha_def, hAG]
    have hLH_hi : v₁ ⬝ᵥ networkLapMatrix H *ᵥ v₁ ≤
        (1 + ε) * (eigenvectorDegreeAlpha G - G.adjSpectralRadius) := by
      simpa only [hLG] using ((isLaplacianSparsifier_iff_dotProduct G H ε).mp hsp).2.2 v₁
    have hDH_lo : (1 - ε) * eigenvectorDegreeAlpha G ≤ v₁ ⬝ᵥ networkDegMatrix H *ᵥ v₁ := by
      have hle := (real_symm_loewner_iff_dotProduct
        (by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
            ← resistorNetwork_one_networkDegMatrix,
            (isHermitian_networkDegMatrix (G.resistorNetwork 1)).eq])
        (isHermitian_networkDegMatrix H)).mp (degMatrix_bounds_of_isLaplacianSparsifier hsp).1 v₁
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← eigenvectorDegreeAlpha_def] at hle
      exact hle
    have hAH_eq : v₁ ⬝ᵥ networkAdjMatrix H *ᵥ v₁ =
        v₁ ⬝ᵥ networkDegMatrix H *ᵥ v₁ - v₁ ⬝ᵥ networkLapMatrix H *ᵥ v₁ := by
      rw [networkLapMatrix_eq_sub, Matrix.sub_mulVec, dotProduct_sub]; ring
    have hident : G.adjSpectralRadius * (1 - ε * eigenvectorDegreeGamma G) =
        (1 + ε) * G.adjSpectralRadius - 2 * ε * eigenvectorDegreeAlpha G := by
      rw [eigenvectorDegreeGamma_def]
      field_simp [hpos.ne']
      ring
    refine le_networkAdjSpectralRadius_of_dotProduct hv1_ne ?_
    rw [hv1, mul_one, hident, hAH_eq]
    linarith

/-- **Deterministic upper bound**: for any finite simple graph `G` and any
$(1 \pm \varepsilon)$-Laplacian sparsifier `H` of `G`,
$\lambda_1(A_H) \le (1 - \varepsilon) \lambda_1(A_G) + 2 \varepsilon \Delta(G)$. -/
theorem adjSpectralRadius_le_one_sub_add_two_maxDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : ResistorNetwork V} {ε : ℝ} (hsp : IsLaplacianSparsifier G H ε) :
    networkAdjSpectralRadius H ≤
      (1 - ε) * G.adjSpectralRadius + 2 * ε * (maxDegreeNat G : ℝ) := by
  rcases Nat.eq_zero_or_pos (maxDegreeNat G) with hmax0 | hmax_pos
  · obtain ⟨hG0, hH0⟩ := zero_of_maxDegreeNat_eq_zero hmax0 hsp
    rw [hmax0, hG0, hH0]
    simp
  · have hε0 : 0 ≤ ε := nonneg_of_isLaplacianSparsifier_of_maxDegree_pos hmax_pos hsp
    have hV : Nonempty V := by
      by_contra! hemp
      rw [maxDegreeNat_eq, G.maxDegree_of_subsingleton] at hmax_pos
      omega
    obtain ⟨u, _, hu1, heig⟩ := exists_unit_nonneg_eigenvector_networkAdjSpectralRadius H
    have hH_ray : networkAdjSpectralRadius H = u ⬝ᵥ networkAdjMatrix H *ᵥ u := by
      rw [heig, dotProduct_smul, smul_eq_mul, hu1, mul_one]
    have hDH_hi : u ⬝ᵥ networkDegMatrix H *ᵥ u ≤ (1 + ε) * (u ⬝ᵥ degMatrixReal G *ᵥ u) := by
      have hle := (real_symm_loewner_iff_dotProduct (isHermitian_networkDegMatrix H)
        (by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
            ← resistorNetwork_one_networkDegMatrix,
            (isHermitian_networkDegMatrix (G.resistorNetwork 1)).eq])).mp
        (degMatrix_bounds_of_isLaplacianSparsifier hsp).2 u
      simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using hle
    have hDG_le : u ⬝ᵥ degMatrixReal G *ᵥ u ≤ (maxDegreeNat G : ℝ) := by
      simpa only [hu1, mul_one] using dotProduct_degMatrixReal_mulVec_le_maxDegreeNat G u
    by_cases hε1 : ε ≤ 1
    · have hLH_lo := ((isLaplacianSparsifier_iff_dotProduct G H ε).mp hsp).2.1 u
      rw [lapMatrixReal_def, Matrix.sub_mulVec, dotProduct_sub, networkLapMatrix_eq_sub,
        Matrix.sub_mulVec, dotProduct_sub] at hLH_lo
      have hAG_le : u ⬝ᵥ adjMatrixReal G *ᵥ u ≤ G.adjSpectralRadius := by
        rw [adjMatrixReal_eq]
        simpa only [hu1, mul_one] using G.adjSpectralRadius_dotProduct_mulVec_le u
      have h1sub : 0 ≤ 1 - ε := by linarith
      nlinarith
    · push Not at hε1
      have hAH_le_DH : u ⬝ᵥ networkAdjMatrix H *ᵥ u ≤ u ⬝ᵥ networkDegMatrix H *ᵥ u :=
        dotProduct_networkAdjMatrix_mulVec_le_networkDegMatrix H u
      have hrad_le : G.adjSpectralRadius ≤ (maxDegreeNat G : ℝ) :=
        adjSpectralRadius_le_maxDegreeNat G
      nlinarith

/-- **Deterministic absolute bound (tighter form)**: for any connected finite simple graph `G` and
any $(1 \pm \varepsilon)$-Laplacian sparsifier `H` of `G`,
$|\lambda_1(A_H) - \lambda_1(A_G)| \le \varepsilon (2 \Delta(G) - \lambda_1(A_G))$. -/
theorem abs_adjSpectralRadius_sub_le_two_maxDegree_sub {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {H : ResistorNetwork V} {ε : ℝ} (hsp : IsLaplacianSparsifier G H ε) :
    |networkAdjSpectralRadius H - G.adjSpectralRadius| ≤
      ε * (2 * (maxDegreeNat G : ℝ) - G.adjSpectralRadius) := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · obtain ⟨hG0, hmax0⟩ := simpleGraph_adjSpectralRadius_eq_zero_of_subsingleton G
    rw [networkAdjSpectralRadius_eq_zero_of_subsingleton H, hG0, hmax0]
    simp
  · have hε : 0 ≤ ε := nonneg_of_isLaplacianSparsifier hG hsp
    have hpos : 0 < G.adjSpectralRadius := adjSpectralRadius_pos hG
    have hhi := adjSpectralRadius_le_one_sub_add_two_maxDegree hsp
    have hlo := adjSpectralRadius_ge_one_sub_gamma hG hsp
    have hident : G.adjSpectralRadius * (1 - ε * eigenvectorDegreeGamma G) =
        G.adjSpectralRadius + ε * G.adjSpectralRadius - 2 * ε * eigenvectorDegreeAlpha G := by
      rw [eigenvectorDegreeGamma_def]
      field_simp [hpos.ne']
      ring
    have hα : eigenvectorDegreeAlpha G ≤ (maxDegreeNat G : ℝ) :=
      eigenvectorDegreeAlpha_le_maxDegreeNat G
    refine abs_le.mpr ⟨?_, ?_⟩
    · nlinarith
    · linarith

/-- Nonnegativity of $\lambda_1(A_G)$ yields $\varepsilon (2\Delta(G) - \lambda_1(A_G)) \le
2 \varepsilon \Delta(G)$ for any $(1 \pm \varepsilon)$-Laplacian sparsifier of a connected graph. -/
theorem mul_two_maxDegree_sub_adjSpectralRadius_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {H : ResistorNetwork V} {ε : ℝ} (hsp : IsLaplacianSparsifier G H ε) :
    ε * (2 * (maxDegreeNat G : ℝ) - G.adjSpectralRadius) ≤ 2 * ε * (maxDegreeNat G : ℝ) := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · obtain ⟨hG0, hmax0⟩ := simpleGraph_adjSpectralRadius_eq_zero_of_subsingleton G
    rw [hG0, hmax0]
    simp
  · have hε : 0 ≤ ε := nonneg_of_isLaplacianSparsifier hG hsp
    have hnn : 0 ≤ G.adjSpectralRadius := G.adjSpectralRadius_nonneg
    nlinarith

/-- **Deterministic absolute bound ($2\varepsilon\Delta$ form)**: for any connected finite simple
graph `G` and any $(1 \pm \varepsilon)$-Laplacian sparsifier `H` of `G`,
$|\lambda_1(A_H) - \lambda_1(A_G)| \le 2 \varepsilon \Delta(G)$. -/
theorem abs_adjSpectralRadius_sub_le_two_maxDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {H : ResistorNetwork V} {ε : ℝ} (hsp : IsLaplacianSparsifier G H ε) :
    |networkAdjSpectralRadius H - G.adjSpectralRadius| ≤ 2 * ε * (maxDegreeNat G : ℝ) :=
  (abs_adjSpectralRadius_sub_le_two_maxDegree_sub hG hsp).trans
    (mul_two_maxDegree_sub_adjSpectralRadius_le hG hsp)

/-- **Classical star-subgraph lower bound** $\sqrt{\Delta(G)} \le \lambda_1(A_G)$ for every finite
simple graph `G`. -/
theorem sqrt_maxDegreeNat_le_adjSpectralRadius (G : SimpleGraph V) [DecidableRel G.Adj] :
    Real.sqrt (maxDegreeNat G : ℝ) ≤ G.adjSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [maxDegreeNat_eq, G.maxDegree_of_subsingleton, Nat.cast_zero, Real.sqrt_zero]
    exact G.adjSpectralRadius_nonneg
  · set Δ := maxDegreeNat G
    rcases Nat.eq_zero_or_pos Δ with hΔ0 | hΔ_pos
    · rw [hΔ0, Nat.cast_zero, Real.sqrt_zero]
      exact G.adjSpectralRadius_nonneg
    · classical
      obtain ⟨v₀, hv₀⟩ := G.exists_maximal_degree_vertex
      have hdeg_v₀ : G.degree v₀ = Δ := by rw [← hv₀, ← maxDegreeNat_eq]
      have hΔ_real_pos : 0 < (Δ : ℝ) := Nat.cast_pos.mpr hΔ_pos
      let x : V → ℝ := fun u ↦ if u = v₀ then Real.sqrt (Δ : ℝ) else if G.Adj v₀ u then 1 else 0
      have hx_nn : ∀ u : V, 0 ≤ x u := fun u ↦ by
        dsimp [x]
        split_ifs
        · exact Real.sqrt_nonneg _
        · exact zero_le_one
        · exact le_rfl
      have hx_sq : ∀ u : V, x u * x u =
          (if u = v₀ then (Δ : ℝ) else 0) + (if G.Adj v₀ u then (1 : ℝ) else 0) := fun u ↦ by
        by_cases hu : u = v₀
        · subst hu
          simp [x, Real.mul_self_sqrt hΔ_real_pos.le]
        · by_cases hadj : G.Adj v₀ u <;> simp [x, hu, hadj]
      have hdeg_sum : ∑ u : V, (if G.Adj v₀ u then (1 : ℝ) else 0) = (Δ : ℝ) := by
        rw [← hdeg_v₀, G.degree_eq_sum_if_adj]
      have hxx : x ⬝ᵥ x = 2 * (Δ : ℝ) := by
        simp only [dotProduct, hx_sq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, hdeg_sum]
        ring
      have hx_ne : x ≠ 0 := fun h0 ↦ by
        rw [h0, zero_dotProduct] at hxx
        linarith
      refine G.le_adjSpectralRadius_of_dotProduct_mulVec hx_ne ?_
      have hterm_le : ∀ i j : V,
          (if i = v₀ ∧ G.Adj v₀ j then Real.sqrt (Δ : ℝ) else 0) +
              (if j = v₀ ∧ G.Adj v₀ i then Real.sqrt (Δ : ℝ) else 0) ≤
            x i * (G.adjMatrix ℝ i j * x j) := fun i j ↦ by
        by_cases h1 : i = v₀ ∧ G.Adj v₀ j
        · rcases h1 with ⟨rfl, hadj⟩
          have hj : j ≠ i := (G.ne_of_adj hadj).symm
          simp [x, hadj, hj, SimpleGraph.adjMatrix_apply]
        · by_cases h2 : j = v₀ ∧ G.Adj v₀ i
          · rcases h2 with ⟨rfl, hadj⟩
            have hi : i ≠ j := (G.ne_of_adj hadj).symm
            simp [x, hadj, hadj.symm, hi, SimpleGraph.adjMatrix_apply]
          · simp only [h1, h2, ↓reduceIte, add_zero]
            have hadj_nn : 0 ≤ G.adjMatrix ℝ i j := by
              simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
            exact mul_nonneg (hx_nn i) (mul_nonneg hadj_nn (hx_nn j))
      have hsum1 : ∑ i : V, ∑ j : V,
          (if i = v₀ ∧ G.Adj v₀ j then Real.sqrt (Δ : ℝ) else 0) =
            (Δ : ℝ) * Real.sqrt (Δ : ℝ) := by
        have hrow : ∀ i : V,
            (∑ j : V, if i = v₀ ∧ G.Adj v₀ j then Real.sqrt (Δ : ℝ) else 0) =
              if i = v₀ then ∑ j : V, (if G.Adj v₀ j then (1 : ℝ) else 0) * Real.sqrt (Δ : ℝ)
              else 0 := fun i ↦ by
          by_cases hi : i = v₀
          · subst hi; simp
          · simp [hi]
        simp_rw [hrow, ← Finset.sum_mul, hdeg_sum]
        simp
      have hsum2 : ∑ i : V, ∑ j : V,
          (if j = v₀ ∧ G.Adj v₀ i then Real.sqrt (Δ : ℝ) else 0) =
            (Δ : ℝ) * Real.sqrt (Δ : ℝ) := by
        rw [Finset.sum_comm]
        simpa only [and_comm] using hsum1
      calc Real.sqrt (Δ : ℝ) * (x ⬝ᵥ x)
          = (Δ : ℝ) * Real.sqrt (Δ : ℝ) + (Δ : ℝ) * Real.sqrt (Δ : ℝ) := by rw [hxx]; ring
        _ = (∑ i : V, ∑ j : V, (if i = v₀ ∧ G.Adj v₀ j then Real.sqrt (Δ : ℝ) else 0)) +
              ∑ i : V, ∑ j : V, (if j = v₀ ∧ G.Adj v₀ i then Real.sqrt (Δ : ℝ) else 0) := by
              rw [hsum1, hsum2]
        _ = ∑ i : V, ∑ j : V,
              ((if i = v₀ ∧ G.Adj v₀ j then Real.sqrt (Δ : ℝ) else 0) +
                (if j = v₀ ∧ G.Adj v₀ i then Real.sqrt (Δ : ℝ) else 0)) := by
              simp_rw [← Finset.sum_add_distrib]
        _ ≤ ∑ i : V, ∑ j : V, x i * (G.adjMatrix ℝ i j * x j) :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le i j
        _ = x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
              simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]

/-- **Deterministic relative distortion bound**: for any connected graph `G` on at least two
vertices and any $(1 \pm \varepsilon)$-Laplacian sparsifier `H` of `G`,
$$\frac{|\lambda_1(A_H) - \lambda_1(A_G)|}{\lambda_1(A_G)}
  \le \varepsilon \left(\frac{2\Delta(G)}{\lambda_1(A_G)} - 1\right)
  \le \varepsilon \left(2\sqrt{\Delta(G)} - 1\right).$$ -/
theorem abs_adjSpectralRadius_sub_div_le [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {H : ResistorNetwork V} {ε : ℝ}
    (hsp : IsLaplacianSparsifier G H ε) :
    |networkAdjSpectralRadius H - G.adjSpectralRadius| / G.adjSpectralRadius ≤
        ε * (2 * (maxDegreeNat G : ℝ) / G.adjSpectralRadius - 1) ∧
      ε * (2 * (maxDegreeNat G : ℝ) / G.adjSpectralRadius - 1) ≤
        ε * (2 * Real.sqrt (maxDegreeNat G : ℝ) - 1) := by
  have hpos : 0 < G.adjSpectralRadius := adjSpectralRadius_pos hG
  have hε : 0 ≤ ε := nonneg_of_isLaplacianSparsifier hG hsp
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hpos]
    have habs := abs_adjSpectralRadius_sub_le_two_maxDegree_sub hG hsp
    have hrhs : ε * (2 * (maxDegreeNat G : ℝ) / G.adjSpectralRadius - 1) * G.adjSpectralRadius =
        ε * (2 * (maxDegreeNat G : ℝ) - G.adjSpectralRadius) := by
      field_simp [hpos.ne']
    rwa [hrhs]
  · refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ 1) hε
    rw [div_le_iff₀ hpos]
    have hsqrt_le : Real.sqrt (maxDegreeNat G : ℝ) ≤ G.adjSpectralRadius :=
      sqrt_maxDegreeNat_le_adjSpectralRadius G
    have hsqrt_nn : 0 ≤ 2 * Real.sqrt (maxDegreeNat G : ℝ) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    calc 2 * (maxDegreeNat G : ℝ)
        = (2 * Real.sqrt (maxDegreeNat G : ℝ)) * Real.sqrt (maxDegreeNat G : ℝ) := by
          rw [mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
      _ ≤ (2 * Real.sqrt (maxDegreeNat G : ℝ)) * G.adjSpectralRadius :=
          mul_le_mul_of_nonneg_left hsqrt_le hsqrt_nn

end DeterministicSpectralBounds

/-! ### 3. NIMFA Epidemic Threshold Preservation and Effective-Resistance Jensen Bias -/

/-- Mean-field ($N$-intertwined NIMFA) epidemic threshold
$\tau_{\mathrm{mf}}(G) = 1 / \lambda_1(A_G)$ of a finite simple graph `G`. -/
noncomputable def nimfaThreshold {V : Type*} [Fintype V] (G : SimpleGraph V) : ℝ :=
  let _ := Classical.decRel G.Adj; 1 / G.adjSpectralRadius

theorem nimfaThreshold_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    nimfaThreshold G = 1 / G.adjSpectralRadius := by
  dsimp [nimfaThreshold]
  rw [SimpleGraph.adjSpectralRadius_congr]

/-- Mean-field ($N$-intertwined NIMFA) epidemic threshold
$\tau_{\mathrm{mf}}(H) = 1 / \lambda_1(A_H)$ of a finite resistor network `H`. -/
noncomputable def networkNimfaThreshold {V : Type*} [Fintype V] (H : ResistorNetwork V) : ℝ :=
  1 / networkAdjSpectralRadius H

theorem networkNimfaThreshold_def {V : Type*} [Fintype V] (H : ResistorNetwork V) :
    networkNimfaThreshold H = 1 / networkAdjSpectralRadius H := by rfl

section EpidemicAndJensen

variable {V : Type*} [Fintype V]

/-- Under the relative threshold condition $\varepsilon (2\Delta(G) / \lambda_1(A_G) - 1) < 1$,
the $\gamma$-factor $1 - \varepsilon \gamma(G)$ is strictly positive. -/
theorem one_sub_mul_eigenvectorDegreeGamma_pos [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {H : ResistorNetwork V} {ε : ℝ}
    (hsp : IsLaplacianSparsifier G H ε)
    (hε : ε * (2 * (maxDegreeNat G : ℝ) / G.adjSpectralRadius - 1) < 1) :
    0 < 1 - ε * eigenvectorDegreeGamma G := by
  have hε0 : 0 ≤ ε := nonneg_of_isLaplacianSparsifier hG hsp
  have hγ_le : ε * eigenvectorDegreeGamma G ≤
      ε * (2 * (maxDegreeNat G : ℝ) / G.adjSpectralRadius - 1) :=
    mul_le_mul_of_nonneg_left (eigenvectorDegreeGamma_le G) hε0
  linarith

/-- Under the relative threshold condition $\varepsilon (2\Delta(G) / \lambda_1(A_G) - 1) < 1$,
any $(1 \pm \varepsilon)$-Laplacian sparsifier `H` of a connected graph on at least two vertices has
strictly positive adjacency spectral radius $\lambda_1(A_H) > 0$. -/
theorem adjSpectralRadius_pos_of_isLaplacianSparsifier [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {H : ResistorNetwork V} {ε : ℝ}
    (hsp : IsLaplacianSparsifier G H ε)
    (hε : ε * (2 * (maxDegreeNat G : ℝ) / G.adjSpectralRadius - 1) < 1) :
    0 < networkAdjSpectralRadius H :=
  (mul_pos (adjSpectralRadius_pos hG)
    (one_sub_mul_eigenvectorDegreeGamma_pos hG hsp hε)).trans_le
    (adjSpectralRadius_ge_one_sub_gamma hG hsp)

/-- **NIMFA epidemic threshold preservation**: for any connected graph `G` on at least two vertices
and any $(1 \pm \varepsilon)$-Laplacian sparsifier `H` of `G` with
$\varepsilon (2\Delta(G) / \lambda_1(A_G) - 1) < 1$,
$$\frac{1}{1 + \varepsilon (2\Delta(G) / \lambda_1(A_G) - 1)}
  \le \frac{\tau_{\mathrm{mf}}(H)}{\tau_{\mathrm{mf}}(G)}
  \le \frac{1}{1 - \varepsilon \gamma(G)}.$$ -/
theorem nimfaThreshold_ratio_bounds [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {H : ResistorNetwork V} {ε : ℝ} (hsp : IsLaplacianSparsifier G H ε)
    (hε : ε * (2 * (maxDegreeNat G : ℝ) / G.adjSpectralRadius - 1) < 1) :
    1 / (1 + ε * (2 * (maxDegreeNat G : ℝ) / G.adjSpectralRadius - 1)) ≤
        networkNimfaThreshold H / nimfaThreshold G ∧
      networkNimfaThreshold H / nimfaThreshold G ≤ 1 / (1 - ε * eigenvectorDegreeGamma G) := by
  have hG_pos : 0 < G.adjSpectralRadius := adjSpectralRadius_pos hG
  have hH_pos : 0 < networkAdjSpectralRadius H :=
    adjSpectralRadius_pos_of_isLaplacianSparsifier hG hsp hε
  have h1_pos : 0 < 1 - ε * eigenvectorDegreeGamma G :=
    one_sub_mul_eigenvectorDegreeGamma_pos hG hsp hε
  have hε0 : 0 ≤ ε := nonneg_of_isLaplacianSparsifier hG hsp
  have hγ1 : 0 ≤ 2 * (maxDegreeNat G : ℝ) / G.adjSpectralRadius - 1 := by
    have h1 := one_le_eigenvectorDegreeGamma hG
    have h2 := eigenvectorDegreeGamma_le G
    linarith
  have hden_pos : 0 < 1 + ε * (2 * (maxDegreeNat G : ℝ) / G.adjSpectralRadius - 1) := by
    nlinarith
  have hratio : networkNimfaThreshold H / nimfaThreshold G =
      G.adjSpectralRadius / networkAdjSpectralRadius H := by
    rw [networkNimfaThreshold_def, nimfaThreshold_def]
    field_simp [hG_pos.ne', hH_pos.ne']
  rw [hratio]
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hden_pos hH_pos, one_mul]
    have hhi := adjSpectralRadius_le_one_sub_add_two_maxDegree hsp
    have hrhs : G.adjSpectralRadius *
        (1 + ε * (2 * (maxDegreeNat G : ℝ) / G.adjSpectralRadius - 1)) =
        (1 - ε) * G.adjSpectralRadius + 2 * ε * (maxDegreeNat G : ℝ) := by
      field_simp [hG_pos.ne']
      ring
    linarith
  · rw [div_le_div_iff₀ hH_pos h1_pos, one_mul]
    exact adjSpectralRadius_ge_one_sub_gamma hG hsp

/-- **Positive Jensen bias of Spielman–Srivastava sparsification**: for any connected graph `G` on
at least two vertices and positive sample budget $q > 0$,
$\lambda_1(A_G) \le \mathbb{E}[\lambda_1(A_{H(\omega)})]$. -/
theorem adjSpectralRadius_le_integral_ssSparsifier [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {q : ℕ} (hq : 0 < q) :
    G.adjSpectralRadius ≤
      ∫ ω, networkAdjSpectralRadius (ssSparsifier hG ω) ∂(ssSampleMeasure hG q) := by
  let v₁ : V → ℝ := perronVec G
  have hv1 : v₁ ⬝ᵥ v₁ = 1 := perronVec_dotProduct_self hG
  have hpt : ∀ ω : Fin q → GraphEdge G,
      v₁ ⬝ᵥ networkAdjMatrix (ssSparsifier hG ω) *ᵥ v₁ ≤
        networkAdjSpectralRadius (ssSparsifier hG ω) := fun ω ↦ by
    simpa only [hv1, mul_one] using
      dotProduct_networkAdjMatrix_mulVec_le_networkAdjSpectralRadius (ssSparsifier hG ω) v₁
  have hint_le :
      ∫ ω, (v₁ ⬝ᵥ networkAdjMatrix (ssSparsifier hG ω) *ᵥ v₁) ∂(ssSampleMeasure hG q) ≤
        ∫ ω, networkAdjSpectralRadius (ssSparsifier hG ω) ∂(ssSampleMeasure hG q) :=
    integral_mono Integrable.of_finite Integrable.of_finite hpt
  have hexp : ∀ ω : Fin q → GraphEdge G,
      v₁ ⬝ᵥ networkAdjMatrix (ssSparsifier hG ω) *ᵥ v₁ =
        ∑ i : V, ∑ j : V, (v₁ i * v₁ j) * (ssSparsifier hG ω).conductance i j := fun ω ↦ by
    simp only [dotProduct, Matrix.mulVec, networkAdjMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_eq :
      ∫ ω, (v₁ ⬝ᵥ networkAdjMatrix (ssSparsifier hG ω) *ᵥ v₁) ∂(ssSampleMeasure hG q) =
        G.adjSpectralRadius := by
    simp_rw [hexp]
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    have hrow : ∀ i : V,
        ∫ ω, (∑ j : V, (v₁ i * v₁ j) * (ssSparsifier hG ω).conductance i j)
            ∂(ssSampleMeasure hG q) =
          ∑ j : V, (v₁ i * v₁ j) * adjMatrixReal G i j := fun i ↦ by
      rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, integral_ssSparsifier_conductance hG hq i j]
    simp_rw [hrow]
    have hAG : (∑ i : V, ∑ j : V, (v₁ i * v₁ j) * adjMatrixReal G i j) =
        v₁ ⬝ᵥ adjMatrixReal G *ᵥ v₁ := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hAG, adjMatrixReal_mulVec_perronVec hG, dotProduct_smul, smul_eq_mul, hv1, mul_one]
  rwa [hint_eq] at hint_le

end EpidemicAndJensen

/-! ### 4. Sharp Perron–Frobenius Bounds for Reweighting and Trees -/

section ReweightingSparsifiers

variable {V : Type*} [Fintype V]

/-- A resistor network `H` is a $(1 \pm \varepsilon)$-reweighting sparsifier of `G` if `H` is a
$(1 \pm \varepsilon)$-Laplacian sparsifier of `G` whose conductance on every edge of `G` lies in
$[1 - \varepsilon, 1 + \varepsilon]$. -/
def IsReweightingSparsifier (G : SimpleGraph V) (H : ResistorNetwork V) (ε : ℝ) : Prop :=
  IsLaplacianSparsifier G H ε ∧
    ∀ u v, G.Adj u v → 1 - ε ≤ H.conductance u v ∧ H.conductance u v ≤ 1 + ε

theorem isReweightingSparsifier_def (G : SimpleGraph V) (H : ResistorNetwork V) (ε : ℝ) :
    IsReweightingSparsifier G H ε ↔ IsLaplacianSparsifier G H ε ∧
      ∀ u v, G.Adj u v → 1 - ε ≤ H.conductance u v ∧ H.conductance u v ≤ 1 + ε := Iff.rfl

@[simp, grind =] theorem isReweightingSparsifier_iff (G : SimpleGraph V) (H : ResistorNetwork V)
    (ε : ℝ) : IsReweightingSparsifier G H ε ↔ IsLaplacianSparsifier G H ε ∧
      ∀ u v, G.Adj u v → 1 - ε ≤ H.conductance u v ∧ H.conductance u v ≤ 1 + ε := Iff.rfl

private lemma isLaplacianSparsifier_of_per_edge_bounds {G : SimpleGraph V}
    {H : ResistorNetwork V} (hsupp : ∀ u v, ¬ G.Adj u v → H.conductance u v = 0) {ε : ℝ}
    (hw : ∀ u v, G.Adj u v → 1 - ε ≤ H.conductance u v ∧ H.conductance u v ≤ 1 + ε) :
    IsLaplacianSparsifier G H ε := by
  rw [isLaplacianSparsifier_iff_dotProduct]
  refine ⟨hsupp, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [← resistorNetwork_one_networkLapMatrix,
      dotProduct_networkLapMatrix_mulVec (G.resistorNetwork 1),
      dotProduct_networkLapMatrix_mulVec H,
      ← mul_assoc, mul_comm (1 - ε) (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ ?_)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases hadj : G.Adj u v
    · simp [resistorNetwork_one_conductance_of_adj hadj, (hw u v hadj).1]
    · simp [resistorNetwork_one_conductance_of_not_adj hadj, hsupp u v hadj]
  · rw [← resistorNetwork_one_networkLapMatrix,
      dotProduct_networkLapMatrix_mulVec (G.resistorNetwork 1),
      dotProduct_networkLapMatrix_mulVec H,
      ← mul_assoc, mul_comm (1 + ε) (1 / 2 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases hadj : G.Adj u v
    · simp [resistorNetwork_one_conductance_of_adj hadj, (hw u v hadj).2]
    · simp [resistorNetwork_one_conductance_of_not_adj hadj, hsupp u v hadj]

/-- Uniformly scaling all edges of `G` by $c \ge 0$ with $c \in [1 - \varepsilon, 1 + \varepsilon]$
produces a $(1 \pm \varepsilon)$-Laplacian sparsifier of `G`. -/
theorem isLaplacianSparsifier_scale_resistorNetwork_one (G : SimpleGraph V) {c ε : ℝ} (hc : 0 ≤ c)
    (hlo : 1 - ε ≤ c) (hhi : c ≤ 1 + ε) :
    IsLaplacianSparsifier G ((G.resistorNetwork 1).scale c hc) ε :=
  isLaplacianSparsifier_of_per_edge_bounds
    (fun _ _ hnadj ↦ scale_resistorNetwork_one_conductance_of_not_adj hc hnadj)
    (fun _ _ hadj ↦ by
      rw [scale_resistorNetwork_one_conductance_of_adj hc hadj]; exact ⟨hlo, hhi⟩)

/-- Uniformly scaling all edges of `G` by $c \ge 0$ with $c \in [1 - \varepsilon, 1 + \varepsilon]$
produces a $(1 \pm \varepsilon)$-reweighting sparsifier of `G`. -/
theorem isReweightingSparsifier_scale_resistorNetwork_one (G : SimpleGraph V) {c ε : ℝ} (hc : 0 ≤ c)
    (hlo : 1 - ε ≤ c) (hhi : c ≤ 1 + ε) :
    IsReweightingSparsifier G ((G.resistorNetwork 1).scale c hc) ε :=
  ⟨isLaplacianSparsifier_scale_resistorNetwork_one G hc hlo hhi, fun _ _ hadj ↦ by
    rw [scale_resistorNetwork_one_conductance_of_adj hc hadj]; exact ⟨hlo, hhi⟩⟩

/-- **Sharp Perron–Frobenius two-sided bound** for $(1 \pm \varepsilon)$-reweighting sparsifiers of
connected graphs: $(1 - \varepsilon) \lambda_1(A_G) \le \lambda_1(A_H) \le
(1 + \varepsilon) \lambda_1(A_G)$. -/
theorem adjSpectralRadius_bounds_of_isReweightingSparsifier {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {H : ResistorNetwork V} {ε : ℝ}
    (hrew : IsReweightingSparsifier G H ε) :
    (1 - ε) * G.adjSpectralRadius ≤ networkAdjSpectralRadius H ∧
      networkAdjSpectralRadius H ≤ (1 + ε) * G.adjSpectralRadius := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · rw [(simpleGraph_adjSpectralRadius_eq_zero_of_subsingleton G).1,
      networkAdjSpectralRadius_eq_zero_of_subsingleton H, mul_zero, mul_zero]
    exact ⟨le_rfl, le_rfl⟩
  · have hε0 : 0 ≤ ε := nonneg_of_isLaplacianSparsifier hG hrew.1
    have hsupp := ((isLaplacianSparsifier_iff G H ε).mp hrew.1).1
    have hc_hi : 0 ≤ 1 + ε := by linarith
    have hupper : networkAdjSpectralRadius H ≤ (1 + ε) * G.adjSpectralRadius := by
      rw [← scale_resistorNetwork_one_networkAdjSpectralRadius (1 + ε) hc_hi G]
      refine networkAdjSpectralRadius_mono_of_conductance_le fun u v ↦ ?_
      by_cases hadj : G.Adj u v
      · rw [scale_resistorNetwork_one_conductance_of_adj hc_hi hadj]
        exact (hrew.2 u v hadj).2
      · rw [hsupp u v hadj, scale_resistorNetwork_one_conductance_of_not_adj hc_hi hadj]
    refine ⟨?_, hupper⟩
    by_cases hε1 : ε ≤ 1
    · have hc_lo : 0 ≤ 1 - ε := by linarith
      rw [← scale_resistorNetwork_one_networkAdjSpectralRadius (1 - ε) hc_lo G]
      refine networkAdjSpectralRadius_mono_of_conductance_le fun u v ↦ ?_
      by_cases hadj : G.Adj u v
      · rw [scale_resistorNetwork_one_conductance_of_adj hc_lo hadj]
        exact (hrew.2 u v hadj).1
      · rw [hsupp u v hadj, scale_resistorNetwork_one_conductance_of_not_adj hc_lo hadj]
    · push Not at hε1
      have hneg : (1 - ε) * G.adjSpectralRadius ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) G.adjSpectralRadius_nonneg
      exact hneg.trans (networkAdjSpectralRadius_nonneg H)

/-- **Sharp Perron–Frobenius absolute distortion bound** for $(1 \pm \varepsilon)$-reweighting
sparsifiers of connected graphs: $|\lambda_1(A_H) - \lambda_1(A_G)| \le
\varepsilon \lambda_1(A_G)$. -/
theorem abs_adjSpectralRadius_sub_le_of_isReweightingSparsifier {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {H : ResistorNetwork V} {ε : ℝ}
    (hrew : IsReweightingSparsifier G H ε) :
    |networkAdjSpectralRadius H - G.adjSpectralRadius| ≤ ε * G.adjSpectralRadius := by
  obtain ⟨hlo, hhi⟩ := adjSpectralRadius_bounds_of_isReweightingSparsifier hG hrew
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end ReweightingSparsifiers

private noncomputable def treeCutVec {V : Type*} (T : SimpleGraph V) (u₀ v₀ : V) : V → ℝ :=
  fun a ↦
    let _ := Classical.propDecidable ((T.deleteEdges {s(u₀, v₀)}).Reachable u₀ a)
    if (T.deleteEdges {s(u₀, v₀)}).Reachable u₀ a then 1 else 0

section TreeSparsifiers

variable {V : Type*} [Fintype V]

private lemma dotProduct_lapMatrix_treeCutVec {T : SimpleGraph V} (hT : T.IsTree) {u₀ v₀ : V}
    (hadj : T.Adj u₀ v₀) {W : ResistorNetwork V}
    (hsupp : ∀ u v, ¬ T.Adj u v → W.conductance u v = 0) :
    treeCutVec T u₀ v₀ ⬝ᵥ networkLapMatrix W *ᵥ treeCutVec T u₀ v₀ = W.conductance u₀ v₀ := by
  classical
  let G' : SimpleGraph V := T.deleteEdges {s(u₀, v₀)}
  let x : V → ℝ := treeCutVec T u₀ v₀
  have hx_apply : ∀ a : V, x a = if G'.Reachable u₀ a then 1 else 0 := fun a ↦ by
    dsimp [x, treeCutVec, G']
    split_ifs <;> rfl
  have hbr : ¬ G'.Reachable u₀ v₀ :=
    SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadj)
  have hxu : x u₀ = 1 := by rw [hx_apply]; simp [SimpleGraph.Reachable.rfl]
  have hxv : x v₀ = 0 := by rw [hx_apply]; simp [hbr]
  have huv_ne : u₀ ≠ v₀ := T.ne_of_adj hadj
  have hterm : ∀ a b : V, W.conductance a b * (x a - x b) ^ 2 =
      if (a = u₀ ∧ b = v₀) ∨ (a = v₀ ∧ b = u₀) then W.conductance u₀ v₀ else 0 := fun a b ↦ by
    by_cases hp : (a = u₀ ∧ b = v₀) ∨ (a = v₀ ∧ b = u₀)
    · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hxu, hxv]
      · simp [hxu, hxv, W.conductance_symm a b]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
      by_cases hab : T.Adj a b
      · have hne_edge : s(a, b) ≠ s(u₀, v₀) := fun heq ↦ hp (Sym2.eq_iff.mp heq)
        have hab' : G'.Adj a b := SimpleGraph.deleteEdges_adj.mpr ⟨hab, hne_edge⟩
        have hreach_iff : G'.Reachable u₀ a ↔ G'.Reachable u₀ b :=
          ⟨fun h ↦ h.trans hab'.reachable, fun h ↦ h.trans hab'.reachable.symm⟩
        have hx_eq : x a = x b := by rw [hx_apply, hx_apply]; simp only [hreach_iff]
        rw [hx_eq, sub_self, zero_pow two_ne_zero, mul_zero]
      · rw [hsupp a b hab, zero_mul]
  rw [dotProduct_networkLapMatrix_mulVec W]
  change (1 / 2 : ℝ) * ∑ a : V, ∑ b : V, W.conductance a b * (x a - x b) ^ 2 = W.conductance u₀ v₀
  simp_rw [hterm]
  let S : Finset (V × V) := {(u₀, v₀), (v₀, u₀)}
  have hsum : (∑ a : V, ∑ b : V,
      if (a = u₀ ∧ b = v₀) ∨ (a = v₀ ∧ b = u₀) then W.conductance u₀ v₀ else 0) =
      2 * W.conductance u₀ v₀ := by
    rw [← Finset.sum_product']
    have hfilt : (Finset.univ ×ˢ Finset.univ).filter
        (fun p : V × V ↦ (p.1 = u₀ ∧ p.2 = v₀) ∨ (p.1 = v₀ ∧ p.2 = u₀)) = S := by
      ext ⟨a, b⟩
      simp [S, Prod.mk.injEq]
    rw [← Finset.sum_filter, hfilt,
      Finset.sum_pair (fun h ↦ huv_ne (Prod.mk.inj h).1)]
    ring
  rw [hsum]
  ring

/-- **Equivalence of Laplacian sparsification and per-edge reweighting on trees**: for any tree `T`
and any resistor network `H` supported on `T`, the two-sided Loewner Laplacian bound
$(1 - \varepsilon) L_T \preceq L_H \preceq (1 + \varepsilon) L_T$ holds if and only if every edge
of `T` has conductance in $[1 - \varepsilon, 1 + \varepsilon]$. -/
theorem isTree_isLaplacianSparsifier_iff {T : SimpleGraph V} (hT : T.IsTree)
    {H : ResistorNetwork V} (hsupp : ∀ u v, ¬ T.Adj u v → H.conductance u v = 0) (ε : ℝ) :
    ((1 - ε) • lapMatrixReal T ≤ networkLapMatrix H ∧
        networkLapMatrix H ≤ (1 + ε) • lapMatrixReal T) ↔
      ∀ u v, T.Adj u v → 1 - ε ≤ H.conductance u v ∧ H.conductance u v ≤ 1 + ε := by
  refine ⟨fun hL u₀ v₀ hadj ↦ ?_,
    fun hw ↦ ((isLaplacianSparsifier_iff T H ε).mp
      (isLaplacianSparsifier_of_per_edge_bounds hsupp hw)).2⟩
  have hsp : IsLaplacianSparsifier T H ε := (isLaplacianSparsifier_iff T H ε).mpr ⟨hsupp, hL⟩
  obtain ⟨_, hlo, hhi⟩ := (isLaplacianSparsifier_iff_dotProduct T H ε).mp hsp
  let x : V → ℝ := treeCutVec T u₀ v₀
  have hxH : x ⬝ᵥ networkLapMatrix H *ᵥ x = H.conductance u₀ v₀ :=
    dotProduct_lapMatrix_treeCutVec hT hadj hsupp
  have hxT : x ⬝ᵥ lapMatrixReal T *ᵥ x = 1 := by
    rw [← resistorNetwork_one_networkLapMatrix]
    exact (dotProduct_lapMatrix_treeCutVec hT hadj
      (fun _ _ hnadj ↦ resistorNetwork_one_conductance_of_not_adj hnadj)).trans
      (resistorNetwork_one_conductance_of_adj hadj)
  have h1 := hlo x
  have h2 := hhi x
  rw [hxH, hxT, mul_one] at h1 h2
  exact ⟨h1, h2⟩

/-- On any tree `T`, `IsLaplacianSparsifier T H ε` is equivalent to
`IsReweightingSparsifier T H ε`. -/
theorem isTree_isLaplacianSparsifier_iff_isReweightingSparsifier {T : SimpleGraph V}
    (hT : T.IsTree) {H : ResistorNetwork V} {ε : ℝ} :
    IsLaplacianSparsifier T H ε ↔ IsReweightingSparsifier T H ε :=
  ⟨fun hsp ↦ by
    obtain ⟨hsupp, hL⟩ := (isLaplacianSparsifier_iff T H ε).mp hsp
    exact ⟨hsp, (isTree_isLaplacianSparsifier_iff hT hsupp ε).mp hL⟩,
   fun hrew ↦ hrew.1⟩

/-- Every $(1 \pm \varepsilon)$-Laplacian sparsifier of a tree `T` with $\varepsilon < 1$ retains
all edges of `T` with strictly positive conductance. -/
theorem conductance_pos_of_isTree_isLaplacianSparsifier {T : SimpleGraph V} (hT : T.IsTree)
    {H : ResistorNetwork V} {ε : ℝ} (hsp : IsLaplacianSparsifier T H ε) (hε : ε < 1) {u v : V}
    (hadj : T.Adj u v) : 0 < H.conductance u v := by
  have hlo := (((isTree_isLaplacianSparsifier_iff_isReweightingSparsifier hT).mp hsp).2 u v hadj).1
  linarith

/-- **Sharp $\varepsilon$-relative distortion bound on trees**: for any tree `T` and any
$(1 \pm \varepsilon)$-Laplacian sparsifier `H` of `T`,
$|\lambda_1(A_H) - \lambda_1(A_T)| \le \varepsilon \lambda_1(A_T)$. -/
theorem abs_adjSpectralRadius_sub_le_of_isTree {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsTree) {H : ResistorNetwork V} {ε : ℝ} (hsp : IsLaplacianSparsifier T H ε) :
    |networkAdjSpectralRadius H - T.adjSpectralRadius| ≤ ε * T.adjSpectralRadius :=
  abs_adjSpectralRadius_sub_le_of_isReweightingSparsifier hT.connected
    ((isTree_isLaplacianSparsifier_iff_isReweightingSparsifier hT).mp hsp)

end TreeSparsifiers

/-! ### 5. Refined Deterministic Bound via Quadratic Decomposition -/

section RefinedDeterministic

variable {V : Type*} [Fintype V]

/-- Vector-weighted degree quadratic form $\alpha_w(G) = w^\top D_G w = \sum_v d_v(G) w_v^2$. -/
noncomputable def vecDegreeAlpha (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  w ⬝ᵥ degMatrixReal G *ᵥ w

theorem vecDegreeAlpha_def (G : SimpleGraph V) (w : V → ℝ) :
    vecDegreeAlpha G w = w ⬝ᵥ degMatrixReal G *ᵥ w := by rfl

theorem vecDegreeAlpha_eq_sum (G : SimpleGraph V) (w : V → ℝ) :
    vecDegreeAlpha G w = ∑ v : V, (degreeNat G v : ℝ) * w v ^ 2 :=
  dotProduct_degMatrixReal_mulVec G w

theorem vecDegreeAlpha_nonneg (G : SimpleGraph V) (w : V → ℝ) : 0 ≤ vecDegreeAlpha G w := by
  rw [vecDegreeAlpha_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

@[simp, grind =] theorem vecDegreeAlpha_perronVec_eq (G : SimpleGraph V) :
    vecDegreeAlpha G (perronVec G) = eigenvectorDegreeAlpha G := by
  rw [vecDegreeAlpha_def, eigenvectorDegreeAlpha_def]

/-- For any unit vector `w`, $\alpha_w(G) \le \Delta(G)$. -/
theorem vecDegreeAlpha_le_maxDegreeNat (G : SimpleGraph V) {w : V → ℝ} (hw1 : w ⬝ᵥ w = 1) :
    vecDegreeAlpha G w ≤ (maxDegreeNat G : ℝ) := by
  simpa only [vecDegreeAlpha_def, hw1, mul_one] using
    dotProduct_degMatrixReal_mulVec_le_maxDegreeNat G w

/-- **Delocalization bound on $\alpha_w(G)$**: if $\|w\|_\infty \le K / \sqrt{|V|}$ on a nonempty
finite vertex set, then $\alpha_w(G) \le K^2 \overline{d}(G) \le K^2 \Delta(G)$. -/
theorem vecDegreeAlpha_le_of_abs_le [Nonempty V] (G : SimpleGraph V) {w : V → ℝ} {K : ℝ}
    (hw : ∀ i : V, |w i| ≤ K / Real.sqrt (Fintype.card V : ℝ)) :
    vecDegreeAlpha G w ≤ K ^ 2 * ((∑ i : V, (degreeNat G i : ℝ)) / (Fintype.card V : ℝ)) ∧
      K ^ 2 * ((∑ i : V, (degreeNat G i : ℝ)) / (Fintype.card V : ℝ)) ≤
        K ^ 2 * (maxDegreeNat G : ℝ) := by
  have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsq : ∀ i : V, w i ^ 2 ≤ K ^ 2 / (Fintype.card V : ℝ) := fun i ↦ by
    have hm := pow_le_pow_left₀ (abs_nonneg (w i)) (hw i) 2
    rwa [sq_abs, div_pow, Real.sq_sqrt hn.le] at hm
  refine ⟨?_, ?_⟩
  · rw [vecDegreeAlpha_eq_sum]
    calc ∑ i : V, (degreeNat G i : ℝ) * w i ^ 2
        ≤ ∑ i : V, (degreeNat G i : ℝ) * (K ^ 2 / (Fintype.card V : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hsq i) (Nat.cast_nonneg _)
      _ = (∑ i : V, (degreeNat G i : ℝ)) * (K ^ 2 / (Fintype.card V : ℝ)) :=
          (Finset.sum_mul _ _ _).symm
      _ = K ^ 2 * ((∑ i : V, (degreeNat G i : ℝ)) / (Fintype.card V : ℝ)) := by ring
  · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
    rw [div_le_iff₀ hn]
    calc ∑ i : V, (degreeNat G i : ℝ)
        ≤ ∑ _i : V, (maxDegreeNat G : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Nat.cast_le.mpr (degreeNat_le_maxDegreeNat G i)
      _ = (maxDegreeNat G : ℝ) * (Fintype.card V : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- **Eigenvector-weighted deterministic upper bound**: for any $(1 \pm \varepsilon)$-Laplacian
sparsifier `H` of `G` and any unit eigenvector `w` of $A_H$ attaining $\lambda_1(A_H)$,
$\lambda_1(A_H) - \lambda_1(A_G) \le 2 \varepsilon \alpha_w(G)$. -/
theorem adjSpectralRadius_sub_le_two_mul_vecDegreeAlpha {G : SimpleGraph V} [DecidableRel G.Adj]
    {H : ResistorNetwork V} {ε : ℝ} (hsp : IsLaplacianSparsifier G H ε) {w : V → ℝ}
    (hw1 : w ⬝ᵥ w = 1) (hHw : networkAdjMatrix H *ᵥ w = networkAdjSpectralRadius H • w) :
    networkAdjSpectralRadius H - G.adjSpectralRadius ≤ 2 * ε * vecDegreeAlpha G w := by
  rcases Nat.eq_zero_or_pos (maxDegreeNat G) with hmax0 | hmax_pos
  · obtain ⟨hG0, hH0⟩ := zero_of_maxDegreeNat_eq_zero hmax0 hsp
    have hle := vecDegreeAlpha_le_maxDegreeNat G hw1
    rw [hmax0, Nat.cast_zero] at hle
    have hα0 : vecDegreeAlpha G w = 0 := le_antisymm hle (vecDegreeAlpha_nonneg G w)
    rw [hG0, hH0, hα0]
    simp
  · have hε0 : 0 ≤ ε := nonneg_of_isLaplacianSparsifier_of_maxDegree_pos hmax_pos hsp
    have hH_ray : networkAdjSpectralRadius H = w ⬝ᵥ networkAdjMatrix H *ᵥ w := by
      rw [hHw, dotProduct_smul, smul_eq_mul, hw1, mul_one]
    have hDH_hi : w ⬝ᵥ networkDegMatrix H *ᵥ w ≤ (1 + ε) * vecDegreeAlpha G w := by
      have hle := (real_symm_loewner_iff_dotProduct (isHermitian_networkDegMatrix H)
        (by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
            ← resistorNetwork_one_networkDegMatrix,
            (isHermitian_networkDegMatrix (G.resistorNetwork 1)).eq])).mp
        (degMatrix_bounds_of_isLaplacianSparsifier hsp).2 w
      simpa only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← vecDegreeAlpha_def] using hle
    by_cases hε1 : ε ≤ 1
    · have hLH_lo := ((isLaplacianSparsifier_iff_dotProduct G H ε).mp hsp).2.1 w
      rw [lapMatrixReal_def, Matrix.sub_mulVec, dotProduct_sub, ← vecDegreeAlpha_def,
        networkLapMatrix_eq_sub, Matrix.sub_mulVec, dotProduct_sub] at hLH_lo
      have hAG_le : w ⬝ᵥ adjMatrixReal G *ᵥ w ≤ G.adjSpectralRadius := by
        rw [adjMatrixReal_eq]
        simpa only [hw1, mul_one] using G.adjSpectralRadius_dotProduct_mulVec_le w
      have hrad_nn : 0 ≤ G.adjSpectralRadius := G.adjSpectralRadius_nonneg
      nlinarith
    · push Not at hε1
      have hAH_le_DH : w ⬝ᵥ networkAdjMatrix H *ᵥ w ≤ w ⬝ᵥ networkDegMatrix H *ᵥ w :=
        dotProduct_networkAdjMatrix_mulVec_le_networkDegMatrix H w
      have hα_nn : 0 ≤ vecDegreeAlpha G w := vecDegreeAlpha_nonneg G w
      have hrad_nn : 0 ≤ G.adjSpectralRadius := G.adjSpectralRadius_nonneg
      nlinarith

/-- **Eigenvector-weighted deterministic lower bound**: for any connected finite simple graph `G`
and any $(1 \pm \varepsilon)$-Laplacian sparsifier `H` of `G`,
$\lambda_1(A_G) - \lambda_1(A_H) \le 2 \varepsilon \alpha(G)$. -/
theorem adjSpectralRadius_sub_ge_neg_two_mul_eigenvectorDegreeAlpha {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {H : ResistorNetwork V} {ε : ℝ}
    (hsp : IsLaplacianSparsifier G H ε) :
    G.adjSpectralRadius - networkAdjSpectralRadius H ≤ 2 * ε * eigenvectorDegreeAlpha G := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · rw [(simpleGraph_adjSpectralRadius_eq_zero_of_subsingleton G).1,
      networkAdjSpectralRadius_eq_zero_of_subsingleton H]
    have hα0 : eigenvectorDegreeAlpha G = 0 := by
      have hle := eigenvectorDegreeAlpha_le_maxDegreeNat G
      rw [(simpleGraph_adjSpectralRadius_eq_zero_of_subsingleton G).2, Nat.cast_zero] at hle
      have hnn : 0 ≤ eigenvectorDegreeAlpha G := by
        rw [← vecDegreeAlpha_perronVec_eq]; exact vecDegreeAlpha_nonneg G _
      exact le_antisymm hle hnn
    simp [hα0]
  · have hε0 : 0 ≤ ε := nonneg_of_isLaplacianSparsifier hG hsp
    have hpos : 0 < G.adjSpectralRadius := adjSpectralRadius_pos hG
    have hlo := adjSpectralRadius_ge_one_sub_gamma hG hsp
    have hident : G.adjSpectralRadius * (1 - ε * eigenvectorDegreeGamma G) =
        G.adjSpectralRadius + ε * G.adjSpectralRadius - 2 * ε * eigenvectorDegreeAlpha G := by
      rw [eigenvectorDegreeGamma_def]
      field_simp [hpos.ne']
      ring
    nlinarith

/-- **Combined eigenvector-weighted deterministic bounds**: for any connected finite simple graph
`G`, $(1 \pm \varepsilon)$-Laplacian sparsifier `H` of `G`, and unit eigenvector `w` of $A_H$
attaining $\lambda_1(A_H)$,
$$\lambda_1(A_H) - \lambda_1(A_G) \le 2 \varepsilon \alpha_w(G) \quad \text{and} \quad
  \lambda_1(A_G) - \lambda_1(A_H) \le 2 \varepsilon \alpha(G).$$ -/
theorem eigenvector_weighted_deterministic_bounds {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {H : ResistorNetwork V} {ε : ℝ} (hsp : IsLaplacianSparsifier G H ε)
    {w : V → ℝ} (hw1 : w ⬝ᵥ w = 1)
    (hHw : networkAdjMatrix H *ᵥ w = networkAdjSpectralRadius H • w) :
    networkAdjSpectralRadius H - G.adjSpectralRadius ≤ 2 * ε * vecDegreeAlpha G w ∧
      G.adjSpectralRadius - networkAdjSpectralRadius H ≤ 2 * ε * eigenvectorDegreeAlpha G :=
  ⟨adjSpectralRadius_sub_le_two_mul_vecDegreeAlpha hsp hw1 hHw,
    adjSpectralRadius_sub_ge_neg_two_mul_eigenvectorDegreeAlpha hG hsp⟩

end RefinedDeterministic

/-! ### 6. Non-Degenerate Intended-Domain Witness (`pathGraph 3` Non-Uniform Tree Sparsifier) -/

section NonVacuityWitness

private noncomputable def pathThreeNonunifSparsifier : ResistorNetwork (Fin 3) where
  conductance i j :=
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (6 / 5 : ℝ)
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (4 / 5 : ℝ)
    else 0
  conductance_symm i j := by fin_cases i <;> fin_cases j <;> simp
  conductance_self i := by fin_cases i <;> simp
  conductance_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

private lemma isTree_pathGraph_three : (SimpleGraph.pathGraph 3).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.connected_pathGraph_add_one 2, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
    ← SimpleGraph.edgeFinset_card]
  decide

/-- Non-degenerate intended-domain witness on the non-regular 3-vertex tree `pathGraph 3`: there
exists a non-uniform resistor network `H` on `Fin 3` (`c_{01} \neq c_{12}`) that is a
$(1 \pm 1/5)$-reweighting and Laplacian sparsifier of `pathGraph 3` and satisfies the strict NIMFA
relative threshold condition $(1 / 5) (2 \Delta / \lambda_1 - 1) < 1$. -/
theorem exists_nonuniform_tree_isReweightingSparsifier_pathGraph_three :
    (SimpleGraph.pathGraph 3).IsTree ∧
      ∃ H : ResistorNetwork (Fin 3),
        H.conductance 0 1 ≠ H.conductance 1 2 ∧
        IsReweightingSparsifier (SimpleGraph.pathGraph 3) H (1 / 5) ∧
        (1 / 5 : ℝ) * (2 * (maxDegreeNat (SimpleGraph.pathGraph 3) : ℝ) /
          (SimpleGraph.pathGraph 3).adjSpectralRadius - 1) < 1 := by
  refine ⟨isTree_pathGraph_three, pathThreeNonunifSparsifier, ?_, ?_, ?_⟩
  · norm_num [pathThreeNonunifSparsifier]
  · have hsupp : ∀ u v : Fin 3,
        ¬ (SimpleGraph.pathGraph 3).Adj u v →
          pathThreeNonunifSparsifier.conductance u v = 0 := by
      intro u v hnadj
      fin_cases u <;> fin_cases v <;>
        simp_all [SimpleGraph.pathGraph_adj, pathThreeNonunifSparsifier]
    have hw : ∀ u v : Fin 3, (SimpleGraph.pathGraph 3).Adj u v →
        1 - (1 / 5 : ℝ) ≤ pathThreeNonunifSparsifier.conductance u v ∧
          pathThreeNonunifSparsifier.conductance u v ≤ 1 + (1 / 5 : ℝ) := by
      intro u v hadj
      fin_cases u <;> fin_cases v
      · exact absurd hadj (by decide)
      · norm_num [pathThreeNonunifSparsifier]
      · exact absurd hadj (by decide)
      · norm_num [pathThreeNonunifSparsifier]
      · exact absurd hadj (by decide)
      · norm_num [pathThreeNonunifSparsifier]
      · exact absurd hadj (by decide)
      · norm_num [pathThreeNonunifSparsifier]
      · exact absurd hadj (by decide)
    exact ⟨isLaplacianSparsifier_of_per_edge_bounds hsupp hw, hw⟩
  · have hmax : maxDegreeNat (SimpleGraph.pathGraph 3) ≤ 2 := by
      rw [maxDegreeNat_eq]
      refine (SimpleGraph.pathGraph 3).maxDegree_le_of_forall_degree_le 2 fun v ↦ ?_
      have hlt := (SimpleGraph.pathGraph 3).degree_lt_card_verts v
      rw [Fintype.card_fin] at hlt
      omega
    have hmax_r : (maxDegreeNat (SimpleGraph.pathGraph 3) : ℝ) ≤ 2 := by exact_mod_cast hmax
    have hrad : (SimpleGraph.pathGraph 3).adjSpectralRadius = Real.sqrt 2 :=
      SimpleGraph.adjSpectralRadius_pathGraph_three
    rw [hrad]
    have hsq2 : (1 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
    have hdiv : 2 * (maxDegreeNat (SimpleGraph.pathGraph 3) : ℝ) / Real.sqrt 2 ≤ 4 := by
      rw [div_le_iff₀ (zero_lt_one.trans hsq2)]
      linarith
    linarith

end NonVacuityWitness

end Papers.arxiv_2606_07459
