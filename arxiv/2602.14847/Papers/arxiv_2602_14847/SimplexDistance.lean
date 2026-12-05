module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Grundbacher, Tomasz Kobos,
   "John-type decompositions for affinely-optimal positions of convex bodies", arXiv:2602.14847
   (v1), https://arxiv.org/abs/2602.14847. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.Homothetic
public import PaperLib.Geometry.IsotropicConvex.LogConcavePillars

import Papers.arxiv_2602_14847.BanachMazur
import Papers.arxiv_2602_14847.Defs
import Papers.arxiv_2602_14847.EuclideanCharacterization
import Papers.arxiv_2602_14847.SimplexGeometry

/-!
# Affine Banach–Mazur Distance to the Euclidean Ball and Characterization of Simplices

Formalization of Section 6, Corollary 1 (`cor:dist`) of *John-type decompositions for
affinely-optimal positions of convex bodies* (`arXiv:2602.14847v1`), proving via the paper's
volume-free Frobenius Cauchy–Schwarz argument that every convex body `K ⊆ E` satisfies
`banachMazurDist K B¹ ≤ finrank ℝ E`, with equality if and only if `K` is a simplex, proved under
standard Lean axioms.

## Main declarations

- `cor_dist_toReal_le_finrank`, `cor_dist_le_finrank`: upper bound
  `d_BM(K, closedBall 0 1) ≤ finrank ℝ E`.
- `cor_dist_toReal_eq_finrank_iff_isSimplex`, `cor_dist_eq_finrank_iff_isSimplex`: equality
  characterization `d_BM(K, closedBall 0 1) = finrank ℝ E ↔ Convex.IsSimplex K`.

## Source correspondence

Compiled source (`arXiv:2602.14847v1`):
`John-TypeDecompositionsForAffinely-OptimalPositionsOfConvexBodies.tex`,
Section 6 Corollary 1 (`cor:dist`, L1948–2117).
-/

public section

open Filter InnerProductSpace Metric Module Set Topology
open scoped ENNReal InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2602_14847

section DedupHelper

private lemma dedup_pos_weights {E : Type*} [AddCommGroup E] [Module ℝ E] {N₀ : ℕ}
    (hN₀ : 0 < N₀) (pts : Fin N₀ → E) (wt : Fin N₀ → ℝ) (hwt : ∀ k, 0 < wt k) :
    ∃ (N : ℕ) (pts' : Fin N → E) (wt' : Fin N → ℝ),
      0 < N ∧ Function.Injective pts' ∧ (∀ i, ∃ k, pts' i = pts k) ∧ (∀ i, 0 < wt' i) ∧
      (∀ G : E → E, ∑ k, wt k • G (pts k) = ∑ i, wt' i • G (pts' i)) := by
  classical
  let S : Finset E := Finset.image pts Finset.univ
  have hS_ne : S.Nonempty := ⟨pts ⟨0, hN₀⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hN_pos : 0 < S.card := Finset.card_pos.mpr hS_ne
  let e : Fin S.card ≃ S := S.equivFin.symm
  let pts' : Fin S.card → E := fun i ↦ (e i : E)
  let wt' : Fin S.card → ℝ :=
    fun i ↦ ∑ k ∈ Finset.univ.filter (fun k ↦ pts k = pts' i), wt k
  have hinj : Function.Injective pts' := Subtype.coe_injective.comp e.injective
  have hmem : ∀ i, ∃ k, pts' i = pts k := fun i ↦ by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (e i).2
    exact ⟨k, hk.symm⟩
  have hwt'_pos : ∀ i, 0 < wt' i := fun i ↦ by
    obtain ⟨k, hk⟩ := hmem i
    exact Finset.sum_pos (fun j _ ↦ hwt j)
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm⟩⟩
  refine ⟨S.card, pts', wt', hN_pos, hinj, hmem, hwt'_pos, fun G ↦ ?_⟩
  have hfib : ∑ k : Fin N₀, wt k • G (pts k) =
      ∑ p ∈ S, (∑ k ∈ Finset.univ.filter (fun k ↦ pts k = p), wt k • G (pts k)) :=
    (Finset.sum_fiberwise_of_maps_to
      (fun k _ ↦ Finset.mem_image_of_mem pts (Finset.mem_univ k))
      (fun k ↦ wt k • G (pts k))).symm
  rw [hfib]
  have hS_eq : ∑ p ∈ S, (∑ k ∈ Finset.univ.filter (fun k ↦ pts k = p), wt k • G (pts k)) =
      ∑ p : S, (∑ k ∈ Finset.univ.filter (fun k ↦ pts k = (p : E)), wt k) • G (p : E) := by
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
  rw [hS_eq]
  exact (Equiv.sum_comp e (fun p : S ↦
    (∑ k ∈ Finset.univ.filter (fun k ↦ pts k = (p : E)), wt k) • G (p : E))).symm

end DedupHelper

section SimplexDistance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

/-! ### Private Boundary Contact Helpers -/

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private lemma norm_sub_eq_of_mem_frontier_vadd_smul_closedBall (d : E) {R : ℝ} (hR : 0 < R)
    {p : E} (hp : p ∈ frontier (d +ᵥ (R • closedBall (0 : E) 1))) : ‖p - d‖ = R := by
  have hball : d +ᵥ (R • closedBall (0 : E) 1) = closedBall d R := by
    ext x
    simp only [mem_vadd_set, mem_smul_set, mem_closedBall, dist_eq_norm, sub_zero, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR.le]
      exact mul_le_of_le_one_right hR.le hw
    · intro hx
      refine ⟨R • (R⁻¹ • (x - d)), ⟨R⁻¹ • (x - d), ?_, rfl⟩, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), inv_mul_le_one₀ hR]
        exact hx
      · rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul, add_sub_cancel]
  rw [hball, frontier_closedBall d hR.ne', mem_sphere_iff_norm] at hp
  exact hp

omit [Nontrivial E] in
private lemma inner_le_one_of_frontier_ball_subset {K : Set E} (hK : Convex.IsConvexBody K)
    (h_in : closedBall (0 : E) 1 ⊆ K) {y : E}
    (hy : y ∈ frontier K ∩ frontier (closedBall (0 : E) 1)) :
    ∀ x ∈ K, ⟪y, x⟫_ℝ ≤ 1 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨u, hu⟩ := hK.toConvexBody.exists_isOuterNormal hK.nonempty_interior hy.1
  rw [ConvexBody.isOuterNormal_iff] at hu
  have hcp : IsContactPair K (closedBall (0 : E) 1) y u := by
    rw [isContactPair_iff]
    refine ⟨hy, fun h0 ↦ ?_, fun x hx ↦ hu.2.2 x ?_⟩
    · have := hu.2.1; rw [h0, norm_zero] at this; norm_num at this
    · exact hK.mem_toConvexBody_iff.mpr (hx.elim id fun hxb ↦ h_in hxb)
  obtain ⟨_, hy_norm, hle, _⟩ := (isContactPair_closedBall_zero_iff one_pos (Or.inl h_in)).mp hcp
  intro x hx
  calc ⟪y, x⟫_ℝ ≤ ‖y‖ ^ 2 := hle x hx
    _ = 1 := by rw [hy_norm, one_pow]

private lemma exists_dedup_ader_from_sandwich {K : Set E} (hK : Convex.IsConvexBody K)
    {d : E} {R : ℝ} (h_in : closedBall (0 : E) 1 ⊆ K)
    (h_out : K ⊆ d +ᵥ (R • closedBall (0 : E) 1))
    (hdBM : (ConvexBody.banachMazurDist hK.toConvexBody
      (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal = R) :
    ∃ (N M : ℕ) (y : Fin N → E) (z : Fin M → E) (lam : Fin N → ℝ) (mu : Fin M → ℝ),
      0 < N ∧ 0 < M ∧ Function.Injective y ∧ Function.Injective z ∧
      (∀ i, ‖y i‖ = 1) ∧ (∀ i, ∀ x ∈ K, ⟪y i, x⟫_ℝ ≤ 1) ∧
      (∀ j, z j ∈ K ∧ ‖z j - d‖ = R) ∧
      (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
      (∀ x : E, ∑ i, (lam i * ⟪x, y i⟫_ℝ) • y i = ∑ j, (mu j * ⟪x, z j - d⟫_ℝ) • (z j - d)) ∧
      ∑ i, lam i • y i = 0 ∧ ∑ j, mu j • (z j - d) = 0 := by
  let B₁ := ConvexBody.closedBall (0 : E) 1 zero_le_one
  have hB₁_int : (interior (B₁ : Set E)).Nonempty := by
    rw [ConvexBody.coe_closedBall]
    exact (Convex.isConvexBody_closedBall (0 : E) one_pos).nonempty_interior
  have h1R : 1 ≤ R := hdBM ▸ one_le_banachMazurDist_toReal hK.toConvexBody B₁ hK.nonempty_interior
    hB₁_int
  have hR_pos : 0 < R := zero_lt_one.trans_le h1R
  have h_in' : (0 : E) +ᵥ ((1 : ℝ) • closedBall (0 : E) 1) ⊆ K := by simpa using h_in
  obtain ⟨N₀, M₀, y₀, z₀, lam₀, mu₀, hN₀, hM₀, hy₀, hz₀, hlam₀, hmu₀, hEq₀, hby₀, hbz₀⟩ :=
    (thm_euclidean_one_iff_three hK one_pos h1R h_in' h_out).mp (by rw [div_one]; exact hdBM)
  obtain ⟨N, y, lam, hN, hy_inj, hy_mem, hlam, hy_sum⟩ := dedup_pos_weights hN₀ y₀ lam₀ hlam₀
  obtain ⟨M, z, mu, hM, hz_inj, hz_mem, hmu, hz_sum⟩ := dedup_pos_weights hM₀ z₀ mu₀ hmu₀
  have hy_fr (i : Fin N) : y i ∈ frontier K ∩ frontier (closedBall (0 : E) 1) := by
    obtain ⟨k, hk⟩ := hy_mem i
    simpa [hk] using hy₀ k
  have hz_fr (j : Fin M) : z j ∈ frontier K ∩ frontier (d +ᵥ (R • closedBall (0 : E) 1)) := by
    obtain ⟨k, hk⟩ := hz_mem j
    simpa [hk] using hz₀ k
  have hEq (x : E) :
      ∑ i, (lam i * ⟪x, y i⟫_ℝ) • y i = ∑ j, (mu j * ⟪x, z j - d⟫_ℝ) • (z j - d) := by
    have hL : ∑ k, (lam₀ k * ⟪x, y₀ k - 0⟫_ℝ) • (y₀ k - 0) =
        ∑ i, (lam i * ⟪x, y i⟫_ℝ) • y i := by
      simpa [sub_zero, smul_smul] using hy_sum (fun u ↦ ⟪x, u⟫_ℝ • u)
    have hR' : ∑ k, (mu₀ k * ⟪x, z₀ k - d⟫_ℝ) • (z₀ k - d) =
        ∑ j, (mu j * ⟪x, z j - d⟫_ℝ) • (z j - d) := by
      simpa [smul_smul] using hz_sum (fun u ↦ ⟪x, u - d⟫_ℝ • (u - d))
    rw [← hL, ← hR', hEq₀ x]
  have hby : ∑ i, lam i • y i = 0 := by
    simp only [sub_zero] at hby₀
    exact (hy_sum id).symm.trans hby₀
  have hbz : ∑ j, mu j • (z j - d) = 0 :=
    (hz_sum (fun u ↦ u - d)).symm.trans hbz₀
  refine ⟨N, M, y, z, lam, mu, hN, hM, hy_inj, hz_inj, fun i ↦ ?_,
    fun i ↦ inner_le_one_of_frontier_ball_subset hK h_in (hy_fr i),
    fun j ↦ ⟨hK.isClosed.closure_eq ▸ frontier_subset_closure (hz_fr j).1,
      norm_sub_eq_of_mem_frontier_vadd_smul_closedBall d hR_pos (hz_fr j).2⟩,
    hlam, hmu, hEq, hby, hbz⟩
  have hy_sph := (hy_fr i).2
  rwa [frontier_closedBall (0 : E) one_ne_zero, mem_sphere_zero_iff_norm] at hy_sph

/-! ### Private Operator, Trace, Double-Sum, and Frobenius Identities -/

private noncomputable def rankOneSumOp {N : ℕ} (y : Fin N → E) (lam : Fin N → ℝ) :
    E →ₗ[ℝ] E where
  toFun x := ∑ i, (lam i * ⟪x, y i⟫_ℝ) • y i
  map_add' x₁ x₂ := by simp_rw [inner_add_left, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by
    simp_rw [real_inner_smul_left, RingHom.id_apply, ← mul_assoc, mul_comm (lam _) r,
      mul_assoc, mul_smul, ← Finset.smul_sum]

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private lemma rankOneSumOp_apply {N : ℕ} (y : Fin N → E) (lam : Fin N → ℝ) (x : E) :
    rankOneSumOp y lam x = ∑ i, (lam i * ⟪x, y i⟫_ℝ) • y i := rfl

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private lemma rankOneSumOp_isSymmetric {N : ℕ} (y : Fin N → E) (lam : Fin N → ℝ) :
    (rankOneSumOp y lam).IsSymmetric := fun u v ↦ by
  simp only [rankOneSumOp_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (y i) v, real_inner_comm (y i) u]
  ring

private lemma ader_frob_identities {N M : ℕ} (hN : 0 < N) {d : E} {R : ℝ} (hR : 0 < R)
    {y : Fin N → E} {z : Fin M → E} {lam : Fin N → ℝ} {mu : Fin M → ℝ}
    (hy_norm : ∀ i, ‖y i‖ = 1) (hy_in : ∀ i j, ⟪y i, z j⟫_ℝ ≤ 1)
    (hz_norm : ∀ j, ‖z j - d‖ = R) (hlam : ∀ i, 0 < lam i) (hmu : ∀ j, 0 < mu j)
    (hEq : ∀ x : E, ∑ i, (lam i * ⟪x, y i⟫_ℝ) • y i = ∑ j, (mu j * ⟪x, z j - d⟫_ℝ) • (z j - d))
    (hby : ∑ i, lam i • y i = 0) (hbz : ∑ j, mu j • (z j - d) = 0) :
    let B := stdOrthonormalBasis ℝ E
    let A := rankOneSumOp y lam
    let trA := ∑ k, ⟪B k, A (B k)⟫_ℝ
    let trA2 := ∑ k, ‖A (B k)‖ ^ 2
    0 < trA ∧ trA = ∑ i, lam i ∧ trA = R ^ 2 * ∑ j, mu j ∧ 0 < trA2 ∧
      (∀ i j, 0 ≤ lam i * mu j * (1 - ⟪y i, z j⟫_ℝ) * (R + ⟪y i, z j - d⟫_ℝ)) ∧
      ∑ i, ∑ j, lam i * mu j * (1 - ⟪y i, z j⟫_ℝ) * (R + ⟪y i, z j - d⟫_ℝ) =
        trA ^ 2 / R - trA2 ∧
      (Module.finrank ℝ E : ℝ) * trA2 - trA ^ 2 =
        (Module.finrank ℝ E : ℝ) * ∑ k, (⟪B k, A (B k)⟫_ℝ - trA / Module.finrank ℝ E) ^ 2 +
          (Module.finrank ℝ E : ℝ) * ∑ k, ‖A (B k) - ⟪B k, A (B k)⟫_ℝ • B k‖ ^ 2 := by
  intro B A trA trA2
  have htr_y : trA = ∑ i, lam i := by
    change ∑ k, ⟪B k, ∑ i, (lam i * ⟪B k, y i⟫_ℝ) • y i⟫_ℝ = ∑ i, lam i
    simp_rw [inner_sum, real_inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : ∑ k, lam i * ⟪B k, y i⟫_ℝ * ⟪B k, y i⟫_ℝ =
        lam i * ∑ k, ⟪y i, B k⟫_ℝ * ⟪B k, y i⟫_ℝ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_comm (B k) (y i)]; ring
    rw [hmul, B.sum_inner_mul_inner, real_inner_self_eq_norm_sq, hy_norm i, one_pow, mul_one]
  have htr_z : trA = R ^ 2 * ∑ j, mu j := by
    have hA_z (k : Fin (Module.finrank ℝ E)) :
        A (B k) = ∑ j, (mu j * ⟪B k, z j - d⟫_ℝ) • (z j - d) := hEq (B k)
    calc trA = ∑ k, ⟪B k, ∑ j, (mu j * ⟪B k, z j - d⟫_ℝ) • (z j - d)⟫_ℝ :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hA_z k]
      _ = ∑ j, mu j * ⟪z j - d, z j - d⟫_ℝ := by
          simp_rw [inner_sum, real_inner_smul_right]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hmul : ∑ k, mu j * ⟪B k, z j - d⟫_ℝ * ⟪B k, z j - d⟫_ℝ =
              mu j * ∑ k, ⟪z j - d, B k⟫_ℝ * ⟪B k, z j - d⟫_ℝ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [real_inner_comm (B k) (z j - d)]; ring
          rw [hmul, B.sum_inner_mul_inner]
      _ = R ^ 2 * ∑ j, mu j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [real_inner_self_eq_norm_sq, hz_norm j, mul_comm]
  have htr_pos : 0 < trA := by
    rw [htr_y]; exact Finset.sum_pos (fun i _ ↦ hlam i) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have htrA2_eq : trA2 = ∑ i, lam i * ⟪y i, A (y i)⟫_ℝ := by
    have hsym := rankOneSumOp_isSymmetric y lam
    calc trA2 = ∑ k, ⟪A (B k), A (B k)⟫_ℝ :=
          Finset.sum_congr rfl fun k _ ↦ (real_inner_self_eq_norm_sq (A (B k))).symm
      _ = ∑ k, ∑ i, lam i * ⟪B k, y i⟫_ℝ * ⟪y i, A (B k)⟫_ℝ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          change ⟪∑ i, (lam i * ⟪B k, y i⟫_ℝ) • y i, A (B k)⟫_ℝ = _
          rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_smul_left]
      _ = ∑ i, lam i * ∑ k, ⟪A (y i), B k⟫_ℝ * ⟪B k, y i⟫_ℝ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hsym (y i) (B k), real_inner_comm (A (B k)) (y i),
            real_inner_comm (y i) (A (B k))]; ring
      _ = ∑ i, lam i * ⟪y i, A (y i)⟫_ℝ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [B.sum_inner_mul_inner, real_inner_comm]
  have hnonneg (i : Fin N) (j : Fin M) :
      0 ≤ lam i * mu j * (1 - ⟪y i, z j⟫_ℝ) * (R + ⟪y i, z j - d⟫_ℝ) := by
    have h1 : 0 ≤ 1 - ⟪y i, z j⟫_ℝ := sub_nonneg.mpr (hy_in i j)
    have h2 : 0 ≤ R + ⟪y i, z j - d⟫_ℝ := by
      have hcs : -⟪y i, z j - d⟫_ℝ ≤ R := by
        calc -⟪y i, z j - d⟫_ℝ = ⟪-y i, z j - d⟫_ℝ := (inner_neg_left _ _).symm
          _ ≤ ‖-y i‖ * ‖z j - d‖ := real_inner_le_norm (-y i) (z j - d)
          _ = R := by rw [norm_neg, hy_norm i, one_mul, hz_norm j]
      linarith
    exact mul_nonneg (mul_nonneg (mul_pos (hlam i) (hmu j)).le h1) h2
  have hsum_mu : ∑ j, mu j = trA / R ^ 2 := by
    rw [htr_z, mul_div_cancel_left₀ _ (pow_ne_zero 2 hR.ne')]
  have hdouble : ∑ i, ∑ j, lam i * mu j * (1 - ⟪y i, z j⟫_ℝ) * (R + ⟪y i, z j - d⟫_ℝ) =
      trA ^ 2 / R - trA2 := by
    have hterm (i : Fin N) (j : Fin M) :
        lam i * mu j * (1 - ⟪y i, z j⟫_ℝ) * (R + ⟪y i, z j - d⟫_ℝ) =
          R * (lam i * mu j) - R * (mu j * (lam i * ⟪y i, z j⟫_ℝ)) +
            lam i * (1 - ⟪y i, d⟫_ℝ) * (mu j * ⟪y i, z j - d⟫_ℝ) -
            lam i * (mu j * ⟪y i, z j - d⟫_ℝ * ⟪y i, z j - d⟫_ℝ) := by
      have hsplit : ⟪y i, z j⟫_ℝ = ⟪y i, d⟫_ℝ + ⟪y i, z j - d⟫_ℝ := by
        rw [← inner_add_right, add_sub_cancel]
      calc lam i * mu j * (1 - ⟪y i, z j⟫_ℝ) * (R + ⟪y i, z j - d⟫_ℝ)
          = lam i * mu j * ((1 - ⟪y i, z j⟫_ℝ) * R) +
              lam i * mu j * ((1 - ⟪y i, z j⟫_ℝ) * ⟪y i, z j - d⟫_ℝ) := by ring
        _ = lam i * mu j * ((1 - ⟪y i, z j⟫_ℝ) * R) +
              lam i * mu j * ((1 - (⟪y i, d⟫_ℝ + ⟪y i, z j - d⟫_ℝ)) * ⟪y i, z j - d⟫_ℝ) := by
            rw [hsplit]
        _ = R * (lam i * mu j) - R * (mu j * (lam i * ⟪y i, z j⟫_ℝ)) +
              lam i * (1 - ⟪y i, d⟫_ℝ) * (mu j * ⟪y i, z j - d⟫_ℝ) -
              lam i * (mu j * ⟪y i, z j - d⟫_ℝ * ⟪y i, z j - d⟫_ℝ) := by ring
    have hs1 : ∑ i, ∑ j, R * (lam i * mu j) = trA ^ 2 / R := by
      calc ∑ i, ∑ j, R * (lam i * mu j)
          = R * ((∑ i, lam i) * (∑ j, mu j)) := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        _ = trA ^ 2 / R := by rw [← htr_y, hsum_mu]; field_simp [hR.ne']
    have hs2 : ∑ i, ∑ j, R * (mu j * (lam i * ⟪y i, z j⟫_ℝ)) = 0 := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      rw [mul_eq_zero]; right
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 : ∑ i, lam i * ⟪y i, z j⟫_ℝ = 0 := by
        simpa [sum_inner, real_inner_smul_left] using (by rw [hby, inner_zero_left] :
          ⟪∑ i, lam i • y i, z j⟫_ℝ = 0)
      rw [h0, mul_zero]
    have hs3 : ∑ i, ∑ j, lam i * (1 - ⟪y i, d⟫_ℝ) * (mu j * ⟪y i, z j - d⟫_ℝ) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.mul_sum]
      have h0 : ∑ j, mu j * ⟪y i, z j - d⟫_ℝ = 0 := by
        simpa [inner_sum, real_inner_smul_right] using (by rw [hbz, inner_zero_right] :
          ⟪y i, ∑ j, mu j • (z j - d)⟫_ℝ = 0)
      rw [h0, mul_zero]
    have hs4 : ∑ i, ∑ j, lam i * (mu j * ⟪y i, z j - d⟫_ℝ * ⟪y i, z j - d⟫_ℝ) = trA2 := by
      rw [htrA2_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum]; congr 1
      rw [rankOneSumOp_apply, hEq (y i), inner_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [real_inner_smul_right, real_inner_comm (z j - d) (y i)]
    calc ∑ i, ∑ j, lam i * mu j * (1 - ⟪y i, z j⟫_ℝ) * (R + ⟪y i, z j - d⟫_ℝ)
        = (∑ i, ∑ j, R * (lam i * mu j)) -
            (∑ i, ∑ j, R * (mu j * (lam i * ⟪y i, z j⟫_ℝ))) +
            (∑ i, ∑ j, lam i * (1 - ⟪y i, d⟫_ℝ) * (mu j * ⟪y i, z j - d⟫_ℝ)) -
            (∑ i, ∑ j, lam i * (mu j * ⟪y i, z j - d⟫_ℝ * ⟪y i, z j - d⟫_ℝ)) := by
          simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = trA ^ 2 / R - trA2 := by rw [hs1, hs2, hs3, hs4]; ring
  have hpyth : (Module.finrank ℝ E : ℝ) * trA2 - trA ^ 2 =
      (Module.finrank ℝ E : ℝ) * ∑ k, (⟪B k, A (B k)⟫_ℝ - trA / Module.finrank ℝ E) ^ 2 +
        (Module.finrank ℝ E : ℝ) * ∑ k, ‖A (B k) - ⟪B k, A (B k)⟫_ℝ • B k‖ ^ 2 := by
    have hn_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    have hvar : (Module.finrank ℝ E : ℝ) *
        ∑ k, (⟪B k, A (B k)⟫_ℝ - trA / Module.finrank ℝ E) ^ 2 =
        (Module.finrank ℝ E : ℝ) * (∑ k, ⟪B k, A (B k)⟫_ℝ ^ 2) - trA ^ 2 := by
      have hexp : ∑ k, (⟪B k, A (B k)⟫_ℝ - trA / Module.finrank ℝ E) ^ 2 =
          (∑ k, ⟪B k, A (B k)⟫_ℝ ^ 2) -
            2 * (trA / Module.finrank ℝ E) * trA +
            (Module.finrank ℝ E : ℝ) * (trA / Module.finrank ℝ E) ^ 2 := by
        have hsq (k : Fin (Module.finrank ℝ E)) :
            (⟪B k, A (B k)⟫_ℝ - trA / Module.finrank ℝ E) ^ 2 =
              ⟪B k, A (B k)⟫_ℝ ^ 2 - 2 * (trA / Module.finrank ℝ E) * ⟪B k, A (B k)⟫_ℝ +
                (trA / Module.finrank ℝ E) ^ 2 := by ring
        simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rfl
      rw [hexp]; field_simp [hn_ne]; ring
    have horth : ∑ k, ‖A (B k)‖ ^ 2 =
        ∑ k, ⟪B k, A (B k)⟫_ℝ ^ 2 + ∑ k, ‖A (B k) - ⟪B k, A (B k)⟫_ℝ • B k‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, B.orthonormal.norm_eq_one k, mul_one,
        sq_abs, real_inner_smul_right, real_inner_comm (A (B k)) (B k)]
      ring
    change _ = _ + (Module.finrank ℝ E : ℝ) * ∑ k, ‖A (B k) - ⟪B k, A (B k)⟫_ℝ • B k‖ ^ 2
    rw [hvar, show trA2 = ∑ k, ‖A (B k)‖ ^ 2 from rfl, horth]; ring
  have htrA2_pos : 0 < trA2 := by
    have hnn1 : 0 ≤ ∑ k, (⟪B k, A (B k)⟫_ℝ - trA / Module.finrank ℝ E) ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∑ k, ‖A (B k) - ⟪B k, A (B k)⟫_ℝ • B k‖ ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
    nlinarith [sq_pos_of_pos htr_pos]
  exact ⟨htr_pos, htr_y, htr_z, htrA2_pos, hnonneg, hdouble, hpyth⟩

/-! ### Private Upper Bound and Equality Rigidity -/

private lemma dist_le_finrank_of_sandwich {K : Set E} (hK : Convex.IsConvexBody K)
    {d : E} {R : ℝ} (h_in : closedBall (0 : E) 1 ⊆ K)
    (h_out : K ⊆ d +ᵥ (R • closedBall (0 : E) 1))
    (hdBM : (ConvexBody.banachMazurDist hK.toConvexBody
      (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal = R) :
    R ≤ (Module.finrank ℝ E : ℝ) := by
  let B₁ := ConvexBody.closedBall (0 : E) 1 zero_le_one
  have hB₁_int : (interior (B₁ : Set E)).Nonempty := by
    rw [ConvexBody.coe_closedBall]
    exact (Convex.isConvexBody_closedBall (0 : E) one_pos).nonempty_interior
  have hR_pos : 0 < R :=
    zero_lt_one.trans_le (hdBM ▸ one_le_banachMazurDist_toReal hK.toConvexBody B₁
      hK.nonempty_interior hB₁_int)
  obtain ⟨N, M, y, z, lam, mu, hN, _, _, _, hy_norm, hy_in, hz_norm, hlam, hmu, hEq, hby, hbz⟩ :=
    exists_dedup_ader_from_sandwich hK h_in h_out hdBM
  obtain ⟨_, _, _, htrA2_pos, hnonneg, hdouble, hpyth⟩ :=
    ader_frob_identities hN hR_pos hy_norm (fun i j ↦ hy_in i _ (hz_norm j).1)
      (fun j ↦ (hz_norm j).2) hlam hmu hEq hby hbz
  have hS_nn : 0 ≤ ∑ i, ∑ j, lam i * mu j * (1 - ⟪y i, z j⟫_ℝ) * (R + ⟪y i, z j - d⟫_ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnonneg i j
  rw [hdouble] at hS_nn
  have hle_tr : R * (∑ k, ‖rankOneSumOp y lam (stdOrthonormalBasis ℝ E k)‖ ^ 2) ≤
      (∑ k, ⟪stdOrthonormalBasis ℝ E k, rankOneSumOp y lam (stdOrthonormalBasis ℝ E k)⟫_ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hS_nn hR_pos.le
    rw [zero_mul, sub_mul, div_mul_cancel₀ _ hR_pos.ne'] at this
    linarith
  have hn_pos : (0 : ℝ) < Module.finrank ℝ E := Nat.cast_pos.mpr Module.finrank_pos
  have hnn1 : 0 ≤ ∑ k, (⟪stdOrthonormalBasis ℝ E k,
      rankOneSumOp y lam (stdOrthonormalBasis ℝ E k)⟫_ℝ -
      (∑ k', ⟪stdOrthonormalBasis ℝ E k',
        rankOneSumOp y lam (stdOrthonormalBasis ℝ E k')⟫_ℝ) / Module.finrank ℝ E) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ ∑ k, ‖rankOneSumOp y lam (stdOrthonormalBasis ℝ E k) -
      ⟪stdOrthonormalBasis ℝ E k, rankOneSumOp y lam (stdOrthonormalBasis ℝ E k)⟫_ℝ •
        stdOrthonormalBasis ℝ E k‖ ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hle_n : R * (∑ k, ‖rankOneSumOp y lam (stdOrthonormalBasis ℝ E k)‖ ^ 2) ≤
      (Module.finrank ℝ E : ℝ) *
        (∑ k, ‖rankOneSumOp y lam (stdOrthonormalBasis ℝ E k)‖ ^ 2) := by
    nlinarith
  exact le_of_mul_le_mul_right hle_n htrA2_pos

private lemma isSimplex_of_sandwich_eq_finrank {K : Set E} (hK : Convex.IsConvexBody K)
    {d : E} (h_in : closedBall (0 : E) 1 ⊆ K)
    (h_out : K ⊆ d +ᵥ ((Module.finrank ℝ E : ℝ) • closedBall (0 : E) 1))
    (hdBM : (ConvexBody.banachMazurDist hK.toConvexBody
      (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal = (Module.finrank ℝ E : ℝ)) :
    Convex.IsSimplex K := by
  let n := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨N, M, y, z, lam, mu, hN, hM, hy_inj, hz_inj, hy_norm, hy_in, hz_norm,
      hlam, hmu, hEq, hby, hbz⟩ :=
    exists_dedup_ader_from_sandwich hK h_in h_out hdBM
  obtain ⟨htr_pos, htr_y, _, htrA2_pos, hnonneg, hdouble, hpyth⟩ :=
    ader_frob_identities hN hn_pos hy_norm (fun i j ↦ hy_in i _ (hz_norm j).1)
      (fun j ↦ (hz_norm j).2) hlam hmu hEq hby hbz
  let B := stdOrthonormalBasis ℝ E
  let A := rankOneSumOp y lam
  let trA := ∑ k, ⟪B k, A (B k)⟫_ℝ
  let trA2 := ∑ k, ‖A (B k)‖ ^ 2
  change 0 < trA at htr_pos
  change trA = ∑ i, lam i at htr_y
  change 0 < trA2 at htrA2_pos
  change ∑ i, ∑ j, lam i * mu j * (1 - ⟪y i, z j⟫_ℝ) * (n + ⟪y i, z j - d⟫_ℝ) =
    trA ^ 2 / n - trA2 at hdouble
  change (n : ℝ) * trA2 - trA ^ 2 =
    (n : ℝ) * ∑ k, (⟪B k, A (B k)⟫_ℝ - trA / n) ^ 2 +
      (n : ℝ) * ∑ k, ‖A (B k) - ⟪B k, A (B k)⟫_ℝ • B k‖ ^ 2 at hpyth
  have hS_nn : 0 ≤ ∑ i, ∑ j, lam i * mu j * (1 - ⟪y i, z j⟫_ℝ) * (n + ⟪y i, z j - d⟫_ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnonneg i j
  rw [hdouble] at hS_nn
  have hle_tr : (n : ℝ) * trA2 ≤ trA ^ 2 := by
    have := mul_le_mul_of_nonneg_right hS_nn hn_pos.le
    rw [zero_mul, sub_mul, div_mul_cancel₀ _ hn_pos.ne'] at this
    linarith
  have hdiff_le : (n : ℝ) * trA2 - trA ^ 2 ≤ 0 := sub_nonpos.mpr hle_tr
  have hnn1 : 0 ≤ ∑ k, (⟪B k, A (B k)⟫_ℝ - trA / n) ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ ∑ k, ‖A (B k) - ⟪B k, A (B k)⟫_ℝ • B k‖ ^ 2 :=
    Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hsum1_zero : ∑ k, (⟪B k, A (B k)⟫_ℝ - trA / n) ^ 2 = 0 := by nlinarith
  have hsum2_zero : ∑ k, ‖A (B k) - ⟪B k, A (B k)⟫_ℝ • B k‖ ^ 2 = 0 := by nlinarith
  have hA_diag (k : Fin n) : ⟪B k, A (B k)⟫_ℝ = trA / n :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun k' _ ↦ sq_nonneg _)).mp hsum1_zero k (Finset.mem_univ k)))
  have hA_basis (k : Fin n) : A (B k) = (trA / n) • B k := by
    have h0 := sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun k' _ ↦ sq_nonneg _)).mp hsum2_zero k (Finset.mem_univ k))
    rw [sub_eq_zero.mp (norm_eq_zero.mp h0), hA_diag k]
  have hA_eq (x : E) : A x = (trA / n) • x := by
    have h1 : A x = ∑ k, ((trA / n) * ⟪B k, x⟫_ℝ) • B k := by
      conv_lhs => rw [(B.sum_repr' x).symm]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, hA_basis k, smul_smul, mul_comm]
    calc A x = (trA / n) • ∑ k, ⟪B k, x⟫_ℝ • B k := by
          rw [h1, Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul]
      _ = (trA / n) • x := by rw [B.sum_repr' x]
  have hS_zero : ∑ i, ∑ j, lam i * mu j * (1 - ⟪y i, z j⟫_ℝ) * (n + ⟪y i, z j - d⟫_ℝ) = 0 := by
    have hpyth_0 : (n : ℝ) * trA2 - trA ^ 2 = 0 := by
      rw [hpyth, hsum1_zero, hsum2_zero, mul_zero, add_zero]
    have htr2 : trA2 = trA ^ 2 / n := by
      have : (n : ℝ) * trA2 = trA ^ 2 := sub_eq_zero.mp hpyth_0
      field_simp [hn_pos.ne']; linarith
    rw [hdouble, htr2, sub_self]
  have hpair_zero (i : Fin N) (j : Fin M) :
      ⟪y i, z j⟫_ℝ = 1 ∨ ⟪y i, z j - d⟫_ℝ = -(n : ℝ) := by
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hnonneg i' j')).mp hS_zero i (Finset.mem_univ i)
    have hij0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j' _ ↦ hnonneg i j')).mp hi0 j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hij0 with h1 | h2
    · rcases mul_eq_zero.mp h1 with h11 | h12
      · linarith [mul_pos (hlam i) (hmu j)]
      · left; linarith
    · right; linarith
  have hanti {i : Fin N} {j : Fin M} (h : ⟪y i, z j - d⟫_ℝ = -(n : ℝ)) :
      z j - d = -(n : ℝ) • y i := by
    have hin : ⟪z j - d, (n : ℝ) • y i⟫_ℝ = -((n : ℝ) ^ 2) := by
      rw [real_inner_smul_right, real_inner_comm, h]; ring
    have hsq : ‖(z j - d) + (n : ℝ) • y i‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hn_pos.le, hy_norm i, mul_one,
        show ‖z j - d‖ = (n : ℝ) from (hz_norm j).2, hin]
      ring
    have h0 : (z j - d) + (n : ℝ) • y i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    calc z j - d = ((z j - d) + (n : ℝ) • y i) - (n : ℝ) • y i := by abel
      _ = -(n : ℝ) • y i := by rw [h0, zero_sub, neg_smul]
  have hex_j (i : Fin N) : ∃ j : Fin M, z j - d = -(n : ℝ) • y i := by
    by_contra hall; push Not at hall
    have hyz1 (j : Fin M) : ⟪y i, z j⟫_ℝ = 1 :=
      (hpair_zero i j).resolve_right fun h ↦ hall j (hanti h)
    have h0 : 0 = (∑ j, mu j) * (1 - ⟪y i, d⟫_ℝ) := by
      have h1 : ⟪y i, ∑ j, mu j • (z j - d)⟫_ℝ = 0 := by rw [hbz, inner_zero_right]
      rw [inner_sum] at h1
      simp_rw [real_inner_smul_right, inner_sub_right, hyz1, ← Finset.sum_mul] at h1
      exact h1.symm
    have hmu_pos : 0 < ∑ j, mu j := Finset.sum_pos (fun j _ ↦ hmu j) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    have hyd : ⟪y i, d⟫_ℝ = 1 := by
      rcases mul_eq_zero.mp h0.symm with h | h <;> linarith
    have hyzd (j : Fin M) : ⟪y i, z j - d⟫_ℝ = 0 := by
      rw [inner_sub_right, hyz1 j, hyd, sub_self]
    have hAy : A (y i) = 0 := by
      change rankOneSumOp y lam (y i) = 0
      rw [show rankOneSumOp y lam (y i) = ∑ j, (mu j * ⟪y i, z j - d⟫_ℝ) • (z j - d) from hEq (y i)]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hyzd j, mul_zero, zero_smul]
    rw [hA_eq (y i)] at hAy
    rcases smul_eq_zero.mp hAy with h | h
    · linarith [div_pos htr_pos hn_pos]
    · have := hy_norm i; rw [h, norm_zero] at this; norm_num at this
  have hex_i (j : Fin M) : ∃ i : Fin N, z j - d = -(n : ℝ) • y i := by
    by_contra hall; push Not at hall
    have hyz1 (i : Fin N) : ⟪y i, z j⟫_ℝ = 1 :=
      (hpair_zero i j).resolve_right fun h ↦ hall i (hanti h)
    have h0 : 0 = ∑ i, lam i := by
      have h1 : ⟪∑ i, lam i • y i, z j⟫_ℝ = 0 := by rw [hby, inner_zero_left]
      rw [sum_inner] at h1
      simp_rw [real_inner_smul_left, hyz1, mul_one] at h1
      exact h1.symm
    linarith [htr_pos, htr_y]
  let f : Fin N → Fin M := fun i ↦ (hex_j i).choose
  let g : Fin M → Fin N := fun j ↦ (hex_i j).choose
  have hf_eq (i : Fin N) : z (f i) - d = -(n : ℝ) • y i := (hex_j i).choose_spec
  have hg_eq (j : Fin M) : z j - d = -(n : ℝ) • y (g j) := (hex_i j).choose_spec
  have hgf : Function.LeftInverse g f := fun i ↦ by
    have h1 : -(n : ℝ) • y (g (f i)) = -(n : ℝ) • y i := (hg_eq (f i)).symm.trans (hf_eq i)
    exact hy_inj (smul_right_injective E (neg_ne_zero.mpr hn_pos.ne') h1)
  have hfg : Function.RightInverse g f := fun j ↦ by
    have h1 : z (f (g j)) - d = z j - d := (hf_eq (g j)).trans (hg_eq j).symm
    exact hz_inj (sub_left_injective h1)
  let σ : Fin N ≃ Fin M := ⟨f, g, hgf, hfg⟩
  have hσ (i : Fin N) : z (σ i) - d = -(n : ℝ) • y i := hf_eq i
  have hyz_off {i i' : Fin N} (hii' : i ≠ i') : ⟪y i, z (σ i')⟫_ℝ = 1 :=
    (hpair_zero i (σ i')).resolve_right fun h ↦ by
      have h1 : -(n : ℝ) • y i = -(n : ℝ) • y i' := (hanti h).symm.trans (hσ i')
      exact hii' (hy_inj (smul_right_injective E (neg_ne_zero.mpr hn_pos.ne') h1))
  have hlam_d (i : Fin N) : lam i * ⟪y i, d⟫_ℝ = lam i * ((n : ℝ) + 1) - trA := by
    have h0 : ⟪∑ i', lam i' • y i', z (σ i)⟫_ℝ = 0 := by rw [hby, inner_zero_left]
    rw [sum_inner, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h0
    have hz_eq : z (σ i) = d - (n : ℝ) • y i := by
      calc z (σ i) = d + (z (σ i) - d) := by abel
        _ = d - (n : ℝ) • y i := by rw [hσ i, neg_smul, sub_eq_add_neg]
    have hdiag : ⟪lam i • y i, z (σ i)⟫_ℝ = lam i * (⟪y i, d⟫_ℝ - n) := by
      rw [real_inner_smul_left, hz_eq, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hy_norm i, one_pow, mul_one]
    have hoff : ∑ i' ∈ Finset.univ.erase i, ⟪lam i' • y i', z (σ i)⟫_ℝ = trA - lam i := by
      have h1 : ∑ i' ∈ Finset.univ.erase i, ⟪lam i' • y i', z (σ i)⟫_ℝ =
          ∑ i' ∈ Finset.univ.erase i, lam i' :=
        Finset.sum_congr rfl fun i' hi' ↦ by
          rw [real_inner_smul_left, hyz_off (Finset.ne_of_mem_erase hi'), mul_one]
      have h2 := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ i)
      rw [h1]; linarith [htr_y]
    rw [hdiag, hoff] at h0; linarith
  have hN_eq : N = n + 1 := by
    have h0 : ⟪∑ i, lam i • y i, d⟫_ℝ = 0 := by rw [hby, inner_zero_left]
    rw [sum_inner] at h0
    simp_rw [real_inner_smul_left, hlam_d, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← htr_y, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h0
    have heqR : (N : ℝ) = (n : ℝ) + 1 := by
      have hmul : ((n : ℝ) + 1 - N) * trA = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h1 | h2 <;> linarith [htr_pos]
    exact_mod_cast heqR
  have hyy {i i' : Fin N} (hii' : i ≠ i') : ⟪y i, y i'⟫_ℝ = 1 - trA / (n * lam i) := by
    have hz_eq : z (σ i') = d - (n : ℝ) • y i' := by
      calc z (σ i') = d + (z (σ i') - d) := by abel
        _ = d - (n : ℝ) • y i' := by rw [hσ i', neg_smul, sub_eq_add_neg]
    have h1 := hyz_off hii'
    rw [hz_eq, inner_sub_right, real_inner_smul_right] at h1
    have hlin : lam i * ((n : ℝ) * ⟪y i, y i'⟫_ℝ) = lam i * (n : ℝ) - trA := by
      have hmul := congrArg (lam i * ·) h1
      linarith [hlam_d i]
    have hmul_ne : (n : ℝ) * lam i ≠ 0 := mul_ne_zero hn_pos.ne' (hlam i).ne'
    have h3 : 1 - trA / ((n : ℝ) * lam i) = (lam i * (n : ℝ) - trA) / ((n : ℝ) * lam i) := by
      field_simp [hn_pos.ne', (hlam i).ne']
    rw [h3, eq_div_iff hmul_ne]
    linarith
  have hlam_eq (i i' : Fin N) : lam i = lam i' := by
    by_cases hii' : i = i'
    · rw [hii']
    · have h1 := hyy hii'
      have h2 := hyy (Ne.symm hii')
      rw [real_inner_comm] at h2
      have h3 : trA / (n * lam i) = trA / (n * lam i') := by linarith
      have h4 : trA * ((n : ℝ) * lam i') = trA * ((n : ℝ) * lam i) :=
        (div_eq_div_iff (mul_pos hn_pos (hlam i)).ne'
          (mul_pos hn_pos (hlam i')).ne').mp h3
      have h5 : (n : ℝ) * lam i' = (n : ℝ) * lam i := mul_left_cancel₀ htr_pos.ne' h4
      exact (mul_left_cancel₀ hn_pos.ne' h5).symm
  have hlam_val (i : Fin N) : lam i = trA / ((n : ℝ) + 1) := by
    have hsum : trA = (N : ℝ) * lam i := by
      rw [htr_y, Finset.sum_congr rfl fun i' _ ↦ hlam_eq i' i, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hN_eq, Nat.cast_add, Nat.cast_one] at hsum
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    field_simp [hn1.ne']; linarith
  have hyd_zero (i : Fin N) : ⟪y i, d⟫_ℝ = 0 := by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : lam i * ⟪y i, d⟫_ℝ = 0 := by
      rw [hlam_d i, hlam_val i]; field_simp [hn1.ne']; ring
    exact (mul_eq_zero.mp h2).resolve_left (hlam i).ne'
  have hd_zero : d = 0 := by
    have hAd : A d = 0 := by
      change ∑ i, (lam i * ⟪d, y i⟫_ℝ) • y i = 0
      exact Finset.sum_eq_zero fun i _ ↦ by rw [real_inner_comm, hyd_zero i, mul_zero, zero_smul]
    rw [hA_eq d] at hAd
    exact (smul_eq_zero.mp hAd).resolve_left (div_pos htr_pos hn_pos).ne'
  let u : Fin (n + 1) → E := fun i ↦ y (Fin.cast hN_eq.symm i)
  have hu : IsRegularUnitSimplex u := by
    rw [isRegularUnitSimplex_iff]
    refine ⟨fun i ↦ hy_norm _, fun i j hij ↦ ?_⟩
    have hne : Fin.cast hN_eq.symm i ≠ Fin.cast hN_eq.symm j :=
      fun h ↦ hij ((finCongr hN_eq.symm).injective h)
    rw [show u i = y (Fin.cast hN_eq.symm i) from rfl,
      show u j = y (Fin.cast hN_eq.symm j) from rfl, hyy hne, hlam_val]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn_ne : (Module.finrank ℝ E : ℝ) ≠ 0 := hn_pos.ne'
    dsimp only [n]; field_simp [hn_ne, hn1.ne', htr_pos.ne']; ring
  have hK_eq : K = (-(n : ℝ)) • convexHull ℝ (Set.range u) :=
    eq_regularCircumscribedSimplex_of_sandwich hu hK.convex
      (fun i ↦ by
        have hmem : z (σ (Fin.cast hN_eq.symm i)) ∈ K :=
          (hz_norm (σ (Fin.cast hN_eq.symm i))).1
        have hveq : -(n : ℝ) • u i = z (σ (Fin.cast hN_eq.symm i)) := by
          have := hσ (Fin.cast hN_eq.symm i)
          rw [hd_zero, sub_zero] at this
          exact this.symm
        rwa [hveq])
      (fun i x hx ↦ hy_in _ x hx)
  rw [hK_eq]
  exact hu.isSimplex_convexHull.smul_of_ne_zero (neg_ne_zero.mpr hn_pos.ne')

/-! ### Private Simplex Converse -/

private lemma dist_toReal_eq_finrank_of_isSimplex {K : Set E} (hK : Convex.IsConvexBody K)
    (hS : Convex.IsSimplex K) :
    (ConvexBody.banachMazurDist hK.toConvexBody
      (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal = (Module.finrank ℝ E : ℝ) := by
  let n := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Module.finrank_pos
  have hn_ge : (1 : ℝ) ≤ n := by exact_mod_cast Module.finrank_pos
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨e₁, u, hu, he₁⟩ := exists_affineEquiv_convexHull_regularUnitSimplex hS
  let e₂ : E ≃ᵃ[ℝ] E :=
    (LinearEquiv.smulOfNeZero ℝ E (-(n : ℝ)) (neg_ne_zero.mpr hn_pos.ne')).toAffineEquiv
  let e : E ≃ᵃ[ℝ] E := e₁.trans e₂
  let S_circ : Set E := (-(n : ℝ)) • convexHull ℝ (Set.range u)
  have he_img : (e : E → E) '' K = S_circ := by
    have he_comp : (e : E → E) '' K = (e₂ : E → E) '' ((e₁ : E → E) '' K) := by
      rw [← Set.image_comp]; rfl
    rw [he_comp, he₁]
    ext y
    constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨x, hx, rfl⟩
  have hS_circ : Convex.IsConvexBody S_circ := he_img ▸ hK.image_affineEquiv e
  have hdist_eq :
      ConvexBody.banachMazurDist hK.toConvexBody (ConvexBody.closedBall (0 : E) 1 zero_le_one) =
        ConvexBody.banachMazurDist hS_circ.toConvexBody
          (ConvexBody.closedBall (0 : E) 1 zero_le_one) :=
    (banachMazurDist_congr_affineEquiv_left e (K := hK.toConvexBody)
      (K' := hS_circ.toConvexBody) (L := ConvexBody.closedBall (0 : E) 1 zero_le_one)
      he_img.symm).symm
  rw [hdist_eq]
  have h_in : (0 : E) +ᵥ ((1 : ℝ) • closedBall (0 : E) 1) ⊆ S_circ := by
    dsimp only [S_circ, n]
    simpa using closedBall_subset_regularCircumscribedSimplex hu
  have h_out : S_circ ⊆ (0 : E) +ᵥ ((n : ℝ) • closedBall (0 : E) 1) := by
    dsimp only [S_circ, n]
    simpa using regularCircumscribedSimplex_subset_closedBall hu
  rw [← div_one (n : ℝ)]
  refine (thm_euclidean_one_iff_three hS_circ one_pos hn_ge h_in h_out).mpr ?_
  let lam : Fin (n + 1) → ℝ := fun _ ↦ (n : ℝ) / ((n : ℝ) + 1)
  let mu : Fin (n + 1) → ℝ := fun _ ↦ 1 / ((n : ℝ) * ((n : ℝ) + 1))
  refine ⟨n + 1, n + 1, u, fun j ↦ -(n : ℝ) • u j, lam, mu, Nat.succ_pos n, Nat.succ_pos n,
    fun i ↦ by
      dsimp only [S_circ, n]
      simpa using mem_regularCircumscribedSimplex_contact_inner hu i,
    fun j ↦ by
      dsimp only [S_circ, n]
      simpa using mem_regularCircumscribedSimplex_contact_outer hu j,
    fun _ ↦ div_pos hn_pos hn1_pos, fun _ ↦ one_div_pos.mpr (mul_pos hn_pos hn1_pos),
    fun x ↦ ?_, ?_, ?_⟩
  · have hL : ∑ i, (lam i * ⟪x, u i - 0⟫_ℝ) • (u i - 0) = x := by
      simpa [lam] using hu.sum_inner_smul x
    have hR : ∑ j, (mu j * ⟪x, -(n : ℝ) • u j - 0⟫_ℝ) • (-(n : ℝ) • u j - 0) = x := by
      calc ∑ j, (mu j * ⟪x, -(n : ℝ) • u j - 0⟫_ℝ) • (-(n : ℝ) • u j - 0)
          = ∑ j, (((n : ℝ) / ((n : ℝ) + 1)) * ⟪x, u j⟫_ℝ) • u j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [sub_zero, real_inner_smul_right, smul_smul]; congr 1
            dsimp only [mu]; field_simp [hn_pos.ne', hn1_pos.ne']
        _ = x := hu.sum_inner_smul x
    rw [hL, hR]
  · dsimp only [lam, n]; simp_rw [sub_zero, ← Finset.smul_sum, hu.sum_eq_zero, smul_zero]
  · dsimp only [mu, n]; simp_rw [sub_zero, smul_smul, ← Finset.smul_sum, hu.sum_eq_zero, smul_zero]

/-! ### Main Theorems (Section 6, Corollary 1) -/

/-- For every convex body `K ⊆ E`, `(banachMazurDist K (closedBall 0 1)).toReal ≤ finrank ℝ E`. -/
theorem cor_dist_toReal_le_finrank {K : Set E} (hK : Convex.IsConvexBody K) :
    (ConvexBody.banachMazurDist hK.toConvexBody
      (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal ≤ (Module.finrank ℝ E : ℝ) := by
  obtain ⟨e, d, h_in, h_out⟩ := exists_affineEquiv_banachMazurDist_ball_inner hK
  let K' : Set E := (e : E → E) '' K
  have hK' : Convex.IsConvexBody K' := hK.image_affineEquiv e
  have hdist :
      ConvexBody.banachMazurDist hK'.toConvexBody (ConvexBody.closedBall (0 : E) 1 zero_le_one) =
        ConvexBody.banachMazurDist hK.toConvexBody (ConvexBody.closedBall (0 : E) 1 zero_le_one) :=
    banachMazurDist_congr_affineEquiv_left e (K := hK.toConvexBody)
      (K' := hK'.toConvexBody) (L := ConvexBody.closedBall (0 : E) 1 zero_le_one) rfl
  rw [← hdist]
  exact dist_le_finrank_of_sandwich hK' h_in (by rw [hdist]; exact h_out) rfl

/-- **Section 6, Corollary 1 (upper bound)**: for every convex body `K ⊆ E`,
`banachMazurDist K (closedBall 0 1) ≤ finrank ℝ E`. -/
theorem cor_dist_le_finrank {K : Set E} (hK : Convex.IsConvexBody K) :
    ConvexBody.banachMazurDist hK.toConvexBody
      (ConvexBody.closedBall (0 : E) 1 zero_le_one) ≤ (Module.finrank ℝ E : ℝ≥0∞) := by
  let B₁ := ConvexBody.closedBall (0 : E) 1 zero_le_one
  have hB₁_int : (interior (B₁ : Set E)).Nonempty := by
    rw [ConvexBody.coe_closedBall]
    exact (Convex.isConvexBody_closedBall (0 : E) one_pos).nonempty_interior
  rw [← ofReal_banachMazurDist_toReal hK.toConvexBody B₁ hK.nonempty_interior hB₁_int,
    ← ENNReal.ofReal_natCast (Module.finrank ℝ E)]
  exact ENNReal.ofReal_le_ofReal (cor_dist_toReal_le_finrank hK)

/-- **Section 6, Corollary 1 (`.toReal` equality characterization)**: for every convex body
`K ⊆ E`, `(banachMazurDist K (closedBall 0 1)).toReal = finrank ℝ E ↔ Convex.IsSimplex K`. -/
theorem cor_dist_toReal_eq_finrank_iff_isSimplex {K : Set E} (hK : Convex.IsConvexBody K) :
    (ConvexBody.banachMazurDist hK.toConvexBody
      (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal = (Module.finrank ℝ E : ℝ) ↔
      Convex.IsSimplex K := by
  refine ⟨fun hdBM ↦ ?_, dist_toReal_eq_finrank_of_isSimplex hK⟩
  obtain ⟨e, d, h_in, h_out⟩ := exists_affineEquiv_banachMazurDist_ball_inner hK
  let K' : Set E := (e : E → E) '' K
  have hK' : Convex.IsConvexBody K' := hK.image_affineEquiv e
  have hdist :
      ConvexBody.banachMazurDist hK'.toConvexBody (ConvexBody.closedBall (0 : E) 1 zero_le_one) =
        ConvexBody.banachMazurDist hK.toConvexBody (ConvexBody.closedBall (0 : E) 1 zero_le_one) :=
    banachMazurDist_congr_affineEquiv_left e (K := hK.toConvexBody)
      (K' := hK'.toConvexBody) (L := ConvexBody.closedBall (0 : E) 1 zero_le_one) rfl
  have hdBM' : (ConvexBody.banachMazurDist hK'.toConvexBody
      (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal = (Module.finrank ℝ E : ℝ) := by
    rw [hdist, hdBM]
  rw [hdBM] at h_out
  exact (Convex.isSimplex_image_affineEquiv e K).mp
    (isSimplex_of_sandwich_eq_finrank hK' h_in h_out hdBM')

/-- **Section 6, Corollary 1 (`cor:dist`)**: for every convex body `K ⊆ E`,
`banachMazurDist K (closedBall 0 1) = finrank ℝ E ↔ Convex.IsSimplex K`. -/
theorem cor_dist_eq_finrank_iff_isSimplex {K : Set E} (hK : Convex.IsConvexBody K) :
    ConvexBody.banachMazurDist hK.toConvexBody
      (ConvexBody.closedBall (0 : E) 1 zero_le_one) = (Module.finrank ℝ E : ℝ≥0∞) ↔
      Convex.IsSimplex K := by
  let B₁ := ConvexBody.closedBall (0 : E) 1 zero_le_one
  have hB₁_int : (interior (B₁ : Set E)).Nonempty := by
    rw [ConvexBody.coe_closedBall]
    exact (Convex.isConvexBody_closedBall (0 : E) one_pos).nonempty_interior
  have hofReal :
      ENNReal.ofReal (ConvexBody.banachMazurDist hK.toConvexBody B₁).toReal =
        ConvexBody.banachMazurDist hK.toConvexBody B₁ :=
    ofReal_banachMazurDist_toReal hK.toConvexBody B₁ hK.nonempty_interior hB₁_int
  rw [← cor_dist_toReal_eq_finrank_iff_isSimplex hK]
  conv_lhs => rw [← hofReal, ← ENNReal.ofReal_natCast (Module.finrank ℝ E)]
  exact ENNReal.ofReal_eq_ofReal_iff ENNReal.toReal_nonneg (Nat.cast_nonneg _)

end SimplexDistance

end Papers.arxiv_2602_14847
