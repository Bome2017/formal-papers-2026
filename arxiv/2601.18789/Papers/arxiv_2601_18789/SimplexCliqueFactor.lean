module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Agnijo Banerjee and Lawrence Hollom,
"Uniformly balanced $H$-factors in multicoloured complete graphs", arXiv:2601.18789 (v1),
https://arxiv.org/abs/2601.18789. Original paper copyright (c) 2026 Agnijo Banerjee and
Lawrence Hollom, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2601_18789.DoubleCounting
public import Papers.arxiv_2601_18789.HyperplanePartition
public import Papers.arxiv_2601_18789.SimplexBounds
public import Papers.arxiv_2601_18789.SubspaceProjection
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Explicit Simplex Angle Bounds and Balanced Clique-Factor Theorem (`arXiv:2601.18789v1`)

This module formalizes the explicit regular-simplex angle-cone bounds, contradictory swap
double-counting engine, and balanced clique-factor theorem from Agnijo Banerjee and Lawrence
Hollom, *Uniformly balanced $H$-factors in multicoloured complete graphs* (`arXiv:2601.18789v1`).
All theorems are proved under standard Lean axioms.

## Main declarations

* `two_add_two_div_le_norm_sq_swapVec`, `norm_sq_swapVec_single_sub_single`: exact minimum nonzero
  squared norm $2 + 2 / d$ for swap vectors of a regular unit $d$-simplex.
* `simplex_angle_small_swaps_bound`: explicit small-swap threshold $\beta_0 = 8(r - 1)^2$.
* `simplex_angle_codim_bound`: explicit codimension threshold $\beta_1 = (8 d r)^{-d}$.
* `simplex_angle_relation_bound`: explicit amplification $\eta = (8 d r)^{3 d^2}$ via Gram–Schmidt.
* `exists_contradictory_swap_of_norm_gt`, `exists_clique_factor_le_of_params`: contradictory swap
  existence and minimum-weight $K_r$-factor bound for general $(\beta_0, \beta_1, \eta)$.
* `exists_balanced_clique_factor_simplex`, `exists_balanced_clique_factor_of_isRegularUnitSimplex`,
  `exists_balanced_clique_factor`: balanced $K_r$-factor theorem for $S \subseteq \mathbb{S}^{d-1}$
  and explicit regular-simplex constant $(8 d r)^{(8 d r)^{d+1}-1}$.

## Source correspondence & errata

Corresponds to `main.tex` (`arXiv:2601.18789v1`):
 (lines 284–296, 804–819),
(lines 578–598), and  (`\eqref{eq:min-lattice-distance}`,
, ,
, lines 601–802). Errata: None.
-/

public section

namespace Papers.arxiv_2601_18789

open SimpleGraph
open scoped InnerProductSpace Matrix

/-! ### Regular Simplex Swap Lattice Bridge -/

/-- For a `d`-simplex `s`, `swapVec s.points` coincides with `simplexLatticeVec s.points`. -/
theorem swapVec_points_eq_simplexLatticeVec {d : ℕ}
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (x : Fin (d + 1) → ℤ) :
    swapVec s.points x = simplexLatticeVec s.points x := by rw [swapVec_def, simplexLatticeVec_def]

/-- Every nonzero swap vector of a regular unit `d`-simplex has squared norm `≥ 2 + 2 / d`. -/
theorem two_add_two_div_le_norm_sq_swapVec {d r : ℕ} (hd : 1 ≤ d)
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hreg : s.Regular)
    (hsphere : Set.range s.points ⊆ Metric.sphere 0 1) {x : Fin (d + 1) → ℤ}
    (hx : x ∈ swapDiffSet (d + 1) r) (hgx : swapVec s.points x ≠ 0) :
    2 + 2 / (d : ℝ) ≤ ‖swapVec s.points x‖ ^ 2 := by
  have : NeZero d := ⟨by omega⟩; rw [swapVec_points_eq_simplexLatticeVec]
  exact two_add_two_div_le_norm_sq_simplexLatticeVec
    (isRegularUnitSimplex_of_regular_mem_sphere hreg hsphere) (mem_swapDiffSet_iff.mp hx).2.1
    fun h0 ↦ hgx (h0 ▸ swapVec_zero s.points)

/-- Elementary difference `e_i - e_j` (`i ≠ j`) of regular unit `d`-simplex vertices attains
squared swap-vector norm `2 + 2 / d`. -/
theorem norm_sq_swapVec_single_sub_single {d : ℕ} (hd : 1 ≤ d)
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hreg : s.Regular)
    (hsphere : Set.range s.points ⊆ Metric.sphere 0 1) {i j : Fin (d + 1)} (hij : i ≠ j) :
    ‖swapVec s.points (Pi.single i (1 : ℤ) - Pi.single j 1)‖ ^ 2 = 2 + 2 / (d : ℝ) := by
  have : NeZero d := ⟨by omega⟩; have hs := isRegularUnitSimplex_of_regular_mem_sphere hreg hsphere
  rw [swapVec_single_sub_single, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hs.norm_points i,
    hs.norm_points j, hs.inner_eq_neg_inv hij, hs.inner_eq_neg_inv hij.symm]; ring

/-- Every nonzero swap vector of a regular unit `d`-simplex has norm strictly greater than `1`. -/
theorem one_lt_norm_swapVec_of_ne_zero {d r : ℕ} (hd : 1 ≤ d)
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hreg : s.Regular)
    (hsphere : Set.range s.points ⊆ Metric.sphere 0 1) {x : Fin (d + 1) → ℤ}
    (hx : x ∈ swapDiffSet (d + 1) r) (hgx : swapVec s.points x ≠ 0) :
    1 < ‖swapVec s.points x‖ := by
  have : NeZero d := ⟨by omega⟩; rw [swapVec_points_eq_simplexLatticeVec]
  exact one_lt_norm_simplexLatticeVec (isRegularUnitSimplex_of_regular_mem_sphere hreg hsphere)
    (mem_swapDiffSet_iff.mp hx).2.1 fun h0 ↦ hgx (h0 ▸ swapVec_zero s.points)

/-- Extraction of a linearly independent `angleCone` basis spanning `angleConeSpan`. -/
private theorem exists_angleConeSpan_basis {d r : ℕ}
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hs : IsRegularUnitSimplex s)
    (w : EuclideanSpace ℝ (Fin d)) (θ : ℝ) :
    ∃ z : Fin (Module.finrank ℝ (angleConeSpan (d + 1) r s.points w θ)) → Fin (d + 1) → ℤ,
      (∀ a, z a ∈ angleCone (d + 1) r s.points w θ) ∧ (∀ a, ∑ i, z a i = 0) ∧
      (∀ a, ‖swapVec s.points (z a)‖ ≤ 4 * (r : ℝ)) ∧
      LinearIndependent ℝ (fun a ↦ swapVec s.points (z a)) ∧
      Submodule.span ℝ (Set.range fun a ↦ swapVec s.points (z a)) =
        angleConeSpan (d + 1) r s.points w θ := by
  let U := angleConeSpan (d + 1) r s.points w θ
  obtain ⟨B, hBT, hspanB, hliB⟩ := exists_linearIndependent ℝ
    (swapVec s.points '' (angleCone (d + 1) r s.points w θ : Set (Fin (d + 1) → ℤ)))
  let _ : Fintype B :=
    (((angleCone (d + 1) r s.points w θ).finite_toSet.image (swapVec s.points)).subset hBT).fintype
  have hspan_U : Submodule.span ℝ (Set.range ((↑) : B → EuclideanSpace ℝ (Fin d))) = U := by
    rw [Subtype.range_coe, hspanB, ← angleConeSpan_def]
  have hcardB : Fintype.card B = Module.finrank ℝ U := by
    have h1 := finrank_span_eq_card hliB; rw [hspan_U] at h1; exact h1.symm
  let eB : Fin (Module.finrank ℝ U) ≃ B := (Fintype.equivFinOfCardEq hcardB).symm
  choose z hz_cone hz_eq using fun a : Fin (Module.finrank ℝ U) ↦ hBT (eB a).2
  have hv_eq : (fun a ↦ swapVec s.points (z a)) =
      fun a ↦ ((eB a : B) : EuclideanSpace ℝ (Fin d)) := funext hz_eq
  have hz_X : ∀ a, z a ∈ swapDiffSet (d + 1) r := fun a ↦ angleCone_subset_swapDiffSet (hz_cone a)
  have hrange : Set.range (fun a ↦ swapVec s.points (z a)) =
      Set.range ((↑) : B → EuclideanSpace ℝ (Fin d)) := by
    ext x; simp only [Set.mem_range, hz_eq]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨eB a, ha⟩, fun ⟨b, hb⟩ ↦ ⟨eB.symm b, by simpa using hb⟩⟩
  exact ⟨z, hz_cone, fun a ↦ (mem_swapDiffSet_iff.mp (hz_X a)).2.1,
    fun a ↦ norm_swapVec_le_four_mul (fun i ↦ (hs.norm_points i).le) (hz_X a),
    hv_eq ▸ hliB.comp eB eB.injective, by rw [hrange, hspan_U]⟩

/-! ### Explicit Small-Swap Threshold for Regular Simplices -/

/-- Explicit small-swap inclusion bound for regular unit simplices: when
`8 * (r - 1) ^ 2 / ‖w‖ ≤ sin θ`, every small swap belongs to `angleCone (d + 1) r s.points w θ`. -/
theorem simplex_angle_small_swaps_bound {d r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r)
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hreg : s.Regular)
    (hsphere : Set.range s.points ⊆ Metric.sphere 0 1) {w : EuclideanSpace ℝ (Fin d)} {θ : ℝ}
    (hw : w ≠ 0) (hsin : 8 * ((r : ℝ) - 1) ^ 2 / ‖w‖ ≤ Real.sin θ)
    {x : Fin (d + 1) → ℤ} (hsmall : IsSmallSwap r s.points w x) :
    x ∈ angleCone (d + 1) r s.points w θ := by
  rcases (isSmallSwap_iff r s.points w x).mp hsmall with ⟨hx, hinner⟩
  refine mem_angleCone_iff.mpr ⟨hx, ?_⟩
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hL_pos : (0 : ℝ) < 8 * ((r : ℝ) - 1) ^ 2 := by nlinarith
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  by_cases hgx : swapVec s.points x = 0
  · rw [swapAngle_of_swapVec_eq_zero w hgx, Real.sin_zero]
    exact (div_pos hL_pos hw_pos).trans_le hsin
  · have hnorm_gt := one_lt_norm_swapVec_of_ne_zero hd hreg hsphere hx hgx
    rw [sin_swapAngle_eq hgx hw, real_inner_comm]
    exact ((div_le_div_of_nonneg_right hinner (mul_pos (zero_lt_one.trans hnorm_gt) hw_pos).le
      ).trans_lt (div_lt_div_of_pos_left hL_pos (mul_pos one_pos hw_pos)
      (mul_lt_mul_of_pos_right hnorm_gt hw_pos))).trans_le ((one_mul ‖w‖).symm ▸ hsin)

/-! ### Explicit Angle-Cone Codimension Bound for Regular Simplices -/

/-- An alternating map vanishes on `A.piecewise (fun a ↦ c a • w₀) u` whenever `2 ≤ A.card`. -/
private theorem alternating_piecewise_smul_eq_zero {d : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] (D : E [⋀^Fin d]→ₗ[ℝ] ℝ) (w₀ : E) (c : Fin d → ℝ) (u : Fin d → E)
    {A : Finset (Fin d)} (hcard : 2 ≤ A.card) :
    D (A.piecewise (fun a ↦ c a • w₀) u) = 0 := by
  obtain ⟨a₁, ha₁, a₂, ha₂, ha₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  let f := A.piecewise (fun a ↦ c a • w₀) u
  let f₁ := Function.update f a₁ w₀; let f₂ := Function.update f₁ a₂ w₀
  have hf : Function.update f a₁ (c a₁ • w₀) = f :=
    Function.update_eq_self_iff.mpr (Finset.piecewise_eq_of_mem A (fun a ↦ c a • w₀) u ha₁).symm
  have hf₁ : Function.update f₁ a₂ (c a₂ • w₀) = f₁ := by
    rw [Function.update_eq_self_iff]
    simp [f₁, ha₁₂.symm, f, Finset.piecewise_eq_of_mem A (fun a ↦ c a • w₀) u ha₂]
  have h1 : D f = c a₁ • D f₁ := hf ▸ D.map_update_smul f a₁ (c a₁) w₀
  have h2 : D f₁ = c a₂ • D f₂ := hf₁ ▸ D.map_update_smul f₁ a₂ (c a₂) w₀
  have h3 : D f₂ = 0 := D.map_eq_zero_of_eq f₂ (by simp [f₂, f₁, ha₁₂]) ha₁₂
  change D f = 0; rw [h1, h2, h3]; simp

/-- Cross-section Hadamard determinant bound for `u a + c a • w₀` with `u ⊥ w₀`, `‖w₀‖ = 1`. -/
private theorem norm_det_le_sum_abs_mul_pow {d : ℕ} {w₀ : EuclideanSpace ℝ (Fin d)}
    (hw₀_norm : ‖w₀‖ = 1) {u : Fin d → EuclideanSpace ℝ (Fin d)} (hu_orth : ∀ a, u a ∈ (ℝ ∙ w₀)ᗮ)
    {M : ℝ} (hu_norm : ∀ a, ‖u a‖ ≤ M) (c : Fin d → ℝ) :
    ‖(EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det (fun a ↦ u a + c a • w₀)‖ ≤
      (∑ j : Fin d, |c j|) * M ^ (d - 1) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ; let D := b.toBasis.det
  have hw₀_ne : w₀ ≠ 0 := fun h ↦ by simp [h] at hw₀_norm
  have hdet_u : D u = 0 := by
    have hnot_li : ¬ LinearIndependent ℝ u := fun hli ↦ by
      have hli' : LinearIndependent ℝ (fun a : Fin d ↦ (⟨u a, hu_orth a⟩ : (ℝ ∙ w₀)ᗮ)) :=
        LinearIndependent.of_comp (Submodule.subtype (ℝ ∙ w₀)ᗮ) hli
      have hle : d ≤ Module.finrank ℝ (ℝ ∙ w₀)ᗮ := by simpa using hli'.fintype_card_le_finrank
      have hspan : Module.finrank ℝ (ℝ ∙ w₀) = 1 := finrank_span_singleton hw₀_ne
      have htop : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
      have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ w₀); omega
    rw [Module.Basis.det_apply]
    refine Matrix.det_eq_zero_of_not_linearIndependent_cols fun hcols ↦ hnot_li ?_
    have heq : (b.toBasis.equivFun.toLinearMap ∘ u) = fun a ↦ (b.toBasis.toMatrix u)ᵀ a := by
      ext a i; simp [Module.Basis.toMatrix_apply]
    exact LinearIndependent.of_comp b.toBasis.equivFun.toLinearMap (heq.symm ▸ hcols)
  have hexpand : D (fun a ↦ u a + c a • w₀) =
      ∑ A : Finset (Fin d), D (A.piecewise (fun a ↦ c a • w₀) u) := by
    rw [show (fun a ↦ u a + c a • w₀) = (fun a ↦ c a • w₀) + u by ext a; exact add_comm _ _]
    exact D.map_add_univ (fun a ↦ c a • w₀) u
  have hfilter : ∑ A : Finset (Fin d), D (A.piecewise (fun a ↦ c a • w₀) u) =
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin d) ↦ A.card = 1),
        D (A.piecewise (fun a ↦ c a • w₀) u) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun A _ hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    rcases Nat.lt_trichotomy A.card 1 with h0 | h1 | h2
    · obtain rfl : A = ∅ := Finset.card_eq_zero.mp (by omega); simpa using hdet_u
    · exact absurd h1 hnot
    · exact alternating_piecewise_smul_eq_zero D w₀ c u h2
  have hsingle : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin d) ↦ A.card = 1),
        D (A.piecewise (fun a ↦ c a • w₀) u) = ∑ j : Fin d, c j * D (Function.update u j w₀) := by
    rw [show Finset.univ.filter (fun A : Finset (Fin d) ↦ A.card = 1) =
        Finset.univ.image (fun j : Fin d ↦ ({j} : Finset (Fin d))) by
        ext A; simp [Finset.card_eq_one, eq_comm],
      Finset.sum_image (fun i _ j _ hij ↦ Finset.singleton_injective hij)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ({j} : Finset (Fin d)).piecewise (fun a ↦ c a • w₀) u =
        Function.update u j (c j • w₀) by ext a; by_cases ha : a = j <;> simp [ha],
      D.map_update_smul, smul_eq_mul]
  rw [hexpand, hfilter, hsingle, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_); rw [Real.norm_eq_abs, abs_mul]
  refine mul_le_mul_of_nonneg_left ((b.norm_det_le_prod_norm _).trans ?_) (abs_nonneg (c j))
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self, hw₀_norm,
    one_mul]
  calc ∏ a ∈ Finset.univ.erase j, ‖Function.update u j w₀ a‖
      ≤ ∏ _a ∈ Finset.univ.erase j, M := by
        gcongr with a ha; rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]; exact hu_norm a
    _ = M ^ (d - 1) := by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]

/-- Explicit codimension bound for regular unit simplices: for `0 ≤ θ < arcsin ((8 d r) ^ (-d))`,
the subspace `angleConeSpan (d + 1) r s.points w θ` has codimension at least `1` in
`EuclideanSpace ℝ (Fin d)`. -/
theorem simplex_angle_codim_bound {d r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r)
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hreg : s.Regular)
    (hsphere : Set.range s.points ⊆ Metric.sphere 0 1) {w : EuclideanSpace ℝ (Fin d)} {θ : ℝ}
    (hw : w ≠ 0) (hθ₀ : 0 ≤ θ) (hθ : θ < Real.arcsin (((8 * (d : ℝ) * r) ^ d)⁻¹)) :
    Module.finrank ℝ (angleConeSpan (d + 1) r s.points w θ) + 1 ≤ d := by
  have : NeZero d := ⟨by omega⟩; let E := EuclideanSpace ℝ (Fin d)
  have hs := isRegularUnitSimplex_of_regular_mem_sphere hreg hsphere
  let β₁ : ℝ := ((8 * (d : ℝ) * r) ^ d)⁻¹
  have hdR : (1 : ℝ) ≤ d := mod_cast hd; have hrR : (2 : ℝ) ≤ r := mod_cast hr
  have hβ₁_pos : 0 < β₁ := by positivity
  have hβ₁_le_one : β₁ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith))
  have hsin_lt : Real.sin θ < β₁ :=
    (Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hθ.le.trans (Real.arcsin_le_pi_div_two β₁)⟩
      ⟨Real.neg_pi_div_two_le_arcsin β₁, Real.arcsin_le_pi_div_two β₁⟩ hθ).trans_eq
      (Real.sin_arcsin (by linarith) hβ₁_le_one)
  have hle_d : Module.finrank ℝ (angleConeSpan (d + 1) r s.points w θ) ≤ d := by
    simpa [finrank_euclideanSpace_fin] using
      Submodule.finrank_le (angleConeSpan (d + 1) r s.points w θ)
  by_contra! hgt
  have hfin_eq : Module.finrank ℝ (angleConeSpan (d + 1) r s.points w θ) = d := by omega
  obtain ⟨z₀, hz₀_cone, hz₀_sum, hv₀_norm, hli₀, _⟩ := exists_angleConeSpan_basis hs w θ
  let z : Fin d → Fin (d + 1) → ℤ := z₀ ∘ finCongr hfin_eq.symm
  let v : Fin d → E := fun a ↦ swapVec s.points (z a)
  have hli : LinearIndependent ℝ v := hli₀.comp _ (finCongr hfin_eq.symm).injective
  have hv_lat : (fun a ↦ simplexLatticeVec s.points (z a)) = v :=
    funext fun a ↦ (swapVec_points_eq_simplexLatticeVec s (z a)).symm
  have hdet_gt : 1 < ‖(EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det v‖ :=
    hv_lat ▸ one_lt_norm_det_simplexLatticeVec hs z (fun _ ↦ hz₀_sum _) (hv_lat.symm ▸ hli)
  let w₀ : E := ‖w‖⁻¹ • w; have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hw₀_norm : ‖w₀‖ = 1 := norm_smul_inv_norm hw
  let c : Fin d → ℝ := fun a ↦ ⟪v a, w₀⟫_ℝ; let u : Fin d → E := fun a ↦ v a - c a • w₀
  have hu_orth : ∀ a, u a ∈ (ℝ ∙ w₀)ᗮ := fun a ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    simp [u, c, inner_sub_left, real_inner_smul_left, hw₀_norm]
  have hu_norm : ∀ a, ‖u a‖ ≤ 4 * (r : ℝ) := fun a ↦ by
    have horth : ⟪u a, c a • w₀⟫_ℝ = 0 := by
      rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hu_orth a),
        mul_zero]
    have hpyth : ‖v a‖ ^ 2 = ‖u a‖ ^ 2 + ‖c a • w₀‖ ^ 2 := by
      rw [show v a = u a + c a • w₀ by simp [u], @norm_add_sq_real E _ _ (u a) (c a • w₀), horth,
        mul_zero, add_zero]
    exact (by nlinarith [sq_nonneg ‖c a • w₀‖, norm_nonneg (u a), norm_nonneg (v a)] :
      ‖u a‖ ≤ ‖v a‖).trans (hv₀_norm _)
  have hc_bound : ∀ a, |c a| ≤ 4 * (r : ℝ) * β₁ := fun a ↦ by
    have hv_ne : v a ≠ 0 := hli.ne_zero a
    have hvw_lt : |⟪v a, w⟫_ℝ| < 4 * (r : ℝ) * ‖w‖ * β₁ :=
      ((abs_inner_lt_of_mem_angleCone hw (hz₀_cone _) hv_ne).trans
        (mul_lt_mul_of_pos_left hsin_lt (mul_pos (norm_pos_iff.mpr hv_ne) hw_pos))).trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hv₀_norm _) hw_pos.le) hβ₁_pos.le)
    rw [show |c a| = ‖w‖⁻¹ * |⟪v a, w⟫_ℝ| by
      simp [c, w₀, real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hw_pos)]]
    exact (mul_le_mul_of_nonneg_left hvw_lt.le (inv_pos.mpr hw_pos).le).trans_eq (by field_simp)
  have hdet_le := norm_det_le_sum_abs_mul_pow hw₀_norm hu_orth hu_norm c
  rw [show (fun a ↦ u a + c a • w₀) = v by ext a; simp [u]] at hdet_le
  have hsum_c : ∑ j : Fin d, |c j| ≤ (d : ℝ) * (4 * (r : ℝ) * β₁) :=
    (Finset.sum_le_sum fun j _ ↦ hc_bound j).trans_eq (by simp)
  have hd_le_pow : (d : ℝ) ≤ (2 * (d : ℝ)) ^ d :=
    (show (d : ℝ) ≤ (2 * (d : ℝ)) ^ 1 by simp; linarith).trans (pow_le_pow_right₀ (by linarith) hd)
  have hprod_le_one : ((d : ℝ) * (4 * (r : ℝ) * β₁)) * (4 * (r : ℝ)) ^ (d - 1) ≤ 1 := by
    calc ((d : ℝ) * (4 * (r : ℝ) * β₁)) * (4 * (r : ℝ)) ^ (d - 1)
        = (d : ℝ) * ((4 * (r : ℝ)) * (4 * (r : ℝ)) ^ (d - 1)) * β₁ := by ring
      _ ≤ (2 * (d : ℝ)) ^ d * (4 * (r : ℝ)) ^ d * β₁ := by
          rw [← pow_succ', Nat.sub_add_cancel hd]; gcongr
      _ = (8 * (d : ℝ) * r) ^ d * β₁ := by rw [← mul_pow]; congr 2; ring
      _ = 1 := mul_inv_cancel₀ (by positivity)
  linarith [hdet_le.trans ((mul_le_mul_of_nonneg_right hsum_c (by positivity)).trans hprod_le_one)]

/-! ### Explicit Angle-Relation Bound via Gram–Schmidt Recursion -/

/-- Altitude lower bound `((8 d r) ^ d)⁻¹ ≤ ‖gramSchmidt ℝ v p‖` for simplex swap vectors. -/
private theorem inv_pow_le_norm_gramSchmidt {d m r : ℕ} [NeZero d] (hd : 1 ≤ d) (hr : 2 ≤ r)
    (hmd : m ≤ d) {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hs : IsRegularUnitSimplex s)
    (z : Fin m → Fin (d + 1) → ℤ) (hz_sum : ∀ a, ∑ i, z a i = 0)
    (hv_norm : ∀ a, ‖swapVec s.points (z a)‖ ≤ 4 * (r : ℝ))
    (hli : LinearIndependent ℝ (fun a ↦ swapVec s.points (z a))) (p : Fin m) :
    ((8 * (d : ℝ) * r) ^ d)⁻¹ ≤
      ‖InnerProductSpace.gramSchmidt ℝ (fun a ↦ swapVec s.points (z a)) p‖ := by
  let E := EuclideanSpace ℝ (Fin d); let v : Fin m → E := fun a ↦ swapVec s.points (z a)
  let u_gs := InnerProductSpace.gramSchmidt ℝ v; let y := InnerProductSpace.gramSchmidtNormed ℝ v
  have hy : Orthonormal ℝ y := InnerProductSpace.gramSchmidtNormed_orthonormal hli
  let idx : Fin (p.1 + 1) → Fin m := Fin.castLE p.2
  let z' := z ∘ idx; let v' := v ∘ idx; let y' := y ∘ idx
  have hli' : LinearIndependent ℝ v' := hli.comp idx (Fin.castLE_injective p.2)
  have hy' : Orthonormal ℝ y' := hy.comp idx (Fin.castLE_injective p.2)
  have hv'_lat : (fun q ↦ simplexLatticeVec s.points (z' q)) = v' :=
    funext fun q ↦ (swapVec_points_eq_simplexLatticeVec s (z' q)).symm
  have hdet_gt : 1 < (Matrix.gram ℝ v').det :=
    hv'_lat ▸ one_lt_det_gram_simplexLatticeVec hs z' (fun q ↦ hz_sum (idx q))
      (hv'_lat.symm ▸ hli') (Nat.succ_pos p.1)
  have hv'_mem : ∀ q : Fin (p.1 + 1), v' q ∈ Submodule.span ℝ (Set.range y') := fun q ↦ by
    have hmem1 := InnerProductSpace.mem_span_gramSchmidt ℝ v
      (show idx q ≤ p from Fin.le_def.mpr (Nat.le_of_lt_succ q.2))
    rw [← InnerProductSpace.span_gramSchmidtNormed v (Set.Iic p)] at hmem1
    refine Submodule.span_mono ?_ hmem1
    rintro _ ⟨k, hk, rfl⟩; exact ⟨⟨k.1, Nat.lt_succ_of_le (Fin.le_def.mp hk)⟩, rfl⟩
  let R : Matrix (Fin (p.1 + 1)) (Fin (p.1 + 1)) ℝ := Matrix.of fun i q ↦ ⟪y' i, v' q⟫_ℝ
  have hgram_eq : Rᵀ * R = Matrix.gram ℝ v' := by
    ext a b
    have hva : v' a = ∑ i : Fin (p.1 + 1), ⟪y' i, v' a⟫_ℝ • y' i :=
      (Submodule.starProjection_eq_self_iff.mpr (hv'_mem a)).symm.trans
        (starProjection_eq_sum_of_orthonormal hy' rfl (v' a))
    calc (Rᵀ * R) a b = ∑ i : Fin (p.1 + 1), ⟪y' i, v' a⟫_ℝ * ⟪y' i, v' b⟫_ℝ := by
          simp [Matrix.mul_apply, R]
      _ = ⟪∑ i : Fin (p.1 + 1), ⟪y' i, v' a⟫_ℝ • y' i, v' b⟫_ℝ := by
          rw [sum_inner]; simp [real_inner_smul_left]
      _ = Matrix.gram ℝ v' a b := by rw [← hva]; rfl
  have hR_tri : R.IsUpperTriangular := fun i q hqi ↦ by
    simp only [R, Matrix.of_apply, y', v', y, Function.comp_apply,
      InnerProductSpace.gramSchmidtNormed, RCLike.ofReal_real_eq_id, id_eq, real_inner_smul_left]
    rw [InnerProductSpace.gramSchmidt_inv_triangular ℝ v (Fin.lt_def.mpr hqi), mul_zero]
  have hR_det_gt : 1 < |R.det| := by
    rw [← hgram_eq, Matrix.det_mul, Matrix.det_transpose, ← sq, ← sq_abs] at hdet_gt
    exact (one_lt_sq_iff₀ (abs_nonneg _)).mp hdet_gt
  have hlast_eq : R (Fin.last p.1) (Fin.last p.1) = ‖u_gs p‖ := by
    have hidx_last : idx (Fin.last p.1) = p := Fin.ext rfl
    have hu_ne : u_gs p ≠ 0 := InnerProductSpace.gramSchmidt_ne_zero p hli
    have hinner_u : ⟪u_gs p, v p⟫_ℝ = ‖u_gs p‖ ^ 2 := by
      conv_lhs => rw [InnerProductSpace.gramSchmidt_def'' ℝ v p]
      rw [inner_add_right, real_inner_self_eq_norm_sq, inner_sum, Finset.sum_eq_zero fun k hk ↦ by
        rw [real_inner_smul_right,
          InnerProductSpace.gramSchmidt_orthogonal ℝ v (Finset.mem_Iio.mp hk).ne', mul_zero],
        add_zero]
    simp only [R, Matrix.of_apply, y', v', Function.comp_apply, hidx_last, y,
      InnerProductSpace.gramSchmidtNormed, RCLike.ofReal_real_eq_id, id_eq, real_inner_smul_left]
    change ‖u_gs p‖⁻¹ * ⟪u_gs p, v p⟫_ℝ = ‖u_gs p‖
    rw [hinner_u]; have : 0 < ‖u_gs p‖ := norm_pos_iff.mpr hu_ne; field_simp
  have hprod_le : |R.det| ≤ (4 * (r : ℝ)) ^ p.1 * ‖u_gs p‖ := by
    rw [Matrix.det_of_isUpperTriangular hR_tri, Finset.abs_prod, Fin.prod_univ_castSucc, hlast_eq,
      abs_of_nonneg (norm_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ∏ q : Fin p.1, |R q.castSucc q.castSucc| ≤ ∏ _q : Fin p.1, (4 * (r : ℝ)) := by
          gcongr with q; exact (abs_real_inner_le_norm (y' q.castSucc) (v' q.castSucc)).trans
            (by rw [hy'.1 q.castSucc, one_mul]; exact hv_norm (idx q.castSucc))
      _ = (4 * (r : ℝ)) ^ p.1 := by simp
  have hdR : (1 : ℝ) ≤ d := mod_cast hd; have hrR : (2 : ℝ) ≤ r := mod_cast hr
  have hpow_le : (4 * (r : ℝ)) ^ p.1 ≤ (8 * (d : ℝ) * r) ^ d :=
    (pow_le_pow_right₀ (by linarith) (p.2.le.trans hmd)).trans
      (pow_le_pow_left₀ (by positivity) (by nlinarith) d)
  have h1_lt : 1 < (8 * (d : ℝ) * r) ^ d * ‖u_gs p‖ :=
    hR_det_gt.trans_le (hprod_le.trans (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)))
  rw [inv_eq_one_div, div_le_iff₀' (by positivity)]; exact h1_lt.le

/-- Recursive upper bound on triangular transition coefficients of `gramSchmidtNormed ℝ v`. -/
private theorem exists_gramSchmidt_triangular_coeffs {m r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hm : 1 ≤ m) (hr : 2 ≤ r)
    {v : Fin m → E} (hli : LinearIndependent ℝ v) (hv_norm : ∀ p, ‖v p‖ ≤ 4 * (r : ℝ))
    {D : ℝ} (hD_pos : 0 < D) (hD_le : D ≤ 1)
    (hu_norm : ∀ p, D ≤ ‖InnerProductSpace.gramSchmidt ℝ v p‖) :
    ∃ a : Fin m → Fin m → ℝ,
      (∀ p, InnerProductSpace.gramSchmidtNormed ℝ v p = ∑ q : Fin m, a p q • v q) ∧
      (∀ p q, |a p q| ≤ (4 * (m : ℝ) * r * D⁻¹) ^ m) := by
  let u_gs := InnerProductSpace.gramSchmidt ℝ v; let y := InnerProductSpace.gramSchmidtNormed ℝ v
  have hy : Orthonormal ℝ y := InnerProductSpace.gramSchmidtNormed_orthonormal hli
  let U := Submodule.span ℝ (Set.range v); let bV : Module.Basis (Fin m) ℝ U := .span hli
  have hy_mem : ∀ p : Fin m, y p ∈ U := fun p ↦ by
    have hspan : Submodule.span ℝ (Set.range y) = U :=
      (InnerProductSpace.span_gramSchmidtNormed_range v).trans
        (InnerProductSpace.span_gramSchmidt ℝ v)
    exact hspan ▸ Submodule.subset_span (Set.mem_range_self p)
  let yU : Fin m → U := fun p ↦ ⟨y p, hy_mem p⟩; let a (p q : Fin m) : ℝ := bV.repr (yU p) q
  have hbV_coe : ∀ q : Fin m, ((bV q : U) : E) = v q := Module.Basis.coe_span_apply hli
  have hy_eq : ∀ p : Fin m, y p = ∑ q : Fin m, a p q • v q := fun p ↦ by
    have hsum := congrArg (U.subtype : U → E) (bV.sum_repr (yU p))
    simp only [map_sum, map_smul, Submodule.coe_subtype, hbV_coe] at hsum; exact hsum.symm
  have ha_zero : ∀ p q : Fin m, p < q → a p q = 0 := fun p q hpq ↦ by
    have hmem_v : y p ∈ Submodule.span ℝ (v '' Set.Iic p) := by
      rw [← InnerProductSpace.span_gramSchmidt_Iic ℝ v p,
        ← InnerProductSpace.span_gramSchmidtNormed v (Set.Iic p)]
      exact Submodule.subset_span ⟨p, Set.mem_Iic.mpr le_rfl, rfl⟩
    have hmap_eq : (Submodule.span ℝ (bV '' Set.Iic p)).map U.subtype =
        Submodule.span ℝ (v '' Set.Iic p) := by
      rw [Submodule.map_span, ← Set.image_comp]; congr 1; ext q; simp [hbV_coe]
    rw [← hmap_eq] at hmem_v; obtain ⟨z, hz, hzy⟩ := hmem_v
    obtain rfl : z = yU p := Subtype.ext hzy; by_contra hne
    exact not_le_of_gt hpq (bV.repr_support_subset_of_mem_span (Set.Iic p) hz
      (Finsupp.mem_support_iff.mpr hne))
  have hrel_u : ∀ p : Fin m, ‖u_gs p‖ • yU p = bV p - ∑ i ∈ Finset.Iio p, ⟪y i, v p⟫_ℝ • yU i :=
    fun p ↦ Subtype.ext <| by
      have hnorm_ne := norm_ne_zero_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero p hli)
      simp only [Submodule.coe_smul_of_tower, Submodule.coe_sub, Submodule.coe_sum, hbV_coe, yU]
      have hlhs : ‖u_gs p‖ • y p = u_gs p := by
        change ‖u_gs p‖ • (‖u_gs p‖⁻¹ • u_gs p) = u_gs p
        rw [smul_smul, mul_inv_cancel₀ hnorm_ne, one_smul]
      rw [hlhs, eq_sub_iff_add_eq]; conv_rhs => rw [InnerProductSpace.gramSchmidt_def'' ℝ v p]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [y, InnerProductSpace.gramSchmidtNormed, RCLike.ofReal_real_eq_id, id_eq,
        real_inner_smul_left, smul_smul]; congr 1; ring
  let eval_repr (q : Fin m) : U →ₗ[ℝ] ℝ := (Finsupp.lapply q).comp bV.repr.toLinearMap
  have ha_diag : ∀ p : Fin m, a p p = ‖u_gs p‖⁻¹ := fun p ↦ by
    have hrepr := congrArg (eval_repr p) (hrel_u p)
    simp only [eval_repr, map_smul, map_sub, map_sum, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply, smul_eq_mul, Module.Basis.repr_self,
      Finsupp.single_eq_same] at hrepr
    rw [Finset.sum_eq_zero fun i hi ↦ by
      change ⟪y i, v p⟫_ℝ * a i p = 0; rw [ha_zero i p (Finset.mem_Iio.mp hi), mul_zero],
      sub_zero] at hrepr
    exact eq_inv_of_mul_eq_one_right hrepr
  have ha_rec : ∀ p q : Fin m, q < p →
      ‖u_gs p‖ * a p q = -∑ i ∈ Finset.Ico q p, ⟪y i, v p⟫_ℝ * a i q := fun p q hqp ↦ by
    have hrepr := congrArg (eval_repr q) (hrel_u p)
    simp only [eval_repr, map_smul, map_sub, map_sum, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, Finsupp.lapply_apply, smul_eq_mul, Module.Basis.repr_self]
      at hrepr
    rw [Finsupp.single_eq_of_ne hqp.ne, zero_sub] at hrepr
    change ‖u_gs p‖ * a p q = -∑ i ∈ Finset.Iio p, ⟪y i, v p⟫_ℝ * a i q at hrepr
    rw [hrepr, neg_inj]; symm
    refine Finset.sum_subset (fun i hi ↦ Finset.mem_Iio.mpr (Finset.mem_Ico.mp hi).2)
      fun i hi hnot ↦ ?_
    have hiq : i < q := by
      have := Finset.mem_Iio.mp hi; have := Finset.mem_Ico.not.mp hnot; omega
    rw [ha_zero i q hiq, mul_zero]
  have hmR : (1 : ℝ) ≤ m := mod_cast hm; have hrR : (2 : ℝ) ≤ r := mod_cast hr
  let K : ℝ := 4 * (m : ℝ) * r * D⁻¹; have h4mr : (1 : ℝ) ≤ 4 * (m : ℝ) * r := by nlinarith
  have hK_ge_one : 1 ≤ K := one_le_mul_of_one_le_of_one_le h4mr ((one_le_inv₀ hD_pos).mpr hD_le)
  have hind : ∀ d_pq : ℕ, ∀ p q : Fin m, q ≤ p → p.1 - q.1 = d_pq →
      |a p q| ≤ K ^ d_pq * D⁻¹ := fun d_pq ↦ by
    induction d_pq using Nat.strong_induction_on with
    | ind d_pq ih =>
      intro p q hqp hdiff; rcases eq_or_lt_of_le hqp with rfl | hlt
      · obtain rfl : d_pq = 0 := by omega
        rw [pow_zero, one_mul, ha_diag q, abs_inv, abs_of_nonneg (norm_nonneg _)]
        exact inv_anti₀ hD_pos (hu_norm q)
      · have hu_pos : 0 < ‖u_gs p‖ := hD_pos.trans_le (hu_norm p)
        have hlt' : q.1 < p.1 := Fin.lt_def.mp hlt; have hd_pos : 1 ≤ d_pq := by omega
        have hmul_abs : ‖u_gs p‖ * |a p q| ≤ ∑ i ∈ Finset.Ico q p, |⟪y i, v p⟫_ℝ| * |a i q| := by
          have h1 := congrArg abs (ha_rec p q hlt)
          rw [abs_mul, abs_of_pos hu_pos, abs_neg] at h1; rw [h1]
          exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun i _ ↦ abs_mul _ _)
        have hterm : ∀ i ∈ Finset.Ico q p,
            |⟪y i, v p⟫_ℝ| * |a i q| ≤ 4 * (r : ℝ) * (K ^ (d_pq - 1) * D⁻¹) := fun i hi ↦ by
          rcases Finset.mem_Ico.mp hi with ⟨hqi, hip⟩
          have hqi' := Fin.le_def.mp hqi; have hip' := Fin.lt_def.mp hip
          exact mul_le_mul ((abs_real_inner_le_norm (y i) (v p)).trans
            (by rw [hy.1 i, one_mul]; exact hv_norm p))
            ((ih (i.1 - q.1) (by omega) i q hqi rfl).trans
              (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK_ge_one (by omega)) (by positivity)))
            (abs_nonneg _) (by positivity)
        have hcard : (Finset.Ico q p).card ≤ m :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
        have hsum_le : ∑ i ∈ Finset.Ico q p, |⟪y i, v p⟫_ℝ| * |a i q| ≤
            (m : ℝ) * (4 * (r : ℝ) * (K ^ (d_pq - 1) * D⁻¹)) :=
          (Finset.sum_le_card_nsmul _ _ _ hterm).trans (by rw [nsmul_eq_mul]; gcongr)
        have hapq_le : |a p q| ≤ D⁻¹ * ((m : ℝ) * (4 * (r : ℝ) * (K ^ (d_pq - 1) * D⁻¹))) := by
          have hdiv := (le_div_iff₀' hu_pos).mpr (hmul_abs.trans hsum_le)
          rw [div_eq_inv_mul] at hdiv
          exact hdiv.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hD_pos (hu_norm p))
            (by positivity))
        exact hapq_le.trans_eq ((by dsimp [K]; ring :
          D⁻¹ * ((m : ℝ) * (4 * (r : ℝ) * (K ^ (d_pq - 1) * D⁻¹))) =
            (K * K ^ (d_pq - 1)) * D⁻¹).trans (by rw [← pow_succ', Nat.sub_add_cancel hd_pos]))
  refine ⟨a, hy_eq, fun p q ↦ ?_⟩
  rcases lt_or_ge p q with hpq | hqp
  · rw [ha_zero p q hpq, abs_zero]; positivity
  · have hD_le_K : D⁻¹ ≤ K := le_mul_of_one_le_left (inv_nonneg.mpr hD_pos.le) h4mr
    exact ((hind (p.1 - q.1) p q hqp rfl).trans
      (mul_le_mul_of_nonneg_left hD_le_K (by positivity))).trans
      ((pow_succ K _).symm.trans_le (pow_le_pow_right₀ hK_ge_one (by omega)))

/-- Explicit angle amplification bound for regular unit simplices (`w ≠ 0`, `θ ∈ [0, π / 2]`):
`sin (angleToConeOrthogonal (d + 1) r s.points w θ) ≤ (8 d r) ^ (3 d ^ 2) * sin θ`. -/
theorem simplex_angle_relation_bound {d r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r)
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hreg : s.Regular)
    (hsphere : Set.range s.points ⊆ Metric.sphere 0 1) {w : EuclideanSpace ℝ (Fin d)} {θ : ℝ}
    (hw : w ≠ 0) (hθ₀ : 0 ≤ θ) (hθ : θ ≤ Real.pi / 2) :
    Real.sin (angleToConeOrthogonal (d + 1) r s.points w θ) ≤
      (8 * (d : ℝ) * r) ^ (3 * d ^ 2) * Real.sin θ := by
  have : NeZero d := ⟨by omega⟩; have hs := isRegularUnitSimplex_of_regular_mem_sphere hreg hsphere
  let U := angleConeSpan (d + 1) r s.points w θ; let m := Module.finrank ℝ U
  have hmd : m ≤ d := by simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le U
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hθ₀ (by linarith [Real.pi_pos])
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [sin_angleToConeOrthogonal_eq hw, div_le_iff₀ hw_pos]
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · rw [show U.starProjection w = 0 by simp [Submodule.finrank_eq_zero.mp hm0], norm_zero]
    positivity
  · obtain ⟨z, hz_cone, hz_sum, hv_norm, hli, hspan_v⟩ := exists_angleConeSpan_basis hs w θ
    let v := fun a ↦ swapVec s.points (z a)
    have hv_inner : ∀ a, |⟪v a, w⟫_ℝ| ≤ 4 * (r : ℝ) * ‖w‖ * Real.sin θ := fun a ↦
      (abs_inner_lt_of_mem_angleCone hw (hz_cone a) (hli.ne_zero a)).le.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hv_norm a) hw_pos.le) hsin_nn)
    let D : ℝ := ((8 * (d : ℝ) * r) ^ d)⁻¹; let y := InnerProductSpace.gramSchmidtNormed ℝ v
    have hdR : (1 : ℝ) ≤ d := mod_cast hd; have hrR : (2 : ℝ) ≤ r := mod_cast hr
    obtain ⟨a, hy_eq, ha_bound⟩ := exists_gramSchmidt_triangular_coeffs hm hr hli hv_norm
      (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith)))
      (inv_pow_le_norm_gramSchmidt hd hr hmd hs z hz_sum hv_norm hli)
    have hy : Orthonormal ℝ y := InnerProductSpace.gramSchmidtNormed_orthonormal hli
    have hspan_y : Submodule.span ℝ (Set.range y) = U :=
      (InnerProductSpace.span_gramSchmidtNormed_range v).trans
        ((InnerProductSpace.span_gramSchmidt ℝ v).trans hspan_v)
    let K : ℝ := 4 * (m : ℝ) * r * (8 * (d : ℝ) * r) ^ d
    have ha_K : ∀ p q, |a p q| ≤ K ^ m := fun p q ↦ by simpa [K, D, inv_inv] using ha_bound p q
    calc ‖U.starProjection w‖
        ≤ ∑ p : Fin m, ∑ q : Fin m, |a p q| * |⟪v q, w⟫_ℝ| :=
          norm_starProjection_span_le_of_basis hy hspan_y hy_eq w
      _ ≤ ∑ _p : Fin m, ∑ _q : Fin m, K ^ m * (4 * (r : ℝ) * ‖w‖ * Real.sin θ) :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦
            mul_le_mul (ha_K p q) (hv_inner q) (abs_nonneg _) (by positivity)
      _ = (4 * (r : ℝ) * (m : ℝ) ^ 2 * K ^ m) * (Real.sin θ * ‖w‖) := by simp; ring
      _ ≤ (8 * (d : ℝ) * r) ^ (3 * d ^ 2) * (Real.sin θ * ‖w‖) :=
          mul_le_mul_of_nonneg_right (simplex_eta_const_le hm hmd hr) (by positivity)
      _ = (8 * (d : ℝ) * r) ^ (3 * d ^ 2) * Real.sin θ * ‖w‖ := by ring

/-! ### Contradictory Swap Engine and Balanced Clique-Factor Theorem -/

/-- The color-sum vector of the empty graph `⊥` is `0`. -/
private theorem factorSumVec_bot {V E : Type*} [Fintype V] [AddCommMonoid E]
    (c : TopEdgeLabeling V E) : factorSumVec c (⊥ : SimpleGraph V) = 0 := by
  rw [factorSumVec_eq_sum]; simp

/-- Rewriting `factorSumVec c G` via a palette index function `col : Sym2 V → Fin k`. -/
private theorem factorSumVec_eq_sum_palette {V E : Type*} [Fintype V] [AddCommMonoid E]
    (c : TopEdgeLabeling V E) {k : ℕ} (s : Fin k → E) (col : Sym2 V → Fin k)
    (hcol : ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, edgeColorOrZero c e = s (col e))
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    factorSumVec c G = ∑ e ∈ G.edgeFinset, s (col e) :=
  (factorSumVec_eq_sum c G).trans
    (Finset.sum_congr rfl fun e he ↦ hcol e (edgeSet_mono le_top (mem_edgeFinset.mp he)))

/-- Whenever a $K_r$-factor `F` on `n * r` vertices (`1 ≤ n`, `2 ≤ r`) has color-sum norm strictly
exceeding `β₀ * η ^ |X| / β₁ + 2 * α / n` for angle-cone parameters `(β₀, β₁, η)` with
`β₁ ≤ 1 / 2` and `1 ≤ η`, there exists a distinct-component vertex pair `(u, v)` forming a
contradictory swap. -/
theorem exists_contradictory_swap_of_norm_gt {V E : Type*} [Fintype V] [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r) (c : TopEdgeLabeling V E) (hc_norm : ∀ e, ‖c e‖ ≤ 1)
    (col : Sym2 V → Fin k) (s : Fin k → E)
    (hcol : ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, edgeColorOrZero c e = s (col e))
    {β₀ β₁ η α : ℝ} (hβ₀ : 0 < β₀) (hβ₁ : 0 < β₁) (hβ₁_le : β₁ ≤ 1 / 2) (hη : 1 ≤ η)
    (hsmall : ∀ {w : E} {θ : ℝ}, w ≠ 0 → β₀ / ‖w‖ ≤ Real.sin θ →
      ∀ {x : Fin k → ℤ}, IsSmallSwap r s w x → x ∈ angleCone k r s w θ)
    (hrel : ∀ {w : E} {θ : ℝ}, w ≠ 0 → 0 ≤ θ → θ ≤ Real.pi / 2 →
      Real.sin (angleToConeOrthogonal k r s w θ) ≤ η * Real.sin θ)
    (hK : ‖factorSumVec c (⊤ : SimpleGraph V)‖ ≤ α)
    {F : SimpleGraph V} (hF : (⊤ : SimpleGraph V).IsSpanningHFactor F (⊤ : SimpleGraph (Fin r)))
    (hV : Fintype.card V = n * r)
    (hgt : β₀ * η ^ (swapDiffSet k r).card / β₁ + 2 * α / (n : ℝ) < ‖factorSumVec c F‖) :
    ∃ u v : V, ¬ F.Reachable u v ∧ IsContradictorySwap c F u v := by
  let w := factorSumVec c F; let N := (swapDiffSet k r).card
  have hgt_w : β₀ * η ^ N / β₁ + 2 * α / (n : ℝ) < ‖w‖ := hgt
  have hα_nn : 0 ≤ α := (norm_nonneg _).trans hK
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hw_pos : 0 < ‖w‖ := (add_pos_of_pos_of_nonneg (by positivity) (by positivity)).trans hgt_w
  have hw : w ≠ 0 := norm_pos_iff.mp hw_pos
  have hC_le : β₀ * η ^ N / β₁ ≤ ‖w‖ := by linarith [show 0 ≤ 2 * α / (n : ℝ) by positivity]
  have hnorm_jump : η ^ N ≤ ‖w‖ * β₁ / β₀ := by
    rw [le_div_iff₀ hβ₀]; linarith [(div_le_iff₀ hβ₁).mp hC_le]
  obtain ⟨θ, hθ_pos, hθ_hi, hsin_lo, hsin_hi, hjump⟩ :=
    exists_angle_jump (by omega : 1 ≤ r) s hβ₀ (by linarith) hη hw hnorm_jump
  have hN_pos : 1 ≤ N := Finset.card_pos.mpr ⟨0, zero_mem_swapDiffSet (by omega)⟩
  have hsinφ_le : Real.sin (angleToConeOrthogonal k r s w θ) ≤ 1 / 2 := by
    calc Real.sin (angleToConeOrthogonal k r s w θ) ≤ η * Real.sin θ := hrel hw hθ_pos.le hθ_hi
      _ ≤ η * (β₀ * η ^ (N - 1) / ‖w‖) := mul_le_mul_of_nonneg_left hsin_hi (by linarith)
      _ = β₀ * η ^ N / ‖w‖ := by
          rw [show η * (β₀ * η ^ (N - 1) / ‖w‖) = β₀ * (η * η ^ (N - 1)) / ‖w‖ by ring,
            ← pow_succ', Nat.sub_add_cancel hN_pos]
      _ ≤ β₁ := by rw [div_le_iff₀ hw_pos]; linarith [(div_le_iff₀ hβ₁).mp hC_le]
      _ ≤ 1 / 2 := hβ₁_le
  have hsinφ_lt : Real.sin (angleToConeOrthogonal k r s w θ) < 1 := by linarith
  by_contra! hno_swap; let w' := perturbedNormal k r s w θ
  have hnotswap : ∀ u v : V, ¬ F.Reachable u v →
      ⟪swapVec s (swapDiffOfVertices col F u v), w'⟫_ℝ ≤ 0 := fun u v huv ↦
    inner_perturbedNormal_le_of_not_isIncreasingSwap hw hsinφ_lt (hsmall hw hsin_lo)
      (hrel hw hθ_pos.le hθ_hi) hjump (swapDiffOfVertices_mem_swapDiffSet col hF huv) fun hinc ↦
        hno_swap u v huv (isContradictorySwap_of_isIncreasingSwap c hc_norm col s hcol hF huv hinc)
  have hdouble :=
    edge_incidence_double_count_ineq_of_swapVec hn hr c col s hcol hK hF hV w' hnotswap
  rw [norm_perturbedNormal_eq hsinφ_lt] at hdouble
  have hlt_half : 1 / 2 * ‖w‖ < α / (n : ℝ) := lt_of_mul_lt_mul_right (by
    simpa [sq, mul_assoc] using
      (half_mul_norm_sq_lt_inner_perturbedNormal hw hsinφ_le).trans_le hdouble) hw_pos.le
  linarith [mul_div_assoc 2 α (n : ℝ), show 0 ≤ β₀ * η ^ N / β₁ by positivity]

/-- Minimum-weight $K_r$-factor discrepancy bound for any palette `s : Fin k → E` with angle-cone
parameters `(β₀, β₁, η)` satisfying `β₁ ≤ 1 / 2` and `1 ≤ η`. -/
theorem exists_clique_factor_le_of_params {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k n r : ℕ} (hn : 0 < n) (hr : 2 ≤ r) (c : TopEdgeLabeling V E) (hc_norm : ∀ e, ‖c e‖ ≤ 1)
    (col : Sym2 V → Fin k) (s : Fin k → E)
    (hcol : ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, edgeColorOrZero c e = s (col e))
    {β₀ β₁ η α : ℝ} (hβ₀ : 0 < β₀) (hβ₁ : 0 < β₁) (hβ₁_le : β₁ ≤ 1 / 2) (hη : 1 ≤ η)
    (hsmall : ∀ {w : E} {θ : ℝ}, w ≠ 0 → β₀ / ‖w‖ ≤ Real.sin θ →
      ∀ {x : Fin k → ℤ}, IsSmallSwap r s w x → x ∈ angleCone k r s w θ)
    (hrel : ∀ {w : E} {θ : ℝ}, w ≠ 0 → 0 ≤ θ → θ ≤ Real.pi / 2 →
      Real.sin (angleToConeOrthogonal k r s w θ) ≤ η * Real.sin θ)
    (hK : ‖factorSumVec c (⊤ : SimpleGraph V)‖ ≤ α) (hV : Fintype.card V = n * r) :
    ∃ F : SimpleGraph V, (⊤ : SimpleGraph V).IsSpanningHFactor F (⊤ : SimpleGraph (Fin r)) ∧
      ‖factorSumVec c F‖ ≤ β₀ * η ^ (swapDiffSet k r).card / β₁ + 2 * α / (n : ℝ) := by classical
  obtain ⟨F, hF, hmin⟩ := exists_min_factorWeight_isHFactor c
    (hasHFactor_top_of_card_mul_eq (⊤ : SimpleGraph (Fin r)) (by simpa using hV))
  refine ⟨F, hF, ?_⟩; by_contra! hgt
  obtain ⟨u, v, _, hcontra⟩ := exists_contradictory_swap_of_norm_gt hn hr c hc_norm col s
    hcol hβ₀ hβ₁ hβ₁_le hη hsmall hrel hK hF hV hgt
  exact not_isContradictorySwap_of_min_factorWeight c hF hmin u v hcontra

/-- Explicit balanced $K_r$-factor theorem when the color palette is the vertex set of a regular
unit `d`-simplex in `EuclideanSpace ℝ (Fin d)`: there exists a $K_r$-factor `F` with
`‖factorSumVec c F‖ ≤ (8 d r) ^ ((8 d r) ^ (d + 1) - 1) + 2 * α / n`. -/
theorem exists_balanced_clique_factor_simplex {V : Type*} [Fintype V] {d n r : ℕ} (hd : 1 ≤ d)
    (hr : 2 ≤ r) (hn : 0 < n) {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    (hreg : s.Regular) (hsphere : Set.range s.points ⊆ Metric.sphere 0 1) {α : ℝ}
    (hV : Fintype.card V = n * r) (c : TopEdgeLabeling V (EuclideanSpace ℝ (Fin d)))
    (hc : ∀ e, c e ∈ Set.range s.points) (hK : ‖factorSumVec c (⊤ : SimpleGraph V)‖ ≤ α) :
    ∃ F : SimpleGraph V, (⊤ : SimpleGraph V).IsSpanningHFactor F (⊤ : SimpleGraph (Fin r)) ∧
      ‖factorSumVec c F‖ ≤ (8 * (d : ℝ) * r) ^ ((8 * d * r) ^ (d + 1) - 1) + 2 * α / (n : ℝ) := by
  classical
  have hs := isRegularUnitSimplex_of_regular_mem_sphere hreg hsphere
  have hc_norm : ∀ e, ‖c e‖ ≤ 1 := fun e ↦ by obtain ⟨i, hi⟩ := hc e; rw [← hi, hs.norm_points i]
  let col : Sym2 V → Fin (d + 1) := fun e ↦
    if he : e ∈ (⊤ : SimpleGraph V).edgeSet then (hc ⟨e, he⟩).choose else 0
  have hcol : ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, edgeColorOrZero c e = s.points (col e) :=
    fun e he ↦ by
      rw [edgeColorOrZero_of_mem c he,
        show col e = (hc ⟨e, he⟩).choose by dsimp only [col]; split_ifs; rfl,
        (hc ⟨e, he⟩).choose_spec]
  have hdR : (1 : ℝ) ≤ d := mod_cast hd; have hrR : (2 : ℝ) ≤ r := mod_cast hr
  have h8dr : (16 : ℝ) ≤ 8 * (d : ℝ) * r := by nlinarith
  have hβ₁_le : ((8 * (d : ℝ) * r) ^ d)⁻¹ ≤ (1 : ℝ) / 2 :=
    (inv_anti₀ (by norm_num) (h8dr.trans ((pow_one _).symm.trans_le
      (pow_le_pow_right₀ (by linarith) hd)))).trans (by norm_num)
  obtain ⟨F, hF, hF_norm⟩ := exists_clique_factor_le_of_params hn hr c hc_norm col s.points hcol
    (show (0 : ℝ) < 8 * ((r : ℝ) - 1) ^ 2 by nlinarith) (by positivity) hβ₁_le
    (one_le_pow₀ (show (1 : ℝ) ≤ 8 * (d : ℝ) * r by linarith))
    (fun hw hsin _ hx ↦ simplex_angle_small_swaps_bound hd hr hreg hsphere hw hsin hx)
    (fun hw hθ₀ hθ ↦ simplex_angle_relation_bound hd hr hreg hsphere hw hθ₀ hθ) hK hV
  rw [div_inv_eq_mul] at hF_norm
  refine ⟨F, hF, hF_norm.trans ?_⟩
  gcongr; exact simplex_clique_const_le hd hr (card_swapDiffSet_lt (by omega) (by omega)).le

/-- Convenience wrapper for `exists_balanced_clique_factor_simplex` stated directly on
`IsRegularUnitSimplex s`. -/
theorem exists_balanced_clique_factor_of_isRegularUnitSimplex {V : Type*} [Fintype V]
    {d n r : ℕ} (hd : 1 ≤ d) (hr : 2 ≤ r) (hn : 0 < n)
    {s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d} (hs : IsRegularUnitSimplex s)
    {α : ℝ} (hV : Fintype.card V = n * r) (c : TopEdgeLabeling V (EuclideanSpace ℝ (Fin d)))
    (hc : ∀ e, c e ∈ Set.range s.points) (hK : ‖factorSumVec c (⊤ : SimpleGraph V)‖ ≤ α) :
    ∃ F : SimpleGraph V, (⊤ : SimpleGraph V).IsSpanningHFactor F (⊤ : SimpleGraph (Fin r)) ∧
      ‖factorSumVec c F‖ ≤ (8 * (d : ℝ) * r) ^ ((8 * d * r) ^ (d + 1) - 1) + 2 * α / (n : ℝ) :=
  exists_balanced_clique_factor_simplex hd hr hn hs.regular
    (range_subset_sphere_of_isRegularUnitSimplex hs) hV c hc hK

/-- Cardinality of `(⊤ : SimpleGraph V).edgeSet` via `Set.ncard`. -/
private theorem ncard_edgeSet_top {V : Type*} [Fintype V] :
    (⊤ : SimpleGraph V).edgeSet.ncard = (Fintype.card V).choose 2 := by classical
  rw [← coe_edgeFinset (G := (⊤ : SimpleGraph V)), Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]

/-- Edge-count bound `(F.edgeFinset.card : ℝ) * n ≤ (⊤.edgeFinset.card : ℝ)` for a $K_r$-factor. -/
private theorem card_edgeFinset_mul_le_top {V : Type*} [Fintype V] {n r : ℕ} (hn : 1 ≤ n)
    (hr : 1 ≤ r) {F : SimpleGraph V} [Fintype F.edgeSet] [Fintype (⊤ : SimpleGraph V).edgeSet]
    (hF : (⊤ : SimpleGraph V).IsSpanningHFactor F (⊤ : SimpleGraph (Fin r)))
    (hV : Fintype.card V = n * r) :
    (F.edgeFinset.card : ℝ) * (n : ℝ) ≤ ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) := by
  suffices F.edgeSet.ncard * n ≤ (⊤ : SimpleGraph V).edgeSet.ncard by
    rw [← coe_edgeFinset (G := F), Set.ncard_coe_finset,
      ← coe_edgeFinset (G := (⊤ : SimpleGraph V)), Set.ncard_coe_finset] at this
    exact_mod_cast this
  have hF_ncard := ncard_edgeSet_eq_of_isSpanningHFactor hF
  rw [hV, Fintype.card_fin, Nat.mul_div_cancel _ (by omega : 0 < r), ncard_edgeSet_top,
    Fintype.card_fin] at hF_ncard
  rw [hF_ncard, ncard_edgeSet_top, hV, Nat.choose_two_right, Nat.choose_two_right]
  have hdiv_r := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self r))
  have hdiv_nr := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self (n * r)))
  have hstep : n * (r - 1) ≤ n * r - 1 := by cases r <;> simp [Nat.mul_succ]; omega
  have hmul2 : 2 * (n * (r * (r - 1) / 2) * n) ≤ 2 * (n * r * (n * r - 1) / 2) := by
    calc 2 * (n * (r * (r - 1) / 2) * n) = n * n * (2 * (r * (r - 1) / 2)) := by ring
      _ = (n * (r - 1)) * (n * r) := by rw [hdiv_r]; ring
      _ ≤ n * r * (n * r - 1) := (Nat.mul_le_mul_right _ hstep).trans_eq (by ring)
      _ = 2 * (n * r * (n * r - 1) / 2) := hdiv_nr.symm
  omega

/-- Balanced $K_r$-factor theorem for any finite subset `S ⊆ 𝕊^{d-1}` of cardinality `k` (`2 ≤ k`,
`2 ≤ r`): there exists a constant `C ≥ 0` depending only on `r` and `S` such that every `S`-valued
edge coloring `c` of `K_{nr}` with `‖factorSumVec c ⊤‖ ≤ α` admits a $K_r$-factor `F` satisfying
`‖factorSumVec c F‖ ≤ C + 2 * α / n`. -/
theorem exists_balanced_clique_factor.{u} {d k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r)
    (S : Finset (EuclideanSpace ℝ (Fin d))) (hScard : S.card = k)
    (hSsphere : (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {V : Type u} [Fintype V] {n : ℕ} {α : ℝ}, 0 < n → Fintype.card V = n * r →
        ∀ c : TopEdgeLabeling V (EuclideanSpace ℝ (Fin d)), (∀ e, c e ∈ S) →
          ‖factorSumVec c (⊤ : SimpleGraph V)‖ ≤ α →
          ∃ F : SimpleGraph V, (⊤ : SimpleGraph V).IsSpanningHFactor F (⊤ : SimpleGraph (Fin r)) ∧
            ‖factorSumVec c F‖ ≤ C + 2 * α / (n : ℝ) := by classical
  let eS : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
  let s : Fin k → EuclideanSpace ℝ (Fin d) := fun i ↦ (eS i : EuclideanSpace ℝ (Fin d))
  have hs_inj : Function.Injective s := Subtype.val_injective.comp eS.injective
  have hs_norm : ∀ i, ‖s i‖ = 1 := fun i ↦ mem_sphere_zero_iff_norm.mp (hSsphere (eS i).2)
  let s' := projectedSpherePalette s hk
  have hs'_inj : Function.Injective s' := projectedSpherePalette_injective hk hs_inj hs_norm
  have hs'_norm : ∀ i, ‖s' i‖ = 1 := norm_projectedSpherePalette hk hs_inj hs_norm
  obtain ⟨β₀, hβ₀, hsmall⟩ := exists_angle_small_swaps hk hr hs'_inj
  obtain ⟨β₁, hβ₁, hβ₁_le, _⟩ := exists_angle_codim k r s'
  obtain ⟨η, hη, hrel⟩ := exists_angle_relation k r s'
  let C : ℝ := β₀ * η ^ (swapDiffSet k r).card / β₁; have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, fun {V} _ {n α} hn hV c hc hK ↦ ?_⟩
  let idx : EuclideanSpace ℝ (Fin d) → Fin k := fun x ↦
    if hx : x ∈ S then eS.symm ⟨x, hx⟩ else ⟨0, by omega⟩
  have hs_idx : ∀ x ∈ S, s (idx x) = x := fun x hx ↦ by
    have hidx : idx x = eS.symm ⟨x, hx⟩ := by dsimp only [idx]; split_ifs; rfl
    simp [s, hidx]
  let col : Sym2 V → Fin k := fun e ↦
    if he : e ∈ (⊤ : SimpleGraph V).edgeSet then idx (c ⟨e, he⟩) else ⟨0, by omega⟩
  have hcol_eq : ∀ (e : Sym2 V) (he : e ∈ (⊤ : SimpleGraph V).edgeSet),
      col e = idx (c ⟨e, he⟩) := fun e he ↦ by dsimp only [col]; split_ifs; rfl
  have hcol : ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, edgeColorOrZero c e = s (col e) :=
    fun e he ↦ by rw [edgeColorOrZero_of_mem c he, hcol_eq e he, hs_idx _ (hc ⟨e, he⟩)]
  let c' : TopEdgeLabeling V _ := c.compRight (fun x ↦ s' (idx x))
  have hc'_norm : ∀ e, ‖c' e‖ ≤ 1 := fun e ↦ (hs'_norm (idx (c e))).le
  have hcol' : ∀ e ∈ (⊤ : SimpleGraph V).edgeSet, edgeColorOrZero c' e = s' (col e) :=
    fun e he ↦ by rw [edgeColorOrZero_of_mem c' he, hcol_eq e he]; rfl
  obtain ⟨F, hF, hF_proj⟩ := exists_clique_factor_le_of_params hn hr c' hc'_norm col s' hcol'
    hβ₀ hβ₁ hβ₁_le hη (fun hw hsin _ hx ↦ hsmall hw hsin hx)
    (fun hw hθ₀ hθ ↦ hrel hw hθ₀ hθ) (le_rfl : ‖factorSumVec c' (⊤ : SimpleGraph V)‖ ≤ _) hV
  refine ⟨F, hF, ?_⟩; rw [factorSumVec_eq_sum_palette c s col hcol F]
  rw [factorSumVec_eq_sum_palette c' s' col hcol' F,
    factorSumVec_eq_sum_palette c' s' col hcol' (⊤ : SimpleGraph V)] at hF_proj
  exact norm_sum_palette_le_of_projected_norm_bound hk hs_inj hs_norm hn
    (card_edgeFinset_mul_le_top hn (by omega : 1 ≤ r) hF hV)
    (factorSumVec_eq_sum_palette c s col hcol (⊤ : SimpleGraph V) ▸ hK) hC_nn hF_proj

end Papers.arxiv_2601_18789
