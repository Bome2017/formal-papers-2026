module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Harks, "A Robust Perceptron Cycling
   Theorem and Applications", arXiv:2609.18342 (v2), https://arxiv.org/abs/2609.18342. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2609_18342.Defs

import Papers.arxiv_2609_18342.DegenerateControl
import Papers.arxiv_2609_18342.LimitPaths

/-!
# Robust Perceptron Cycling Theorem and Weighted / Polytope Corollaries

This module completes the dimension induction for Theorem 1 (`\label{thm:main}`, Section 3.4) and
proves Corollaries 1–3 (`\label{cor:weighted}`, `\label{cor:averaging}`, `\label{cor:polytope}`,
Section 3.5) of Tobias Harks, *A Robust Perceptron Cycling Theorem and Applications*
(`arXiv:2609.18342v2`).

## Main declarations

* `Papers.«arxiv-2609.18342».exists_hasCyclingBound`,
  `Papers.«arxiv-2609.18342».robust_perceptron_cycling`,
  `Papers.«arxiv-2609.18342».robust_perceptron_cycling_ciSup`,
  `Papers.«arxiv-2609.18342».exists_segment_cycling_bound`:
  Theorem 1 (robust perceptron cycling theorem), supremum/boundedness form, and finite-segment
  bound.
* `Papers.«arxiv-2609.18342».IsWeightedApproxTrajectory`,
  `Papers.«arxiv-2609.18342».IsWeightedApproxSegment`,
  `Papers.«arxiv-2609.18342».HasWeightedCyclingBound`,
  `Papers.«arxiv-2609.18342».exists_hasWeightedCyclingBound`,
  `Papers.«arxiv-2609.18342».weighted_perceptron_cycling`:
  Corollary 1 (uniform bound for bounded nonnegative weighted updates, infinite and finite).
* `Papers.«arxiv-2609.18342».weighted_average_eq`,
  `Papers.«arxiv-2609.18342».weighted_average_norm_le`,
  `Papers.«arxiv-2609.18342».tendsto_weighted_average_zero`,
  `Papers.«arxiv-2609.18342».weighted_average_norm_le_of_linear_growth`,
  `Papers.«arxiv-2609.18342».unit_average_norm_le`:
  Corollary 2 (weighted averaging identity, `O(Λ_T⁻¹)` bound, convergence to `0`, `O(T⁻¹)` bound
  under linear weight growth, and unit-weight `O(T⁻¹)` bound).
* `Papers.«arxiv-2609.18342».isCoerciveLinearMap_toEuclideanLin_of_symmPart_posDef`,
  `Papers.«arxiv-2609.18342».sInf_inner_polytope_eq_minLinearScore`,
  `Papers.«arxiv-2609.18342».polytope_vertex_cycling`,
  `Papers.«arxiv-2609.18342».polytope_vertex_cycling_exact`,
  `Papers.«arxiv-2609.18342».euclidean_polytope_vertex_cycling`,
  `Papers.«arxiv-2609.18342».euclidean_polytope_vertex_cycling_exact`:
  Corollary 3 (vertex-returning polytope form on general finite-dimensional real inner product
  spaces and on `EuclideanSpace ℝ (Fin D)` with positive-definite symmetric part, including the
  `B = 0` exact vertex-minimizer specialization).

## Source correspondence

Formalized from `arXiv:2609.18342v2`:
* `\label{thm:main}`, `\label{eq:main-bound}`, Section 3.4 (`\label{subsec:completion}`):
  `exists_hasCyclingBound`, `robust_perceptron_cycling`, `robust_perceptron_cycling_ciSup`,
  `exists_segment_cycling_bound`.
* `\label{cor:weighted}`, `\label{eq:weighted-recursion}`, `\label{eq:weighted-oracle}`,
  `\label{eq:weighted-bound}`, Section 3.5 (`\label{subsec:proof-weighted}`):
  `IsWeightedApproxTrajectory`, `IsWeightedApproxSegment`, `HasWeightedCyclingBound`,
  `exists_hasWeightedCyclingBound`, `weighted_perceptron_cycling`.
* `\label{cor:averaging}`, `\label{eq:averaging-consequence}`:
  `weighted_average_eq`, `weighted_average_norm_le`, `tendsto_weighted_average_zero`,
  `weighted_average_norm_le_of_linear_growth`, `unit_average_norm_le`.
* `\label{cor:polytope}`:
  `isCoerciveLinearMap_toEuclideanLin_of_symmPart_posDef`,
  `sInf_inner_polytope_eq_minLinearScore`, `polytope_vertex_cycling`,
  `polytope_vertex_cycling_exact`, `euclidean_polytope_vertex_cycling`,
  `euclidean_polytope_vertex_cycling_exact`.
-/

public section

open Filter Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2609_18342

/-! ### Section 3.4: Completion of the induction and Theorem 1 -/

section MainTheoremProof

private theorem hasCyclingBound_one_of_forall_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U : Finset E} (hU0 : ∀ u ∈ U, u = 0) (A : E →ₗ[ℝ] E) :
    HasCyclingBound E U A 1 := by
  refine (hasCyclingBound_iff E U A 1).mpr ⟨le_rfl, fun B hB z u htraj k ↦ ?_⟩
  have hzk : z k = z 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [htraj.traj.step k, hU0 (u k) (htraj.traj.mem k), add_zero, ih]
  rw [hzk, one_mul]; linarith

private theorem exists_hasCyclingBound_of_finrank_eq :
    ∀ n : ℕ, ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = n →
      ∀ (U : Finset E), U.Nonempty → (0 : E) ∈ convexHull ℝ (U : Set E) →
      ∀ (A : E →ₗ[ℝ] E), IsCoerciveLinearMap A →
      ∃ C : ℝ, HasCyclingBound E U A C := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E _ _ _ hdim U hU h0 A hA
    by_cases hU0 : ∃ u ∈ U, u ≠ 0
    · classical
      have hind : ∀ d ∈ degenerateDirections U A,
          ∃ C_d : ℝ, HasCyclingBound (orthSubspace A d) (reducedFace U A d)
            (reducedOperator A d) C_d := fun d hd ↦ by
        have hlt : Module.finrank ℝ (orthSubspace A d) < n := by
          have hadd := finrank_orthSubspace_add_one hA (ne_zero_of_mem_degenerateDirections hd)
          omega
        exact ih (Module.finrank ℝ (orthSubspace A d)) hlt (orthSubspace A d) rfl
          (reducedFace U A d) (reducedFace_nonempty hU hd) (zero_mem_convexHull_reducedFace h0 hd)
          (reducedOperator A d) (isCoerciveLinearMap_reducedOperator hA d)
      obtain ⟨O, K, C_W, hO, hN0, hne, hK_nonneg, hCW_one, htrap⟩ :=
        exists_finite_cover_trapping hU hU0 hA hind
      let W : Set E := Metric.sphere (0 : E) 1 ∩ O
      rcases (isCoerciveLinearMap_iff A).mp hA with ⟨μ, hμ, hcoer⟩
      obtain ⟨_, hc_pos, _⟩ := nondegSphereMin_pos hU hU0 h0 hμ hcoer hO hN0 hne
      let c : ℝ := segmentDecreaseRate U A W μ
      have hnt : Nontrivial E := by rcases hU0 with ⟨u, _, hu0⟩; exact ⟨⟨u, 0, hu0⟩⟩
      have hA_pos : 0 < ‖A.toContinuousLinearMap‖ := hA.opNorm_pos
      let R_U : ℝ := maxNormFinset U
      have hRU_pos : 0 < R_U := maxNormFinset_pos_of_exists_ne_zero hU0
      let b : ℝ := ‖A.toContinuousLinearMap‖ * R_U
      have hb_pos : 0 < b := mul_pos hA_pos hRU_pos
      let T₀ : ℝ := 1 / (8 * R_U)
      have hT₀_pos : 0 < T₀ := by dsimp [T₀]; positivity
      let ε : ℝ := min (1 / 12 : ℝ) (c * T₀ / (4 * b))
      have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
      have hε_le_12 : ε ≤ 1 / 12 := min_le_left _ _
      have hε_le_dec : ε ≤ c * T₀ / (4 * b) := min_le_right _ _
      by_contra hno
      have hfail : ∀ j : ℕ, ∃ (B : ℝ) (z u : ℕ → E) (k : ℕ),
          0 ≤ B ∧ IsApproxTrajectory U A B z u ∧
            ((j + 1 : ℕ) : ℝ) * (1 + ‖z 0‖ + B) < ‖z k‖ := by
        intro j
        have hnotC : ¬ HasCyclingBound E U A ((j + 1 : ℕ) : ℝ) := fun hC ↦ hno ⟨_, hC⟩
        rw [hasCyclingBound_iff] at hnotC
        have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
        push Not at hnotC
        obtain ⟨B, hB, z, u, htraj, k, hgt⟩ := hnotC hj1
        exact ⟨B, z, u, k, hB, htraj, hgt⟩
      choose B_seq z_seq u_seq k_witness hB_seq htraj_seq hgt_witness using hfail
      let ρ_seq : ℕ → ℝ := fun j ↦ 1 + ‖z_seq j 0‖ + B_seq j
      let R_seq : ℕ → ℝ := fun j ↦ ((j + 1 : ℕ) : ℝ) * ρ_seq j
      have hρ_ge_one : ∀ j, 1 ≤ ρ_seq j := fun j ↦ by
        dsimp [ρ_seq]; linarith [norm_nonneg (z_seq j 0), hB_seq j]
      have hR_ge_j : ∀ j, ((j + 1 : ℕ) : ℝ) ≤ R_seq j := fun j ↦ by
        dsimp [R_seq]; nlinarith [hρ_ge_one j]
      have hR_pos : ∀ j, 0 < R_seq j := fun j ↦
        lt_of_lt_of_le (by positivity) (hR_ge_j j)
      have hk_ex : ∀ j, ∃ k : ℕ, R_seq j ≤ ‖z_seq j k‖ := fun j ↦
        ⟨k_witness j, (hgt_witness j).le⟩
      let k_hit : ℕ → ℕ := fun j ↦ Nat.find (hk_ex j)
      have hk_hit_ge : ∀ j, R_seq j ≤ ‖z_seq j (k_hit j)‖ := fun j ↦ Nat.find_spec (hk_ex j)
      have hk_hit_lt : ∀ j k, k < k_hit j → ‖z_seq j k‖ < R_seq j := fun j k hk ↦
        lt_of_not_ge (Nat.find_min (hk_ex j) hk)
      let M₀ : ℝ := max (max (2 * K / ε) (3 * C_W)) (max (1 / ε) (16 * R_U))
      obtain ⟨j₀, hj₀_gt⟩ := exists_nat_gt M₀
      let idx : ℕ → ℕ := fun m ↦ j₀ + m
      have hj_gt : ∀ m, M₀ < ((idx m + 1 : ℕ) : ℝ) := fun m ↦ by
        have hle : (j₀ : ℝ) < ((j₀ + m + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : j₀ < j₀ + m + 1)
        exact hj₀_gt.trans hle
      have hcond_K : ∀ m, 2 * K * (1 + B_seq (idx m)) < ε * R_seq (idx m) := fun m ↦ by
        have h1 : 2 * K / ε < ((idx m + 1 : ℕ) : ℝ) :=
          ((le_max_left _ _).trans (le_max_left _ _)).trans_lt (hj_gt m)
        have h2 : 2 * K < ((idx m + 1 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε_pos).mp h1
        have h3 : 1 + B_seq (idx m) ≤ ρ_seq (idx m) := by
          dsimp [ρ_seq]; linarith [norm_nonneg (z_seq (idx m) 0)]
        have h4 : 0 < 1 + B_seq (idx m) := by linarith [hB_seq (idx m)]
        dsimp [R_seq]; nlinarith
      have hcond_CW : ∀ m, C_W * (1 + B_seq (idx m)) ≤ R_seq (idx m) / 3 := fun m ↦ by
        have h1 : 3 * C_W < ((idx m + 1 : ℕ) : ℝ) :=
          ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (hj_gt m)
        have h3 : 1 + B_seq (idx m) ≤ ρ_seq (idx m) := by
          dsimp [ρ_seq]; linarith [norm_nonneg (z_seq (idx m) 0)]
        have h4 : 0 < 1 + B_seq (idx m) := by linarith [hB_seq (idx m)]
        dsimp [R_seq]; nlinarith
      have hcond_z0 : ∀ m, ‖z_seq (idx m) 0‖ ≤ ε * R_seq (idx m) := fun m ↦ by
        have h1 : 1 / ε < ((idx m + 1 : ℕ) : ℝ) :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hj_gt m)
        have h2 : 1 < ((idx m + 1 : ℕ) : ℝ) * ε := (div_lt_iff₀ hε_pos).mp h1
        have h3 : ‖z_seq (idx m) 0‖ ≤ ρ_seq (idx m) := by
          dsimp [ρ_seq]; linarith [hB_seq (idx m)]
        dsimp [R_seq]; nlinarith [hρ_ge_one (idx m)]
      have hcond_RU : ∀ m, 16 * R_U ≤ R_seq (idx m) := fun m ↦ by
        have h1 : 16 * R_U < ((idx m + 1 : ℕ) : ℝ) :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hj_gt m)
        exact h1.le.trans (hR_ge_j (idx m))
      -- Construct the nondegenerate segment `[s m, ℓ m]` for each shifted index `idx m`
      have hseg_exists : ∀ m : ℕ, ∃ k' s ℓ : ℕ,
          s = k' + 1 ∧ s ≤ ℓ ∧ ‖z_seq (idx m) k'‖ ≤ ε * R_seq (idx m) ∧
          s + ⌈T₀ * R_seq (idx m)⌉₊ ≤ ℓ ∧
          ∀ k, s ≤ k → k ≤ ℓ →
            ε * R_seq (idx m) < ‖z_seq (idx m) k‖ ∧ ‖z_seq (idx m) k‖ < R_seq (idx m) ∧
              unitDirection (z_seq (idx m) k) ∉ W := by
        intro m
        let j : ℕ := idx m
        let P_ent : ℕ → Prop := fun k ↦
          k ≤ k_hit j ∧ ε * R_seq j ≤ ‖z_seq j k‖ ∧ unitDirection (z_seq j k) ∈ W
        let k_star : ℕ := if h : ∃ k, P_ent k then Nat.find h else k_hit j
        have hk_star_le : k_star ≤ k_hit j := by
          dsimp [k_star]; split_ifs with h
          · exact (Nat.find_spec h).1
          · exact le_rfl
        have hk_star_norm : R_seq j / 3 ≤ ‖z_seq j k_star‖ := by
          dsimp [k_star]; split_ifs with h
          · let kW := Nat.find h
            have hkW : P_ent kW := Nat.find_spec h
            have hrho_gt : 2 * K * (1 + B_seq j) < ‖z_seq j kW‖ :=
              (hcond_K m).trans_le hkW.2.1
            have hbd := htrap (B_seq j) (hB_seq j) (z_seq j) (u_seq j) (htraj_seq j)
              kW hrho_gt hkW.2.2 (k_hit j) hkW.1
            linarith [hk_hit_ge j, hcond_CW m]
          · linarith [hk_hit_ge j, hR_pos j]
        have hk_star_avoid : ∀ k < k_star, ε * R_seq j ≤ ‖z_seq j k‖ →
            unitDirection (z_seq j k) ∉ W := by
          intro k hk hnorm hmem
          have hP : P_ent k := ⟨hk.le.trans hk_star_le, hnorm, hmem⟩
          dsimp [k_star] at hk
          rw [dite_eq_left ⟨k, hP⟩] at hk
          exact Nat.find_min ⟨k, hP⟩ hk hP
        let S_low : Finset ℕ :=
          (Finset.range (k_star + 1)).filter (fun k ↦ ‖z_seq j k‖ ≤ ε * R_seq j)
        have hS_ne : S_low.Nonempty := ⟨0, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.succ_pos _), hcond_z0 m⟩⟩
        let k' : ℕ := S_low.max' hS_ne
        have hk'_mem : k' ∈ S_low := Finset.max'_mem S_low hS_ne
        have hk'_le_star : k' ≤ k_star :=
          Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk'_mem).1)
        have hk'_norm : ‖z_seq j k'‖ ≤ ε * R_seq j := (Finset.mem_filter.mp hk'_mem).2
        have hk'_lt_star : k' < k_star := by
          refine lt_of_le_of_ne hk'_le_star fun heq ↦ ?_
          rw [heq] at hk'_norm
          have hRj := hR_pos j; nlinarith
        have hstep_gap : ∀ k₁ k₂, k₁ ≤ k₂ →
            ‖z_seq j k₂‖ - ‖z_seq j k₁‖ ≤ ((k₂ : ℝ) - (k₁ : ℝ)) * R_U := fun k₁ k₂ hk12 ↦
          (norm_sub_norm_le _ _).trans ((htraj_seq j).traj.norm_sub_le_mul_maxNormFinset hk12)
        have hk'_succ_lt : k' + 1 < k_star := by
          by_contra hnot
          have heq : k_star = k' + 1 := by omega
          have h1 := hstep_gap k' k_star hk'_le_star
          rw [heq] at h1 hk_star_norm
          have hcast : ((k' + 1 : ℕ) : ℝ) - (k' : ℝ) = 1 := by push_cast; ring
          rw [hcast, one_mul] at h1
          have hRj := hcond_RU m; nlinarith
        let s : ℕ := k' + 1
        let ℓ : ℕ := k_star - 1
        have hs_le_ℓ : s ≤ ℓ := by omega
        have hℓ_succ : ℓ + 1 = k_star := by omega
        have hzs_le : ‖z_seq j s‖ ≤ ε * R_seq j + R_U := by
          have h1 := hstep_gap k' s (Nat.le_succ k')
          have hcast : ((k' + 1 : ℕ) : ℝ) - (k' : ℝ) = 1 := by push_cast; ring
          dsimp [s] at h1 ⊢; rw [hcast, one_mul] at h1; linarith
        have hzℓ_ge : R_seq j / 3 - R_U ≤ ‖z_seq j ℓ‖ := by
          have h1 := hstep_gap ℓ k_star (by omega)
          rw [← hℓ_succ] at h1 hk_star_norm
          have hcast : ((ℓ + 1 : ℕ) : ℝ) - (ℓ : ℝ) = 1 := by push_cast; ring
          rw [hcast, one_mul] at h1; linarith
        have hlen_real : T₀ * R_seq j ≤ (ℓ : ℝ) - (s : ℝ) := by
          have h1 := hstep_gap s ℓ hs_le_ℓ
          have h2 : T₀ * R_U * R_seq j ≤ ((ℓ : ℝ) - (s : ℝ)) * R_U := by
            have hT0U : T₀ * R_U = 1 / 8 := by dsimp [T₀]; field_simp [hRU_pos.ne']
            rw [hT0U]; have := hcond_RU m; nlinarith
          have h3 : T₀ * R_seq j * R_U ≤ ((ℓ : ℝ) - (s : ℝ)) * R_U := by linarith
          exact le_of_mul_le_mul_right h3 hRU_pos
        have hlen_nat : s + ⌈T₀ * R_seq j⌉₊ ≤ ℓ := by
          have hceil : ⌈T₀ * R_seq j⌉₊ ≤ ℓ - s := by
            refine Nat.ceil_le.mpr ?_
            rw [Nat.cast_sub hs_le_ℓ]; exact hlen_real
          omega
        refine ⟨k', s, ℓ, rfl, hs_le_ℓ, hk'_norm, hlen_nat, fun k hsk hkℓ ↦ ?_⟩
        have hk_lt_star : k < k_star := by omega
        have hk_gt : ε * R_seq j < ‖z_seq j k‖ := by
          by_contra hle; push Not at hle
          have hmem : k ∈ S_low := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), hle⟩
          have hle_k' : k ≤ k' := Finset.le_max' S_low k hmem
          omega
        exact ⟨hk_gt, hk_hit_lt j k (hk_lt_star.trans_le hk_star_le),
          hk_star_avoid k hk_lt_star hk_gt.le⟩
      choose k'_m s_m ℓ_m hs_eq hs_le_ℓ hk'_norm hlen_nat hgood using hseg_exists
      let R_m : ℕ → ℝ := fun m ↦ R_seq (idx m)
      let B_m : ℕ → ℝ := fun m ↦ B_seq (idx m)
      let z_m : ℕ → ℕ → E := fun m ↦ z_seq (idx m)
      let u_m : ℕ → ℕ → E := fun m ↦ u_seq (idx m)
      have hidx_top : Tendsto (fun m : ℕ ↦ ((idx m + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp
          (tendsto_atTop_mono (fun m ↦ by dsimp [idx]; omega) tendsto_id)
      have hRm_top : Tendsto R_m atTop atTop :=
        tendsto_atTop_mono (fun m ↦ hR_ge_j (idx m)) hidx_top
      have hBRm_zero : Tendsto (fun m ↦ B_m m / R_m m) atTop (𝓝 0) := by
        refine squeeze_zero (fun m ↦ div_nonneg (hB_seq (idx m)) (hR_pos (idx m)).le)
          (fun m ↦ ?_) (tendsto_inv_atTop_zero.comp hidx_top)
        have hpos_j : (0 : ℝ) < ((idx m + 1 : ℕ) : ℝ) := by positivity
        have hB_le : B_m m ≤ ρ_seq (idx m) := by
          dsimp [B_m, ρ_seq]; linarith [norm_nonneg (z_seq (idx m) 0)]
        have hρ_pos : 0 < ρ_seq (idx m) := by linarith [hρ_ge_one (idx m)]
        dsimp [R_m, R_seq]
        calc
          B_m m / (((idx m + 1 : ℕ) : ℝ) * ρ_seq (idx m))
              ≤ ρ_seq (idx m) / (((idx m + 1 : ℕ) : ℝ) * ρ_seq (idx m)) :=
            div_le_div_of_nonneg_right hB_le (by positivity)
          _ = (((idx m + 1 : ℕ) : ℝ))⁻¹ := by field_simp [hpos_j.ne', hρ_pos.ne']
      have hseg_hyp : ∀ m, ∀ k, s_m m ≤ k → k ≤ s_m m + ⌈T₀ * R_m m⌉₊ →
          ε * R_m m ≤ ‖z_m m k‖ ∧ ‖z_m m k‖ ≤ 2 * R_m m ∧ unitDirection (z_m m k) ∉ W := by
        intro m k hsk hktop
        have h := hgood m k hsk (hktop.trans (hlen_nat m))
        exact ⟨h.1.le, by linarith [h.2.1, hR_pos (idx m)], h.2.2⟩
      obtain ⟨_, _, _, hev_gt, _⟩ := segment_decrease_liminf hU hU0 h0 hμ hcoer hO hN0 hne
        hε_pos hT₀_pos (fun m ↦ hR_pos (idx m)) hRm_top hBRm_zero (fun m ↦ htraj_seq (idx m))
        hseg_hyp
      have hev_dec : ∀ᶠ m in atTop,
          c * T₀ / 2 < (perceptronLyapunov U A (z_m m (s_m m)) -
            perceptronLyapunov U A (z_m m (s_m m + ⌊T₀ * R_m m⌋₊))) / R_m m :=
        hev_gt (c * T₀ / 2) (by dsimp [c]; linarith [mul_pos hc_pos hT₀_pos])
      have hev_bigR : ∀ᶠ m in atTop, b * R_U / (c * T₀ / 4) < R_m m :=
        hRm_top.eventually_gt_atTop _
      obtain ⟨m, hm_dec, hm_big⟩ := (hev_dec.and hev_bigR).exists
      have hH_end_nonneg : 0 ≤ perceptronLyapunov U A (z_m m (s_m m + ⌊T₀ * R_m m⌋₊)) :=
        perceptronLyapunov_nonneg hU h0 A _
      have hH_k'_le : perceptronLyapunov U A (z_m m (k'_m m)) ≤ b * (ε * R_m m) := by
        have hlip := abs_perceptronLyapunov_sub_le U A (z_m m (k'_m m)) 0
        have hH0 : perceptronLyapunov U A 0 = 0 := by simp [perceptronLyapunov_apply]
        rw [hH0, sub_zero, sub_zero] at hlip
        have hle := (abs_le.mp hlip).2
        calc
          perceptronLyapunov U A (z_m m (k'_m m)) ≤ b * ‖z_m m (k'_m m)‖ := hle
          _ ≤ b * (ε * R_m m) := mul_le_mul_of_nonneg_left (hk'_norm m) hb_pos.le
      have hH_step : perceptronLyapunov U A (z_m m (s_m m)) ≤
          perceptronLyapunov U A (z_m m (k'_m m)) + b * R_U := by
        have hlip := abs_perceptronLyapunov_sub_le U A (z_m m (s_m m)) (z_m m (k'_m m))
        have hdiff : ‖z_m m (s_m m) - z_m m (k'_m m)‖ ≤ R_U := by
          dsimp [z_m]
          rw [hs_eq m, (htraj_seq (idx m)).traj.step (k'_m m), add_sub_cancel_left]
          exact norm_le_maxNormFinset ((htraj_seq (idx m)).traj.mem (k'_m m))
        have hle := (abs_le.mp hlip).2
        have hmul := mul_le_mul_of_nonneg_left hdiff hb_pos.le
        linarith
      have hquot_le : (perceptronLyapunov U A (z_m m (s_m m)) -
          perceptronLyapunov U A (z_m m (s_m m + ⌊T₀ * R_m m⌋₊))) / R_m m ≤
          b * ε + b * R_U / R_m m := by
        have hRm := hR_pos (idx m)
        rw [div_le_iff₀ hRm]
        calc
          perceptronLyapunov U A (z_m m (s_m m)) -
              perceptronLyapunov U A (z_m m (s_m m + ⌊T₀ * R_m m⌋₊))
              ≤ b * (ε * R_m m) + b * R_U := by linarith
          _ = (b * ε + b * R_U / R_m m) * R_m m := by
            rw [add_mul, div_mul_cancel₀ _ hRm.ne']; ring
      have hbε_le : b * ε ≤ c * T₀ / 4 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * b)).mp hε_le_dec
        linarith
      have hrem_lt : b * R_U / R_m m < c * T₀ / 4 := by
        have hRm := hR_pos (idx m)
        have hct4 : 0 < c * T₀ / 4 := by dsimp [c]; positivity
        rw [div_lt_iff₀ hRm]
        linarith [(div_lt_iff₀ hct4).mp hm_big]
      linarith
    · push Not at hU0
      exact ⟨1, hasCyclingBound_one_of_forall_eq_zero hU0 A⟩

/-- **Theorem 1** (Robust perceptron cycling): for any finite-dimensional real inner product space
`E`, nonempty finite set `U ⊆ E` with `0 ∈ convexHull ℝ (U : Set E)`, and coercive linear operator
`A : E →ₗ[ℝ] E`, there exists `C ≥ 1` such that `HasCyclingBound E U A C`. -/
theorem exists_hasCyclingBound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Finset E) (hU : U.Nonempty)
    (h0 : (0 : E) ∈ convexHull ℝ (U : Set E)) (A : E →ₗ[ℝ] E) (hA : IsCoerciveLinearMap A) :
    ∃ C : ℝ, HasCyclingBound E U A C :=
  exists_hasCyclingBound_of_finrank_eq (Module.finrank ℝ E) E rfl U hU h0 A hA

/-- **Theorem 1** (Explicit form): there exists `C ≥ 1` such that for every `B ≥ 0` and every
`B`-approximate `U`-valued trajectory `(z, u)`, `‖z k‖ ≤ C * (1 + ‖z 0‖ + B)` for all `k`. -/
theorem robust_perceptron_cycling {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Finset E) (hU : U.Nonempty)
    (h0 : (0 : E) ∈ convexHull ℝ (U : Set E)) (A : E →ₗ[ℝ] E) (hA : IsCoerciveLinearMap A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ B : ℝ, 0 ≤ B → ∀ z u : ℕ → E, IsApproxTrajectory U A B z u →
      ∀ k : ℕ, ‖z k‖ ≤ C * (1 + ‖z 0‖ + B) := by
  obtain ⟨C, hC⟩ := exists_hasCyclingBound U hU h0 A hA
  exact ⟨C, hC.one_le, fun B hB z u htraj k ↦ hC.norm_le hB htraj k⟩

/-- **Theorem 1** (Supremum / `ciSup` form): there exists `C ≥ 1` such that for every `B ≥ 0` and
every `B`-approximate trajectory `(z, u)`, the norm set `{‖z k‖ | k}` is bounded above and
`⨆ k : ℕ, ‖z k‖ ≤ C * (1 + ‖z 0‖ + B)` (equivalently `sSup (Set.range fun k ↦ ‖z k‖) ≤ ...`). -/
theorem robust_perceptron_cycling_ciSup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Finset E) (hU : U.Nonempty)
    (h0 : (0 : E) ∈ convexHull ℝ (U : Set E)) (A : E →ₗ[ℝ] E) (hA : IsCoerciveLinearMap A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ B : ℝ, 0 ≤ B → ∀ z u : ℕ → E, IsApproxTrajectory U A B z u →
      BddAbove (Set.range (fun k : ℕ ↦ ‖z k‖)) ∧
        (⨆ k : ℕ, ‖z k‖) ≤ C * (1 + ‖z 0‖ + B) := by
  obtain ⟨C, hC⟩ := exists_hasCyclingBound U hU h0 A hA
  refine ⟨C, hC.one_le, fun B hB z u htraj ↦ ?_⟩
  have hle : ∀ k : ℕ, ‖z k‖ ≤ C * (1 + ‖z 0‖ + B) := fun k ↦ hC.norm_le hB htraj k
  exact ⟨⟨C * (1 + ‖z 0‖ + B), Set.forall_mem_range.mpr hle⟩, ciSup_le hle⟩

/-- **Theorem 1** (Finite-segment form): any `B`-approximate trajectory segment on `[k₀, k₁]`
satisfies `‖z k‖ ≤ C * (1 + ‖z k₀‖ + B)` for all `k₀ ≤ k ≤ k₁`, with the same constant `C ≥ 1`. -/
theorem HasCyclingBound.norm_le_of_segment {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U : Finset E} (hU : U.Nonempty) {A : E →ₗ[ℝ] E} {C : ℝ}
    (hC : HasCyclingBound E U A C) {B : ℝ} (hB : 0 ≤ B) {k₀ k₁ : ℕ} {z u : ℕ → E}
    (hseg : IsApproxTrajectorySegment U A B k₀ k₁ z u) {k : ℕ} (hk₀ : k₀ ≤ k) (hk₁ : k ≤ k₁) :
    ‖z k‖ ≤ C * (1 + ‖z k₀‖ + B) := by
  obtain ⟨z', u', htraj', hagree⟩ := hseg.exists_isApproxTrajectory hU hB
  have hstep := hC.norm_le hB htraj' (k - k₀)
  have h0' : z' 0 = z k₀ := by simpa using hagree 0 (Nat.zero_le _)
  have hk' : z' (k - k₀) = z k := by
    have := hagree (k - k₀) (Nat.sub_le_sub_right hk₁ k₀)
    rwa [Nat.add_sub_of_le hk₀] at this
  rwa [h0', hk'] at hstep

/-- Existence of a uniform cycling bound for all finite `B`-approximate trajectory segments. -/
theorem exists_segment_cycling_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Finset E) (hU : U.Nonempty)
    (h0 : (0 : E) ∈ convexHull ℝ (U : Set E)) (A : E →ₗ[ℝ] E) (hA : IsCoerciveLinearMap A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ B : ℝ, 0 ≤ B → ∀ k₀ k₁ : ℕ, ∀ z u : ℕ → E,
      IsApproxTrajectorySegment U A B k₀ k₁ z u →
      ∀ k : ℕ, k₀ ≤ k → k ≤ k₁ → ‖z k‖ ≤ C * (1 + ‖z k₀‖ + B) := by
  obtain ⟨C, hC⟩ := exists_hasCyclingBound U hU h0 A hA
  exact ⟨C, hC.one_le, fun _ hB _ _ _ _ hseg _ hk₀ hk₁ ↦
    hC.norm_le_of_segment hU hB hseg hk₀ hk₁⟩

end MainTheoremProof

/-! ### Section 3.5: Corollary 1 (Weighted updates) -/

section WeightedUpdates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An infinite weighted `B`-approximate trajectory with step weights `0 ≤ w k ≤ w_bar`, vectors
`u k ∈ U`, recursion `z (k + 1) = z k + w k • u k`, and `B`-approximate linear oracle. -/
def IsWeightedApproxTrajectory (U : Finset E) (A : E →ₗ[ℝ] E) (w_bar B : ℝ)
    (z : ℕ → E) (w : ℕ → ℝ) (u : ℕ → E) : Prop :=
  ∀ k : ℕ, u k ∈ U ∧ 0 ≤ w k ∧ w k ≤ w_bar ∧ z (k + 1) = z k + w k • u k ∧
    ⟪A (z k), u k⟫_ℝ ≤ minLinearScore U (A (z k)) + B

theorem isWeightedApproxTrajectory_def (U : Finset E) (A : E →ₗ[ℝ] E) (w_bar B : ℝ)
    (z : ℕ → E) (w : ℕ → ℝ) (u : ℕ → E) :
    IsWeightedApproxTrajectory U A w_bar B z w u =
      ∀ k : ℕ, u k ∈ U ∧ 0 ≤ w k ∧ w k ≤ w_bar ∧ z (k + 1) = z k + w k • u k ∧
        ⟪A (z k), u k⟫_ℝ ≤ minLinearScore U (A (z k)) + B := by
  unfold IsWeightedApproxTrajectory; rfl

@[simp, grind =] theorem isWeightedApproxTrajectory_iff (U : Finset E) (A : E →ₗ[ℝ] E)
    (w_bar B : ℝ) (z : ℕ → E) (w : ℕ → ℝ) (u : ℕ → E) :
    IsWeightedApproxTrajectory U A w_bar B z w u ↔
      ∀ k : ℕ, u k ∈ U ∧ 0 ≤ w k ∧ w k ≤ w_bar ∧ z (k + 1) = z k + w k • u k ∧
        ⟪A (z k), u k⟫_ℝ ≤ minLinearScore U (A (z k)) + B := by
  unfold IsWeightedApproxTrajectory; rfl

/-- A finite-horizon weighted `B`-approximate trajectory segment on `[k₀, k₁]`. -/
def IsWeightedApproxSegment (U : Finset E) (A : E →ₗ[ℝ] E) (w_bar B : ℝ) (k₀ k₁ : ℕ)
    (z : ℕ → E) (w : ℕ → ℝ) (u : ℕ → E) : Prop :=
  k₀ ≤ k₁ ∧ ∀ k : ℕ, k₀ ≤ k → k < k₁ →
    u k ∈ U ∧ 0 ≤ w k ∧ w k ≤ w_bar ∧ z (k + 1) = z k + w k • u k ∧
      ⟪A (z k), u k⟫_ℝ ≤ minLinearScore U (A (z k)) + B

theorem isWeightedApproxSegment_def (U : Finset E) (A : E →ₗ[ℝ] E) (w_bar B : ℝ) (k₀ k₁ : ℕ)
    (z : ℕ → E) (w : ℕ → ℝ) (u : ℕ → E) :
    IsWeightedApproxSegment U A w_bar B k₀ k₁ z w u =
      (k₀ ≤ k₁ ∧ ∀ k : ℕ, k₀ ≤ k → k < k₁ →
        u k ∈ U ∧ 0 ≤ w k ∧ w k ≤ w_bar ∧ z (k + 1) = z k + w k • u k ∧
          ⟪A (z k), u k⟫_ℝ ≤ minLinearScore U (A (z k)) + B) := by
  unfold IsWeightedApproxSegment; rfl

@[simp, grind =] theorem isWeightedApproxSegment_iff (U : Finset E) (A : E →ₗ[ℝ] E)
    (w_bar B : ℝ) (k₀ k₁ : ℕ) (z : ℕ → E) (w : ℕ → ℝ) (u : ℕ → E) :
    IsWeightedApproxSegment U A w_bar B k₀ k₁ z w u ↔
      k₀ ≤ k₁ ∧ ∀ k : ℕ, k₀ ≤ k → k < k₁ →
        u k ∈ U ∧ 0 ≤ w k ∧ w k ≤ w_bar ∧ z (k + 1) = z k + w k • u k ∧
          ⟪A (z k), u k⟫_ℝ ≤ minLinearScore U (A (z k)) + B := by
  unfold IsWeightedApproxSegment; rfl

end WeightedUpdates

/-- Uniform weighted cycling bound predicate holding simultaneously for all infinite weighted
trajectories and all finite-horizon weighted segments with the same constant `C_w ≥ 1`. -/
def HasWeightedCyclingBound (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Finset E) (A : E →ₗ[ℝ] E) (C_w : ℝ) : Prop :=
  1 ≤ C_w ∧
    (∀ w_bar B : ℝ, 0 ≤ w_bar → 0 ≤ B → ∀ (z : ℕ → E) (w : ℕ → ℝ) (u : ℕ → E),
      IsWeightedApproxTrajectory U A w_bar B z w u →
      ∀ k : ℕ, ‖z k‖ ≤ C_w * (w_bar + ‖z 0‖ + B)) ∧
    (∀ w_bar B : ℝ, 0 ≤ w_bar → 0 ≤ B → ∀ k₀ k₁ : ℕ, ∀ (z : ℕ → E) (w : ℕ → ℝ) (u : ℕ → E),
      IsWeightedApproxSegment U A w_bar B k₀ k₁ z w u →
      ∀ k : ℕ, k₀ ≤ k → k ≤ k₁ → ‖z k‖ ≤ C_w * (w_bar + ‖z k₀‖ + B))

theorem hasWeightedCyclingBound_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U : Finset E) (A : E →ₗ[ℝ] E) (C_w : ℝ) :
    HasWeightedCyclingBound E U A C_w =
      (1 ≤ C_w ∧
        (∀ w_bar B : ℝ, 0 ≤ w_bar → 0 ≤ B → ∀ (z : ℕ → E) (w : ℕ → ℝ) (u : ℕ → E),
          IsWeightedApproxTrajectory U A w_bar B z w u →
          ∀ k : ℕ, ‖z k‖ ≤ C_w * (w_bar + ‖z 0‖ + B)) ∧
        (∀ w_bar B : ℝ, 0 ≤ w_bar → 0 ≤ B → ∀ k₀ k₁ : ℕ, ∀ (z : ℕ → E) (w : ℕ → ℝ) (u : ℕ → E),
          IsWeightedApproxSegment U A w_bar B k₀ k₁ z w u →
          ∀ k : ℕ, k₀ ≤ k → k ≤ k₁ → ‖z k‖ ≤ C_w * (w_bar + ‖z k₀‖ + B))) := by
  unfold HasWeightedCyclingBound; rfl

@[simp, grind =] theorem hasWeightedCyclingBound_iff (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Finset E) (A : E →ₗ[ℝ] E) (C_w : ℝ) :
    HasWeightedCyclingBound E U A C_w ↔
      1 ≤ C_w ∧
        (∀ w_bar B : ℝ, 0 ≤ w_bar → 0 ≤ B → ∀ (z : ℕ → E) (w : ℕ → ℝ) (u : ℕ → E),
          IsWeightedApproxTrajectory U A w_bar B z w u →
          ∀ k : ℕ, ‖z k‖ ≤ C_w * (w_bar + ‖z 0‖ + B)) ∧
        (∀ w_bar B : ℝ, 0 ≤ w_bar → 0 ≤ B → ∀ k₀ k₁ : ℕ, ∀ (z : ℕ → E) (w : ℕ → ℝ) (u : ℕ → E),
          IsWeightedApproxSegment U A w_bar B k₀ k₁ z w u →
          ∀ k : ℕ, k₀ ≤ k → k ≤ k₁ → ‖z k‖ ≤ C_w * (w_bar + ‖z k₀‖ + B)) := by
  unfold HasWeightedCyclingBound; rfl

section WeightedUpdatesAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The constant in `HasWeightedCyclingBound` satisfies `1 ≤ C_w`. -/
theorem HasWeightedCyclingBound.one_le {U : Finset E} {A : E →ₗ[ℝ] E} {C_w : ℝ}
    (h : HasWeightedCyclingBound E U A C_w) : 1 ≤ C_w := h.1

/-- Pointwise norm bound along an infinite weighted trajectory from `HasWeightedCyclingBound`. -/
theorem HasWeightedCyclingBound.norm_le {U : Finset E} {A : E →ₗ[ℝ] E} {C_w : ℝ}
    (h : HasWeightedCyclingBound E U A C_w) {w_bar B : ℝ} (hw : 0 ≤ w_bar) (hB : 0 ≤ B)
    {z : ℕ → E} {w : ℕ → ℝ} {u : ℕ → E} (htraj : IsWeightedApproxTrajectory U A w_bar B z w u)
    (k : ℕ) : ‖z k‖ ≤ C_w * (w_bar + ‖z 0‖ + B) := h.2.1 w_bar B hw hB z w u htraj k

/-- Pointwise norm bound along a finite weighted segment from `HasWeightedCyclingBound`. -/
theorem HasWeightedCyclingBound.norm_le_segment {U : Finset E} {A : E →ₗ[ℝ] E} {C_w : ℝ}
    (h : HasWeightedCyclingBound E U A C_w) {w_bar B : ℝ} (hw : 0 ≤ w_bar) (hB : 0 ≤ B)
    {k₀ k₁ : ℕ} {z : ℕ → E} {w : ℕ → ℝ} {u : ℕ → E}
    (hseg : IsWeightedApproxSegment U A w_bar B k₀ k₁ z w u) {k : ℕ} (hk₀ : k₀ ≤ k)
    (hk₁ : k ≤ k₁) : ‖z k‖ ≤ C_w * (w_bar + ‖z k₀‖ + B) :=
  h.2.2 w_bar B hw hB k₀ k₁ z w u hseg k hk₀ hk₁

/-- Telescoping sum identity for weighted trajectories on `[0, T)`. -/
theorem IsWeightedApproxTrajectory.z_sub_z_zero_eq_sum {U : Finset E} {A : E →ₗ[ℝ] E}
    {w_bar B : ℝ} {z : ℕ → E} {w : ℕ → ℝ} {u : ℕ → E}
    (h : IsWeightedApproxTrajectory U A w_bar B z w u) (T : ℕ) :
    z T - z 0 = ∑ k ∈ Finset.range T, w k • u k := by
  induction T with
  | zero => simp
  | succ T ih => rw [(h T).2.2.2.1, add_sub_right_comm, ih, Finset.sum_range_succ]

/-- Every infinite weighted trajectory restricts to a weighted segment on any `[k₀, k₁]`. -/
theorem IsWeightedApproxTrajectory.toSegment {U : Finset E} {A : E →ₗ[ℝ] E} {w_bar B : ℝ}
    {z : ℕ → E} {w : ℕ → ℝ} {u : ℕ → E} (h : IsWeightedApproxTrajectory U A w_bar B z w u)
    {k₀ k₁ : ℕ} (hk : k₀ ≤ k₁) : IsWeightedApproxSegment U A w_bar B k₀ k₁ z w u :=
  ⟨hk, fun k _ _ ↦ h k⟩

private theorem weighted_segment_unit_bound [FiniteDimensional ℝ E] {U : Finset E}
    (hU : U.Nonempty) {A : E →ₗ[ℝ] E} {C : ℝ} (hC : HasCyclingBound E U A C) {B : ℝ} (hB : 0 ≤ B)
    {N : ℕ} {z : ℕ → E} {w : ℕ → ℝ} {u : ℕ → E}
    (hseg : IsWeightedApproxSegment U A 1 B 0 N z w u) :
    let S_U : ℝ := ∑ v ∈ U, ‖v‖
    ‖z N‖ ≤
      C * (1 + ‖z 0‖ + B + 2 * ‖A.toContinuousLinearMap‖ * maxNormFinset U * S_U) + S_U := by
  classical
  intro S_U
  let R_U : ℝ := maxNormFinset U
  have hRU_nonneg : 0 ≤ R_U := maxNormFinset_nonneg U
  have hS_nonneg : 0 ≤ S_U := Finset.sum_nonneg fun v _ ↦ norm_nonneg v
  let a : E → ℕ → ℝ := fun v k ↦ ∑ i ∈ (Finset.range k).filter (fun i ↦ u i = v), w i
  let q : ℕ → E := fun k ↦ z 0 + ∑ v ∈ U, (⌊a v k⌋₊ : ℝ) • v
  have ha_nonneg : ∀ v k, k ≤ N → 0 ≤ a v k := fun v k hkN ↦
    Finset.sum_nonneg fun i hi ↦ (hseg.2 i (Nat.zero_le _)
      ((Finset.mem_range.mp (Finset.mem_filter.mp hi).1).trans_le hkN)).2.1
  have hz_eq : ∀ k ≤ N, z k = z 0 + ∑ v ∈ U, a v k • v := by
    intro k hkN; induction k with
    | zero => simp [a]
    | succ k ih =>
      have hstep := hseg.2 k (Nat.zero_le _) hkN
      rw [hstep.2.2.2.1, ih (Nat.le_of_succ_le hkN), add_assoc]; congr 1
      have hsplit : ∑ v ∈ U, a v (k + 1) • v =
          (∑ v ∈ U, a v k • v) + ∑ v ∈ U, (if u k = v then w k else 0) • v := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ by
          rw [← add_smul]; congr 1; dsimp [a]; rw [Finset.range_add_one, Finset.filter_insert]
          split_ifs with hkv
          · rw [Finset.sum_insert (by simp), add_comm]
          · rw [add_zero]
      rw [hsplit]; congr 1
      rw [Finset.sum_eq_single (u k) (fun v _ hne ↦ by simp [Ne.symm hne])
        (fun hnot ↦ (hnot hstep.1).elim)]; simp
  have hrem_le : ∀ k ≤ N, ‖z k - q k‖ ≤ S_U := fun k hkN ↦ by
    have hdiff : z k - q k = ∑ v ∈ U, (a v k - (⌊a v k⌋₊ : ℝ)) • v := by
      rw [hz_eq k hkN]; dsimp [q]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ ↦ (sub_smul _ _ _).symm
    rw [hdiff]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
    have hnonneg : 0 ≤ a v k - (⌊a v k⌋₊ : ℝ) := sub_nonneg.mpr (Nat.floor_le (ha_nonneg v k hkN))
    have hle1 : a v k - (⌊a v k⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one (a v k)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    simpa using mul_le_mul_of_nonneg_right hle1 (norm_nonneg v)
  have hq_step : ∀ k < N, q (k + 1) = q k ∨ q (k + 1) = q k + u k := fun k hkN ↦ by
    have hstep := hseg.2 k (Nat.zero_le _) hkN
    have ha_succ : ∀ v, a v (k + 1) = if u k = v then a v k + w k else a v k := fun v ↦ by
      dsimp [a]; rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with hkv
      · rw [Finset.sum_insert (by simp), add_comm]
      · rfl
    have hq_diff : q (k + 1) - q k =
        ((⌊a (u k) k + w k⌋₊ : ℝ) - (⌊a (u k) k⌋₊ : ℝ)) • u k := by
      dsimp [q]; rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single (u k)]
      · rw [ha_succ (u k), ite_eq_left rfl, ← sub_smul]
      · intro v _ hne; rw [ha_succ v, ite_eq_right (Ne.symm hne), sub_self]
      · intro hnot; exact (hnot hstep.1).elim
    have hfl_ge : ⌊a (u k) k⌋₊ ≤ ⌊a (u k) k + w k⌋₊ := Nat.floor_mono (by linarith [hstep.2.1])
    have hfl_lt : ⌊a (u k) k + w k⌋₊ < ⌊a (u k) k⌋₊ + 2 := by
      refine (Nat.floor_lt (add_nonneg (ha_nonneg (u k) k hkN.le) hstep.2.1)).mpr ?_
      have := Nat.lt_floor_add_one (a (u k) k); push_cast; linarith [hstep.2.2.1]
    rcases (by omega : ⌊a (u k) k + w k⌋₊ = ⌊a (u k) k⌋₊ ∨
        ⌊a (u k) k + w k⌋₊ = ⌊a (u k) k⌋₊ + 1) with heq | hsucc
    · left; rw [heq, sub_self, zero_smul, sub_eq_zero] at hq_diff; exact hq_diff
    · right; rw [hsucc] at hq_diff; push_cast at hq_diff
      rw [add_sub_cancel_left, one_smul] at hq_diff
      exact eq_add_of_sub_eq' (by simpa [add_comm] using hq_diff)
  let B' : ℝ := B + 2 * ‖A.toContinuousLinearMap‖ * R_U * S_U
  have hB'_nonneg : 0 ≤ B' := by
    have h1 : 0 ≤ ‖A.toContinuousLinearMap‖ := norm_nonneg _; dsimp [B']; positivity
  have hq_opt : ∀ k < N, ⟪A (q k), u k⟫_ℝ ≤ minLinearScore U (A (q k)) + B' := fun k hkN ↦ by
    have hstep := hseg.2 k (Nat.zero_le _) hkN
    obtain ⟨v, hv, hveq⟩ := exists_mem_minLinearScore_eq hU (A (q k)); rw [← hveq]
    have h1 : ⟪A (z k), u k - v⟫_ℝ ≤ B := by
      rw [inner_sub_right]; linarith [hstep.2.2.2.2, minLinearScore_le_inner hv (A (z k))]
    have h2 : |⟪A (q k - z k), u k - v⟫_ℝ| ≤ 2 * ‖A.toContinuousLinearMap‖ * R_U * S_U := by
      have huv : ‖u k - v‖ ≤ 2 * R_U := (norm_sub_le _ _).trans
        (by linarith [norm_le_maxNormFinset hstep.1, norm_le_maxNormFinset hv])
      have hqz_le : ‖q k - z k‖ ≤ S_U := by rw [norm_sub_rev]; exact hrem_le k hkN.le
      calc
        |⟪A (q k - z k), u k - v⟫_ℝ| ≤ ‖A (q k - z k)‖ * ‖u k - v‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖A.toContinuousLinearMap‖ * ‖q k - z k‖) * (2 * R_U) :=
          mul_le_mul (A.toContinuousLinearMap.le_opNorm _) huv (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ (‖A.toContinuousLinearMap‖ * S_U) * (2 * R_U) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hqz_le (norm_nonneg _)) (by linarith)
        _ = 2 * ‖A.toContinuousLinearMap‖ * R_U * S_U := by ring
    have hsplit : ⟪A (q k), u k⟫_ℝ - ⟪A (q k), v⟫_ℝ =
        ⟪A (z k), u k - v⟫_ℝ + ⟪A (q k - z k), u k - v⟫_ℝ := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]; ring
    linarith [(abs_le.mp h2).2]
  have hcompress : ∀ n ≤ N, ∃ (m : ℕ) (q' u' : ℕ → E),
      IsApproxTrajectorySegment U A B' 0 m q' u' ∧ q' 0 = z 0 ∧ q' m = q n := by
    intro n hnN; induction n with
    | zero =>
      refine ⟨0, fun _ ↦ z 0, fun _ ↦ u 0, (isApproxTrajectorySegment_iff _ _ _ _ _ _ _).mpr
        ⟨(isTrajectorySegment_iff _ _ _ _ _).mpr
          ⟨le_rfl, fun _ _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩,
        fun _ _ hk ↦ (Nat.not_lt_zero _ hk).elim⟩, rfl, by simp [q, a]⟩
    | succ n ih =>
      obtain ⟨m, q', u', hseg', hq0', hqm'⟩ := ih (Nat.le_of_succ_le hnN)
      rcases hq_step n hnN with hstay | hmove
      · exact ⟨m, q', u', hseg', hq0', hqm'.trans hstay.symm⟩
      · have hseg'_unp := (isApproxTrajectorySegment_iff _ _ _ _ _ _ _).mp hseg'
        have htraj'_unp := (isTrajectorySegment_iff _ _ _ _ _).mp hseg'_unp.1
        let q'' : ℕ → E := fun i ↦ if i ≤ m then q' i else q (n + 1)
        let u'' : ℕ → E := fun i ↦ if i < m then u' i else u n
        refine ⟨m + 1, q'', u'', (isApproxTrajectorySegment_iff _ _ _ _ _ _ _).mpr
          ⟨(isTrajectorySegment_iff _ _ _ _ _).mpr ⟨Nat.zero_le _, fun i _ hi ↦ ?_⟩,
            fun i _ hi ↦ ?_⟩, by simp [q'', hq0'], by simp [q'']⟩
        · by_cases him : i < m
          · have h1 := htraj'_unp.2 i (Nat.zero_le _) him
            refine ⟨by simp [u'', him, h1.1], ?_⟩
            simp only [q'', u'', ite_eq_left him, ite_eq_left him.le,
              ite_eq_left (Nat.succ_le_of_lt him), h1.2]
          · obtain rfl : i = m := by omega
            refine ⟨by simp [u'', (hseg.2 n (Nat.zero_le _) hnN).1], ?_⟩
            simp only [q'', u'', le_rfl, lt_irrefl, ↓reduceIte, Nat.not_succ_le_self, hqm', hmove]
        · by_cases him : i < m
          · simp only [q'', u'', ite_eq_left him, ite_eq_left him.le]
            exact hseg'_unp.2 i (Nat.zero_le _) him
          · obtain rfl : i = m := by omega
            simp only [q'', u'', le_rfl, lt_irrefl, ↓reduceIte, hqm']; exact hq_opt n hnN
  obtain ⟨m, q', u', hseg', hq0', hqm'⟩ := hcompress N le_rfl
  have hqN_le : ‖q N‖ ≤ C * (1 + ‖z 0‖ + B') := by
    have hb := hC.norm_le_of_segment hU hB'_nonneg hseg' (Nat.zero_le m) le_rfl
    rwa [hq0', hqm'] at hb
  have htri := norm_add_le (z N - q N) (q N); rw [sub_add_cancel] at htri
  have hremN := hrem_le N le_rfl; dsimp [B', R_U] at hqN_le; linarith

/-- **Corollary 1** (Weighted updates — uniform predicate): under the standing assumptions on
`(E, U, A)`, there exists `C_w ≥ 1` such that `HasWeightedCyclingBound E U A C_w`, covering both
infinite trajectories and arbitrary finite-horizon segments with the same constant `C_w`. -/
theorem exists_hasWeightedCyclingBound [FiniteDimensional ℝ E] (U : Finset E) (hU : U.Nonempty)
    (h0 : (0 : E) ∈ convexHull ℝ (U : Set E)) (A : E →ₗ[ℝ] E) (hA : IsCoerciveLinearMap A) :
    ∃ C_w : ℝ, HasWeightedCyclingBound E U A C_w := by
  obtain ⟨C, hC⟩ := exists_hasCyclingBound U hU h0 A hA
  let S_U : ℝ := ∑ v ∈ U, ‖v‖
  let R_U : ℝ := maxNormFinset U
  let C_w : ℝ := C * (1 + 2 * ‖A.toContinuousLinearMap‖ * R_U * S_U) + S_U
  have hS_nonneg : 0 ≤ S_U := Finset.sum_nonneg fun v _ ↦ norm_nonneg v
  have hRU_nonneg : 0 ≤ R_U := maxNormFinset_nonneg U
  have hC_ge_one : 1 ≤ C := hC.one_le
  have hC_le_Cw : C ≤ C_w := by
    dsimp [C_w]
    have : 0 ≤ 2 * ‖A.toContinuousLinearMap‖ * R_U * S_U := by positivity
    nlinarith
  have hseg_bound : ∀ w_bar B : ℝ, 0 ≤ w_bar → 0 ≤ B → ∀ k₀ k₁ : ℕ,
      ∀ (z : ℕ → E) (w : ℕ → ℝ) (u : ℕ → E),
      IsWeightedApproxSegment U A w_bar B k₀ k₁ z w u →
      ∀ k : ℕ, k₀ ≤ k → k ≤ k₁ → ‖z k‖ ≤ C_w * (w_bar + ‖z k₀‖ + B) := by
    intro w_bar B hw_bar hB k₀ k₁ z w u hseg k hk₀ hk₁
    rcases eq_or_lt_of_le hw_bar with rfl | hw_pos
    · have hconst : z k = z k₀ := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk₀
        induction d with
        | zero => simp
        | succ d ih =>
          have hstep := hseg.2 (k₀ + d) (Nat.le_add_right _ _) (by omega)
          have hw0 : w (k₀ + d) = 0 := le_antisymm hstep.2.2.1 hstep.2.1
          rw [Nat.add_succ, hstep.2.2.2.1, hw0, zero_smul, add_zero]
          exact ih (Nat.le_add_right _ _) (by omega)
      rw [hconst]; nlinarith [norm_nonneg (z k₀)]
    · let z' : ℕ → E := fun i ↦ w_bar⁻¹ • z (k₀ + i)
      let w' : ℕ → ℝ := fun i ↦ w_bar⁻¹ * w (k₀ + i)
      let u' : ℕ → E := fun i ↦ u (k₀ + i)
      have hseg' : IsWeightedApproxSegment U A 1 (B / w_bar) 0 (k - k₀) z' w' u' := by
        refine ⟨Nat.zero_le _, fun i _ hi ↦ ?_⟩
        have hstep := hseg.2 (k₀ + i) (Nat.le_add_right _ _) (by omega)
        refine ⟨hstep.1, mul_nonneg (inv_nonneg.mpr hw_pos.le) hstep.2.1,
          (inv_mul_le_iff₀ hw_pos).mpr (by simpa using hstep.2.2.1), ?_, ?_⟩
        · dsimp [z', w', u']; rw [Nat.add_succ, hstep.2.2.2.1, smul_add, smul_smul]
        · dsimp [z', u']
          rw [map_smul, real_inner_smul_left,
            minLinearScore_smul_of_nonneg U (A (z (k₀ + i))) (inv_nonneg.mpr hw_pos.le)]
          have hmul := mul_le_mul_of_nonneg_left hstep.2.2.2.2 (inv_nonneg.mpr hw_pos.le)
          linarith [show w_bar⁻¹ * (minLinearScore U (A (z (k₀ + i))) + B) =
            w_bar⁻¹ * minLinearScore U (A (z (k₀ + i))) + B / w_bar by ring]
      have hunit := weighted_segment_unit_bound hU hC (div_nonneg hB hw_pos.le) hseg'
      have hz'_end : ‖z' (k - k₀)‖ = w_bar⁻¹ * ‖z k‖ := by
        dsimp [z']; rw [Nat.add_sub_of_le hk₀, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hw_pos)]
      have hz'_0 : ‖z' 0‖ = w_bar⁻¹ * ‖z k₀‖ := by
        dsimp [z']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos)]
      rw [hz'_end, hz'_0] at hunit
      have hmul := mul_le_mul_of_nonneg_left hunit hw_pos.le
      have hlhs : w_bar * (w_bar⁻¹ * ‖z k‖) = ‖z k‖ := by field_simp [hw_pos.ne']
      have hrhs : w_bar * (C * (1 + w_bar⁻¹ * ‖z k₀‖ + B / w_bar +
          2 * ‖A.toContinuousLinearMap‖ * R_U * S_U) + S_U) =
          C * (‖z k₀‖ + B) + w_bar * C_w := by
        dsimp [C_w, R_U, S_U]; field_simp [hw_pos.ne']; ring
      rw [hlhs, hrhs] at hmul; nlinarith [norm_nonneg (z k₀)]
  exact ⟨C_w, hC_ge_one.trans hC_le_Cw, fun w_bar B hw hB z w u htraj k ↦
    hseg_bound w_bar B hw hB 0 k z w u (htraj.toSegment (Nat.zero_le k)) k (Nat.zero_le k) le_rfl,
    hseg_bound⟩

/-- **Corollary 1** (Weighted updates — `ciSup` and finite-segment explicit form): there exists
`C_w ≥ 1` bounding `⨆ k, ‖z k‖` for all infinite weighted trajectories and all finite segments. -/
theorem weighted_perceptron_cycling [FiniteDimensional ℝ E] (U : Finset E) (hU : U.Nonempty)
    (h0 : (0 : E) ∈ convexHull ℝ (U : Set E)) (A : E →ₗ[ℝ] E) (hA : IsCoerciveLinearMap A) :
    ∃ C_w : ℝ, 1 ≤ C_w ∧
      (∀ w_bar B : ℝ, 0 ≤ w_bar → 0 ≤ B → ∀ (z : ℕ → E) (w : ℕ → ℝ) (u : ℕ → E),
        IsWeightedApproxTrajectory U A w_bar B z w u →
        BddAbove (Set.range (fun k : ℕ ↦ ‖z k‖)) ∧
          (⨆ k : ℕ, ‖z k‖) ≤ C_w * (w_bar + ‖z 0‖ + B)) ∧
      (∀ w_bar B : ℝ, 0 ≤ w_bar → 0 ≤ B → ∀ k₀ k₁ : ℕ, ∀ (z : ℕ → E) (w : ℕ → ℝ) (u : ℕ → E),
        IsWeightedApproxSegment U A w_bar B k₀ k₁ z w u →
        ∀ k : ℕ, k₀ ≤ k → k ≤ k₁ → ‖z k‖ ≤ C_w * (w_bar + ‖z k₀‖ + B)) := by
  obtain ⟨C_w, hCw⟩ := exists_hasWeightedCyclingBound U hU h0 A hA
  refine ⟨C_w, hCw.one_le, fun w_bar B hw hB z w u htraj ↦ ?_, hCw.2.2⟩
  have hle : ∀ k : ℕ, ‖z k‖ ≤ C_w * (w_bar + ‖z 0‖ + B) := fun k ↦ hCw.norm_le hw hB htraj k
  exact ⟨⟨C_w * (w_bar + ‖z 0‖ + B), Set.forall_mem_range.mpr hle⟩, ciSup_le hle⟩

end WeightedUpdatesAux

/-! ### Section 3.5: Corollary 2 (Weighted averaging) -/

section WeightedAveraging

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Corollary 2** (Identity): the weighted average of the first `T` updates equals
`(∑ k < T, w k)⁻¹ • (z T - z 0)`. -/
theorem weighted_average_eq {U : Finset E} {A : E →ₗ[ℝ] E} {w_bar B : ℝ}
    {z : ℕ → E} {w : ℕ → ℝ} {u : ℕ → E} (htraj : IsWeightedApproxTrajectory U A w_bar B z w u)
    (T : ℕ) :
    (∑ k ∈ Finset.range T, w k)⁻¹ • (∑ k ∈ Finset.range T, w k • u k) =
      (∑ k ∈ Finset.range T, w k)⁻¹ • (z T - z 0) := by
  rw [htraj.z_sub_z_zero_eq_sum T]

/-- **Corollary 2** (Norm equality and upper bound): when `0 < Λ_T := ∑ k < T, w k`,
`‖Λ_T⁻¹ • ∑ k < T, w k • u k‖ = ‖z T - z 0‖ / Λ_T ≤ (C_w * (w_bar + ‖z 0‖ + B) + ‖z 0‖) / Λ_T`. -/
theorem weighted_average_norm_le {U : Finset E} {A : E →ₗ[ℝ] E} {C_w : ℝ}
    (hCw : HasWeightedCyclingBound E U A C_w) {w_bar B : ℝ} (hw : 0 ≤ w_bar) (hB : 0 ≤ B)
    {z : ℕ → E} {w : ℕ → ℝ} {u : ℕ → E} (htraj : IsWeightedApproxTrajectory U A w_bar B z w u)
    {T : ℕ} (hΛ : 0 < ∑ k ∈ Finset.range T, w k) :
    let Λ := ∑ k ∈ Finset.range T, w k
    ‖Λ⁻¹ • (∑ k ∈ Finset.range T, w k • u k)‖ = ‖z T - z 0‖ / Λ ∧
      ‖z T - z 0‖ / Λ ≤ (C_w * (w_bar + ‖z 0‖ + B) + ‖z 0‖) / Λ := by
  intro Λ
  have heq : ‖Λ⁻¹ • (∑ k ∈ Finset.range T, w k • u k)‖ = ‖z T - z 0‖ / Λ := by
    rw [weighted_average_eq htraj T, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hΛ),
      div_eq_inv_mul]
  refine ⟨heq, div_le_div_of_nonneg_right ?_ hΛ.le⟩
  exact (norm_sub_le (z T) (z 0)).trans (by linarith [hCw.norm_le hw hB htraj T])

/-- **Corollary 2** (`O(Λ_T⁻¹)` convergence to zero): if `∑ k < T, w k → ∞` as `T → ∞`, then the
weighted averages `(∑ k < T, w k)⁻¹ • ∑ k < T, w k • u k` converge to `0`. -/
theorem tendsto_weighted_average_zero {U : Finset E} {A : E →ₗ[ℝ] E} {C_w : ℝ}
    (hCw : HasWeightedCyclingBound E U A C_w) {w_bar B : ℝ} (hw : 0 ≤ w_bar) (hB : 0 ≤ B)
    {z : ℕ → E} {w : ℕ → ℝ} {u : ℕ → E} (htraj : IsWeightedApproxTrajectory U A w_bar B z w u)
    (hΛ_top : Tendsto (fun T : ℕ ↦ ∑ k ∈ Finset.range T, w k) atTop atTop) :
    Tendsto (fun T : ℕ ↦
      (∑ k ∈ Finset.range T, w k)⁻¹ • (∑ k ∈ Finset.range T, w k • u k)) atTop (𝓝 0) := by
  let M : ℝ := C_w * (w_bar + ‖z 0‖ + B) + ‖z 0‖
  have hlim_rhs : Tendsto (fun T : ℕ ↦ M * (∑ k ∈ Finset.range T, w k)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hΛ_top).const_mul M
  refine squeeze_zero_norm' ?_ hlim_rhs
  filter_upwards [hΛ_top.eventually_gt_atTop 0] with T hΛ_pos
  have hb := weighted_average_norm_le hCw hw hB htraj hΛ_pos
  rw [hb.1]; exact hb.2.trans_eq (div_eq_mul_inv _ _)

/-- **Corollary 2** (`O(T⁻¹)` bound under linear total-weight growth): if `c > 0` and
`c * T ≤ ∑ k < T, w k` for all `T ≥ T₀` with `1 ≤ T₀`, then for all `T ≥ T₀`,
`‖(∑ k < T, w k)⁻¹ • ∑ k < T, w k • u k‖ ≤ (C_w * (w_bar + ‖z 0‖ + B) + ‖z 0‖) / (c * T)`. -/
theorem weighted_average_norm_le_of_linear_growth {U : Finset E} {A : E →ₗ[ℝ] E} {C_w : ℝ}
    (hCw : HasWeightedCyclingBound E U A C_w) {w_bar B : ℝ} (hw : 0 ≤ w_bar) (hB : 0 ≤ B)
    {z : ℕ → E} {w : ℕ → ℝ} {u : ℕ → E} (htraj : IsWeightedApproxTrajectory U A w_bar B z w u)
    {c : ℝ} (hc : 0 < c) {T₀ : ℕ} (hT₀ : 1 ≤ T₀)
    (hgrow : ∀ T ≥ T₀, c * (T : ℝ) ≤ ∑ k ∈ Finset.range T, w k) {T : ℕ} (hT : T₀ ≤ T) :
    let Λ := ∑ k ∈ Finset.range T, w k
    ‖Λ⁻¹ • (∑ k ∈ Finset.range T, w k • u k)‖ ≤
      (C_w * (w_bar + ‖z 0‖ + B) + ‖z 0‖) / (c * (T : ℝ)) := by
  intro Λ
  have hT_pos : (0 : ℝ) < (T : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (Nat.succ_le_iff.mp hT₀) hT)
  have hcT_pos : 0 < c * (T : ℝ) := mul_pos hc hT_pos
  have hΛ_ge : c * (T : ℝ) ≤ Λ := hgrow T hT
  have hb := weighted_average_norm_le hCw hw hB htraj (lt_of_lt_of_le hcT_pos hΛ_ge)
  rw [hb.1]
  have hnum_nonneg : 0 ≤ C_w * (w_bar + ‖z 0‖ + B) + ‖z 0‖ := by
    have : 0 ≤ C_w := by linarith [hCw.one_le]
    nlinarith [norm_nonneg (z 0)]
  exact hb.2.trans (div_le_div_of_nonneg_left hnum_nonneg hcT_pos hΛ_ge)

/-- **Corollary 2** (Unit-weight `O(T⁻¹)` bound): for any `B`-approximate trajectory `(z, u)` and
constant `C` from Theorem 1, `‖(T : ℝ)⁻¹ • ∑ k < T, u k‖ ≤ (C * (1 + ‖z 0‖ + B) + ‖z 0‖) / T` for
every integer `T ≥ 1`. -/
theorem unit_average_norm_le {U : Finset E} {A : E →ₗ[ℝ] E} {C : ℝ}
    (hC : HasCyclingBound E U A C) {B : ℝ} (hB : 0 ≤ B) {z u : ℕ → E}
    (htraj : IsApproxTrajectory U A B z u) {T : ℕ} (hT : 1 ≤ T) :
    ‖((T : ℝ)⁻¹ • (∑ k ∈ Finset.range T, u k))‖ ≤
      (C * (1 + ‖z 0‖ + B) + ‖z 0‖) / (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hT)
  have hsum : ∑ k ∈ Finset.range T, u k = z T - z 0 := by
    have := htraj.traj.z_eq_z_zero_add_sum T; exact eq_sub_of_add_eq' this.symm
  rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT_pos), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hT_pos.le)
  exact (norm_sub_le (z T) (z 0)).trans (by linarith [hC.norm_le hB htraj T])

end WeightedAveraging

/-! ### Section 3.5: Corollary 3 (Vertex-returning polytope form) -/

section PolytopeForm

/-- On `EuclideanSpace ℝ (Fin D)`, if the symmetric part `(1 / 2) • (M + Mᵀ)` of a real matrix `M`
is positive definite, then `Matrix.toEuclideanLin M` is a coercive linear map. -/
theorem isCoerciveLinearMap_toEuclideanLin_of_symmPart_posDef {D : ℕ}
    (M : Matrix (Fin D) (Fin D) ℝ) (hM : ((1 / 2 : ℝ) • (M + Mᵀ)).PosDef) :
    IsCoerciveLinearMap (Matrix.toEuclideanLin M) := by
  have hinner_eq : ∀ x : EuclideanSpace ℝ (Fin D),
      ⟪Matrix.toEuclideanLin M x, x⟫_ℝ =
        (x.ofLp) ⬝ᵥ (((1 / 2 : ℝ) • (M + Mᵀ)) *ᵥ x.ofLp) := fun x ↦ by
    have hM_dot : ⟪Matrix.toEuclideanLin M x, x⟫_ℝ = (x.ofLp) ⬝ᵥ (M *ᵥ x.ofLp) := by
      rw [PiLp.inner_apply, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    have hMt_dot : (x.ofLp) ⬝ᵥ (Mᵀ *ᵥ x.ofLp) = (x.ofLp) ⬝ᵥ (M *ᵥ x.ofLp) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    rw [hM_dot, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, hMt_dot,
      smul_eq_mul]; ring
  by_cases hD : D = 0
  · subst hD; exact (isCoerciveLinearMap_iff _).mpr
      ⟨1, zero_lt_one, fun x ↦ by rw [Subsingleton.elim x 0]; simp⟩
  · have hsp_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) 1).Nonempty := by
      let e₀ : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hD⟩ 1
      have he₀ : e₀ ≠ 0 := fun h0 ↦ by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin D) ↦ v ⟨0, Nat.pos_of_ne_zero hD⟩) h0
        simp [e₀] at this
      exact ⟨unitDirection e₀, unitDirection_mem_sphere he₀⟩
    let q : EuclideanSpace ℝ (Fin D) → ℝ := fun x ↦ ⟪Matrix.toEuclideanLin M x, x⟫_ℝ
    have hq_cont : Continuous q := continuous_inner.comp
      ((Matrix.toEuclideanLin M).toContinuousLinearMap.continuous.prodMk continuous_id)
    obtain ⟨θ₀, hθ₀_sp, hθ₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin D)) 1).exists_isMinOn hsp_ne
        hq_cont.continuousOn
    have hθ₀_ne : θ₀ ≠ 0 := fun h0 ↦ by
      rw [h0, Metric.mem_sphere, dist_self] at hθ₀_sp; norm_num at hθ₀_sp
    have hθ₀_ofLp_ne : θ₀.ofLp ≠ 0 := fun h0 ↦ hθ₀_ne (by ext i; exact congrFun h0 i)
    have hμ_pos : 0 < q θ₀ := by
      dsimp [q]; rw [hinner_eq θ₀]
      simpa only [star_trivial] using hM.dotProduct_mulVec_pos hθ₀_ofLp_ne
    refine (isCoerciveLinearMap_iff _).mpr ⟨q θ₀, hμ_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hmin : q θ₀ ≤ q (unitDirection x) := hθ₀_min (unitDirection_mem_sphere hx)
      have hscale : ⟪Matrix.toEuclideanLin M x, x⟫_ℝ = ‖x‖ ^ 2 * q (unitDirection x) := by
        dsimp [q]; conv_lhs => rw [← norm_smul_unitDirection x]
        rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
      rw [hscale]; nlinarith [sq_nonneg ‖x‖]

/-- A linear functional `v ↦ ⟪c, v⟫_ℝ` has the same minimum over a nonempty polytope `V` and over
its finite vertex set `U` (`(U : Set E) = V.extremePoints ℝ`). -/
theorem sInf_inner_polytope_eq_minLinearScore {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {V : Set E} (hV : Convex.IsPolytope V) (hV_ne : V.Nonempty)
    {U : Finset E} (hU_eq : (U : Set E) = V.extremePoints ℝ) (c : E) :
    sInf ((fun v : E ↦ ⟪c, v⟫_ℝ) '' V) = minLinearScore U c := by
  have hU_ne : U.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨x, hx⟩ := hV_ne
    rw [hV.convexHull_extremePoints, ← hU_eq, hemp, Finset.coe_empty, convexHull_empty] at hx
    exact hx
  obtain ⟨u₀, hu₀U, hu₀_eq⟩ := exists_mem_minLinearScore_eq hU_ne c
  have hu₀V : u₀ ∈ V := extremePoints_subset (hU_eq ▸ (Finset.mem_coe.mpr hu₀U))
  have hlb : ∀ y ∈ (fun v : E ↦ ⟪c, v⟫_ℝ) '' V, minLinearScore U c ≤ y := by
    rintro _ ⟨v, hv, rfl⟩
    rw [hV.convexHull_extremePoints, ← hU_eq, Finset.mem_convexHull] at hv
    rcases hv with ⟨w, hw0, hw1, hsum⟩
    rw [Finset.centerMass_eq_of_sum_1 U id hw1] at hsum; simp only [id_eq] at hsum
    dsimp only; rw [← hsum, inner_sum]
    calc
      minLinearScore U c = ∑ u ∈ U, w u * minLinearScore U c := by
        rw [← Finset.sum_mul, hw1, one_mul]
      _ ≤ ∑ u ∈ U, w u * ⟪c, u⟫_ℝ := Finset.sum_le_sum fun u hu ↦
        mul_le_mul_of_nonneg_left (minLinearScore_le_inner hu c) (hw0 u hu)
      _ = ∑ u ∈ U, ⟪c, w u • u⟫_ℝ := Finset.sum_congr rfl fun u _ ↦
        (real_inner_smul_right _ _ _).symm
  exact le_antisymm (csInf_le ⟨minLinearScore U c, hlb⟩ ⟨u₀, hu₀V, hu₀_eq⟩)
    (le_csInf (hV_ne.image _) hlb)

/-- **Corollary 3** (Abstract vertex-returning polytope form): for a polytope `V ⊆ E` with
`0 ∈ V`, vertex set `U` (`(U : Set E) = V.extremePoints ℝ`), and coercive linear operator `A`,
there exists `C_w ≥ 1` (the constant of Corollary 1 for `(E, U, A)`) bounding every weighted
trajectory whose updates lie in `U` and satisfy `⟪A (z k), u k⟫_ℝ ≤ ⟪A (z k), v⟫_ℝ + B` for all
`v ∈ V`. -/
theorem polytope_vertex_cycling {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : Set E) (hV : Convex.IsPolytope V) (h0V : (0 : E) ∈ V)
    (U : Finset E) (hU_eq : (U : Set E) = V.extremePoints ℝ) (A : E →ₗ[ℝ] E)
    (hA : IsCoerciveLinearMap A) :
    ∃ C_w : ℝ, HasWeightedCyclingBound E U A C_w ∧
      ∀ w_bar B : ℝ, 0 ≤ w_bar → 0 ≤ B → ∀ (z : ℕ → E) (w : ℕ → ℝ) (u : ℕ → E),
        (∀ k : ℕ, u k ∈ U ∧ 0 ≤ w k ∧ w k ≤ w_bar ∧ z (k + 1) = z k + w k • u k ∧
          ∀ v ∈ V, ⟪A (z k), u k⟫_ℝ ≤ ⟪A (z k), v⟫_ℝ + B) →
        BddAbove (Set.range (fun k : ℕ ↦ ‖z k‖)) ∧
          (⨆ k : ℕ, ‖z k‖) ≤ C_w * (w_bar + ‖z 0‖ + B) ∧
          ∀ k : ℕ, ‖z k‖ ≤ C_w * (w_bar + ‖z 0‖ + B) := by
  have h0U : (0 : E) ∈ convexHull ℝ (U : Set E) := by
    rw [hU_eq, ← hV.convexHull_extremePoints]; exact h0V
  have hU_ne : U.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.coe_empty, convexHull_empty] at h0U; exact h0U
  obtain ⟨C_w, hCw⟩ := exists_hasWeightedCyclingBound U hU_ne h0U A hA
  refine ⟨C_w, hCw, fun w_bar B hw hB z w u hstep ↦ ?_⟩
  have htraj : IsWeightedApproxTrajectory U A w_bar B z w u := fun k ↦ by
    have hk := hstep k
    refine ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, ?_⟩
    rw [← sInf_inner_polytope_eq_minLinearScore hV ⟨0, h0V⟩ hU_eq (A (z k))]
    have hV_ne : V.Nonempty := ⟨0, h0V⟩
    have hle_sInf : ⟪A (z k), u k⟫_ℝ - B ≤ sInf ((fun v : E ↦ ⟪A (z k), v⟫_ℝ) '' V) :=
      le_csInf (hV_ne.image _) fun _ ⟨v, hv, heq⟩ ↦ by
        rw [← heq]; linarith [hk.2.2.2.2 v hv]
    linarith
  have hle : ∀ k : ℕ, ‖z k‖ ≤ C_w * (w_bar + ‖z 0‖ + B) := fun k ↦ hCw.norm_le hw hB htraj k
  exact ⟨⟨C_w * (w_bar + ‖z 0‖ + B), Set.forall_mem_range.mpr hle⟩, ciSup_le hle, hle⟩

/-- **Corollary 3** (Exact vertex-minimizer specialization, `B = 0`, on an abstract
finite-dimensional real inner product space): if `u k ∈ U` minimizes `v ↦ ⟪A (z k), v⟫_ℝ` over
`V`, then `‖z k‖ ≤ C_w * (w_bar + ‖z 0‖)`. -/
theorem polytope_vertex_cycling_exact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : Set E) (hV : Convex.IsPolytope V) (h0V : (0 : E) ∈ V)
    (U : Finset E) (hU_eq : (U : Set E) = V.extremePoints ℝ) (A : E →ₗ[ℝ] E)
    (hA : IsCoerciveLinearMap A) :
    ∃ C_w : ℝ, HasWeightedCyclingBound E U A C_w ∧
      ∀ w_bar : ℝ, 0 ≤ w_bar → ∀ (z : ℕ → E) (w : ℕ → ℝ) (u : ℕ → E),
        (∀ k : ℕ, u k ∈ U ∧ 0 ≤ w k ∧ w k ≤ w_bar ∧ z (k + 1) = z k + w k • u k ∧
          ∀ v ∈ V, ⟪A (z k), u k⟫_ℝ ≤ ⟪A (z k), v⟫_ℝ) →
        BddAbove (Set.range (fun k : ℕ ↦ ‖z k‖)) ∧
          (⨆ k : ℕ, ‖z k‖) ≤ C_w * (w_bar + ‖z 0‖) ∧
          ∀ k : ℕ, ‖z k‖ ≤ C_w * (w_bar + ‖z 0‖) := by
  obtain ⟨C_w, hCw, hbound⟩ := polytope_vertex_cycling V hV h0V U hU_eq A hA
  refine ⟨C_w, hCw, fun w_bar hw z w u hstep ↦ ?_⟩
  simpa using hbound w_bar 0 hw le_rfl z w u fun k ↦
    ⟨(hstep k).1, (hstep k).2.1, (hstep k).2.2.1, (hstep k).2.2.2.1,
      fun v hv ↦ by simpa using (hstep k).2.2.2.2 v hv⟩

/-- **Corollary 3** (`ℝ^D` matrix form): for a polytope `V ⊆ EuclideanSpace ℝ (Fin D)` with
`0 ∈ V`, vertex set `U` (`(U : Set _) = V.extremePoints ℝ`), and real matrix `M` with
`((1 / 2 : ℝ) • (M + Mᵀ)).PosDef`, every weighted vertex-returning trajectory with `B`-approximate
linear minimization over `V` satisfies `⨆ k, ‖z k‖ ≤ C_w * (w_bar + ‖z 0‖ + B)`. -/
theorem euclidean_polytope_vertex_cycling {D : ℕ} (V : Set (EuclideanSpace ℝ (Fin D)))
    (hV : Convex.IsPolytope V) (h0V : (0 : EuclideanSpace ℝ (Fin D)) ∈ V)
    (U : Finset (EuclideanSpace ℝ (Fin D))) (hU_eq : (U : Set _) = V.extremePoints ℝ)
    (M : Matrix (Fin D) (Fin D) ℝ) (hM : ((1 / 2 : ℝ) • (M + Mᵀ)).PosDef) :
    ∃ C_w : ℝ,
      HasWeightedCyclingBound (EuclideanSpace ℝ (Fin D)) U (Matrix.toEuclideanLin M) C_w ∧
      ∀ w_bar B : ℝ, 0 ≤ w_bar → 0 ≤ B →
        ∀ (z : ℕ → EuclideanSpace ℝ (Fin D)) (w : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin D)),
          (∀ k : ℕ, u k ∈ U ∧ 0 ≤ w k ∧ w k ≤ w_bar ∧ z (k + 1) = z k + w k • u k ∧
            ∀ v ∈ V, ⟪Matrix.toEuclideanLin M (z k), u k⟫_ℝ ≤
              ⟪Matrix.toEuclideanLin M (z k), v⟫_ℝ + B) →
          BddAbove (Set.range (fun k : ℕ ↦ ‖z k‖)) ∧
            (⨆ k : ℕ, ‖z k‖) ≤ C_w * (w_bar + ‖z 0‖ + B) ∧
            ∀ k : ℕ, ‖z k‖ ≤ C_w * (w_bar + ‖z 0‖ + B) :=
  polytope_vertex_cycling V hV h0V U hU_eq (Matrix.toEuclideanLin M)
    (isCoerciveLinearMap_toEuclideanLin_of_symmPart_posDef M hM)

/-- **Corollary 3** (`ℝ^D` matrix form, exact vertex-minimizer specialization `B = 0`). -/
theorem euclidean_polytope_vertex_cycling_exact {D : ℕ} (V : Set (EuclideanSpace ℝ (Fin D)))
    (hV : Convex.IsPolytope V) (h0V : (0 : EuclideanSpace ℝ (Fin D)) ∈ V)
    (U : Finset (EuclideanSpace ℝ (Fin D))) (hU_eq : (U : Set _) = V.extremePoints ℝ)
    (M : Matrix (Fin D) (Fin D) ℝ) (hM : ((1 / 2 : ℝ) • (M + Mᵀ)).PosDef) :
    ∃ C_w : ℝ,
      HasWeightedCyclingBound (EuclideanSpace ℝ (Fin D)) U (Matrix.toEuclideanLin M) C_w ∧
      ∀ w_bar : ℝ, 0 ≤ w_bar →
        ∀ (z : ℕ → EuclideanSpace ℝ (Fin D)) (w : ℕ → ℝ) (u : ℕ → EuclideanSpace ℝ (Fin D)),
          (∀ k : ℕ, u k ∈ U ∧ 0 ≤ w k ∧ w k ≤ w_bar ∧ z (k + 1) = z k + w k • u k ∧
            ∀ v ∈ V, ⟪Matrix.toEuclideanLin M (z k), u k⟫_ℝ ≤
              ⟪Matrix.toEuclideanLin M (z k), v⟫_ℝ) →
          BddAbove (Set.range (fun k : ℕ ↦ ‖z k‖)) ∧
            (⨆ k : ℕ, ‖z k‖) ≤ C_w * (w_bar + ‖z 0‖) ∧
            ∀ k : ℕ, ‖z k‖ ≤ C_w * (w_bar + ‖z 0‖) :=
  polytope_vertex_cycling_exact V hV h0V U hU_eq (Matrix.toEuclideanLin M)
    (isCoerciveLinearMap_toEuclideanLin_of_symmPart_posDef M hM)

end PolytopeForm

end Papers.arxiv_2609_18342
