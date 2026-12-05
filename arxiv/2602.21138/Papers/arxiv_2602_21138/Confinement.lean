module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kimon Fountoulakis, David Martínez-Rubio,
   "Complexity of Classical Acceleration for $\ell_1$-Regularized PageRank",
   arXiv:2602.21138 (v2), https://arxiv.org/abs/2602.21138. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SeparationProfile.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2602_21138.BadInstances
public import Papers.arxiv_2602_21138.FistaRate
public import Papers.arxiv_2602_21138.Objective
public import Papers.arxiv_2602_21138.WorkBound

/-!
# Boundary Confinement, High-Degree Non-Activation, and Concrete Witnesses

This module formalizes under standard Lean axioms two complementary confinement properties for
cold-start FISTA on the over-regularized $\ell_1$-regularized personalized PageRank (RPPR)
objective `F_{2ρ}`:

- **Vertex boundary, exterior, and minimum boundary degree**: `vertexExterior` and
  `minBoundaryDeg` (using `SimpleGraph.vertexBoundary` from
  `PaperLib.Combinatorics.SeparationProfile.Defs`).
- **Boundary confinement under the exposure condition**: `boundary_confinement_exposure_cleared`
  (denominator-cleared form valid for all `0 < α ≤ 1`, including `α = 1`),
  `boundary_confinement_exposure` (literal ratio `α * ρ / (2 * (1 - α))` for `0 < α < 1`),
  extrapolated-iterate confinement `supportFinset_rpprFistaY_subset_of_exposure`, and
  the `S = S_A` specialization `spuriousStepSet_subset_vertexBoundary_of_exposure` and
  `double_reg_work_boundary` (using `SimpleGraph.vol` from
  `PaperLib.Combinatorics.SpectralGraph.NormalizedCheeger`). If `v ∉ S_B`, the optimal solution
  vanishes at `v` and KKT forces `0` to already be a fixed point of the over-regularized
  proximal-gradient map, so all FISTA iterates vanish identically and confinement holds without
  adding an extra `v ∈ S` hypothesis (handling both `v ∉ S_B` and `v ∈ S_B`).
- **High-degree non-activation**: the KKT gradient comparison
  `abs_pagerankGrad_rpprOpt_two_mul_le`, the parametric degree cutoff
  `fista_degree_cutoff_of_dist_le`, the RPPR specializations `fista_degree_cutoff_twenty` and
  `fista_degree_cutoff_1600`, and the degree-pruned boundary volume reduction `lowDegSubset`,
  `spuriousStepSet_subset_lowDegSubset`, and `double_reg_work_lowDeg`.
- **Concrete non-degenerate witnesses**: `pathGraph4_confinement_witness`,
  `starGraph_hub_degree_cutoff_witness`, `exists_nondegenerate_rppr_confinement_witness`, and
  `exists_nonempty_inactiveSmallB_witness`.

## Main declarations

- `vertexExterior`, `vertexExterior_def`, `mem_vertexExterior_iff`,
  `not_adj_of_mem_vertexExterior_of_mem`.
- `minBoundaryDeg`, `minBoundaryDeg_def`, `minBoundaryDeg_eq_inf'`, `minBoundaryDeg_of_empty`,
  `minBoundaryDeg_le_degree`.
- `boundary_confinement_exposure_cleared`, `boundary_confinement_exposure`,
  `supportFinset_rpprFistaY_subset_of_exposure`,
  `spuriousStepSet_subset_vertexBoundary_of_exposure`, `double_reg_work_boundary`.
- `abs_pagerankGrad_rpprOpt_two_mul_le`, `fista_degree_cutoff_of_dist_le`,
  `fista_degree_cutoff_twenty`, `fista_degree_cutoff_1600`, `lowDegSubset`,
  `lowDegSubset_def`, `mem_lowDegSubset_iff`, `spuriousStepSet_subset_lowDegSubset`,
  `double_reg_work_lowDeg`.
- `pathGraph4_confinement_witness`, `starGraph_hub_degree_cutoff_witness`,
  `exists_nondegenerate_rppr_confinement_witness`, `exists_nonempty_inactiveSmallB_witness`.

## Source correspondence

Corresponds to `main.tex` (lines 489–514 and 1050–1190):
- ,  (lines 489–504,
  1050–1097): `SimpleGraph.vertexBoundary`, `vertexExterior`, `minBoundaryDeg`,
  `boundary_confinement_exposure_cleared`, `boundary_confinement_exposure`,
  `supportFinset_rpprFistaY_subset_of_exposure`.
- Remarks on lines 508–514: `SimpleGraph.vol`,
  `spuriousStepSet_subset_vertexBoundary_of_exposure`, `double_reg_work_boundary`, `lowDegSubset`,
  `spuriousStepSet_subset_lowDegSubset`, `double_reg_work_lowDeg`.
-  and line 1114 (lines 1103–1190):
  `abs_pagerankGrad_rpprOpt_two_mul_le`, `fista_degree_cutoff_of_dist_le`,
  `fista_degree_cutoff_twenty`, `fista_degree_cutoff_1600`.
- Non-vacuity witnesses for boundary confinement, degree cutoff, and :
  `pathGraph4_confinement_witness`, `starGraph_hub_degree_cutoff_witness`,
  `exists_nondegenerate_rppr_confinement_witness`, `exists_nonempty_inactiveSmallB_witness`.

## Formalization notes

None.
-/

@[expose] public section

open Finset Matrix Set

namespace Papers.arxiv_2602_21138

/-! ### 1. Vertex Exterior and Minimum Boundary Degree -/

section VertexBoundary

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
/-- Vertex exterior `Ext(S) = V \ (S ∪ ∂S)` of `S : Finset V`. -/
noncomputable def vertexExterior (S : Finset V) : Finset V :=
  Finset.univ \ (S ∪ G.vertexBoundary S)

omit [DecidableRel G.Adj] in
/-- Definitional expansion of `vertexExterior`. -/
theorem vertexExterior_def (S : Finset V) :
    vertexExterior G S = Finset.univ \ (S ∪ G.vertexBoundary S) := rfl

omit [DecidableRel G.Adj] in
/-- Membership characterization for `vertexExterior`. -/
@[simp, grind =]
theorem mem_vertexExterior_iff (S : Finset V) (i : V) :
    i ∈ vertexExterior G S ↔ i ∉ S ∧ i ∉ G.vertexBoundary S := by
  simp [vertexExterior_def, not_or]

omit [DecidableRel G.Adj] in
/-- No vertex in `vertexExterior G S` is adjacent to any vertex in `S`. -/
theorem not_adj_of_mem_vertexExterior_of_mem {S : Finset V} {i u : V}
    (hi : i ∈ vertexExterior G S) (hu : u ∈ S) : ¬ G.Adj i u := by
  rw [mem_vertexExterior_iff] at hi
  intro hadj
  exact hi.2 (PaperLib.SimpleGraph.mem_vertexBoundary_iff.mpr ⟨hi.1, u, hu, hadj.symm⟩)

omit [DecidableEq V] in
/-- Minimum degree `d_{min ∂S}` over the vertex boundary `G.vertexBoundary S` (returning `0` when
the vertex boundary is empty). -/
noncomputable def minBoundaryDeg (S : Finset V) : ℕ :=
  if h : (G.vertexBoundary S).Nonempty then (G.vertexBoundary S).inf' h fun j ↦ G.degree j
  else 0

omit [DecidableEq V] in
/-- Definitional expansion of `minBoundaryDeg`. -/
theorem minBoundaryDeg_def (S : Finset V) :
    minBoundaryDeg G S =
      if h : (G.vertexBoundary S).Nonempty then (G.vertexBoundary S).inf' h fun j ↦ G.degree j
      else 0 :=
  rfl

omit [DecidableEq V] in
/-- Characterization of `minBoundaryDeg` as `Finset.inf'` when `G.vertexBoundary S` is
nonempty. -/
theorem minBoundaryDeg_eq_inf' {S : Finset V} (h : (G.vertexBoundary S).Nonempty) :
    minBoundaryDeg G S = (G.vertexBoundary S).inf' h fun j ↦ G.degree j := by
  simp [minBoundaryDeg_def, h]

omit [DecidableEq V] in
/-- When the vertex boundary is empty, `minBoundaryDeg G S = 0`. -/
@[simp]
theorem minBoundaryDeg_of_empty {S : Finset V} (h : G.vertexBoundary S = ∅) :
    minBoundaryDeg G S = 0 := by
  simp [minBoundaryDeg_def, h]

omit [DecidableEq V] in
/-- Every vertex in `G.vertexBoundary S` has degree at least `minBoundaryDeg G S`. -/
theorem minBoundaryDeg_le_degree {S : Finset V} {j : V} (hj : j ∈ G.vertexBoundary S) :
    minBoundaryDeg G S ≤ G.degree j := by
  have hne : (G.vertexBoundary S).Nonempty := ⟨j, hj⟩
  rw [minBoundaryDeg_eq_inf' G hne]
  exact Finset.inf'_le (fun u ↦ G.degree u) hj

end VertexBoundary

/-! ### 2. Boundary Confinement by Exposure -/

section BoundaryConfinement

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma rpprFistaY_apply_eq_zero {α ρ : ℝ} {s : EuclideanSpace ℝ V} {k : ℕ} {i : V}
    (hx : rpprFistaX G α (2 * ρ) s k i = 0)
    (hp : rpprFistaPrevX G α (2 * ρ) s k i = 0) : rpprFistaY G α (2 * ρ) s k i = 0 := by
  have hy := congrFun (congrArg WithLp.ofLp (rpprFistaY_eq G α (2 * ρ) s k)) i
  change rpprFistaY G α (2 * ρ) s k i =
    rpprFistaX G α (2 * ρ) s k i +
      fistaMomentum 1 α * (rpprFistaX G α (2 * ρ) s k i -
        rpprFistaPrevX G α (2 * ρ) s k i) at hy
  rw [hx, hp, sub_zero, mul_zero, add_zero] at hy
  exact hy

private lemma supportFinset_rpprFistaY_subset {α ρ : ℝ} {s : EuclideanSpace ℝ V}
    {T : Finset V} {k : ℕ}
    (hx : supportFinset (rpprFistaX G α (2 * ρ) s k) ⊆ T)
    (hprev : supportFinset (rpprFistaPrevX G α (2 * ρ) s k) ⊆ T) :
    supportFinset (rpprFistaY G α (2 * ρ) s k) ⊆ T := by
  intro j hj
  by_contra hjT
  have hxj : rpprFistaX G α (2 * ρ) s k j = 0 :=
    by_contra fun hne ↦ hjT (hx ((mem_supportFinset_iff _ j).mpr hne))
  have hpj : rpprFistaPrevX G α (2 * ρ) s k j = 0 :=
    by_contra fun hne ↦ hjT (hprev ((mem_supportFinset_iff _ j).mpr hne))
  exact (mem_supportFinset_iff _ j).mp hj (rpprFistaY_apply_eq_zero G hxj hpj)

private lemma rpprFistaX_eq_zero_of_not_mem_rpprOptSupp {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ : 0 ≤ ρ) (v : V) (hv : v ∉ rpprOptSupp G α (2 * ρ) (seedVec v)) (k : ℕ) :
    rpprFistaX G α (2 * ρ) (seedVec v) k = 0 ∧
      rpprFistaPrevX G α (2 * ρ) (seedVec v) k = 0 := by
  set xB := rpprOpt G α (2 * ρ) (seedVec v)
  have hxBv : xB v = 0 := not_not.mp ((mem_rpprOptSupp_iff G α (2 * ρ) (seedVec v) v).not.mp hv)
  have hgrad := pagerankGrad_rpprOpt_of_eq_zero G hα0 hα1 (by linarith : 0 ≤ 2 * ρ)
    (seedVec_nonneg v) hxBv
  have hQv : (pagerankMatrix G α *ᵥ xB.ofLp) v ≤ 0 := by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)]
    have hdiag : pagerankMatrix G α v v * xB.ofLp v = 0 := by
      rw [show xB.ofLp v = xB v from rfl, hxBv, mul_zero]
    rw [hdiag, zero_add]
    refine Finset.sum_nonpos fun j hj ↦ ?_
    exact mul_nonpos_of_nonpos_of_nonneg
      (pagerankMatrix_offDiag_nonpos G hα1 (Finset.mem_erase.mp hj).1.symm)
      (rpprOpt_nonneg G hα0 hα1 (by linarith : 0 ≤ 2 * ρ) (seedVec_nonneg v) j)
  have hrhs_le : pagerankRhs G α (seedVec v) v ≤ α * (2 * ρ) * Real.sqrt (G.degree v) := by
    have h1 := hgrad.1
    rw [pagerankGrad_apply] at h1
    linarith
  have hprox0 : rpprProxGrad G α (2 * ρ) (seedVec v) 0 = 0 := by
    ext i
    change rpprProxGrad G α (2 * ρ) (seedVec v) 0 i = 0
    rw [rpprProxGrad_apply]
    have hgrad0 : pagerankGrad G α (seedVec v) 0 i = -pagerankRhs G α (seedVec v) i := by
      rw [pagerankGrad_apply]
      change (pagerankMatrix G α *ᵥ (0 : V → ℝ)) i - pagerankRhs G α (seedVec v) i = _
      rw [Matrix.mulVec_zero, Pi.zero_apply, zero_sub]
    have hzero0 : (0 : EuclideanSpace ℝ V) i = 0 := rfl
    rw [hzero0, hgrad0, zero_sub, neg_neg]
    refine (softThreshold_eq_zero_iff (by positivity)).mpr ?_
    rw [abs_of_nonneg (pagerankRhs_nonneg G hα0.le (seedVec_nonneg v) i)]
    by_cases hiv : i = v
    · subst hiv; exact hrhs_le
    · rw [pagerankRhs_apply, seedVec_apply_of_ne hiv, mul_zero, mul_zero]
      positivity
  induction k with
  | zero => exact ⟨rpprFistaX_zero G α (2 * ρ) (seedVec v),
      rpprFistaPrevX_zero G α (2 * ρ) (seedVec v)⟩
  | succ m ih =>
    have hy0 : rpprFistaY G α (2 * ρ) (seedVec v) m = 0 := by
      rw [rpprFistaY_eq, ih.1, ih.2, sub_self, smul_zero, add_zero]
    refine ⟨?_, ?_⟩
    · rw [rpprFistaX_succ G hα0.le (by linarith : 0 ≤ 2 * ρ), hy0, hprox0]
    · rw [rpprFistaPrevX_succ, ih.1]

private lemma rpprForward_exterior_eq_sum {α : ℝ} {v i : V} {S : Finset V}
    {y : EuclideanSpace ℝ V} (hy : supportFinset y ⊆ S ∪ G.vertexBoundary S)
    (hi : i ∈ vertexExterior G S) (hiv : i ≠ v) :
    y i - pagerankGrad G α (seedVec v) y i =
      ∑ j ∈ G.neighborFinset i ∩ G.vertexBoundary S,
        ((1 - α) / 2) * (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ * y j := by
  have hi_not_union : i ∉ S ∪ G.vertexBoundary S := by
    rw [mem_vertexExterior_iff] at hi
    simp [hi.1, hi.2]
  have hyi : y i = 0 := by
    by_contra hne
    exact hi_not_union (hy ((mem_supportFinset_iff y i).mpr hne))
  rw [hyi, zero_sub, pagerankGrad_apply, pagerankRhs_apply, seedVec_apply_of_ne hiv,
    mul_zero, mul_zero, sub_zero, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j ↦ j ∈ G.neighborFinset i ∩ G.vertexBoundary S)]
  have hfilt : Finset.univ.filter (fun j ↦ j ∈ G.neighborFinset i ∩ G.vertexBoundary S) =
      G.neighborFinset i ∩ G.vertexBoundary S := by
    ext j; simp
  have hzero : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ G.neighborFinset i ∩ G.vertexBoundary S),
      -(pagerankMatrix G α i j * y.ofLp j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hnot : j ∉ G.neighborFinset i ∩ G.vertexBoundary S := (Finset.mem_filter.mp hj).2
    by_cases hij : i = j
    · subst hij
      change -(pagerankMatrix G α i i * y i) = 0
      rw [hyi, mul_zero, neg_zero]
    · by_cases hadj : G.Adj i j
      · have hj_notB : j ∉ G.vertexBoundary S := fun hB ↦
          hnot (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset i j).mpr hadj, hB⟩)
        have hj_notS : j ∉ S := fun hS ↦
          not_adj_of_mem_vertexExterior_of_mem G hi hS hadj
        have hyj : y j = 0 := by
          by_contra hne
          rcases Finset.mem_union.mp (hy ((mem_supportFinset_iff y j).mpr hne)) with hS | hB
          · exact hj_notS hS
          · exact hj_notB hB
        change -(pagerankMatrix G α i j * y j) = 0
        rw [hyj, mul_zero, neg_zero]
      · rw [pagerankMatrix_apply_of_ne_not_adj G α hij hadj, zero_mul, neg_zero]
  rw [hfilt, hzero, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hadj : G.Adj i j := (G.mem_neighborFinset i j).mp (Finset.mem_inter.mp hj).1
  rw [pagerankMatrix_apply_of_adj G α hadj]
  change -(-((1 - α) / 2) * (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ * y j) = _
  ring

private lemma abs_rpprForward_exterior_lt_false {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ : 0 < ρ) (hdeg : ∀ j : V, 0 < G.degree j) {v i : V} {S : Finset V}
    {y : EuclideanSpace ℝ V} (hy : supportFinset y ⊆ S ∪ G.vertexBoundary S)
    (hy_norm : ‖y‖ ≤ Real.sqrt 20 + 1) (hi : i ∈ vertexExterior G S) (hiv : i ≠ v)
    (hexp : 4 * (1 - α) ^ 2 * ((G.neighborFinset i ∩ G.vertexBoundary S).card : ℝ) ≤
      (α * ρ) ^ 2 * (G.degree i : ℝ) ^ 2 * (minBoundaryDeg G S : ℝ))
    (hact : α * (2 * ρ) * Real.sqrt (G.degree i) <
      |y i - pagerankGrad G α (seedVec v) y i|) : False := by
  rw [rpprForward_exterior_eq_sum G hy hi hiv] at hact
  set B_i := G.neighborFinset i ∩ G.vertexBoundary S
  by_cases hBi : B_i.Nonempty
  · obtain ⟨j₀, hj₀⟩ := hBi
    have hj₀B : j₀ ∈ G.vertexBoundary S := (Finset.mem_inter.mp hj₀).2
    have hBne : (G.vertexBoundary S).Nonempty := ⟨j₀, hj₀B⟩
    have hmin_pos : 0 < minBoundaryDeg G S := by
      rw [minBoundaryDeg_eq_inf' G hBne]
      obtain ⟨jstar, hjstar, hEq⟩ := Finset.exists_mem_eq_inf' hBne fun u ↦ G.degree u
      rw [hEq]
      exact hdeg jstar
    have hmin_rt_pos : 0 < Real.sqrt (minBoundaryDeg G S) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr hmin_pos)
    have hdi_rt_pos : 0 < Real.sqrt (G.degree i) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg i))
    have h1a : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    have hterm_le : ∀ j ∈ B_i,
        |((1 - α) / 2) * (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ * y j| ≤
          ((1 - α) / (2 * Real.sqrt (G.degree i) * Real.sqrt (minBoundaryDeg G S))) * |y j| := by
      intro j hj
      have hjB : j ∈ G.vertexBoundary S := (Finset.mem_inter.mp hj).2
      have hmin_le : (minBoundaryDeg G S : ℝ) ≤ G.degree j :=
        by exact_mod_cast minBoundaryDeg_le_degree G hjB
      have hrt_le : Real.sqrt (minBoundaryDeg G S) ≤ Real.sqrt (G.degree j) :=
        Real.sqrt_le_sqrt hmin_le
      have hinv_le : (Real.sqrt (G.degree j))⁻¹ ≤ (Real.sqrt (minBoundaryDeg G S))⁻¹ :=
        (inv_le_inv₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg j))) hmin_rt_pos).mpr hrt_le
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 - α) / 2),
        abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹),
        Real.sqrt_mul (Nat.cast_nonneg _), mul_inv]
      have hfac : ((1 - α) / 2) * ((Real.sqrt (G.degree i))⁻¹ * (Real.sqrt (G.degree j))⁻¹) ≤
          (1 - α) / (2 * Real.sqrt (G.degree i) * Real.sqrt (minBoundaryDeg G S)) := by
        calc ((1 - α) / 2) * ((Real.sqrt (G.degree i))⁻¹ * (Real.sqrt (G.degree j))⁻¹)
            ≤ ((1 - α) / 2) * ((Real.sqrt (G.degree i))⁻¹ *
                (Real.sqrt (minBoundaryDeg G S))⁻¹) := by gcongr
          _ = (1 - α) / (2 * Real.sqrt (G.degree i) * Real.sqrt (minBoundaryDeg G S)) := by
              ring
      exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
    have hsum_abs :
        |∑ j ∈ B_i, ((1 - α) / 2) * (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ * y j| ≤
          ((1 - α) / (2 * Real.sqrt (G.degree i) * Real.sqrt (minBoundaryDeg G S))) *
            ∑ j ∈ B_i, |y j| := by
      refine (Finset.abs_sum_le_sum_abs _ B_i).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm_le
    have hcs_sq : (∑ j ∈ B_i, |y j|) ^ 2 ≤ (B_i.card : ℝ) * ‖y‖ ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq B_i (fun _ ↦ (1 : ℝ)) (fun j ↦ |y j|)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hsum_norm : ∑ j ∈ B_i, |y j| ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have heq : ∑ j ∈ B_i, |y j| ^ 2 = ∑ j ∈ B_i, (y j) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ sq_abs (y j)
        exact heq.symm ▸ Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      exact hcs.trans (mul_le_mul_of_nonneg_left hsum_norm (Nat.cast_nonneg _))
    have hcs_rt : ∑ j ∈ B_i, |y j| ≤ Real.sqrt (B_i.card : ℝ) * ‖y‖ := by
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
        ← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_mul (Nat.cast_nonneg _)]
      exact Real.sqrt_le_sqrt hcs_sq
    have hy_six : ‖y‖ ≤ 6 := by
      have h20 : Real.sqrt 20 ≤ 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith
    have hexp_sq : (2 * (1 - α) * Real.sqrt (B_i.card : ℝ)) ^ 2 ≤
        (α * ρ * (G.degree i : ℝ) * Real.sqrt (minBoundaryDeg G S)) ^ 2 := by
      calc (2 * (1 - α) * Real.sqrt (B_i.card : ℝ)) ^ 2
          = 4 * (1 - α) ^ 2 * (Real.sqrt (B_i.card : ℝ)) ^ 2 := by ring
        _ = 4 * (1 - α) ^ 2 * (B_i.card : ℝ) := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
        _ ≤ (α * ρ) ^ 2 * (G.degree i : ℝ) ^ 2 * (minBoundaryDeg G S : ℝ) := hexp
        _ = (α * ρ) ^ 2 * (G.degree i : ℝ) ^ 2 * (Real.sqrt (minBoundaryDeg G S)) ^ 2 := by
            rw [Real.sq_sqrt (Nat.cast_nonneg _)]
        _ = (α * ρ * (G.degree i : ℝ) * Real.sqrt (minBoundaryDeg G S)) ^ 2 := by ring
    have hexp_rt : 2 * (1 - α) * Real.sqrt (B_i.card : ℝ) ≤
        α * ρ * (G.degree i : ℝ) * Real.sqrt (minBoundaryDeg G S) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * (1 - α) * Real.sqrt (B_i.card : ℝ)),
        ← Real.sqrt_sq (by positivity :
          0 ≤ α * ρ * (G.degree i : ℝ) * Real.sqrt (minBoundaryDeg G S))]
      exact Real.sqrt_le_sqrt hexp_sq
    set S_sum := |∑ j ∈ B_i, ((1 - α) / 2) *
      (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ * y j|
    have hmul_S : 4 * Real.sqrt (G.degree i) * Real.sqrt (minBoundaryDeg G S) * S_sum ≤
        2 * (1 - α) * ∑ j ∈ B_i, |y j| := by
      have hmult := mul_le_mul_of_nonneg_left hsum_abs
        (by positivity : 0 ≤ 4 * Real.sqrt (G.degree i) * Real.sqrt (minBoundaryDeg G S))
      have heq : 4 * Real.sqrt (G.degree i) * Real.sqrt (minBoundaryDeg G S) *
          (((1 - α) / (2 * Real.sqrt (G.degree i) * Real.sqrt (minBoundaryDeg G S))) *
            ∑ j ∈ B_i, |y j|) = 2 * (1 - α) * ∑ j ∈ B_i, |y j| := by
        have h1 : Real.sqrt (G.degree i) ≠ 0 := hdi_rt_pos.ne'
        have h2 : Real.sqrt (minBoundaryDeg G S) ≠ 0 := hmin_rt_pos.ne'
        field_simp; ring
      exact hmult.trans_eq heq
    have hmul_upp : 4 * Real.sqrt (G.degree i) * Real.sqrt (minBoundaryDeg G S) * S_sum ≤
        6 * α * ρ * (G.degree i : ℝ) * Real.sqrt (minBoundaryDeg G S) := by
      calc 4 * Real.sqrt (G.degree i) * Real.sqrt (minBoundaryDeg G S) * S_sum
          ≤ 2 * (1 - α) * ∑ j ∈ B_i, |y j| := hmul_S
        _ ≤ 2 * (1 - α) * (Real.sqrt (B_i.card : ℝ) * ‖y‖) := by gcongr
        _ = (2 * (1 - α) * Real.sqrt (B_i.card : ℝ)) * ‖y‖ := by ring
        _ ≤ (α * ρ * (G.degree i : ℝ) * Real.sqrt (minBoundaryDeg G S)) * 6 :=
            mul_le_mul hexp_rt hy_six (norm_nonneg _) (by positivity)
        _ = 6 * α * ρ * (G.degree i : ℝ) * Real.sqrt (minBoundaryDeg G S) := by ring
    have hmul_low : 8 * α * ρ * (G.degree i : ℝ) * Real.sqrt (minBoundaryDeg G S) <
        4 * Real.sqrt (G.degree i) * Real.sqrt (minBoundaryDeg G S) * S_sum := by
      have hlt := mul_lt_mul_of_pos_left hact
        (by positivity : 0 < 4 * Real.sqrt (G.degree i) * Real.sqrt (minBoundaryDeg G S))
      have heq : 4 * Real.sqrt (G.degree i) * Real.sqrt (minBoundaryDeg G S) *
          (α * (2 * ρ) * Real.sqrt (G.degree i)) =
          8 * α * ρ * (G.degree i : ℝ) * Real.sqrt (minBoundaryDeg G S) := by
        calc 4 * Real.sqrt (G.degree i) * Real.sqrt (minBoundaryDeg G S) *
              (α * (2 * ρ) * Real.sqrt (G.degree i))
            = 8 * α * ρ * (Real.sqrt (G.degree i) * Real.sqrt (G.degree i)) *
                Real.sqrt (minBoundaryDeg G S) := by ring
          _ = 8 * α * ρ * (G.degree i : ℝ) * Real.sqrt (minBoundaryDeg G S) := by
              rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
      exact heq ▸ hlt
    have hpos_rhs : 0 < α * ρ * (G.degree i : ℝ) * Real.sqrt (minBoundaryDeg G S) := by
      have hdi_pos : (0 : ℝ) < G.degree i := Nat.cast_pos.mpr (hdeg i)
      positivity
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hBi
    rw [hBi, Finset.sum_empty, abs_zero] at hact
    linarith [(by positivity : 0 ≤ α * (2 * ρ) * Real.sqrt (G.degree i))]

/-- Denominator-cleared boundary confinement theorem (valid for all `0 < α ≤ 1`): if
`S_B ⊆ S` and every exterior vertex `i ∈ vertexExterior G S` satisfies the cleared exposure
bound `4 * (1 - α)^2 * |N(i) ∩ ∂S| ≤ (α * ρ)^2 * d_i^2 * d_{min ∂S}`, then all FISTA
iterates on `F_{2ρ}` remain supported inside `S ∪ G.vertexBoundary S`. -/
theorem boundary_confinement_exposure_cleared {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hρ : 0 < ρ) (hdeg : ∀ j : V, 0 < G.degree j) (v : V) (S : Finset V)
    (hSB : rpprOptSupp G α (2 * ρ) (seedVec v) ⊆ S)
    (hexp : ∀ i ∈ vertexExterior G S,
      4 * (1 - α) ^ 2 * ((G.neighborFinset i ∩ G.vertexBoundary S).card : ℝ) ≤
        (α * ρ) ^ 2 * (G.degree i : ℝ) ^ 2 * (minBoundaryDeg G S : ℝ)) :
    ∀ k : ℕ, supportFinset (rpprFistaX G α (2 * ρ) (seedVec v) k) ⊆ S ∪ G.vertexBoundary S := by
  by_cases hv : v ∈ rpprOptSupp G α (2 * ρ) (seedVec v)
  · have hvS : v ∈ S := hSB hv
    suffices hboth : ∀ k : ℕ,
        supportFinset (rpprFistaX G α (2 * ρ) (seedVec v) k) ⊆ S ∪ G.vertexBoundary S ∧
          supportFinset (rpprFistaPrevX G α (2 * ρ) (seedVec v) k) ⊆ S ∪ G.vertexBoundary S by
      exact fun k ↦ (hboth k).1
    intro k
    induction k with
    | zero =>
      rw [rpprFistaX_zero, rpprFistaPrevX_zero, supportFinset_zero]
      exact ⟨Finset.empty_subset _, Finset.empty_subset _⟩
    | succ m ih =>
      have hy : supportFinset (rpprFistaY G α (2 * ρ) (seedVec v) m) ⊆ S ∪ G.vertexBoundary S :=
        supportFinset_rpprFistaY_subset G ih.1 ih.2
      refine ⟨?_, ?_⟩
      · intro i hi
        by_contra hiT
        have hi_ext : i ∈ vertexExterior G S := by
          rw [vertexExterior_def, Finset.mem_sdiff]
          exact ⟨Finset.mem_univ i, hiT⟩
        have hiv : i ≠ v := fun heq ↦ hiT (Finset.mem_union_left _ (heq ▸ hvS))
        have hne : rpprFistaX G α (2 * ρ) (seedVec v) (m + 1) i ≠ 0 :=
          (mem_supportFinset_iff _ i).mp hi
        rw [rpprFistaX_succ_apply G hα0.le (by linarith : 0 ≤ 2 * ρ)] at hne
        have hact : α * (2 * ρ) * Real.sqrt (G.degree i) <
            |rpprFistaY G α (2 * ρ) (seedVec v) m i -
              pagerankGrad G α (seedVec v) (rpprFistaY G α (2 * ρ) (seedVec v) m) i| :=
          lt_of_not_ge ((softThreshold_eq_zero_iff (by positivity)).not.mp hne)
        have hy_dist := norm_rpprFistaY_sub_le_sqrt_twenty G hα0 hα1 (by linarith : 0 ≤ 2 * ρ)
          (hdeg v) m
        have hxB_norm := norm_rpprOpt_le_one G hα0 hα1 (by linarith : 0 ≤ 2 * ρ) (hdeg v)
        have hy_norm : ‖rpprFistaY G α (2 * ρ) (seedVec v) m‖ ≤ Real.sqrt 20 + 1 := by
          have htri := norm_add_le
            (rpprFistaY G α (2 * ρ) (seedVec v) m - rpprOpt G α (2 * ρ) (seedVec v))
            (rpprOpt G α (2 * ρ) (seedVec v))
          rw [sub_add_cancel] at htri
          linarith
        exact abs_rpprForward_exterior_lt_false G hα0 hα1 hρ hdeg hy hy_norm hi_ext hiv
          (hexp i hi_ext) hact
      · rw [rpprFistaPrevX_succ]
        exact ih.1
  · intro k
    have hx0 := (rpprFistaX_eq_zero_of_not_mem_rpprOptSupp G hα0 hα1 hρ.le v hv k).1
    rw [hx0, supportFinset_zero]
    exact Finset.empty_subset _

/-- Boundary confinement by exposure: for `0 < α < 1`, `0 < ρ`, positive vertex degrees,
`S_B ⊆ S`, and the exterior exposure condition
`|N(i) ∩ ∂S| / d_i ≤ (α * ρ / (2 * (1 - α))) ^ 2 * d_i * d_{min ∂S}` for all `i ∈ Ext(S)`,
every cold-start FISTA iterate on `F_{2ρ}` stays supported inside `S ∪ G.vertexBoundary S`. -/
theorem boundary_confinement_exposure {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ)
    (hdeg : ∀ j : V, 0 < G.degree j) (v : V) (S : Finset V)
    (hSB : rpprOptSupp G α (2 * ρ) (seedVec v) ⊆ S)
    (hexp : ∀ i ∈ vertexExterior G S,
      ((G.neighborFinset i ∩ G.vertexBoundary S).card : ℝ) / (G.degree i : ℝ) ≤
        (α * ρ / (2 * (1 - α))) ^ 2 * (G.degree i : ℝ) * (minBoundaryDeg G S : ℝ)) :
    ∀ k : ℕ, supportFinset (rpprFistaX G α (2 * ρ) (seedVec v) k) ⊆ S ∪ G.vertexBoundary S := by
  refine boundary_confinement_exposure_cleared G hα0 hα1.le hρ hdeg v S hSB fun i hi ↦ ?_
  have h1a : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have hdi : (G.degree i : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hdeg i)).ne'
  have hmul := mul_le_mul_of_nonneg_left (hexp i hi)
    (by positivity : 0 ≤ 4 * (1 - α) ^ 2 * (G.degree i : ℝ))
  field_simp at hmul
  calc 4 * (1 - α) ^ 2 * ((G.neighborFinset i ∩ G.vertexBoundary S).card : ℝ)
      = (1 - α) ^ 2 * ((G.neighborFinset i ∩ G.vertexBoundary S).card : ℝ) * 2 ^ 2 := by ring
    _ ≤ α ^ 2 * (G.degree i : ℝ) ^ 2 * ρ ^ 2 * (minBoundaryDeg G S : ℝ) := hmul
    _ = (α * ρ) ^ 2 * (G.degree i : ℝ) ^ 2 * (minBoundaryDeg G S : ℝ) := by ring

/-- Extrapolated-iterate confinement under the exposure assumption: all extrapolated FISTA
iterates `y_k` on `F_{2ρ}` also remain supported inside `S ∪ G.vertexBoundary S`. -/
theorem supportFinset_rpprFistaY_subset_of_exposure {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : 0 < ρ) (hdeg : ∀ j : V, 0 < G.degree j) (v : V) (S : Finset V)
    (hSB : rpprOptSupp G α (2 * ρ) (seedVec v) ⊆ S)
    (hexp : ∀ i ∈ vertexExterior G S,
      ((G.neighborFinset i ∩ G.vertexBoundary S).card : ℝ) / (G.degree i : ℝ) ≤
        (α * ρ / (2 * (1 - α))) ^ 2 * (G.degree i : ℝ) * (minBoundaryDeg G S : ℝ)) :
    ∀ k : ℕ, supportFinset (rpprFistaY G α (2 * ρ) (seedVec v) k) ⊆
      S ∪ G.vertexBoundary S := by
  have hx := boundary_confinement_exposure G hα0 hα1 hρ hdeg v S hSB hexp
  intro k
  refine supportFinset_rpprFistaY_subset G (hx k) ?_
  cases k with
  | zero =>
    rw [rpprFistaPrevX_zero, supportFinset_zero]
    exact Finset.empty_subset _
  | succ m =>
    rw [rpprFistaPrevX_succ]
    exact hx m

/-- Specialization of `boundary_confinement_exposure` to `S = rpprOptSupp G α ρ (seedVec v)`:
all spurious FISTA activations on `F_{2ρ}` remain inside `G.vertexBoundary S_A`. -/
theorem spuriousStepSet_subset_vertexBoundary_of_exposure {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hρ : 0 < ρ) (hdeg : ∀ j : V, 0 < G.degree j) (v : V)
    (hexp : ∀ i ∈ vertexExterior G (rpprOptSupp G α ρ (seedVec v)),
      ((G.neighborFinset i ∩ G.vertexBoundary (rpprOptSupp G α ρ (seedVec v))).card : ℝ) /
          (G.degree i : ℝ) ≤
        (α * ρ / (2 * (1 - α))) ^ 2 * (G.degree i : ℝ) *
          (minBoundaryDeg G (rpprOptSupp G α ρ (seedVec v)) : ℝ)) :
    ∀ k : ℕ, spuriousStepSet G α ρ (seedVec v) k ⊆
      G.vertexBoundary (rpprOptSupp G α ρ (seedVec v)) := by
  have hSB : rpprOptSupp G α (2 * ρ) (seedVec v) ⊆ rpprOptSupp G α ρ (seedVec v) := by
    intro i hi
    have hpos : 0 < rpprOpt G α (2 * ρ) (seedVec v) i :=
      lt_of_le_of_ne (rpprOpt_nonneg G hα0 hα1.le (by linarith : 0 ≤ 2 * ρ) (seedVec_nonneg v) i)
        ((mem_rpprOptSupp_iff G α (2 * ρ) (seedVec v) i).mp hi).symm
    have hanti := rpprOpt_anti G hα0 hα1.le hρ.le (by linarith : ρ ≤ 2 * ρ) (seedVec_nonneg v) i
    exact (mem_rpprOptSupp_iff G α ρ (seedVec v) i).mpr (by linarith)
  have hconf := boundary_confinement_exposure G hα0 hα1 hρ hdeg v
    (rpprOptSupp G α ρ (seedVec v)) hSB hexp
  intro k i hi
  rw [spuriousStepSet_def, Finset.mem_sdiff] at hi
  rcases Finset.mem_union.mp (hconf (k + 1) hi.1) with hS | hB
  · exact absurd hS hi.2
  · exact hB

/-- Boundary-volume work bound: under the exterior exposure assumption on `S_A = supp(x*(ρ))`,
FISTA on `F_{2ρ}` achieves `ε`-suboptimality at `N = rpprTargetIter α ε` with total
degree-weighted work governed by `G.vol (G.vertexBoundary S_A)`. -/
theorem double_reg_work_boundary {α ρ ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hρ : 0 < ρ)
    (hε0 : 0 < ε) (hεα : ε ≤ α) (hdeg : ∀ j : V, 0 < G.degree j) (v : V)
    (hexp : ∀ i ∈ vertexExterior G (rpprOptSupp G α ρ (seedVec v)),
      ((G.neighborFinset i ∩ G.vertexBoundary (rpprOptSupp G α ρ (seedVec v))).card : ℝ) /
          (G.degree i : ℝ) ≤
        (α * ρ / (2 * (1 - α))) ^ 2 * (G.degree i : ℝ) *
          (minBoundaryDeg G (rpprOptSupp G α ρ (seedVec v)) : ℝ)) :
    rpprObj G α (2 * ρ) (seedVec v)
          (rpprFistaX G α (2 * ρ) (seedVec v) (rpprTargetIter α ε)) -
        rpprObj G α (2 * ρ) (seedVec v) (rpprOpt G α (2 * ρ) (seedVec v)) ≤ ε ∧
      (rpprFistaTotalWork G α (2 * ρ) (seedVec v) (rpprTargetIter α ε) : ℝ) ≤
        72 * (Real.log (α / ε) / (ρ * Real.sqrt α) +
          Real.sqrt (G.vol (G.vertexBoundary (rpprOptSupp G α ρ (seedVec v)))) /
            (ρ * α ^ (3 / 2 : ℝ))) :=
  double_reg_work G hα0 hα1.le hρ hε0 hεα hdeg v
    (spuriousStepSet_subset_vertexBoundary_of_exposure G hα0 hα1 hρ hdeg v hexp)

end BoundaryConfinement

/-! ### 3. High-Degree Non-Activation and Degree-Pruned Work -/

section DegreeCutoff

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Gradient comparison along the regularization path: whenever `rpprOpt G α ρ s i = 0`, the
gradient of `f` at the over-regularized minimizer `rpprOpt G α (2 * ρ) s` satisfies
`|∇_i f(x*(2ρ))| ≤ α * ρ * √(d_i)`. -/
theorem abs_pagerankGrad_rpprOpt_two_mul_le {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 ≤ ρ)
    {s : EuclideanSpace ℝ V} (hs : ∀ j, 0 ≤ s j) {i : V} (hi : rpprOpt G α ρ s i = 0) :
    |pagerankGrad G α s (rpprOpt G α (2 * ρ) s) i| ≤ α * ρ * Real.sqrt (G.degree i) := by
  set xA := rpprOpt G α ρ s
  set xB := rpprOpt G α (2 * ρ) s
  have hanti : ∀ j : V, xB j ≤ xA j :=
    rpprOpt_anti G hα0 hα1 hρ (by linarith : ρ ≤ 2 * ρ) hs
  have hxB0 : xB i = 0 := by
    have hnonneg := rpprOpt_nonneg G hα0 hα1 (by linarith : 0 ≤ 2 * ρ) hs i
    linarith [hanti i]
  have hgradA := pagerankGrad_rpprOpt_of_eq_zero G hα0 hα1 hρ hs hi
  have hgradB := pagerankGrad_rpprOpt_of_eq_zero G hα0 hα1 (by linarith : 0 ≤ 2 * ρ) hs hxB0
  have hdiff : 0 ≤ pagerankGrad G α s xB i - pagerankGrad G α s xA i := by
    rw [pagerankGrad_apply, pagerankGrad_apply]
    have hsub : ((pagerankMatrix G α *ᵥ xB.ofLp) i - pagerankRhs G α s i) -
        ((pagerankMatrix G α *ᵥ xA.ofLp) i - pagerankRhs G α s i) =
        ∑ j : V, pagerankMatrix G α i j * (xB j - xA j) := by
      simp only [Matrix.mulVec, dotProduct]
      have h1 : (∑ x : V, pagerankMatrix G α i x * xB.ofLp x - pagerankRhs G α s i) -
          (∑ x : V, pagerankMatrix G α i x * xA.ofLp x - pagerankRhs G α s i) =
          ∑ x : V, (pagerankMatrix G α i x * xB.ofLp x -
            pagerankMatrix G α i x * xA.ofLp x) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [h1]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsub, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hi, hxB0, sub_zero,
      mul_zero, zero_add]
    refine Finset.sum_nonneg fun j hj ↦ ?_
    exact mul_nonneg_of_nonpos_of_nonpos
      (pagerankMatrix_offDiag_nonpos G hα1 (Finset.mem_erase.mp hj).1.symm)
      (sub_nonpos.mpr (hanti j))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Parametric high-degree non-activation: if `rpprOpt G α ρ s i = 0`, `pagerankSmooth G α s` has
`L`-Lipschitz gradient, iterates satisfy `‖y_k - x*(2ρ)‖ ≤ R`, and
`((L * R) / (α * ρ)) ^ 2 ≤ d_i`, then `i` never activates along cold-start FISTA on `F_{2ρ}`
(`x_{k,i} = y_{k,i} = 0` for all `k`). -/
theorem fista_degree_cutoff_of_dist_le {α ρ L R : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 < ρ)
    {s : EuclideanSpace ℝ V}
    (hf_smooth : TauCeti.HasLipschitzGrad L (pagerankSmooth G α s) (pagerankGrad G α s))
    (hs : ∀ j, 0 ≤ s j)
    (hR : ∀ k : ℕ, ‖rpprFistaY G α (2 * ρ) s k - rpprOpt G α (2 * ρ) s‖ ≤ R) {i : V}
    (hi : rpprOpt G α ρ s i = 0) (hdeg : ((L * R) / (α * ρ)) ^ 2 ≤ (G.degree i : ℝ)) :
    ∀ k : ℕ, rpprFistaX G α (2 * ρ) s k i = 0 ∧ rpprFistaY G α (2 * ρ) s k i = 0 := by
  have hL0 : 0 ≤ L := hf_smooth.nonneg
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  have hLR_le : L * R ≤ α * ρ * Real.sqrt (G.degree i) := by
    have hsqrt : (L * R) / (α * ρ) ≤ Real.sqrt (G.degree i) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (L * R) / (α * ρ))]
      exact Real.sqrt_le_sqrt hdeg
    exact ((div_le_iff₀ (mul_pos hα0 hρ)).mp hsqrt).trans_eq (by ring)
  have hopt_grad := abs_pagerankGrad_rpprOpt_two_mul_le G hα0 hα1 hρ.le hs hi
  suffices hboth : ∀ k : ℕ,
      rpprFistaX G α (2 * ρ) s k i = 0 ∧ rpprFistaPrevX G α (2 * ρ) s k i = 0 by
    exact fun k ↦ ⟨(hboth k).1, rpprFistaY_apply_eq_zero G (hboth k).1 (hboth k).2⟩
  intro k
  induction k with
  | zero => rw [rpprFistaX_zero, rpprFistaPrevX_zero]; exact ⟨rfl, rfl⟩
  | succ m ih =>
    have hym : rpprFistaY G α (2 * ρ) s m i = 0 :=
      rpprFistaY_apply_eq_zero G ih.1 ih.2
    have hgrad_diff_coord :
        |pagerankGrad G α s (rpprFistaY G α (2 * ρ) s m) i -
            pagerankGrad G α s (rpprOpt G α (2 * ρ) s) i| ≤
          ‖pagerankGrad G α s (rpprFistaY G α (2 * ρ) s m) -
            pagerankGrad G α s (rpprOpt G α (2 * ρ) s)‖ := by
      set d := pagerankGrad G α s (rpprFistaY G α (2 * ρ) s m) -
        pagerankGrad G α s (rpprOpt G α (2 * ρ) s)
      have hsq : (d i) ^ 2 ≤ ‖d‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (d j)) (Finset.mem_univ i)
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg d)]
      exact Real.sqrt_le_sqrt hsq
    have hlip := hf_smooth.lipschitz (rpprFistaY G α (2 * ρ) s m) (rpprOpt G α (2 * ρ) s)
    have hgrad_le : |pagerankGrad G α s (rpprFistaY G α (2 * ρ) s m) i| ≤
        2 * α * ρ * Real.sqrt (G.degree i) := by
      have htri : |pagerankGrad G α s (rpprFistaY G α (2 * ρ) s m) i| ≤
          |pagerankGrad G α s (rpprOpt G α (2 * ρ) s) i| +
            |pagerankGrad G α s (rpprFistaY G α (2 * ρ) s m) i -
              pagerankGrad G α s (rpprOpt G α (2 * ρ) s) i| := by
        have := abs_add_le (pagerankGrad G α s (rpprOpt G α (2 * ρ) s) i)
          (pagerankGrad G α s (rpprFistaY G α (2 * ρ) s m) i -
            pagerankGrad G α s (rpprOpt G α (2 * ρ) s) i)
        simpa only [add_sub_cancel] using this
      have hL_norm : L * ‖rpprFistaY G α (2 * ρ) s m - rpprOpt G α (2 * ρ) s‖ ≤ L * R :=
        mul_le_mul_of_nonneg_left (hR m) hL0
      linarith
    refine ⟨?_, ?_⟩
    · rw [rpprFistaX_succ_apply G hα0.le (by linarith : 0 ≤ 2 * ρ), hym, zero_sub]
      refine (softThreshold_eq_zero_iff (by positivity)).mpr ?_
      rw [abs_neg]
      exact hgrad_le.trans_eq (by ring)
    · rw [rpprFistaPrevX_succ, ih.1]

/-- Sharp RPPR high-degree non-activation (`L = 1`, `R = √20`): for `s = seedVec v` with
`0 < G.degree v`, any coordinate `i` with `rpprOpt G α ρ (seedVec v) i = 0` and
`20 / (α * ρ) ^ 2 ≤ d_i` satisfies `x_{k,i} = y_{k,i} = 0` for all `k`. -/
theorem fista_degree_cutoff_twenty {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 < ρ)
    {v : V} (hv : 0 < G.degree v) {i : V} (hi : rpprOpt G α ρ (seedVec v) i = 0)
    (hdeg : 20 / (α * ρ) ^ 2 ≤ (G.degree i : ℝ)) :
    ∀ k : ℕ, rpprFistaX G α (2 * ρ) (seedVec v) k i = 0 ∧
      rpprFistaY G α (2 * ρ) (seedVec v) k i = 0 := by
  refine fista_degree_cutoff_of_dist_le G hα0 hα1 hρ
    (hasLipschitzGrad_pagerankSmooth G hα0.le hα1 (seedVec v)) (seedVec_nonneg v)
    (norm_rpprFistaY_sub_le_sqrt_twenty G hα0 hα1 (by linarith : 0 ≤ 2 * ρ) hv) hi ?_
  rw [one_mul, div_pow, Real.sq_sqrt (by norm_num)]
  exact hdeg

/-- Coarse RPPR high-degree non-activation (`1600 * α⁻¹ ^ 2 * ρ⁻¹ ^ 2 ≤ d_i`): any coordinate
`i` with `rpprOpt G α ρ (seedVec v) i = 0` and `1600 * α⁻¹ ^ 2 * ρ⁻¹ ^ 2 ≤ d_i` satisfies
`x_{k,i} = y_{k,i} = 0` for all `k`. -/
theorem fista_degree_cutoff_1600 {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 < ρ)
    {v : V} (hv : 0 < G.degree v) {i : V} (hi : rpprOpt G α ρ (seedVec v) i = 0)
    (hdeg : 1600 * α⁻¹ ^ 2 * ρ⁻¹ ^ 2 ≤ (G.degree i : ℝ)) :
    ∀ k : ℕ, rpprFistaX G α (2 * ρ) (seedVec v) k i = 0 ∧
      rpprFistaY G α (2 * ρ) (seedVec v) k i = 0 := by
  refine fista_degree_cutoff_twenty G hα0 hα1 hρ hv hi ?_
  have h20 : 20 / (α * ρ) ^ 2 ≤ 1600 * α⁻¹ ^ 2 * ρ⁻¹ ^ 2 := by
    have heq1 : 20 / (α * ρ) ^ 2 = 20 * (α⁻¹ ^ 2 * ρ⁻¹ ^ 2) := by
      rw [mul_pow, div_eq_mul_inv, mul_inv, ← inv_pow, ← inv_pow]
    have heq2 : 1600 * α⁻¹ ^ 2 * ρ⁻¹ ^ 2 = 1600 * (α⁻¹ ^ 2 * ρ⁻¹ ^ 2) := by ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  exact h20.trans hdeg

omit [DecidableEq V] in
/-- Low-degree subset `{i ∈ B | d_i < 20 / (α * ρ) ^ 2}` of a confining boundary set `B`. -/
noncomputable def lowDegSubset (α ρ : ℝ) (B : Finset V) : Finset V := by
  classical exact B.filter fun i ↦ ((G.degree i : ℝ) < 20 / (α * ρ) ^ 2)

omit [DecidableEq V] in
/-- Definitional expansion of `lowDegSubset`. -/
theorem lowDegSubset_def (α ρ : ℝ) (B : Finset V) :
    lowDegSubset G α ρ B =
      (by classical exact B.filter fun i ↦ ((G.degree i : ℝ) < 20 / (α * ρ) ^ 2)) := rfl

omit [DecidableEq V] in
/-- Membership characterization for `lowDegSubset`. -/
@[simp]
theorem mem_lowDegSubset_iff (α ρ : ℝ) (B : Finset V) (i : V) :
    i ∈ lowDegSubset G α ρ B ↔ i ∈ B ∧ (G.degree i : ℝ) < 20 / (α * ρ) ^ 2 := by
  classical simp [lowDegSubset_def]

/-- Any confining set `B` for `spuriousStepSet` can be pruned to `lowDegSubset G α ρ B`. -/
theorem spuriousStepSet_subset_lowDegSubset {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 < ρ)
    {v : V} (hv : 0 < G.degree v) {B : Finset V}
    (hB : ∀ k : ℕ, spuriousStepSet G α ρ (seedVec v) k ⊆ B) :
    ∀ k : ℕ, spuriousStepSet G α ρ (seedVec v) k ⊆ lowDegSubset G α ρ B := by
  intro k i hi
  have hi_mem := (mem_spuriousStepSet_iff G α ρ (seedVec v) k i).mp hi
  rw [mem_lowDegSubset_iff]
  refine ⟨hB k hi, ?_⟩
  by_contra hge
  push Not at hge
  have hzero := (fista_degree_cutoff_twenty G hα0 hα1 hρ hv hi_mem.2 hge (k + 1)).1
  exact hi_mem.1 hzero

/-- Degree-pruned work bound: if `spuriousStepSet` is confined to `B`, then `double_reg_work`
holds with `G.vol (lowDegSubset G α ρ B)` in place of `G.vol B`. -/
theorem double_reg_work_lowDeg {α ρ ε : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ : 0 < ρ)
    (hε0 : 0 < ε) (hεα : ε ≤ α) (hdeg : ∀ j : V, 0 < G.degree j) (v : V) {B : Finset V}
    (hB : ∀ k : ℕ, spuriousStepSet G α ρ (seedVec v) k ⊆ B) :
    rpprObj G α (2 * ρ) (seedVec v)
          (rpprFistaX G α (2 * ρ) (seedVec v) (rpprTargetIter α ε)) -
        rpprObj G α (2 * ρ) (seedVec v) (rpprOpt G α (2 * ρ) (seedVec v)) ≤ ε ∧
      (rpprFistaTotalWork G α (2 * ρ) (seedVec v) (rpprTargetIter α ε) : ℝ) ≤
        72 * (Real.log (α / ε) / (ρ * Real.sqrt α) +
          Real.sqrt (G.vol (lowDegSubset G α ρ B)) / (ρ * α ^ (3 / 2 : ℝ))) :=
  double_reg_work G hα0 hα1 hρ hε0 hεα hdeg v
    (spuriousStepSet_subset_lowDegSubset G hα0 hα1 hρ (hdeg v) hB)

end DegreeCutoff

/-! ### 4. Concrete Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

private lemma minBoundaryDeg_singleton {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V} {b : V}
    (hbd : G.vertexBoundary S = {b}) : minBoundaryDeg G S = G.degree b := by
  have hne : (G.vertexBoundary S).Nonempty := by rw [hbd]; exact Finset.singleton_nonempty b
  refine le_antisymm
    (minBoundaryDeg_le_degree G (by rw [hbd]; exact Finset.mem_singleton_self b)) ?_
  rw [minBoundaryDeg_eq_inf' G hne]
  refine Finset.le_inf' _ _ fun j hj ↦ ?_
  rw [hbd, Finset.mem_singleton] at hj
  rw [hj]

private lemma degree_starGraph_fin_pos {m : ℕ} (hm : 1 ≤ m) (j : Fin (m + 1)) :
    0 < (SimpleGraph.starGraph (0 : Fin (m + 1))).degree j := by
  by_cases hj : j = 0
  · subst hj; rw [SimpleGraph.degree_starGraph_center, Fintype.card_fin]; omega
  · rw [SimpleGraph.degree_starGraph_of_ne_center hj]; exact zero_lt_one

private lemma rpprOpt_starGraph_leaf_seed {m : ℕ} (hm : 1 ≤ m) {α ρ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hcut : (1 - α) * (1 - ρ) ≤ (1 + α) * ρ * (m : ℝ)) :
    rpprOpt (SimpleGraph.starGraph (0 : Fin (m + 1))) α ρ (seedVec ⟨1, by omega⟩) =
      ((2 * α * (1 - ρ)) / (1 + α)) • seedVec ⟨1, by omega⟩ := by
  let G := SimpleGraph.starGraph (0 : Fin (m + 1))
  let v₁ : Fin (m + 1) := ⟨1, by omega⟩
  let r : ℝ := (2 * α * (1 - ρ)) / (1 + α)
  let x : EuclideanSpace ℝ (Fin (m + 1)) := r • seedVec v₁
  have hα_add : 0 < 1 + α := by linarith
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg (mul_nonneg zero_le_two hα0.le)
    (sub_nonneg.mpr hρ1)) hα_add.le
  have hdeg0 : G.degree 0 = m := by
    rw [SimpleGraph.degree_starGraph_center, Fintype.card_fin, Nat.add_sub_cancel]
  have hv₁_ne : v₁ ≠ 0 := by simp [v₁, Fin.ext_iff]
  have hdeg_v1 : G.degree v₁ = 1 := SimpleGraph.degree_starGraph_of_ne_center hv₁_ne
  have hmul_col : ∀ i : Fin (m + 1),
      (pagerankMatrix G α *ᵥ x.ofLp) i = pagerankMatrix G α i v₁ * r := by
    intro i
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single v₁]
    · simp [x]
    · intro j hj; simp [x, hj]
  have hgrad_v1 : pagerankGrad G α (seedVec v₁) x v₁ =
      -α * ρ * Real.sqrt (G.degree v₁) := by
    rw [pagerankGrad_apply, hmul_col, pagerankMatrix_apply_self_of_degree_pos G α (by omega),
      pagerankRhs_apply, seedVec_apply_self, hdeg_v1, Nat.cast_one, Real.sqrt_one, inv_one,
      mul_one, mul_one, mul_one]
    dsimp only [r]; field_simp; ring
  have hx_nonneg : ∀ i : Fin (m + 1), 0 ≤ x i := by
    intro i; change (r • seedVec v₁) i ≥ 0
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = v₁
    · subst hi; rw [seedVec_apply_self, mul_one]; exact hr0
    · rw [seedVec_apply_of_ne hi, mul_zero]
  have hx_pos : ∀ i : Fin (m + 1), 0 < x i →
      pagerankGrad G α (seedVec v₁) x i = -α * ρ * Real.sqrt (G.degree i) := by
    intro i hi
    have hiv : i = v₁ := by
      by_contra hne
      have hx0 : x i = 0 := by
        change (r • seedVec v₁) i = 0
        rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, seedVec_apply_of_ne hne, mul_zero]
      linarith
    exact hiv ▸ hgrad_v1
  have hx_zero : ∀ i : Fin (m + 1), x i = 0 →
      -α * ρ * Real.sqrt (G.degree i) ≤ pagerankGrad G α (seedVec v₁) x i ∧
        pagerankGrad G α (seedVec v₁) x i ≤ 0 := by
    intro i _
    by_cases hi1 : i = v₁
    · subst hi1; rw [hgrad_v1]
      have hnn : 0 ≤ α * ρ * Real.sqrt (G.degree v₁) := by positivity
      exact ⟨le_rfl, by linarith⟩
    · by_cases hi0 : i = 0
      · subst hi0
        have hadj : G.Adj 0 v₁ := by
          rw [SimpleGraph.starGraph_adj]; exact ⟨hv₁_ne.symm, Or.inl rfl⟩
        rw [pagerankGrad_apply, hmul_col, pagerankMatrix_apply_of_adj G α hadj, pagerankRhs_apply,
          seedVec_apply_of_ne hi1, mul_zero, mul_zero, sub_zero, hdeg0, hdeg_v1, Nat.cast_one]
        have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
        have hgrad_eq : -((1 - α) / 2) * (Real.sqrt ((m : ℝ) * 1))⁻¹ * r =
            -((1 - α) * α * (1 - ρ)) / ((1 + α) * Real.sqrt (m : ℝ)) := by
          rw [mul_one]; dsimp only [r]; field_simp
        rw [hgrad_eq]
        refine ⟨?_, ?_⟩
        · have hdiff : -((1 - α) * α * (1 - ρ)) / ((1 + α) * Real.sqrt (m : ℝ)) -
              (-α * ρ * Real.sqrt (m : ℝ)) =
              α * ((1 + α) * ρ * (m : ℝ) - (1 - α) * (1 - ρ)) /
                ((1 + α) * Real.sqrt (m : ℝ)) := by
            have hsq : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt hm0.le
            field_simp; rw [hsq]; ring
          have hnn : 0 ≤ α * ((1 + α) * ρ * (m : ℝ) - (1 - α) * (1 - ρ)) /
              ((1 + α) * Real.sqrt (m : ℝ)) :=
            div_nonneg (mul_nonneg hα0.le (by linarith)) (by positivity)
          linarith
        · rw [neg_div, neg_nonpos]
          exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hα1) hα0.le)
            (sub_nonneg.mpr hρ1)) (by positivity)
      · have hnadj : ¬ G.Adj i v₁ := by
          rw [SimpleGraph.starGraph_adj]
          rintro ⟨_, h0 | h0⟩
          · exact hi0 h0
          · exact hv₁_ne h0
        rw [pagerankGrad_apply, hmul_col, pagerankMatrix_apply_of_ne_not_adj G α hi1 hnadj,
          zero_mul, pagerankRhs_apply, seedVec_apply_of_ne hi1, mul_zero, mul_zero, sub_zero]
        have hnn : 0 ≤ α * ρ * Real.sqrt (G.degree i) := by positivity
        exact ⟨by linarith, le_rfl⟩
  exact (eq_rpprOpt_of_kkt G hα0 hα1 hρ0 hx_nonneg hx_pos hx_zero).symm

private lemma rpprOptSupp_smul_seedVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α ρ r : ℝ} (hr : r ≠ 0) (v : V)
    (hopt : rpprOpt G α ρ (seedVec v) = r • seedVec v) :
    rpprOptSupp G α ρ (seedVec v) = {v} := by
  ext j
  rw [mem_rpprOptSupp_iff, hopt, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mem_singleton]
  by_cases hj : j = v
  · subst hj; simp [hr]
  · simp [hj]

/-- Concrete non-vacuity witness on `SimpleGraph.pathGraph 4` (`v = 0`, `α = 4 / 5`, `ρ = 2 / 5`,
`ε = 1 / 5`) where `S_A = {0}`, `S_B = {0}`, `G.vertexBoundary S_A = {1}`,
`vertexExterior G S_A = {2, 3}`, all vertices have positive degree, the exterior exposure
condition holds, and both `boundary_confinement_exposure` and `double_reg_work_boundary`
apply non-vacuously. -/
theorem pathGraph4_confinement_witness :
    let G := SimpleGraph.pathGraph 4
    let α : ℝ := 4 / 5
    let ρ : ℝ := 2 / 5
    let ε : ℝ := 1 / 5
    let v : Fin 4 := 0
    let S_A := rpprOptSupp G α ρ (seedVec v)
    let S_B := rpprOptSupp G α (2 * ρ) (seedVec v)
    0 < α ∧ α < 1 ∧ 0 < ρ ∧ 0 < ε ∧ ε ≤ α ∧ (∀ j : Fin 4, 0 < G.degree j) ∧
      S_A = {0} ∧ S_B = {0} ∧ G.vertexBoundary S_A = {1} ∧ vertexExterior G S_A = {2, 3} ∧
      G.Adj (2 : Fin 4) (1 : Fin 4) ∧
      (∀ i ∈ vertexExterior G S_A,
        ((G.neighborFinset i ∩ G.vertexBoundary S_A).card : ℝ) / (G.degree i : ℝ) ≤
          (α * ρ / (2 * (1 - α))) ^ 2 * (G.degree i : ℝ) * (minBoundaryDeg G S_A : ℝ)) ∧
      (∀ k : ℕ, supportFinset (rpprFistaX G α (2 * ρ) (seedVec v) k) ⊆
        S_A ∪ G.vertexBoundary S_A) ∧
      (rpprObj G α (2 * ρ) (seedVec v)
            (rpprFistaX G α (2 * ρ) (seedVec v) (rpprTargetIter α ε)) -
          rpprObj G α (2 * ρ) (seedVec v) (rpprOpt G α (2 * ρ) (seedVec v)) ≤ ε ∧
        (rpprFistaTotalWork G α (2 * ρ) (seedVec v) (rpprTargetIter α ε) : ℝ) ≤
          72 * (Real.log (α / ε) / (ρ * Real.sqrt α) +
            Real.sqrt (G.vol (G.vertexBoundary S_A)) / (ρ * α ^ (3 / 2 : ℝ)))) := by
  let G := SimpleGraph.pathGraph 4
  let α : ℝ := 4 / 5
  let ρ : ℝ := 2 / 5
  let ε : ℝ := 1 / 5
  let v : Fin 4 := 0
  have hα0 : 0 < α := by dsimp [α]; norm_num
  have hα1 : α < 1 := by dsimp [α]; norm_num
  have hρ0 : 0 < ρ := by dsimp [ρ]; norm_num
  have hε0 : 0 < ε := by dsimp [ε]; norm_num
  have hεα : ε ≤ α := by dsimp [ε, α]; norm_num
  have hdeg : ∀ j : Fin 4, 0 < G.degree j := degree_pathGraph_pos (m := 3) (by omega)
  have hρ_mem : ρ ∈ Set.Ico (pathBreakpoint α) 1 := by
    rw [pathBreakpoint_def]; dsimp [α, ρ]; norm_num
  have h2ρ_mem : 2 * ρ ∈ Set.Ico (pathBreakpoint α) 1 := by
    rw [pathBreakpoint_def]; dsimp [α, ρ]; norm_num
  have hSA : rpprOptSupp G α ρ (seedVec v) = {0} :=
    rpprOptSupp_pathGraph (m := 3) (by omega) hα0 hα1.le hρ_mem
  have hSB : rpprOptSupp G α (2 * ρ) (seedVec v) = {0} :=
    rpprOptSupp_pathGraph (m := 3) (by omega) hα0 hα1.le h2ρ_mem
  have hbd : G.vertexBoundary (rpprOptSupp G α ρ (seedVec v)) = {1} := by
    rw [hSA]; ext j; rw [PaperLib.SimpleGraph.mem_vertexBoundary_iff]
    simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨hj0, u, rfl, hadj⟩; rw [SimpleGraph.pathGraph_adj] at hadj; fin_cases j <;> simp_all
    · rintro rfl; refine ⟨by decide, 0, rfl, ?_⟩; rw [SimpleGraph.pathGraph_adj]; decide
  have hext : vertexExterior G (rpprOptSupp G α ρ (seedVec v)) = {2, 3} := by
    rw [vertexExterior_def, hbd, hSA]; ext i
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_insert, true_and, not_or]
    fin_cases i <;> decide
  have hadj21 : G.Adj (2 : Fin 4) (1 : Fin 4) := by rw [SimpleGraph.pathGraph_adj]; decide
  have hmin : minBoundaryDeg G (rpprOptSupp G α ρ (seedVec v)) = 2 :=
    (minBoundaryDeg_singleton G hbd).trans (degree_pathGraph_one (m := 3) (by omega))
  have hexp : ∀ i ∈ vertexExterior G (rpprOptSupp G α ρ (seedVec v)),
      ((G.neighborFinset i ∩ G.vertexBoundary (rpprOptSupp G α ρ (seedVec v))).card : ℝ) /
          (G.degree i : ℝ) ≤
        (α * ρ / (2 * (1 - α))) ^ 2 * (G.degree i : ℝ) *
          (minBoundaryDeg G (rpprOptSupp G α ρ (seedVec v)) : ℝ) := by
    intro i hi; rw [hext] at hi; rw [hbd, hmin]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · have hcard : (G.neighborFinset (2 : Fin 4) ∩ ({1} : Finset (Fin 4))).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
      have hdeg2 : G.degree (2 : Fin 4) = 2 := by
        have hnbr : G.neighborFinset (2 : Fin 4) = {1, 3} := by
          ext j; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj]
          fin_cases j <;> decide
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr]; decide
      rw [hdeg2]
      have hcardR : ((G.neighborFinset (2 : Fin 4) ∩ {1}).card : ℝ) ≤ 2 := by exact_mod_cast hcard
      dsimp [α, ρ]; nlinarith
    · have hdisj : G.neighborFinset (3 : Fin 4) ∩ {1} = ∅ := by
        ext j; rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj,
          Finset.mem_singleton]
        fin_cases j <;> simp
      rw [hdisj, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
  exact ⟨hα0, hα1, hρ0, hε0, hεα, hdeg, hSA, hSB, hbd, hext, hadj21, hexp,
    boundary_confinement_exposure G hα0 hα1 hρ0 hdeg v (rpprOptSupp G α ρ (seedVec v))
      (by rw [hSA, hSB]) hexp,
    double_reg_work_boundary G hα0 hα1 hρ0 hε0 hεα hdeg v hexp⟩

/-- Concrete non-vacuity witness on `SimpleGraph.starGraph (0 : Fin 81)` (`α = 1`, `ρ = 1 / 2`,
seed at leaf `v = 1`, inactive hub `i = 0`) where every vertex has positive degree, the seed
vertex is active (`rpprOpt G α ρ (seedVec v) v = 1 / 2`), the hub is inactive with degree
`80 = 20 / (α * ρ) ^ 2`, and `fista_degree_cutoff_twenty` ensures the hub never activates. -/
theorem starGraph_hub_degree_cutoff_witness :
    let G := SimpleGraph.starGraph (0 : Fin 81)
    let α : ℝ := 1
    let ρ : ℝ := 1 / 2
    let v : Fin 81 := 1
    let i : Fin 81 := 0
    0 < α ∧ α ≤ 1 ∧ 0 < ρ ∧ (∀ j : Fin 81, 0 < G.degree j) ∧
      rpprOpt G α ρ (seedVec v) v = 1 / 2 ∧
      rpprOpt G α ρ (seedVec v) i = 0 ∧
      20 / (α * ρ) ^ 2 ≤ (G.degree i : ℝ) ∧
      ∀ k : ℕ, rpprFistaX G α (2 * ρ) (seedVec v) k i = 0 ∧
        rpprFistaY G α (2 * ρ) (seedVec v) k i = 0 := by
  let G := SimpleGraph.starGraph (0 : Fin 81)
  let α : ℝ := 1
  let ρ : ℝ := 1 / 2
  let v : Fin 81 := 1
  let i : Fin 81 := 0
  have hα0 : 0 < α := by dsimp [α]; norm_num
  have hα1 : α ≤ 1 := by dsimp [α]; norm_num
  have hρ0 : 0 < ρ := by dsimp [ρ]; norm_num
  have hdeg : ∀ j : Fin 81, 0 < G.degree j := degree_starGraph_fin_pos (by omega)
  have hopt : rpprOpt G α ρ (seedVec v) = (1 / 2 : ℝ) • seedVec v := by
    have h := rpprOpt_starGraph_leaf_seed (m := 80) (by omega) hα0 hα1 hρ0.le
      (by dsimp [ρ]; norm_num) (by dsimp [α, ρ]; norm_num)
    rwa [show (2 * α * (1 - ρ)) / (1 + α) = 1 / 2 by dsimp [α, ρ]; norm_num] at h
  have hopt_v : rpprOpt G α ρ (seedVec v) v = 1 / 2 := by
    rw [hopt, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, seedVec_apply_self, mul_one]
  have hopt_i : rpprOpt G α ρ (seedVec v) i = 0 := by
    rw [hopt, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      seedVec_apply_of_ne (by decide : i ≠ v), mul_zero]
  have hdeg_i : G.degree i = 80 := by
    rw [SimpleGraph.degree_starGraph_center, Fintype.card_fin]
  have hcut : 20 / (α * ρ) ^ 2 ≤ (G.degree i : ℝ) := by
    rw [hdeg_i]; dsimp [α, ρ]; norm_num
  exact ⟨hα0, hα1, hρ0, hdeg, hopt_v, hopt_i, hcut,
    fista_degree_cutoff_twenty G hα0 hα1 hρ0 (hdeg v) hopt_i hcut⟩

/-- Joint intended-domain non-vacuity witness on a single finite graph
(`SimpleGraph.starGraph (0 : Fin 201)` with `α = 4 / 5`, `ρ = 2 / 5`, `ε = 1 / 5`, seed `v = 1`,
and boundary hub `i₀ = 0`): `0 < α < 1`, `0 < ρ`, `0 < ε ≤ α`, all vertices have positive degree,
`S_A`, `S_B`, `G.vertexBoundary S_A`, and `vertexExterior G S_A` are all nonempty with an edge
between `vertexExterior G S_A` and `G.vertexBoundary S_A`, the exterior exposure condition holds,
and `boundary_confinement_exposure`, `double_reg_work_boundary`, and
`fista_degree_cutoff_twenty` hold simultaneously. -/
theorem exists_nondegenerate_rppr_confinement_witness :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj) (α ρ ε : ℝ) (v i₀ : V),
      0 < α ∧ α < 1 ∧ 0 < ρ ∧ 0 < ε ∧ ε ≤ α ∧ (∀ j : V, 0 < G.degree j) ∧
      (rpprOptSupp G α ρ (seedVec v)).Nonempty ∧
      (rpprOptSupp G α (2 * ρ) (seedVec v)).Nonempty ∧
      (G.vertexBoundary (rpprOptSupp G α ρ (seedVec v))).Nonempty ∧
      (vertexExterior G (rpprOptSupp G α ρ (seedVec v))).Nonempty ∧
      (∃ x ∈ vertexExterior G (rpprOptSupp G α ρ (seedVec v)),
        ∃ b ∈ G.vertexBoundary (rpprOptSupp G α ρ (seedVec v)), G.Adj x b) ∧
      (∀ i ∈ vertexExterior G (rpprOptSupp G α ρ (seedVec v)),
        ((G.neighborFinset i ∩ G.vertexBoundary (rpprOptSupp G α ρ (seedVec v))).card : ℝ) /
            (G.degree i : ℝ) ≤
          (α * ρ / (2 * (1 - α))) ^ 2 * (G.degree i : ℝ) *
            (minBoundaryDeg G (rpprOptSupp G α ρ (seedVec v)) : ℝ)) ∧
      (∀ k : ℕ, supportFinset (rpprFistaX G α (2 * ρ) (seedVec v) k) ⊆
        rpprOptSupp G α ρ (seedVec v) ∪ G.vertexBoundary (rpprOptSupp G α ρ (seedVec v))) ∧
      (rpprObj G α (2 * ρ) (seedVec v)
            (rpprFistaX G α (2 * ρ) (seedVec v) (rpprTargetIter α ε)) -
          rpprObj G α (2 * ρ) (seedVec v) (rpprOpt G α (2 * ρ) (seedVec v)) ≤ ε ∧
        (rpprFistaTotalWork G α (2 * ρ) (seedVec v) (rpprTargetIter α ε) : ℝ) ≤
          72 * (Real.log (α / ε) / (ρ * Real.sqrt α) +
            Real.sqrt (G.vol (G.vertexBoundary (rpprOptSupp G α ρ (seedVec v)))) /
              (ρ * α ^ (3 / 2 : ℝ)))) ∧
      (rpprOpt G α ρ (seedVec v) i₀ = 0 ∧
        20 / (α * ρ) ^ 2 ≤ (G.degree i₀ : ℝ) ∧
        ∀ k : ℕ, rpprFistaX G α (2 * ρ) (seedVec v) k i₀ = 0 ∧
          rpprFistaY G α (2 * ρ) (seedVec v) k i₀ = 0) := by
  let G := SimpleGraph.starGraph (0 : Fin 201)
  let α : ℝ := 4 / 5
  let ρ : ℝ := 2 / 5
  let ε : ℝ := 1 / 5
  let v : Fin 201 := 1
  let i₀ : Fin 201 := 0
  have hα0 : 0 < α := by dsimp [α]; norm_num
  have hα1 : α < 1 := by dsimp [α]; norm_num
  have hρ0 : 0 < ρ := by dsimp [ρ]; norm_num
  have hε0 : 0 < ε := by dsimp [ε]; norm_num
  have hεα : ε ≤ α := by dsimp [ε, α]; norm_num
  have hdeg : ∀ j : Fin 201, 0 < G.degree j := degree_starGraph_fin_pos (by omega)
  have hoptA : rpprOpt G α ρ (seedVec v) = (8 / 15 : ℝ) • seedVec v := by
    have h := rpprOpt_starGraph_leaf_seed (m := 200) (by omega) hα0 hα1.le hρ0.le
      (by dsimp [ρ]; norm_num) (by dsimp [α, ρ]; norm_num)
    rwa [show (2 * α * (1 - ρ)) / (1 + α) = 8 / 15 by dsimp [α, ρ]; norm_num] at h
  have hoptB : rpprOpt G α (2 * ρ) (seedVec v) = (8 / 45 : ℝ) • seedVec v := by
    have h := rpprOpt_starGraph_leaf_seed (m := 200) (by omega) (ρ := 2 * ρ) hα0 hα1.le
      (by dsimp [ρ]; norm_num) (by dsimp [ρ]; norm_num) (by dsimp [α, ρ]; norm_num)
    rwa [show (2 * α * (1 - 2 * ρ)) / (1 + α) = 8 / 45 by dsimp [α, ρ]; norm_num] at h
  have hSA : rpprOptSupp G α ρ (seedVec v) = {v} :=
    rpprOptSupp_smul_seedVec G (by norm_num) v hoptA
  have hSB : rpprOptSupp G α (2 * ρ) (seedVec v) = {v} :=
    rpprOptSupp_smul_seedVec G (by norm_num) v hoptB
  have hbd : G.vertexBoundary (rpprOptSupp G α ρ (seedVec v)) = {i₀} := by
    rw [hSA]; ext j; rw [PaperLib.SimpleGraph.mem_vertexBoundary_iff]
    simp only [Finset.mem_singleton]
    constructor
    · rintro ⟨hjv, u, rfl, hadj⟩
      rw [SimpleGraph.starGraph_adj] at hadj
      rcases hadj.2 with h0 | h0
      · exact absurd h0 (by decide : v ≠ i₀)
      · exact h0
    · rintro rfl
      refine ⟨by decide, v, rfl, ?_⟩
      rw [SimpleGraph.starGraph_adj]; exact ⟨by decide, Or.inr rfl⟩
  have h2_ext : (2 : Fin 201) ∈ vertexExterior G (rpprOptSupp G α ρ (seedVec v)) := by
    rw [mem_vertexExterior_iff, hbd, hSA, Finset.mem_singleton, Finset.mem_singleton]
    exact ⟨by decide, by decide⟩
  have hadj20 : G.Adj (2 : Fin 201) i₀ := by
    rw [SimpleGraph.starGraph_adj]; exact ⟨by decide, Or.inr rfl⟩
  have hdeg_i0 : G.degree i₀ = 200 := by
    rw [SimpleGraph.degree_starGraph_center, Fintype.card_fin]
  have hmin : minBoundaryDeg G (rpprOptSupp G α ρ (seedVec v)) = 200 :=
    (minBoundaryDeg_singleton G hbd).trans hdeg_i0
  have hexp : ∀ i ∈ vertexExterior G (rpprOptSupp G α ρ (seedVec v)),
      ((G.neighborFinset i ∩ G.vertexBoundary (rpprOptSupp G α ρ (seedVec v))).card : ℝ) /
          (G.degree i : ℝ) ≤
        (α * ρ / (2 * (1 - α))) ^ 2 * (G.degree i : ℝ) *
          (minBoundaryDeg G (rpprOptSupp G α ρ (seedVec v)) : ℝ) := by
    intro i hi
    have hi_ne : i ≠ i₀ := by
      intro heq; rw [mem_vertexExterior_iff, hbd, heq] at hi
      exact hi.2 (Finset.mem_singleton_self i₀)
    have hdeg_i : G.degree i = 1 := SimpleGraph.degree_starGraph_of_ne_center hi_ne
    have hcard : ((G.neighborFinset i ∩ G.vertexBoundary
        (rpprOptSupp G α ρ (seedVec v))).card : ℝ) ≤ 1 := by
      rw [hbd]; exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
    rw [hdeg_i, Nat.cast_one, div_one, hmin]
    refine hcard.trans ?_; dsimp [α, ρ]; norm_num
  have hopt_i0 : rpprOpt G α ρ (seedVec v) i₀ = 0 := by
    rw [hoptA, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      seedVec_apply_of_ne (by decide : i₀ ≠ v), mul_zero]
  have hcut : 20 / (α * ρ) ^ 2 ≤ (G.degree i₀ : ℝ) := by
    rw [hdeg_i0]; dsimp [α, ρ]; norm_num
  refine ⟨Fin 201, inferInstance, inferInstance, G, inferInstance, α, ρ, ε, v, i₀,
    hα0, hα1, hρ0, hε0, hεα, hdeg, ?_, ?_, ?_, ⟨2, h2_ext⟩, ⟨2, h2_ext, i₀, ?_, hadj20⟩, hexp,
    boundary_confinement_exposure G hα0 hα1 hρ0 hdeg v (rpprOptSupp G α ρ (seedVec v))
      (by rw [hSA, hSB]) hexp,
    double_reg_work_boundary G hα0 hα1 hρ0 hε0 hεα hdeg v hexp,
    hopt_i0, hcut, fista_degree_cutoff_twenty G hα0 hα1.le hρ0 (hdeg v) hopt_i0 hcut⟩
  · rw [hSA]; exact Finset.singleton_nonempty v
  · rw [hSB]; exact Finset.singleton_nonempty v
  · rw [hbd]; exact Finset.singleton_nonempty i₀
  · rw [hbd]; exact Finset.mem_singleton_self i₀

/-- Concrete non-vacuity witness for the two-tier inactive split (`two_tier_split`) on
`SimpleGraph.starGraph (0 : Fin 3)` (`α = 1 / 3`, `ρ = 1 / 10`, seed at hub `v = 0`):
`starBreakpoint (1 / 3) 2 = 1 / 6`, so `2 * ρ = 1 / 5 ∈ [1 / 6, 1 / 2)` keeps
`S_B = rpprOptSupp G α (2 * ρ) (seedVec v) = {0}`, while leaf `1` has `(B)`-margin
`1 / 60 < 1 / 30 = ρ * α`, placing `1 ∈ inactiveSmallB G α ρ (seedVec v)` and forcing
strict support expansion `S_B ⊂ S_A`. -/
theorem exists_nonempty_inactiveSmallB_witness :
    let G := SimpleGraph.starGraph (0 : Fin 3)
    let α : ℝ := 1 / 3
    let ρ : ℝ := 1 / 10
    let v : Fin 3 := 0
    0 < α ∧ α < 1 ∧ 0 < ρ ∧ (∀ j : Fin 3, 0 < G.degree j) ∧
      rpprOptSupp G α (2 * ρ) (seedVec v) = {0} ∧
      (1 : Fin 3) ∈ inactiveSmallB G α ρ (seedVec v) ∧
      (inactiveSmallB G α ρ (seedVec v)).Nonempty ∧
      inactiveSmallB G α ρ (seedVec v) ⊆ rpprOptSupp G α ρ (seedVec v) ∧
      rpprOptSupp G α (2 * ρ) (seedVec v) ⊂ rpprOptSupp G α ρ (seedVec v) := by
  let G := SimpleGraph.starGraph (0 : Fin 3)
  let α : ℝ := 1 / 3
  let ρ : ℝ := 1 / 10
  let v : Fin 3 := 0
  have hα0 : 0 < α := by dsimp [α]; norm_num
  have hα1 : α < 1 := by dsimp [α]; norm_num
  have hρ0 : 0 < ρ := by dsimp [ρ]; norm_num
  have hdeg : ∀ j : Fin 3, 0 < G.degree j := degree_starGraph_fin_pos (by omega)
  have h2ρ_mem : 2 * ρ ∈ Set.Ico (starBreakpoint α 2) (1 / (2 : ℝ)) := by
    rw [starBreakpoint_def]; dsimp [α, ρ]; norm_num
  have hSB : rpprOptSupp G α (2 * ρ) (seedVec v) = {0} :=
    rpprOptSupp_starGraph_fin (m := 2) (by omega) hα0 hα1.le h2ρ_mem
  have hxB1 : rpprOpt G α (2 * ρ) (seedVec v) 1 = 0 := by
    have hnot : (1 : Fin 3) ∉ rpprOptSupp G α (2 * ρ) (seedVec v) := by
      rw [hSB]; decide
    exact not_not.mp ((mem_rpprOptSupp_iff G α (2 * ρ) (seedVec v) 1).not.mp hnot)
  have hmarg1 : marginB G α ρ (seedVec v) 1 < ρ * α := by
    rw [marginB_def, kktSlack_starGraph_fin_leaf (m := 2) (by omega) hα0 hα1.le h2ρ_mem
      (by decide : (1 : Fin 3) ≠ 0), starBreakpoint_def]
    dsimp [α, ρ]; norm_num
  have h1_small : (1 : Fin 3) ∈ inactiveSmallB G α ρ (seedVec v) :=
    (mem_inactiveSmallB_iff G α ρ (seedVec v) 1).mpr ⟨hxB1, hmarg1⟩
  have hsplit : inactiveSmallB G α ρ (seedVec v) ⊆ rpprOptSupp G α ρ (seedVec v) :=
    two_tier_split G hα0 hα1.le hρ0.le (seedVec_nonneg v) hdeg
  have hsub : rpprOptSupp G α (2 * ρ) (seedVec v) ⊆ rpprOptSupp G α ρ (seedVec v) := by
    intro i hi
    have hpos : 0 < rpprOpt G α (2 * ρ) (seedVec v) i :=
      lt_of_le_of_ne (rpprOpt_nonneg G hα0 hα1.le (by linarith : 0 ≤ 2 * ρ) (seedVec_nonneg v) i)
        ((mem_rpprOptSupp_iff G α (2 * ρ) (seedVec v) i).mp hi).symm
    have hanti := rpprOpt_anti G hα0 hα1.le hρ0.le (by linarith : ρ ≤ 2 * ρ) (seedVec_nonneg v) i
    exact (mem_rpprOptSupp_iff G α ρ (seedVec v) i).mpr (by linarith)
  have hssub : rpprOptSupp G α (2 * ρ) (seedVec v) ⊂ rpprOptSupp G α ρ (seedVec v) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
    have h1_in : (1 : Fin 3) ∈ rpprOptSupp G α (2 * ρ) (seedVec v) := heq ▸ hsplit h1_small
    rw [hSB] at h1_in
    exact absurd h1_in (by decide)
  exact ⟨hα0, hα1, hρ0, hdeg, hSB, h1_small, ⟨1, h1_small⟩, hsplit, hssub⟩

end Witnesses

end Papers.arxiv_2602_21138
