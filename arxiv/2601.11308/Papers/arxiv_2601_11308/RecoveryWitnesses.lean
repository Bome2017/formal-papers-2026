module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferhat Sindy, Annalisa Buffa, Marco
   Picasso, "A Recovery-Based Error Indicator for Finite Difference Methods", arXiv:2601.11308,
   https://arxiv.org/abs/2601.11308, DOI: https://doi.org/10.1007/s10915-026-03514-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_11308.SubdomainRecovery

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Concrete Poisson, Broken-Subdomain, and Wave PPR Recovery Witnesses

Establishes non-vacuity and discontinuity-capturing witnesses binding the paper's concrete
recovery operators (`poissonPPR`, `poissonEx3BrokenPPR`, `wavePPR`, and `wavePPRFun`) to the
Poisson and Wave indicators and exact benchmark PDE solutions from `arXiv:2601.11308`:

1. `exists_poisson_cartesianPPR_witness`: oscillatory Dirichlet Poisson solution `poissonEx1Sol`
   (`N = 5, r = 1, K = 6`), proving `u_h ≠ 0`, `G_h ≠ 0`, exact cellwise sum-of-squares,
   two-sided error sandwich, and `O(h^{r+1})` consistency.
2. `exists_poissonEx3_brokenPPR_witness`: checkerboard Poisson problem (`§4.1 Numerical example 3`),
   proving exact gradient recovery inside every constant-`a` quadrant and a genuine discontinuous
   flux jump across `x₁ = 1/2`.
3. `exists_wave_cartesianPPR_witness`: 2D standing-wave solution `waveStandingSol`
   (`T = 1, N_x = N_t = 3, r = 1, K_x = K_t = 4`), binding `wavePPR` and `wavePPRFun` into both
   `waveGlobalIndicator` and `waveRMSGlobalIndicator` with `u_h ≠ 0` and `G_h ≠ 0`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal BigOperators ContDiff Gradient RealInnerProductSpace Topology

namespace Papers.arxiv_2601_11308

/-! ### 1. Concrete Witnesses Binding `poissonPPR`, `poissonEx3BrokenPPR`, and `wavePPR` -/

section Witnesses

private lemma eq_on_closure_of_ae_zero_continuous {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    {a b : Fin d → ℝ} (f : EuclideanSpace ℝ (Fin d) → F) (hf : Continuous f)
    (hae : f =ᵐ[volume.restrict (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))] 0)
    {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ closure (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d)))) : f z = 0 := by
  have hsub : (FiniteElement.openBox a b : Set (EuclideanSpace ℝ (Fin d))) ⊆ f ⁻¹' {0} :=
    fun x hx ↦ by
      by_contra hne
      have hpos := ((FiniteElement.openBox a b).isOpen.inter
        (isOpen_ne.preimage hf)).measure_pos volume ⟨x, hx, hne⟩
      have h0 := ae_iff.mp hae
      rw [Measure.restrict_apply' (FiniteElement.openBox a b).isOpen.measurableSet,
        inter_comm] at h0
      exact hpos.ne' h0
  exact closure_minimal hsub (isClosed_singleton.preimage hf) hz

/-- Concrete Poisson PPR witness on `poissonEx1Sol` (`N = 5, r = 1, K = 6`): binds `poissonPPR`,
`poissonFDInterp`, `poissonGlobalIndicator`, and `poissonLocalIndicator` with `u_h ≠ 0`, `G_h ≠ 0`,
exact cellwise sum-of-squares, and two-sided error sandwich. -/
theorem exists_poisson_cartesianPPR_witness :
    let N : ℕ := 5
    let r : ℕ := 1
    let K : ℕ := 6
    let hK : 2 ≤ K := by decide
    let hr : 1 ≤ r := le_rfl
    let u_fd : ℕ → ℕ → ℝ := fun i j ↦ poissonEx1Sol (poissonGridPoint N i j)
    let u_h := poissonFDInterp K r (by omega) hr u_fd
    let G_h := poissonPPR K r hK hr u_fd
    let u_ref := FiniteElement.lowerOrderN unitSquare (by omega : 1 ≤ 3) (poissonEx1Wkp 3)
    IsPoissonSolution poissonEx1Sol poissonEx1Source 0 ∧
      u_h ≠ 0 ∧ G_h ≠ 0 ∧
      poissonGlobalIndicator G_h u_h =
        √(∑ i : Fin K, ∑ j : Fin K, poissonLocalIndicator K i j G_h u_h ^ 2) ∧
      -FiniteElement.recoveredGradientErrorNorm unitSquare u_ref G_h +
          poissonGlobalIndicator G_h u_h ≤
        FiniteElement.gradientErrorNorm unitSquare u_ref u_h ∧
      FiniteElement.gradientErrorNorm unitSquare u_ref u_h ≤
        FiniteElement.recoveredGradientErrorNorm unitSquare u_ref G_h +
          poissonGlobalIndicator G_h u_h ∧
      (∃ C > 0, FiniteElement.recoveredGradientErrorNorm unitSquare u_ref G_h ≤
        C * (poissonMeshSize N r) ^ (r + 1) *
          FiniteElement.sobolevSeminorm unitSquare 3 3 le_rfl (poissonEx1Wkp 3)) := by
  intro N r K hK hr u_fd u_h G_h u_ref
  obtain ⟨C, hC, hcons⟩ := poisson_cartesianPPR_h_consistency (r := 1) hr (poissonEx1Wkp 3)
    poissonEx1Sol contDiff_poissonEx1Sol.continuous.continuousOn (value_poissonEx1Wkp_ae 3)
  have hcons' := hcons hK (by decide : N + 1 = r * K)
  have hu_ne : u_h ≠ 0 := by
    obtain ⟨_, hu_ne, _⟩ := exists_poissonEx1_convergence_witness
    exact hu_ne
  have hg_ne : G_h ≠ 0 := fun h0 ↦ by
    let u_fn := FiniteElement.tensorLagrangeFun (0 : Fin 2 → ℝ) 1 (fun _ ↦ K) r
      (fun ν ↦ u_fd (ν 0).1 (ν 1).1)
    have hae : FiniteElement.cartesianPPR 0 1 (fun _ ↦ K) r unitSquare_side_lt (fun _ ↦ hK) hr
        u_fn =ᵐ[volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
      have hcoe := FiniteElement.coeFn_cartesianPPRToLpLM_ae (a := (0 : Fin 2 → ℝ)) (b := 1)
        (M := fun _ ↦ K) unitSquare_side_lt (fun _ ↦ hK) hr (fun ν ↦ u_fd (ν 0).1 (ν 1).1)
      have hGh_zero : poissonPPR K r hK hr u_fd = 0 := h0
      rw [← poissonPPR_def K r hK hr u_fd, hGh_zero] at hcoe
      exact hcoe.symm.trans (Lp.coeFn_zero (EuclideanSpace ℝ (Fin 2)) 2
        (volume.restrict (unitSquare : Set (EuclideanSpace ℝ (Fin 2)))))
    have hcont := FiniteElement.continuous_cartesianPPR (a := (0 : Fin 2 → ℝ)) (b := 1)
      (M := fun _ ↦ K) unitSquare_side_lt (fun _ ↦ hK) hr u_fn
    let v1 : FiniteElement.CartesianVertexIdx (fun _ : Fin 2 ↦ K) :=
      fun _ ↦ ⟨1, by dsimp [K]; omega⟩
    let ν1 : FiniteElement.CartesianNodeIdx (fun _ : Fin 2 ↦ K) r :=
      fun _ ↦ ⟨1, by dsimp [r, K]; omega⟩
    have hv1 : ∀ k : Fin 2, (ν1 k).1 = r * (v1 k).1 := fun k ↦ by simp [r, v1, ν1]
    have hz1_zero := eq_on_closure_of_ae_zero_continuous _ hcont hae
      (FiniteElement.cartesianNode_mem_closure_openBox unitSquare_side_lt (fun _ ↦ K) r ν1)
    have hvertex1 := paperPPR_at_vertex_node (a := (0 : Fin 2 → ℝ)) (b := 1) (M := fun _ ↦ K)
      (r := r) unitSquare_side_lt (fun _ ↦ hK) hr u_fn hv1
    rw [hz1_zero] at hvertex1
    let p_v1 := (paperVertexPatchPoly 0 1 (fun _ ↦ K) r unitSquare_side_lt (fun _ ↦ hK) hr
      u_fn v1).1
    let φ : ℝ → ℝ := fun t ↦ 27 * √3 * t ^ 2 - (15 * √3 / 2) * t
    let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ φ (x 0) * φ (x 1)
    have hq_mem : q ∈ FiniteElement.coordPolySubmodule (fun _ : Fin 2 ↦ r + 1) := by
      have hq_eq : q =
          (27 * √3 * (27 * √3)) • FiniteElement.monomialFun ![2, 2] -
          (27 * √3 * (15 * √3 / 2)) • FiniteElement.monomialFun ![2, 1] -
          ((15 * √3 / 2) * (27 * √3)) • FiniteElement.monomialFun ![1, 2] +
          ((15 * √3 / 2) * (15 * √3 / 2)) • FiniteElement.monomialFun ![1, 1] := by
        ext x; simp [q, φ, FiniteElement.monomialFun_def, Fin.prod_univ_two]; ring
      rw [hq_eq]
      refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_) ?_
      all_goals exact Submodule.smul_mem _ _ (FiniteElement.monomialFun_mem_coordPolySubmodule
        fun k ↦ by fin_cases k <;> dsimp [r] <;> norm_num)
    have hpatch_eq : ∀ s : FiniteElement.CartesianPatchNodeIdx 2 r,
        u_fn (FiniteElement.cartesianPatchNode 0 1 (fun _ ↦ K) r (fun _ ↦ hK) v1 s) =
          q (FiniteElement.cartesianPatchNode 0 1 (fun _ ↦ K) r (fun _ ↦ hK) v1 s) := by
      intro s
      have hM1 : ∀ k : Fin 2, 1 ≤ (fun _ : Fin 2 ↦ K) k := fun _ ↦ by dsimp [K]; omega
      dsimp only [u_fn]
      rw [FiniteElement.cartesianPatchNode_def,
        FiniteElement.tensorLagrangeFun_cartesianNode unitSquare_side_lt hM1 hr]
      have hnode_val : ∀ k : Fin 2,
          (FiniteElement.cartesianPatchNode 0 1 (fun _ ↦ K) r (fun _ ↦ hK) v1 s) k =
            ((s k).1 : ℝ) / 6 := fun k ↦ by
        rw [FiniteElement.cartesianPatchNode_apply, FiniteElement.uniformNode1D_apply,
          FiniteElement.val_cartesianPatchNodeIdx_apply]
        have hstart : FiniteElement.patchCellStart1D K (v1 k).1 = 0 := by
          simp [FiniteElement.patchCellStart1D_def, v1, K]
        simp [hstart, r, K]
      have hnode_pt : FiniteElement.cartesianPatchNode 0 1 (fun _ ↦ K) r (fun _ ↦ hK) v1 s =
          WithLp.toLp 2 ![((s 0).1 : ℝ) / 6, ((s 1).1 : ℝ) / 6] := by
        ext k; fin_cases k <;> simpa using hnode_val _
      rw [← FiniteElement.cartesianPatchNode_def, hnode_pt]
      have hidx : ∀ k : Fin 2, (FiniteElement.cartesianPatchNodeIdx (fun _ : Fin 2 ↦ K) r
          (fun _ ↦ hK) v1 s k).1 = (s k).1 := fun k ↦ by
        rw [FiniteElement.val_cartesianPatchNodeIdx_apply]
        have hstart : FiniteElement.patchCellStart1D K (v1 k).1 = 0 := by
          simp [FiniteElement.patchCellStart1D_def, v1, K]
        simp [hstart, r]
      dsimp only [u_fd]
      rw [hidx 0, hidx 1, poissonEx1Sol_apply, poissonGridPoint_zero, poissonGridPoint_one]
      have hsin_val : ∀ m : Fin 3, Real.sin (8 * Real.pi * ((m.1 : ℝ) / ((5 : ℕ) + 1))) =
          φ ((m.1 : ℝ) / 6) := fun m ↦ by
        fin_cases m
        · norm_num [φ]
        · have heq : 8 * Real.pi * (((⟨1, by omega⟩ : Fin 3).1 : ℝ) / ((5 : ℕ) + 1)) =
              Real.pi / 3 + Real.pi := by norm_num; ring
          dsimp only []
          rw [heq, Real.sin_add_pi, Real.sin_pi_div_three]
          dsimp [φ]; norm_num; ring
        · have heq : 8 * Real.pi * (((⟨2, by omega⟩ : Fin 3).1 : ℝ) / ((5 : ℕ) + 1)) =
              (Real.pi - Real.pi / 3) + 2 * Real.pi := by norm_num; ring
          dsimp only []
          rw [heq, Real.sin_add_two_pi, Real.sin_pi_sub, Real.sin_pi_div_three]
          dsimp [φ]; norm_num; ring
      have hs0_lt : (s 0).1 < 3 := (s 0).isLt
      have hs1_lt : (s 1).1 < 3 := (s 1).isLt
      change Real.sin (8 * Real.pi * (((s 0).1 : ℝ) / ((5 : ℕ) + 1))) *
          Real.sin (8 * Real.pi * (((s 1).1 : ℝ) / ((5 : ℕ) + 1))) =
        φ (((s 0).1 : ℝ) / 6) * φ (((s 1).1 : ℝ) / 6)
      rw [hsin_val ⟨(s 0).1, hs0_lt⟩, hsin_val ⟨(s 1).1, hs1_lt⟩]
    have hp_eq_q : p_v1 = q := by
      refine ((paperVertexPatchPoly_dlspa unitSquare_side_lt (fun _ ↦ hK) hr u_fn v1).2 q hq_mem
        fun p₂ _ ↦ ?_).symm
      have hsum0 : ∑ s : FiniteElement.CartesianPatchNodeIdx 2 r,
          |u_fn (FiniteElement.cartesianPatchNode 0 1 (fun _ ↦ K) r (fun _ ↦ hK) v1 s) -
            q (FiniteElement.cartesianPatchNode 0 1 (fun _ ↦ K) r (fun _ ↦ hK) v1 s)| ^ 2 = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by rw [hpatch_eq s, sub_self, abs_zero, sq_eq_zero_iff]
      rw [hsum0]
      exact Finset.sum_nonneg fun s _ ↦ sq_nonneg _
    have hp_grad0 : ∇ q (FiniteElement.cartesianNode (0 : Fin 2 → ℝ) 1 (fun _ ↦ K) r ν1) = 0 := by
      rw [← hp_eq_q]; exact hvertex1.symm
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    let z1 := FiniteElement.cartesianNode (0 : Fin 2 → ℝ) 1 (fun _ ↦ K) r ν1
    have hz1_pt : z1 = WithLp.toLp 2 ![1 / 6, 1 / 6] := by
      ext k; fin_cases k <;>
        norm_num [z1, ν1, K, r, FiniteElement.cartesianNode_apply,
          FiniteElement.uniformNode1D_apply]
    have hfd_φ : ∀ k : Fin 2, HasDerivAt φ (54 * √3 * z1 k - 15 * √3 / 2) (z1 k) := fun k ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ 27 * √3 * t ^ 2) (27 * √3 * (2 * z1 k)) (z1 k) := by
        simpa using ((hasDerivAt_id (z1 k)).pow 2).const_mul (27 * √3)
      have h2 : HasDerivAt (fun t : ℝ ↦ (15 * √3 / 2) * t) (15 * √3 / 2) (z1 k) := by
        simpa using (hasDerivAt_id (z1 k)).const_mul (15 * √3 / 2)
      exact (h1.sub h2).congr_deriv (by ring)
    have hfd0 := (hfd_φ 0).comp_hasFDerivAt z1 p0.hasFDerivAt
    have hfd1 := (hfd_φ 1).comp_hasFDerivAt z1 p1.hasFDerivAt
    have hfd_q : HasFDerivAt q
        (((54 * √3 * z1 0 - 15 * √3 / 2) * φ (z1 1)) • p0 +
          (φ (z1 0) * (54 * √3 * z1 1 - 15 * √3 / 2)) • p1) z1 := by
      change HasFDerivAt (fun x ↦ φ (p0 x) * φ (p1 x)) _ z1
      exact (hfd0.mul hfd1).congr_fderiv (by ext w; simp [p0, p1]; ring)
    let e0 : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    have hin := inner_gradient_left (𝕜 := ℝ) (f := q) (x := z1) (y := e0)
    rw [hp_grad0, inner_zero_left, hfd_q.fderiv] at hin
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, p0, p1, e0] at hin
    have he0_0 : (EuclideanSpace.proj (0 : Fin 2)
        (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0))) = 1 := by simp
    have he0_1 : (EuclideanSpace.proj (1 : Fin 2)
        (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0))) = 0 := by simp
    rw [he0_0, he0_1, mul_one, mul_zero, add_zero, hz1_pt] at hin
    dsimp [φ] at hin
    have h3sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hin' : ((54 * (1 / 6 : ℝ) - 15 / 2) * (27 * (1 / 6 : ℝ) ^ 2 - 15 / 2 * (1 / 6))) *
        (√3) ^ 2 = 0 := by
      linear_combination -hin
    rw [h3sq] at hin'; norm_num at hin'
  refine ⟨isPoissonSolution_poissonEx1Sol, hu_ne, hg_ne,
    poissonGlobalIndicator_eq_sqrt_sum (by omega : 1 ≤ K) G_h u_h,
    (poisson_indicator_two_sided_sandwich u_ref u_h G_h).1,
    (poisson_indicator_two_sided_sandwich u_ref u_h G_h).2, C, hC, hcons'⟩

/-- Concrete Poisson Example 3 broken-subdomain PPR witness: on the four checkerboard quadrants
`poissonEx3Subdomain s`, `poissonEx3BrokenPPR` allows a genuine jump discontinuity across
`x₁ = 1/2` while recovering the exact gradient inside each constant-`a` quadrant (`G_h = ∇u_s`
on `Ω_s`) and witnessing discontinuous flux `a(xL) G_h(xL) ≠ a(xR) G_h(xR)`. -/
theorem exists_poissonEx3_brokenPPR_witness :
    let q_left : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2 + (x 1) ^ 2
    let q_right : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 / 20 * ((x 0) ^ 2 + (x 1) ^ 2)
    let M_sub : (Fin 2 × Fin 2) → Fin 2 → ℕ := fun _ _ ↦ 2
    let hM2_sub : ∀ s k, 2 ≤ M_sub s k := fun _ _ ↦ le_rfl
    let r : ℕ := 1
    let hr : 1 ≤ r := le_rfl
    let f_sub : (Fin 2 × Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun s ↦ if s.1.1 = 0 then q_left else q_right
    let xL : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 4, 1 / 4]
    let xR : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 4, 1 / 4]
    xL ∈ poissonEx3Subdomain (0, 0) ∧ xR ∈ poissonEx3Subdomain (1, 0) ∧
      poissonEx3Coeff xL = 1 / 2 ∧ poissonEx3Coeff xR = 10 ∧
      (∀ (s : Fin 2 × Fin 2) {x : EuclideanSpace ℝ (Fin 2)}, x ∈ poissonEx3Subdomain s →
        subdomainCartesianPPRNodal poissonEx3Lower poissonEx3Upper M_sub
          poissonEx3Subdomain_side_lt hM2_sub hr
          (fun t ν ↦ f_sub t (FiniteElement.cartesianNode (poissonEx3Lower t)
            (poissonEx3Upper t) (M_sub t) r ν)) x = ∇ (f_sub s) x) ∧
      poissonEx3Coeff xL • subdomainCartesianPPRNodal poissonEx3Lower poissonEx3Upper M_sub
          poissonEx3Subdomain_side_lt hM2_sub hr
          (fun t ν ↦ f_sub t (FiniteElement.cartesianNode (poissonEx3Lower t)
            (poissonEx3Upper t) (M_sub t) r ν)) xL ≠
        poissonEx3Coeff xR • subdomainCartesianPPRNodal poissonEx3Lower poissonEx3Upper M_sub
          poissonEx3Subdomain_side_lt hM2_sub hr
          (fun t ν ↦ f_sub t (FiniteElement.cartesianNode (poissonEx3Lower t)
            (poissonEx3Upper t) (M_sub t) r ν)) xR := by
  intro q_left q_right M_sub hM2_sub r hr f_sub xL xR
  have hxL : xL ∈ poissonEx3Subdomain (0, 0) := by
    rw [FiniteElement.mem_openBox_iff]; intro k
    fin_cases k <;> norm_num [xL, poissonEx3Lower_apply, poissonEx3Upper_apply]
  have hxR : xR ∈ poissonEx3Subdomain (1, 0) := by
    rw [FiniteElement.mem_openBox_iff]; intro k
    fin_cases k <;> norm_num [xR, poissonEx3Lower_apply, poissonEx3Upper_apply]
  have haL : poissonEx3Coeff xL = 1 / 2 := by
    simpa using poissonEx3Coeff_eq_on_subdomain (0, 0) hxL
  have haR : poissonEx3Coeff xR = 10 := by
    simpa using poissonEx3Coeff_eq_on_subdomain (1, 0) hxR
  have hq_poly : ∀ s : Fin 2 × Fin 2,
      f_sub s ∈ FiniteElement.totalDegreePolySubmodule 2 (r + 1) := by
    intro s
    have hbase : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 + (x 1) ^ 2) ∈
        FiniteElement.totalDegreePolySubmodule 2 (r + 1) := by
      rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 + (x 1) ^ 2) =
          FiniteElement.monomialFun ![2, 0] + FiniteElement.monomialFun ![0, 2] from by
        ext x; simp [FiniteElement.monomialFun_def, Fin.prod_univ_two]]
      exact Submodule.add_mem _
        (FiniteElement.monomialFun_mem_totalDegreePolySubmodule (by decide))
        (FiniteElement.monomialFun_mem_totalDegreePolySubmodule (by decide))
    dsimp [f_sub]; split_ifs
    · exact hbase
    · exact Submodule.smul_mem _ (1 / 20 : ℝ) hbase
  have hexact : ∀ (s : Fin 2 × Fin 2) {x : EuclideanSpace ℝ (Fin 2)},
      x ∈ poissonEx3Subdomain s →
      subdomainCartesianPPRNodal poissonEx3Lower poissonEx3Upper M_sub
        poissonEx3Subdomain_side_lt hM2_sub hr
        (fun t ν ↦ f_sub t (FiniteElement.cartesianNode (poissonEx3Lower t)
          (poissonEx3Upper t) (M_sub t) r ν)) x = ∇ (f_sub s) x := by
    intro s x hx
    rw [subdomainCartesianPPRNodal_eq_on_subdomain poissonEx3Lower poissonEx3Upper M_sub
        poissonEx3Subdomain_side_lt hM2_sub pairwise_disjoint_poissonEx3Subdomain hr _ hx,
      FiniteElement.cartesianPPRNodal_def]
    have htf : FiniteElement.tensorLagrangeFun (poissonEx3Lower s) (poissonEx3Upper s) (M_sub s) r
        (fun ν ↦ f_sub s (FiniteElement.cartesianNode (poissonEx3Lower s) (poissonEx3Upper s)
          (M_sub s) r ν)) =
        FiniteElement.tensorLagrangeInterp (poissonEx3Lower s) (poissonEx3Upper s) (M_sub s) r
          (f_sub s) :=
      funext fun y ↦ (FiniteElement.tensorLagrangeInterp_apply _ _ _ _ _ y).symm
    rw [htf]
    exact FiniteElement.cartesianPPR_interp_eq_gradient (poissonEx3Subdomain_side_lt s)
      (hM2_sub s) hr (hq_poly s) (subset_closure hx)
  refine ⟨hxL, hxR, haL, haR, hexact, ?_⟩
  rw [hexact (0, 0) hxL, hexact (1, 0) hxR, haL, haR]
  intro heq
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hfd_base : ∀ z : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 + (x 1) ^ 2)
        ((2 * p0 z) • p0 + (2 * p1 z) • p1) z := fun z ↦ by
    have h0 : HasFDerivAt (fun x ↦ (p0 x) ^ 2) ((2 * p0 z) • p0) z := by
      simpa [two_mul, nsmul_eq_mul, mul_comm] using p0.hasFDerivAt.pow 2
    have h1 : HasFDerivAt (fun x ↦ (p1 x) ^ 2) ((2 * p1 z) • p1) z := by
      simpa [two_mul, nsmul_eq_mul, mul_comm] using p1.hasFDerivAt.pow 2
    exact h0.add h1
  let e0 : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
  have h00 : f_sub (0, 0) = fun x ↦ (x 0) ^ 2 + (x 1) ^ 2 := by
    change q_left = _; rfl
  have h10 : f_sub (1, 0) = fun x ↦ 1 / 20 * ((x 0) ^ 2 + (x 1) ^ 2) := by
    change q_right = _; rfl
  have hL : ⟪∇ (f_sub (0, 0)) xL, e0⟫ = 1 / 2 := by
    rw [inner_gradient_left, h00, (hfd_base xL).fderiv]
    simp [p0, p1, e0, xL]; norm_num
  have hR : ⟪∇ (f_sub (1, 0)) xR, e0⟫ = 3 / 40 := by
    rw [inner_gradient_left, h10, ((hfd_base xR).const_mul (1 / 20)).fderiv]
    simp [p0, p1, e0, xR]; norm_num
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ ⟪v, e0⟫) heq
  rw [inner_smul_left, inner_smul_left, hL, hR] at hc
  norm_num at hc

/-- Concrete 2D Wave PPR witness on `waveStandingSol` (`T = 1, N_x = N_t = 3, r = 1`,
`K_x = K_t = 4`): wires `wavePPR` and `wavePPRFun` directly into `waveGlobalIndicator`,
`waveRMSGlobalIndicator`, two-sided sandwiches, boundedness, and `W^{r+2,∞}` consistency with
`u_h ≠ 0` and `G_h ≠ 0`. -/
theorem exists_wave_cartesianPPR_witness :
    let T : ℝ := 1
    let hT : 0 < T := zero_lt_one
    let N_x : ℕ := 3
    let N_t : ℕ := 3
    let r : ℕ := 1
    let K_x : ℕ := 4
    let K_t : ℕ := 4
    let hKx : 2 ≤ K_x := by decide
    let hKt : 2 ≤ K_t := by decide
    let hr : 1 ≤ r := le_rfl
    let u_fd : ℕ → ℕ → ℕ → ℝ := fun i j n ↦ waveStandingSol (waveGridPoint N_x N_t T i j n)
    let u_h := waveFDInterp hT K_x K_t r (by omega) (by omega) hr u_fd
    let G_h := wavePPR hT K_x K_t r hKx hKt hr u_fd
    let G_fn := wavePPRFun hT K_x K_t r hKx hKt hr u_fd
    IsWaveSolution T waveStandingSol waveStandingInitPos 0 ∧
      u_h ≠ 0 ∧ G_h ≠ 0 ∧
      waveGlobalIndicator G_h u_h ^ 2 =
        (∑ i : Fin K_x, ∑ j : Fin K_x, ∑ n : Fin K_t,
          waveLocalIndicatorSpatial K_x K_t i j n G_h u_h ^ 2) +
        (∑ i : Fin K_x, ∑ j : Fin K_x, ∑ n : Fin K_t,
          waveLocalIndicatorTemporal K_x K_t i j n G_h u_h ^ 2) ∧
      |waveGlobalIndicator G_h u_h -
          waveNonNaturalNorm (FiniteElement.lowerOrderN (waveSpaceTimeDomain T)
            (Nat.le_add_left 1 1) (waveStandingWkp T 2) - u_h)| ≤
        waveRecoveredGradError (FiniteElement.lowerOrderN (waveSpaceTimeDomain T)
          (Nat.le_add_left 1 1) (waveStandingWkp T 2)) G_h ∧
      |waveRMSNaturalNorm T r N_t (fun z ↦ ∇ waveStandingSol z -
            waveFDInterpGradFun T K_x K_t r u_fd z) -
          waveRMSGlobalIndicator T r N_t G_fn (waveFDInterpGradFun T K_x K_t r u_fd)| ≤
        waveRMSRecoveredGradError T r N_t (fun z ↦ ∇ waveStandingSol z) G_fn := by
  intro T hT N_x N_t r K_x K_t hKx hKt hr u_fd u_h G_h G_fn
  obtain ⟨_, _, _, _, _, _, hpde, _, huh_ne, _⟩ := exists_wave_convergence_and_indicator_witness
  have hg_ne : G_h ≠ 0 := fun h0 ↦ by
    let u_fn := FiniteElement.tensorLagrangeFun (0 : Fin 3 → ℝ) ![1, 1, T] ![K_x, K_x, K_t] r
      (fun ν ↦ u_fd (ν 0).1 (ν 1).1 (ν 2).1)
    have hae : FiniteElement.cartesianPPR 0 ![1, 1, T] ![K_x, K_x, K_t] r
        (waveSpaceTimeDomain_side_lt hT) (fun k ↦ by fin_cases k <;> assumption) hr u_fn
        =ᵐ[volume.restrict (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3)))] 0 := by
      have hcoe := FiniteElement.coeFn_cartesianPPRToLpLM_ae (a := (0 : Fin 3 → ℝ))
        (b := ![1, 1, T]) (M := ![K_x, K_x, K_t]) (waveSpaceTimeDomain_side_lt hT)
        (fun k ↦ by fin_cases k <;> assumption) hr (fun ν ↦ u_fd (ν 0).1 (ν 1).1 (ν 2).1)
      have hGh_zero : wavePPR hT K_x K_t r hKx hKt hr u_fd = 0 := h0
      rw [← wavePPR_def hT K_x K_t r hKx hKt hr u_fd, hGh_zero] at hcoe
      exact hcoe.symm.trans (Lp.coeFn_zero (EuclideanSpace ℝ (Fin 3)) 2
        (volume.restrict (waveSpaceTimeDomain T : Set (EuclideanSpace ℝ (Fin 3)))))
    have hcont := FiniteElement.continuous_cartesianPPR (a := (0 : Fin 3 → ℝ)) (b := ![1, 1, T])
      (M := ![K_x, K_x, K_t]) (waveSpaceTimeDomain_side_lt hT)
      (fun k ↦ by fin_cases k <;> assumption) hr u_fn
    let v1 : FiniteElement.CartesianVertexIdx ![K_x, K_x, K_t] :=
      fun k ↦ match k with
      | 0 => ⟨1, by dsimp [K_x]; omega⟩
      | 1 => ⟨1, by dsimp [K_x]; omega⟩
      | 2 => ⟨1, by dsimp [K_t]; omega⟩
    let ν1 : FiniteElement.CartesianNodeIdx ![K_x, K_x, K_t] r :=
      fun k ↦ match k with
      | 0 => ⟨1, by dsimp [r, K_x]; omega⟩
      | 1 => ⟨1, by dsimp [r, K_x]; omega⟩
      | 2 => ⟨1, by dsimp [r, K_t]; omega⟩
    have hv1 : ∀ k : Fin 3, (ν1 k).1 = r * (v1 k).1 := fun k ↦ by
      fin_cases k <;> simp [r, v1, ν1]
    have hz1_zero := eq_on_closure_of_ae_zero_continuous _ hcont hae
      (FiniteElement.cartesianNode_mem_closure_openBox (waveSpaceTimeDomain_side_lt hT)
        ![K_x, K_x, K_t] r ν1)
    have hvertex1 := paperPPR_at_vertex_node (a := (0 : Fin 3 → ℝ)) (b := ![1, 1, T])
      (M := ![K_x, K_x, K_t]) (r := r) (waveSpaceTimeDomain_side_lt hT)
      (fun k ↦ by fin_cases k <;> assumption) hr u_fn hv1
    rw [hz1_zero] at hvertex1
    let p_v1 := (paperVertexPatchPoly 0 ![1, 1, T] ![K_x, K_x, K_t] r
      (waveSpaceTimeDomain_side_lt hT) (fun k ↦ by fin_cases k <;> assumption) hr u_fn v1).1
    let w₁ : ℝ := Real.cos (√2 * Real.pi / 4)
    let w₂ : ℝ := Real.cos (√2 * Real.pi / 2)
    let φx : ℝ → ℝ := fun t ↦ (8 - 8 * √2) * t ^ 2 + (4 * √2 - 2) * t
    let φt : ℝ → ℝ := fun t ↦ (8 * w₂ - 16 * w₁ + 8) * t ^ 2 + (8 * w₁ - 2 * w₂ - 6) * t + 1
    let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ φx (z 0) * φx (z 1) * φt (z 2)
    have hq_mem : q ∈ FiniteElement.coordPolySubmodule (fun _ : Fin 3 ↦ r + 1) := by
      let ax₂ := (8 - 8 * √2); let ax₁ := (4 * √2 - 2)
      let at₂ := (8 * w₂ - 16 * w₁ + 8); let at₁ := (8 * w₁ - 2 * w₂ - 6)
      have hq_exp : q = fun z ↦
          (ax₂ * ax₂ * at₂) * (z 0 ^ 2 * z 1 ^ 2 * z 2 ^ 2) +
          (ax₂ * ax₂ * at₁) * (z 0 ^ 2 * z 1 ^ 2 * z 2 ^ 1) +
          (ax₂ * ax₂ * 1) * (z 0 ^ 2 * z 1 ^ 2 * z 2 ^ 0) +
          (ax₂ * ax₁ * at₂) * (z 0 ^ 2 * z 1 ^ 1 * z 2 ^ 2) +
          (ax₂ * ax₁ * at₁) * (z 0 ^ 2 * z 1 ^ 1 * z 2 ^ 1) +
          (ax₂ * ax₁ * 1) * (z 0 ^ 2 * z 1 ^ 1 * z 2 ^ 0) +
          (ax₁ * ax₂ * at₂) * (z 0 ^ 1 * z 1 ^ 2 * z 2 ^ 2) +
          (ax₁ * ax₂ * at₁) * (z 0 ^ 1 * z 1 ^ 2 * z 2 ^ 1) +
          (ax₁ * ax₂ * 1) * (z 0 ^ 1 * z 1 ^ 2 * z 2 ^ 0) +
          (ax₁ * ax₁ * at₂) * (z 0 ^ 1 * z 1 ^ 1 * z 2 ^ 2) +
          (ax₁ * ax₁ * at₁) * (z 0 ^ 1 * z 1 ^ 1 * z 2 ^ 1) +
          (ax₁ * ax₁ * 1) * (z 0 ^ 1 * z 1 ^ 1 * z 2 ^ 0) := by
        ext z; dsimp [q, φx, φt, ax₂, ax₁, at₂, at₁]; ring
      rw [hq_exp]
      have hterm : ∀ (c : ℝ) (a₀ a₁ a₂ : ℕ), a₀ ≤ 2 → a₁ ≤ 2 → a₂ ≤ 2 →
          (fun z : EuclideanSpace ℝ (Fin 3) ↦ c * (z 0 ^ a₀ * z 1 ^ a₁ * z 2 ^ a₂)) ∈
            FiniteElement.coordPolySubmodule (fun _ : Fin 3 ↦ r + 1) := by
        intro c a₀ a₁ a₂ ha₀ ha₁ ha₂
        have heq : (fun z : EuclideanSpace ℝ (Fin 3) ↦ c * (z 0 ^ a₀ * z 1 ^ a₁ * z 2 ^ a₂)) =
            c • FiniteElement.monomialFun ![a₀, a₁, a₂] := by
          ext z; simp [FiniteElement.monomialFun_def, Fin.prod_univ_three]
        rw [heq]
        exact Submodule.smul_mem _ c (FiniteElement.monomialFun_mem_coordPolySubmodule
          fun k ↦ by fin_cases k <;> dsimp [r] <;> omega)
      repeat (first | apply Submodule.add_mem _ _ | apply hterm <;> decide)
    have hpatch_eq : ∀ s : FiniteElement.CartesianPatchNodeIdx 3 r,
        u_fn (FiniteElement.cartesianPatchNode 0 ![1, 1, T] ![K_x, K_x, K_t] r
            (fun k ↦ by fin_cases k <;> assumption) v1 s) =
          q (FiniteElement.cartesianPatchNode 0 ![1, 1, T] ![K_x, K_x, K_t] r
            (fun k ↦ by fin_cases k <;> assumption) v1 s) := by
      intro s
      have hM1 : ∀ k : Fin 3, 1 ≤ (![K_x, K_x, K_t] : Fin 3 → ℕ) k := fun k ↦ by
        fin_cases k <;> dsimp [K_x, K_t] <;> omega
      dsimp only [u_fn]
      rw [FiniteElement.cartesianPatchNode_def,
        FiniteElement.tensorLagrangeFun_cartesianNode (waveSpaceTimeDomain_side_lt hT) hM1 hr]
      have hnode_val : ∀ k : Fin 3,
          (FiniteElement.cartesianPatchNode 0 ![1, 1, T] ![K_x, K_x, K_t] r
            (fun k ↦ by fin_cases k <;> assumption) v1 s) k = ((s k).1 : ℝ) / 4 := fun k ↦ by
        rw [FiniteElement.cartesianPatchNode_apply, FiniteElement.uniformNode1D_apply,
          FiniteElement.val_cartesianPatchNodeIdx_apply]
        fin_cases k
        · simp [FiniteElement.patchCellStart1D_def, v1, K_x, r]
        · simp [FiniteElement.patchCellStart1D_def, v1, K_x, r]
        · simp [FiniteElement.patchCellStart1D_def, v1, K_t, r, T]
      have hnode_pt :
          FiniteElement.cartesianPatchNode 0 ![1, 1, T] ![K_x, K_x, K_t] r
            (fun k ↦ by fin_cases k <;> assumption) v1 s =
            WithLp.toLp 2 ![((s 0).1 : ℝ) / 4, ((s 1).1 : ℝ) / 4, ((s 2).1 : ℝ) / 4] := by
        ext k; fin_cases k
        · simpa using hnode_val 0
        · simpa using hnode_val 1
        · simpa using hnode_val 2
      rw [← FiniteElement.cartesianPatchNode_def, hnode_pt]
      have hidx : ∀ k : Fin 3,
          (FiniteElement.cartesianPatchNodeIdx ![K_x, K_x, K_t] r
            (fun k ↦ by fin_cases k <;> assumption) v1 s k).1 = (s k).1 := fun k ↦ by
        rw [FiniteElement.val_cartesianPatchNodeIdx_apply]
        fin_cases k <;> simp [FiniteElement.patchCellStart1D_def, v1, K_x, K_t, r]
      dsimp only [u_fd]
      rw [hidx 0, hidx 1, hidx 2, waveStandingSol_apply, waveGridPoint_zero, waveGridPoint_one,
        waveGridPoint_two]
      have hsin_x : ∀ m : Fin 3, Real.sin (Real.pi * ((m.1 : ℝ) / ((3 : ℕ) + 1))) =
          φx ((m.1 : ℝ) / 4) := fun m ↦ by
        fin_cases m
        · norm_num [φx]
        · have heq : Real.pi * (((⟨1, by omega⟩ : Fin 3).1 : ℝ) / ((3 : ℕ) + 1)) =
              Real.pi / 4 := by norm_num; ring
          dsimp only []
          rw [heq, Real.sin_pi_div_four]
          dsimp [φx]; norm_num; ring
        · have heq : Real.pi * (((⟨2, by omega⟩ : Fin 3).1 : ℝ) / ((3 : ℕ) + 1)) =
              Real.pi / 2 := by norm_num; ring
          dsimp only []
          rw [heq, Real.sin_pi_div_two]
          dsimp [φx]
          ring_nf
      have hcos_t : ∀ m : Fin 3,
          Real.cos (√2 * Real.pi * (((m.1 : ℝ) * 1) / ((3 : ℕ) + 1))) =
            φt ((m.1 : ℝ) / 4) := fun m ↦ by
        fin_cases m
        · norm_num [φt]
        · have heq : √2 * Real.pi * (((⟨1, by omega⟩ : Fin 3).1 : ℝ) * 1 / ((3 : ℕ) + 1)) =
              √2 * Real.pi / 4 := by norm_num; ring
          dsimp only []
          rw [heq]; dsimp [φt, w₁]; norm_num; ring
        · have heq : √2 * Real.pi * (((⟨2, by omega⟩ : Fin 3).1 : ℝ) * 1 / ((3 : ℕ) + 1)) =
              √2 * Real.pi / 2 := by norm_num; ring
          dsimp only []
          rw [heq]; dsimp [φt, w₂]; norm_num; ring
      change Real.sin (Real.pi * (((s 0).1 : ℝ) / ((3 : ℕ) + 1))) *
          Real.sin (Real.pi * (((s 1).1 : ℝ) / ((3 : ℕ) + 1))) *
          Real.cos (√2 * Real.pi * (((s 2).1 : ℝ) * 1 / ((3 : ℕ) + 1))) =
        φx (((s 0).1 : ℝ) / 4) * φx (((s 1).1 : ℝ) / 4) * φt (((s 2).1 : ℝ) / 4)
      rw [hsin_x ⟨(s 0).1, (s 0).isLt⟩, hsin_x ⟨(s 1).1, (s 1).isLt⟩,
        hcos_t ⟨(s 2).1, (s 2).isLt⟩]
    have hp_eq_q : p_v1 = q := by
      refine ((paperVertexPatchPoly_dlspa (waveSpaceTimeDomain_side_lt hT)
        (fun k ↦ by fin_cases k <;> assumption) hr u_fn v1).2 q hq_mem fun p₂ _ ↦ ?_).symm
      have hsum0 : ∑ s : FiniteElement.CartesianPatchNodeIdx 3 r,
          |u_fn (FiniteElement.cartesianPatchNode 0 ![1, 1, T] ![K_x, K_x, K_t] r
              (fun k ↦ by fin_cases k <;> assumption) v1 s) -
            q (FiniteElement.cartesianPatchNode 0 ![1, 1, T] ![K_x, K_x, K_t] r
              (fun k ↦ by fin_cases k <;> assumption) v1 s)| ^ 2 = 0 :=
        Finset.sum_eq_zero fun s _ ↦ by rw [hpatch_eq s, sub_self, abs_zero, sq_eq_zero_iff]
      rw [hsum0]
      exact Finset.sum_nonneg fun s _ ↦ sq_nonneg _
    have hp_grad0 : ∇ q (FiniteElement.cartesianNode (0 : Fin 3 → ℝ) ![1, 1, T] ![K_x, K_x, K_t]
        r ν1) = 0 := by rw [← hp_eq_q]; exact hvertex1.symm
    let p0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
    let p1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
    let p2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
    let z1 := FiniteElement.cartesianNode (0 : Fin 3 → ℝ) ![1, 1, T] ![K_x, K_x, K_t] r ν1
    have hz1_pt : z1 = WithLp.toLp 2 ![1 / 4, 1 / 4, 1 / 4] := by
      ext k; fin_cases k <;>
        norm_num [z1, ν1, K_x, K_t, r, T, FiniteElement.cartesianNode_apply,
          FiniteElement.uniformNode1D_apply]
    have hfd_φx : ∀ k : Fin 3,
        HasDerivAt φx (2 * (8 - 8 * √2) * z1 k + (4 * √2 - 2)) (z1 k) := fun k ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (8 - 8 * √2) * t ^ 2)
          ((8 - 8 * √2) * (2 * z1 k)) (z1 k) := by
        simpa using ((hasDerivAt_id (z1 k)).pow 2).const_mul (8 - 8 * √2)
      have h2 : HasDerivAt (fun t : ℝ ↦ (4 * √2 - 2) * t) (4 * √2 - 2) (z1 k) := by
        simpa using (hasDerivAt_id (z1 k)).const_mul _
      exact (h1.add h2).congr_deriv (by ring)
    have hfd_φt : HasDerivAt φt
        (2 * (8 * w₂ - 16 * w₁ + 8) * z1 2 + (8 * w₁ - 2 * w₂ - 6)) (z1 2) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (8 * w₂ - 16 * w₁ + 8) * t ^ 2)
          ((8 * w₂ - 16 * w₁ + 8) * (2 * z1 2)) (z1 2) := by
        simpa using ((hasDerivAt_id (z1 2)).pow 2).const_mul (8 * w₂ - 16 * w₁ + 8)
      have h2 : HasDerivAt (fun t : ℝ ↦ (8 * w₁ - 2 * w₂ - 6) * t)
          (8 * w₁ - 2 * w₂ - 6) (z1 2) := by
        simpa using (hasDerivAt_id (z1 2)).const_mul _
      exact ((h1.add h2).add (hasDerivAt_const (z1 2) 1)).congr_deriv (by ring)
    have hfd0 := (hfd_φx 0).comp_hasFDerivAt z1 p0.hasFDerivAt
    have hfd1 := (hfd_φx 1).comp_hasFDerivAt z1 p1.hasFDerivAt
    have hfd2 := hfd_φt.comp_hasFDerivAt z1 p2.hasFDerivAt
    let d0 := (2 * (8 - 8 * √2) * z1 0 + (4 * √2 - 2)) * φx (z1 1) * φt (z1 2)
    let d1 := φx (z1 0) * (2 * (8 - 8 * √2) * z1 1 + (4 * √2 - 2)) * φt (z1 2)
    let d2 := φx (z1 0) * φx (z1 1) *
      (2 * (8 * w₂ - 16 * w₁ + 8) * z1 2 + (8 * w₁ - 2 * w₂ - 6))
    have hfd_q : HasFDerivAt q (d0 • p0 + d1 • p1 + d2 • p2) z1 := by
      change HasFDerivAt (fun z ↦ φx (p0 z) * φx (p1 z) * φt (p2 z)) _ z1
      exact ((hfd0.mul hfd1).mul hfd2).congr_fderiv (by ext w; simp [p0, p1, p2, d0, d1, d2]; ring)
    let e0 : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 0)
    have hin := inner_gradient_left (𝕜 := ℝ) (f := q) (x := z1) (y := e0)
    rw [hp_grad0, inner_zero_left, hfd_q.fderiv] at hin
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, p0, p1, p2, e0] at hin
    have he0_0 : (EuclideanSpace.proj (0 : Fin 3)
        (WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 0))) = 1 := by simp
    have he0_1 : (EuclideanSpace.proj (1 : Fin 3)
        (WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 0))) = 0 := by simp
    have he0_2 : (EuclideanSpace.proj (2 : Fin 3)
        (WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 0))) = 0 := by simp
    rw [he0_0, he0_1, he0_2, mul_one, mul_zero, mul_zero, add_zero, add_zero] at hin
    have hval0 : 2 * (8 - 8 * √2) * (1 / 4 : ℝ) + (4 * √2 - 2) = 2 := by ring
    have hvalx : φx (1 / 4 : ℝ) = √2 / 2 := by dsimp [φx]; ring
    have hvalt : φt (1 / 4 : ℝ) = w₁ := by dsimp [φt]; ring
    have hd0_val : d0 = √2 * w₁ := by
      dsimp [d0]; rw [hz1_pt]
      have hz0 : (WithLp.toLp 2 ![1 / 4, 1 / 4, 1 / 4] : EuclideanSpace ℝ (Fin 3)) 0 = 1 / 4 := rfl
      have hz1 : (WithLp.toLp 2 ![1 / 4, 1 / 4, 1 / 4] : EuclideanSpace ℝ (Fin 3)) 1 = 1 / 4 := rfl
      have hz2 : (WithLp.toLp 2 ![1 / 4, 1 / 4, 1 / 4] : EuclideanSpace ℝ (Fin 3)) 2 = 1 / 4 := rfl
      rw [hz0, hz1, hz2, hval0, hvalx, hvalt]; ring
    rw [hd0_val] at hin
    have hw1_pos : 0 < w₁ := Real.cos_pos_of_mem_Ioo ⟨by
      have hpos_arg : (0 : ℝ) < √2 * Real.pi / 4 := by positivity
      linarith [Real.pi_pos], by
      have hlt : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      nlinarith [Real.pi_pos]⟩
    have hpos : 0 < √2 * w₁ := mul_pos (by positivity) hw1_pos
    exact hpos.ne' hin.symm
  let μS := volume.restrict (waveFinalSlabBox 0 1 T r N_t : Set (EuclideanSpace ℝ (Fin 3)))
  have hfinS : IsFiniteMeasure μS := ⟨by
    dsimp only [μS]
    rw [Measure.restrict_apply_univ, waveFinalSlabBox_def]
    exact (FiniteElement.volume_openBox_ne_top _ _).lt_top⟩
  have hgrad_w_cont : Continuous (fun z : EuclideanSpace ℝ (Fin 3) ↦ ∇ waveStandingSol z) := by
    let p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      fun k ↦ EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k
    let L : EuclideanSpace ℝ (Fin 3) → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := fun z ↦
      (Real.pi * Real.cos (Real.pi * z 0) * Real.sin (Real.pi * z 1) *
          Real.cos (√2 * Real.pi * z 2)) • p 0 +
      (Real.pi * Real.sin (Real.pi * z 0) * Real.cos (Real.pi * z 1) *
          Real.cos (√2 * Real.pi * z 2)) • p 1 +
      (-(√2 * Real.pi * Real.sin (Real.pi * z 0) * Real.sin (Real.pi * z 1) *
          Real.sin (√2 * Real.pi * z 2))) • p 2
    have hL_cont : Continuous L := by
      have hc0 : Continuous (fun z : EuclideanSpace ℝ (Fin 3) ↦
          Real.pi * Real.cos (Real.pi * z 0) * Real.sin (Real.pi * z 1) *
            Real.cos (√2 * Real.pi * z 2)) := by fun_prop
      have hc1 : Continuous (fun z : EuclideanSpace ℝ (Fin 3) ↦
          Real.pi * Real.sin (Real.pi * z 0) * Real.cos (Real.pi * z 1) *
            Real.cos (√2 * Real.pi * z 2)) := by fun_prop
      have hc2' : Continuous (fun z : EuclideanSpace ℝ (Fin 3) ↦
          -(√2 * Real.pi * Real.sin (Real.pi * z 0) * Real.sin (Real.pi * z 1) *
            Real.sin (√2 * Real.pi * z 2))) := by fun_prop
      exact ((hc0.smul continuous_const).add (hc1.smul continuous_const)).add
        (hc2'.smul continuous_const)
    have hgrad_eq : (fun z ↦ ∇ waveStandingSol z) =
        fun z ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm (L z) := by
      ext z i
      refine congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) ?_
      rw [gradient, (hasFDerivAt_waveStandingSol z).fderiv]
    rw [hgrad_eq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp hL_cont
  have hG_cont : Continuous G_fn := by
    dsimp only [G_fn]; rw [wavePPRFun_def]; simp_rw [FiniteElement.cartesianPPRNodal_def]
    exact FiniteElement.continuous_cartesianPPR (waveSpaceTimeDomain_side_lt hT)
      (fun k ↦ by fin_cases k <;> assumption) hr _
  have hmem_rec : MemLp (fun z ↦ ∇ waveStandingSol z - G_fn z) 2 μS := by
    have hc : Continuous (fun z ↦ ∇ waveStandingSol z - G_fn z) := hgrad_w_cont.sub hG_cont
    have hside_s : ∀ k : Fin 3,
        (![(0 : ℝ), 0, T - (r : ℝ) * waveTimeStep T N_t] : Fin 3 → ℝ) k <
          (![1, 1, T] : Fin 3 → ℝ) k := fun k ↦ by
      fin_cases k <;> norm_num [waveTimeStep_apply, T, r, N_t]
    obtain ⟨x₀, hx₀⟩ := FiniteElement.nonempty_openBox hside_s
    obtain ⟨y₀, _, hy₀⟩ :=
      (FiniteElement.isBounded_openBox ![0, 0, T - (r : ℝ) * waveTimeStep T N_t]
        ![1, 1, T]).isCompact_closure.exists_isMaxOn ⟨x₀, subset_closure hx₀⟩
        hc.norm.continuousOn
    refine MemLp.of_bound hc.aestronglyMeasurable ‖∇ waveStandingSol y₀ - G_fn y₀‖ ?_
    dsimp only [μS]; rw [waveFinalSlabBox_def]; simp only [Pi.zero_apply, Pi.one_apply]
    exact (ae_restrict_mem (FiniteElement.openBox _ _).isOpen.measurableSet).mono fun z hz ↦
      hy₀ (subset_closure hz)
  have hmem_ind : MemLp (fun z ↦ G_fn z - waveFDInterpGradFun T K_x K_t r u_fd z) 2 μS := by
    have hM1 : ∀ k : Fin 3, 1 ≤ (![K_x, K_x, K_t] : Fin 3 → ℕ) k := fun k ↦ by
      fin_cases k <;> dsimp [K_x, K_t] <;> omega
    obtain ⟨L, hL⟩ := FiniteElement.exists_lipschitzWith_tensorLagrangeFun
      (waveSpaceTimeDomain_side_lt hT) hM1 hr (fun ν ↦ u_fd (ν 0).1 (ν 1).1 (ν 2).1)
    have hG_bd : ∃ B : ℝ, ∀ z ∈ (waveFinalSlabBox 0 1 T r N_t :
        Set (EuclideanSpace ℝ (Fin 3))), ‖G_fn z‖ ≤ B := by
      have hside_s : ∀ k : Fin 3,
          (![(0 : ℝ), 0, T - (r : ℝ) * waveTimeStep T N_t] : Fin 3 → ℝ) k <
            (![1, 1, T] : Fin 3 → ℝ) k := fun k ↦ by
        fin_cases k <;> norm_num [waveTimeStep_apply, T, r, N_t]
      obtain ⟨x₀, hx₀⟩ := FiniteElement.nonempty_openBox hside_s
      obtain ⟨y₀, _, hy₀⟩ :=
        (FiniteElement.isBounded_openBox ![0, 0, T - (r : ℝ) * waveTimeStep T N_t]
          ![1, 1, T]).isCompact_closure.exists_isMaxOn ⟨x₀, subset_closure hx₀⟩
          hG_cont.norm.continuousOn
      refine ⟨‖G_fn y₀‖, fun z hz ↦ ?_⟩
      rw [waveFinalSlabBox_def] at hz; simp only [Pi.zero_apply, Pi.one_apply] at hz
      exact hy₀ (subset_closure hz)
    obtain ⟨B, hB⟩ := hG_bd
    have hgrad_bd : ∀ z : EuclideanSpace ℝ (Fin 3),
        ‖waveFDInterpGradFun T K_x K_t r u_fd z‖ ≤ (L : ℝ) := fun z ↦ by
      rw [waveFDInterpGradFun_def]
      dsimp only []
      rw [gradient, LinearIsometryEquiv.norm_map]
      rw [← funext (waveFDInterpFun_apply T K_x K_t r u_fd)] at hL
      by_cases hdiff : DifferentiableAt ℝ (waveFDInterpFun T K_x K_t r u_fd) z
      · exact norm_fderiv_le_of_lipschitz (𝕜 := ℝ) hL
      · rw [fderiv_zero_of_not_differentiableAt hdiff, norm_zero]; positivity
    have haesm_grad : AEStronglyMeasurable (waveFDInterpGradFun T K_x K_t r u_fd) μS := by
      have hm : Measurable (fun z ↦ fderiv ℝ (waveFDInterpFun T K_x K_t r u_fd) z) :=
        measurable_fderiv ℝ (waveFDInterpFun T K_x K_t r u_fd)
      rw [waveFDInterpGradFun_def]
      exact ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.measurable.comp
        hm).aestronglyMeasurable
    have haesm := hG_cont.aestronglyMeasurable.sub haesm_grad
    refine MemLp.of_bound haesm (B + (L : ℝ)) ?_
    exact (ae_restrict_mem (waveFinalSlabBox 0 1 T r N_t).isOpen.measurableSet).mono fun z hz ↦
      (norm_sub_le _ _).trans (add_le_add (hB z hz) (hgrad_bd z))
  refine ⟨hpde, huh_ne, hg_ne,
    waveGlobalIndicator_sq_eq_sum_spatial_add_temporal hT (by omega) (by omega) G_h u_h,
    abs_waveGlobalIndicator_sub_nonNaturalNorm_le _ u_h G_h,
    abs_waveRMSGlobalIndicator_sub_naturalNorm_le hT hr hmem_rec hmem_ind⟩

end Witnesses

end Papers.arxiv_2601_11308
end
