module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Shen, Zuodong Wang, "Two nodally
   bound-preserving and mass-conservative discontinuous Galerkin methods for reaction-diffusion
   problems", arXiv:2611.13588 (v1), https://arxiv.org/abs/2611.13588v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13588.OptimalCandidate

import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.Analysis.Sobolev.Wkp.MeyersSerrin

/-!
# Broken $H^1$ Convergence of the Optimal Bound-Preserving Candidate

Proves the minimal-regularity broken $H^1$ convergence
`‖∇_h (v - Π_h v)‖_{L^2(Ω)} → 0` for `v ∈ C(\bar{Ω}; [a, b]) ∩ H^1(Ω)` (`1 ≤ p`)
and the combined `L^2 + H^1` convergence theorem from Lemma 2 of Section 3.1 of the source
paper, built on `Papers.arxiv_2611_13588.OptimalCandidate` under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2611_13588

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open FiniteElement
open scoped ContDiff ENNReal Gradient RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 5. Minimal-Regularity Broken $H^1$ Convergence -/

section H1Convergence

variable {d : ℕ} [NeZero d]

private lemma exists_notMem_of_isBounded {Ω : Set Euc[d]} (hΩ_bdd : IsBounded Ω) :
    (Ωᶜ : Set Euc[d]).Nonempty := by
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : Euc[d])
  let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let x : Euc[d] := (max R 0 + 1) • (WithLp.equiv 2 (Fin d → ℝ)).symm (Pi.single i0 (1 : ℝ))
  refine ⟨x, fun hx ↦ ?_⟩
  have hle : ‖x‖ ≤ R := by simpa [dist_zero_right] using hR hx
  have hx_norm : ‖x‖ = max R 0 + 1 := by
    have h1 : ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (Pi.single i0 (1 : ℝ))‖ = 1 := by
      simp
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ max R 0 + 1), h1, mul_one]
  linarith [le_max_left R 0]

omit [NeZero d] in
private lemma tendsto_setIntegral_antitone_zero {Ω : Set Euc[d]}
    {S : ℕ → Set Euc[d]} (hS_sub : ∀ n, S n ⊆ Ω) (hS_meas : ∀ n, MeasurableSet (S n))
    (hS_anti : Antitone S) {g : Euc[d] → ℝ} (hg : IntegrableOn g Ω volume)
    (h_ae : ∀ᵐ x ∂volume.restrict Ω, x ∈ ⋂ n, S n → g x = 0) :
    Tendsto (fun n ↦ ∫ x in S n, g x) atTop (nhds 0) := by
  have hlim0 : ∫ x in Ω, (⋂ n, S n).indicator g x = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h_ae] with x hx
    by_cases hxi : x ∈ ⋂ n, S n
    · simp [Set.indicator_of_mem hxi, hx hxi]
    · simp [Set.indicator_of_notMem hxi]
  have hdom := MeasureTheory.tendsto_integral_of_dominated_convergence (F := fun n ↦
      (S n).indicator g) (f := (⋂ n, S n).indicator g) (bound := fun x ↦ ‖g x‖)
    (μ := volume.restrict Ω)
    (fun n ↦ hg.aestronglyMeasurable.indicator (hS_meas n)) hg.norm
    (fun n ↦ .of_forall fun x ↦ by
      by_cases hx : x ∈ S n <;> simp [hx])
    (.of_forall fun x ↦ by
      by_cases hx : x ∈ ⋂ n, S n
      · have hconst : ∀ n, (S n).indicator g x = g x := fun n ↦
          Set.indicator_of_mem (Set.mem_iInter.mp hx n) _
        simp only [hconst, Set.indicator_of_mem hx, tendsto_const_nhds]
      · rw [Set.mem_iInter, not_forall] at hx
        obtain ⟨N, hN⟩ := hx
        have hev : ∀ᶠ n in atTop, (S n).indicator g x = 0 :=
          eventually_atTop.mpr ⟨N, fun n hn ↦
            Set.indicator_of_notMem (fun h ↦ hN (hS_anti hn h)) _⟩
        rw [Set.indicator_of_notMem (fun h ↦ hN (Set.mem_iInter.mp h N))]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  rw [hlim0] at hdom
  refine hdom.congr fun n ↦ ?_
  rw [setIntegral_indicator (hS_meas n), Set.inter_eq_right.mpr (hS_sub n)]

omit [NeZero d] in
private lemma sum_interior_setIntegral_le {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (A : Finset MeshSimplex[d]) (hA : A ⊆ mesh) {S : Set Euc[d]} (_hS : MeasurableSet S)
    (hSΩ : S ⊆ Ω) (hsub : ∀ T ∈ A, interior T.closedInterior ⊆ S)
    {g : Euc[d] → ℝ} (hg : IntegrableOn g Ω volume) (hnn : ∀ x, 0 ≤ g x) :
    ∑ T ∈ A, ∫ x in interior T.closedInterior, g x ≤ ∫ x in S, g x := by
  have hg_S : IntegrableOn g S volume := hg.mono_set hSΩ
  have hdisj : (A : Set MeshSimplex[d]).PairwiseDisjoint fun T ↦ interior T.closedInterior :=
    fun T₁ hT₁ T₂ hT₂ hne ↦ hmesh.disjoint_interior (hA hT₁) (hA hT₂) hne
  rw [← MeasureTheory.integral_biUnion_finset A (fun _ _ ↦ isOpen_interior.measurableSet) hdisj
    fun T hT ↦ hg_S.mono_set (hsub T hT)]
  exact setIntegral_mono_set hg_S (ae_of_all _ hnn)
    (Filter.Eventually.of_forall fun _ hx ↦ Set.iUnion₂_subset hsub hx)

omit [NeZero d] in
private lemma w1p_gradient_ae_eq_gradient_of_contDiffOn (T : MeshSimplex[d])
    (w : TauCeti.W1p volume (simplexOpen T) 2) {f : Euc[d] → ℝ}
    (hf_cd : ContDiffOn ℝ 1 f (simplexOpen T))
    (hw_ae : (TauCeti.W1p.value w : Euc[d] → ℝ) =ᵐ[volume.restrict (simplexOpen T)] f) :
    (TauCeti.W1p.gradient w : Euc[d] → Euc[d])
      =ᵐ[volume.restrict (simplexOpen T)] gradient f := by
  have hweak := (TauCeti.W1p.hasWeakFDerivOn w).ae_eq
    ((TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hf_cd).congr_ae hw_ae.symm)
  filter_upwards [hweak] with x hx
  have hx' : (InnerProductSpace.toDual ℝ Euc[d]) (TauCeti.W1p.gradient w x) =
      (InnerProductSpace.toDual ℝ Euc[d]) (gradient f x) := by
    ext y; simpa using congrArg (fun L : Euc[d] →L[ℝ] ℝ ↦ L y) hx
  exact (InnerProductSpace.toDual ℝ Euc[d]).injective hx'

omit [NeZero d] in
private lemma setIntegral_norm_sub_sq_le_two {s : Set Euc[d]} (hs : MeasurableSet s)
    {f g h : Euc[d] → Euc[d]}
    (hf : MemLp f 2 (volume.restrict s)) (hg : MemLp g 2 (volume.restrict s))
    (hh : MemLp h 2 (volume.restrict s)) :
    ∫ x in s, ‖f x - h x‖ ^ 2 ≤
      2 * (∫ x in s, ‖f x - g x‖ ^ 2) + 2 * (∫ x in s, ‖g x - h x‖ ^ 2) := by
  have h0 : IntegrableOn (fun x ↦ ‖f x - h x‖ ^ 2) s volume := (hf.sub hh).norm.integrable_sq
  have h1 : IntegrableOn (fun x ↦ ‖f x - g x‖ ^ 2) s volume := (hf.sub hg).norm.integrable_sq
  have h2 : IntegrableOn (fun x ↦ ‖g x - h x‖ ^ 2) s volume := (hg.sub hh).norm.integrable_sq
  calc ∫ x in s, ‖f x - h x‖ ^ 2
      ≤ ∫ x in s, (2 * ‖f x - g x‖ ^ 2 + 2 * ‖g x - h x‖ ^ 2) := by
        refine setIntegral_mono_on h0 ((h1.const_mul 2).add (h2.const_mul 2)) hs fun x _ ↦ ?_
        have htri : ‖f x - h x‖ ≤ ‖f x - g x‖ + ‖g x - h x‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (f x - g x) (g x - h x)
        nlinarith [norm_nonneg (f x - h x), sq_nonneg (‖f x - g x‖ - ‖g x - h x‖)]
    _ = (∫ x in s, 2 * ‖f x - g x‖ ^ 2) + (∫ x in s, 2 * ‖g x - h x‖ ^ 2) :=
        integral_add (h1.const_mul 2) (h2.const_mul 2)
    _ = 2 * (∫ x in s, ‖f x - g x‖ ^ 2) + 2 * (∫ x in s, ‖g x - h x‖ ^ 2) := by
        rw [integral_const_mul, integral_const_mul]

omit [NeZero d] in
private lemma setIntegral_norm_sub_sq_le_three {s : Set Euc[d]} (hs : MeasurableSet s)
    {f g k h : Euc[d] → Euc[d]}
    (hf : MemLp f 2 (volume.restrict s)) (hg : MemLp g 2 (volume.restrict s))
    (hk : MemLp k 2 (volume.restrict s)) (hh : MemLp h 2 (volume.restrict s)) :
    ∫ x in s, ‖f x - h x‖ ^ 2 ≤
      3 * (∫ x in s, ‖f x - g x‖ ^ 2) + 3 * (∫ x in s, ‖g x - k x‖ ^ 2) +
        3 * (∫ x in s, ‖k x - h x‖ ^ 2) := by
  have h0 : IntegrableOn (fun x ↦ ‖f x - h x‖ ^ 2) s volume := (hf.sub hh).norm.integrable_sq
  have h1 : IntegrableOn (fun x ↦ ‖f x - g x‖ ^ 2) s volume := (hf.sub hg).norm.integrable_sq
  have h2 : IntegrableOn (fun x ↦ ‖g x - k x‖ ^ 2) s volume := (hg.sub hk).norm.integrable_sq
  have h3 : IntegrableOn (fun x ↦ ‖k x - h x‖ ^ 2) s volume := (hk.sub hh).norm.integrable_sq
  have h12 : IntegrableOn (fun x ↦ 3 * ‖f x - g x‖ ^ 2 + 3 * ‖g x - k x‖ ^ 2) s volume :=
    (h1.const_mul 3).add (h2.const_mul 3)
  calc ∫ x in s, ‖f x - h x‖ ^ 2
      ≤ ∫ x in s, (3 * ‖f x - g x‖ ^ 2 + 3 * ‖g x - k x‖ ^ 2 +
          3 * ‖k x - h x‖ ^ 2) := by
        refine setIntegral_mono_on h0 (h12.add (h3.const_mul 3)) hs fun x _ ↦ ?_
        have htri : ‖f x - h x‖ ≤ ‖f x - g x‖ + ‖g x - k x‖ + ‖k x - h x‖ := by
          have h12' : ‖f x - h x‖ ≤ ‖f x - g x‖ + ‖g x - h x‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (f x - g x) (g x - h x)
          have h23 : ‖g x - h x‖ ≤ ‖g x - k x‖ + ‖k x - h x‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (g x - k x) (k x - h x)
          linarith
        nlinarith [norm_nonneg (f x - h x), sq_nonneg (‖f x - g x‖ - ‖g x - k x‖),
          sq_nonneg (‖g x - k x‖ - ‖k x - h x‖),
          sq_nonneg (‖k x - h x‖ - ‖f x - g x‖)]
    _ = (∫ x in s, (3 * ‖f x - g x‖ ^ 2 + 3 * ‖g x - k x‖ ^ 2)) +
          (∫ x in s, 3 * ‖k x - h x‖ ^ 2) := integral_add h12 (h3.const_mul 3)
    _ = ((∫ x in s, 3 * ‖f x - g x‖ ^ 2) + (∫ x in s, 3 * ‖g x - k x‖ ^ 2)) +
          (∫ x in s, 3 * ‖k x - h x‖ ^ 2) := by
        rw [integral_add (h1.const_mul 3) (h2.const_mul 3)]
    _ = 3 * (∫ x in s, ‖f x - g x‖ ^ 2) + 3 * (∫ x in s, ‖g x - k x‖ ^ 2) +
          3 * (∫ x in s, ‖k x - h x‖ ^ 2) := by
        rw [integral_const_mul, integral_const_mul, integral_const_mul]

private lemma simplexL2Proj_w1p_diff_sq_le {Ω : Set Euc[d]} (hΩ_open : IsOpen Ω)
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (p : ℕ) {v : Euc[d] → ℝ} (u w_j : TauCeti.W1p volume ⟨Ω, hΩ_open⟩ 2)
    (hu_ae : (TauCeti.W1p.value u : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] v)
    (C_h1 : ℝ)
    (hh1 : ∀ (T : MeshSimplex[d]), IsShapeRegularSimplex T σ →
      ∀ (u : TauCeti.W1p volume (simplexOpens T) 2),
        Real.sqrt (∫ x in T.closedInterior,
          ‖fderiv ℝ (simplexL2Proj T p (TauCeti.W1p.value u : Euc[d] → ℝ)).1 x‖ ^ 2) ≤
          C_h1 * ‖TauCeti.W1p.gradient u‖)
    (T : {S // S ∈ mesh}) :
    ∫ x in interior T.1.closedInterior,
      ‖gradient (simplexL2Proj T.1 p (TauCeti.W1p.value
          (TauCeti.W1p.restrictL (simplexOpen_le_domain hmesh T.2) w_j) : Euc[d] → ℝ)).1 x -
        gradient (simplexL2Proj T.1 p v).1 x‖ ^ 2 ≤
      C_h1 ^ 2 * ∫ x in interior T.1.closedInterior,
        ‖TauCeti.W1p.gradient (w_j - u) x‖ ^ 2 := by
  have hT_opens_le : simplexOpens T.1 ≤ (⟨Ω, hΩ_open⟩ : Opens Euc[d]) := by
    intro x hx
    exact hmesh.interior_subset T.2 (by rwa [← SetLike.mem_coe, coe_simplexOpens] at hx)
  have hcoe : (simplexOpens T.1 : Set Euc[d]) = (simplexOpen T.1 : Set Euc[d]) := by
    rw [coe_simplexOpens, coe_simplexOpen]
  let w_loc := TauCeti.W1p.restrictL (simplexOpen_le_domain hmesh T.2) w_j
  let w_opens : TauCeti.W1p volume (simplexOpens T.1) 2 := TauCeti.W1p.restrictL hT_opens_le w_j
  let u_opens : TauCeti.W1p volume (simplexOpens T.1) 2 := TauCeti.W1p.restrictL hT_opens_le u
  have hval_u : (TauCeti.W1p.value u_opens : Euc[d] → ℝ)
      =ᵐ[volume.restrict (simplexOpen T.1)] v := by
    have h1 := (TauCeti.W1p.value_restrictL_ae hT_opens_le u).trans
      (ae_restrict_of_ae_restrict_of_subset hT_opens_le hu_ae)
    rwa [← hcoe]
  have hval_w_eq : (TauCeti.W1p.value w_opens : Euc[d] → ℝ)
      =ᵐ[volume.restrict (simplexOpen T.1)]
        (TauCeti.W1p.value w_loc : Euc[d] → ℝ) := by
    have hwa : (TauCeti.W1p.value w_opens : Euc[d] → ℝ)
        =ᵐ[volume.restrict (simplexOpen T.1)]
          (TauCeti.W1p.value w_j : Euc[d] → ℝ) := by
      rw [← hcoe]; exact TauCeti.W1p.value_restrictL_ae hT_opens_le w_j
    have hwb : (TauCeti.W1p.value w_loc : Euc[d] → ℝ)
        =ᵐ[volume.restrict (simplexOpen T.1)]
          (TauCeti.W1p.value w_j : Euc[d] → ℝ) :=
      TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain hmesh T.2) w_j
    exact hwa.trans hwb.symm
  have : IsFiniteMeasure (volume.restrict T.1.closedInterior) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_closedInterior T.1).measure_lt_top⟩
  have h_eq_m : volume.restrict (simplexOpens T.1 : Set Euc[d]) =
      volume.restrict T.1.closedInterior :=
    Measure.restrict_congr_set (ae_eq_volume_simplexOpens T.1)
  have hw_mem : IntegrableOn (TauCeti.W1p.value w_opens : Euc[d] → ℝ)
      T.1.closedInterior volume :=
    ((Lp.memLp (TauCeti.W1p.value w_opens)).mono_measure h_eq_m.symm.le).integrable one_le_two
  have hu_mem : IntegrableOn (TauCeti.W1p.value u_opens : Euc[d] → ℝ)
      T.1.closedInterior volume :=
    ((Lp.memLp (TauCeti.W1p.value u_opens)).mono_measure h_eq_m.symm.le).integrable one_le_two
  have hdiff_ae : (TauCeti.W1p.value (w_opens - u_opens) : Euc[d] → ℝ)
      =ᵐ[volume.restrict (simplexOpen T.1)]
      fun y ↦ (TauCeti.W1p.value w_opens : Euc[d] → ℝ) y -
        (TauCeti.W1p.value u_opens : Euc[d] → ℝ) y := by
    have h1 := TauCeti.W1p.value_sub_ae w_opens u_opens
    rwa [← hcoe]
  have hw_proj_eq : simplexL2Proj T.1 p (TauCeti.W1p.value w_loc : Euc[d] → ℝ) =
      simplexL2Proj T.1 p (TauCeti.W1p.value w_opens : Euc[d] → ℝ) :=
    (simplexL2Proj_congr_ae T.1 p hval_w_eq).symm
  have hproj_diff : simplexL2Proj T.1 p (TauCeti.W1p.value w_loc : Euc[d] → ℝ) -
      simplexL2Proj T.1 p v =
      simplexL2Proj T.1 p (TauCeti.W1p.value (w_opens - u_opens) : Euc[d] → ℝ) := by
    rw [hw_proj_eq, (simplexL2Proj_congr_ae T.1 p hval_u).symm,
      simplexL2Proj_sub T.1 p hw_mem hu_mem]
    exact (simplexL2Proj_congr_ae T.1 p hdiff_ae).symm
  let qd := simplexL2Proj T.1 p (TauCeti.W1p.value (w_opens - u_opens) : Euc[d] → ℝ)
  have hstab := hh1 T.1 (hmesh.isShapeRegularSimplex T.2) (w_opens - u_opens)
  have hstab_sq : ∫ x in T.1.closedInterior, ‖fderiv ℝ qd.1 x‖ ^ 2 ≤
      C_h1 ^ 2 * ‖TauCeti.W1p.gradient (w_opens - u_opens)‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hstab 2
    rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), mul_pow] at hsq
  have hgrad_norm : ‖TauCeti.W1p.gradient (w_opens - u_opens)‖ ^ 2 =
      ∫ x in interior T.1.closedInterior, ‖TauCeti.W1p.gradient (w_j - u) x‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    trans ∫ x in (simplexOpens T.1 : Set Euc[d]), ‖TauCeti.W1p.gradient (w_j - u) x‖ ^ 2
    · refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient w_opens) (TauCeti.W1p.gradient u_opens),
        TauCeti.W1p.gradient_restrictL_ae hT_opens_le w_j,
        TauCeti.W1p.gradient_restrictL_ae hT_opens_le u,
        ae_restrict_of_ae_restrict_of_subset hT_opens_le
          (Lp.coeFn_sub (TauCeti.W1p.gradient w_j) (TauCeti.W1p.gradient u))]
        with x hsub h1 h2 h3
      dsimp only [w_opens, u_opens]
      rw [TauCeti.W1p.gradient_sub, hsub, Pi.sub_apply, h1, h2,
        TauCeti.W1p.gradient_sub w_j u, h3, Pi.sub_apply]
    · rw [coe_simplexOpens T.1]
  have hdiff_grad : ∀ x,
      ‖gradient (simplexL2Proj T.1 p (TauCeti.W1p.value w_loc : Euc[d] → ℝ)).1 x -
        gradient (simplexL2Proj T.1 p v).1 x‖ ^ 2 = ‖fderiv ℝ qd.1 x‖ ^ 2 := fun x ↦ by
    have hsub_g :
        gradient (simplexL2Proj T.1 p (TauCeti.W1p.value w_loc : Euc[d] → ℝ)).1 x -
          gradient (simplexL2Proj T.1 p v).1 x = gradient qd.1 x := by
      have h1 := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (simplexL2Proj T.1 p (TauCeti.W1p.value w_loc : Euc[d] → ℝ)).2).1 x
      have h2 := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (simplexL2Proj T.1 p v).2).1 x
      have hq : qd.1 = fun y ↦
          (simplexL2Proj T.1 p (TauCeti.W1p.value w_loc : Euc[d] → ℝ)).1 y -
            (simplexL2Proj T.1 p v).1 y := funext fun y ↦
        congrArg (fun z : Module.polyFunSubmodule Euc[d] p ↦ z.1 y) hproj_diff.symm
      dsimp only [gradient]
      rw [hq, show (fun y ↦
          (simplexL2Proj T.1 p (TauCeti.W1p.value w_loc : Euc[d] → ℝ)).1 y -
            (simplexL2Proj T.1 p v).1 y) =
          (simplexL2Proj T.1 p (TauCeti.W1p.value w_loc : Euc[d] → ℝ)).1 -
            (simplexL2Proj T.1 p v).1 from rfl,
        fderiv_sub h1 h2, map_sub]
    rw [hsub_g, TauCeti.norm_gradient_eq_norm_fderiv]
  have hmono : ∫ x in interior T.1.closedInterior, ‖fderiv ℝ qd.1 x‖ ^ 2 ≤
      ∫ x in T.1.closedInterior, ‖fderiv ℝ qd.1 x‖ ^ 2 :=
    setIntegral_mono_set
      (((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        qd.2).2.norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedInterior T.1))
      (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Filter.Eventually.of_forall fun _ hx ↦ interior_subset hx)
  calc ∫ x in interior T.1.closedInterior,
          ‖gradient (simplexL2Proj T.1 p (TauCeti.W1p.value w_loc : Euc[d] → ℝ)).1 x -
            gradient (simplexL2Proj T.1 p v).1 x‖ ^ 2
      = ∫ x in interior T.1.closedInterior, ‖fderiv ℝ qd.1 x‖ ^ 2 := by simp_rw [hdiff_grad]
    _ ≤ ∫ x in T.1.closedInterior, ‖fderiv ℝ qd.1 x‖ ^ 2 := hmono
    _ ≤ C_h1 ^ 2 * ‖TauCeti.W1p.gradient (w_opens - u_opens)‖ ^ 2 := hstab_sq
    _ = C_h1 ^ 2 * ∫ x in interior T.1.closedInterior,
          ‖TauCeti.W1p.gradient (w_j - u) x‖ ^ 2 := by rw [hgrad_norm]

private lemma optimalCandidate_h1_levelset_tail_lt {p : ℕ} {Ω : Set Euc[d]}
    (hΩ_open : IsOpen Ω) (σ : ℝ) {a b : ℝ} {v : Euc[d] → ℝ}
    (hv_cont : ContinuousOn v (closure Ω))
    (hv_bdd : ∀ x ∈ closure Ω, v x ∈ Set.Icc a b)
    (u : TauCeti.W1p volume ⟨Ω, hΩ_open⟩ 2)
    (hu_ae : (TauCeti.W1p.value u : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] v)
    (C_h1 : ℝ) (hCh1 : C_h1 > 0)
    (hh1 : ∀ (T : MeshSimplex[d]), IsShapeRegularSimplex T σ →
      ∀ (u : TauCeti.W1p volume (simplexOpens T) 2),
        Real.sqrt (∫ x in T.closedInterior,
          ‖fderiv ℝ (simplexL2Proj T p (TauCeti.W1p.value u : Euc[d] → ℝ)).1 x‖ ^ 2) ≤
          C_h1 * ‖TauCeti.W1p.gradient u‖)
    (C_proj : ℝ) (hCproj : C_proj > 0)
    (hproj : ∀ (T : MeshSimplex[d]) {f : Euc[d] → ℝ} {M : ℝ}, 0 ≤ M →
      IntegrableOn f T.closedInterior volume → (∀ x ∈ T.closedInterior, |f x| ≤ M) →
      supNormOn T.closedInterior (simplexL2Proj T p f).1 ≤ C_proj * M)
    {ε : ℝ} (hε : 0 < ε) (N_lvl : ℕ)
    (B : ℕ → Set Euc[d])
    (hB_def : B = fun n ↦ {x ∈ Ω | v x < a + 1 / ((n + 1 : ℕ) : ℝ) ∨
      b - 1 / ((n + 1 : ℕ) : ℝ) < v x})
    (hB_meas : ∀ n, MeasurableSet (B n))
    (hB_bound : ∫ x in B N_lvl, ‖TauCeti.W1p.gradient u x‖ ^ 2 < ε ^ 2 / (8 * C_h1 ^ 2))
    (δ_uc : ℝ)
    (h_unif : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, dist x y < δ_uc →
      dist (v x) (v y) < (1 / ((N_lvl + 1 : ℕ) : ℝ)) / (2 * (1 + C_proj) + 2))
    {mesh : Finset MeshSimplex[d]} {Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (hdiam : simplexMeshDiam mesh < δ_uc) :
    ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
      ‖gradient (simplexL2Proj T.1 p v).1 x -
        (optimalCandidate hmesh p a b v).cellGrad T x‖ ^ 2 < ε ^ 2 / 4 := by
  let g_grad : Euc[d] → ℝ := fun x ↦ ‖TauCeti.W1p.gradient u x‖ ^ 2
  have hg_int : IntegrableOn g_grad Ω volume :=
    (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq
  let η_M : ℝ := 1 / ((N_lvl + 1 : ℕ) : ℝ)
  have hηM : 0 < η_M := by positivity
  let η_uc : ℝ := η_M / (2 * (1 + C_proj) + 2)
  have hη_uc : 0 < η_uc := by positivity
  let vTilde := fun T : {S // S ∈ mesh} ↦ (simplexL2Proj T.1 p v).1
  let opt := optimalCandidate hmesh p a b v
  let P_lt : MeshSimplex[d] → Prop := fun T ↦ thetaCell T p a b v < 1
  classical
  let A_lt : Finset MeshSimplex[d] := mesh.filter P_lt
  have hcell_zero : ∀ T : {S // S ∈ mesh}, ¬ P_lt T.1 →
      ∫ x in interior T.1.closedInterior,
        ‖gradient (vTilde T) x - opt.cellGrad T x‖ ^ 2 = 0 :=
    fun T hnot ↦ by
      have hθ : thetaCell T.1 p a b v = 1 :=
        le_antisymm (thetaCell_le_one T.1 p a b v) (not_lt.mp hnot)
      have heq : (opt.cellPoly T : Euc[d] → ℝ) = vTilde T := by
        ext x
        rw [optimalCandidate_cellPoly, optimalCandidateCellPoly_apply, hθ, one_mul]
        ring
      have hgr : opt.cellGrad T = gradient (vTilde T) := by
        change gradient (opt.cellPoly T : Euc[d] → ℝ) = gradient (vTilde T)
        rw [heq]
      simp [hgr]
  have hcell_lt : ∀ T ∈ A_lt, ∫ x in interior T.closedInterior,
      ‖gradient (simplexL2Proj T p v).1 x -
        gradient (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x‖ ^ 2 ≤
      C_h1 ^ 2 * ∫ x in interior T.closedInterior, g_grad x := fun T hT ↦ by
    have hTm := (Finset.mem_filter.mp hT).1
    have _hθ0 := thetaCell_nonneg T p
      ((hv_cont.mono (hmesh.closedInterior_subset_closure hTm)).integrableOn_compact
        (isCompact_closedInterior T))
      fun x hx ↦ hv_bdd x (hmesh.closedInterior_subset_closure hTm hx)
    have hθ1 := thetaCell_le_one T p a b v
    have hdiff_grad : ∀ x, ‖gradient (simplexL2Proj T p v).1 x -
          gradient (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x‖ ^ 2 ≤
        ‖fderiv ℝ (simplexL2Proj T p v).1 x‖ ^ 2 := fun x ↦ by
      have hdiff_fn : (fun y ↦ (simplexL2Proj T p v).1 y -
          (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) y) =
          fun y ↦ (1 - thetaCell T p a b v) * (simplexL2Proj T p v).1 y -
            (1 - thetaCell T p a b v) * cellMeanValue T v := by
        ext y; rw [optimalCandidateCellPoly_apply]; ring
      have hfd1 := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (simplexL2Proj T p v).2).1 x
      have hfd2 := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (optimalCandidateCellPoly T p a b v).2).1 x
      have hgrad_eq : gradient (simplexL2Proj T p v).1 x -
          gradient (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x =
          (1 - thetaCell T p a b v) • gradient (simplexL2Proj T p v).1 x := by
        have hsub_f : fderiv ℝ (fun y ↦ (simplexL2Proj T p v).1 y -
            (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) y) x =
            fderiv ℝ (simplexL2Proj T p v).1 x -
            fderiv ℝ (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x := by
          rw [show (fun y ↦ (simplexL2Proj T p v).1 y -
              (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) y) =
              (simplexL2Proj T p v).1 -
              (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) from rfl,
            fderiv_sub hfd1 hfd2]
        have hsmul_f : fderiv ℝ (fun y ↦ (1 - thetaCell T p a b v) *
            (simplexL2Proj T p v).1 y -
            (1 - thetaCell T p a b v) * cellMeanValue T v) x =
            (1 - thetaCell T p a b v) • fderiv ℝ (simplexL2Proj T p v).1 x := by
          rw [show (fun y ↦ (1 - thetaCell T p a b v) * (simplexL2Proj T p v).1 y -
              (1 - thetaCell T p a b v) * cellMeanValue T v) =
              ((1 - thetaCell T p a b v) • (simplexL2Proj T p v).1) -
              fun _ ↦ (1 - thetaCell T p a b v) * cellMeanValue T v from rfl,
            fderiv_sub (hfd1.const_smul _) (differentiableAt_const _), fderiv_const_apply, sub_zero,
            (hfd1.hasFDerivAt.const_smul (1 - thetaCell T p a b v)).fderiv]
        dsimp only [gradient]
        rw [← map_sub, ← hsub_f, hdiff_fn, hsmul_f, map_smul]
      rw [hgrad_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hθ1),
        TauCeti.norm_gradient_eq_norm_fderiv]
      have h1θ : (1 - thetaCell T p a b v) * ‖fderiv ℝ (simplexL2Proj T p v).1 x‖ ≤
          1 * ‖fderiv ℝ (simplexL2Proj T p v).1 x‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      rw [one_mul] at h1θ
      exact pow_le_pow_left₀ (by positivity) h1θ 2
    have hT_opens_le : simplexOpens T ≤ (⟨Ω, hΩ_open⟩ : Opens Euc[d]) := by
      intro x hx
      exact hmesh.interior_subset hTm (by rwa [← SetLike.mem_coe, coe_simplexOpens] at hx)
    let u_opens : TauCeti.W1p volume (simplexOpens T) 2 := TauCeti.W1p.restrictL hT_opens_le u
    have hval_u : (TauCeti.W1p.value u_opens : Euc[d] → ℝ)
        =ᵐ[volume.restrict (simplexOpen T)] v := by
      have h1 := (TauCeti.W1p.value_restrictL_ae hT_opens_le u).trans
        (ae_restrict_of_ae_restrict_of_subset hT_opens_le hu_ae)
      have hvol : volume.restrict (simplexOpen T : Set Euc[d]) =
          volume.restrict (simplexOpens T : Set Euc[d]) := by
        rw [coe_simplexOpen, coe_simplexOpens]
      rwa [hvol]
    have hproj_u : simplexL2Proj T p v =
        simplexL2Proj T p (TauCeti.W1p.value u_opens : Euc[d] → ℝ) :=
      (simplexL2Proj_congr_ae T p hval_u).symm
    have hstab := hh1 T (hmesh.isShapeRegularSimplex hTm) u_opens
    have hstab_sq : ∫ x in T.closedInterior, ‖fderiv ℝ (simplexL2Proj T p v).1 x‖ ^ 2 ≤
        C_h1 ^ 2 * ‖TauCeti.W1p.gradient u_opens‖ ^ 2 := by
      rw [hproj_u]
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hstab 2
      rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), mul_pow] at hsq
    have hgrad_eq : ‖TauCeti.W1p.gradient u_opens‖ ^ 2 =
        ∫ x in interior T.closedInterior, g_grad x := by
      rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      trans ∫ x in (simplexOpens T : Set Euc[d]), g_grad x
      · refine integral_congr_ae ?_
        filter_upwards [TauCeti.W1p.gradient_restrictL_ae hT_opens_le u] with x hx
        dsimp only [g_grad, u_opens]; rw [hx]
      · rw [coe_simplexOpens T]
    have hint1 : IntegrableOn (fun x ↦ ‖gradient (simplexL2Proj T p v).1 x -
          gradient (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x‖ ^ 2)
        (interior T.closedInterior) volume := by
      rw [← coe_simplexOpen T]
      exact ((memLp_polyGrad_simplexOpen T (simplexL2Proj T p v)).sub
        (memLp_polyGrad_simplexOpen T (optimalCandidateCellPoly T p a b v))).norm.integrable_sq
    have hint2 : IntegrableOn (fun x ↦ ‖fderiv ℝ (simplexL2Proj T p v).1 x‖ ^ 2)
        T.closedInterior volume :=
      ((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
        (simplexL2Proj T p v).2).2.norm.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedInterior T)
    calc ∫ x in interior T.closedInterior, ‖gradient (simplexL2Proj T p v).1 x -
            gradient (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x‖ ^ 2
        ≤ ∫ x in interior T.closedInterior, ‖fderiv ℝ (simplexL2Proj T p v).1 x‖ ^ 2 :=
          setIntegral_mono_on hint1 (hint2.mono_set interior_subset) isOpen_interior.measurableSet
            fun x _ ↦ hdiff_grad x
      _ ≤ ∫ x in T.closedInterior, ‖fderiv ℝ (simplexL2Proj T p v).1 x‖ ^ 2 :=
          setIntegral_mono_set hint2 (ae_of_all _ fun _ ↦ sq_nonneg _)
            (Filter.Eventually.of_forall fun _ hx ↦ interior_subset hx)
      _ ≤ C_h1 ^ 2 * ‖TauCeti.W1p.gradient u_opens‖ ^ 2 := hstab_sq
      _ = C_h1 ^ 2 * ∫ x in interior T.closedInterior, g_grad x := by rw [hgrad_eq]
  have h_sub_B : ∀ T ∈ A_lt, interior T.closedInterior ⊆ B N_lvl := fun T hT x hx ↦ by
    have hTm := (Finset.mem_filter.mp hT).1
    have hθlt : thetaCell T p a b v < 1 := (Finset.mem_filter.mp hT).2
    have hT_sub := hmesh.closedInterior_subset_closure hTm
    have hv_cont_T : ContinuousOn v T.closedInterior := hv_cont.mono hT_sub
    have hv_int_T : IntegrableOn v T.closedInterior volume :=
      hv_cont_T.integrableOn_compact (isCompact_closedInterior T)
    have hT_diam : Metric.diam T.closedInterior < δ_uc :=
      (FiniteElement.le_simplexMeshDiam hTm).trans_lt hdiam
    let x₀ : Euc[d] := T.points 0
    have hx₀ : x₀ ∈ T.closedInterior := T.point_mem_closedInterior 0
    have hdiff_bdd : ∀ y ∈ T.closedInterior, |v y - v x₀| ≤ η_uc := fun y hy ↦
      (h_unif y (hT_sub hy) x₀ (hT_sub hx₀)
        ((Metric.dist_le_diam_of_mem (isBounded_closedInterior T) hy hx₀).trans_lt hT_diam)).le
    have hvc_int : IntegrableOn (fun y ↦ v y - v x₀) T.closedInterior volume :=
      (hv_cont_T.sub continuousOn_const).integrableOn_compact (isCompact_closedInterior T)
    have hproj_b := hproj T hη_uc.le hvc_int hdiff_bdd
    have hbdd_p : BddAbove ((fun y ↦ |(simplexL2Proj T p (fun z ↦ v z - v x₀)).1 y|) ''
        T.closedInterior) :=
      ((isCompact_closedInterior T).image
        (continuous_simplexL2Proj T p (fun z ↦ v z - v x₀)).abs).bddAbove
    have herr_pt : ∀ y ∈ T.closedInterior, |v y - (simplexL2Proj T p v).1 y| ≤
        (1 + C_proj) * η_uc := fun y hy ↦ by
      have hps := congrArg (fun q : Module.polyFunSubmodule Euc[d] p ↦ q.1 y)
        (simplexL2Proj_sub_poly T p hv_int_T (const_mem_polyFunSubmodule p (v x₀)))
      change (simplexL2Proj T p v).1 y - v x₀ =
        (simplexL2Proj T p (fun z ↦ v z - v x₀)).1 y at hps
      calc |v y - (simplexL2Proj T p v).1 y|
          = |(v y - v x₀) - (simplexL2Proj T p (fun z ↦ v z - v x₀)).1 y| := by
            congr 1; linarith
        _ ≤ |v y - v x₀| + |(simplexL2Proj T p (fun z ↦ v z - v x₀)).1 y| := abs_sub _ _
        _ ≤ η_uc + C_proj * η_uc := add_le_add (hdiff_bdd y hy)
            ((abs_apply_le_supNormOn hbdd_p hy).trans hproj_b)
        _ = (1 + C_proj) * η_uc := by ring
    have hη_bound : (1 + C_proj + 1) * η_uc < η_M := by
      dsimp only [η_uc]
      have hpos : 0 < 2 * (1 + C_proj) + 2 := by positivity
      rw [mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith [hCproj, hηM]
    rw [hB_def]
    refine ⟨hmesh.interior_subset hTm hx, ?_⟩
    rcases thetaCell_lt_one_imp T p hθlt with hbM | hm_a
    · obtain ⟨y₀, hy₀_mem, hy₀_max⟩ := (isCompact_closedInterior T).exists_isMaxOn
        (nonempty_closedInterior T) (continuous_simplexL2Proj T p v).continuousOn
      have hy₀_gt : b < (simplexL2Proj T p v).1 y₀ := by
        have hs : sSup ((simplexL2Proj T p v).1 '' T.closedInterior) ≤
            (simplexL2Proj T p v).1 y₀ :=
          csSup_le ((nonempty_closedInterior T).image _)
            fun _ ⟨z, hz, hzy⟩ ↦ hzy ▸ hy₀_max hz
        exact hbM.trans_le hs
      have hy_dist : |v x - v y₀| ≤ η_uc :=
        (h_unif x (hT_sub (interior_subset hx)) y₀ (hT_sub hy₀_mem)
          ((Metric.dist_le_diam_of_mem (isBounded_closedInterior T) (interior_subset hx)
            hy₀_mem).trans_lt hT_diam)).le
      have hy₀_err := (abs_sub_le_iff.mp (herr_pt y₀ hy₀_mem)).2
      have hxy₀ := (abs_sub_le_iff.mp hy_dist).2
      exact Or.inr (by linarith)
    · obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := (isCompact_closedInterior T).exists_isMinOn
        (nonempty_closedInterior T) (continuous_simplexL2Proj T p v).continuousOn
      have hy₀_lt : (simplexL2Proj T p v).1 y₀ < a := by
        have hs : (simplexL2Proj T p v).1 y₀ ≤
            sInf ((simplexL2Proj T p v).1 '' T.closedInterior) :=
          le_csInf ((nonempty_closedInterior T).image _)
            fun _ ⟨z, hz, hzy⟩ ↦ hzy ▸ hy₀_min hz
        exact hs.trans_lt hm_a
      have hy_dist : |v x - v y₀| ≤ η_uc :=
        (h_unif x (hT_sub (interior_subset hx)) y₀ (hT_sub hy₀_mem)
          ((Metric.dist_le_diam_of_mem (isBounded_closedInterior T) (interior_subset hx)
            hy₀_mem).trans_lt hT_diam)).le
      have hy₀_err := (abs_sub_le_iff.mp (herr_pt y₀ hy₀_mem)).1
      have hxy₀ := (abs_sub_le_iff.mp hy_dist).1
      exact Or.inl (by linarith)
  let F₂ : MeshSimplex[d] → ℝ := fun T ↦ ∫ x in interior T.closedInterior,
    ‖gradient (simplexL2Proj T p v).1 x -
      gradient (optimalCandidateCellPoly T p a b v : Euc[d] → ℝ) x‖ ^ 2
  have hsum_eq : ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        ‖gradient (vTilde T) x - opt.cellGrad T x‖ ^ 2 = ∑ T ∈ A_lt, F₂ T := by
    have h1 : ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
          ‖gradient (vTilde T) x - opt.cellGrad T x‖ ^ 2 = ∑ T ∈ mesh, F₂ T := by
      have hcongr : ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
            ‖gradient (vTilde T) x - opt.cellGrad T x‖ ^ 2 =
          ∑ T ∈ mesh.attach, F₂ T.1 := by
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        dsimp only [F₂, vTilde, opt]
        simp_rw [BrokenDGSpace.cellGrad_def, optimalCandidate_cellPoly]
      rw [hcongr, Finset.sum_attach mesh F₂]
    have h2 : ∑ T ∈ mesh.filter (fun T ↦ ¬ P_lt T), F₂ T = 0 := by
      refine Finset.sum_eq_zero fun T hT ↦ ?_
      have hTm := (Finset.mem_filter.mp hT).1
      have hnot := (Finset.mem_filter.mp hT).2
      simpa only [F₂, vTilde, opt, BrokenDGSpace.cellGrad_def, optimalCandidate_cellPoly] using
        hcell_zero ⟨T, hTm⟩ hnot
    rw [h1, ← Finset.sum_filter_add_sum_filter_not mesh P_lt F₂, h2, add_zero]
  rw [hsum_eq]
  have h_sub_B_dom : B N_lvl ⊆ Ω := fun _ hx ↦ (hB_def ▸ hx).1
  calc ∑ T ∈ A_lt, F₂ T
      ≤ ∑ T ∈ A_lt, C_h1 ^ 2 * ∫ x in interior T.closedInterior, g_grad x :=
        Finset.sum_le_sum hcell_lt
    _ = C_h1 ^ 2 * ∑ T ∈ A_lt, ∫ x in interior T.closedInterior, g_grad x :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ C_h1 ^ 2 * ∫ x in B N_lvl, g_grad x := by
        gcongr
        exact sum_interior_setIntegral_le hmesh A_lt (Finset.filter_subset _ _) (hB_meas N_lvl)
          h_sub_B_dom h_sub_B hg_int (fun _ ↦ sq_nonneg _)
    _ < C_h1 ^ 2 * (ε ^ 2 / (8 * C_h1 ^ 2)) := by gcongr
    _ = ε ^ 2 / 8 := by field_simp
    _ < ε ^ 2 / 4 := by gcongr; norm_num

private lemma optimalCandidate_h1_smooth_proj_lt {p : ℕ} (hp : 1 ≤ p) {Ω : Set Euc[d]}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω) (σ : ℝ)
    (C_h1 : ℝ) (hCh1 : C_h1 > 0)
    (hh1 : ∀ (T : MeshSimplex[d]), IsShapeRegularSimplex T σ →
      ∀ (u : TauCeti.W1p volume (simplexOpens T) 2),
        Real.sqrt (∫ x in T.closedInterior,
          ‖fderiv ℝ (simplexL2Proj T p (TauCeti.W1p.value u : Euc[d] → ℝ)).1 x‖ ^ 2) ≤
          C_h1 * ‖TauCeti.W1p.gradient u‖)
    (C_inv : ℝ) (hCinv : C_inv > 0)
    (hinv : ∀ (T : MeshSimplex[d]), IsShapeRegularSimplex T σ →
      ∀ {q : Euc[d] → ℝ}, q ∈ Module.polyFunSubmodule Euc[d] p →
        Real.sqrt (∫ x in T.closedInterior, ‖fderiv ℝ q x‖ ^ 2) ≤
          C_inv * (Metric.diam T.closedInterior)⁻¹ *
            Real.sqrt (∫ x in T.closedInterior, q x ^ 2))
    (C_bh : ℝ) (hCbh : C_bh > 0)
    (hbh : ∀ (T : MeshSimplex[d]), IsShapeRegularSimplex T σ →
      ∀ {f : Euc[d] → ℝ}, ContDiffOn ℝ (1 + 1 : ℕ) f T.closedInterior →
        ∃ q ∈ Module.polyFunSubmodule Euc[d] 1, ∀ m ≤ 1 + 1,
          lpNorm (iteratedFDeriv ℝ m (fun x ↦ f x - q x)) 2
              (volume.restrict (simplexOpens T)) ≤
            C_bh * (Metric.diam T.closedInterior) ^ (1 + 1 - m) *
              lpNorm (iteratedFDeriv ℝ (1 + 1) f) 2 (volume.restrict (simplexOpens T)))
    {ε : ℝ} (hε : 0 < ε)
    (w_j : TauCeti.W1p volume ⟨Ω, hΩ_open⟩ 2)
    (f_j : Euc[d] → ℝ)
    (hf_cd : ContDiffOn ℝ (⊤ : ℕ∞) f_j (⟨Ω, hΩ_open⟩ : Opens Euc[d]))
    (hw_ae : (TauCeti.W1p.value w_j : Euc[d] → ℝ)
      =ᵐ[volume.restrict (⟨Ω, hΩ_open⟩ : Opens Euc[d])] f_j)
    (M_ex : ℕ) (M_f2 : ℝ)
    (K_ex : ℕ → Set Euc[d])
    (hK_def : K_ex = fun m ↦
      closure Ω ∩ {x : Euc[d] | (1 / ((m + 1 : ℕ) : ℝ)) ≤ Metric.infDist x (Ωᶜ)})
    (hK_comp : ∀ m, IsCompact (K_ex m))
    (hK_sub : ∀ m, K_ex m ⊆ Ω)
    (hK_bound : ∫ x in Ω \ K_ex M_ex, ‖TauCeti.W1p.gradient w_j x‖ ^ 2 <
      ε ^ 2 / (144 * (1 + C_h1 ^ 2)))
    (hf_cont2 : ContinuousOn (iteratedFDeriv ℝ 2 f_j) (K_ex (2 * M_ex + 1)))
    (hM_f2 : ∀ x ∈ K_ex (2 * M_ex + 1), ‖iteratedFDeriv ℝ 2 f_j x‖ ≤ M_f2)
    (h₀ : ℝ) (hh₀ : 0 < h₀)
    (hh0_1 : h₀ ≤ 1 / (2 * ((M_ex + 1 : ℕ) : ℝ)))
    (hh0_2 : h₀ ≤ ε / Real.sqrt (72 *
      (2 * (1 + C_inv ^ 2) * C_bh ^ 2 * (max M_f2 0 ^ 2 * volume.real (closure Ω) + 1))))
    {mesh : Finset MeshSimplex[d]} {Q : ℝ} (hmesh : IsConformingMesh Ω mesh σ Q)
    (hdiam : simplexMeshDiam mesh < h₀) :
    ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
      ‖TauCeti.W1p.gradient (TauCeti.W1p.restrictL (simplexOpen_le_domain hmesh T.2) w_j) x -
        gradient (simplexL2Proj T.1 p (TauCeti.W1p.value
          (TauCeti.W1p.restrictL (simplexOpen_le_domain hmesh T.2) w_j) :
            Euc[d] → ℝ)).1 x‖ ^ 2 <
      ε ^ 2 / 36 := by
  let w_loc := fun T : {S // S ∈ mesh} ↦
    TauCeti.W1p.restrictL (simplexOpen_le_domain hmesh T.2) w_j
  let wTilde := fun T : {S // S ∈ mesh} ↦
    (simplexL2Proj T.1 p (TauCeti.W1p.value (w_loc T) : Euc[d] → ℝ)).1
  let g_w : Euc[d] → ℝ := fun x ↦ ‖TauCeti.W1p.gradient w_j x‖ ^ 2
  have hgw_int : IntegrableOn g_w Ω volume :=
    (Lp.memLp (TauCeti.W1p.gradient w_j)).norm.integrable_sq
  let M_2 : ℕ := 2 * M_ex + 1
  let C_2 : ℝ := 2 * (1 + C_inv ^ 2) * C_bh ^ 2 * (max M_f2 0 ^ 2 * volume.real (closure Ω) + 1)
  have hC2_pos : 0 < C_2 := by positivity
  let P_in : MeshSimplex[d] → Prop := fun T ↦ (T.closedInterior ∩ K_ex M_ex).Nonempty
  classical
  let A_in : Finset MeshSimplex[d] := mesh.filter P_in
  let A_out : Finset MeshSimplex[d] := mesh.filter (fun T ↦ ¬ P_in T)
  let F : MeshSimplex[d] → ℝ := fun T ↦
    if hT : T ∈ mesh then ∫ x in interior T.closedInterior,
      ‖TauCeti.W1p.gradient (w_loc ⟨T, hT⟩) x - gradient (wTilde ⟨T, hT⟩) x‖ ^ 2 else 0
  have h_out : ∑ T ∈ A_out, F T < ε ^ 2 / 72 := by
    have hcell_out : ∀ T ∈ A_out, F T ≤
        2 * (1 + C_h1 ^ 2) * ∫ x in interior T.closedInterior, g_w x := fun T hT ↦ by
      have hTm : T ∈ mesh := (Finset.mem_filter.mp hT).1
      let T' : {S // S ∈ mesh} := ⟨T, hTm⟩
      dsimp only [F]; split_ifs
      have hm1 : MemLp (TauCeti.W1p.gradient (w_loc T') : Euc[d] → Euc[d]) 2
          (volume.restrict (interior T.closedInterior)) := by
        rw [← coe_simplexOpen T]; exact Lp.memLp _
      have hm2 : MemLp (gradient (wTilde T')) 2
          (volume.restrict (interior T.closedInterior)) := by
        rw [← coe_simplexOpen T]
        exact memLp_polyGrad_simplexOpen T
          (simplexL2Proj T p (TauCeti.W1p.value (w_loc T') : Euc[d] → ℝ))
      have h2le := setIntegral_norm_sub_sq_le_two isOpen_interior.measurableSet hm1
        MemLp.zero hm2
      have hT_opens_le : simplexOpens T ≤ (⟨Ω, hΩ_open⟩ : Opens Euc[d]) := by
        intro x hx
        exact hmesh.interior_subset hTm (by rwa [← SetLike.mem_coe, coe_simplexOpens] at hx)
      have hcoe : (simplexOpens T : Set Euc[d]) = (simplexOpen T : Set Euc[d]) := by
        rw [coe_simplexOpens, coe_simplexOpen]
      let w_opens : TauCeti.W1p volume (simplexOpens T) 2 := TauCeti.W1p.restrictL hT_opens_le w_j
      have hval_w_eq : (TauCeti.W1p.value w_opens : Euc[d] → ℝ)
          =ᵐ[volume.restrict (simplexOpen T)]
            (TauCeti.W1p.value (w_loc T') : Euc[d] → ℝ) := by
        have hwa : (TauCeti.W1p.value w_opens : Euc[d] → ℝ)
            =ᵐ[volume.restrict (simplexOpen T)]
              (TauCeti.W1p.value w_j : Euc[d] → ℝ) := by
          rw [← hcoe]; exact TauCeti.W1p.value_restrictL_ae hT_opens_le w_j
        have hwb : (TauCeti.W1p.value (w_loc T') : Euc[d] → ℝ)
            =ᵐ[volume.restrict (simplexOpen T)]
              (TauCeti.W1p.value w_j : Euc[d] → ℝ) :=
          TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain hmesh hTm) w_j
        exact hwa.trans hwb.symm
      have hw_proj_eq : simplexL2Proj T p (TauCeti.W1p.value (w_loc T') : Euc[d] → ℝ) =
          simplexL2Proj T p (TauCeti.W1p.value w_opens : Euc[d] → ℝ) :=
        (simplexL2Proj_congr_ae T p hval_w_eq).symm
      have hstab := hh1 T (hmesh.isShapeRegularSimplex hTm) w_opens
      have hstab_sq : ∫ x in interior T.closedInterior, ‖gradient (wTilde T') x‖ ^ 2 ≤
          C_h1 ^ 2 * ∫ x in interior T.closedInterior, g_w x := by
        have h1 : ∫ x in interior T.closedInterior, ‖gradient (wTilde T') x‖ ^ 2 ≤
            ∫ x in T.closedInterior,
              ‖fderiv ℝ (simplexL2Proj T p (TauCeti.W1p.value w_opens : Euc[d] → ℝ)).1
                x‖ ^ 2 := by
          dsimp only [wTilde]; rw [hw_proj_eq]
          simp_rw [TauCeti.norm_gradient_eq_norm_fderiv]
          exact setIntegral_mono_set
            (((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
              (simplexL2Proj T p _).2).2.norm.pow 2).continuousOn.integrableOn_compact
              (isCompact_closedInterior T))
            (ae_of_all _ fun _ ↦ sq_nonneg _)
            (Filter.Eventually.of_forall fun _ hx ↦ interior_subset hx)
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hstab 2
        rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), mul_pow] at h2
        have hgw_eq : ‖TauCeti.W1p.gradient w_opens‖ ^ 2 =
            ∫ x in interior T.closedInterior, g_w x := by
          rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
          trans ∫ x in (simplexOpens T : Set Euc[d]), g_w x
          · refine integral_congr_ae ?_
            filter_upwards [TauCeti.W1p.gradient_restrictL_ae hT_opens_le w_j] with x hx
            dsimp only [g_w, w_opens]; rw [hx]
          · rw [coe_simplexOpens T]
        rw [hgw_eq] at h2
        exact h1.trans h2
      have hgw_loc :
          ∫ x in interior T.closedInterior, ‖TauCeti.W1p.gradient (w_loc T') x‖ ^ 2 =
          ∫ x in interior T.closedInterior, g_w x := by
        rw [← coe_simplexOpen T]
        refine integral_congr_ae ?_
        filter_upwards [TauCeti.W1p.gradient_restrictL_ae (simplexOpen_le_domain hmesh hTm)
          w_j] with x hx
        dsimp only [g_w, w_loc]; rw [hx]
      simp only [Pi.zero_apply, sub_zero, zero_sub, norm_neg] at h2le
      linarith
    calc ∑ T ∈ A_out, F T
        ≤ ∑ T ∈ A_out, 2 * (1 + C_h1 ^ 2) * ∫ x in interior T.closedInterior, g_w x :=
          Finset.sum_le_sum hcell_out
      _ = 2 * (1 + C_h1 ^ 2) * ∑ T ∈ A_out, ∫ x in interior T.closedInterior, g_w x :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (1 + C_h1 ^ 2) * ∫ x in Ω \ K_ex M_ex, g_w x := by
          gcongr
          refine sum_interior_setIntegral_le hmesh A_out (Finset.filter_subset _ _)
            (hΩ_open.measurableSet.diff (hK_comp M_ex).measurableSet) Set.sdiff_subset
            (fun T hT x hx ↦ ?_) hgw_int (fun _ ↦ sq_nonneg _)
          have hTm := (Finset.mem_filter.mp hT).1
          have hnot := (Finset.mem_filter.mp hT).2
          exact ⟨hmesh.interior_subset hTm hx,
            fun hxK ↦ hnot ⟨x, interior_subset hx, hxK⟩⟩
      _ < 2 * (1 + C_h1 ^ 2) * (ε ^ 2 / (144 * (1 + C_h1 ^ 2))) := by gcongr
      _ = ε ^ 2 / 72 := by field_simp; norm_num
  have h_in : ∑ T ∈ A_in, F T < ε ^ 2 / 72 := by
    let C_in : ℝ := 2 * (1 + C_inv ^ 2) * C_bh ^ 2 * max M_f2 0 ^ 2
    have hcell_in : ∀ T ∈ A_in, F T ≤ C_in * h₀ ^ 2 * volume.real T.closedInterior := by
      intro T hT
      have hTm : T ∈ mesh := (Finset.mem_filter.mp hT).1
      let T' : {S // S ∈ mesh} := ⟨T, hTm⟩
      dsimp only [F]; split_ifs
      have hT_diam : Metric.diam T.closedInterior < h₀ :=
        (FiniteElement.le_simplexMeshDiam hTm).trans_lt hdiam
      have hT_sub_K2 : T.closedInterior ⊆ K_ex M_2 := by
        obtain ⟨xK, hxK_T, hxK_M⟩ := (Finset.mem_filter.mp hT).2
        intro x hx
        rw [hK_def]
        refine ⟨hmesh.closedInterior_subset_closure hTm hx, ?_⟩
        have hdist : dist xK x < 1 / (2 * ((M_ex + 1 : ℕ) : ℝ)) := by
          rw [dist_comm]
          exact (Metric.dist_le_diam_of_mem (isBounded_closedInterior T) hx hxK_T).trans_lt
            (hT_diam.trans_le hh0_1)
        have hinf := Metric.infDist_le_infDist_add_dist (x := xK) (y := x) (s := Ωᶜ)
        have hK1 : (1 : ℝ) / ((M_ex + 1 : ℕ) : ℝ) ≤ Metric.infDist xK (Ωᶜ) :=
          (hK_def ▸ hxK_M).2
        have hM2_eq : (1 : ℝ) / ((M_2 + 1 : ℕ) : ℝ) =
            1 / ((M_ex + 1 : ℕ) : ℝ) - 1 / (2 * ((M_ex + 1 : ℕ) : ℝ)) := by
          have hcast : ((M_2 + 1 : ℕ) : ℝ) = 2 * ((M_ex + 1 : ℕ) : ℝ) := by
            dsimp only [M_2]; push_cast; ring
          rw [hcast]; ring
        change (1 : ℝ) / ((M_2 + 1 : ℕ) : ℝ) ≤ Metric.infDist x (Ωᶜ)
        linarith
      have hf_cd2_Ω : ContDiffOn ℝ 2 f_j Ω := hf_cd.of_le (by simp)
      have hf_cd2_T : ContDiffOn ℝ 2 f_j T.closedInterior :=
        hf_cd2_Ω.mono (hT_sub_K2.trans (hK_sub M_2))
      have hw_ae_T : (TauCeti.W1p.value (w_loc T') : Euc[d] → ℝ)
          =ᵐ[volume.restrict (simplexOpen T)] f_j :=
        (TauCeti.W1p.value_restrictL_ae (simplexOpen_le_domain hmesh hTm) w_j).trans
          (ae_restrict_of_ae_restrict_of_subset (simplexOpen_le_domain hmesh hTm) hw_ae)
      have hw_grad_ae : (TauCeti.W1p.gradient (w_loc T') : Euc[d] → Euc[d])
          =ᵐ[volume.restrict (simplexOpen T)] gradient f_j :=
        w1p_gradient_ae_eq_gradient_of_contDiffOn T (w_loc T')
          ((hf_cd2_T.of_le (by norm_num)).mono (by rw [coe_simplexOpen]; exact interior_subset))
          hw_ae_T
      have hwTilde_eq : simplexL2Proj T p (TauCeti.W1p.value (w_loc T') : Euc[d] → ℝ) =
          simplexL2Proj T p f_j :=
        simplexL2Proj_congr_ae T p hw_ae_T
      obtain ⟨q₁, hq₁_mem1, hq₁_est⟩ := hbh T (hmesh.isShapeRegularSimplex hTm) hf_cd2_T
      have hq₁_mem : q₁ ∈ Module.polyFunSubmodule Euc[d] p :=
        Module.polyFunSubmodule_mono hp hq₁_mem1
      have hf_grad_cont : ContinuousOn (gradient f_j) Ω :=
        (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp_continuousOn
          (hf_cd2_Ω.continuousOn_fderiv_of_isOpen hΩ_open (by norm_num))
      have hf_grad_mem : MemLp (gradient f_j) 2
          (volume.restrict (interior T.closedInterior)) :=
        (hf_grad_cont.mono (hT_sub_K2.trans (hK_sub M_2))).memLp_restrict_of_subset_isCompact
          (isCompact_closedInterior T) isOpen_interior.measurableSet interior_subset 2
      have hq₁_grad_mem : MemLp (gradient q₁) 2
          (volume.restrict (interior T.closedInterior)) := by
        rw [← coe_simplexOpen T]
        exact memLp_polyGrad_simplexOpen T ⟨q₁, hq₁_mem⟩
      have hw_grad_mem : MemLp (gradient (wTilde T')) 2
          (volume.restrict (interior T.closedInterior)) := by
        rw [← coe_simplexOpen T]
        exact memLp_polyGrad_simplexOpen T _
      have hgrad_ae_eq : ∫ x in interior T.closedInterior,
            ‖TauCeti.W1p.gradient (w_loc T') x - gradient (wTilde T') x‖ ^ 2 =
          ∫ x in interior T.closedInterior,
            ‖gradient f_j x - gradient (wTilde T') x‖ ^ 2 := by
        rw [← coe_simplexOpen T]
        refine integral_congr_ae ?_
        filter_upwards [hw_grad_ae] with x hx
        rw [hx]
      rw [hgrad_ae_eq]
      have h2le := setIntegral_norm_sub_sq_le_two isOpen_interior.measurableSet hf_grad_mem
        hq₁_grad_mem hw_grad_mem
      have hf_q_cd2 : ContDiffOn ℝ 2 (fun y ↦ f_j y - q₁ y) Ω :=
        hf_cd2_Ω.sub ((analyticOnNhd_of_mem_polyFunSubmodule hq₁_mem).contDiff.of_le
          le_top).contDiffOn
      have hf_int2 : Real.sqrt (∫ x in T.closedInterior,
            ‖iteratedFDeriv ℝ 2 f_j x‖ ^ 2) ≤
          max M_f2 0 * Real.sqrt (volume.real T.closedInterior) := by
        have hcont2 : ContinuousOn (iteratedFDeriv ℝ 2 f_j) T.closedInterior :=
          hf_cont2.mono hT_sub_K2
        have hint_f2 : ∫ x in T.closedInterior, ‖iteratedFDeriv ℝ 2 f_j x‖ ^ 2 ≤
            max M_f2 0 ^ 2 * volume.real T.closedInterior := by
          calc ∫ x in T.closedInterior, ‖iteratedFDeriv ℝ 2 f_j x‖ ^ 2
              ≤ ∫ _x in T.closedInterior, max M_f2 0 ^ 2 := by
                refine setIntegral_mono_on
                  ((hcont2.norm.pow 2).integrableOn_compact (isCompact_closedInterior T))
                  (integrableOn_const (isCompact_closedInterior T).measure_lt_top.ne)
                  (isClosed_closedInterior T).measurableSet fun x hx ↦ ?_
                have hbx : ‖iteratedFDeriv ℝ 2 f_j x‖ ≤ max M_f2 0 :=
                  (hM_f2 x (hT_sub_K2 hx)).trans (le_max_left _ _)
                exact pow_le_pow_left₀ (norm_nonneg _) hbx 2
            _ = max M_f2 0 ^ 2 * volume.real T.closedInterior := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
        calc Real.sqrt (∫ x in T.closedInterior, ‖iteratedFDeriv ℝ 2 f_j x‖ ^ 2)
            ≤ Real.sqrt (max M_f2 0 ^ 2 * volume.real T.closedInterior) :=
              Real.sqrt_le_sqrt hint_f2
          _ = max M_f2 0 * Real.sqrt (volume.real T.closedInterior) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_max_right _ _)]
      have h_partA :
          ∫ x in interior T.closedInterior, ‖gradient f_j x - gradient q₁ x‖ ^ 2 ≤
          C_bh ^ 2 * (Metric.diam T.closedInterior) ^ 2 *
            (max M_f2 0 ^ 2 * volume.real T.closedInterior) := by
        have h1_eq :
            ∫ x in interior T.closedInterior, ‖gradient f_j x - gradient q₁ x‖ ^ 2 =
            ∫ x in interior T.closedInterior,
              ‖iteratedFDeriv ℝ 1 (fun y ↦ f_j y - q₁ y) x‖ ^ 2 := by
          refine setIntegral_congr_fun isOpen_interior.measurableSet fun x hx ↦ ?_
          have hxΩ : x ∈ Ω := hK_sub M_2 (hT_sub_K2 (interior_subset hx))
          have hdf : DifferentiableAt ℝ f_j x :=
            (hf_cd2_Ω.differentiableOn (by norm_num)).differentiableAt (hΩ_open.mem_nhds hxΩ)
          have hdq : DifferentiableAt ℝ q₁ x :=
            (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq₁_mem).1 x
          have hsub_g : gradient f_j x - gradient q₁ x =
              gradient (fun y ↦ f_j y - q₁ y) x := by
            dsimp only [gradient]
            rw [show (fun y ↦ f_j y - q₁ y) = f_j - q₁ from rfl, fderiv_sub hdf hdq, map_sub]
          rw [hsub_g, TauCeti.norm_gradient_eq_norm_fderiv, norm_iteratedFDeriv_one]
        have h1_est := hq₁_est 1 (by omega)
        have h1_cont : ContinuousOn (iteratedFDeriv ℝ 1 (fun y ↦ f_j y - q₁ y))
            T.closedInterior :=
          (ContinuousOn.continuousOn_iteratedFDeriv hf_q_cd2 hΩ_open (by norm_num)).mono
            (hT_sub_K2.trans (hK_sub M_2))
        have h2_cont : ContinuousOn (iteratedFDeriv ℝ 2 f_j) T.closedInterior :=
          hf_cont2.mono hT_sub_K2
        rw [lpNorm_two_eq_sqrt_setIntegral _ T h1_cont,
          lpNorm_two_eq_sqrt_setIntegral _ T h2_cont] at h1_est
        have h1_sq : ∫ x in T.closedInterior,
              ‖iteratedFDeriv ℝ 1 (fun y ↦ f_j y - q₁ y) x‖ ^ 2 ≤
            (C_bh * Metric.diam T.closedInterior *
              Real.sqrt (∫ x in T.closedInterior, ‖iteratedFDeriv ℝ 2 f_j x‖ ^ 2)) ^ 2 := by
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
            (by simpa only [show 1 + 1 - 1 = 1 by norm_num, pow_one] using h1_est) 2
          rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
        have hmono_int : ∫ x in interior T.closedInterior,
              ‖iteratedFDeriv ℝ 1 (fun y ↦ f_j y - q₁ y) x‖ ^ 2 ≤
            ∫ x in T.closedInterior,
              ‖iteratedFDeriv ℝ 1 (fun y ↦ f_j y - q₁ y) x‖ ^ 2 :=
          setIntegral_mono_set
            ((h1_cont.norm.pow 2).integrableOn_compact (isCompact_closedInterior T))
            (ae_of_all _ fun _ ↦ sq_nonneg _)
            (Filter.Eventually.of_forall fun _ hx ↦ interior_subset hx)
        have h_rhs : (C_bh * Metric.diam T.closedInterior *
              Real.sqrt (∫ x in T.closedInterior, ‖iteratedFDeriv ℝ 2 f_j x‖ ^ 2)) ^ 2 ≤
            C_bh ^ 2 * (Metric.diam T.closedInterior) ^ 2 *
              (max M_f2 0 ^ 2 * volume.real T.closedInterior) := by
          have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hf_int2 2
          rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), mul_pow,
            Real.sq_sqrt measureReal_nonneg] at h2
          calc (C_bh * Metric.diam T.closedInterior *
                Real.sqrt (∫ x in T.closedInterior, ‖iteratedFDeriv ℝ 2 f_j x‖ ^ 2)) ^ 2
              = C_bh ^ 2 * (Metric.diam T.closedInterior) ^ 2 *
                  (Real.sqrt (∫ x in T.closedInterior,
                    ‖iteratedFDeriv ℝ 2 f_j x‖ ^ 2)) ^ 2 := by ring
            _ ≤ C_bh ^ 2 * (Metric.diam T.closedInterior) ^ 2 *
                  (max M_f2 0 ^ 2 * volume.real T.closedInterior) := by
                  rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]; gcongr
        exact h1_eq.symm ▸ (hmono_int.trans (h1_sq.trans h_rhs))
      have h_partB : ∫ x in interior T.closedInterior,
            ‖gradient q₁ x - gradient (wTilde T') x‖ ^ 2 ≤
          C_inv ^ 2 * C_bh ^ 2 * (Metric.diam T.closedInterior) ^ 2 *
            (max M_f2 0 ^ 2 * volume.real T.closedInterior) := by
        have hf_int_T : IntegrableOn f_j T.closedInterior volume :=
          (hf_cd2_Ω.continuousOn.mono (hT_sub_K2.trans (hK_sub M_2))).integrableOn_compact
            (isCompact_closedInterior T)
        have hdiff_sub : ⟨q₁, hq₁_mem⟩ - simplexL2Proj T p f_j =
            simplexL2Proj T p (fun y ↦ q₁ y - f_j y) := by
          have hq₁_int : IntegrableOn q₁ T.closedInterior volume :=
            (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
              hq₁_mem).1.continuous.continuousOn.integrableOn_compact
              (isCompact_closedInterior T)
          rw [← simplexL2Proj_of_mem T p hq₁_mem, simplexL2Proj_sub T p hq₁_int hf_int_T]
        let dq := simplexL2Proj T p (fun y ↦ q₁ y - f_j y)
        have hinv_dq := hinv T (hmesh.isShapeRegularSimplex hTm) dq.2
        have hmem_qf : MemLp (fun y ↦ q₁ y - f_j y) 2 (volume.restrict T.closedInterior) :=
          (hf_q_cd2.continuousOn.neg.mono (hT_sub_K2.trans (hK_sub M_2)) |>.congr
            (fun y _ ↦ by simp [neg_sub])).memLp_restrict_of_subset_isCompact
            (isCompact_closedInterior T) (isClosed_closedInterior T).measurableSet
            subset_rfl 2
        have hstab_dq := sqrt_setIntegral_simplexL2Proj_sq_le T p hmem_qf
        have h0_est := hq₁_est 0 (Nat.zero_le _)
        have h0_cont : ContinuousOn (iteratedFDeriv ℝ 0 (fun y ↦ f_j y - q₁ y))
            T.closedInterior :=
          (ContinuousOn.continuousOn_iteratedFDeriv hf_q_cd2 hΩ_open (by norm_num)).mono
            (hT_sub_K2.trans (hK_sub M_2))
        have h2_cont : ContinuousOn (iteratedFDeriv ℝ 2 f_j) T.closedInterior :=
          hf_cont2.mono hT_sub_K2
        rw [lpNorm_two_eq_sqrt_setIntegral _ T h0_cont,
          lpNorm_two_eq_sqrt_setIntegral _ T h2_cont] at h0_est
        have h0_eq : ∫ x in T.closedInterior, (q₁ x - f_j x) ^ 2 =
            ∫ x in T.closedInterior,
              ‖iteratedFDeriv ℝ 0 (fun y ↦ f_j y - q₁ y) x‖ ^ 2 := by
          congr 1; ext x; rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, sq_abs]; ring
        have hdiam_pos : 0 < Metric.diam T.closedInterior := diam_closedInterior_pos T
        have hcomb : Real.sqrt (∫ x in T.closedInterior, ‖fderiv ℝ dq.1 x‖ ^ 2) ≤
            C_inv * C_bh * Metric.diam T.closedInterior *
              Real.sqrt (∫ x in T.closedInterior, ‖iteratedFDeriv ℝ 2 f_j x‖ ^ 2) := by
          calc Real.sqrt (∫ x in T.closedInterior, ‖fderiv ℝ dq.1 x‖ ^ 2)
              ≤ C_inv * (Metric.diam T.closedInterior)⁻¹ *
                  Real.sqrt (∫ x in T.closedInterior, (dq.1 x) ^ 2) := hinv_dq
            _ ≤ C_inv * (Metric.diam T.closedInterior)⁻¹ *
                  Real.sqrt (∫ x in T.closedInterior, (q₁ x - f_j x) ^ 2) := by
                  gcongr
            _ = C_inv * (Metric.diam T.closedInterior)⁻¹ *
                  Real.sqrt (∫ x in T.closedInterior,
                    ‖iteratedFDeriv ℝ 0 (fun y ↦ f_j y - q₁ y) x‖ ^ 2) := by rw [h0_eq]
            _ ≤ C_inv * (Metric.diam T.closedInterior)⁻¹ *
                  (C_bh * (Metric.diam T.closedInterior) ^ 2 *
                    Real.sqrt (∫ x in T.closedInterior,
                      ‖iteratedFDeriv ℝ 2 f_j x‖ ^ 2)) := by
                  gcongr
            _ = C_inv * C_bh * Metric.diam T.closedInterior *
                  Real.sqrt (∫ x in T.closedInterior,
                    ‖iteratedFDeriv ℝ 2 f_j x‖ ^ 2) := by
                  field_simp [hdiam_pos.ne']
        have hcomb_sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcomb 2
        rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hcomb_sq
        have h_rhs2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hf_int2 2
        rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), mul_pow,
          Real.sq_sqrt measureReal_nonneg] at h_rhs2
        have hgrad_dq : ∀ x, ‖gradient q₁ x - gradient (wTilde T') x‖ ^ 2 =
            ‖fderiv ℝ dq.1 x‖ ^ 2 := fun x ↦ by
          have h1 := (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq₁_mem).1 x
          have h2 : DifferentiableAt ℝ (wTilde T') x :=
            (differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
              (simplexL2Proj T p _).2).1 x
          have hq : dq.1 = fun y ↦ q₁ y - wTilde T' y := funext fun y ↦ by
            dsimp only [wTilde, dq]; rw [hwTilde_eq]
            exact congrArg (fun z : Module.polyFunSubmodule Euc[d] p ↦ z.1 y) hdiff_sub.symm
          have hsub_g : gradient q₁ x - gradient (wTilde T') x = gradient dq.1 x := by
            dsimp only [gradient]
            rw [hq, show (fun y ↦ q₁ y - wTilde T' y) = q₁ - wTilde T' from rfl,
              fderiv_sub h1 h2, map_sub]
          rw [hsub_g, TauCeti.norm_gradient_eq_norm_fderiv]
        have hmono_dq : ∫ x in interior T.closedInterior, ‖fderiv ℝ dq.1 x‖ ^ 2 ≤
            ∫ x in T.closedInterior, ‖fderiv ℝ dq.1 x‖ ^ 2 :=
          setIntegral_mono_set
            (((differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
              dq.2).2.norm.pow 2).continuousOn.integrableOn_compact
              (isCompact_closedInterior T))
            (ae_of_all _ fun _ ↦ sq_nonneg _)
            (Filter.Eventually.of_forall fun _ hx ↦ interior_subset hx)
        simp_rw [hgrad_dq]
        calc ∫ x in interior T.closedInterior, ‖fderiv ℝ dq.1 x‖ ^ 2
            ≤ ∫ x in T.closedInterior, ‖fderiv ℝ dq.1 x‖ ^ 2 := hmono_dq
          _ ≤ (C_inv * C_bh * Metric.diam T.closedInterior *
                Real.sqrt (∫ x in T.closedInterior,
                  ‖iteratedFDeriv ℝ 2 f_j x‖ ^ 2)) ^ 2 := hcomb_sq
          _ = C_inv ^ 2 * C_bh ^ 2 * (Metric.diam T.closedInterior) ^ 2 *
                (Real.sqrt (∫ x in T.closedInterior,
                  ‖iteratedFDeriv ℝ 2 f_j x‖ ^ 2)) ^ 2 := by ring
          _ ≤ C_inv ^ 2 * C_bh ^ 2 * (Metric.diam T.closedInterior) ^ 2 *
                (max M_f2 0 ^ 2 * volume.real T.closedInterior) := by
                rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]; gcongr
      have hdiam_sq : (Metric.diam T.closedInterior) ^ 2 ≤ h₀ ^ 2 :=
        pow_le_pow_left₀ Metric.diam_nonneg hT_diam.le 2
      calc ∫ x in interior T.closedInterior,
              ‖gradient f_j x - gradient (wTilde T') x‖ ^ 2
          ≤ 2 * (∫ x in interior T.closedInterior, ‖gradient f_j x - gradient q₁ x‖ ^ 2) +
            2 * (∫ x in interior T.closedInterior,
              ‖gradient q₁ x - gradient (wTilde T') x‖ ^ 2) :=
            h2le
        _ ≤ 2 * (C_bh ^ 2 * (Metric.diam T.closedInterior) ^ 2 *
                (max M_f2 0 ^ 2 * volume.real T.closedInterior)) +
            2 * (C_inv ^ 2 * C_bh ^ 2 * (Metric.diam T.closedInterior) ^ 2 *
                (max M_f2 0 ^ 2 * volume.real T.closedInterior)) := by
            gcongr
        _ = 2 * (1 + C_inv ^ 2) * C_bh ^ 2 * max M_f2 0 ^ 2 *
              (Metric.diam T.closedInterior) ^ 2 * volume.real T.closedInterior := by ring
        _ ≤ C_in * h₀ ^ 2 * volume.real T.closedInterior := by
            dsimp only [C_in]; gcongr
    have hvol_sum : ∑ T ∈ A_in, volume.real T.closedInterior ≤ volume.real (closure Ω) := by
      have h1 : ∑ T ∈ A_in, volume.real T.closedInterior ≤
          ∑ T ∈ mesh, volume.real T.closedInterior :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ measureReal_nonneg
      have h2 : ∑ T ∈ mesh, volume.real T.closedInterior = volume.real Ω := by
        have := hmesh.setIntegral_eq_sum_closedInterior
          (integrableOn_const hΩ_bdd.measure_lt_top.ne :
            IntegrableOn (fun _ : Euc[d] ↦ (1 : ℝ)) Ω volume)
        simpa [setIntegral_const, smul_eq_mul] using this.symm
      have h3 : volume.real Ω ≤ volume.real (closure Ω) :=
        measureReal_mono subset_closure hΩ_bdd.isCompact_closure.measure_lt_top.ne
      linarith
    have hC_lt : C_in * volume.real (closure Ω) < C_2 := by
      dsimp only [C_in, C_2]
      have hpos : 0 < 2 * (1 + C_inv ^ 2) * C_bh ^ 2 := by positivity
      linarith
    have hh0_sq : h₀ ^ 2 ≤ ε ^ 2 / (72 * C_2) := by
      have hsq := pow_le_pow_left₀ hh₀.le hh0_2 2
      rwa [div_pow, Real.sq_sqrt (by positivity)] at hsq
    calc ∑ T ∈ A_in, F T
        ≤ ∑ T ∈ A_in, C_in * h₀ ^ 2 * volume.real T.closedInterior :=
          Finset.sum_le_sum hcell_in
      _ = C_in * h₀ ^ 2 * ∑ T ∈ A_in, volume.real T.closedInterior :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C_in * h₀ ^ 2 * volume.real (closure Ω) := by gcongr
      _ = (C_in * volume.real (closure Ω)) * h₀ ^ 2 := by ring
      _ < C_2 * h₀ ^ 2 := mul_lt_mul_of_pos_right hC_lt (sq_pos_of_pos hh₀)
      _ ≤ C_2 * (ε ^ 2 / (72 * C_2)) := by gcongr
      _ = ε ^ 2 / 72 := by field_simp
  have h_split_sum : ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        ‖TauCeti.W1p.gradient (w_loc T) x - gradient (wTilde T) x‖ ^ 2 =
      ∑ T ∈ A_in, F T + ∑ T ∈ A_out, F T := by
    have h_eq1 : ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
          ‖TauCeti.W1p.gradient (w_loc T) x - gradient (wTilde T) x‖ ^ 2 =
        ∑ T ∈ mesh, F T := by
      have hcongr : ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
            ‖TauCeti.W1p.gradient (w_loc T) x - gradient (wTilde T) x‖ ^ 2 =
          ∑ T ∈ mesh.attach, F T.1 := by
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        dsimp only [F]; split_ifs with hTm
        · rfl
        · exact absurd T.2 hTm
      rw [hcongr, Finset.sum_attach mesh F]
    rw [h_eq1]
    exact (Finset.sum_filter_add_sum_filter_not mesh P_in F).symm
  rw [h_split_sum]
  linarith [h_in, h_out]

/-- **Minimal-regularity broken `H^1` convergence**: for `1 ≤ p` and
`v ∈ C(\bar{Ω}; [a, b]) ∩ H^1(Ω)`, `‖∇_h (v - Π_h v)‖_{L^2(Ω)} → 0` as
`simplexMeshDiam mesh → 0`, uniformly in `Q`. -/
theorem optimalCandidate_h1_tendsto_zero {p : ℕ} (hp : 1 ≤ p) {Ω : Set Euc[d]}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω) (σ : ℝ) {a b : ℝ} {v : Euc[d] → ℝ}
    (hv_cont : ContinuousOn v (closure Ω))
    (hv_bdd : ∀ x ∈ closure Ω, v x ∈ Set.Icc a b)
    (u : TauCeti.W1p volume ⟨Ω, hΩ_open⟩ 2)
    (hu_ae : (TauCeti.W1p.value u : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] v) :
    ∀ ε > 0, ∃ h₀ > 0, ∀ {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q),
      simplexMeshDiam mesh < h₀ →
      Real.sqrt (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        ‖TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x -
          (optimalCandidate hmesh p a b v).cellGrad T x‖ ^ 2) < ε := by
  obtain ⟨C_h1, hCh1, hh1⟩ := exists_h1_stability_simplexL2Proj (d := d) p σ
  obtain ⟨C_inv, hCinv, hinv⟩ := exists_simplicial_poly_fderiv_l2_inverse (d := d) p σ
  obtain ⟨C_bh, hCbh, hbh⟩ := exists_sobolev_approx_contDiffOn_simplex (d := d) 1 σ
  obtain ⟨C_proj, hCproj, hproj⟩ := exists_supNormOn_simplexL2Proj_le (d := d) p
  intro ε hε
  let g_grad : Euc[d] → ℝ := fun x ↦ ‖TauCeti.W1p.gradient u x‖ ^ 2
  have hg_int : IntegrableOn g_grad Ω volume :=
    (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq
  have huc : UniformContinuousOn v (closure Ω) :=
    hΩ_bdd.isCompact_closure.uniformContinuousOn_of_continuous hv_cont
  -- Step A: level-set cutoff `B n` where `v` is within `1/(n+1)` of `a` or `b`.
  let B : ℕ → Set Euc[d] := fun n ↦
    {x ∈ Ω | v x < a + 1 / ((n + 1 : ℕ) : ℝ) ∨ b - 1 / ((n + 1 : ℕ) : ℝ) < v x}
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦ by
    have h1 := (hv_cont.mono subset_closure).isOpen_inter_preimage hΩ_open
      (isOpen_Iio (a := a + 1 / ((n + 1 : ℕ) : ℝ)))
    have h2 := (hv_cont.mono subset_closure).isOpen_inter_preimage hΩ_open
      (isOpen_Ioi (a := b - 1 / ((n + 1 : ℕ) : ℝ)))
    rw [show B n = (Ω ∩ v ⁻¹' Set.Iio (a + 1 / ((n + 1 : ℕ) : ℝ))) ∪
        (Ω ∩ v ⁻¹' Set.Ioi (b - 1 / ((n + 1 : ℕ) : ℝ))) by ext x; simp [B, and_or_left]]
    exact (h1.union h2).measurableSet
  have hB_anti : Antitone B := fun m n hmn x hx ↦ ⟨hx.1, by
    have hinv_le : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by gcongr
    rcases hx.2 with hlt | hlt
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)⟩
  have hB_ae : ∀ᵐ x ∂volume.restrict Ω, x ∈ ⋂ n, B n → g_grad x = 0 := by
    filter_upwards [hu_ae,
      TauCeti.W1p.gradient_ae_eq_zero_on_level_set (mu := volume) (Omega := ⟨Ω, hΩ_open⟩)
        ENNReal.ofNat_ne_top u a,
      TauCeti.W1p.gradient_ae_eq_zero_on_level_set (mu := volume) (Omega := ⟨Ω, hΩ_open⟩)
        ENNReal.ofNat_ne_top u b,
      ae_restrict_mem hΩ_open.measurableSet] with x hval ha hb hxΩ hxB
    have hle : v x ≤ a ∨ b ≤ v x := by
      by_contra hnot; push Not at hnot
      obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (sub_pos.mpr hnot.1)
      obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (sub_pos.mpr hnot.2)
      have h1 : 1 / ((max n₁ n₂ + 1 : ℕ) : ℝ) ≤ 1 / ((n₁ : ℝ) + 1) := by
        push_cast; gcongr; exact_mod_cast le_max_left n₁ n₂
      have h2 : 1 / ((max n₁ n₂ + 1 : ℕ) : ℝ) ≤ 1 / ((n₂ : ℝ) + 1) := by
        push_cast; gcongr; exact_mod_cast le_max_right n₁ n₂
      rcases (Set.mem_iInter.mp hxB (max n₁ n₂)).2 with hlt | hlt <;> linarith
    have hv_icc := hv_bdd x (subset_closure hxΩ)
    have hz : TauCeti.W1p.gradient u x = 0 := by
      rcases hle with hva | hvb
      · exact ha (hval.trans (le_antisymm hva hv_icc.1))
      · exact hb (hval.trans (le_antisymm hv_icc.2 hvb))
    simp [g_grad, hz]
  have hB_tendsto : Tendsto (fun n ↦ ∫ x in B n, g_grad x) atTop (nhds 0) :=
    tendsto_setIntegral_antitone_zero (S := B) (fun _ _ hx ↦ hx.1)
      hB_meas hB_anti hg_int hB_ae
  obtain ⟨N_lvl, hN_lvl⟩ :=
    Metric.tendsto_atTop.mp hB_tendsto (ε ^ 2 / (8 * C_h1 ^ 2)) (by positivity)
  have hB_bound : ∫ x in B N_lvl, g_grad x < ε ^ 2 / (8 * C_h1 ^ 2) := by
    have h1 := hN_lvl N_lvl le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg
      (setIntegral_nonneg (hB_meas N_lvl) fun _ _ ↦ sq_nonneg _)] at h1
  let η_M : ℝ := 1 / ((N_lvl + 1 : ℕ) : ℝ)
  -- Step B: smooth approximation `w_seq j` of `u` via Meyers–Serrin.
  obtain ⟨w_seq, f_seq, hf_cd, hw_ae, hw_lim⟩ :=
    TauCeti.Wkp.exists_contDiffOn_approximation (mu := volume) (Omega := ⟨Ω, hΩ_open⟩)
      (p := 2) ENNReal.ofNat_ne_top 1 u
  let C_sm : ℝ := 18 * (1 + C_h1 ^ 2)
  have hCsm_pos : 0 < C_sm := by positivity
  obtain ⟨j, hj⟩ := Metric.tendsto_atTop.mp hw_lim (ε / Real.sqrt C_sm) (by positivity)
  let w_j : TauCeti.W1p volume ⟨Ω, hΩ_open⟩ 2 := w_seq j
  have hdist_wj : ‖w_j - u‖ < ε / Real.sqrt C_sm := by
    have h1 : dist w_j u < ε / Real.sqrt C_sm := hj j le_rfl
    rwa [dist_eq_norm] at h1
  have hw_u_grad : ‖TauCeti.W1p.gradient (w_j - u)‖ < ε / Real.sqrt C_sm :=
    (TauCeti.W1p.norm_gradient_le (w_j - u)).trans_lt hdist_wj
  -- Step C: compact exhaustion `K_ex m ⊆ Ω` with small tail gradient energy for `w_j`.
  let K_ex : ℕ → Set Euc[d] := fun m ↦
    closure Ω ∩ {x : Euc[d] | (1 / ((m + 1 : ℕ) : ℝ)) ≤ Metric.infDist x (Ωᶜ)}
  have hK_comp : ∀ m, IsCompact (K_ex m) := fun m ↦
    hΩ_bdd.isCompact_closure.inter_right (isClosed_Ici.preimage (Metric.continuous_infDist_pt _))
  have hK_sub : ∀ m, K_ex m ⊆ Ω := fun m x ⟨_, hx⟩ ↦ by
    by_contra hxΩ
    have h0 : Metric.infDist x (Ωᶜ) = 0 := Metric.infDist_zero_of_mem hxΩ
    have hpos : (0 : ℝ) < 1 / ((m + 1 : ℕ) : ℝ) := by positivity
    have hle : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Metric.infDist x (Ωᶜ) := hx
    linarith
  let g_w : Euc[d] → ℝ := fun x ↦ ‖TauCeti.W1p.gradient w_j x‖ ^ 2
  have hgw_int : IntegrableOn g_w Ω volume :=
    (Lp.memLp (TauCeti.W1p.gradient w_j)).norm.integrable_sq
  have hK_tendsto : Tendsto (fun m ↦ ∫ x in Ω \ K_ex m, g_w x) atTop (nhds 0) := by
    refine tendsto_setIntegral_antitone_zero (S := fun m ↦ Ω \ K_ex m)
      (fun _ ↦ Set.sdiff_subset)
      (fun m ↦ hΩ_open.measurableSet.diff (hK_comp m).measurableSet)
      (fun m n hmn x hx ↦ ⟨hx.1, fun hxn ↦ hx.2 ⟨hxn.1,
        le_trans (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))
          (by exact_mod_cast Nat.succ_le_succ hmn)) hxn.2⟩⟩)
      hgw_int (ae_of_all _ fun x hx ↦ by
        exfalso
        have hxΩ : x ∈ Ω := (Set.mem_iInter.mp hx 0).1
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ_open x hxΩ
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr_pos
        refine (Set.mem_iInter.mp hx m).2 ⟨subset_closure hxΩ, ?_⟩
        change (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Metric.infDist x (Ωᶜ)
        rw [Metric.le_infDist (exists_notMem_of_isBounded hΩ_bdd)]
        intro y hy; by_contra hlt; push Not at hlt; rw [dist_comm] at hlt
        exact hy (hr_sub (Metric.mem_ball.mpr (hlt.trans_le (by push_cast; exact hm.le)))))
  obtain ⟨M_ex, hM_ex⟩ :=
    Metric.tendsto_atTop.mp hK_tendsto (ε ^ 2 / (144 * (1 + C_h1 ^ 2))) (by positivity)
  have hK_bound : ∫ x in Ω \ K_ex M_ex, g_w x < ε ^ 2 / (144 * (1 + C_h1 ^ 2)) := by
    have h1 := hM_ex M_ex le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg
      (setIntegral_nonneg (hΩ_open.measurableSet.diff (hK_comp M_ex).measurableSet)
        fun _ _ ↦ sq_nonneg _)] at h1
  let M_2 : ℕ := 2 * M_ex + 1
  have hf_cont2 : ContinuousOn (iteratedFDeriv ℝ 2 (f_seq j)) (K_ex M_2) :=
    (ContinuousOn.continuousOn_iteratedFDeriv (hf_cd j) hΩ_open (by simp)).mono (hK_sub M_2)
  obtain ⟨M_f2, hM_f2⟩ := (hK_comp M_2).exists_bound_of_continuousOn hf_cont2
  let η_uc : ℝ := η_M / (2 * (1 + C_proj) + 2)
  have hη_uc : 0 < η_uc := by positivity
  obtain ⟨δ_uc, hδ_uc, h_unif⟩ := Metric.uniformContinuousOn_iff.mp huc η_uc hη_uc
  let C_2 : ℝ := 2 * (1 + C_inv ^ 2) * C_bh ^ 2 * (max M_f2 0 ^ 2 * volume.real (closure Ω) + 1)
  have hC2_pos : 0 < C_2 := by positivity
  let h₀ : ℝ := min (1 / (2 * ((M_ex + 1 : ℕ) : ℝ))) (min δ_uc (ε / Real.sqrt (72 * C_2)))
  have hh₀ : 0 < h₀ := lt_min (by positivity) (lt_min hδ_uc (by positivity))
  refine ⟨h₀, hh₀, fun {mesh Q} hmesh hdiam ↦ ?_⟩
  rw [Real.sqrt_lt' hε]
  let u_loc := fun T : {S // S ∈ mesh} ↦ (w1pToBrokenH1 hmesh u).cell T
  let vTilde := fun T : {S // S ∈ mesh} ↦ (simplexL2Proj T.1 p v).1
  let opt := optimalCandidate hmesh p a b v
  have h_part1 : ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
      ‖TauCeti.W1p.gradient (u_loc T) x - gradient (vTilde T) x‖ ^ 2 < ε ^ 2 / 4 := by
    let w_loc := fun T : {S // S ∈ mesh} ↦
      TauCeti.W1p.restrictL (simplexOpen_le_domain hmesh T.2) w_j
    let wTilde := fun T : {S // S ∈ mesh} ↦
      (simplexL2Proj T.1 p (TauCeti.W1p.value (w_loc T) : Euc[d] → ℝ)).1
    let h_fn : Euc[d] → ℝ := fun x ↦ ‖TauCeti.W1p.gradient (w_j - u) x‖ ^ 2
    have h_int : IntegrableOn h_fn Ω volume :=
      (Lp.memLp (TauCeti.W1p.gradient (w_j - u))).norm.integrable_sq
    have h_cell_eq : ∀ T : {S // S ∈ mesh},
        ∫ x in interior T.1.closedInterior,
          ‖TauCeti.W1p.gradient (u_loc T) x - TauCeti.W1p.gradient (w_loc T) x‖ ^ 2 =
        ∫ x in interior T.1.closedInterior, h_fn x := fun T ↦ by
      rw [← coe_simplexOpen T.1]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.gradient_restrictL_ae (simplexOpen_le_domain hmesh T.2) u,
        TauCeti.W1p.gradient_restrictL_ae (simplexOpen_le_domain hmesh T.2) w_j,
        ae_restrict_of_ae_restrict_of_subset (simplexOpen_le_domain hmesh T.2)
          (Lp.coeFn_sub (TauCeti.W1p.gradient w_j) (TauCeti.W1p.gradient u))] with x h1 h2 h3
      dsimp only [h_fn, u_loc, w_loc, w1pToBrokenH1_cell]
      rw [TauCeti.W1p.gradient_sub, h3, Pi.sub_apply, h1, h2, norm_sub_rev]
    have hsum_hfn : ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior, h_fn x ≤
        ‖TauCeti.W1p.gradient (w_j - u)‖ ^ 2 := by
      rw [Finset.sum_attach mesh fun T ↦ ∫ x in interior T.closedInterior, h_fn x]
      calc ∑ T ∈ mesh, ∫ x in interior T.closedInterior, h_fn x
          ≤ ∫ x in Ω, h_fn x := sum_interior_setIntegral_le hmesh mesh Subset.rfl
            hΩ_open.measurableSet Subset.rfl (fun _ hT ↦ hmesh.interior_subset hT) h_int
            (fun _ ↦ sq_nonneg _)
        _ = ‖TauCeti.W1p.gradient (w_j - u)‖ ^ 2 := by
            dsimp only [h_fn]
            rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
            rfl
    have h_p1 : ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        ‖TauCeti.W1p.gradient (u_loc T) x - TauCeti.W1p.gradient (w_loc T) x‖ ^ 2 ≤
        ‖TauCeti.W1p.gradient (w_j - u)‖ ^ 2 := by
      simp_rw [h_cell_eq]; exact hsum_hfn
    have h_p3 : ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        ‖gradient (wTilde T) x - gradient (vTilde T) x‖ ^ 2 ≤
        C_h1 ^ 2 * ‖TauCeti.W1p.gradient (w_j - u)‖ ^ 2 := by
      calc ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
              ‖gradient (wTilde T) x - gradient (vTilde T) x‖ ^ 2
          ≤ ∑ T ∈ mesh.attach, C_h1 ^ 2 * ∫ x in interior T.1.closedInterior, h_fn x :=
            Finset.sum_le_sum fun T _ ↦
              simplexL2Proj_w1p_diff_sq_le hΩ_open hmesh p u w_j hu_ae C_h1 hh1 T
        _ = C_h1 ^ 2 * ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior, h_fn x :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ C_h1 ^ 2 * ‖TauCeti.W1p.gradient (w_j - u)‖ ^ 2 := by gcongr
    have h_p2 : ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
        ‖TauCeti.W1p.gradient (w_loc T) x - gradient (wTilde T) x‖ ^ 2 < ε ^ 2 / 36 :=
      optimalCandidate_h1_smooth_proj_lt hp hΩ_open hΩ_bdd σ C_h1 hCh1 hh1 C_inv hCinv hinv
        C_bh hCbh hbh hε w_j (f_seq j) (hf_cd j)
        (by simpa only [w_j, ← TauCeti.Wkp.value_one] using hw_ae j)
        M_ex M_f2 K_ex rfl hK_comp hK_sub hK_bound hf_cont2 hM_f2 h₀ hh₀
        (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _)) hmesh hdiam
    calc ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
            ‖TauCeti.W1p.gradient (u_loc T) x - gradient (vTilde T) x‖ ^ 2
        ≤ ∑ T ∈ mesh.attach, (3 * (∫ x in interior T.1.closedInterior,
              ‖TauCeti.W1p.gradient (u_loc T) x - TauCeti.W1p.gradient (w_loc T) x‖ ^ 2) +
            3 * (∫ x in interior T.1.closedInterior,
              ‖TauCeti.W1p.gradient (w_loc T) x - gradient (wTilde T) x‖ ^ 2) +
            3 * (∫ x in interior T.1.closedInterior,
              ‖gradient (wTilde T) x - gradient (vTilde T) x‖ ^ 2)) := by
          refine Finset.sum_le_sum fun T _ ↦ ?_
          rw [← coe_simplexOpen T.1]
          exact setIntegral_norm_sub_sq_le_three (simplexOpen T.1).isOpen.measurableSet
            (Lp.memLp _) (Lp.memLp _)
            (memLp_polyGrad_simplexOpen T.1 _) (memLp_polyGrad_simplexOpen T.1 _)
      _ = 3 * (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
              ‖TauCeti.W1p.gradient (u_loc T) x - TauCeti.W1p.gradient (w_loc T) x‖ ^ 2) +
          3 * (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
              ‖TauCeti.W1p.gradient (w_loc T) x - gradient (wTilde T) x‖ ^ 2) +
          3 * (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
              ‖gradient (wTilde T) x - gradient (vTilde T) x‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 3 * ‖TauCeti.W1p.gradient (w_j - u)‖ ^ 2 +
          3 * (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
              ‖TauCeti.W1p.gradient (w_loc T) x - gradient (wTilde T) x‖ ^ 2) +
          3 * (C_h1 ^ 2 * ‖TauCeti.W1p.gradient (w_j - u)‖ ^ 2) := by gcongr
      _ = 3 * (1 + C_h1 ^ 2) * ‖TauCeti.W1p.gradient (w_j - u)‖ ^ 2 +
          3 * (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
              ‖TauCeti.W1p.gradient (w_loc T) x - gradient (wTilde T) x‖ ^ 2) := by ring
      _ < 3 * (1 + C_h1 ^ 2) * (ε / Real.sqrt C_sm) ^ 2 + 3 * (ε ^ 2 / 36) := by gcongr
      _ = ε ^ 2 / 4 := by
          rw [div_pow, Real.sq_sqrt hCsm_pos.le]
          dsimp only [C_sm]; field_simp; ring
  have h_part2 : ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
      ‖gradient (vTilde T) x - opt.cellGrad T x‖ ^ 2 < ε ^ 2 / 4 :=
    optimalCandidate_h1_levelset_tail_lt hΩ_open σ hv_cont hv_bdd u hu_ae C_h1 hCh1 hh1
      C_proj hCproj hproj hε N_lvl B rfl hB_meas hB_bound δ_uc h_unif hmesh
      (hdiam.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  calc ∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
          ‖TauCeti.W1p.gradient (u_loc T) x - opt.cellGrad T x‖ ^ 2
      ≤ ∑ T ∈ mesh.attach, (2 * (∫ x in interior T.1.closedInterior,
            ‖TauCeti.W1p.gradient (u_loc T) x - gradient (vTilde T) x‖ ^ 2) +
          2 * (∫ x in interior T.1.closedInterior,
            ‖gradient (vTilde T) x - opt.cellGrad T x‖ ^ 2)) := by
        refine Finset.sum_le_sum fun T _ ↦ ?_
        rw [← coe_simplexOpen T.1]
        exact setIntegral_norm_sub_sq_le_two (simplexOpen T.1).isOpen.measurableSet
          (Lp.memLp _) (memLp_polyGrad_simplexOpen T.1 _) (memLp_polyGrad_simplexOpen T.1 _)
    _ = 2 * (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
            ‖TauCeti.W1p.gradient (u_loc T) x - gradient (vTilde T) x‖ ^ 2) +
          2 * (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
            ‖gradient (vTilde T) x - opt.cellGrad T x‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ < 2 * (ε ^ 2 / 4) + 2 * (ε ^ 2 / 4) := by linarith [h_part1, h_part2]
    _ = ε ^ 2 := by ring

/-- **Full minimal-regularity convergence (`L^2` and broken `H^1`)**:
for `1 ≤ p` and `v ∈ C(\bar{Ω}; [a, b]) ∩ H^1(Ω)`,
`‖v - Π_h v‖_{L^2(Ω)} + ‖∇_h (v - Π_h v)‖_{L^2(Ω)} → 0`
as `simplexMeshDiam mesh → 0`. -/
theorem optimalCandidate_tendsto_zero {p : ℕ} (hp : 1 ≤ p) {Ω : Set Euc[d]}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : IsBounded Ω) (σ : ℝ) {a b : ℝ} {v : Euc[d] → ℝ}
    (hv_cont : ContinuousOn v (closure Ω))
    (hv_bdd : ∀ x ∈ closure Ω, v x ∈ Set.Icc a b)
    (u : TauCeti.W1p volume ⟨Ω, hΩ_open⟩ 2)
    (hu_ae : (TauCeti.W1p.value u : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] v) :
    ∀ ε > 0, ∃ h₀ > 0, ∀ {mesh : Finset MeshSimplex[d]} {Q : ℝ}
      (hmesh : IsConformingMesh Ω mesh σ Q),
      simplexMeshDiam mesh < h₀ →
      Real.sqrt (∫ x in Ω, (v x - (optimalCandidate hmesh p a b v) x) ^ 2) +
        Real.sqrt (∑ T ∈ mesh.attach, ∫ x in interior T.1.closedInterior,
          ‖TauCeti.W1p.gradient ((w1pToBrokenH1 hmesh u).cell T) x -
            (optimalCandidate hmesh p a b v).cellGrad T x‖ ^ 2) < ε := by
  intro ε hε
  obtain ⟨h₁, hh₁, hl2⟩ :=
    optimalCandidate_l2_tendsto_zero p hΩ_bdd hv_cont hv_bdd (ε / 2) (half_pos hε)
  obtain ⟨h₂, hh₂, hh1⟩ :=
    optimalCandidate_h1_tendsto_zero hp hΩ_open hΩ_bdd σ hv_cont hv_bdd u hu_ae (ε / 2)
      (half_pos hε)
  refine ⟨min h₁ h₂, lt_min hh₁ hh₂, fun {mesh Q} hmesh hdiam ↦ ?_⟩
  linarith [hl2 hmesh (hdiam.trans_le (min_le_left _ _)),
    hh1 hmesh (hdiam.trans_le (min_le_right _ _))]

end H1Convergence

end Papers.arxiv_2611_13588
end
