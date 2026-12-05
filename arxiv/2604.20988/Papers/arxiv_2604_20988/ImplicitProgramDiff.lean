module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, "Optimization Workshop Notes
   for Mathematical Programming with Equilibrium Constraints (MPECs): Verification of MPEC
   Hypotheses", arXiv:2604.20988, https://arxiv.org/abs/2604.20988. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20988.Basic
public import Mathlib.Data.List.TFAE
import Papers.arxiv_2604_20988.ImplicitProgram
import Papers.arxiv_2604_20988.ImplicitProgramSensitivity
import Papers.arxiv_2604_20988.PiecewiseSmooth
import Papers.arxiv_2604_20988.ParametricProjection
import Papers.arxiv_2604_20988.NormalMapOrientation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Fréchet Differentiability Characterization and Non-Vacuity Witnesses

This module proves Theorem 1.14 of `ch4.tex` under standard Lean
axioms, giving the three-way characterization of Fréchet differentiability of the implicit
solution map under MFCQ, CRCQ, and SCOC, together with concrete non-vacuity witnesses in both
the smooth and active-switching (`PC¹`, non-Fréchet) regimes.

## Main declarations

- `Papers.arxiv_2604_20988.differentiableAt_implicitSolutionMap_tfae_of_mfcq_crcq_scoc`:
  Theorem 1.14 (three-way characterization of Fréchet differentiability of the implicit response
  map).
- `Papers.arxiv_2604_20988.exists_witness_mfcq_crcq_scoc_implicitProgram`: concrete non-vacuity
  witnesses for Theorems 1.10, 1.11, and 1.14 (both Fréchet-differentiable and non-Fréchet kink
  regimes).

## Source correspondence

- `ch4.tex`: Theorem 1.14.

## Formalization notes

None.
-/

public section

open Filter Set Metric Matrix
open GameTheory (IsVariationalInequalitySol)
open InnerProductSpace (toDual toDual_apply_apply)
open Finset (mem_filter sum_congr sum_sub_distrib sum_neg_distrib mem_univ mem_coe)
open Submodule (span)
open FunLike (coe_add coe_sum coe_smul)
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2604_20988

local notation "Euc(" k ")" => EuclideanSpace ℝ (Fin k)
local notation "idL" => ContinuousLinearMap.id ℝ
local notation "eUnit" => EuclideanSpace.single
local notation "gradX(" f ", " x ", " y ")" => ∇ (fun w ↦ f (w, y)) x
local notation "gradY(" f ", " x ", " y ")" => ∇ (fun z ↦ f (x, z)) y
local notation "LCS(" g ", " x ")" => lowerConstraintSet g x
local notation "SCOC(" F ", " g ", " x ", " y ")" => scocIndexFamilies F g x y
local notation "LMS(" F ", " g ", " x ", " y ")" => lowerMultiplierSet F g x y
local notation "ACS(" g ", " x ", " y ")" => activeConstraintSet g x y
local notation "VI" => IsVariationalInequalitySol
local notation "kktOM" => kktOrientationMatrix

/-! ### 1. Theorem 1.14: Characterization of Fréchet Differentiability -/

section Theorem1_14

variable {n m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {F : Euc(n) × Euc(m) → Euc(m)} {g : ι → Euc(n) × Euc(m) → ℝ}
  {xBar : Euc(n)} {yBar : Euc(m)}

/-- **Theorem 1.14 (Characterization of Fréchet differentiability)**: under the hypotheses of
Theorem 1.10, for any continuous local implicit solution map `y` with `y xBar = yBar`, the
following three properties are equivalent:
1. `y` is Fréchet differentiable at `xBar`,
2. for every `dx : EuclideanSpace ℝ (Fin n)`, the directional derivative `dirDeriv y xBar dx` lies
   in the equality-consistent affine subspace `equalityConsistentSubspace g xBar yBar dx`,
3. for every `dx` and every lower-level multiplier `lam ∈ lowerMultiplierSet F g xBar yBar`,
   `dirDeriv y xBar dx` is the unique solution in `equalityConsistentSubspace g xBar yBar dx` of
   the linearized orthogonality system `⟪∇_x L(lam) dx + ∇_y L(lam) dy, w - dy⟫ = 0` for all
   `w ∈ equalityConsistentSubspace g xBar yBar dx`. -/
theorem differentiableAt_implicitSolutionMap_tfae_of_mfcq_crcq_scoc
    (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hconv : ∀ i x, ConvexOn ℝ Set.univ (fun y ↦ g i (x, y)))
    (hF : ContDiff ℝ 1 F)
    (hVI : GameTheory.IsVariationalInequalitySol (lowerConstraintSet g xBar)
      (fun y ↦ F (xBar, y)) yBar)
    (hMFCQ : HasLowerMFCQ g xBar yBar)
    (hCRCQ : HasLowerCRCQ g xBar yBar)
    (hSCOC : HasSCOC F g xBar yBar)
    {y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hy_bar : y xBar = yBar) (hy_cont : ContinuousAt y xBar)
    (hy_vi : ∀ᶠ x in 𝓝 xBar,
      GameTheory.IsVariationalInequalitySol (lowerConstraintSet g x) (fun z ↦ F (x, z)) (y x)) :
    List.TFAE [
      DifferentiableAt ℝ y xBar,
      ∀ dx : EuclideanSpace ℝ (Fin n),
        dirDeriv y xBar dx ∈ equalityConsistentSubspace g xBar yBar dx,
      ∀ (dx : EuclideanSpace ℝ (Fin n)) (lam : ι → ℝ),
        lam ∈ lowerMultiplierSet F g xBar yBar →
        let L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) →
            EuclideanSpace ℝ (Fin m) :=
          fun p ↦ F p + ∑ i, lam i • ∇ (fun z ↦ g i (p.1, z)) p.2
        dirDeriv y xBar dx ∈ equalityConsistentSubspace g xBar yBar dx ∧
        (∀ w ∈ equalityConsistentSubspace g xBar yBar dx,
          inner ℝ (fderiv ℝ (fun u ↦ L (u, yBar)) xBar dx +
            fderiv ℝ (fun z ↦ L (xBar, z)) yBar (dirDeriv y xBar dx))
            (w - dirDeriv y xBar dx) = 0) ∧
        ∀ dy ∈ equalityConsistentSubspace g xBar yBar dx,
          (∀ w ∈ equalityConsistentSubspace g xBar yBar dx,
            inner ℝ (fderiv ℝ (fun u ↦ L (u, yBar)) xBar dx +
              fderiv ℝ (fun z ↦ L (xBar, z)) yBar dy) (w - dy) = 0) →
          dy = dirDeriv y xBar dx
    ] := by
  classical
  let E_y := Euc(m); let gx : ι → Euc(n) := fun i ↦ gradX(g i, xBar, yBar)
  let gy : ι → E_y := fun i ↦ gradY(g i, xBar, yBar)
  rcases exists_pc1_implicitSolutionMap_of_mfcq_crcq_scoc hg hconv hF hVI hMFCQ hCRCQ hSCOC with
    ⟨U, V, y₀, hU_open, hxBar_U, hV_open, hyBar_V, hy₀_pc1, _, hy₀_sol, _, _⟩
  have hy_ev_eq : y =ᶠ[𝓝 xBar] y₀ := by
    have hV_pre := hy_cont.preimage_mem_nhds (by rw [hy_bar]; exact hV_open.mem_nhds hyBar_V)
    filter_upwards [hU_open.mem_nhds hxBar_U, hV_pre, hy_vi] with x hxU hyV hvi
    exact (hy₀_sol x hxU).2.2 (y x) hyV hvi
  have hy_pc1 : IsPC1At y xBar := by
    rcases _root_.mem_nhds_iff.mp (inter_mem (hU_open.mem_nhds hxBar_U) hy_ev_eq) with
      ⟨U', hU'_sub, hU'_open, hxBar_U'⟩
    rcases hy₀_pc1.mono (fun x hx ↦ (hU'_sub hx).1) with ⟨hc, k, sel, hsel, hcov⟩
    exact ⟨U', hU'_open, hxBar_U', hc.congr fun x hx ↦ (hU'_sub hx).2, k, sel, hsel,
      fun x hx ↦ let ⟨i, hi⟩ := hcov x hx; ⟨i, ((hU'_sub hx).2).trans hi⟩⟩
  have hgi_le : ∀ (dx : Euc(n)), ∀ i ∈ ACS(g, xBar, yBar),
      ⟪gx i, dx⟫_ℝ + ⟪gy i, dirDeriv y xBar dx⟫_ℝ ≤ 0 := fun dx i hi ↦ by
    have hdir_y := (hy_pc1.exists_hasDirDerivAt dx).choose_spec.hasDirDerivAt_dirDeriv
    have hdir_g : HasDirDerivAt (fun x ↦ g i (x, y x))
        (⟪gx i, dx⟫_ℝ + ⟪gy i, dirDeriv y xBar dx⟫_ℝ) xBar dx := by
      have h1 := hasDirDerivAt_comp_prod
        (hy_bar.symm ▸ hasFDerivAt_prod_grad (hg i) xBar yBar) hdir_y
      simpa only [hy_bar, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', toDual_apply_apply] using h1
    refine le_of_tendsto hdir_g ?_
    filter_upwards [(tendsto_ray xBar dx).eventually hy_vi,
      self_mem_nhdsWithin] with t htvi (htp : 0 < t)
    simp only [smul_eq_mul, show g i (xBar, y xBar) = 0 by rw [hy_bar]; exact hi, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr htp.le) (htvi.1 i)
  let I_act : Finset ι := Finset.univ.filter fun i ↦ i ∈ ACS(g, xBar, yBar)
  have hI_act_iff : ∀ i : ι, i ∈ I_act ↔ i ∈ ACS(g, xBar, yBar) := fun i ↦ by simp [I_act]
  tfae_have 1 → 2 := fun hdiff dx i hi ↦ by
    have hlin : dirDeriv y xBar (-dx) = -dirDeriv y xBar dx := by
      rw [(HasFDerivAt.hasDirDerivAt hdiff.hasFDerivAt (-dx)).eq_dirDeriv,
        (HasFDerivAt.hasDirDerivAt hdiff.hasFDerivAt dx).eq_dirDeriv, map_neg]
    have h1 := hgi_le dx i hi; have h2 := hgi_le (-dx) i hi
    rw [hlin, inner_neg_right, inner_neg_right] at h2; linarith
  tfae_have 2 → 3 := fun h2 dx lam hlam ↦ by
    intro L; have hdy_mem := h2 dx
    have hlam_crit : lam ∈ criticalMultiplierSet F g xBar yBar dx := ⟨hlam, fun μ hμ ↦ by
      have hsum_eq : ∀ ν ∈ LMS(F, g, xBar, yBar),
          ∑ i : ι, ν i * ⟪gx i, dx⟫_ℝ = ⟪F (xBar, yBar), dirDeriv y xBar dx⟫_ℝ := fun ν hν ↦ by
        have h1 : ∑ i : ι, ν i * ⟪gx i, dx⟫_ℝ = -∑ i : ι, ν i * ⟪gy i, dirDeriv y xBar dx⟫_ℝ := by
          rw [← sum_neg_distrib]; refine sum_congr rfl fun i _ ↦ ?_
          by_cases h0 : ν i = 0; · simp [h0]
          · have h0' := hdy_mem i ((mul_eq_zero.mp (hν.2.2 i)).resolve_left h0)
            linarith [show ν i * (⟪gx i, dx⟫_ℝ + ⟪gy i, dirDeriv y xBar dx⟫_ℝ) = 0 by
              rw [h0', mul_zero]]
        rw [h1, show ∑ i : ι, ν i * ⟪gy i, dirDeriv y xBar dx⟫_ℝ =
            ⟪∑ i : ι, ν i • gy i, dirDeriv y xBar dx⟫_ℝ by simp [sum_inner, real_inner_smul_left],
          eq_neg_of_add_eq_zero_right hν.2.1, inner_neg_left, neg_neg]
      rw [hsum_eq μ hμ, hsum_eq lam hlam]⟩
    have havi := (dirDeriv_isLinearizedAVISol_of_mfcq_crcq_scoc hg hconv hF hVI hMFCQ hCRCQ hSCOC
      hy_bar hy_cont hy_vi dx hlam_crit).2.1
    have horth : ∀ w ∈ equalityConsistentSubspace g xBar yBar dx,
        ⟪fderiv ℝ (fun u ↦ L (u, yBar)) xBar dx +
          fderiv ℝ (fun z ↦ L (xBar, z)) yBar (dirDeriv y xBar dx),
          w - dirDeriv y xBar dx⟫_ℝ = 0 := fun w hw ↦ by
      have hw_K : w ∈ criticalCone g xBar yBar lam dx := ⟨fun i hi _ ↦ le_of_eq (hw i hi),
        fun i hp ↦ hw i ((mul_eq_zero.mp (hlam.2.2 i)).resolve_left hp.ne')⟩
      have hsym : (2 : ℝ) • dirDeriv y xBar dx - w ∈ equalityConsistentSubspace g xBar yBar dx :=
        fun i hi ↦ by rw [inner_sub_right, real_inner_smul_right]; linarith [hdy_mem i hi, hw i hi]
      have hge1 := havi.2 w hw_K
      have hge2 := havi.2 ((2 : ℝ) • dirDeriv y xBar dx - w) ⟨fun i hi _ ↦ le_of_eq (hsym i hi),
        fun i hp ↦ hsym i ((mul_eq_zero.mp (hlam.2.2 i)).resolve_left hp.ne')⟩
      rw [show (2 : ℝ) • dirDeriv y xBar dx - w - dirDeriv y xBar dx = -(w - dirDeriv y xBar dx) by
        module, inner_neg_right] at hge2; linarith
    refine ⟨hdy_mem, horth, fun dy' hdy'_mem hdy'_orth ↦ ?_⟩
    set u : E_y := dy' - dirDeriv y xBar dx
    have hu_0 : ∀ i ∈ ACS(g, xBar, yBar), ⟪gy i, u⟫_ℝ = 0 := fun i hi ↦ by
      rw [inner_sub_right]; linarith [hdy'_mem i hi, hdy_mem i hi]
    have hu_orth : ∀ v : E_y, (∀ i ∈ ACS(g, xBar, yBar), ⟪gy i, v⟫_ℝ = 0) →
        ⟪fderiv ℝ (fun z ↦ L (xBar, z)) yBar u, v⟫_ℝ = 0 := fun v hv ↦ by
      have h1 := hdy'_orth (dy' + v) fun i hi ↦ by
        rw [inner_add_right, hv i hi, add_zero]; exact hdy'_mem i hi
      have h2 := horth (dirDeriv y xBar dx + v) fun i hi ↦ by
        rw [inner_add_right, hv i hi, add_zero]; exact hdy_mem i hi
      rw [add_sub_cancel_left] at h1 h2
      have h3 : ⟪(fderiv ℝ (fun u ↦ L (u, yBar)) xBar dx +
            fderiv ℝ (fun z ↦ L (xBar, z)) yBar dy') -
          (fderiv ℝ (fun u ↦ L (u, yBar)) xBar dx +
            fderiv ℝ (fun z ↦ L (xBar, z)) yBar (dirDeriv y xBar dx)),
          v⟫_ℝ = 0 := by rw [inner_sub_left, h1, h2, sub_self]
      rwa [add_sub_add_left_eq_sub, ← map_sub] at h3
    rcases exists_linearIndependent_conic_combination_local gy lam hlam.1 with
      ⟨lam₀, hlam₀_nn, hlam₀_supp_lam, hlam₀_sum, hlam₀_li⟩
    have hlam₀_mem : lam₀ ∈ LMS(F, g, xBar, yBar) := ⟨hlam₀_nn, by
      dsimp only [gy] at hlam₀_sum; rw [hlam₀_sum]; exact hlam.2.1, fun i ↦ by
        by_cases h0 : lam₀ i = 0; · simp [h0]
        · simp [(mul_eq_zero.mp (hlam.2.2 i)).resolve_left (hlam₀_supp_lam i h0)]⟩
    let J₀ : Finset ι := Finset.univ.filter fun i ↦ lam₀ i ≠ 0
    have hJ₀_li : LinearIndependent ℝ (fun j : J₀ ↦ gy j.1) :=
      hlam₀_li.comp (fun j : J₀ ↦ ⟨j.1, (mem_filter.mp j.2).2⟩) fun _ _ h ↦
        Subtype.ext (congrArg (fun x : {i : ι // lam₀ i ≠ 0} ↦ x.1) h)
    rcases exists_finset_basis_extension gy hJ₀_li I_act with ⟨B, hJ₀B, hB_sub, hB_li, hB_span⟩
    have hB_act : (B : Set ι) ⊆ ACS(g, xBar, yBar) := fun i hi ↦
      (Finset.mem_union.mp (hB_sub hi)).elim
        (fun h ↦ (mul_eq_zero.mp (hlam₀_mem.2.2 i)).resolve_left (mem_filter.mp h).2)
        (fun h ↦ (hI_act_iff i).mp h)
    have hB_scoc : B ∈ SCOC(F, g, xBar, yBar) :=
      ⟨hB_act, ⟨lam₀, hlam₀_mem, fun i hi ↦ hJ₀B (mem_filter.mpr ⟨mem_univ _, hi⟩)⟩, hB_li⟩
    let L₀_y : E_y → E_y := fun z ↦ F (xBar, z) + ∑ i : ι, lam₀ i • gradY(g i, xBar, z)
    have hu_orth₀ : ∀ v : E_y, (∀ j : B, ⟪gy j.1, v⟫_ℝ = 0) → ⟪fderiv ℝ L₀_y yBar u, v⟫_ℝ = 0 :=
      fun v hv ↦ by
        have hv_all : ∀ i ∈ ACS(g, xBar, yBar), ⟪gy i, v⟫_ℝ = 0 := fun i hi ↦ by
          have hmem : gy i ∈ span ℝ (gy '' (B : Set ι)) := by
            rw [hB_span]
            exact Submodule.subset_span ⟨i, mem_coe.mpr (Finset.mem_union_right _
              ((hI_act_iff i).mpr hi)), rfl⟩
          exact Submodule.span_induction
            (fun _ ⟨j, hj, hjeq⟩ ↦ hjeq ▸ hv ⟨j, mem_coe.mp hj⟩) (by simp)
            (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
            (fun a _ _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hmem
        have hcrcq := inner_sub_lagrangian_fderiv_eq_zero_of_crcq hg hCRCQ hlam hlam₀_mem (0, u) v
          fun j hj ↦ hv_all j (hj.elim
            (fun h ↦ (mul_eq_zero.mp (hlam.2.2 j)).resolve_left h)
            (fun h ↦ (mul_eq_zero.mp (hlam₀_mem.2.2 j)).resolve_left h))
        have hfd_sub : fderiv ℝ (fun z ↦ L (xBar, z)) yBar u - fderiv ℝ L₀_y yBar u =
            ∑ i : ι, (lam i - lam₀ i) • fderiv ℝ
              (fun p : Euc(n) × E_y ↦ gradY(g i, p.1, p.2)) (xBar, yBar) (0, u) := by
          have h1 := fderiv_lagY_eq (xBar := xBar) (yBar := yBar) hg hF lam
          have h2 := fderiv_lagY_eq (xBar := xBar) (yBar := yBar) hg hF lam₀
          change (fderiv ℝ (fun z ↦ F (xBar, z) + ∑ i, lam i • gradY(g i, xBar, z)) yBar) u -
            (fderiv ℝ (fun z ↦ F (xBar, z) + ∑ i, lam₀ i • gradY(g i, xBar, z)) yBar) u = _
          rw [h1, h2]; simp only [coe_add, coe_sum, coe_smul, Pi.add_apply, Finset.sum_apply,
            Pi.smul_apply, add_sub_add_left_eq_sub, ← sum_sub_distrib]
          refine sum_congr rfl fun i _ ↦ ?_; rw [← sub_smul]; congr 1
          have hc := ((contDiff_grad_snd (hg i)).differentiable one_ne_zero
            (xBar, yBar)).hasFDerivAt.comp yBar
            (show HasFDerivAt (fun z ↦ (xBar, z)) ((0 : E_y →L[ℝ] Euc(n)).prod (idL E_y)) yBar from
              (hasFDerivAt_const xBar yBar).prodMk (hasFDerivAt_id yBar))
          change (fderiv ℝ ((fun p : Euc(n) × E_y ↦ gradY(g i, p.1, p.2)) ∘
            Prod.mk xBar) yBar) u = _
          rw [hc.fderiv]; rfl
        have h0 := hu_orth v hv_all
        rw [← hfd_sub, inner_sub_left, h0, zero_sub, neg_eq_zero] at hcrcq; exact hcrcq
    have hmem_spanB : fderiv ℝ L₀_y yBar u ∈ span ℝ (range fun j : B ↦ gy j.1) := by
      rw [← Submodule.orthogonal_orthogonal (span ℝ (range fun j : B ↦ gy j.1)),
        Submodule.mem_orthogonal]
      intro v hv; rw [real_inner_comm]
      exact hu_orth₀ v fun j ↦
        (Submodule.mem_orthogonal _ v).mp hv _ (Submodule.subset_span ⟨j, rfl⟩)
    rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hmem_spanB with ⟨μ, hμ⟩
    rcases hSCOC with ⟨s, _, hs_det⟩
    let H_y : Matrix (Fin m) (Fin m) ℝ := fun a b ↦ (fderiv ℝ L₀_y yBar (eUnit b 1)).ofLp a
    let G_B : Matrix (Fin m) B ℝ := fun a j ↦ (gy j.1).ofLp a
    have hdet_ne : (kktOM H_y G_B).det ≠ 0 := by
      have hpos := hs_det B hB_scoc lam₀ hlam₀_mem
        (fun i hi ↦ hJ₀B (mem_filter.mpr ⟨mem_univ _, hi⟩))
      dsimp only at hpos; intro h0; rw [h0, mul_zero] at hpos; linarith
    have hmul0 : kktOM H_y G_B *ᵥ Sum.elim u.ofLp (fun j : B ↦ -μ j) = 0 := by
      rw [kktOrientationMatrix_mulVec_elim]; ext x; cases x with
      | inl a =>
        simp only [Sum.elim_inl, Pi.zero_apply,
          show ∑ j : B, μ j • gy j.1 = fderiv ℝ L₀_y yBar u by
            simpa [Finsupp.sum_fintype] using hμ, sub_self, WithLp.ofLp_zero]
      | inr j => simp only [Sum.elim_inr, Pi.zero_apply, hu_0 j.1 (hB_act j.2), neg_zero]
    have hvec0 := congrArg ((kktOM H_y G_B)⁻¹ *ᵥ ·) hmul0
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne), one_mulVec,
      mulVec_zero] at hvec0
    exact sub_eq_zero.mp (WithLp.ofLp_injective _ (funext fun a ↦ congr_fun hvec0 (Sum.inl a)))
  tfae_have 3 → 1 := fun h3 ↦ by
    rcases scocIndexFamilies_nonempty_of_mfcq hg hconv hVI hMFCQ with ⟨J, hJ⟩
    rcases hJ.2.1 with ⟨lam₀, hlam₀, hlam₀_supp⟩
    rcases exists_finset_basis_extension gy hJ.2.2 I_act with ⟨B, hJB, hB_sub, hB_li, hB_span⟩
    have hB_act : (B : Set ι) ⊆ ACS(g, xBar, yBar) := fun i hi ↦
      (Finset.mem_union.mp (hB_sub hi)).elim (fun h ↦ hJ.1 h) fun h ↦ (hI_act_iff i).mp h
    have hB_scoc : B ∈ SCOC(F, g, xBar, yBar) :=
      ⟨hB_act, ⟨lam₀, hlam₀, fun i hi ↦ hJB (hlam₀_supp i hi)⟩, hB_li⟩
    let L₀ : Euc(n) × E_y → E_y := fun p ↦ F p + ∑ i : ι, lam₀ i • gradY(g i, p.1, p.2)
    let Lx : Euc(n) →L[ℝ] E_y := fderiv ℝ (fun u ↦ L₀ (u, yBar)) xBar
    let Ly : E_y →L[ℝ] E_y := fderiv ℝ (fun z ↦ L₀ (xBar, z)) yBar
    let H_y : Matrix (Fin m) (Fin m) ℝ := fun a b ↦ (Ly (eUnit b 1)).ofLp a
    let G_B : Matrix (Fin m) B ℝ := fun a j ↦ (gy j.1).ofLp a
    rcases hSCOC with ⟨s, _, hs_det⟩
    have hdet_ne : (kktOM H_y G_B).det ≠ 0 := by
      have hpos := hs_det B hB_scoc lam₀ hlam₀ (fun i hi ↦ hJB (hlam₀_supp i hi))
      dsimp only at hpos; intro h0; rw [h0, mul_zero] at hpos; linarith
    let rhs : Euc(n) →ₗ[ℝ] (Fin m ⊕ B → ℝ) :=
      { toFun := fun dx ↦ Sum.elim (-(Lx dx)).ofLp (fun j : B ↦ ⟪gx j.1, dx⟫_ℝ)
        map_add' := fun dx₁ dx₂ ↦ by
          ext x; cases x with
          | inl a =>
            dsimp only [E_y]
            simp [map_add, WithLp.ofLp_neg, WithLp.ofLp_add]; ring
          | inr j => simp [inner_add_right]
        map_smul' := fun r dx ↦ by
          ext x; cases x with
          | inl a =>
            dsimp only [E_y]
            simp [map_smul, WithLp.ofLp_neg]; rfl
          | inr j => simp [real_inner_smul_right] }
    let Tlin : Euc(n) →ₗ[ℝ] Euc(m) :=
      { toFun := fun dx ↦ WithLp.toLp 2 fun a ↦ ((kktOM H_y G_B)⁻¹ *ᵥ rhs dx) (Sum.inl a)
        map_add' := fun dx₁ dx₂ ↦ by ext a; simp [map_add, mulVec_add]
        map_smul' := fun r dx ↦ by ext a; simp [map_smul, mulVec_smul] }
    rw [differentiableAt_iff_linear_dirDeriv_of_isBDifferentiableAt hy_pc1.isBDifferentiableAt]
    refine ⟨Tlin.toContinuousLinearMap, fun dx ↦ ?_⟩
    rcases h3 dx lam₀ hlam₀ with ⟨hdy_mem, hdy_orth, _⟩; set dy := dirDeriv y xBar dx
    have horth_B : ∀ v : E_y, (∀ j : B, ⟪gy j.1, v⟫_ℝ = 0) → ⟪Lx dx + Ly dy, v⟫_ℝ = 0 :=
      fun v hv ↦ by
        have hv_all : ∀ i ∈ ACS(g, xBar, yBar), ⟪gy i, v⟫_ℝ = 0 := fun i hi ↦ by
          have hmem : gy i ∈ span ℝ (gy '' (B : Set ι)) := by
            rw [hB_span]
            exact Submodule.subset_span ⟨i, mem_coe.mpr (Finset.mem_union_right _
              ((hI_act_iff i).mpr hi)), rfl⟩
          exact Submodule.span_induction
            (fun _ ⟨j, hj, hjeq⟩ ↦ hjeq ▸ hv ⟨j, mem_coe.mp hj⟩) (by simp)
            (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
            (fun a _ _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hmem
        simpa [add_sub_cancel_left] using hdy_orth (dy + v) fun i hi ↦ by
          rw [inner_add_right, hv_all i hi, add_zero]; exact hdy_mem i hi
    have hmem_spanB : Lx dx + Ly dy ∈ span ℝ (range fun j : B ↦ gy j.1) := by
      rw [← Submodule.orthogonal_orthogonal (span ℝ (range fun j : B ↦ gy j.1)),
        Submodule.mem_orthogonal]
      intro v hv; rw [real_inner_comm]
      exact horth_B v fun j ↦
        (Submodule.mem_orthogonal _ v).mp hv _ (Submodule.subset_span ⟨j, rfl⟩)
    rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hmem_spanB with ⟨μ, hμ⟩
    have hsys : kktOM H_y G_B *ᵥ Sum.elim dy.ofLp (fun j : B ↦ -μ j) = rhs dx := by
      rw [kktOrientationMatrix_mulVec_elim]; ext x; cases x with
      | inl a =>
        simp only [Sum.elim_inl, rhs, LinearMap.coe_mk, AddHom.coe_mk,
          show ∑ j : B, μ j • gy j.1 = Lx dx + Ly dy by simpa [Finsupp.sum_fintype] using hμ,
          show Ly dy - (Lx dx + Ly dy) = -(Lx dx) by abel]
      | inr j =>
        simp only [Sum.elim_inr, rhs, LinearMap.coe_mk, AddHom.coe_mk]
        linarith [hdy_mem j.1 (hB_act j.2)]
    have hsol := congrArg ((kktOM H_y G_B)⁻¹ *ᵥ ·) hsys
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne), one_mulVec] at hsol
    ext a; exact congr_fun hsol (Sum.inl a)
  tfae_finish

end Theorem1_14

/-! ### 2. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- **Concrete non-vacuity witnesses** for Theorems 1.10, 1.11, and 1.14 on `Euc(1) × Euc(1)` with
one active inequality constraint `g 0 (x, y) = -y 0 ≤ 0`:
1. **Smooth active witness** (`F₁(x, y) = x + y + 1`, `(xBar, yBar) = (0, 0)`): satisfies all
   hypotheses of Theorems 1.10, 1.11, and 1.14, with `y₁(x) = 0` solving the lower-level VI on a
   neighborhood of `0` and Fréchet differentiable at `0`.
2. **Active-switching kink witness** (`F₂(x, y) = x + y`, `(xBar, yBar) = (0, 0)`): satisfies all
   hypotheses of Theorems 1.10, 1.11, and 1.14, with `y₂(x) = max(-x, 0)` solving the lower-level
   VI globally, continuous at `0`, and not Fréchet differentiable at `0`. -/
theorem exists_witness_mfcq_crcq_scoc_implicitProgram :
    let g : Fin 1 → Euc(1) × Euc(1) → ℝ := fun _ p ↦ -p.2.ofLp 0
    let F₁ : Euc(1) × Euc(1) → Euc(1) := fun p ↦ WithLp.toLp 2 fun _ ↦ p.1.ofLp 0 + p.2.ofLp 0 + 1
    let F₂ : Euc(1) × Euc(1) → Euc(1) := fun p ↦ WithLp.toLp 2 fun _ ↦ p.1.ofLp 0 + p.2.ofLp 0
    let y₁ : Euc(1) → Euc(1) := fun _ ↦ 0
    let y₂ : Euc(1) → Euc(1) := fun x ↦ WithLp.toLp 2 fun _ ↦ max (-x.ofLp 0) 0
    (∀ i, ContDiff ℝ 2 (g i)) ∧
    (∀ i x, ConvexOn ℝ Set.univ (fun y ↦ g i (x, y))) ∧
    HasLowerMFCQ g 0 0 ∧
    HasLowerCRCQ g 0 0 ∧
    (ContDiff ℝ 1 F₁ ∧
      GameTheory.IsVariationalInequalitySol (lowerConstraintSet g 0) (fun y ↦ F₁ (0, y)) 0 ∧
      HasSCOC F₁ g 0 0 ∧
      DifferentiableAt ℝ y₁ 0 ∧
      ∀ᶠ x in 𝓝 (0 : Euc(1)),
        GameTheory.IsVariationalInequalitySol (lowerConstraintSet g x) (fun z ↦ F₁ (x, z))
          (y₁ x)) ∧
    (ContDiff ℝ 1 F₂ ∧
      GameTheory.IsVariationalInequalitySol (lowerConstraintSet g 0) (fun y ↦ F₂ (0, y)) 0 ∧
      HasSCOC F₂ g 0 0 ∧
      ContinuousAt y₂ 0 ∧
      ¬DifferentiableAt ℝ y₂ 0 ∧
      ∀ x, GameTheory.IsVariationalInequalitySol (lowerConstraintSet g x) (fun z ↦ F₂ (x, z))
        (y₂ x)) := by
  intro g F₁ F₂ y₁ y₂
  let e₀ : Euc(1) := eUnit 0 1
  have hcoord : ∀ v : Euc(1), ⟪e₀, v⟫_ℝ = v.ofLp 0 := fun v ↦ by
    simpa [e₀, EuclideanSpace.basisFun_apply] using EuclideanSpace.basisFun_inner (Fin 1) ℝ v 0
  have hgrad_g : ∀ (i : Fin 1) (x y : Euc(1)), gradY(g i, x, y) = -e₀ := fun i x y ↦ by
    have hfd : HasFDerivAt (fun z : Euc(1) ↦ g i (x, z)) (toDual ℝ Euc(1) (-e₀)) y := by
      have h1 : (fun z : Euc(1) ↦ g i (x, z)) = fun z ↦ (toDual ℝ Euc(1) (-e₀)) z :=
        funext fun z ↦ by simp [g, toDual_apply_apply, hcoord]
      rw [h1]; exact (toDual ℝ Euc(1) (-e₀)).hasFDerivAt
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient
  have hg_c2 : ∀ i, ContDiff ℝ 2 (g i) := fun i ↦ by
    have h1 : g i = fun p ↦ -(toDual ℝ Euc(1) e₀) p.2 := funext fun p ↦ by
      simp [g, toDual_apply_apply, hcoord]
    rw [h1]; exact ((toDual ℝ Euc(1) e₀).contDiff.comp contDiff_snd).neg
  have hg_conv : ∀ i x, ConvexOn ℝ univ (fun y ↦ g i (x, y)) := fun i x ↦
    ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ by
      simp only [g, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith⟩
  have hMFCQ : HasLowerMFCQ g 0 0 := ⟨e₀, fun i _ ↦ by
    rw [hgrad_g i 0 0, inner_neg_left, hcoord]; norm_num [e₀]⟩
  have hCRCQ : HasLowerCRCQ g 0 0 := ⟨univ, univ_mem, fun J _ p _ ↦ by
    have hconst : ∀ q : Euc(1) × Euc(1),
        (fun i : Fin 1 ↦ gradY(g i, q.1, q.2)) = fun _ ↦ -e₀ :=
      fun q ↦ funext fun i ↦ hgrad_g i q.1 q.2
    rw [hconst p, hconst (0, 0)]⟩
  let A : Euc(1) × Euc(1) →L[ℝ] Euc(1) :=
    ContinuousLinearMap.fst ℝ Euc(1) Euc(1) + ContinuousLinearMap.snd ℝ Euc(1) Euc(1)
  have hF₁_c1 : ContDiff ℝ 1 F₁ := by
    rw [show F₁ = fun p ↦ A p + e₀ from funext fun p ↦ by
      ext k; fin_cases k; simp [F₁, A, e₀, EuclideanSpace.single]]
    exact A.contDiff.add contDiff_const
  have hF₂_c1 : ContDiff ℝ 1 F₂ := by
    rw [show F₂ = fun p ↦ A p from funext fun p ↦ by ext k; fin_cases k; simp [F₂, A]]
    exact A.contDiff
  have hscoc_of_id : ∀ (F : Euc(1) × Euc(1) → Euc(1)),
      (∀ z : Euc(1), F (0, z) = z + F (0, 0)) → HasSCOC F g 0 0 := fun F hF_shift ↦ by
    refine ⟨1, Or.inl rfl, fun J _ lam _ _ ↦ ?_⟩
    dsimp only; rw [one_mul]
    have hLy : fderiv ℝ (fun y : Euc(1) ↦ F (0, y) + ∑ i : Fin 1, lam i • gradY(g i, 0, y)) 0 =
        idL Euc(1) := by
      have hfun : (fun y : Euc(1) ↦ F (0, y) + ∑ i : Fin 1, lam i • gradY(g i, 0, y)) =
          fun y ↦ y + (F (0, 0) + lam 0 • (-e₀)) := funext fun y ↦ by
        rw [hF_shift y, Fin.sum_univ_one, hgrad_g 0 0 y]; abel
      rw [hfun]; exact ((hasFDerivAt_id (0 : Euc(1))).add_const _).fderiv
    let H_y : Matrix (Fin 1) (Fin 1) ℝ := fun a b ↦ ((fderiv ℝ (fun y : Euc(1) ↦
      F (0, y) + ∑ i : Fin 1, lam i • gradY(g i, 0, y)) 0) (eUnit b 1)).ofLp a
    let G_J : Matrix (Fin 1) J ℝ := fun a j ↦ (gradY(g j.1, 0, 0)).ofLp a
    have hH1 : H_y = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      dsimp only [H_y]; rw [hLy]; ext a b; fin_cases a; fin_cases b; simp [EuclideanSpace.single]
    change 0 < (kktOM H_y G_J).det
    have : Invertible (1 : Matrix (Fin 1) (Fin 1) ℝ) := invertibleOne
    rw [kktOrientationMatrix_eq_fromBlocks, hH1, det_fromBlocks₁₁, det_one, one_mul]
    simp only [invOf_one, Matrix.mul_one, Matrix.neg_mul, sub_neg_eq_add, zero_add]
    by_cases h0 : (0 : Fin 1) ∈ J
    · have : Unique J := ⟨⟨⟨0, h0⟩⟩, fun ⟨a, _⟩ ↦ by fin_cases a; rfl⟩
      rw [Matrix.det_unique, Matrix.mul_apply, Fin.sum_univ_one, Matrix.transpose_apply]
      simp [G_J, hgrad_g, e₀, EuclideanSpace.single]
    · have : IsEmpty J := ⟨fun ⟨a, ha⟩ ↦ by fin_cases a; exact h0 ha⟩
      simp
  have hF₁_vi_ev : ∀ᶠ x in 𝓝 (0 : Euc(1)), VI (LCS(g, x)) (fun z ↦ F₁ (x, z)) (y₁ x) := by
    filter_upwards [ball_mem_nhds (0 : Euc(1)) one_pos] with x hx
    refine ⟨fun _ ↦ by simp [g, y₁], fun w hw ↦ ?_⟩
    have hw0 : 0 ≤ w.ofLp 0 := by have := hw 0; dsimp [g] at this; linarith
    have hx_lt : |x.ofLp 0| < 1 := by
      have h1 : ‖x.ofLp 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
      rw [Real.norm_eq_abs] at h1; rw [mem_ball_zero_iff] at hx; linarith
    have h1 : ⟪F₁ (x, 0), w - 0⟫_ℝ = (x.ofLp 0 + 1) * w.ofLp 0 := by
      rw [sub_zero, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_one]; simp [F₁]; ring
    rw [show y₁ x = 0 from rfl, h1]
    exact mul_nonneg (by linarith [neg_abs_le (x.ofLp 0)]) hw0
  have hF₂_vi_all : ∀ x, VI (LCS(g, x)) (fun z ↦ F₂ (x, z)) (y₂ x) := fun x ↦ by
    refine ⟨fun _ ↦ by simp [g, y₂], fun w hw ↦ ?_⟩
    have hw0 : 0 ≤ w.ofLp 0 := by have := hw 0; dsimp [g] at this; linarith
    have h1 : ⟪F₂ (x, y₂ x), w - y₂ x⟫_ℝ =
        (x.ofLp 0 + max (-x.ofLp 0) 0) * (w.ofLp 0 - max (-x.ofLp 0) 0) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one]
      simp [F₂, y₂]; ring
    rw [h1]
    rcases le_total (-x.ofLp 0) 0 with hle | hge
    · rw [max_eq_right hle, add_zero, sub_zero]; exact mul_nonneg (by linarith) hw0
    · rw [max_eq_left hge, add_neg_cancel, zero_mul]
  have hy₂_0 : y₂ 0 = 0 := by ext k; fin_cases k; simp [y₂]
  have hy₂_cont : ContinuousAt y₂ 0 :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp (continuous_pi fun _ ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).neg).max continuous_const)).continuousAt
  have hy₂_ndiff : ¬DifferentiableAt ℝ y₂ 0 := fun hdiff ↦ by
    have hpos : HasDirDerivAt y₂ 0 0 e₀ := by
      rw [hasDirDerivAt_def]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hval : y₂ (0 + t • e₀) = 0 := by
        ext k; fin_cases k
        simp [y₂, e₀, EuclideanSpace.single, max_eq_right (neg_nonpos.mpr ht.le)]
      rw [hval, hy₂_0, sub_self, smul_zero]
    have hneg : HasDirDerivAt y₂ e₀ 0 (-e₀) := by
      rw [hasDirDerivAt_def]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hval : y₂ (0 + t • (-e₀)) = t • e₀ := by
        ext k; fin_cases k
        simp [y₂, e₀, EuclideanSpace.single, max_eq_left ht.le]
      rw [hval, hy₂_0, sub_zero, inv_smul_smul₀ ht.ne']
    have he1 := tendsto_nhds_unique (HasFDerivAt.hasDirDerivAt hdiff.hasFDerivAt e₀) hpos
    have he2 := tendsto_nhds_unique (HasFDerivAt.hasDirDerivAt hdiff.hasFDerivAt (-e₀)) hneg
    rw [map_neg, he1, neg_zero] at he2
    have h01 := congrArg (fun v : Euc(1) ↦ v.ofLp 0) he2
    simp [e₀, EuclideanSpace.single] at h01
  refine ⟨hg_c2, hg_conv, hMFCQ, hCRCQ,
    ⟨hF₁_c1, hF₁_vi_ev.self_of_nhds,
      hscoc_of_id F₁ fun z ↦ by ext k; fin_cases k; simp [F₁],
      differentiableAt_const 0, hF₁_vi_ev⟩,
    ⟨hF₂_c1, by simpa only [hy₂_0] using hF₂_vi_all 0,
      hscoc_of_id F₂ fun z ↦ by ext k; fin_cases k; simp [F₂],
      hy₂_cont, hy₂_ndiff, hF₂_vi_all⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2604_20988
