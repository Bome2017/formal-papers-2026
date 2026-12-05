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
public import Papers.arxiv_2604_20988.PiecewiseSmooth
public import Papers.arxiv_2604_20988.ParametricProjection
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Normal Map Orientation, CRCQ Hessian Invariance, and Conjugate Polyhedral Cones

Coherent orientation of Robinson's normal map under MFCQ, CRCQ, and SCOC, CRCQ Hessian
invariance across lower-level multipliers, critical-cone multiplier independence at `dx = 0`,
and the conjugate polyhedral normal-map representation of `H'_v(xBar, vBar; ·)` under standard
Lean axioms.

## Source correspondence

- `ch4.tex`: Sections 1.6–1.7.

## Formalization Notes

None.
-/

public section

open Filter Set Metric Matrix
open GameTheory (IsVariationalInequalitySol hilbertProjection hilbertProjection_mem
  eq_hilbertProjection_iff)
open InnerProductSpace (toDual toDual_apply_apply)
open Finset (mem_filter sum_congr sum_subset sum_coe_sort sum_sub_distrib sum_add_distrib
  sum_neg_distrib smul_sum mul_sum sum_eq_zero sum_nonpos sum_lt_sum mem_insert_self
  sum_insert sum_const_zero mem_univ subset_univ mem_insert_of_mem mem_coe mem_image
  mem_attach coe_subset)
open ContinuousLinearMap (coe_id' proj_apply smulRight_apply)
open Submodule (span)
open FunLike (coe_add coe_sub coe_sum coe_smul)
open WithLp (ofLp_add ofLp_sum)
open scoped Topology BigOperators Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2604_20988

local notation "Euc(" k ")" => EuclideanSpace ℝ (Fin k)
local notation "idL" => ContinuousLinearMap.id ℝ
local notation "eUnit" => EuclideanSpace.single
local notation "gradY(" f ", " x ", " y ")" => ∇ (fun z ↦ f (x, z)) y
local notation "hessY(" f ", " x ", " y ")" => fderiv ℝ (fun z ↦ ∇ (fun w ↦ f (x, w)) z) y
local notation "projCLM(" J ", " j ")" => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) j
local notation "LCS(" g ", " x ")" => lowerConstraintSet g x
local notation "SCOC(" F ", " g ", " x ", " y ")" => scocIndexFamilies F g x y
local notation "LMS(" F ", " g ", " x ", " y ")" => lowerMultiplierSet F g x y
local notation "ACS(" g ", " x ", " y ")" => activeConstraintSet g x y
local notation "basisM(" m ")" => OrthonormalBasis.toBasis (EuclideanSpace.basisFun (Fin m) ℝ)
local notation "VI" => IsVariationalInequalitySol
local notation "hProj" => hilbertProjection
local notation "kktOM" => kktOrientationMatrix

variable {n m : ℕ} {ι : Type*} {g : ι → Euc(n) × Euc(m) → ℝ} {F : Euc(n) × Euc(m) → Euc(m)}
  {xBar : Euc(n)} {yBar : Euc(m)}

private lemma tendsto_sum_r {κ α : Type*} {F : Filter α} (s : Finset κ) (f : κ → α → ℝ)
    (l : κ → ℝ) (hf : ∀ k ∈ s, Tendsto (f k) F (𝓝 (l k))) :
    Tendsto (fun t ↦ ∑ k ∈ s, f k t) F (𝓝 (∑ k ∈ s, l k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert k s hk ih =>
    simp only [sum_insert hk]; exact (hf k (mem_insert_self k s)).add
      (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

private lemma kktOM_eq {m : ℕ} {J : Type*} (H : Matrix (Fin m) (Fin m) ℝ)
    (G : Matrix (Fin m) J ℝ) : kktOM H G = fromBlocks H G (-Gᵀ) 0 := rfl

private lemma diffAt_snd_on {n m : ℕ} {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    {f : Euc(n) × Euc(m) → E₃} {W : Set (Euc(n) × Euc(m))} {x : Euc(n)} {y : Euc(m)}
    (hW : IsOpen W) (hmem : (x, y) ∈ W) (hf : ContDiffOn ℝ 1 f W) :
    DifferentiableAt ℝ (fun z ↦ f (x, z)) y :=
  differentiableAt_snd_of_differentiableAt
    ((hf.contDiffAt (hW.mem_nhds hmem)).differentiableAt one_ne_zero)

private abbrev KKTEq (g : ι → Euc(n) × Euc(m) → ℝ) (J : Finset ι) (p : Euc(n) × Euc(m))
    (y : Euc(m)) (μ : J → ℝ) : Prop :=
  y - p.2 + ∑ j : J, μ j • gradY(g j.1, p.1, y) = 0 ∧ ∀ j : J, g j.1 (p.1, y) = 0

private noncomputable def mCLM {m : ℕ} (L : Euc(m) →L[ℝ] Euc(m)) : Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toMatrix basisM(m) basisM(m) L.toLinearMap

private lemma mCLM_apply {m : ℕ} (L : Euc(m) →L[ℝ] Euc(m)) (a b : Fin m) :
    mCLM L a b = (L (eUnit b 1)).ofLp a := by
  simp [mCLM, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]

private lemma mCLM_mulVec {m : ℕ} (L : Euc(m) →L[ℝ] Euc(m)) (y : Euc(m)) :
    mCLM L *ᵥ y.ofLp = (L y).ofLp := by
  ext a
  have ha := congr_fun (LinearMap.toMatrix_mulVec_repr basisM(m) basisM(m) L.toLinearMap y) a
  rw [show ⇑(basisM(m).repr y) = y.ofLp from funext fun _ ↦ by
    simp [EuclideanSpace.basisFun_repr]] at ha; simpa [mCLM, EuclideanSpace.basisFun_repr] using ha

private lemma fderiv_lagY [Fintype ι] (hg : ∀ i, ContDiff ℝ 2 (g i)) (hF : ContDiff ℝ 1 F)
    (lam : ι → ℝ) :
    fderiv ℝ (fun y ↦ F (xBar, y) + ∑ i : ι, lam i • gradY(g i, xBar, y)) yBar =
      fderiv ℝ (fun z ↦ F (xBar, z)) yBar - idL Euc(m) +
        (idL Euc(m) + ∑ i : ι, lam i • hessY(g i, xBar, yBar)) := by
  convert ((differentiableAt_snd_of_differentiableAt
      (hF.differentiable one_ne_zero (xBar, yBar))).hasFDerivAt.fun_add
    (HasFDerivAt.fun_sum fun i _ ↦ (differentiableAt_snd_of_differentiableAt
      ((contDiff_grad_snd (hg i)).differentiable
        one_ne_zero (xBar, yBar))).hasFDerivAt.const_smul (lam i))).fderiv using 1
  ext _; simp only [coe_add, coe_sub, Pi.add_apply, Pi.sub_apply]; abel_nf

/-! ### 1. Normal Map `PC¹` Regularity and Coherent Orientation under SCOC -/

private lemma sel_fd_eq (hg : ∀ i, ContDiff ℝ 2 (g i)) {J : Finset ι}
    {lam : ι → ℝ} {y_J : Euc(n) × Euc(m) → Euc(m)} {μ_J : Euc(n) × Euc(m) → (J → ℝ)}
    {W : Set (Euc(n) × Euc(m))} (hW_open : IsOpen W) (hW_mem : (xBar, yBar - F (xBar, yBar)) ∈ W)
    (hy_c1 : ContDiffOn ℝ 1 y_J W) (hμ_c1 : ContDiffOn ℝ 1 μ_J W)
    (hy_bar : y_J (xBar, yBar - F (xBar, yBar)) = yBar)
    (hμ_bar : ∀ j : J, μ_J (xBar, yBar - F (xBar, yBar)) j = lam j.1)
    (hkkt : ∀ p ∈ W, KKTEq g J p (y_J p) (μ_J p)) :
    let E_y := Euc(m); let vBar : E_y := yBar - F (xBar, yBar)
    let Dy := fderiv ℝ (fun v ↦ y_J (xBar, v)) vBar
    let Dμ := fderiv ℝ (fun v ↦ μ_J (xBar, v)) vBar
    let Q_op : E_y →L[ℝ] E_y := idL E_y + ∑ j : J, lam j.1 • hessY(g j.1, xBar, yBar)
    (∀ dv : E_y, Q_op (Dy dv) + ∑ j : J, (Dμ dv j) • gradY(g j.1, xBar, yBar) = dv) ∧
      (∀ j : J, ∀ dv : E_y, ⟪gradY(g j.1, xBar, yBar), Dy dv⟫_ℝ = 0) := by
  intro E_y vBar Dy Dμ Q_op
  have hW_v : {v : E_y | (xBar, v) ∈ W} ∈ 𝓝 vBar :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds (hW_open.mem_nhds hW_mem)
  have hy_v := diffAt_snd_on hW_open hW_mem hy_c1; have hμ_v := diffAt_snd_on hW_open hW_mem hμ_c1
  refine ⟨fun dv ↦ ?_, fun j dv ↦ ?_⟩
  · have h2 : HasFDerivAt
        (fun v : E_y ↦ ∑ j : J, μ_J (xBar, v) j • gradY(g j.1, xBar, y_J (xBar, v)))
        (∑ j : J, (lam j.1 • (hessY(g j.1, xBar, yBar)).comp Dy +
          ((projCLM(J, j)).comp Dμ).smulRight (gradY(g j.1, xBar, yBar)))) vBar :=
      HasFDerivAt.fun_sum fun j _ ↦ by
        have hfd_y : HasFDerivAt (fun z ↦ gradY(g j.1, xBar, z))
            (hessY(g j.1, xBar, yBar)) (y_J (xBar, vBar)) := hy_bar.symm ▸
          (differentiableAt_snd_of_differentiableAt
            ((contDiff_grad_snd (hg j.1)).differentiable
              one_ne_zero (xBar, yBar))).hasFDerivAt
        simpa [vBar, hy_bar, hμ_bar j] using ((projCLM(J, j)).hasFDerivAt.comp vBar
          hμ_v.hasFDerivAt).fun_smul (hfd_y.comp vBar hy_v.hasFDerivAt)
    have h := congrArg (fun L : E_y →L[ℝ] E_y ↦ L dv)
      (((hy_v.hasFDerivAt.fun_sub (hasFDerivAt_id vBar)).fun_add h2).unique
        ((hasFDerivAt_const (0 : E_y) vBar).congr_of_eventuallyEq
          (mem_of_superset hW_v fun v hv ↦ (hkkt (xBar, v) hv).1)))
    simp only [coe_add, coe_sub, ContinuousLinearMap.coe_comp, coe_id', coe_sum, coe_smul,
      smulRight_apply, proj_apply, zero_apply, Pi.add_apply, Pi.sub_apply, Function.comp_apply,
      id_eq, Finset.sum_apply, Pi.smul_apply] at h; rw [sum_add_distrib] at h
    rw [show Q_op (Dy dv) = Dy dv + ∑ j : J, lam j.1 • hessY(g j.1, xBar, yBar) (Dy dv) by
      simp [Q_op], ← sub_eq_zero, ← h]; abel
  · have hgj : HasFDerivAt (fun z ↦ g j.1 (xBar, z)) (toDual ℝ E_y (gradY(g j.1, xBar, yBar)))
        (y_J (xBar, vBar)) := hy_bar.symm ▸ hasFDerivAt_snd_toDual_grad (hg j.1) xBar yBar
    have hfd0 : HasFDerivAt ((fun z ↦ g j.1 (xBar, z)) ∘ (fun v : E_y ↦ y_J (xBar, v)))
        (0 : StrongDual ℝ E_y) vBar := (hasFDerivAt_const (0 : ℝ) vBar).congr_of_eventuallyEq
      (mem_of_superset hW_v fun v hv ↦ (hkkt (xBar, v) hv).2 j)
    simpa [toDual_apply_apply] using
      congrArg (fun L : StrongDual ℝ E_y ↦ L dv) ((hgj.comp vBar hy_v.hasFDerivAt).unique hfd0)

/-- **PC¹ regularity and coherent orientation of Robinson's normal map** under MFCQ, CRCQ, and
SCOC. -/
theorem exists_pc1_normalMap_coherent_of_mfcq_crcq_scoc [Fintype ι] [DecidableEq ι]
    (hg : ∀ i, ContDiff ℝ 2 (g i)) (hconv : ∀ i x, ConvexOn ℝ univ (fun y ↦ g i (x, y)))
    (hF : ContDiff ℝ 1 F) (hVI : VI (LCS(g, xBar)) (fun y ↦ F (xBar, y)) yBar)
    (hMFCQ : HasLowerMFCQ g xBar yBar) (hCRCQ : HasLowerCRCQ g xBar yBar)
    (hSCOC : HasSCOC F g xBar yBar) :
    let vBar := yBar - F (xBar, yBar)
    ∃ (U₀ : Set Euc(n)) (W : Set (Euc(n) × Euc(m))) (proj : Euc(n) × Euc(m) → Euc(m))
      (y_J : Finset ι → Euc(n) × Euc(m) → Euc(m))
      (μ_J : ∀ J : Finset ι, Euc(n) × Euc(m) → (J → ℝ)) (s : ℝ),
      IsOpen U₀ ∧ xBar ∈ U₀ ∧ IsOpen W ∧ (xBar, vBar) ∈ W ∧ W ⊆ U₀ ×ˢ univ ∧
      (∀ x ∈ U₀, (LCS(g, x)).Nonempty ∧ IsComplete (LCS(g, x)) ∧ Convex ℝ (LCS(g, x))) ∧
      (∀ x ∈ U₀, ∀ hne hcomp hcvx v, proj (x, v) = hProj (LCS(g, x)) hne hcomp hcvx v) ∧
      proj (xBar, vBar) = yBar ∧ IsPC1On proj W ∧
      let H : Euc(n) × Euc(m) → Euc(m) := fun p ↦ F (p.1, proj p) + p.2 - proj p
      let H_J : Finset ι → Euc(n) × Euc(m) → Euc(m) := fun J p ↦ F (p.1, y_J J p) + p.2 - y_J J p
      H (xBar, vBar) = 0 ∧ ContinuousOn H W ∧ IsPC1On H W ∧ (s = 1 ∨ s = -1) ∧
      (∀ J ∈ SCOC(F, g, xBar, yBar), ContDiffOn ℝ 1 (y_J J) W ∧ ContDiffOn ℝ 1 (μ_J J) W ∧
        ContDiffOn ℝ 1 (H_J J) W ∧ y_J J (xBar, vBar) = yBar ∧ H_J J (xBar, vBar) = 0 ∧
        (∃ lam ∈ LMS(F, g, xBar, yBar),
          (∀ i, lam i ≠ 0 → i ∈ J) ∧ ∀ j : J, μ_J J (xBar, vBar) j = lam j.1) ∧
        (∀ p ∈ W, y_J J p - p.2 + ∑ j : J, μ_J J p j • gradY(g j.1, p.1, y_J J p) = 0 ∧
          ∀ j : J, g j.1 (p.1, y_J J p) = 0) ∧
        0 < s * LinearMap.det ((fderiv ℝ (fun v ↦ H_J J (xBar, v)) vBar).toLinearMap)) ∧
      (∀ p ∈ W, ∃ J ∈ SCOC(F, g, xBar, yBar),
        proj p = y_J J p ∧ H p = H_J J p ∧ ∀ j : J, 0 ≤ μ_J J p j) := by
  intro vBar; let E_y := Euc(m)
  rcases exists_pc1_parametricProjection_of_mfcq_crcq hg hconv hVI hMFCQ hCRCQ with
    ⟨U₀, W, proj, y_J, μ_J, hUo, hxB, hW_open, hW_mem, hW_subU, hCp, hpe, hpb,
      hproj_pc1, hsel, hcov⟩
  rcases hSCOC with ⟨s, hs_sign, hs_det⟩
  let H : Euc(n) × E_y → E_y := fun p ↦ F (p.1, proj p) + p.2 - proj p
  let H_J : Finset ι → Euc(n) × E_y → E_y := fun J p ↦ F (p.1, y_J J p) + p.2 - y_J J p
  have hH_cont : ContinuousOn H W := ((hF.continuous.comp_continuousOn
    (continuousOn_fst.prodMk hproj_pc1.1)).add continuousOn_snd).sub hproj_pc1.1
  have hHJ_c1 : ∀ J ∈ SCOC(F, g, xBar, yBar), ContDiffOn ℝ 1 (H_J J) W := fun J hJ ↦
    ((hF.comp_contDiffOn
      (contDiffOn_fst.prodMk (hsel J hJ).1)).add contDiffOn_snd).sub (hsel J hJ).1
  let ℬ := SCOC(F, g, xBar, yBar); have hℬ_fin : ℬ.Finite := toFinite ℬ
  let eℬ := hℬ_fin.toFinset.equivFin.symm
  refine ⟨U₀, W, proj, y_J, μ_J, s, hUo, hxB, hW_open, hW_mem, hW_subU, hCp, hpe, hpb, hproj_pc1,
    by dsimp only [H, vBar]; rw [hpb]; abel, hH_cont,
    ⟨hH_cont, hℬ_fin.toFinset.card, fun k ↦ H_J (eℬ k).1, fun k ↦
      hHJ_c1 _ (hℬ_fin.mem_toFinset.mp (eℬ k).2), fun p hp ↦ by
        rcases hcov p hp with ⟨J, hJ, hEq, _⟩
        exact ⟨eℬ.symm ⟨J, hℬ_fin.mem_toFinset.mpr hJ⟩,
          by simpa [H, H_J] using congrArg (fun z ↦ F (p.1, z) + p.2 - z) hEq⟩⟩,
    hs_sign, fun J hJ ↦ ?_, fun p hp ↦ by
      rcases hcov p hp with ⟨J, hJ, hEq, hμ_nn⟩
      exact ⟨J, hJ, hEq, congrArg (fun z ↦ F (p.1, z) + p.2 - z) hEq, hμ_nn⟩⟩
  rcases hsel J hJ with ⟨hy_c1, hμ_c1, hy_bar, ⟨lam, hlam, hlam_supp, hμ_bar⟩, hkkt⟩
  refine ⟨hy_c1, hμ_c1, hHJ_c1 J hJ, hy_bar, by dsimp only [H_J, vBar]; rw [hy_bar]; abel,
    ⟨lam, hlam, hlam_supp, hμ_bar⟩, hkkt, ?_⟩
  have hy_v := diffAt_snd_on hW_open hW_mem hy_c1
  let Dy := fderiv ℝ (fun v ↦ y_J J (xBar, v)) vBar
  let Dμ := fderiv ℝ (fun v ↦ μ_J J (xBar, v)) vBar
  let DF_y := fderiv ℝ (fun z ↦ F (xBar, z)) yBar
  let Q_op : E_y →L[ℝ] E_y := idL E_y + ∑ j : J, lam j.1 • hessY(g j.1, xBar, yBar)
  let L_y : E_y → E_y := fun y ↦ F (xBar, y) + ∑ i, lam i • gradY(g i, xBar, y)
  let H_y : Matrix (Fin m) (Fin m) ℝ := fun a b ↦ (fderiv ℝ L_y yBar (eUnit b 1)).ofLp a
  let G_J : Matrix (Fin m) J ℝ := fun a j ↦ (gradY(g j.1, xBar, yBar)).ofLp a
  obtain ⟨hstat_d, hact_d⟩ := sel_fd_eq hg hW_open hW_mem hy_c1 hμ_c1 hy_bar hμ_bar hkkt
  have hF_y : HasFDerivAt (fun z ↦ F (xBar, z)) DF_y yBar :=
    (differentiableAt_snd_of_differentiableAt
      (hF.differentiable one_ne_zero (xBar, yBar))).hasFDerivAt
  have hDH_J : fderiv ℝ (fun v ↦ H_J J (xBar, v)) vBar = DF_y.comp Dy + idL E_y - Dy := by
    simpa [H_J] using ((((hy_bar.symm ▸ hF_y : HasFDerivAt (fun z ↦ F (xBar, z)) DF_y
      (y_J J (xBar, vBar))).comp vBar hy_v.hasFDerivAt).fun_add (hasFDerivAt_id vBar)).fun_sub
      hy_v.hasFDerivAt).fderiv
  have hid_mat : mCLM (idL E_y) = 1 := by
    ext a b; change (eUnit b (1 : ℝ)).ofLp a = (1 : Matrix (Fin m) (Fin m) ℝ) a b
    simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, Matrix.one_apply]
  have hHy_eq : H_y = mCLM DF_y - 1 + mCLM Q_op := by
    have hQ_eq : idL E_y + ∑ i, lam i • hessY(g i, xBar, yBar) = Q_op := by
      dsimp only [Q_op]; congr 1
      exact (sum_subtype_eq_univ_of_support J lam (fun i ↦ hessY(g i, xBar, yBar)) hlam_supp).symm
    ext a b
    rw [show H_y a b = (mCLM (fderiv ℝ L_y yBar)) a b by rw [mCLM_apply], fderiv_lagY hg hF lam,
      hQ_eq, show mCLM (DF_y - idL E_y + Q_op) = mCLM DF_y - mCLM (idL E_y) + mCLM Q_op by
        simp [mCLM, map_add, map_sub], hid_mat]
  let Q_J := mCLM Q_op; let M_J : Matrix (Fin m ⊕ J) (Fin m ⊕ J) ℝ := kktOM Q_J G_J
  have hM_det_pos : 0 < M_J.det := by
    have hQ_mat : Q_J = fun a b ↦ (Q_op (eUnit b 1)).ofLp a := by
      ext a b; exact mCLM_apply Q_op a b
    dsimp only [M_J]; rw [hQ_mat]; exact det_kktOrientationMatrix_pos_of_scoc hg hconv hJ hlam.1
  have hM_unit := isUnit_iff_ne_zero.mpr hM_det_pos.ne'
  let Y := mCLM Dy; let U : Matrix J (Fin m) ℝ := fun j b ↦ Dμ (eUnit b 1) j
  have h_col1 : Q_J * Y + G_J * U = 1 := by
    ext a b; have ha := congrArg (fun v : E_y ↦ v.ofLp a) (hstat_d (eUnit b 1))
    rw [Matrix.add_apply, show (Q_J * Y) a b = (Q_op (Dy (eUnit b 1))).ofLp a by
        rw [← congr_fun (mCLM_mulVec Q_op (Dy (eUnit b 1))) a]
        simp only [Q_J, Y, mulVec, dotProduct, mCLM_apply, Matrix.mul_apply],
      show (G_J * U) a b = (∑ j : J, (Dμ (eUnit b 1) j) • gradY(g j.1, xBar, yBar)).ofLp a by
        rw [Matrix.mul_apply, ofLp_sum, Finset.sum_apply]
        exact sum_congr rfl fun j _ ↦ by simp [G_J, U, mul_comm], ← Pi.add_apply, ← ofLp_add, ha]
    simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, Matrix.one_apply]
  have h_col2 : (-G_Jᵀ) * Y = 0 := by
    ext j b; have h0 := hact_d j (eUnit b 1)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at h0
    rw [Matrix.mul_apply, Matrix.zero_apply, show ∑ a : Fin m, (-G_Jᵀ) j a * Y a b =
        -(∑ a : Fin m, (Dy (eUnit b 1)).ofLp a * (gradY(g j.1, xBar, yBar)).ofLp a) by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun a _ ↦ by
        change -(G_J a j) * (mCLM Dy) a b = _; simp only [G_J, mCLM_apply]; ring, h0, neg_zero]
  have hM11 : M_J⁻¹.toBlocks₁₁ = Y := (fromBlocks_inj.mp (calc
    fromBlocks Y (0 : Matrix (Fin m) J ℝ) U (0 : Matrix J J ℝ)
      = M_J⁻¹ * (M_J * fromBlocks Y 0 U 0) := by
          rw [← mul_assoc, nonsing_inv_mul M_J hM_unit, one_mul]
    _ = fromBlocks M_J⁻¹.toBlocks₁₁ M_J⁻¹.toBlocks₁₂ M_J⁻¹.toBlocks₂₁ M_J⁻¹.toBlocks₂₂ *
        fromBlocks 1 0 0 0 := by
          rw [fromBlocks_toBlocks, show M_J * fromBlocks Y 0 U 0 = fromBlocks 1 0 0 0 by
            dsimp only [M_J]; rw [kktOM_eq, fromBlocks_multiply]; simp [h_col1, h_col2]]
    _ = fromBlocks M_J⁻¹.toBlocks₁₁ 0 M_J⁻¹.toBlocks₂₁ 0 := by
          rw [fromBlocks_multiply]; simp)).1.symm
  let A_J : Matrix (Fin m ⊕ J) (Fin m ⊕ J) ℝ := kktOM H_y G_J
  have hAMinv : A_J * M_J⁻¹ = fromBlocks (1 + (mCLM DF_y - 1) * Y)
      ((mCLM DF_y - 1) * M_J⁻¹.toBlocks₁₂) 0 (1 : Matrix J J ℝ) := by
    rw [show A_J = M_J + fromBlocks (mCLM DF_y - 1) 0 0 0 by
        dsimp only [A_J, M_J]; rw [kktOM_eq, kktOM_eq, fromBlocks_add, hHy_eq, add_zero, add_zero,
          add_zero, add_comm (mCLM Q_op)], add_mul, mul_nonsing_inv M_J hM_unit]
    conv_lhs => rw [← fromBlocks_toBlocks M_J⁻¹]
    rw [fromBlocks_multiply, hM11, ← fromBlocks_one, fromBlocks_add]
    simp only [Matrix.zero_mul, add_zero, zero_add]
  have hDH_mat : mCLM (fderiv ℝ (fun v ↦ H_J J (xBar, v)) vBar) = 1 + (mCLM DF_y - 1) * Y := by
    rw [hDH_J, show mCLM (DF_y.comp Dy + idL E_y - Dy) = mCLM (DF_y.comp Dy) + mCLM (idL E_y) - Y by
        simp [mCLM, Y, map_add, map_sub], show mCLM (DF_y.comp Dy) = mCLM DF_y * Y from
        LinearMap.toMatrix_comp basisM(m) basisM(m) basisM(m) DF_y.toLinearMap Dy.toLinearMap,
      hid_mat, sub_mul, one_mul]; abel
  have hdet_eq : A_J.det =
      LinearMap.det ((fderiv ℝ (fun v ↦ H_J J (xBar, v)) vBar).toLinearMap) * M_J.det := by
    rw [show A_J.det = (A_J * M_J⁻¹).det * M_J.det by
        rw [← det_mul, mul_assoc, nonsing_inv_mul M_J hM_unit, mul_one],
      hAMinv, det_fromBlocks_zero₂₁, det_one, mul_one, ← hDH_mat,
      show (mCLM (fderiv ℝ (fun v ↦ H_J J (xBar, v)) vBar)).det =
        LinearMap.det ((fderiv ℝ (fun v ↦ H_J J (xBar, v)) vBar).toLinearMap) from
        LinearMap.det_toMatrix basisM(m) _]
  have hpos : 0 < s * A_J.det := hs_det J hJ lam hlam hlam_supp
  rw [hdet_eq, ← mul_assoc] at hpos; exact pos_of_mul_pos_left hpos hM_det_pos.le

/-! ### 2. CRCQ Hessian Invariance -/

/-- **CRCQ Hessian invariance lemma**: for any two lower-level multipliers `lam₁, lam₂` at
`(xBar, yBar)`, any direction `d = (dx, dy)`, and any `w` orthogonal to every active constraint
gradient in the union of supports of `lam₁, lam₂`, the difference of Lagrangian constraint-gradient
derivatives along `d` is orthogonal to `w`. -/
theorem inner_sub_lagrangian_fderiv_eq_zero_of_crcq [Fintype ι] (hg : ∀ i, ContDiff ℝ 2 (g i))
    (hCRCQ : HasLowerCRCQ g xBar yBar) {lam₁ lam₂ : ι → ℝ} (h1 : lam₁ ∈ LMS(F, g, xBar, yBar))
    (h2 : lam₂ ∈ LMS(F, g, xBar, yBar)) (d : Euc(n) × Euc(m)) (w : Euc(m))
    (hw : ∀ j, (lam₁ j ≠ 0 ∨ lam₂ j ≠ 0) → ⟪gradY(g j, xBar, yBar), w⟫_ℝ = 0) :
    ⟪∑ i : ι, (lam₁ i - lam₂ i) • fderiv ℝ
      (fun p : Euc(n) × Euc(m) ↦ gradY(g i, p.1, p.2)) (xBar, yBar) d, w⟫_ℝ = 0 := by
  classical
  let pBar : Euc(n) × Euc(m) := (xBar, yBar)
  let a : ι → Euc(n) × Euc(m) → Euc(m) := fun i p ↦ gradY(g i, p.1, p.2)
  have ha_c1 : ∀ i, ContDiff ℝ 1 (a i) := fun i ↦ contDiff_grad_snd (hg i)
  let J₁₂ : Finset ι := Finset.univ.filter fun i ↦ lam₁ i ≠ 0 ∨ lam₂ i ≠ 0
  have hJ₁₂_sub : (J₁₂ : Set ι) ⊆ ACS(g, xBar, yBar) := fun i hi ↦ ((mem_filter.mp hi).2).elim
    (fun h ↦ (mul_eq_zero.mp (h1.2.2 i)).resolve_left h)
    (fun h ↦ (mul_eq_zero.mp (h2.2.2 i)).resolve_left h)
  obtain ⟨B, hB_sub, hB_li, hspan_bar⟩ : ∃ B : Finset ι, B ⊆ J₁₂ ∧
      LinearIndependent ℝ (fun j : B ↦ a j.1 pBar) ∧
      span ℝ ((fun i ↦ a i pBar) '' (B : Set ι)) =
        span ℝ ((fun i ↦ a i pBar) '' (J₁₂ : Set ι)) := by
    rcases exists_linearIndependent ℝ ((fun i ↦ a i pBar) '' (J₁₂ : Set ι)) with
      ⟨b, hb_s, hb_sp, hb_li⟩
    have hb_fin : b.Finite := (J₁₂.finite_toSet.image _).subset hb_s
    choose idx hidx_mem hidx_eq using fun v : b ↦ hb_s v.2
    let B : Finset ι := hb_fin.toFinset.attach.image fun v ↦ idx ⟨v.1, hb_fin.mem_toFinset.mp v.2⟩
    have himg : (fun i ↦ a i pBar) '' (B : Set ι) = b := Set.ext fun y ↦
      ⟨fun ⟨_, hi, hy⟩ ↦ let ⟨v, _, hv⟩ := mem_image.mp (mem_coe.mp hi)
        hy ▸ hv ▸ (hidx_eq _).symm ▸ hb_fin.mem_toFinset.mp v.2,
       fun hy ↦ ⟨idx ⟨y, hy⟩, mem_coe.mpr (mem_image.mpr
        ⟨⟨y, hb_fin.mem_toFinset.mpr hy⟩, mem_attach _ _, rfl⟩), hidx_eq ⟨y, hy⟩⟩⟩
    refine ⟨B, fun i hi ↦ let ⟨_, _, h⟩ := mem_image.mp hi; h ▸ hidx_mem _,
      hb_li.comp (fun j : B ↦ ⟨a j.1 pBar, himg ▸ ⟨j.1, j.2, rfl⟩⟩) fun j₁ j₂ h ↦ Subtype.ext ?_,
      himg.symm ▸ hb_sp⟩
    rcases mem_image.mp j₁.2 with ⟨_, _, h₁⟩; rcases mem_image.mp j₂.2 with ⟨_, _, h₂⟩
    have h0 : a j₁.1 pBar = a j₂.1 pBar := congrArg Subtype.val h
    rw [← h₁, ← h₂] at h0 ⊢
    exact congrArg idx (Subtype.ext ((hidx_eq _).symm.trans (h0.trans (hidx_eq _))))
  rcases hCRCQ with ⟨W, hW_nhd, hrank⟩; have hB_act := (coe_subset.mpr hB_sub).trans hJ₁₂_sub
  let v : Euc(n) × Euc(m) → Euc(m) := fun p ↦ ∑ i : ι, (lam₁ i - lam₂ i) • a i p
  let dv : Euc(m) := ∑ i : ι, (lam₁ i - lam₂ i) • fderiv ℝ (a i) pBar d
  have hv_bar : v pBar = 0 := by
    dsimp only [v, a, pBar]; simp only [sub_smul, sum_sub_distrib]
    rw [eq_neg_of_add_eq_zero_right h1.2.1, eq_neg_of_add_eq_zero_right h2.2.1, sub_self]
  let Gram : Euc(n) × Euc(m) → Matrix B B ℝ := fun p j k ↦ ⟪a j.1 p, a k.1 p⟫_ℝ
  have hGram_cont : Continuous Gram :=
    continuous_pi fun j ↦ continuous_pi fun k ↦ (ha_c1 j.1).continuous.inner (ha_c1 k.1).continuous
  have hGram_det_ne : ∀ p ∈ W, (Gram p).det ≠ 0 := fun p hp ↦ by
    have hli_p := linearIndependent_of_rank_eq (f := fun i ↦ a i pBar) (g := fun i ↦ a i p) hB_li
      (hrank (B : Set ι) hB_act p hp).symm
    exact (posDef_iff_dotProduct_mulVec.mpr ⟨by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext j k; exact real_inner_comm (a j.1 p) (a k.1 p), fun c hc ↦ by
        rw [show star c ⬝ᵥ Gram p *ᵥ c = ‖∑ j : B, c j • a j.1 p‖ ^ 2 by
          rw [← real_inner_self_eq_norm_sq, sum_inner]
          simp only [dotProduct, mulVec, star_trivial, Gram, inner_sum, real_inner_smul_left,
            real_inner_smul_right, mul_sum]
          exact sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring]
        exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦
          hc (funext fun j ↦ Fintype.linearIndependent_iff.mp hli_p c h0 j))⟩).det_pos.ne'
  have hGram_inv_cont : ContinuousAt (fun p ↦ (Gram p)⁻¹) pBar := by
    rw [show (fun p ↦ (Gram p)⁻¹) = fun p ↦ (Gram p).det⁻¹ • (Gram p).adjugate from
      funext fun p ↦ by rw [inv_def, Ring.inverse_eq_inv']]
    exact (hGram_cont.matrix_det.continuousAt.inv₀
      (hGram_det_ne pBar (mem_of_mem_nhds hW_nhd))).smul hGram_cont.matrix_adjugate.continuousAt
  let cVec : Euc(n) × Euc(m) → Euc(m) → B → ℝ := fun p u k ↦ ⟪a k.1 p, u⟫_ℝ
  have hv_span : ∀ p ∈ W, v p = ∑ j : B, ((Gram p)⁻¹ *ᵥ cVec p (v p)) j • a j.1 p := fun p hp ↦ by
    have hspan_p := Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_mono (image_mono (coe_subset.mpr hB_sub))) (Nat.cast_injective (R := Cardinal)
        ((Module.finrank_eq_rank ℝ _).trans ((by rw [hrank _ hB_act p hp, hrank _ hJ₁₂_sub p hp,
          hspan_bar] : Module.rank ℝ _ = Module.rank ℝ _).trans (Module.finrank_eq_rank ℝ _).symm)))
    have hv_in : v p ∈ span ℝ (range (fun j : B ↦ a j.1 p)) := by
      rw [show range (fun j : B ↦ a j.1 p) = (fun i ↦ a i p) '' (B : Set ι) by ext; simp, hspan_p,
        show v p = ∑ i ∈ J₁₂, (lam₁ i - lam₂ i) • a i p from (sum_subset (subset_univ J₁₂) fun i _
          hi ↦ by
            have : lam₁ i = 0 ∧ lam₂ i = 0 := by_contra fun h ↦ by
              push Not at h; exact hi (mem_filter.mpr ⟨mem_univ _, by
                by_cases h10 : lam₁ i = 0
                · exact Or.inr (h h10)
                · exact Or.inl h10⟩)
            simp [this.1, this.2]).symm]
      exact Submodule.sum_mem _ fun i hi ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hv_in with ⟨c, hc⟩
    have hv_c : v p = ∑ j : B, c j • a j.1 p := by
      simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype] using hc.symm
    have hc_eq : (fun j : B ↦ c j) = (Gram p)⁻¹ *ᵥ cVec p (v p) := by
      rw [← show Gram p *ᵥ (fun j : B ↦ c j) = cVec p (v p) by
          ext k; rw [hv_c]; dsimp only [cVec]; rw [inner_sum]
          simp [mulVec, dotProduct, Gram, real_inner_smul_right, mul_comm],
        mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hGram_det_ne p hp)), one_mulVec]
    conv_lhs => rw [hv_c]
    exact sum_congr rfl fun j _ ↦ by rw [congr_fun hc_eq j]
  let γ : ℝ → Euc(n) × Euc(m) := fun t ↦ pBar + t • d
  let β : ℝ → B → ℝ := fun t ↦ (Gram (γ t))⁻¹ *ᵥ cVec (γ t) (t⁻¹ • v (γ t))
  have hlim_v : Tendsto (fun t : ℝ ↦ t⁻¹ • v (γ t)) (𝓝[>] 0) (𝓝 dv) := by
    have hdir := HasFDerivAt.hasDirDerivAt (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      ((ha_c1 i).differentiable one_ne_zero pBar).hasFDerivAt.fun_const_smul (lam₁ i - lam₂ i)) d
    rw [hasDirDerivAt_def] at hdir; dsimp only [v] at hv_bar
    simpa [v, γ, dv, hv_bar, coe_sum, coe_smul] using hdir
  have hγ_lim : Tendsto γ (𝓝[>] 0) (𝓝 pBar) := by
    have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [γ] using (tendsto_const_nhds (x := pBar)).add (h0.smul (tendsto_const_nhds (x := d)))
  have hβ_lim : Tendsto β (𝓝[>] 0) (𝓝 ((Gram pBar)⁻¹ *ᵥ cVec pBar dv)) := tendsto_pi_nhds.mpr
    fun j ↦ tendsto_sum_r Finset.univ _ _ fun k _ ↦
      (((continuous_apply k).comp (continuous_apply j)).continuousAt.tendsto.comp
        (hGram_inv_cont.tendsto.comp hγ_lim)).mul
      (((ha_c1 k.1).continuous.continuousAt.tendsto.comp hγ_lim).inner hlim_v)
  have hlim_rhs : Tendsto (fun t : ℝ ↦ ⟪t⁻¹ • v (γ t), w⟫_ℝ) (𝓝[>] 0) (𝓝 0) := by
    have hsum_lim := tendsto_sum_r Finset.univ (fun j t ↦ β t j * ⟪a j.1 (γ t), w⟫_ℝ) _ fun j _ ↦
      ((continuous_apply j).continuousAt.tendsto.comp hβ_lim).mul
        (((ha_c1 j.1).continuous.continuousAt.tendsto.comp hγ_lim).inner tendsto_const_nhds)
    rw [sum_eq_zero fun j _ ↦ by rw [hw j.1 (mem_filter.mp (hB_sub j.2)).2, mul_zero]] at hsum_lim
    refine hsum_lim.congr' ?_; filter_upwards [hγ_lim.eventually hW_nhd] with t ht
    have hsm : t⁻¹ • v (γ t) = ∑ j : B, β t j • a j.1 (γ t) := by
      conv_lhs => rw [hv_span (γ t) ht]
      rw [smul_sum]; refine sum_congr rfl fun j _ ↦ ?_; rw [smul_smul]; congr 1
      dsimp only [β]; rw [show cVec (γ t) (t⁻¹ • v (γ t)) = t⁻¹ • cVec (γ t) (v (γ t)) by
        ext k; simp [cVec, real_inner_smul_right], mulVec_smul]; rfl
    conv_rhs => rw [hsm, sum_inner]; exact sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left]
  exact tendsto_nhds_unique (hlim_v.inner tendsto_const_nhds) hlim_rhs

/-! ### 3. Conjugate Polyhedral Normal-Map Representation of `H'_v (xBar, vBar; ·)` -/

/-- The critical cone at `dx = 0` is independent of the choice of multiplier in
`lowerMultiplierSet F g xBar yBar`. -/
lemma criticalCone_zero_eq_of_lowerMultiplierSet [Fintype ι] {lam₁ lam₂ : ι → ℝ}
    (h1 : lam₁ ∈ LMS(F, g, xBar, yBar)) (h2 : lam₂ ∈ LMS(F, g, xBar, yBar)) :
    criticalCone g xBar yBar lam₁ 0 = criticalCone g xBar yBar lam₂ 0 := by
  classical
  suffices hsub : ∀ {μ₁ μ₂ : ι → ℝ}, μ₁ ∈ LMS(F, g, xBar, yBar) → μ₂ ∈ LMS(F, g, xBar, yBar) →
      criticalCone g xBar yBar μ₁ 0 ⊆ criticalCone g xBar yBar μ₂ 0 from
    Set.Subset.antisymm (hsub h1 h2) (hsub h2 h1)
  intro μ₁ μ₂ hμ₁ hμ₂ dy hdy; let gy : ι → Euc(m) := fun i ↦ gradY(g i, xBar, yBar)
  have hle_all : ∀ i ∈ ACS(g, xBar, yBar), ⟪gy i, dy⟫_ℝ ≤ 0 := fun i hi ↦ by
    by_cases h0 : μ₁ i = 0; · simpa [gy] using hdy.1 i hi h0
    · exact le_of_eq (by simpa [gy] using hdy.2 i (lt_of_le_of_ne (hμ₁.1 i) (Ne.symm h0)))
  have hsum_zero : ∑ i : ι, μ₂ i * ⟪gy i, dy⟫_ℝ = 0 := by
    have hinner := congrArg (fun u ↦ ⟪u, dy⟫_ℝ)
      ((eq_neg_of_add_eq_zero_right hμ₂.2.1).trans (eq_neg_of_add_eq_zero_right hμ₁.2.1).symm)
    simp only [sum_inner, real_inner_smul_left] at hinner; rw [hinner]
    exact sum_eq_zero fun i _ ↦ by
      by_cases h0 : μ₁ i = 0; · simp [h0]
      · have h := hdy.2 i (lt_of_le_of_ne (hμ₁.1 i) (Ne.symm h0))
        rw [inner_zero_right, zero_add] at h; rw [h, mul_zero]
  refine ⟨fun i hi _ ↦ by simpa [gy] using hle_all i hi, fun i hpos ↦ ?_⟩
  have hterm_np : ∀ j ∈ Finset.univ, μ₂ j * ⟪gy j, dy⟫_ℝ ≤ 0 := fun j _ ↦ by
    by_cases h0 : μ₂ j = 0; · simp [h0]
    · exact mul_nonpos_of_nonneg_of_nonpos (hμ₂.1 j)
        (hle_all j ((mul_eq_zero.mp (hμ₂.2.2 j)).resolve_left h0))
  have hzero_i : μ₂ i * ⟪gy i, dy⟫_ℝ = 0 := by_contra fun hne ↦ by
    have hlt := sum_lt_sum hterm_np ⟨i, mem_univ i, lt_of_le_of_ne (hterm_np i (mem_univ i)) hne⟩
    simp only [sum_const_zero] at hlt; linarith
  simpa [gy] using (mul_eq_zero.mp hzero_i).resolve_left hpos.ne'

private lemma symm_sqrt {m : ℕ} {Q : Euc(m) →L[ℝ] Euc(m)}
    (hQ_symm : Q.toLinearMap.IsSymmetric) (hQ_pos : ∀ y : Euc(m), y ≠ 0 → 0 < ⟪Q y, y⟫_ℝ) :
    ∃ S : Euc(m) ≃L[ℝ] Euc(m), (∀ u w, ⟪S u, w⟫_ℝ = ⟪u, S w⟫_ℝ) ∧ ∀ u, S (S u) = Q u := by
  have hfin : Module.finrank ℝ Euc(m) = m := finrank_euclideanSpace_fin
  let b := hQ_symm.eigenvectorBasis hfin; let ev := hQ_symm.eigenvalues hfin
  have hev_pos : ∀ k : Fin m, 0 < ev k := fun k ↦ by
    have hpos := hQ_pos (b k) (b.orthonormal.ne_zero k)
    rwa [show Q (b k) = ev k • b k from hQ_symm.apply_eigenvectorBasis hfin k,
      real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one] at hpos
  let S_lin : Euc(m) ≃ₗ[ℝ] Euc(m) :=
    ⟨⟨⟨fun y ↦ b.repr.symm (WithLp.toLp 2 fun k ↦ Real.sqrt (ev k) * (b.repr y).ofLp k),
      fun _ _ ↦ by apply b.repr.injective; ext k; simp [mul_add]⟩,
      fun _ _ ↦ by apply b.repr.injective; ext k; simp; ring⟩,
      fun y ↦ b.repr.symm (WithLp.toLp 2 fun k ↦ (Real.sqrt (ev k))⁻¹ * (b.repr y).ofLp k),
      fun _ ↦ by
        apply b.repr.injective; ext k
        simp [inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hev_pos k)).ne'],
      fun _ ↦ by
        apply b.repr.injective; ext k
        simp [mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (hev_pos k)).ne']⟩
  refine ⟨S_lin.toContinuousLinearEquiv, fun u w ↦ ?_, fun u ↦ ?_⟩
  · change ⟪S_lin u, w⟫_ℝ = ⟪u, S_lin w⟫_ℝ
    rw [← b.repr.inner_map_map (S_lin u) w, ← b.repr.inner_map_map u (S_lin w)]
    simp only [S_lin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      LinearIsometryEquiv.apply_symm_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct]; exact sum_congr rfl fun k _ ↦ by ring
  · apply b.repr.injective; ext k; change (b.repr (S_lin (S_lin u))).ofLp k = (b.repr (Q u)).ofLp k
    rw [show (b.repr (Q u)).ofLp k = ev k * (b.repr u).ofLp k by
      simpa [b, ev] using hQ_symm.eigenvectorBasis_apply_self_apply hfin u k]
    simp only [S_lin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      LinearIsometryEquiv.apply_symm_apply]; rw [← mul_assoc, Real.mul_self_sqrt (hev_pos k).le]

private lemma critCone_poly [Finite ι] {lam₀ : ι → ℝ} (hnn : ∀ i, 0 ≤ lam₀ i)
    (hcomp : ∀ i, lam₀ i * g i (xBar, yBar) = 0) :
    let K := criticalCone g xBar yBar lam₀ 0
    K.Nonempty ∧ IsComplete K ∧ Convex ℝ K ∧ IsPolyhedralSet K := by
  classical
  intro K; let _ := Fintype.ofFinite ι; let gy : ι → Euc(m) := fun i ↦ gradY(g i, xBar, yBar)
  let e := (Fintype.equivFin (ι ⊕ ι)).symm
  let L : Fin (Fintype.card (ι ⊕ ι)) → StrongDual ℝ Euc(m) := fun k ↦ match e k with
    | Sum.inl i => if i ∈ ACS(g, xBar, yBar) then toDual ℝ Euc(m) (gy i) else 0
    | Sum.inr i => if 0 < lam₀ i then -toDual ℝ Euc(m) (gy i) else 0
  have hK_eq : K = {z : Euc(m) | ∀ k, L k z ≤ 0} := by
    ext dy; change ((∀ i ∈ ACS(g, xBar, yBar), lam₀ i = 0 →
        ⟪∇ (fun w ↦ g i (w, yBar)) xBar, 0⟫_ℝ + ⟪gy i, dy⟫_ℝ ≤ 0) ∧
        (∀ i, 0 < lam₀ i → ⟪∇ (fun w ↦ g i (w, yBar)) xBar, 0⟫_ℝ + ⟪gy i, dy⟫_ℝ = 0)) ↔ _
    simp only [inner_zero_right, zero_add]; refine ⟨fun ⟨h1, h2⟩ k ↦ ?_, fun hL ↦ ⟨fun i hi _ ↦ ?_,
      fun i hpos ↦ ?_⟩⟩
    · cases h : e k with
      | inl i =>
        simp only [L, h]; split_ifs with hi
        · by_cases h0 : lam₀ i = 0; · simpa [toDual_apply_apply] using h1 i hi h0
          · simpa [toDual_apply_apply] using le_of_eq (h2 i (lt_of_le_of_ne (hnn i) (Ne.symm h0)))
        · simp
      | inr i =>
        simp only [L, h]; split_ifs with hp
        · simpa [toDual_apply_apply] using le_of_eq (neg_eq_zero.mpr (h2 i hp))
        · simp
    · have hi' : g i (xBar, yBar) = 0 := mem_activeConstraintSet_iff.mp hi
      simpa [L, hi', toDual_apply_apply] using hL (e.symm (Sum.inl i))
    · have hi : i ∈ ACS(g, xBar, yBar) := (mul_eq_zero.mp (hcomp i)).resolve_left hpos.ne'
      have hle := hL (e.symm (Sum.inl i)); have hge := hL (e.symm (Sum.inr i))
      simp only [L, Equiv.apply_symm_apply, hi, hpos, ↓reduceIte, toDual_apply_apply, neg_apply]
        at hle hge; linarith
  refine ⟨⟨0, show (0 : Euc(m)) ∈ K by rw [hK_eq]; intro k; simp⟩, IsClosed.isComplete (by
      rw [hK_eq, show {z : Euc(m) | ∀ k, L k z ≤ 0} = ⋂ k, {z | L k z ≤ 0} by ext; simp]
      exact isClosed_iInter fun k ↦ isClosed_le (L k).continuous continuous_const),
    by rw [hK_eq]; intro u hu v hv a b ha hb _ k; simp only [map_add, map_smul, smul_eq_mul]
       linarith [mul_nonpos_of_nonneg_of_nonpos ha (hu k),
         mul_nonpos_of_nonneg_of_nonpos hb (hv k)],
    ⟨Fintype.card (ι ⊕ ι), L, fun _ ↦ 0, hK_eq⟩⟩

private lemma det_pos_lin_cov {m : ℕ} {κ : Type*} [Finite κ]
    {F_K : Euc(m) → Euc(m)} {L_fam : κ → (Euc(m) →L[ℝ] Euc(m))} {s : ℝ}
    (hcov : ∀ ξ, ∃ k : κ, F_K ξ = L_fam k ξ)
    (hdet : ∀ k : κ, 0 < s * LinearMap.det (L_fam k).toLinearMap)
    {ξ₀ : Euc(m)} {L : Euc(m) →L[ℝ] Euc(m)} (hfd : HasFDerivAt F_K L ξ₀) :
    0 < s * LinearMap.det L.toLinearMap := by
  have hL_cov : ∀ u : Euc(m), ∃ k : κ, L u = L_fam k u := fun u ↦ by
    choose kseq hkseq using fun r : ℕ ↦ hcov (ξ₀ + ((1 : ℝ) / ((r : ℝ) + 1)) • u)
    rcases exists_constant_subseq kseq with ⟨k, φ, hφ_mono, hφ_mem⟩
    let tseq : ℕ → ℝ := fun r ↦ (1 : ℝ) / ((φ r : ℝ) + 1)
    have ht_pos : ∀ r, 0 < tseq r := fun r ↦ by dsimp only [tseq]; positivity
    have ht_lim : Tendsto tseq atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop,
        Eventually.of_forall ht_pos⟩
    have hpt_lim : Tendsto (fun r ↦ ξ₀ + tseq r • u) atTop (𝓝 ξ₀) := by
      simpa using (tendsto_const_nhds (x := ξ₀)).add
        ((ht_lim.mono_right nhdsWithin_le_nhds).smul (tendsto_const_nhds (x := u)))
    have hval0 : F_K ξ₀ = L_fam k ξ₀ := tendsto_nhds_unique (hfd.continuousAt.tendsto.comp hpt_lim)
      (((L_fam k).continuous.continuousAt.tendsto.comp hpt_lim).congr fun r ↦
        (hφ_mem r ▸ hkseq (φ r)).symm)
    exact ⟨k, tendsto_nhds_unique ((HasFDerivAt.hasDirDerivAt hfd u).comp ht_lim)
      (tendsto_const_nhds.congr fun r ↦ by
        dsimp only [Function.comp_apply, tseq]; have heq := hkseq (φ r); rw [hφ_mem r] at heq
        rw [heq, hval0, map_add, map_smul, add_sub_cancel_left, inv_smul_smul₀ (ht_pos r).ne'])⟩
  rcases nonempty_interior_of_iUnion_of_closed
    (fun k : κ ↦ isClosed_eq L.continuous (L_fam k).continuous)
    (eq_univ_iff_forall.mpr fun u ↦ mem_iUnion.mpr (hL_cov u)) with ⟨k, ⟨u₀, hu₀⟩⟩
  rcases isOpen_iff.mp isOpen_interior u₀ hu₀ with ⟨r, hr_pos, hball⟩
  rw [show L = L_fam k from ContinuousLinearMap.ext fun v ↦ by
    let c : ℝ := r / (2 * (‖v‖ + 1)); have hc_pos : 0 < c := div_pos hr_pos (by positivity)
    have huv : L (u₀ + c • v) = L_fam k (u₀ + c • v) := interior_subset (hball (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc_pos.le]
      have : c * (‖v‖ + 1) = r / 2 := by dsimp only [c]; field_simp
      linarith [mul_lt_mul_of_pos_left (lt_add_one ‖v‖) hc_pos]))
    rw [map_add, map_add, map_smul, map_smul, (interior_subset hu₀ : L u₀ = L_fam k u₀)] at huv
    exact smul_right_injective Euc(m) hc_pos.ne' (add_left_cancel huv)]
  exact hdet k

private lemma dirDeriv_pc1_snd {W : Set (Euc(n) × Euc(m))} {f : Euc(n) × Euc(m) → Euc(m)}
    {f0 : Euc(m) → Euc(m)} {xBar : Euc(n)} {vBar : Euc(m)} (hW_open : IsOpen W)
    (hW_mem : (xBar, vBar) ∈ W) (hpc1 : IsPC1On f W) (heq : ∀ v, f (xBar, v) = f0 v)
    (dv : Euc(m)) : HasDirDerivAt f0 (dirDeriv f0 vBar dv) vBar dv :=
  let ⟨hc, _, fs, hfs, hfc⟩ := hpc1
  (exists_hasDirDerivAt_of_pc1On (hW_open.preimage (continuous_const.prodMk continuous_id)) hW_mem
    ((hc.comp (continuousOn_const.prodMk continuousOn_id) fun _ hv ↦ hv).congr fun v _ ↦
      (heq v).symm)
    (fun k ↦ (hfs k).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hv ↦ hv)
    (fun v hv ↦ let ⟨k, hk⟩ := hfc (xBar, v) hv; ⟨k, by simpa [heq] using hk⟩)
    dv).choose_spec.2.hasDirDerivAt_dirDeriv

/-- **Conjugate polyhedral normal-map representation of `H'_v (xBar, vBar; ·)`**: under MFCQ,
CRCQ, and SCOC, the directional derivative of the projection at `xBar` solves the quadratic VI on
`K = 𝒦(xBar, lam₀; 0)` and is conjugate via the symmetric square root `S` of `Q` to the Hilbert
projection on the polyhedral cone `S '' K`; `H'_v(xBar, vBar; ·)` is conjugate via `S` to the
coherently oriented polyhedral normal map `F_Ktilde`. -/
theorem normalMap_dirDeriv_eq_conj_polyhedralCone [Fintype ι] [DecidableEq ι]
    (hg : ∀ i, ContDiff ℝ 2 (g i)) (hconv : ∀ i x, ConvexOn ℝ univ (fun y ↦ g i (x, y)))
    (hF : ContDiff ℝ 1 F) (hVI : VI (LCS(g, xBar)) (fun y ↦ F (xBar, y)) yBar)
    (hMFCQ : HasLowerMFCQ g xBar yBar) (hCRCQ : HasLowerCRCQ g xBar yBar)
    (hSCOC : HasSCOC F g xBar yBar) {lam₀ : ι → ℝ} (hlam₀ : lam₀ ∈ LMS(F, g, xBar, yBar))
    (hne : (LCS(g, xBar)).Nonempty) (hcomp : IsComplete (LCS(g, xBar)))
    (hcvx : Convex ℝ (LCS(g, xBar))) :
    let E_y := Euc(m); let vBar : E_y := yBar - F (xBar, yBar)
    let proj_xBar : E_y → E_y := hProj (LCS(g, xBar)) hne hcomp hcvx
    let H_xBar : E_y → E_y := fun v ↦ F (xBar, proj_xBar v) + v - proj_xBar v
    let Q : E_y →L[ℝ] E_y := idL E_y + ∑ i : ι, lam₀ i • hessY(g i, xBar, yBar)
    let L_y : E_y → E_y := fun y ↦ F (xBar, y) + ∑ i, lam₀ i • gradY(g i, xBar, y)
    let K : Set E_y := criticalCone g xBar yBar lam₀ 0
    ∃ (S : E_y ≃L[ℝ] E_y) (hneK : (S '' K).Nonempty) (hcompK : IsComplete (S '' K))
      (hcvxK : Convex ℝ (S '' K)) (s : ℝ),
      (∀ u w, ⟪S u, w⟫_ℝ = ⟪u, S w⟫_ℝ) ∧ (∀ u, S (S u) = Q u) ∧
      IsPolyhedralSet (S '' K) ∧ (s = 1 ∨ s = -1) ∧
      (∀ dv : E_y, HasDirDerivAt proj_xBar (dirDeriv proj_xBar vBar dv) vBar dv ∧
        HasDirDerivAt H_xBar (dirDeriv H_xBar vBar dv) vBar dv ∧
        VI K (fun w ↦ Q w - dv) (dirDeriv proj_xBar vBar dv) ∧
        S (dirDeriv proj_xBar vBar dv) = hProj (S '' K) hneK hcompK hcvxK (S.symm dv)) ∧
      let Mtilde : E_y →L[ℝ] E_y :=
        S.symm.toContinuousLinearMap.comp ((fderiv ℝ L_y yBar).comp S.symm.toContinuousLinearMap)
      let F_Ktilde : E_y → E_y := fun ξ ↦
        let p := hProj (S '' K) hneK hcompK hcvxK ξ; Mtilde p + ξ - p
      (∀ ξ : E_y, S.symm (dirDeriv H_xBar vBar (S ξ)) = F_Ktilde ξ) ∧
      (∀ ξ L, HasFDerivAt F_Ktilde L ξ → 0 < s * LinearMap.det L.toLinearMap) := by
  intro E_y vBar proj_xBar H_xBar Q L_y K
  let gy : ι → E_y := fun i ↦ gradY(g i, xBar, yBar)
  let Hy : ι → E_y →L[ℝ] E_y := fun i ↦ hessY(g i, xBar, yBar)
  have hQ_eq : Q = idL E_y + ∑ j : (Finset.univ : Finset ι), lam₀ j.1 • Hy j.1 := by
    dsimp only [Q, Hy]; congr 1; exact (sum_coe_sort Finset.univ (fun i ↦ lam₀ i • Hy i)).symm
  have hQ_sp := hQ_eq ▸ kktOperator_isSymmetric_and_pos hg hconv (J := Finset.univ) hlam₀.1
  rcases symm_sqrt (fun u w ↦ hQ_sp.1 u w) hQ_sp.2 with ⟨S, hS_symm, hSS⟩
  let Si := S.symm.toContinuousLinearMap
  rcases critCone_poly (g := g) (xBar := xBar) (yBar := yBar) hlam₀.1 hlam₀.2.2 with
    ⟨hneK₀, _, hcvxK₀, ⟨pK, LK, cK, hK_poly⟩⟩
  have hKt : S '' K = {z : E_y | ∀ k, (LK k).comp Si z ≤ cK k} := Set.ext fun u ↦
    ⟨fun ⟨_, hy, h⟩ k ↦ by
      rw [← h]; dsimp only [K] at hy; rw [hK_poly] at hy; simpa [Si] using hy k,
     fun hu ↦ ⟨S.symm u, by dsimp only [K]; rw [hK_poly]; intro k; simpa [Si] using hu k,
       S.apply_symm_apply u⟩⟩
  have hneK := hneK₀.image S; have hcvxK := hcvxK₀.linear_image S.toLinearMap
  have hcompK : IsComplete (S '' K) := IsClosed.isComplete (by
    rw [hKt, show {z : E_y | ∀ k, (LK k).comp Si z ≤ cK k} = ⋂ k, {z | (LK k).comp Si z ≤ cK k} by
      ext z; exact ⟨fun h ↦ mem_iInter.mpr h, fun h k ↦ mem_iInter.mp h k⟩]
    exact isClosed_iInter fun k ↦ isClosed_le ((LK k).comp Si).continuous continuous_const)
  rcases exists_pc1_normalMap_coherent_of_mfcq_crcq_scoc hg hconv hF hVI hMFCQ hCRCQ hSCOC with
    ⟨_, W, proj, y_J, μ_J, s, _, hxB, hW_open, hW_mem, _, _, hpe, hpb, hproj_pc1, _,
      _, hH_pc1, hs_sign, hsel, hcov⟩
  let H_J : Finset ι → Euc(n) × E_y → E_y := fun J p ↦ F (p.1, y_J J p) + p.2 - y_J J p
  have hpx_eq : ∀ v, proj (xBar, v) = proj_xBar v := fun v ↦ hpe xBar hxB hne hcomp hcvx v
  have hpx_bar : proj_xBar vBar = yBar := by rw [← hpx_eq, hpb]
  have hdv_all : ∀ dv : E_y, HasDirDerivAt proj_xBar (dirDeriv proj_xBar vBar dv) vBar dv ∧
      HasDirDerivAt H_xBar (dirDeriv H_xBar vBar dv) vBar dv ∧
      VI K (fun w ↦ Q w - dv) (dirDeriv proj_xBar vBar dv) ∧
      (∃ J ∈ SCOC(F, g, xBar, yBar),
        dirDeriv H_xBar vBar dv = fderiv ℝ (fun v ↦ H_J J (xBar, v)) vBar dv ∧
        dirDeriv H_xBar vBar dv = fderiv ℝ (fun z ↦ F (xBar, z)) yBar (dirDeriv proj_xBar vBar dv)
          + dv - dirDeriv proj_xBar vBar dv) := fun dv ↦ by
    have hdp := dirDeriv_pc1_snd hW_open hW_mem hproj_pc1 hpx_eq dv
    have hdH := dirDeriv_pc1_snd (f0 := H_xBar) hW_open hW_mem hH_pc1
      (fun v ↦ by simp [H_xBar, hpx_eq]) dv
    set dy := dirDeriv proj_xBar vBar dv
    have hW_lim : Tendsto (fun r : ℕ ↦ (xBar, vBar + ((1 : ℝ) / ((r : ℝ) + 1)) • dv)) atTop
        (𝓝 (xBar, vBar)) := by
      simpa using (tendsto_const_nhds (x := xBar)).prodMk_nhds ((tendsto_const_nhds (x := vBar)).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul (tendsto_const_nhds (x := dv))))
    rcases eventually_atTop.mp (hW_lim.eventually (hW_open.mem_nhds hW_mem)) with ⟨K₀, hK₀⟩
    let t0 : ℕ → ℝ := fun r ↦ (1 : ℝ) / (((r + K₀ : ℕ) : ℝ) + 1)
    choose Jseq hJseq_mem hJseq_y _ hJseq_nn using fun r ↦
      hcov (xBar, vBar + t0 r • dv) (hK₀ (r + K₀) (Nat.le_add_left K₀ r))
    rcases exists_constant_subseq Jseq with ⟨J, φ, hφ_mono, hφ_mem⟩
    have hJ_mem : J ∈ SCOC(F, g, xBar, yBar) := hφ_mem 0 ▸ hJseq_mem (φ 0)
    rcases hsel J hJ_mem with
      ⟨hyJ_c1, hμJ_c1, hHJ_c1, hyJ_bar, _, ⟨lamJ, hlamJ, hlamJ_supp, hμJ_bar⟩, hkktJ, _⟩
    let tseq : ℕ → ℝ := fun r ↦ t0 (φ r)
    have ht_pos : ∀ r, 0 < tseq r := fun r ↦ by dsimp [tseq, t0]; positivity
    have ht_lim : Tendsto tseq atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (StrictMono.tendsto_atTop fun _ _ h ↦ Nat.add_lt_add_right (hφ_mono h) K₀),
        Eventually.of_forall ht_pos⟩
    have hy_v := diffAt_snd_on hW_open hW_mem hyJ_c1
    have hμ_v := diffAt_snd_on hW_open hW_mem hμJ_c1
    have hH_v := diffAt_snd_on hW_open hW_mem hHJ_c1
    have hdy_eq : dy = fderiv ℝ (fun v ↦ y_J J (xBar, v)) vBar dv :=
      tendsto_nhds_unique (hdp.comp ht_lim)
        (((HasFDerivAt.hasDirDerivAt hy_v.hasFDerivAt dv).comp ht_lim).congr fun r ↦ by
          dsimp only [Function.comp_apply, tseq]; have heq := hJseq_y (φ r); rw [hφ_mem r] at heq
          rw [← hpx_eq, heq, hpx_bar, hyJ_bar])
    have hdH_eq : dirDeriv H_xBar vBar dv = fderiv ℝ (fun v ↦ H_J J (xBar, v)) vBar dv :=
      tendsto_nhds_unique (hdH.comp ht_lim)
        (((HasFDerivAt.hasDirDerivAt hH_v.hasFDerivAt dv).comp ht_lim).congr fun r ↦ by
          dsimp only [Function.comp_apply, tseq, H_xBar, H_J, vBar]
          have heq := hJseq_y (φ r); rw [hφ_mem r] at heq; rw [← hpx_eq, heq, hpx_bar, hyJ_bar])
    have hDH_J_form : fderiv ℝ (fun v ↦ H_J J (xBar, v)) vBar dv =
        fderiv ℝ (fun z ↦ F (xBar, z)) yBar dy + dv - dy := by
      have hF_y : HasFDerivAt (fun z ↦ F (xBar, z)) (fderiv ℝ (fun z ↦ F (xBar, z)) yBar)
          (y_J J (xBar, vBar)) := hyJ_bar.symm ▸
        (differentiableAt_snd_of_differentiableAt
          (hF.differentiable one_ne_zero (xBar, yBar))).hasFDerivAt
      simpa [H_J, hdy_eq] using congrArg (fun L : E_y →L[ℝ] E_y ↦ L dv)
        ((((hF_y.comp vBar hy_v.hasFDerivAt).fun_add (hasFDerivAt_id vBar)).fun_sub
          hy_v.hasFDerivAt).fderiv)
    obtain ⟨hstat_d, hact_d⟩ := sel_fd_eq hg hW_open hW_mem hyJ_c1 hμJ_c1 hyJ_bar hμJ_bar hkktJ
    have hdy_in_K : dy ∈ K := by
      dsimp only [K]; rw [criticalCone_zero_eq_of_lowerMultiplierSet hlam₀ hlamJ]
      refine ⟨fun i hi _ ↦ ?_,
        fun i hpos ↦ by simpa [hdy_eq] using hact_d ⟨i, hlamJ_supp i hpos.ne'⟩ dv⟩
      have h1 : HasFDerivAt (fun z ↦ g i (xBar, z)) (toDual ℝ E_y (gy i))
          (y_J J (xBar, vBar)) := hyJ_bar.symm ▸ hasFDerivAt_snd_toDual_grad (hg i) xBar yBar
      simpa [gy, toDual_apply_apply, hdy_eq] using le_of_tendsto
        ((HasFDerivAt.hasDirDerivAt (h1.comp vBar hy_v.hasFDerivAt) dv).comp ht_lim)
        (Eventually.of_forall fun r ↦ by
          have heq := hJseq_y (φ r); rw [hφ_mem r] at heq
          have hmem : y_J J (xBar, vBar + tseq r • dv) ∈ LCS(g, xBar) := by
            rw [← heq, hpx_eq]; exact hilbertProjection_mem _ _ _ _ _
          simp only [Function.comp_apply, smul_eq_mul, show g i (xBar, y_J J (xBar, vBar)) = 0 by
            rw [hyJ_bar]; exact hi, sub_zero]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (ht_pos r).le) (hmem i))
    have hvi_K : VI K (fun w ↦ Q w - dv) dy := ⟨hdy_in_K, fun w hw ↦ by
      let Q_J : E_y →L[ℝ] E_y := idL E_y + ∑ j : J, lamJ j.1 • Hy j.1
      have hQ_diff : ⟪Q dy - Q_J dy, w - dy⟫_ℝ = 0 := by
        rw [show Q dy - Q_J dy = ∑ i : ι, (lam₀ i - lamJ i) • fderiv ℝ
            (fun p : Euc(n) × E_y ↦ gradY(g i, p.1, p.2)) (xBar, yBar) (0, dy) by
          simp only [Q, Q_J, Hy, coe_add, coe_id', coe_sum, coe_smul, Pi.add_apply, id_eq,
            Finset.sum_apply, Pi.smul_apply]
          rw [sum_subtype_eq_univ_of_support J lamJ (fun i ↦ Hy i dy) hlamJ_supp,
            add_sub_add_left_eq_sub, ← sum_sub_distrib]
          refine sum_congr rfl fun i _ ↦ ?_; rw [← sub_smul]; congr 1
          have hcomp : HasFDerivAt (fun z ↦ gradY(g i, xBar, z))
              ((fderiv ℝ (fun p : Euc(n) × E_y ↦ gradY(g i, p.1, p.2)) (xBar, yBar)).comp
                ((0 : E_y →L[ℝ] Euc(n)).prod (idL E_y))) yBar :=
            ((contDiff_grad_snd (hg i)).differentiable one_ne_zero
              (xBar, yBar)).hasFDerivAt.comp yBar
              ((hasFDerivAt_const xBar yBar).prodMk (hasFDerivAt_id yBar))
          rw [hcomp.fderiv]; rfl]
        refine inner_sub_lagrangian_fderiv_eq_zero_of_crcq hg hCRCQ hlam₀ hlamJ (0, dy) (w - dy)
          fun j hj ↦ ?_
        have h_orth : ∀ u ∈ K, ⟪gy j, u⟫_ℝ = 0 := fun u hu ↦ by
          rcases hj with h0 | hJ'
          · simpa [gy] using hu.2 j (lt_of_le_of_ne (hlam₀.1 j) (Ne.symm h0))
          · dsimp only [K] at hu; rw [criticalCone_zero_eq_of_lowerMultiplierSet hlam₀ hlamJ] at hu
            simpa [gy] using hu.2 j (lt_of_le_of_ne (hlamJ.1 j) (Ne.symm hJ'))
        rw [inner_sub_right, h_orth w hw, h_orth dy hdy_in_K, sub_self]
      have hstat_dy : Q_J dy - dv =
          -∑ j : J, (fderiv ℝ (fun v ↦ μ_J J (xBar, v)) vBar dv j) • gy j.1 :=
        eq_neg_of_add_eq_zero_left (by
          rw [sub_add_eq_add_sub, show Q_J dy + ∑ j : J,
            (fderiv ℝ (fun v ↦ μ_J J (xBar, v)) vBar dv j) • gy j.1 = dv by
              simpa [Q_J, Hy, gy, vBar, hdy_eq] using hstat_d dv, sub_self])
      rw [show ⟪Q dy - dv, w - dy⟫_ℝ = ⟪Q_J dy - dv, w - dy⟫_ℝ by
        rw [show Q dy - dv = (Q dy - Q_J dy) + (Q_J dy - dv) by abel, inner_add_left, hQ_diff,
          zero_add], hstat_dy, inner_neg_left, sum_inner, neg_nonneg]
      refine sum_nonpos fun j _ ↦ ?_
      rw [real_inner_smul_left, inner_sub_right,
        show ⟪gy j.1, dy⟫_ℝ = 0 by rw [hdy_eq]; exact hact_d j dv, sub_zero]
      dsimp only [K] at hw; rw [criticalCone_zero_eq_of_lowerMultiplierSet hlam₀ hlamJ] at hw
      by_cases hlj : lamJ j.1 = 0
      · have hDμ_nn : 0 ≤ fderiv ℝ (fun v ↦ μ_J J (xBar, v)) vBar dv j := ge_of_tendsto
          ((HasFDerivAt.hasDirDerivAt ((projCLM(J, j)).hasFDerivAt.comp vBar hμ_v.hasFDerivAt)
            dv).comp ht_lim) (Eventually.of_forall fun r ↦ by
            have hnn := hJseq_nn (φ r); rw [hφ_mem r] at hnn
            simp only [Function.comp_apply, proj_apply, smul_eq_mul, tseq]
            rw [show μ_J J (xBar, vBar) j = 0 by rw [hμJ_bar j, hlj], sub_zero]
            exact mul_nonneg (inv_nonneg.mpr (ht_pos r).le) (hnn j))
        exact mul_nonpos_of_nonneg_of_nonpos hDμ_nn
          (by simpa [gy] using hw.1 j.1 (hJ_mem.1 j.2) hlj)
      · have hw0 := hw.2 j.1 (lt_of_le_of_ne (hlamJ.1 j.1) (Ne.symm hlj))
        rw [inner_zero_right, zero_add] at hw0; change _ * ⟪gradY(g j.1, xBar, yBar), w⟫_ℝ ≤ 0
        rw [hw0, mul_zero]⟩
    exact ⟨hdp, hdH, hvi_K, ⟨J, hJ_mem, hdH_eq, hdH_eq.trans hDH_J_form⟩⟩
  have hproj_conj : ∀ dv : E_y, S (dirDeriv proj_xBar vBar dv) =
      hProj (S '' K) hneK hcompK hcvxK (S.symm dv) := fun dv ↦ by
    set dy := dirDeriv proj_xBar vBar dv; have hvi := (hdv_all dv).2.2.1
    rw [eq_hilbertProjection_iff]; refine ⟨⟨dy, hvi.1, rfl⟩, fun _ ⟨w, hw, h⟩ ↦ ?_⟩
    subst h; have h1 := hvi.2 w hw
    have h2 : ⟪Q dy - dv, w - dy⟫_ℝ = ⟪S dy - S.symm dv, S w - S dy⟫_ℝ := by
      rw [← hSS dy, show dv = S (S.symm dv) from (S.apply_symm_apply dv).symm, ← map_sub, hS_symm,
        map_sub, S.symm_apply_apply]
    rw [h2, show S dy - S.symm dv = -(S.symm dv - S dy) by abel, inner_neg_left] at h1; linarith
  let Mtilde : E_y →L[ℝ] E_y := Si.comp ((fderiv ℝ L_y yBar).comp Si)
  let F_Ktilde : E_y → E_y := fun ξ ↦ let p := hProj (S '' K) hneK hcompK hcvxK ξ; Mtilde p + ξ - p
  have hH_conj : ∀ ξ : E_y, S.symm (dirDeriv H_xBar vBar (S ξ)) = F_Ktilde ξ := fun ξ ↦ by
    rcases (hdv_all (S ξ)).2.2.2 with ⟨_, _, _, hdH_form⟩
    set p := hProj (S '' K) hneK hcompK hcvxK ξ
    have hdy_p : dirDeriv proj_xBar vBar (S ξ) = S.symm p := by
      rw [← (by simpa [p] using hproj_conj (S ξ) : S (dirDeriv proj_xBar vBar (S ξ)) = p),
        S.symm_apply_apply]
    have hMp : Mtilde p =
        S.symm (fderiv ℝ (fun z ↦ F (xBar, z)) yBar (S.symm p) - S.symm p) + p := by
      have hDL : fderiv ℝ L_y yBar = fderiv ℝ (fun z ↦ F (xBar, z)) yBar - idL E_y + Q :=
        fderiv_lagY hg hF lam₀
      simp only [Mtilde, Si, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hDL,
        coe_add, coe_sub, coe_id', Pi.add_apply, Pi.sub_apply, id_eq, map_add, ← hSS,
        S.apply_symm_apply, S.symm_apply_apply]
    dsimp only [F_Ktilde]
    rw [hdH_form, hdy_p, hMp, map_sub, map_add, S.symm_apply_apply, map_sub]; abel
  refine ⟨S, hneK, hcompK, hcvxK, s, hS_symm, hSS, ⟨pK, fun k ↦ (LK k).comp Si, cK, hKt⟩, hs_sign,
    fun dv ↦ ⟨(hdv_all dv).1, (hdv_all dv).2.1, (hdv_all dv).2.2.1, hproj_conj dv⟩,
    hH_conj, fun ξ₀ L hfd ↦ ?_⟩
  let L_fam : SCOC(F, g, xBar, yBar) → (E_y →L[ℝ] E_y) :=
    fun J ↦ Si.comp ((fderiv ℝ (fun v ↦ H_J J.1 (xBar, v)) vBar).comp S.toContinuousLinearMap)
  refine det_pos_lin_cov (L_fam := L_fam) (fun ξ ↦ let ⟨J, hJ, hdH_J, _⟩ := (hdv_all (S ξ)).2.2.2
    ⟨⟨J, hJ⟩, by change F_Ktilde ξ = L_fam ⟨J, hJ⟩ ξ; rw [← hH_conj ξ, hdH_J]; rfl⟩)
    (fun J ↦ ?_) hfd
  rw [show LinearMap.det (L_fam J).toLinearMap =
      LinearMap.det (fderiv ℝ (fun v ↦ H_J J.1 (xBar, v)) vBar).toLinearMap by
    change LinearMap.det (S.symm.toLinearMap.comp ((fderiv ℝ (fun v ↦ H_J J.1 (xBar, v))
      vBar).toLinearMap.comp S.toLinearMap)) = _
    rw [LinearMap.det_comp, LinearMap.det_comp, mul_left_comm, ← LinearMap.det_comp,
      show S.symm.toLinearMap.comp S.toLinearMap = LinearMap.id from
        LinearMap.ext fun u ↦ S.symm_apply_apply u, LinearMap.det_id, mul_one]]
  exact (hsel J.1 J.2).2.2.2.2.2.2.2

end Papers.arxiv_2604_20988
