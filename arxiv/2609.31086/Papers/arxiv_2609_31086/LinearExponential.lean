module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronica Centorrino, Rawan Hoteit, Efe C.
   Balta, John Lygeros, "SPPID: Saddle-Point PID for Constrained Optimization", arXiv:2609.31086
   (v1), https://arxiv.org/abs/2609.31086. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31086.GlobalContraction

import PaperLib.Optimization.NonlinearProgramming.DebreuQuadForm
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Data.Real.Basic

/-!
# Linear-Exponential Convergence of Unified SPPID (§3.3)

Section 3.3 (`\label{thm:lin_exp_eq_ineq}`) of Veronica Centorrino, Rawan Hoteit, Efe C. Balta,
and John Lygeros, *SPPID: Saddle-Point PID for Constrained Optimization* (`arXiv:2609.31086v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Linear-exponential convergence (§3.3)**: `lin_exp_eq_ineq`.

## Source correspondence

- `sections/eq_ineq_constraints.tex`, `\label{thm:lin_exp_eq_ineq}` (lines 289–362):
  `lin_exp_eq_ineq`.

## Formalization Notes

- `sections/eq_ineq_constraints.tex`, `\label{thm:lin_exp_eq_ineq}` (lines 289–359): requires
  `ContDiffAt ℝ 2` at `x⋆` and uses a global metric `P_glob` (`sppidGlobalMetricMatrix`) for
  weak contraction and global convergence, together with a separate local metric `P_loc`
  (`saddleMetricP` on the active subsystem augmented with `I_{k_inact}` on inactive multipliers)
  for local strong contraction and exponential decay after finite-time entry into a ball around
  `z⋆`. See `Papers/arxiv-2609.31086/Comparison.lean` for the counterexample showing that no
  single constant metric `P ≻ 0` works globally and locally.
-/

public section

namespace Papers.arxiv_2609_31086

open Filter Matrix Metric Set Topology
open scoped ContDiff MatrixOrder NNReal RealInnerProductSpace

noncomputable section

section LocalLinearExponential

private def sppidTuplePackCLM (n p m : ℕ) :
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin m)) →L[ℝ]
      SPPIDState n p m where
  toFun q := sppidPack q.1 q.2.1 q.2.2
  map_add' _ _ := by ext (i | (i | j)) <;> rfl
  map_smul' _ _ := by ext (i | (i | j)) <;> rfl
  cont := continuous_sppidPack n p m

private def activeProjCLM {m : ℕ} (𝒜 : Set (Fin m)) [DecidablePred (· ∈ 𝒜)] :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) where
  toFun v := WithLp.toLp 2 (fun j ↦ if j ∈ 𝒜 then v j else 0)
  map_add' u v := by ext j; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' c v := by
    ext j; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp
  cont := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun j ↦ by
    by_cases hj : j ∈ 𝒜
    · simpa only [hj, ↓reduceIte] using PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j
    · simp only [hj, ↓reduceIte]; exact continuous_const

private def sppidSmoothLocalField {n p m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Matrix (Fin p) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (𝒜 : Set (Fin m)) [DecidablePred (· ∈ 𝒜)]
    (kPeq kIeq kDeq kPin kIin : ℝ) (z : SPPIDState n p m) : SPPIDState n p m :=
  let h := affineEqMap A b
  let x := sppidPrimal z; let ν := sppidNu z; let ξ := sppidXi z
  let r := activeProjCLM 𝒜 (ξ + kPin • g x)
  sppidPack (-(1 + kDeq • (Aᵀ * A))⁻¹.toEuclideanLin
      (gradient f x + Aᵀ.toEuclideanLin (ν + kPeq • h x) + (jacobianMatrix g x)ᵀ.toEuclideanLin r))
    (sppidEqDualField h kIeq x) (kIin • (r - ξ))

private lemma sppidField_eq_smoothLocal_near {n p m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A : Matrix (Fin p) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin p)}
    {xStar : EuclideanSpace ℝ (Fin n)} {νStar : EuclideanSpace ℝ (Fin p)}
    {ξStar : EuclideanSpace ℝ (Fin m)} [DecidablePred (· ∈ activeSet g xStar)]
    (hg_cont : Continuous g) (hf₂ : ContDiffAt ℝ 2 f xStar)
    (hg₂ : ∀ j, ContDiffAt ℝ 2 (fun y ↦ g y j) xStar)
    (hkkt : IsKKT f (affineEqMap A b) g xStar νStar ξStar)
    (hsc : HasStrictComplementarity g xStar ξStar) (kPeq kIeq kDeq : ℝ)
    {kPin : ℝ} (hkPin : 0 < kPin) (kIin : ℝ) :
    let 𝒜 := activeSet g xStar
    ∃ V : Set (SPPIDState n p m), IsOpen V ∧ sppidPack xStar νStar ξStar ∈ V ∧
      ContDiffOn ℝ 1 (sppidSmoothLocalField f A b g 𝒜 kPeq kIeq kDeq kPin kIin) V ∧
      ∀ z ∈ V, sppidField f (affineEqMap A b) g kPeq kIeq kDeq kPin kIin z =
        sppidSmoothLocalField f A b g 𝒜 kPeq kIeq kDeq kPin kIin z := by
  let 𝒜 := activeSet g xStar; let h := affineEqMap A b
  let zStar := sppidPack xStar νStar ξStar
  have hh_cd : ContDiff ℝ 1 h := contDiff_affineEqMap A b
  have hg₂_vec : ContDiffAt ℝ 2 g xStar := by
    rw [show g = (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap ∘
        fun y j ↦ g y j from funext fun _ ↦ rfl]
    exact (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap.contDiff.contDiffAt.comp
      xStar (contDiffAt_pi.mpr hg₂)
  obtain ⟨Vx, hVx_sub, hVx_open, hxStar_Vx⟩ := _root_.mem_nhds_iff.mp
    ((hf₂.eventually (by decide)).and (hg₂_vec.eventually (by decide)))
  let yfn : SPPIDState n p m → EuclideanSpace ℝ (Fin m) :=
    fun z ↦ sppidXi z + kPin • g (sppidPrimal z)
  have hy_cont : Continuous yfn :=
    sppidXi.continuous.add ((hg_cont.comp sppidPrimal.continuous).const_smul kPin)
  let Vact : Set (SPPIDState n p m) := {z | (∀ j ∈ 𝒜, 0 < yfn z j) ∧ (∀ j ∉ 𝒜, yfn z j < 0)}
  have hVact_open : IsOpen Vact := by
    rw [show Vact = (⋂ j : {j // j ∈ 𝒜}, (fun z ↦ yfn z j.1) ⁻¹' Set.Ioi 0) ∩
        (⋂ j : {j // j ∉ 𝒜}, (fun z ↦ yfn z j.1) ⁻¹' Set.Iio 0) by
      ext z; simp [Vact]]
    exact (isOpen_iInter_of_finite fun (j : {j // j ∈ 𝒜}) ↦ isOpen_Ioi.preimage
        ((EuclideanSpace.proj (𝕜 := ℝ) j.val).continuous.comp hy_cont)).inter
      (isOpen_iInter_of_finite fun (j : {j // j ∉ 𝒜}) ↦ isOpen_Iio.preimage
        ((EuclideanSpace.proj (𝕜 := ℝ) j.val).continuous.comp hy_cont))
  have hzStar_Vact : zStar ∈ Vact := by
    obtain ⟨_, _, hg_le, _, hcomp⟩ := (isKKT_iff f h g xStar νStar ξStar).mp hkkt
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · simp only [yfn, zStar, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sppidXi_sppidPack,
        sppidPrimal_sppidPack, (mem_activeSet_iff g xStar j).mp hj, mul_zero, add_zero]
      exact hsc j hj
    · have hgj : g xStar j < 0 := lt_of_le_of_ne (hg_le j) (by simpa [𝒜] using hj)
      have hξj : ξStar j = 0 := (mul_eq_zero.mp (hcomp j)).resolve_right hgj.ne
      simp only [yfn, zStar, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, sppidXi_sppidPack,
        sppidPrimal_sppidPack, hξj, zero_add]
      exact mul_neg_of_pos_of_neg hkPin hgj
  let V := (sppidPrimal ⁻¹' Vx) ∩ Vact
  refine ⟨V, (hVx_open.preimage sppidPrimal.continuous).inter hVact_open,
    ⟨by simpa [zStar] using hxStar_Vx, hzStar_Vact⟩, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨hfz, hgz⟩ := hVx_sub hz.1
    have hgj : ∀ j, ContDiffAt ℝ 2 (fun y ↦ g y j) (sppidPrimal z) := fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp (sppidPrimal z) hgz
    have hr_cd : ContDiffAt ℝ 1 (fun w ↦ activeProjCLM 𝒜 (yfn w)) z :=
      (activeProjCLM 𝒜).contDiff.contDiffAt.comp z (sppidXi.contDiff.contDiffAt.add
        (((hgz.of_le (by norm_num)).comp z sppidPrimal.contDiff.contDiffAt).const_smul kPin))
    have hJg_cd : ContDiffAt ℝ 1 (fun w ↦ (jacobianMatrix g (sppidPrimal w))ᵀ.toEuclideanLin
        (activeProjCLM 𝒜 (yfn w))) z := by
      have hsum : ContDiffAt ℝ 1 (fun w ↦ ∑ j : Fin m, activeProjCLM 𝒜 (yfn w) j •
          gradient (fun y ↦ g y j) (sppidPrimal w)) z :=
        ContDiffAt.sum fun j _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp
          z hr_cd).smul ((contDiffAt_gradient (hgj j)).comp z sppidPrimal.contDiff.contDiffAt)
      exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun w ↦
        jacobianMatrix_transpose_toEuclideanLin_eq_sum ..)
    let hMinv : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      -(Matrix.toEuclideanCLM (𝕜 := ℝ) (1 + kDeq • (Aᵀ * A))⁻¹)
    have hA_cd : ContDiffAt ℝ 1 (fun w ↦ Aᵀ.toEuclideanLin (sppidNu w +
        kPeq • h (sppidPrimal w))) z :=
      Aᵀ.toEuclideanLin.toContinuousLinearMap.contDiff.contDiffAt.comp z
        (sppidNu.contDiff.contDiffAt.add
          ((hh_cd.contDiffAt.comp z sppidPrimal.contDiff.contDiffAt).const_smul kPeq))
    have hprim : ContDiffAt ℝ 1 (fun w ↦ sppidPrimal
        (sppidSmoothLocalField f A b g 𝒜 kPeq kIeq kDeq kPin kIin w)) z := by
      have hcd := hMinv.contDiff.contDiffAt.comp z ((((contDiffAt_gradient hfz).comp z
        sppidPrimal.contDiff.contDiffAt).add hA_cd).add hJg_cd)
      exact hcd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        dsimp only [Function.comp_def, sppidSmoothLocalField, hMinv, yfn, h]
        rw [sppidPrimal_sppidPack, neg_apply, Matrix.toEuclideanCLM_apply])
    have hnu : ContDiffAt ℝ 1 (fun w ↦ sppidNu
        (sppidSmoothLocalField f A b g 𝒜 kPeq kIeq kDeq kPin kIin w)) z := by
      have hcd := (hh_cd.contDiffAt.comp z sppidPrimal.contDiff.contDiffAt).const_smul kIeq
      exact hcd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        dsimp only [Function.comp_def, sppidSmoothLocalField, h]
        rw [sppidNu_sppidPack, sppidEqDualField_def])
    have hxi : ContDiffAt ℝ 1 (fun w ↦ sppidXi
        (sppidSmoothLocalField f A b g 𝒜 kPeq kIeq kDeq kPin kIin w)) z := by
      have hcd := (hr_cd.sub sppidXi.contDiff.contDiffAt).const_smul kIin
      exact hcd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        dsimp only [Function.comp_def, sppidSmoothLocalField, yfn]; rw [sppidXi_sppidPack])
    rw [show sppidSmoothLocalField f A b g 𝒜 kPeq kIeq kDeq kPin kIin = fun w ↦
        sppidTuplePackCLM n p m (sppidPrimal (sppidSmoothLocalField f A b g 𝒜 kPeq kIeq kDeq
          kPin kIin w), (sppidNu (sppidSmoothLocalField f A b g 𝒜 kPeq kIeq kDeq kPin kIin w),
          sppidXi (sppidSmoothLocalField f A b g 𝒜 kPeq kIeq kDeq kPin kIin w))) by
      ext w (i | (i | j)) <;> rfl]
    exact ((sppidTuplePackCLM n p m).contDiff.contDiffAt.comp z
      (hprim.prodMk (hnu.prodMk hxi))).contDiffWithinAt
  · have hrel : reluVec (yfn z) = activeProjCLM 𝒜 (yfn z) := by
      ext j; simp only [reluVec_apply, activeProjCLM, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply]
      split_ifs with hj
      · exact max_eq_left (hz.2.1 j hj).le
      · exact max_eq_right (hz.2.2 j hj).le
    rw [sppidField_def, sppidSmoothLocalField, sppidPrimalField_def,
      sppidMetricMatrix_affineEqMap, jacobianMatrix_affineEqMap, antiWindupIneqField_def]
    change sppidPack _ _ _ = sppidPack _ _ _
    simp only [yfn] at hrel; rw [hrel]

private noncomputable def sppidSmoothLocalJacobianCLM {n p m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (A : Matrix (Fin p) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n)) (νStar : EuclideanSpace ℝ (Fin p))
    (ξStar : EuclideanSpace ℝ (Fin m)) [DecidablePred (· ∈ activeSet g xStar)]
    (kPeq kIeq kDeq kPin kIin : ℝ) : SPPIDState n p m →L[ℝ] SPPIDState n p m :=
  let 𝒜 := activeSet g xStar; let h := affineEqMap A b
  let MStar := 1 + kDeq • (Aᵀ * A)
  let JgA : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun j i ↦ if j ∈ 𝒜 then jacobianMatrix g xStar j i else 0
  let BStar := lagrangianHessian f h g xStar νStar ξStar + kPeq • (Aᵀ * A) + kPin • (JgAᵀ * JgA)
  sppidTuplePackCLM n p m ∘L
    ((-(Matrix.toEuclideanCLM (𝕜 := ℝ) MStar⁻¹)).comp
        (BStar.toEuclideanLin.toContinuousLinearMap.comp sppidPrimal +
          Aᵀ.toEuclideanLin.toContinuousLinearMap.comp sppidNu +
          JgAᵀ.toEuclideanLin.toContinuousLinearMap.comp sppidXi)).prod
      ((kIeq • A.toEuclideanLin.toContinuousLinearMap.comp sppidPrimal).prod
        (kIin • ((activeProjCLM 𝒜).comp
            (sppidXi + (kPin • JgA.toEuclideanLin.toContinuousLinearMap).comp sppidPrimal) -
          sppidXi)))

private lemma hasFDerivAt_sppidSmoothLocalField_activeTerm {n p m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)} {νStar : EuclideanSpace ℝ (Fin p)}
    {ξStar : EuclideanSpace ℝ (Fin m)} [DecidablePred (· ∈ activeSet g xStar)]
    (hg₂ : ∀ j, ContDiffAt ℝ 2 (fun y ↦ g y j) xStar) (kPin : ℝ) (j : Fin m) :
    let 𝒜 := activeSet g xStar; let zStar := sppidPack xStar νStar ξStar
    HasFDerivAt (fun w : SPPIDState n p m ↦
        activeProjCLM 𝒜 (sppidXi w + kPin • g (sppidPrimal w)) j •
          gradient (fun y ↦ g y j) (sppidPrimal w))
      (if j ∈ 𝒜 then
        ξStar j • ((Optimization.hessianMatrix (fun y ↦ g y j)
          xStar).toEuclideanLin.toContinuousLinearMap.comp sppidPrimal) +
        (((EuclideanSpace.proj (𝕜 := ℝ) j).comp sppidXi +
          kPin • ((innerSL ℝ (gradient (fun y ↦ g y j) xStar)).comp sppidPrimal)).smulRight
            (gradient (fun y ↦ g y j) xStar))
      else 0) zStar := by
  intro 𝒜 zStar
  have hprim : sppidPrimal zStar = xStar := sppidPrimal_sppidPack xStar νStar ξStar
  have hxi : sppidXi zStar = ξStar := sppidXi_sppidPack xStar νStar ξStar
  by_cases hj : j ∈ 𝒜
  · simp only [hj, ↓reduceIte]
    have hg_fd : HasFDerivAt (fun w : SPPIDState n p m ↦ g (sppidPrimal w) j)
        ((innerSL ℝ (gradient (fun y ↦ g y j) xStar)).comp sppidPrimal) zStar :=
      ((by rw [hprim]; exact ((hg₂ j).differentiableAt (by decide)).hasGradientAt.hasFDerivAt :
        HasFDerivAt (fun y ↦ g y j) (innerSL ℝ (gradient (fun y ↦ g y j) xStar))
          (sppidPrimal zStar))).comp zStar sppidPrimal.hasFDerivAt
    have hsc_eq : (fun w : SPPIDState n p m ↦
        activeProjCLM 𝒜 (sppidXi w + kPin • g (sppidPrimal w)) j) =
        fun w ↦ sppidXi w j + kPin * g (sppidPrimal w) j := by
      ext w; simp only [activeProjCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, PiLp.toLp_apply, hj, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
    have hsc : HasFDerivAt (fun w : SPPIDState n p m ↦
        activeProjCLM 𝒜 (sppidXi w + kPin • g (sppidPrimal w)) j)
        ((EuclideanSpace.proj (𝕜 := ℝ) j).comp sppidXi +
          kPin • ((innerSL ℝ (gradient (fun y ↦ g y j) xStar)).comp sppidPrimal)) zStar := by
      rw [hsc_eq]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp zStar sppidXi.hasFDerivAt).add
        (hg_fd.const_mul kPin)
    have hgr : HasFDerivAt (fun w : SPPIDState n p m ↦ gradient (fun y ↦ g y j) (sppidPrimal w))
        ((Optimization.hessianMatrix (fun y ↦ g y j)
          xStar).toEuclideanLin.toContinuousLinearMap.comp sppidPrimal) zStar :=
      (by rw [hprim]; exact hasFDerivAt_gradient (hg₂ j) : HasFDerivAt
        (gradient fun y ↦ g y j) (Optimization.hessianMatrix (fun y ↦ g y j)
          xStar).toEuclideanLin.toContinuousLinearMap (sppidPrimal zStar)).comp
        zStar sppidPrimal.hasFDerivAt
    have hsm := hsc.smul hgr
    have hj0 : g xStar j = 0 := (mem_activeSet_iff g xStar j).mp hj
    have hv : activeProjCLM 𝒜 (sppidXi zStar + kPin • g (sppidPrimal zStar)) j = ξStar j := by
      simp only [activeProjCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        PiLp.toLp_apply, hj, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hprim,
        hxi, hj0, mul_zero, add_zero]
    rwa [hv, hprim] at hsm
  · simp only [hj, ↓reduceIte]
    have h0 : (fun w : SPPIDState n p m ↦ activeProjCLM 𝒜 (sppidXi w + kPin • g (sppidPrimal w)) j
        • gradient (fun y ↦ g y j) (sppidPrimal w)) = fun _ ↦ 0 := by
      ext w; simp only [activeProjCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
        AddHom.coe_mk, PiLp.toLp_apply, hj, ↓reduceIte, zero_smul]
    rw [h0]; exact hasFDerivAt_const 0 zStar

private lemma hasFDerivAt_sppidSmoothLocalField {n p m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A : Matrix (Fin p) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin p)}
    {xStar : EuclideanSpace ℝ (Fin n)} {νStar : EuclideanSpace ℝ (Fin p)}
    {ξStar : EuclideanSpace ℝ (Fin m)} [DecidablePred (· ∈ activeSet g xStar)]
    (hf₂ : ContDiffAt ℝ 2 f xStar) (hg₂ : ∀ j, ContDiffAt ℝ 2 (fun y ↦ g y j) xStar)
    (hkkt : IsKKT f (affineEqMap A b) g xStar νStar ξStar)
    (kPeq kIeq kDeq kPin kIin : ℝ) :
    HasFDerivAt (sppidSmoothLocalField f A b g (activeSet g xStar) kPeq kIeq kDeq kPin kIin)
      (sppidSmoothLocalJacobianCLM f A b g xStar νStar ξStar kPeq kIeq kDeq kPin kIin)
      (sppidPack xStar νStar ξStar) := by
  let 𝒜 := activeSet g xStar; let h := affineEqMap A b
  let zStar := sppidPack xStar νStar ξStar
  let MStar := 1 + kDeq • (Aᵀ * A)
  let JgA : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun j i ↦ if j ∈ 𝒜 then jacobianMatrix g xStar j i else 0
  let BStar := lagrangianHessian f h g xStar νStar ξStar + kPeq • (Aᵀ * A) + kPin • (JgAᵀ * JgA)
  have hprim : sppidPrimal zStar = xStar := sppidPrimal_sppidPack xStar νStar ξStar
  have hh_hess : ∀ i : Fin p, Optimization.hessianMatrix (fun y ↦ h y i) xStar = 0 := fun i ↦ by
    have hh_eq : (fun y ↦ h y i) =
        fun w ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) (A.toEuclideanLin w - b) :=
      funext fun w ↦ by simp [h, affineEqMap_apply]
    have hfd : (fun y ↦ fderiv ℝ (fun w ↦ h w i) y) =
        fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).comp
          A.toEuclideanLin.toContinuousLinearMap := by
      ext y v; rw [hh_eq]
      have h1 : HasFDerivAt (fun w ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) (A.toEuclideanLin w - b))
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp A.toEuclideanLin.toContinuousLinearMap) y :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y
          (A.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.sub_const b)
      rw [h1.fderiv]
    ext j l; simp [Optimization.hessianMatrix_apply, hfd]
  have hgf : HasFDerivAt (fun w : SPPIDState n p m ↦ gradient f (sppidPrimal w))
      ((Optimization.hessianMatrix f xStar).toEuclideanLin.toContinuousLinearMap.comp
        sppidPrimal) zStar :=
    (by rw [hprim]; exact hasFDerivAt_gradient hf₂ : HasFDerivAt (gradient f)
      (Optimization.hessianMatrix f xStar).toEuclideanLin.toContinuousLinearMap
      (sppidPrimal zStar)).comp zStar sppidPrimal.hasFDerivAt
  have hJg_sum : HasFDerivAt (fun w : SPPIDState n p m ↦
      (jacobianMatrix g (sppidPrimal w))ᵀ.toEuclideanLin
        (activeProjCLM 𝒜 (sppidXi w + kPin • g (sppidPrimal w))))
      (∑ j : Fin m, if j ∈ 𝒜 then
        ξStar j • ((Optimization.hessianMatrix (fun y ↦ g y j)
          xStar).toEuclideanLin.toContinuousLinearMap.comp sppidPrimal) +
        (((EuclideanSpace.proj (𝕜 := ℝ) j).comp sppidXi +
          kPin • ((innerSL ℝ (gradient (fun y ↦ g y j) xStar)).comp sppidPrimal)).smulRight
            (gradient (fun y ↦ g y j) xStar))
      else 0) zStar := by
    rw [show (fun w : SPPIDState n p m ↦ (jacobianMatrix g (sppidPrimal w))ᵀ.toEuclideanLin
          (activeProjCLM 𝒜 (sppidXi w + kPin • g (sppidPrimal w)))) =
        fun w ↦ ∑ j : Fin m, activeProjCLM 𝒜 (sppidXi w + kPin • g (sppidPrimal w)) j •
          gradient (fun y ↦ g y j) (sppidPrimal w) from
      funext fun w ↦ jacobianMatrix_transpose_toEuclideanLin_eq_sum ..]
    exact HasFDerivAt.fun_sum fun j _ ↦
      hasFDerivAt_sppidSmoothLocalField_activeTerm hg₂ kPin j
  have hh_fd_z : HasFDerivAt (fun w : SPPIDState n p m ↦ h (sppidPrimal w))
      (A.toEuclideanLin.toContinuousLinearMap.comp sppidPrimal) zStar := by
    rw [show (fun w : SPPIDState n p m ↦ h (sppidPrimal w)) =
        fun w ↦ A.toEuclideanLin.toContinuousLinearMap (sppidPrimal w) - b from
      funext fun w ↦ affineEqMap_apply A b (sppidPrimal w)]
    exact (A.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp zStar
      sppidPrimal.hasFDerivAt).sub_const b
  have hA_fd : HasFDerivAt (fun w : SPPIDState n p m ↦ Aᵀ.toEuclideanLin
      (sppidNu w + kPeq • h (sppidPrimal w)))
      (Aᵀ.toEuclideanLin.toContinuousLinearMap.comp
        (sppidNu + kPeq • A.toEuclideanLin.toContinuousLinearMap.comp sppidPrimal)) zStar :=
    Aᵀ.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp zStar
      (sppidNu.hasFDerivAt.add (hh_fd_z.const_smul kPeq))
  have hq_fd : HasFDerivAt (fun w : SPPIDState n p m ↦ gradient f (sppidPrimal w) +
        Aᵀ.toEuclideanLin (sppidNu w + kPeq • h (sppidPrimal w)) +
        (jacobianMatrix g (sppidPrimal w))ᵀ.toEuclideanLin
          (activeProjCLM 𝒜 (sppidXi w + kPin • g (sppidPrimal w))))
      (BStar.toEuclideanLin.toContinuousLinearMap.comp sppidPrimal +
        Aᵀ.toEuclideanLin.toContinuousLinearMap.comp sppidNu +
        JgAᵀ.toEuclideanLin.toContinuousLinearMap.comp sppidXi) zStar := by
    refine ((hgf.add hA_fd).add hJg_sum).congr_fderiv (ContinuousLinearMap.ext fun dz ↦ ?_)
    have hξ_inact : ∀ j : Fin m, j ∉ 𝒜 → ξStar j = 0 := fun j hj ↦ by
      have hgj : g xStar j < 0 := lt_of_le_of_ne (hkkt.2.2.1 j)
        (by simpa [𝒜, mem_activeSet_iff] using hj)
      exact (mul_eq_zero.mp (hkkt.2.2.2.2 j)).resolve_right hgj.ne
    have hH_sum : ∑ j : Fin m, (if j ∈ 𝒜 then ξStar j • (Optimization.hessianMatrix (fun y ↦ g y j)
        xStar).toEuclideanLin (sppidPrimal dz) else 0) =
        (∑ j : Fin m, ξStar j • Optimization.hessianMatrix (fun y ↦ g y j) xStar).toEuclideanLin
          (sppidPrimal dz) := by
      rw [map_sum Matrix.toEuclideanLin, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ 𝒜
      · simp [hj, map_smul Matrix.toEuclideanLin]
      · simp [hj, hξ_inact j hj]
    have hJgA_xi : ∑ j : Fin m, (if j ∈ 𝒜 then sppidXi dz j • gradient (fun y ↦ g y j) xStar
        else 0) = JgAᵀ.toEuclideanLin (sppidXi dz) := by
      ext i; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, JgA, Matrix.of_apply, jacobianMatrix_apply]
      rw [WithLp.ofLp_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ 𝒜 <;> simp [hj, mul_comm]
    have hJgA_dx : ∑ j : Fin m, (if j ∈ 𝒜 then (kPin * ⟪gradient (fun y ↦ g y j) xStar,
        sppidPrimal dz⟫) • gradient (fun y ↦ g y j) xStar else 0) =
        kPin • (JgAᵀ * JgA).toEuclideanLin (sppidPrimal dz) := by
      ext i; simp only [PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.mul_apply, Matrix.transpose_apply, JgA, Matrix.of_apply, jacobianMatrix_apply]
      rw [WithLp.ofLp_sum, Finset.sum_apply]; simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ 𝒜
      · simp only [hj, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
      · simp [hj]
    have hsum_split : ∑ j : Fin m, (if j ∈ 𝒜 then ξStar j • (Optimization.hessianMatrix
          (fun y ↦ g y j) xStar).toEuclideanLin (sppidPrimal dz) +
          ((sppidXi dz j + kPin * ⟪gradient (fun y ↦ g y j) xStar, sppidPrimal dz⟫) •
            gradient (fun y ↦ g y j) xStar) else 0) =
        (∑ j : Fin m, if j ∈ 𝒜 then ξStar j • (Optimization.hessianMatrix (fun y ↦ g y j)
          xStar).toEuclideanLin (sppidPrimal dz) else 0) +
        (∑ j : Fin m, if j ∈ 𝒜 then sppidXi dz j • gradient (fun y ↦ g y j) xStar else 0) +
        (∑ j : Fin m, if j ∈ 𝒜 then (kPin * ⟪gradient (fun y ↦ g y j) xStar, sppidPrimal dz⟫) •
          gradient (fun y ↦ g y j) xStar else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j ∈ 𝒜
      · simp only [hj, ↓reduceIte, add_smul]; abel
      · simp [hj]
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, sum_apply,
      LinearMap.coe_toContinuousLinearMap']
    have hsum_lhs : (∑ x : Fin m, (if x ∈ 𝒜 then ξStar x • ((Optimization.hessianMatrix
          (fun y ↦ g y x) xStar).toEuclideanLin.toContinuousLinearMap.comp sppidPrimal) +
          (((EuclideanSpace.proj (𝕜 := ℝ) x).comp sppidXi + kPin • ((innerSL ℝ (gradient
            (fun y ↦ g y x) xStar)).comp sppidPrimal)).smulRight (gradient (fun y ↦ g y x) xStar))
          else 0) dz) =
        ∑ j : Fin m, (if j ∈ 𝒜 then ξStar j • (Optimization.hessianMatrix (fun y ↦ g y j)
          xStar).toEuclideanLin (sppidPrimal dz) +
          ((sppidXi dz j + kPin * ⟪gradient (fun y ↦ g y j) xStar, sppidPrimal dz⟫) •
            gradient (fun y ↦ g y j) xStar) else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ 𝒜 <;> simp [hj]
    rw [hsum_lhs, hsum_split, hH_sum, hJgA_xi, hJgA_dx]
    dsimp only [BStar]
    have hnu0 : (∑ i : Fin p, νStar i • Optimization.hessianMatrix (fun y ↦ h y i) xStar) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [hh_hess i]
    rw [lagrangianHessian_def, hnu0, add_zero]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      Matrix.mul_toEuclideanLin_apply]
    abel
  have hprim_fd := (-(Matrix.toEuclideanCLM (𝕜 := ℝ) MStar⁻¹)).hasFDerivAt.comp zStar hq_fd
  have hnu_fd : HasFDerivAt (fun w : SPPIDState n p m ↦ sppidEqDualField h kIeq (sppidPrimal w))
      (kIeq • A.toEuclideanLin.toContinuousLinearMap.comp sppidPrimal) zStar :=
    hh_fd_z.const_smul kIeq
  have hxi_fd : HasFDerivAt (fun w : SPPIDState n p m ↦ kIin •
        (activeProjCLM 𝒜 (sppidXi w + kPin • g (sppidPrimal w)) - sppidXi w))
      (kIin • ((activeProjCLM 𝒜).comp
          (sppidXi + (kPin • JgA.toEuclideanLin.toContinuousLinearMap).comp sppidPrimal) -
        sppidXi)) zStar := by
    have hg_all : HasFDerivAt (fun w : SPPIDState n p m ↦ g (sppidPrimal w))
        ((jacobianMatrix g xStar).toEuclideanLin.toContinuousLinearMap.comp sppidPrimal) zStar := by
      have hg_diff_x : DifferentiableAt ℝ g (sppidPrimal zStar) := by
        rw [hprim]
        have hg₂_vec : ContDiffAt ℝ 2 g xStar := by
          rw [show g = (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap ∘
              fun y j ↦ g y j from funext fun _ ↦ rfl]
          exact (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearMap.contDiff
            |>.contDiffAt.comp xStar (contDiffAt_pi.mpr hg₂)
        exact hg₂_vec.differentiableAt (by decide)
      refine (hg_diff_x.hasFDerivAt.comp zStar sppidPrimal.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun dz ↦ ?_)
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
      rw [← hprim, jacobianMatrix_toEuclideanLin_apply hg_diff_x]
    have hact_fd := ((activeProjCLM 𝒜).hasFDerivAt.comp zStar
      (sppidXi.hasFDerivAt.add (hg_all.const_smul kPin))).sub sppidXi.hasFDerivAt
    refine (hact_fd.const_smul kIin).congr_fderiv (ContinuousLinearMap.ext fun dz ↦ ?_)
    ext j
    simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, add_apply,
      LinearMap.coe_toContinuousLinearMap', activeProjCLM, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk, PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply,
      smul_eq_mul, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, JgA,
      Matrix.of_apply]
    split_ifs <;> simp
  rw [show sppidSmoothLocalField f A b g 𝒜 kPeq kIeq kDeq kPin kIin = fun w ↦
      sppidTuplePackCLM n p m
        (-(Matrix.toEuclideanCLM (𝕜 := ℝ) MStar⁻¹)
          (gradient f (sppidPrimal w) + Aᵀ.toEuclideanLin (sppidNu w + kPeq • h (sppidPrimal w)) +
            (jacobianMatrix g (sppidPrimal w))ᵀ.toEuclideanLin
              (activeProjCLM 𝒜 (sppidXi w + kPin • g (sppidPrimal w)))),
        (sppidEqDualField h kIeq (sppidPrimal w),
        kIin • (activeProjCLM 𝒜 (sppidXi w + kPin • g (sppidPrimal w)) - sppidXi w))) from rfl]
  exact (sppidTuplePackCLM n p m).hasFDerivAt.comp zStar (hprim_fd.prodMk (hnu_fd.prodMk hxi_fd))

private lemma posDef_augmentedHessian_local {n p m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A : Matrix (Fin p) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin p)}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : ∀ y, DifferentiableAt ℝ f y)
    (hg_conv : ∀ j, ConvexOn ℝ Set.univ (fun y ↦ g y j))
    (hg_diff : ∀ j y, DifferentiableAt ℝ (fun w ↦ g w j) y)
    {xStar : EuclideanSpace ℝ (Fin n)} {νStar : EuclideanSpace ℝ (Fin p)}
    {ξStar : EuclideanSpace ℝ (Fin m)}
    (hf₂ : ContDiffAt ℝ 2 f xStar) (hg₂ : ∀ j, ContDiffAt ℝ 2 (fun y ↦ g y j) xStar)
    (hkkt : IsKKT f (affineEqMap A b) g xStar νStar ξStar)
    (hsc : HasStrictComplementarity g xStar ξStar)
    (hsosc : HasSOSC f (affineEqMap A b) g xStar νStar ξStar)
    {kPeq kPin : ℝ} (hkPeq : 0 < kPeq) (hkPin : 0 < kPin)
    [DecidablePred (· ∈ activeSet g xStar)] :
    let 𝒜 := activeSet g xStar
    let JgA : Matrix (Fin m) (Fin n) ℝ :=
      Matrix.of fun j i ↦ if j ∈ 𝒜 then jacobianMatrix g xStar j i else 0
    (lagrangianHessian f (affineEqMap A b) g xStar νStar ξStar +
      kPeq • (Aᵀ * A) + kPin • (JgAᵀ * JgA)).PosDef := by
  intro 𝒜 JgA
  let h := affineEqMap A b
  let B₁ := lagrangianHessian f h g xStar νStar ξStar + kPeq • (Aᵀ * A) + kPin • (JgAᵀ * JgA)
  have hH_psd : (lagrangianHessian f h g xStar νStar ξStar).PosSemidef := by
    have hh_hess : ∀ i : Fin p, Optimization.hessianMatrix (fun y ↦ h y i) xStar = 0 := fun i ↦ by
      have hh_eq : (fun y ↦ h y i) =
          fun w ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) (A.toEuclideanLin w - b) :=
        funext fun w ↦ by simp [h, affineEqMap_apply]
      have hfd : (fun y ↦ fderiv ℝ (fun w ↦ h w i) y) =
          fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).comp
            A.toEuclideanLin.toContinuousLinearMap := by
        ext y v; rw [hh_eq]
        have h1 : HasFDerivAt (fun w ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) (A.toEuclideanLin w - b))
            ((EuclideanSpace.proj (𝕜 := ℝ) i).comp A.toEuclideanLin.toContinuousLinearMap) y :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y
            (A.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.sub_const b)
        rw [h1.fderiv]
      ext j l; simp [Optimization.hessianMatrix_apply, hfd]
    have hsum_psd : (∑ j : Fin m, ξStar j • Optimization.hessianMatrix (fun y ↦ g y j)
        xStar).PosSemidef :=
      Finset.sum_induction _ (fun (X : Matrix (Fin n) (Fin n) ℝ) ↦ X.PosSemidef)
        (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun j _ ↦
        (posSemidef_hessianMatrix_of_convexOn (hg_conv j) (hg_diff j) (hg₂ j)).smul
          (hkkt.2.2.2.1 j)
    rw [lagrangianHessian_def, Finset.sum_eq_zero (fun i _ ↦ by simp [hh_hess i]), add_zero]
    exact (posSemidef_hessianMatrix_of_convexOn hf_conv hf_diff hf₂).add hsum_psd
  have hB₁_symm : B₁.IsSymm := by
    have hsq : ∀ {r : ℕ} (X : Matrix (Fin r) (Fin n) ℝ), (Xᵀ * X).IsSymm := fun X ↦ by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    exact ((Matrix.isHermitian_iff_isSymm.mp hH_psd.isHermitian).add
      ((hsq A).smul kPeq)).add ((hsq JgA).smul kPin)
  refine posDef_of_symm_inner_pos hB₁_symm fun d hd_ne ↦ ?_
  have hH_nn : 0 ≤ ⟪d, (lagrangianHessian f h g xStar νStar ξStar).toEuclideanLin d⟫ := by
    have hdot := hH_psd.dotProduct_mulVec_nonneg d.ofLp
    simpa only [star_trivial, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hdot
  have hAtA : ⟪d, (Aᵀ * A).toEuclideanLin d⟫ = ‖A.toEuclideanLin d‖ ^ 2 := by
    rw [Matrix.mul_toEuclideanLin_apply, ← Matrix.conjTranspose_eq_transpose_of_trivial A,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
  have hJtJ : ⟪d, (JgAᵀ * JgA).toEuclideanLin d⟫ = ‖JgA.toEuclideanLin d‖ ^ 2 := by
    rw [Matrix.mul_toEuclideanLin_apply, ← Matrix.conjTranspose_eq_transpose_of_trivial JgA,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
  rw [show ⟪d, B₁.toEuclideanLin d⟫ =
      ⟪d, (lagrangianHessian f h g xStar νStar ξStar).toEuclideanLin d⟫ +
      kPeq * ‖A.toEuclideanLin d‖ ^ 2 + kPin * ‖JgA.toEuclideanLin d‖ ^ 2 by
    simp only [B₁, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, real_inner_smul_right, hAtA, hJtJ]]
  by_cases hker : A.toEuclideanLin d = 0 ∧ JgA.toEuclideanLin d = 0
  · have hd_cone : d ∈ criticalCone h g xStar ξStar := by
      refine ⟨fun j hj h0 ↦ absurd (hsc j hj) (not_lt.mpr h0.le), fun j hj _ ↦ ?_, ?_⟩
      · have hj0 := congrArg (fun u : EuclideanSpace ℝ (Fin m) ↦ u j) hker.2
        have hmem : j ∈ 𝒜 := hj
        simp only [JgA, hmem, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
          dotProduct, Matrix.of_apply, jacobianMatrix_apply, PiLp.zero_apply] at hj0
        simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm,
          show (g xStar).ofLp j = 0 from (mem_activeSet_iff g xStar j).mp hmem, ↓reduceIte]
          using hj0
      · simpa [h, jacobianMatrix_affineEqMap] using hker.1
    have hpos := hsosc d hd_cone hd_ne
    nlinarith [sq_nonneg ‖A.toEuclideanLin d‖, sq_nonneg ‖JgA.toEuclideanLin d‖]
  · rcases not_and_or.mp hker with hA_ne | hJ_ne
    · have h1 := mul_pos hkPeq (sq_pos_of_pos (norm_pos_iff.mpr hA_ne))
      have h2 := mul_nonneg hkPin.le (sq_nonneg ‖JgA.toEuclideanLin d‖)
      linarith
    · have h1 := mul_nonneg hkPeq.le (sq_nonneg ‖A.toEuclideanLin d‖)
      have h2 := mul_pos hkPin (sq_pos_of_pos (norm_pos_iff.mpr hJ_ne))
      linarith

private lemma exists_active_saddle_lmi {n p m kAct : ℕ} [NeZero n]
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A : Matrix (Fin p) (Fin n) ℝ} (b : EuclideanSpace ℝ (Fin p))
    {xStar : EuclideanSpace ℝ (Fin n)} (eAct : {j : Fin m // j ∈ activeSet g xStar} ≃ Fin kAct)
    (hlicq : HasLICQ (affineEqMap A b) g xStar)
    {B₁ : Matrix (Fin n) (Fin n) ℝ} (hB₁_pd : B₁.PosDef)
    {kIeq kDeq kPin kIin : ℝ} (hkIeq : 0 < kIeq) (hkDeq : 0 ≤ kDeq) (hkPin : 0 < kPin)
    (hkIin : 0 < kIin) :
    let MStar := 1 + kDeq • (Aᵀ * A)
    let JgAct : Matrix (Fin kAct) (Fin n) ℝ :=
      Matrix.of fun k i ↦ jacobianMatrix g xStar (eAct.symm k).1 i
    let CAct : Matrix (Fin (p + kAct)) (Fin n) ℝ := Matrix.of fun q j ↦
      match finSumFinEquiv.symm q with
      | Sum.inl i => A i j
      | Sum.inr k => JgAct k j
    let θDiag : Fin (p + kAct) → ℝ := fun q ↦ match finSumFinEquiv.symm q with
      | Sum.inl _ => kIeq
      | Sum.inr _ => kIin * kPin
    let ΘAct := Matrix.diagonal θDiag
    let SAct := saddleMatrix MStar B₁ CAct ΘAct
    ∃ (PAct : Matrix (Fin n ⊕ Fin (p + kAct)) (Fin n ⊕ Fin (p + kAct)) ℝ) (cAct : ℝ),
      PAct.PosDef ∧ 0 < cAct ∧ SActᵀ * PAct + PAct * SAct ≤ -(2 * cAct) • PAct := by
  classical
  intro MStar JgAct CAct θDiag ΘAct SAct
  let 𝒜 := activeSet g xStar
  let h := affineEqMap A b
  have hM_symm : MStar.IsSymm := by
    have hs := sppidMetricMatrix_isSymm h kDeq xStar; rwa [sppidMetricMatrix_affineEqMap] at hs
  have hB₁_symm : B₁.IsSymm := Matrix.isHermitian_iff_isSymm.mp hB₁_pd.isHermitian
  by_cases hq : p + kAct = 0
  · have hp0 : p = 0 := by omega
    have hkAct0 : kAct = 0 := by omega
    subst hp0; subst hkAct0
    obtain ⟨hbMin, _, hbLo, _⟩ := posDef_eigenvalue_loewner_bounds hB₁_pd
    let bMin := hB₁_pd.isHermitian.minEigenvalue
    refine ⟨1, bMin, Matrix.PosDef.one, hbMin, ?_⟩
    have hM1 : MStar = 1 := by
      ext i j; simp only [MStar, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
    have hSAct_eq : SAct = Matrix.fromBlocks (-B₁) 0 0 0 := by
      ext (i | j) (k | l)
      · simp [SAct, saddleMatrix_def, hM1]
      · exact False.elim (Fin.elim0 l)
      · exact False.elim (Fin.elim0 j)
      · exact False.elim (Fin.elim0 j)
    have hsub_eq : -(2 * bMin) • (1 : Matrix (Fin n ⊕ Fin (0 + 0)) (Fin n ⊕ Fin (0 + 0)) ℝ) -
        ((Matrix.fromBlocks (-B₁) 0 0 0)ᵀ + Matrix.fromBlocks (-B₁) 0 0 0) =
        Matrix.fromBlocks ((2 : ℝ) • (B₁ - bMin • 1)) 0 0 0 := by
      ext (i | j) (k | l)
      · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.add_apply,
          Matrix.fromBlocks_transpose, Matrix.fromBlocks_apply₁₁, Matrix.transpose_neg,
          hB₁_symm.eq, Matrix.neg_apply, Sum.inl.injEq, smul_eq_mul]
        ring
      · exact False.elim (Fin.elim0 l)
      · exact False.elim (Fin.elim0 j)
      · exact False.elim (Fin.elim0 j)
    rw [hSAct_eq, Matrix.mul_one, Matrix.one_mul, Matrix.le_iff, hsub_eq]
    exact posSemidef_fromBlocks_diag ((Matrix.le_iff.mp hbLo).smul zero_le_two)
      Matrix.PosSemidef.zero
  · have : NeZero (p + kAct) := ⟨hq⟩
    have hC_pd : (CAct * CActᵀ).PosDef := by
      refine Optimization.posDef_mul_transpose_of_injective fun u v huv ↦ sub_eq_zero.mp ?_
      have h0 : CActᵀ *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
      let lam : Fin p → ℝ := fun i ↦ (u - v) (finSumFinEquiv (Sum.inl i))
      let mu : Fin m → ℝ := fun j ↦
        if hj : j ∈ 𝒜 then (u - v) (finSumFinEquiv (Sum.inr (eAct ⟨j, hj⟩))) else 0
      have hsum : (∑ i, lam i • gradient (fun y ↦ h y i) xStar) +
          (∑ j, mu j • gradient (fun y ↦ g y j) xStar) = 0 := by
        ext l
        have hl := congrFun h0 l
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, CAct, Matrix.of_apply] at hl
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type] at hl
        simp only [finSumFinEquiv.symm_apply_apply, JgAct, Matrix.of_apply] at hl
        rw [PiLp.add_apply, WithLp.ofLp_sum, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_apply,
          PiLp.zero_apply]
        convert hl using 2
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [PiLp.smul_apply, smul_eq_mul]
          rw [← jacobianMatrix_apply, jacobianMatrix_affineEqMap]; dsimp [lam]; ring
        · simp only [PiLp.smul_apply, smul_eq_mul]
          have hsub_zero : ∑ j : {j // j ∉ 𝒜},
              mu j.1 * (gradient (fun y ↦ g y j.1) xStar).ofLp l = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by
              dsimp only [mu]; simp only [j.2, ↓reduceDIte, zero_mul]
          rw [← Fintype.sum_subtype_add_sum_subtype (p := (· ∈ 𝒜))
              (fun j ↦ mu j * (gradient (fun y ↦ g y j) xStar).ofLp l), hsub_zero, add_zero]
          exact Fintype.sum_equiv eAct _ _ fun j ↦ by
            dsimp only [mu]
            simp only [𝒜, j.2, ↓reduceDIte, eAct.symm_apply_apply, mul_comm, jacobianMatrix_apply]
      obtain ⟨hlam0, hmu0⟩ := (hasLICQ_iff_forall_sum_eq_zero h g xStar).mp hlicq lam mu
        (fun j hj ↦ by dsimp only [mu]; simp only [𝒜, hj, ↓reduceDIte]) hsum
      ext q; rcases hq_eq : finSumFinEquiv.symm q with i | k
      · have h1 := congrFun hlam0 i
        simpa [lam, show q = finSumFinEquiv (Sum.inl i) from
          finSumFinEquiv.symm.injective (by simp [hq_eq])] using h1
      · have h1 := congrFun hmu0 (eAct.symm k).1
        dsimp only [mu] at h1
        simp only [𝒜, (eAct.symm k).2, ↓reduceDIte, Subtype.coe_eta, eAct.apply_symm_apply] at h1
        simpa [show q = finSumFinEquiv (Sum.inr k) from
          finSumFinEquiv.symm.injective (by simp [hq_eq])] using h1
    have hM_pd : MStar.PosDef := by
      have hm := sppidMetricMatrix_posDef h hkDeq xStar; rwa [sppidMetricMatrix_affineEqMap] at hm
    obtain ⟨hmMin, hmMax, hM_lo, hM_hi⟩ := posDef_eigenvalue_loewner_bounds hM_pd
    obtain ⟨hbMin, hbMax, hB_lo, hB_hi⟩ := posDef_eigenvalue_loewner_bounds hB₁_pd
    obtain ⟨haMin, haMax, hA_lo, hA_hi⟩ := posDef_eigenvalue_loewner_bounds hC_pd
    let mMin := hM_pd.isHermitian.minEigenvalue; let mMax := hM_pd.isHermitian.maxEigenvalue
    let bMin := hB₁_pd.isHermitian.minEigenvalue; let bMax := hB₁_pd.isHermitian.maxEigenvalue
    let aMin := hC_pd.isHermitian.minEigenvalue; let aMax := hC_pd.isHermitian.maxEigenvalue
    let θMin := min kIeq (kIin * kPin); let θMax := max kIeq (kIin * kPin)
    have hθMin_pos : 0 < θMin := lt_min hkIeq (mul_pos hkIin hkPin)
    have hθMax_pos : 0 < θMax := lt_of_lt_of_le hkIeq (le_max_left _ _)
    have hΘ_lo : θMin • (1 : Matrix (Fin (p + kAct)) (Fin (p + kAct)) ℝ) ≤ ΘAct := by
      rw [Matrix.le_iff, show ΘAct - θMin • (1 : Matrix (Fin (p + kAct)) (Fin (p + kAct)) ℝ) =
          Matrix.diagonal (fun q ↦ θDiag q - θMin) by
        ext i j; by_cases hij : i = j <;> simp [ΘAct, hij]]
      exact Matrix.PosSemidef.diagonal fun q ↦ sub_nonneg.mpr <| by
        dsimp only [θDiag, θMin]; cases finSumFinEquiv.symm q <;>
          [exact min_le_left _ _; exact min_le_right _ _]
    have hΘ_hi : ΘAct ≤ θMax • (1 : Matrix (Fin (p + kAct)) (Fin (p + kAct)) ℝ) := by
      rw [Matrix.le_iff, show θMax • (1 : Matrix (Fin (p + kAct)) (Fin (p + kAct)) ℝ) - ΘAct =
          Matrix.diagonal (fun q ↦ θMax - θDiag q) by
        ext i j; by_cases hij : i = j <;> simp [ΘAct, hij]]
      exact Matrix.PosSemidef.diagonal fun q ↦ sub_nonneg.mpr <| by
        dsimp only [θDiag, θMax]; cases finSumFinEquiv.symm q <;>
          [exact le_max_left _ _; exact le_max_right _ _]
    let α := saddleAlpha mMin bMin bMax aMax θMax
    refine ⟨saddleMetricP MStar CAct ΘAct α, saddleCeq mMax aMin θMin α,
      saddleMetricP_posDef hmMin hbMin hbMax haMax hθMin_pos hθMax_pos
        hM_lo hB_lo hB_hi hA_hi hΘ_lo hΘ_hi,
      saddleCeq_pos hmMax haMin hθMin_pos (saddleAlpha_pos hmMin hbMin hbMax haMax hθMax_pos),
      saddle_lmi hmMin hmMax hbMin hbMax haMin haMax hθMin_pos hθMax_pos
        hM_symm hB₁_symm (Matrix.isSymm_diagonal θDiag) hM_lo hM_hi hB_lo hB_hi hA_lo hA_hi
        hΘ_lo hΘ_hi⟩

private def sppidActiveSplitEquiv {n p m kAct kInact : ℕ}
    (eIneq : Fin m ≃ Fin kAct ⊕ Fin kInact) :
    Fin n ⊕ (Fin p ⊕ Fin m) ≃ (Fin n ⊕ Fin (p + kAct)) ⊕ Fin kInact where
  toFun idx := match idx with
    | Sum.inl i => Sum.inl (Sum.inl i)
    | Sum.inr (Sum.inl i) => Sum.inl (Sum.inr (finSumFinEquiv (Sum.inl i)))
    | Sum.inr (Sum.inr j) => match eIneq j with
      | Sum.inl a => Sum.inl (Sum.inr (finSumFinEquiv (Sum.inr a)))
      | Sum.inr b₀ => Sum.inr b₀
  invFun idx := match idx with
    | Sum.inl (Sum.inl i) => Sum.inl i
    | Sum.inl (Sum.inr q) => match finSumFinEquiv.symm q with
      | Sum.inl i => Sum.inr (Sum.inl i)
      | Sum.inr a => Sum.inr (Sum.inr (eIneq.symm (Sum.inl a)))
    | Sum.inr b₀ => Sum.inr (Sum.inr (eIneq.symm (Sum.inr b₀)))
  left_inv := by
    rintro (i | (i | j))
    · rfl
    · simp
    · dsimp only; cases hq : eIneq j with
      | inl a => simp [← hq]
      | inr b₀ => simp [← hq]
  right_inv := by
    rintro ((i | q) | b₀)
    · rfl
    · dsimp only; cases hq : finSumFinEquiv.symm q with
      | inl i => simp [show q = finSumFinEquiv (Sum.inl i) by rw [← hq]; simp]
      | inr a => simp [show q = finSumFinEquiv (Sum.inr a) by rw [← hq]; simp]
    · simp

private lemma sppidActiveSplitEquiv_symm_inl_inl {n p m kAct kInact : ℕ}
    (eIneq : Fin m ≃ Fin kAct ⊕ Fin kInact) (i : Fin n) :
    (sppidActiveSplitEquiv (n := n) (p := p) eIneq).symm (Sum.inl (Sum.inl i)) = Sum.inl i := rfl

private lemma sppidActiveSplitEquiv_symm_inl_inr_inl {n p m kAct kInact : ℕ}
    (eIneq : Fin m ≃ Fin kAct ⊕ Fin kInact) (i : Fin p) :
    (sppidActiveSplitEquiv (n := n) (p := p) eIneq).symm
      (Sum.inl (Sum.inr (finSumFinEquiv (Sum.inl i)))) = Sum.inr (Sum.inl i) := by
  dsimp only [sppidActiveSplitEquiv, Equiv.coe_fn_symm_mk]; simp

private lemma sppidActiveSplitEquiv_symm_inl_inr_inr {n p m kAct kInact : ℕ}
    (eIneq : Fin m ≃ Fin kAct ⊕ Fin kInact) (a : Fin kAct) :
    (sppidActiveSplitEquiv (n := n) (p := p) eIneq).symm
      (Sum.inl (Sum.inr (finSumFinEquiv (Sum.inr a)))) =
      Sum.inr (Sum.inr (eIneq.symm (Sum.inl a))) := by
  dsimp only [sppidActiveSplitEquiv, Equiv.coe_fn_symm_mk]; simp

private lemma sppidActiveSplitEquiv_symm_inr {n p m kAct kInact : ℕ}
    (eIneq : Fin m ≃ Fin kAct ⊕ Fin kInact) (b₀ : Fin kInact) :
    (sppidActiveSplitEquiv (n := n) (p := p) eIneq).symm (Sum.inr b₀) =
      Sum.inr (Sum.inr (eIneq.symm (Sum.inr b₀))) := rfl

private noncomputable def sppidActiveSBlock {n p m kAct kInact : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (A : Matrix (Fin p) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin p)) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xStar : EuclideanSpace ℝ (Fin n)) (νStar : EuclideanSpace ℝ (Fin p))
    (ξStar : EuclideanSpace ℝ (Fin m)) [DecidablePred (· ∈ activeSet g xStar)]
    (kPeq kIeq kDeq kPin kIin : ℝ)
    (eAct : {j : Fin m // j ∈ activeSet g xStar} ≃ Fin kAct) :
    Matrix ((Fin n ⊕ Fin (p + kAct)) ⊕ Fin kInact)
      ((Fin n ⊕ Fin (p + kAct)) ⊕ Fin kInact) ℝ :=
  let 𝒜 := activeSet g xStar; let h := affineEqMap A b
  let JgAct : Matrix (Fin kAct) (Fin n) ℝ :=
    Matrix.of fun k i ↦ jacobianMatrix g xStar (eAct.symm k).1 i
  let JgA : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun j i ↦ if j ∈ 𝒜 then jacobianMatrix g xStar j i else 0
  let CAct : Matrix (Fin (p + kAct)) (Fin n) ℝ := Matrix.of fun q j ↦
    match finSumFinEquiv.symm q with
    | Sum.inl i => A i j
    | Sum.inr k => JgAct k j
  let θDiag : Fin (p + kAct) → ℝ := fun q ↦ match finSumFinEquiv.symm q with
    | Sum.inl _ => kIeq
    | Sum.inr _ => kIin * kPin
  let ΘAct := Matrix.diagonal θDiag
  let MStar := 1 + kDeq • (Aᵀ * A)
  let B₁ := lagrangianHessian f h g xStar νStar ξStar + kPeq • (Aᵀ * A) + kPin • (JgAᵀ * JgA)
  let SAct := saddleMatrix MStar B₁ CAct ΘAct
  Matrix.fromBlocks SAct 0 0 (-kIin • (1 : Matrix (Fin kInact) (Fin kInact) ℝ))

private lemma sppidField_conj_jac_at_kkt {n p m kAct kInact : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A : Matrix (Fin p) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin p)}
    {xStar : EuclideanSpace ℝ (Fin n)} {νStar : EuclideanSpace ℝ (Fin p)}
    {ξStar : EuclideanSpace ℝ (Fin m)} [DecidablePred (· ∈ activeSet g xStar)]
    (hg_cont : Continuous g) (hf₂ : ContDiffAt ℝ 2 f xStar)
    (hg₂ : ∀ j, ContDiffAt ℝ 2 (fun y ↦ g y j) xStar)
    (hkkt : IsKKT f (affineEqMap A b) g xStar νStar ξStar)
    (hsc : HasStrictComplementarity g xStar ξStar) (kPeq kIeq kDeq : ℝ)
    {kPin : ℝ} (hkPin : 0 < kPin) (kIin : ℝ)
    (eAct : {j : Fin m // j ∈ activeSet g xStar} ≃ Fin kAct)
    (eInact : {j : Fin m // j ∉ activeSet g xStar} ≃ Fin kInact)
    (eIneq : Fin m ≃ Fin kAct ⊕ Fin kInact)
    (heIneq_inl : ∀ a : Fin kAct, eIneq.symm (Sum.inl a) = (eAct.symm a).1)
    (heIneq_inr : ∀ b₀ : Fin kInact, eIneq.symm (Sum.inr b₀) = (eInact.symm b₀).1)
    (heIneq_mem : ∀ j (hj : j ∈ activeSet g xStar), eIneq j = Sum.inl (eAct ⟨j, hj⟩))
    (heIneq_nmem : ∀ j (hj : j ∉ activeSet g xStar), eIneq j = Sum.inr (eInact ⟨j, hj⟩)) :
    let h := affineEqMap A b; let zStar := sppidPack xStar νStar ξStar
    let idxSplit := sppidActiveSplitEquiv (n := n) (p := p) eIneq
    let SBlock := sppidActiveSBlock f A b g xStar νStar ξStar kPeq kIeq kDeq kPin kIin eAct
    let SStar := SBlock.reindex idxSplit.symm idxSplit.symm
    let e := sppidStateFinEquiv n p m; let idxE := equivSPPIDIdx n p m
    HasFDerivAt (sppidField f h g kPeq kIeq kDeq kPin kIin)
      SStar.toEuclideanLin.toContinuousLinearMap zStar ∧
      jacobianMatrix (fun w ↦ e (sppidField f h g kPeq kIeq kDeq kPin kIin (e.symm w))) (e zStar) =
        SStar.reindex idxE idxE := by
  intro h zStar idxSplit SBlock SStar e idxE
  let 𝒜 := activeSet g xStar
  let JgAct : Matrix (Fin kAct) (Fin n) ℝ :=
    Matrix.of fun k i ↦ jacobianMatrix g xStar (eAct.symm k).1 i
  let JgA : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun j i ↦ if j ∈ 𝒜 then jacobianMatrix g xStar j i else 0
  let CAct : Matrix (Fin (p + kAct)) (Fin n) ℝ := Matrix.of fun q j ↦
    match finSumFinEquiv.symm q with
    | Sum.inl i => A i j
    | Sum.inr k => JgAct k j
  let θDiag : Fin (p + kAct) → ℝ := fun q ↦ match finSumFinEquiv.symm q with
    | Sum.inl _ => kIeq
    | Sum.inr _ => kIin * kPin
  let ΘAct := Matrix.diagonal θDiag
  let MStar := 1 + kDeq • (Aᵀ * A)
  let B₁ := lagrangianHessian f h g xStar νStar ξStar + kPeq • (Aᵀ * A) + kPin • (JgAᵀ * JgA)
  let SAct := saddleMatrix MStar B₁ CAct ΘAct
  obtain ⟨V, hV_open, hzStar_V, _, hF_eq_Floc⟩ :=
    sppidField_eq_smoothLocal_near hg_cont hf₂ hg₂ hkkt hsc kPeq kIeq kDeq hkPin kIin
  have hFloc_fd := hasFDerivAt_sppidSmoothLocalField hf₂ hg₂ hkkt kPeq kIeq kDeq kPin kIin
  have hF_fd : HasFDerivAt (sppidField f h g kPeq kIeq kDeq kPin kIin)
      SStar.toEuclideanLin.toContinuousLinearMap zStar := by
    refine (hFloc_fd.congr_of_eventuallyEq (Eventually.mono (hV_open.mem_nhds hzStar_V)
      fun z hz ↦ hF_eq_Floc z hz)).congr_fderiv (ContinuousLinearMap.ext fun dz ↦ ?_)
    have hSStar_eq : ∀ q : Fin n ⊕ (Fin p ⊕ Fin m),
        SStar.toEuclideanLin dz q = SBlock.toEuclideanLin (WithLp.toLp 2 (dz.ofLp ∘ idxSplit.symm))
          (idxSplit q) := fun q ↦ by
      simp only [SStar, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, PiLp.toLp_apply,
        Function.comp_apply]
      rw [← Equiv.sum_comp idxSplit.symm]
      simp only [Equiv.apply_symm_apply]
    ext q; rcases q with i | (i | j)
    · have hid : idxSplit (Sum.inl i) = Sum.inl (Sum.inl i) := rfl
      have hSBlock1 : (SBlock.toEuclideanLin (WithLp.toLp 2 (dz.ofLp ∘ idxSplit.symm)))
            (idxSplit (Sum.inl i)) =
          -(MStar⁻¹.toEuclideanLin (B₁.toEuclideanLin (sppidPrimal dz) +
            Aᵀ.toEuclideanLin (sppidNu dz) + JgAᵀ.toEuclideanLin (sppidXi dz))) i := by
        rw [hid]
        simp only [SBlock, sppidActiveSBlock, saddleMatrix_def, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, Matrix.neg_apply, Matrix.mul_apply,
          PiLp.toLp_apply, Function.comp_apply, PiLp.add_apply]
        have hact_sum : ∑ a₁ : Fin (p + kAct), (-∑ r, MStar⁻¹ i r * CActᵀ r a₁) *
              dz (idxSplit.symm (Sum.inl (Sum.inr a₁))) =
            ∑ r, (-MStar⁻¹ i r) * ((Aᵀ *ᵥ (sppidNu dz).ofLp) r +
              (JgAᵀ *ᵥ (sppidXi dz).ofLp) r) := by
          rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
          simp only [finSumFinEquiv.symm_apply_apply, CAct, Matrix.transpose_apply,
            Matrix.of_apply, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul,
            mul_add, Finset.sum_add_distrib]
          congr 1
          · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [mul_assoc]; rw [← Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun i₁ _ ↦ by
              rw [show idxSplit.symm (Sum.inl (Sum.inr (finSumFinEquiv (Sum.inl i₁)))) =
                Sum.inr (Sum.inl i₁) from sppidActiveSplitEquiv_symm_inl_inr_inl eIneq i₁]; rfl
          · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [mul_assoc]; rw [← Finset.mul_sum]; congr 1
            have hsub_zero : ∑ j₀ : {j₀ // j₀ ∉ 𝒜}, JgAᵀ r j₀.1 * dz (Sum.inr (Sum.inr j₀.1)) =
                0 := Finset.sum_eq_zero fun j₀ _ ↦ by
              dsimp only [JgA]
              simp only [Matrix.transpose_apply, Matrix.of_apply, j₀.2, ↓reduceIte, zero_mul]
            rw [show (JgAᵀ *ᵥ (sppidXi dz).ofLp) r =
                ∑ j₀, JgAᵀ r j₀ * dz (Sum.inr (Sum.inr j₀)) from rfl]
            rw [← Fintype.sum_subtype_add_sum_subtype (p := (· ∈ 𝒜))
                (fun j₀ ↦ JgAᵀ r j₀ * dz (Sum.inr (Sum.inr j₀))), hsub_zero, add_zero]
            exact Fintype.sum_equiv eAct.symm _ _ fun a ↦ by
              rw [show idxSplit.symm (Sum.inl (Sum.inr (finSumFinEquiv (Sum.inr a)))) =
                Sum.inr (Sum.inr (eAct.symm a).1) by
                rw [sppidActiveSplitEquiv_symm_inl_inr_inr, heIneq_inl]]
              dsimp only [JgAct, JgA]
              simp only [𝒜, Matrix.transpose_apply, Matrix.of_apply, (eAct.symm a).2, ↓reduceIte]
        have hprim_sum : ∑ a₁ : Fin n, (-∑ r, MStar⁻¹ i r * B₁ r a₁) *
              dz (idxSplit.symm (Sum.inl (Sum.inl a₁))) =
            ∑ r, (-MStar⁻¹ i r) * (B₁ *ᵥ (sppidPrimal dz).ofLp) r := by
          simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
          congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [mul_assoc]; rw [← Finset.mul_sum]; congr 1
        rw [hprim_sum, hact_sum, ← Finset.sum_add_distrib]
        simp only [neg_mul, ← Finset.sum_neg_distrib, Matrix.mulVec, dotProduct]
        congr 1; funext r; ring
      dsimp only [sppidSmoothLocalJacobianCLM]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        LinearMap.coe_toContinuousLinearMap', sppidTuplePackCLM, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, sppidPack_apply_inl, neg_apply,
        Matrix.toEuclideanCLM_apply]
      rw [hSStar_eq, hSBlock1]; rfl
    · have hid : idxSplit (Sum.inr (Sum.inl i)) =
          Sum.inl (Sum.inr (finSumFinEquiv (Sum.inl i))) := rfl
      have hSBlock2 : (SBlock.toEuclideanLin (WithLp.toLp 2 (dz.ofLp ∘ idxSplit.symm)))
            (idxSplit (Sum.inr (Sum.inl i))) = kIeq * (A.toEuclideanLin (sppidPrimal dz)) i := by
        rw [hid]
        simp only [SBlock, sppidActiveSBlock, saddleMatrix_def, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
          Matrix.mul_apply, Matrix.diagonal_apply, finSumFinEquiv.symm_apply_apply,
          ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.of_apply,
          PiLp.toLp_apply, Function.comp_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ ↦ by
          rw [sppidActiveSplitEquiv_symm_inl_inl, mul_assoc]; rfl
      dsimp only [sppidSmoothLocalJacobianCLM]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        LinearMap.coe_toContinuousLinearMap', sppidTuplePackCLM, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, sppidPack_apply_inr_inl, smul_apply, PiLp.smul_apply,
        smul_eq_mul]
      rw [hSStar_eq, hSBlock2]
    · dsimp only [sppidSmoothLocalJacobianCLM]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        LinearMap.coe_toContinuousLinearMap', sppidTuplePackCLM, ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk, AddHom.coe_mk, sppidPack_apply_inr_inr, smul_apply, sub_apply,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, activeProjCLM, add_apply, PiLp.add_apply]
      rw [hSStar_eq]
      by_cases hj : j ∈ 𝒜
      · have hid : idxSplit (Sum.inr (Sum.inr j)) =
            Sum.inl (Sum.inr (finSumFinEquiv (Sum.inr (eAct ⟨j, hj⟩)))) := by
          dsimp only [idxSplit, sppidActiveSplitEquiv, Equiv.coe_fn_mk]; rw [heIneq_mem j hj]
        have hj' : j ∈ activeSet g xStar := hj
        rw [hid]
        simp only [hj', ↓reduceIte]
        simp only [SBlock, sppidActiveSBlock, saddleMatrix_def, Matrix.toEuclideanLin,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
          Matrix.mul_apply, Matrix.diagonal_apply, finSumFinEquiv.symm_apply_apply,
          ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.of_apply,
          PiLp.toLp_apply, Function.comp_apply]
        simp only [hj', ↓reduceIte, add_sub_cancel_left, eAct.symm_apply_apply, mul_assoc]
        simp only [← Finset.mul_sum]; rfl
      · have hid : idxSplit (Sum.inr (Sum.inr j)) = Sum.inr (eInact ⟨j, hj⟩) := by
          dsimp only [idxSplit, sppidActiveSplitEquiv, Equiv.coe_fn_mk]; rw [heIneq_nmem j hj]
        have hj' : j ∉ activeSet g xStar := hj
        rw [hid]
        simp only [hj', ↓reduceIte]
        simp only [SBlock, sppidActiveSBlock, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
          Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
          PiLp.toLp_apply, Function.comp_apply]
        have hidx_eq : idxSplit.symm (Sum.inr (eInact ⟨j, hj⟩)) = Sum.inr (Sum.inr j) := by
          dsimp only [idxSplit]
          simp only [sppidActiveSplitEquiv_symm_inr, heIneq_inr, Equiv.symm_apply_apply]
        rw [hidx_eq]
        change kIin * (0 - dz (Sum.inr (Sum.inr j))) = -kIin * dz (Sum.inr (Sum.inr j))
        ring
  refine ⟨hF_fd, ?_⟩
  have hz : HasFDerivAt (sppidField f h g kPeq kIeq kDeq kPin kIin)
      SStar.toEuclideanLin.toContinuousLinearMap (e.symm (e zStar)) := by
    rwa [e.symm_apply_apply]
  have hcomp : HasFDerivAt (fun w ↦ e (sppidField f h g kPeq kIeq kDeq kPin kIin (e.symm w)))
      (e.toContinuousLinearMap.comp
        (SStar.toEuclideanLin.toContinuousLinearMap.comp e.symm.toContinuousLinearMap))
      (e zStar) :=
    e.hasFDerivAt.comp (e zStar) (hz.comp (e zStar) e.symm.hasFDerivAt)
  refine Matrix.toEuclideanLin.injective (LinearMap.ext fun v ↦ ?_)
  rw [jacobianMatrix_toEuclideanLin_apply hcomp.differentiableAt, hcomp.fderiv]
  change e (SStar.toEuclideanLin (e.symm v)) = (SStar.reindex idxE idxE).toEuclideanLin v
  ext k; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.reindex_apply, Matrix.submatrix_apply, sppidStateFinEquiv_apply,
    sppidStateFinEquiv_symm_apply, e]
  exact Fintype.sum_equiv idxE _ _ fun j ↦ by simp [idxE]

private lemma local_strong_contraction_ball {n p m : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A : Matrix (Fin p) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin p)}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_diff : ∀ y, DifferentiableAt ℝ f y)
    (hg_conv : ∀ j, ConvexOn ℝ Set.univ (fun y ↦ g y j)) (hg_cont : Continuous g)
    (hg_diff : ∀ j y, DifferentiableAt ℝ (fun w ↦ g w j) y)
    {xStar : EuclideanSpace ℝ (Fin n)} {νStar : EuclideanSpace ℝ (Fin p)}
    {ξStar : EuclideanSpace ℝ (Fin m)}
    (hf₂ : ContDiffAt ℝ 2 f xStar) (hg₂ : ∀ j, ContDiffAt ℝ 2 (fun y ↦ g y j) xStar)
    (hkkt : IsKKT f (affineEqMap A b) g xStar νStar ξStar)
    (hsc : HasStrictComplementarity g xStar ξStar)
    (hlicq : HasLICQ (affineEqMap A b) g xStar)
    (hsosc : HasSOSC f (affineEqMap A b) g xStar νStar ξStar)
    {kPeq kIeq kDeq kPin kIin : ℝ}
    (hkPeq : 0 < kPeq) (hkIeq : 0 < kIeq) (hkDeq : 0 ≤ kDeq) (hkPin : 0 < kPin) (hkIin : 0 < kIin) :
    let zStar := sppidPack xStar νStar ξStar
    let e := sppidStateFinEquiv n p m
    let idxE := equivSPPIDIdx n p m
    ∃ (PStar : Matrix (Fin n ⊕ (Fin p ⊕ Fin m)) (Fin n ⊕ (Fin p ⊕ Fin m)) ℝ) (c r₀ δ : ℝ),
      PStar.PosDef ∧ 0 < c ∧ 0 < r₀ ∧ 0 < δ ∧
      IsStronglyInfContractingOn (PStar.reindex idxE idxE) (c / 2) (Metric.ball (e zStar) r₀)
        (fun _ w ↦ e (sppidField f (affineEqMap A b) g kPeq kIeq kDeq kPin kIin (e.symm w))) ∧
      (∀ z : ℝ → SPPIDState n p m, ∀ t₀ ≥ 0,
        (∀ t ≥ 0, HasDerivWithinAt z
          (sppidField f (affineEqMap A b) g kPeq kIeq kDeq kPin kIin (z t)) (Set.Ici 0) t) →
        ‖z t₀ - zStar‖ < δ → ∀ t ≥ t₀, z t ∈ Metric.ball zStar r₀ ∧
          PStar.weightedNorm (z t - zStar) ≤
            Real.exp (-(c / 2) * (t - t₀)) * PStar.weightedNorm (z t₀ - zStar)) := by
  classical
  have : NeZero (n + (p + m)) := ⟨by have := NeZero.ne n; omega⟩
  let 𝒜 := activeSet g xStar; let h := affineEqMap A b; let zStar := sppidPack xStar νStar ξStar
  let kAct := Fintype.card {j : Fin m // j ∈ 𝒜}; let kInact := Fintype.card {j : Fin m // j ∉ 𝒜}
  let eAct : {j : Fin m // j ∈ 𝒜} ≃ Fin kAct := Fintype.equivFin _
  let eInact : {j : Fin m // j ∉ 𝒜} ≃ Fin kInact := Fintype.equivFin _
  let eIneq : Fin m ≃ Fin kAct ⊕ Fin kInact :=
    { toFun := fun j ↦ if hj : j ∈ 𝒜 then Sum.inl (eAct ⟨j, hj⟩) else Sum.inr (eInact ⟨j, hj⟩)
      invFun := Sum.elim (fun a ↦ (eAct.symm a).1) (fun b₀ ↦ (eInact.symm b₀).1)
      left_inv := fun j ↦ by by_cases hj : j ∈ 𝒜 <;> simp [hj]
      right_inv := by rintro (a | b₀) <;> [simp [(eAct.symm a).2]; simp [(eInact.symm b₀).2]] }
  let idxSplit := sppidActiveSplitEquiv (n := n) (p := p) eIneq
  let JgAct : Matrix (Fin kAct) (Fin n) ℝ :=
    Matrix.of fun k i ↦ jacobianMatrix g xStar (eAct.symm k).1 i
  let JgA : Matrix (Fin m) (Fin n) ℝ :=
    Matrix.of fun j i ↦ if j ∈ 𝒜 then jacobianMatrix g xStar j i else 0
  let CAct : Matrix (Fin (p + kAct)) (Fin n) ℝ := Matrix.of fun q j ↦
    match finSumFinEquiv.symm q with
    | Sum.inl i => A i j
    | Sum.inr k => JgAct k j
  let θDiag : Fin (p + kAct) → ℝ := fun q ↦ match finSumFinEquiv.symm q with
    | Sum.inl _ => kIeq
    | Sum.inr _ => kIin * kPin
  let ΘAct := Matrix.diagonal θDiag
  let MStar := 1 + kDeq • (Aᵀ * A)
  let B₁ := lagrangianHessian f h g xStar νStar ξStar + kPeq • (Aᵀ * A) + kPin • (JgAᵀ * JgA)
  let SAct := saddleMatrix MStar B₁ CAct ΘAct
  let SBlock :=
    sppidActiveSBlock (kInact := kInact) f A b g xStar νStar ξStar kPeq kIeq kDeq kPin kIin eAct
  have hB₁_pd : B₁.PosDef := posDef_augmentedHessian_local hf_conv hf_diff hg_conv hg_diff
    hf₂ hg₂ hkkt hsc hsosc hkPeq hkPin
  obtain ⟨PAct, cAct, hPAct_pd, hcAct_pos, hSAct_lmi⟩ := exists_active_saddle_lmi b eAct hlicq
    hB₁_pd hkIeq hkDeq hkPin hkIin
  let cLoc := min cAct kIin
  have hcLoc_pos : 0 < cLoc := lt_min hcAct_pos hkIin
  let PBlock : Matrix ((Fin n ⊕ Fin (p + kAct)) ⊕ Fin kInact)
      ((Fin n ⊕ Fin (p + kAct)) ⊕ Fin kInact) ℝ := Matrix.fromBlocks PAct 0 0 1
  have hPBlock_pd : PBlock.PosDef := posDef_fromBlocks_diag hPAct_pd Matrix.PosDef.one
  have hSBlock_lmi : SBlockᵀ * PBlock + PBlock * SBlock ≤ (2 * (-cLoc)) • PBlock := by
    have h1 : SActᵀ * PAct + PAct * SAct ≤ (2 * (-cLoc)) • PAct := hSAct_lmi.trans <| by
      rw [Matrix.le_iff, show (2 * (-cLoc)) • PAct - -(2 * cAct) • PAct =
          (2 * (cAct - cLoc)) • PAct by ext i j; simp [smul_eq_mul]; ring]
      exact hPAct_pd.posSemidef.smul (by linarith [min_le_left cAct kIin])
    have h2 : (-kIin • (1 : Matrix (Fin kInact) (Fin kInact) ℝ))ᵀ * 1 +
        1 * (-kIin • (1 : Matrix (Fin kInact) (Fin kInact) ℝ)) ≤ (2 * (-cLoc)) • 1 := by
      rw [Matrix.le_iff, show (2 * (-cLoc)) • (1 : Matrix (Fin kInact) (Fin kInact) ℝ) -
          ((-kIin • 1)ᵀ * 1 + 1 * (-kIin • 1)) = (2 * (kIin - cLoc)) • 1 by
        ext i j; by_cases hij : i = j <;> simp [hij]; ring]
      exact Matrix.PosSemidef.one.smul (by linarith [min_le_right cAct kIin])
    exact lmi_fromBlocks_diag h1 h2
  let PStar : Matrix (Fin n ⊕ (Fin p ⊕ Fin m)) (Fin n ⊕ (Fin p ⊕ Fin m)) ℝ :=
    PBlock.reindex idxSplit.symm idxSplit.symm
  let SStar : Matrix (Fin n ⊕ (Fin p ⊕ Fin m)) (Fin n ⊕ (Fin p ⊕ Fin m)) ℝ :=
    SBlock.reindex idxSplit.symm idxSplit.symm
  have hPStar_pd : PStar.PosDef := hPBlock_pd.submatrix idxSplit.injective
  have hSStar_lmi : SStarᵀ * PStar + PStar * SStar ≤ (2 * (-cLoc)) • PStar :=
    lmi_reindex hSBlock_lmi idxSplit
  let e := sppidStateFinEquiv n p m; let idxE := equivSPPIDIdx n p m
  let P' := PStar.reindex idxE idxE; let S' := SStar.reindex idxE idxE
  have hP' : P'.PosDef := hPStar_pd.submatrix idxE.symm.injective
  have hS'_lmi : S'ᵀ * P' + P' * S' ≤ (2 * (-cLoc)) • P' := by
    simpa only [Equiv.symm_symm] using lmi_reindex hSStar_lmi idxE.symm
  have hlog_S' : weightedLogNorm P' S' ≤ -cLoc :=
    (weightedLogNorm_le_iff_lmi hP' S' (-cLoc)).mpr hS'_lmi
  obtain ⟨V, hV_open, hzStar_V, hFloc_cd, hF_eq_Floc⟩ :=
    sppidField_eq_smoothLocal_near hg_cont hf₂ hg₂ hkkt hsc kPeq kIeq kDeq hkPin kIin
  let F := sppidField f h g kPeq kIeq kDeq kPin kIin
  let Floc := sppidSmoothLocalField f A b g 𝒜 kPeq kIeq kDeq kPin kIin
  let F' := fun w ↦ e (F (e.symm w))
  have ⟨_, hF'_jac⟩ := sppidField_conj_jac_at_kkt hg_cont hf₂ hg₂ hkkt hsc kPeq kIeq kDeq
    hkPin kIin eAct eInact eIneq
    (fun a ↦ by dsimp only [eIneq, Equiv.coe_fn_symm_mk]; rfl)
    (fun b₀ ↦ by dsimp only [eIneq, Equiv.coe_fn_symm_mk]; rfl)
    (fun j hj ↦ by dsimp only [eIneq, Equiv.coe_fn_mk]; simp only [𝒜, hj, ↓reduceDIte])
    (fun j hj ↦ by dsimp only [eIneq, Equiv.coe_fn_mk]; simp only [𝒜, hj, ↓reduceDIte])
  let V' := e.symm ⁻¹' V; have hV'_open : IsOpen V' := hV_open.preimage e.symm.continuous
  have hF'_cdV : ContDiffOn ℝ 1 F' V' := by
    have hFloc'_cd : ContDiffOn ℝ 1 (fun w ↦ e (Floc (e.symm w))) V' :=
      e.contDiff.comp_contDiffOn (hFloc_cd.comp e.symm.contDiff.contDiffOn fun _ hw ↦ hw)
    exact hFloc'_cd.congr fun w hw ↦ congrArg e (hF_eq_Floc (e.symm w) hw)
  have hV'_nhds : V' ∈ 𝓝 (e zStar) := hV'_open.mem_nhds (by simpa [V'] using hzStar_V)
  have hcont_mu : ContinuousOn (fun w ↦ weightedLogNorm P' (jacobianMatrix F' w)) V' :=
    (continuous_weightedLogNorm hP').comp_continuousOn
      (continuousOn_jacobianMatrix_of_contDiffOn hV'_open hF'_cdV)
  have hmu_lt : weightedLogNorm P' (jacobianMatrix F' (e zStar)) < -(cLoc / 2) := by
    rw [hF'_jac]; linarith
  obtain ⟨r₀, hr₀_pos, hball⟩ := Metric.mem_nhds_iff.mp (Filter.Eventually.and hV'_nhds
    ((hcont_mu.continuousAt hV'_nhds).eventually (gt_mem_nhds hmu_lt)))
  have hcontr : IsStronglyInfContractingOn P' (cLoc / 2) (Metric.ball (e zStar) r₀)
      (fun _ ↦ F') := by
    rw [isStronglyInfContractingOn_iff]
    exact ⟨hP', half_pos hcLoc_pos, Metric.isOpen_ball, convex_ball (e zStar) r₀,
      fun _ _ ↦ hF'_cdV.mono fun w hw ↦ (hball hw).1,
      fun _ _ w hw ↦ by simpa only [neg_div] using (hball hw).2.le⟩
  obtain ⟨hmP, hMP, _, _⟩ := posDef_eigenvalue_loewner_bounds hP'
  let δ := Real.sqrt (hP'.isHermitian.minEigenvalue / hP'.isHermitian.maxEigenvalue) * (r₀ / 2)
  have hδ_pos : 0 < δ := mul_pos (Real.sqrt_pos.mpr (div_pos hmP hMP)) (half_pos hr₀_pos)
  have hF0 : F zStar = 0 := (sppidPack_eq_zero_iff_isKKT f h g hkIeq hkDeq hkPin hkIin
    xStar νStar ξStar).mpr hkkt
  have hF'0 : F' (e zStar) = 0 := by simp [F', hF0]
  refine ⟨PStar, cLoc, r₀, δ, hPStar_pd, hcLoc_pos, hr₀_pos, hδ_pos, hcontr,
    fun z t₀ ht₀ hz hz0 t ht ↦ ?_⟩
  let wStar := e zStar
  let w : ℝ → EuclideanSpace ℝ (Fin (n + (p + m))) := fun s ↦ e (z s)
  have hw_der : ∀ s ≥ 0, HasDerivWithinAt w (F' (w s)) (Set.Ici 0) s := fun s hs ↦
    (e.hasFDerivAt.comp_hasDerivWithinAt s (hz s hs)).congr_deriv (by simp [F', F, w, h])
  let wShift : ℝ → EuclideanSpace ℝ (Fin (n + (p + m))) := fun u ↦ w (t₀ + u)
  have hwShift_der : ∀ u ≥ 0, HasDerivWithinAt wShift (F' (wShift u)) (Set.Ici 0) u :=
    fun u hu ↦ by
      have hid : HasDerivWithinAt (fun s ↦ t₀ + s) 1 (Set.Ici 0) u := by
        simpa using (hasDerivWithinAt_id u (Set.Ici 0)).const_add t₀
      have hcomp := (hw_der (t₀ + u) (add_nonneg ht₀ hu)).scomp u hid
        (fun _ hs ↦ Set.mem_Ici.mpr (add_nonneg ht₀ (Set.mem_Ici.mp hs)))
      simpa only [Function.comp_def, one_smul] using hcomp
  let R_rad := Real.sqrt hP'.isHermitian.minEigenvalue * (r₀ / 2)
  have hw0_sq : Matrix.weightedNorm P' (wShift 0 - wStar) ^ 2 < R_rad ^ 2 := by
    have hn0 : ‖wShift 0 - wStar‖ < δ := by
      simpa only [wShift, add_zero, w, wStar, zStar, ← map_sub, e.norm_map] using hz0
    have hhi : Matrix.weightedNorm P' (wShift 0 - wStar) ^ 2 ≤
        hP'.isHermitian.maxEigenvalue * ‖wShift 0 - wStar‖ ^ 2 := by
      rw [Matrix.weightedNorm_sq_of_posSemidef hP'.posSemidef]
      simpa only [RCLike.re_to_real] using hP'.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq _
    calc Matrix.weightedNorm P' (wShift 0 - wStar) ^ 2
        ≤ hP'.isHermitian.maxEigenvalue * ‖wShift 0 - wStar‖ ^ 2 := hhi
      _ < hP'.isHermitian.maxEigenvalue * δ ^ 2 :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hn0 (norm_nonneg _) (by norm_num)) hMP
      _ = R_rad ^ 2 := by
          dsimp only [δ, R_rad]; rw [mul_pow, mul_pow,
            Real.sq_sqrt (div_nonneg hmP.le hMP.le), Real.sq_sqrt hmP.le]; field_simp [hMP.ne']
  let φ : ℝ → ℝ := fun s ↦ Matrix.weightedNorm P' (wShift s - wStar) ^ 2
  have hφ_cont : ContinuousOn φ (Set.Ici 0) := by
    rw [show φ = fun s ↦ ⟪wShift s - wStar, (Matrix.toEuclideanCLM (𝕜 := ℝ) P')
        (wShift s - wStar)⟫ from
      funext fun s ↦ by dsimp [φ]; rw [Matrix.weightedNorm_sq_of_posSemidef hP'.posSemidef,
        Matrix.toEuclideanCLM_apply]]
    exact fun s hs ↦ (Continuous.inner continuous_id (Matrix.toEuclideanCLM (𝕜 := ℝ)
      P').continuous).continuousAt.comp_continuousWithinAt
      ((hwShift_der s hs).sub_const wStar).continuousWithinAt
  have hball_of_φ : ∀ s, φ s ≤ R_rad ^ 2 → wShift s ∈ Metric.ball wStar r₀ := fun s hle ↦ by
    have hlo : hP'.isHermitian.minEigenvalue * ‖wShift s - wStar‖ ^ 2 ≤ φ s := by
      dsimp only [φ]; rw [Matrix.weightedNorm_sq_of_posSemidef hP'.posSemidef]
      simpa only [RCLike.re_to_real] using hP'.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner _
    have hn : ‖wShift s - wStar‖ ≤ r₀ / 2 := (sq_le_sq₀ (norm_nonneg _) (half_pos hr₀_pos).le).mp
      (le_of_mul_le_mul_left (hlo.trans (hle.trans_eq (by dsimp only [R_rad]; rw [mul_pow,
        Real.sq_sqrt hmP.le]))) hmP)
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hw_in_ball : ∀ u ≥ 0, wShift u ∈ Metric.ball wStar r₀ := fun u hu ↦ hball_of_φ u
    ((ODE.antitoneOn_of_hasDerivWithinAt_nonpos_below_barrier hφ_cont (fun s hs ↦ by
      have hd := hasDerivWithinAt_weightedNorm_sq hP'.posSemidef
        (((hwShift_der s hs).sub_const wStar).mono (Set.Ici_subset_Ici.mpr hs))
      simpa only [hF'0, sub_zero] using hd) hw0_sq fun s _ hle ↦ by
      have hin := inner_sub_le_of_logNorm_ball hP' (cLoc / 2)
        (hF'_cdV.mono fun u hu ↦ (hball hu).1)
        (fun u hu ↦ by simpa only [neg_div] using (hball hu).2.le)
        (Metric.mem_ball_self hr₀_pos) (hball_of_φ s hle)
      rw [hF'0, sub_zero] at hin
      linarith [mul_nonneg (half_pos hcLoc_pos).le
        (sq_nonneg (Matrix.weightedNorm P' (wShift s - wStar)))]).1 u hu).le
  have hexp := weightedNorm_sub_le_exp_of_contracting hcontr hw_in_ball (fun _ _ ↦
    Metric.mem_ball_self hr₀_pos) hwShift_der (fun s _ ↦ by
      rw [hF'0]; exact hasDerivWithinAt_const s _ _) (t - t₀) (sub_nonneg.mpr ht)
  have hwn_eq : ∀ z₁ z₂ : SPPIDState n p m,
      P'.weightedNorm (e z₁ - e z₂) = PStar.weightedNorm (z₁ - z₂) := fun z₁ z₂ ↦ by
    refine (sq_eq_sq₀ (Matrix.weightedNorm_nonneg _ _) (Matrix.weightedNorm_nonneg _ _)).mp ?_
    rw [Matrix.weightedNorm_sq_of_posSemidef hP'.posSemidef,
      Matrix.weightedNorm_sq_of_posSemidef hPStar_pd.posSemidef, ← map_sub]
    have hre : P'.toEuclideanLin (e (z₁ - z₂)) = e (PStar.toEuclideanLin (z₁ - z₂)) := by
      ext k; simp only [P', Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.reindex_apply, Matrix.submatrix_apply, sppidStateFinEquiv_apply, e]
      symm; exact Fintype.sum_equiv idxE _ _ fun j ↦ by simp [idxE]
    rw [hre, e.inner_map_map]
  have hzt : wShift (t - t₀) = e (z t) := by simp [wShift, w, add_sub_cancel]
  have hz0' : wShift 0 = e (z t₀) := by simp [wShift, w]
  rw [hzt, hz0', hwn_eq, hwn_eq] at hexp
  have hball_z := hw_in_ball (t - t₀) (sub_nonneg.mpr ht)
  dsimp only [wStar] at hball_z
  rw [hzt, Metric.mem_ball, dist_eq_norm, ← map_sub, e.norm_map, ← dist_eq_norm,
    ← Metric.mem_ball] at hball_z
  exact ⟨hball_z, hexp⟩

/-- **Linear-exponential convergence of SPPID** (`\label{thm:lin_exp_eq_ineq}`, repaired):
under `Assumption1`, `ContDiffAt ℝ 2` at `x⋆`, strict complementarity, LICQ, and SOSC at a KKT
point `z⋆ = (x⋆, ν⋆, ξ⋆)`, and for any gains `k_p^eq, k_i^eq, k_p^in, k_i^in > 0`, `k_d^eq ≥ 0`:
1. `z⋆` is the unique KKT point (`kktStateSet = {z⋆}`).
2. SPPID is globally weakly contracting (non-expansive) in `P_glob`.
3. There exists a local contraction metric `P_loc ≻ 0` and rate `c_loc > 0` such that SPPID is
   strongly infinitesimally contracting on a ball around `z⋆` in `P_loc`.
4. Every trajectory `z` on `[0, ∞)` is non-expansive in `P_glob`, converges asymptotically to
   `z⋆`, enters the `δ`-ball around `z⋆` in finite time `T₀ ≥ 0`, and decays exponentially in
   `P_loc` with rate `c_loc / 2` for all `t ≥ T₀`. -/
theorem lin_exp_eq_ineq {n p m : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A : Matrix (Fin p) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin p)}
    (hass : Assumption1 f g A b) {xStar : EuclideanSpace ℝ (Fin n)}
    {νStar : EuclideanSpace ℝ (Fin p)} {ξStar : EuclideanSpace ℝ (Fin m)}
    (hf₂ : ContDiffAt ℝ 2 f xStar) (hg₂ : ∀ j, ContDiffAt ℝ 2 (fun y ↦ g y j) xStar)
    (hkkt : IsKKT f (affineEqMap A b) g xStar νStar ξStar)
    (hsc : HasStrictComplementarity g xStar ξStar)
    (hlicq : HasLICQ (affineEqMap A b) g xStar)
    (hsosc : HasSOSC f (affineEqMap A b) g xStar νStar ξStar)
    {kPeq kIeq kDeq kPin kIin : ℝ}
    (hkPeq : 0 < kPeq) (hkIeq : 0 < kIeq) (hkDeq : 0 ≤ kDeq) (hkPin : 0 < kPin) (hkIin : 0 < kIin) :
    let zStar := sppidPack xStar νStar ξStar
    let F := sppidField f (affineEqMap A b) g kPeq kIeq kDeq kPin kIin
    let PGlob := sppidGlobalMetricMatrix (m := m) A kDeq kIeq kPin kIin
    let e := sppidStateFinEquiv n p m
    let idxE := equivSPPIDIdx n p m
    (∀ z, z ∈ kktStateSet f (affineEqMap A b) g ↔ z = zStar) ∧
    PGlob.PosDef ∧
    (∀ z₁ z₂ : SPPIDState n p m, ⟪z₁ - z₂, PGlob.toEuclideanLin (F z₁ - F z₂)⟫ ≤ 0) ∧
    ∃ (PLoc : Matrix (Fin n ⊕ (Fin p ⊕ Fin m)) (Fin n ⊕ (Fin p ⊕ Fin m)) ℝ) (c r₀ δ : ℝ),
      PLoc.PosDef ∧ 0 < c ∧ 0 < r₀ ∧ 0 < δ ∧
      IsStronglyInfContractingOn (PLoc.reindex idxE idxE) (c / 2) (Metric.ball (e zStar) r₀)
        (fun _ w ↦ e (F (e.symm w))) ∧
      ∀ z : ℝ → SPPIDState n p m, (∀ t ≥ 0, HasDerivWithinAt z (F (z t)) (Set.Ici 0) t) →
        AntitoneOn (fun t ↦ PGlob.weightedNorm (z t - zStar)) (Set.Ici 0) ∧
        Tendsto z atTop (𝓝 zStar) ∧
        (∀ t₀ ≥ 0, ‖z t₀ - zStar‖ < δ → ∀ t ≥ t₀, z t ∈ Metric.ball zStar r₀ ∧
          PLoc.weightedNorm (z t - zStar) ≤
            Real.exp (-(c / 2) * (t - t₀)) * PLoc.weightedNorm (z t₀ - zStar)) ∧
        (∃ T₀ ≥ 0, ∀ t ≥ T₀, z t ∈ Metric.ball zStar r₀ ∧
          PLoc.weightedNorm (z t - zStar) ≤
            Real.exp (-(c / 2) * (t - T₀)) * PLoc.weightedNorm (z T₀ - zStar)) := by
  intro zStar F PGlob e idxE
  have hass' := assumption1_iff.mp hass
  have hf_diff : ∀ y, DifferentiableAt ℝ f y := fun y ↦ hass'.2.1.differentiable one_ne_zero y
  have hg_cont : Continuous g := hass'.2.2.2.1.continuous
  have hg_diff : ∀ j y, DifferentiableAt ℝ (fun w ↦ g w j) y := fun j y ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiable.comp
      (hass'.2.2.2.1.differentiable one_ne_zero)) y
  have huniq := unique_kkt_of_convex_sosc_licq hass'.1 hf_diff hass'.2.2.1 hg_diff
    hf₂ hg₂ hkkt hlicq hsosc
  have hPGlob := sppidGlobalMetricMatrix_posDef (m := m) A hkDeq hkIeq hkPin hkIin
  obtain ⟨PLoc, c, r₀, δ, hPLoc, hc_pos, hr₀, hδ, hcontr, hloc_exp⟩ :=
    local_strong_contraction_ball hass'.1 hf_diff hass'.2.2.1 hg_cont hg_diff hf₂ hg₂
      hkkt hsc hlicq hsosc hkPeq hkIeq hkDeq hkPin hkIin
  refine ⟨huniq, hPGlob, fun z₁ z₂ ↦
    sppidField_global_inner_le hass hkPeq.le hkIeq hkDeq hkPin hkIin z₁ z₂,
    PLoc, c, r₀, δ, hPLoc, hc_pos, hr₀, hδ, hcontr, fun z hz ↦ ?_⟩
  have hanti := sppid_global_weak_contraction hass hkPeq.le hkIeq hkDeq hkPin hkIin hz
    (z₂ := fun _ ↦ zStar) (fun s _ ↦ by
      have hFz : F zStar = 0 := (sppidPack_eq_zero_iff_isKKT f (affineEqMap A b) g
        hkIeq hkDeq hkPin hkIin xStar νStar ξStar).mpr hkkt
      change HasDerivWithinAt (fun _ : ℝ ↦ zStar) (F zStar) (Set.Ici 0) s
      rw [hFz]; exact hasDerivWithinAt_const s (Set.Ici 0) zStar)
  have hlim : Tendsto z atTop (𝓝 zStar) := by
    obtain ⟨_, zLim, hzLim, hzt⟩ := gas_eq_ineq_item1 hass hkPeq hkIeq hkDeq hkPin hkIin
      ⟨zStar, (sppidPack_mem_kktStateSet_iff xStar νStar ξStar).mpr hkkt⟩ hz
    rwa [(huniq zLim).mp hzLim] at hzt
  have hT₀ : ∃ T₀ ≥ 0, ∀ t ≥ T₀, z t ∈ Metric.ball zStar r₀ ∧
      PLoc.weightedNorm (z t - zStar) ≤
        Real.exp (-(c / 2) * (t - T₀)) * PLoc.weightedNorm (z T₀ - zStar) := by
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds zStar hδ))
    let T₀ := max T₁ 0
    have hT₀_ge : 0 ≤ T₀ := le_max_right _ _
    have hzT₀ : ‖z T₀ - zStar‖ < δ := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hT₁ T₀ (le_max_left _ _)
    exact ⟨T₀, hT₀_ge, hloc_exp z T₀ hT₀_ge hz hzT₀⟩
  exact ⟨hanti, hlim, (fun t₀ ht₀ ↦ hloc_exp z t₀ ht₀ hz), hT₀⟩

end LocalLinearExponential

end

end Papers.arxiv_2609_31086
