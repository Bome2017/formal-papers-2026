module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Dózsa, Andrea Angino, Rolf Krause,
   Matthias Voigt, "Norm-optimal model order reduction in reproducing kernel Hilbert spaces",
   arXiv:2610.28224, https://arxiv.org/abs/2610.28224. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ReproducingKernel.TaylorSobolev.Basic
public import PaperLib.Analysis.SeipSamplingInterpolation.ReproducingKernel
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2610_28224.DiskHardy
public import Papers.arxiv_2610_28224.GmtSystems

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Spline MOR Example (§5.3) and ReLU Network Decomposition (§7.3)

Formalization of the `[0, 1]` first-order spline GMT transformation example (`§5.3`,
`eq:snorm`–`eq:weakSolEx`) and the piecewise-linear spline / ReLU network decomposition and
kernel-EIM formulation (`§7.3`, `eq:reLUNet`, `eq:CPL`, `eq:sob1Ker`, `eq:kerNet`, `eq:relLsq`,
`alg:eim`) from *Norm-optimal model order reduction in reproducing kernel Hilbert spaces*
(`arXiv:2610.28224`), directly on `TaylorSobolev.TaylorSobolevSpace 1 Δ T` and `RealDiskHardy`.

## Main declarations

- Real GMT transformation & `TaylorSobolevSpace 1` kernel (`§5.3`, `§7.3`): `realSeqGmtFun`,
  `realSeqGmtFun_orthonormal`, `realGmtTransform`, `scalarKer_taylorSobolev1_apply`,
  `taylorSobolev1_ker_not_differentiableAt`, `taylorSobolev1_ker_not_differentiableWithinAt`,
  `taylorSobolev1_scalarKer_linearIndependent`, `taylorSobolev1_gramMatrix_posDef`.
- `[0, 1]` spline MOR example (`eq:snorm`–`eq:weakSolEx`): `splineExFom`, `splineExPhi0`,
  `splineExPhi1`, `splineExPhi_orthonormal`, `splineExFom_expansion`, `splineExGamma`,
  `splineExPhiHat0`, `splineExPhiHat1`, `splineExPhiHat_orthonormal`, `splineExFomHat`,
  `splineEx_weakSol_isometry`.
- ReLU networks, CPL form, kernel decomposition & EIM (`eq:reLUNet`, `eq:CPL`, `eq:kerNet`,
  `alg:eim`): `vecReLU`, `reLUNetEval`, `cplFun`, `cpl_eq_affine_add_taylorSobolev1`,
  `neuronPruneScore`, `gridMSE`, `eimLogImprovement`, `kernelEIMCoeffs`, `kernelEIMModel`,
  `kernelEIMModel_interp`.

## Source correspondence

From `sections/gmt_systems.tex` (`§5.3`, lines 376–459) and
`sections/experiments.tex` (`§7.3`, lines 632–972):
- `eq:snorm`, `eq:exfom`, `eq:kerh2I`, `eq:GrHatExample`, `eq:varphiHatExample`, `eq:weakSolEx`.
- `eq:reLUNet`, `eq:CPL`, `eq:sob1Ker`, `eq:kerNet`, `alg:eim`, `eq:relLsq`.

## Source notes

In `eq:reLUNet` (`experiments.tex:639-644`), the text states `b^(ℓ), c^(ℓ) ∈ ℝ^{k_ℓ}` for all
`ℓ = 1, ..., N`, whereas for `ℓ ≥ 2` the activation argument `F_{ℓ-1}(t) + t c^(ℓ) + b^(ℓ)` lies
in `ℝ^{k_{ℓ-1}}` (before multiplication by `A^(ℓ) ∈ ℝ^{k_ℓ × k_{ℓ-1}}`); `reLUNetLayer` and
`reLUNetHidden` formalize the well-typed dimensions `b^(1) ∈ ℝ^{k_1}` and
`b^(ℓ), c^(ℓ) ∈ ℝ^{k_{ℓ-1}}` for `ℓ ≥ 2`.
-/

@[expose] public section
noncomputable section

open InnerProductSpace Matrix MeasureTheory Set Submodule
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2610_28224

section RealGmtSystems

private lemma real_scalarKer_symm {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] (a b : X) :
    RKHS.scalarKer H a b = RKHS.scalarKer H b a := by
  rw [← RKHS.inner_scalarKer_left, real_inner_comm, RKHS.inner_scalarKer_left]

/-- Real Gram–Schmidt orthonormal GMT basis `{φ_k}` associated with an arbitrary vector sequence
`v : ℕ → H`. -/
def realSeqGmtFun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : ℕ → H) (k : ℕ) : H :=
  gramSchmidtNormed ℝ v k

theorem realSeqGmtFun_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : ℕ → H) (k : ℕ) :
    realSeqGmtFun v k = gramSchmidtNormed ℝ v k := rfl

private lemma real_linearIndependent_Iic_of_fin {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : ℕ → E} {N : ℕ} (hli : LinearIndependent ℝ (fun k : Fin N ↦ f k)) {k : ℕ} (hk : k < N) :
    LinearIndependent ℝ (f ∘ ((↑) : Set.Iic k → ℕ)) :=
  hli.comp (fun i : Set.Iic k ↦ ⟨i.1, lt_of_le_of_lt i.2 hk⟩)
    fun _ _ hij ↦ Subtype.ext (congrArg Fin.val hij)

theorem realSeqGmtFun_orthonormal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} {v : ℕ → H} (hv : LinearIndependent ℝ (fun k : Fin m ↦ v k.1)) :
    Orthonormal ℝ (fun k : Fin m ↦ realSeqGmtFun v k.1) := by
  refine ⟨fun k ↦ ?_, fun j k hjk ↦ ?_⟩
  · exact gramSchmidtNormed_unit_length_coe k.1 (real_linearIndependent_Iic_of_fin hv k.2)
  · simp only [realSeqGmtFun, gramSchmidtNormed, inner_smul_left, inner_smul_right,
      gramSchmidt_orthogonal ℝ v (Fin.val_ne_of_ne hjk), mul_zero]

theorem span_realSeqGmtFun_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {m : ℕ} (v : ℕ → H) :
    Submodule.span ℝ (Set.range fun k : Fin m ↦ realSeqGmtFun v k.1) =
      Submodule.span ℝ (Set.range fun k : Fin m ↦ v k.1) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hmem : realSeqGmtFun v k.1 ∈ Submodule.span ℝ (v '' Set.Iic k.1) := by
      rw [realSeqGmtFun_def, gramSchmidtNormed]
      exact Submodule.smul_mem _ _ (gramSchmidt_mem_span ℝ v le_rfl)
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨⟨i, Nat.lt_of_le_of_lt hi k.2⟩, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hmem : v k.1 ∈ Submodule.span ℝ (gramSchmidt ℝ v '' Set.Iic k.1) :=
      mem_span_gramSchmidt ℝ v le_rfl
    rw [← span_gramSchmidtNormed (𝕜 := ℝ) v (Set.Iic k.1)] at hmem
    refine Submodule.span_mono ?_ hmem
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨⟨i, Nat.lt_of_le_of_lt hi k.2⟩, rfl⟩

/-- Orthonormal basis of `span {v_0, ..., v_{m-1}}` given by the real GMT vectors
`realSeqGmtFun v k`. -/
def realSeqGmtOrthonormalBasis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : ℕ → H) (m : ℕ) (hv : LinearIndependent ℝ (fun k : Fin m ↦ v k.1)) :
    OrthonormalBasis (Fin m) ℝ (Submodule.span ℝ (Set.range fun k : Fin m ↦ v k.1)) :=
  let φ : Fin m → Submodule.span ℝ (Set.range fun k : Fin m ↦ v k.1) := fun k ↦
    ⟨realSeqGmtFun v k.1, by
      rw [← span_realSeqGmtFun_eq v]; exact Submodule.subset_span ⟨k, rfl⟩⟩
  have hon : Orthonormal ℝ φ := by
    refine ⟨fun k ↦ ?_, fun j k hjk ↦ ?_⟩
    · change ‖realSeqGmtFun v k.1‖ = 1
      exact (realSeqGmtFun_orthonormal hv).1 k
    · change ⟪realSeqGmtFun v j.1, realSeqGmtFun v k.1⟫_ℝ = 0
      exact (realSeqGmtFun_orthonormal hv).2 hjk
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range φ) := by
    rintro ⟨x, hx⟩ _
    have hx' : x ∈ Submodule.span ℝ (Set.range fun k : Fin m ↦ realSeqGmtFun v k.1) := by
      rwa [span_realSeqGmtFun_eq]
    rw [Submodule.mem_span_range_iff_exists_fun] at hx'
    obtain ⟨c, hc⟩ := hx'
    have hsum : (⟨x, hx⟩ : Submodule.span ℝ (Set.range fun k : Fin m ↦ v k.1)) =
        ∑ k : Fin m, c k • φ k := by
      ext1
      change (∑ k : Fin m, c k • realSeqGmtFun v k.1) = x at hc
      simpa [φ, Submodule.coe_sum, Submodule.coe_smul] using hc.symm
    rw [hsum]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  OrthonormalBasis.mk hon hsp

/-- Unitary real GMT transformation mapping `span {v_0, ..., v_{m-1}}` isometrically onto
`span {w_0, ..., w_{m-1}}` via `∑ c_k φ_k ↦ ∑ c_k φ̂_k`. -/
def realGmtTransform {H Hhat : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Hhat] [InnerProductSpace ℝ Hhat]
    (v : ℕ → H) (w : ℕ → Hhat) (m : ℕ)
    (hv : LinearIndependent ℝ (fun k : Fin m ↦ v k.1))
    (hw : LinearIndependent ℝ (fun k : Fin m ↦ w k.1)) :
    Submodule.span ℝ (Set.range fun k : Fin m ↦ v k.1) ≃ₗᵢ[ℝ]
      Submodule.span ℝ (Set.range fun k : Fin m ↦ w k.1) :=
  (realSeqGmtOrthonormalBasis v m hv).repr.trans
    (realSeqGmtOrthonormalBasis w m hw).repr.symm

theorem realGmtTransform_apply_basis {H Hhat : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup Hhat] [InnerProductSpace ℝ Hhat]
    {v : ℕ → H} {w : ℕ → Hhat} {m : ℕ}
    (hv : LinearIndependent ℝ (fun k : Fin m ↦ v k.1))
    (hw : LinearIndependent ℝ (fun k : Fin m ↦ w k.1)) (k : Fin m)
    (hk : realSeqGmtFun v k.1 ∈ Submodule.span ℝ (Set.range fun j : Fin m ↦ v j.1)) :
    (realGmtTransform v w m hv hw ⟨realSeqGmtFun v k.1, hk⟩ : Hhat) = realSeqGmtFun w k.1 := by
  let b := realSeqGmtOrthonormalBasis v m hv
  let bHat := realSeqGmtOrthonormalBasis w m hw
  have hk_b : (⟨realSeqGmtFun v k.1, hk⟩ :
      Submodule.span ℝ (Set.range fun j : Fin m ↦ v j.1)) = b k := by
    ext1
    simp [b, realSeqGmtOrthonormalBasis]
  dsimp only [realGmtTransform, LinearIsometryEquiv.trans_apply]
  change (bHat.repr.symm (b.repr ⟨realSeqGmtFun v k.1, hk⟩) : Hhat) = realSeqGmtFun w k.1
  rw [hk_b, b.repr_self, bHat.repr_symm_single]
  simp [bHat, realSeqGmtOrthonormalBasis]

theorem realGmtTransform_symm_apply_basis {H Hhat : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup Hhat] [InnerProductSpace ℝ Hhat]
    {v : ℕ → H} {w : ℕ → Hhat} {m : ℕ}
    (hv : LinearIndependent ℝ (fun k : Fin m ↦ v k.1))
    (hw : LinearIndependent ℝ (fun k : Fin m ↦ w k.1)) (k : Fin m)
    (hk : realSeqGmtFun w k.1 ∈ Submodule.span ℝ (Set.range fun j : Fin m ↦ w j.1)) :
    ((realGmtTransform v w m hv hw).symm ⟨realSeqGmtFun w k.1, hk⟩ : H) =
      realSeqGmtFun v k.1 := by
  have hk0 : realSeqGmtFun v k.1 ∈ Submodule.span ℝ (Set.range fun j : Fin m ↦ v j.1) := by
    rw [← span_realSeqGmtFun_eq]; exact Submodule.subset_span ⟨k, rfl⟩
  let T := realGmtTransform v w m hv hw
  have heq : T ⟨realSeqGmtFun v k.1, hk0⟩ = ⟨realSeqGmtFun w k.1, hk⟩ := by
    ext1; exact realGmtTransform_apply_basis hv hw k hk0
  exact congrArg Subtype.val ((T.symm_apply_eq).mpr heq.symm)

end RealGmtSystems

section TaylorSobolev1Kernel

/-- Closed-form reproducing kernel of `TaylorSobolevSpace 1 Δ T`:
`ξ(t, y) = 1 + min (t - Δ) (y - Δ)` (`eq:sob1Ker`, `eq:snorm`). -/
theorem scalarKer_taylorSobolev1_apply (Δ T : ℝ) [Fact (Δ < T)] (y t : Icc Δ T) :
    RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 Δ T) y t =
      1 + min ((t : ℝ) - Δ) ((y : ℝ) - Δ) := by
  rw [← RKHS.inner_scalarKer_left, TaylorSobolev.scalarKer_eq, TaylorSobolev.scalarKer_eq,
    TaylorSobolev.inner_eq, Fin.sum_univ_one]
  simp only [TaylorSobolev.initJet_kernelElem, Fin.val_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, mul_one]
  congr 1
  rw [L2.inner_def]
  have hcongr :
      (fun s ↦ ⟪(TaylorSobolev.kernelElem 1 Δ T t).topDeriv s,
          (TaylorSobolev.kernelElem 1 Δ T y).topDeriv s⟫_ℝ) =ᵐ[volume.restrict (Ioo Δ T)]
        (Ioo Δ (min (t : ℝ) (y : ℝ))).indicator (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [TaylorSobolev.topDeriv_kernelElem_ae 1 Δ T t,
      TaylorSobolev.topDeriv_kernelElem_ae 1 Δ T y] with s hst hsy
    rw [RCLike.inner_apply, conj_trivial, hst, hsy]
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    have hiff : s ∈ Ioo Δ (min (t : ℝ) (y : ℝ)) ↔ s ∈ Ioo Δ (t : ℝ) ∧ s ∈ Ioo Δ (y : ℝ) := by
      simp only [mem_Ioo, lt_min_iff]; tauto
    by_cases h1 : s ∈ Ioo Δ (t : ℝ) <;> by_cases h2 : s ∈ Ioo Δ (y : ℝ) <;>
      simp [Set.indicator, hiff, h1, h2]
  have hsub : Ioo Δ (min (t : ℝ) (y : ℝ)) ⊆ Ioo Δ T :=
    Ioo_subset_Ioo_right (min_le_of_left_le t.2.2)
  rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_self_of_subset_left hsub,
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (le_min t.2.1 y.2.1),
    min_sub_sub_right]

/-- Kernel slice `t ↦ 1 + min (t - Δ) (lam - Δ)` is not differentiable on `ℝ` at `lam`
(`gmt_systems.tex:399`, `experiments.tex:697`). -/
theorem taylorSobolev1_ker_not_differentiableAt (Δ lam : ℝ) :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ 1 + min (t - Δ) (lam - Δ)) lam := by
  intro hd
  have hl : HasDerivWithinAt (fun t : ℝ ↦ 1 + min (t - Δ) (lam - Δ)) 1 (Iic lam) lam := by
    have hconst : HasDerivWithinAt (fun t : ℝ ↦ 1 + (t - Δ)) 1 (Iic lam) lam := by
      simpa using ((hasDerivAt_id' lam).sub_const Δ).const_add (1 : ℝ) |>.hasDerivWithinAt
    refine hconst.congr (fun t ht ↦ ?_) (by simp)
    rw [min_eq_left (sub_le_sub_right ht Δ)]
  have hr : HasDerivWithinAt (fun t : ℝ ↦ 1 + min (t - Δ) (lam - Δ)) 0 (Ici lam) lam := by
    have hconst : HasDerivWithinAt (fun _ : ℝ ↦ 1 + (lam - Δ)) 0 (Ici lam) lam :=
      (hasDerivAt_const lam (1 + (lam - Δ))).hasDerivWithinAt
    refine hconst.congr (fun t ht ↦ ?_) (by simp)
    rw [min_eq_right (sub_le_sub_right ht Δ)]
  have h1 : deriv (fun t : ℝ ↦ 1 + min (t - Δ) (lam - Δ)) lam = 1 :=
    (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic lam)).symm.trans
      (hl.derivWithin (uniqueDiffWithinAt_Iic lam))
  have h0 : deriv (fun t : ℝ ↦ 1 + min (t - Δ) (lam - Δ)) lam = 0 :=
    (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici lam)).symm.trans
      (hr.derivWithin (uniqueDiffWithinAt_Ici lam))
  linarith

/-- Kernel slice `t ↦ 1 + min (t - Δ) (lam - Δ)` is not differentiable within `[Δ, T]` at any
interior point `lam ∈ (Δ, T)` (`gmt_systems.tex:399`, `experiments.tex:697`). -/
theorem taylorSobolev1_ker_not_differentiableWithinAt (Δ lam T : ℝ)
    (hΔ : Δ < lam) (hT : lam < T) :
    ¬ DifferentiableWithinAt ℝ (fun t : ℝ ↦ 1 + min (t - Δ) (lam - Δ)) (Icc Δ T) lam :=
  fun hd ↦ taylorSobolev1_ker_not_differentiableAt Δ lam
    (hd.differentiableAt (Icc_mem_nhds hΔ hT))

/-- Linear independence of distinct kernel slices in `TaylorSobolevSpace 1 Δ T` (`alg:eim`). -/
theorem taylorSobolev1_scalarKer_linearIndependent {Δ T : ℝ} [Fact (Δ < T)] {m : ℕ}
    {lam : Fin m → Icc Δ T} (hlam : Function.Injective lam) :
    LinearIndependent ℝ
      (fun j : Fin m ↦ RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 Δ T) (lam j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let u : TaylorSobolev.TaylorSobolevSpace 1 Δ T :=
    ∑ i : Fin m, c i • RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 Δ T) (lam i)
  have hu0 : u = 0 := hc
  by_contra hcj
  let S : Finset (Fin m) := Finset.univ.filter fun i ↦ c i ≠ 0
  have hSne : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcj⟩⟩
  obtain ⟨k_max, hk_mem, hk_max⟩ := S.exists_max_image (fun i ↦ (lam i : ℝ)) hSne
  have hck : c k_max ≠ 0 := (Finset.mem_filter.mp hk_mem).2
  have hlt : ∀ i ∈ S, i ≠ k_max → (lam i : ℝ) < (lam k_max : ℝ) := fun i hi hik ↦
    lt_of_le_of_ne (hk_max i hi) fun heq ↦ hik (hlam (Subtype.ext heq))
  have heval_u : ∀ x : Icc Δ T,
      u x = ∑ i ∈ S, c i * RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 Δ T) (lam i) x :=
    fun x ↦ by
      rw [← RKHS.eval_apply x u]
      have hu_sum : u = ∑ i ∈ S,
          c i • RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 Δ T) (lam i) := by
        dsimp only [u]
        exact (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
          have hc0 : c i = 0 := by
            by_contra hne
            exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          rw [hc0, zero_smul]).symm
      rw [hu_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, RKHS.eval_apply]
  by_cases hk_eq : (lam k_max : ℝ) = Δ
  · have hS_sub : S ⊆ {k_max} := fun i hi ↦ by
      rw [Finset.mem_singleton]
      by_contra hik
      have := hlt i hi hik
      linarith [(lam i).2.1]
    have hS_eq : S = {k_max} :=
      Finset.Subset.antisymm hS_sub (Finset.singleton_subset_iff.mpr hk_mem)
    let ptΔ : Icc Δ T := ⟨Δ, left_mem_Icc.mpr (Fact.out : Δ < T).le⟩
    have hu_val := heval_u ptΔ
    have h0_val : u ptΔ = 0 := by rw [hu0, RKHS.coe_zero, Pi.zero_apply]
    rw [h0_val, hS_eq, Finset.sum_singleton, scalarKer_taylorSobolev1_apply,
      show (ptΔ : ℝ) = Δ from rfl, sub_self,
      min_eq_left (sub_nonneg.mpr (lam k_max).2.1), add_zero, mul_one] at hu_val
    exact hck hu_val.symm
  · have hk_gt : Δ < (lam k_max : ℝ) := lt_of_le_of_ne (lam k_max).2.1 (Ne.symm hk_eq)
    let δ_set : Finset ℝ := (S.erase k_max).image fun i ↦ (lam k_max : ℝ) - (lam i : ℝ)
    let upper : ℝ := if hne : δ_set.Nonempty then min ((lam k_max : ℝ) - Δ) (δ_set.min' hne)
      else (lam k_max : ℝ) - Δ
    have h_up : 0 < upper := by
      dsimp only [upper]; split_ifs with hne
      · refine lt_min (sub_pos.mpr hk_gt) ?_
        rw [Finset.lt_min'_iff]
        rintro _ hmem
        rcases Finset.mem_image.mp hmem with ⟨i, hi, rfl⟩
        linarith [hlt i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1]
      · exact sub_pos.mpr hk_gt
    have hup_le : upper ≤ (lam k_max : ℝ) - Δ := by
      dsimp only [upper]; split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    let x₀ : ℝ := (lam k_max : ℝ) - upper / 2
    have hx₀_Icc : x₀ ∈ Icc Δ T :=
      ⟨by dsimp [x₀]; linarith [h_up, hup_le], by dsimp [x₀]; linarith [h_up, (lam k_max).2.2]⟩
    let pt₀ : Icc Δ T := ⟨x₀, hx₀_Icc⟩
    let ptK : Icc Δ T := lam k_max
    have hx₀_lt_k : x₀ < (lam k_max : ℝ) := by dsimp [x₀]; linarith
    have hi_le_x₀ : ∀ i ∈ S.erase k_max, (lam i : ℝ) ≤ x₀ := fun i hi ↦ by
      have hmem : (lam k_max : ℝ) - (lam i : ℝ) ∈ δ_set := Finset.mem_image_of_mem _ hi
      have hne : δ_set.Nonempty := ⟨_, hmem⟩
      have hmin_le : upper ≤ (lam k_max : ℝ) - (lam i : ℝ) := by
        simp only [upper, hne, ↓reduceDIte]
        exact (min_le_right _ _).trans (Finset.min'_le _ _ hmem)
      dsimp [x₀]; linarith
    have hdiff : u ptK - u pt₀ = c k_max * ((lam k_max : ℝ) - x₀) := by
      rw [heval_u ptK, heval_u pt₀, ← Finset.sum_sub_distrib,
        ← Finset.add_sum_erase S _ hk_mem]
      have hrest : ∑ i ∈ S.erase k_max,
          (c i * RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 Δ T) (lam i) ptK -
            c i * RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 Δ T) (lam i) pt₀) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hix₀ := hi_le_x₀ i hi
        have hik : (lam i : ℝ) ≤ (lam k_max : ℝ) := hix₀.trans hx₀_lt_k.le
        rw [scalarKer_taylorSobolev1_apply, scalarKer_taylorSobolev1_apply,
          min_eq_right (sub_le_sub_right hik Δ),
          min_eq_right (sub_le_sub_right hix₀ Δ), sub_self]
      rw [hrest, add_zero, scalarKer_taylorSobolev1_apply, scalarKer_taylorSobolev1_apply,
        show (ptK : ℝ) = (lam k_max : ℝ) from rfl, show (pt₀ : ℝ) = x₀ from rfl,
        min_self, min_eq_left (sub_le_sub_right hx₀_lt_k.le Δ)]
      ring
    have hu_zero : u ptK - u pt₀ = 0 := by
      rw [hu0]; simp [RKHS.coe_zero]
    rw [hu_zero] at hdiff
    rcases mul_eq_zero.mp hdiff.symm with hc0 | hdiff0
    · exact hck hc0
    · linarith

/-- Positive definiteness of the kernel Gram matrix `K_{i, k} = 1 + min (λ_i - Δ) (λ_k - Δ)` for
pairwise distinct knots `lam : Fin m → Icc Δ T` (`alg:eim`). -/
theorem taylorSobolev1_gramMatrix_posDef {Δ T : ℝ} [Fact (Δ < T)] {m : ℕ}
    {lam : Fin m → Icc Δ T} (hlam : Function.Injective lam) :
    (Matrix.of fun i k : Fin m ↦
      RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 Δ T) (lam i) (lam k)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact (real_scalarKer_symm (lam i) (lam j)).symm
  · let v : TaylorSobolev.TaylorSobolevSpace 1 Δ T :=
      ∑ j : Fin m, x j • RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 Δ T) (lam j)
    have hv_ne : v ≠ 0 := fun hv0 ↦
      hx (funext (Fintype.linearIndependent_iff.mp
        (taylorSobolev1_scalarKer_linearIndependent hlam) x hv0))
    have hquad : star x ⬝ᵥ
        (Matrix.of fun i k : Fin m ↦
          RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 Δ T) (lam i) (lam k)) *ᵥ x =
        ⟪v, v⟫_ℝ := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, v, inner_sum, sum_inner,
        real_inner_smul_left, real_inner_smul_right, RKHS.inner_scalarKer_left]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hquad, real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv_ne)

end TaylorSobolev1Kernel

section SplineMorExample

theorem unit1_pt_quarter : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
theorem unit1_pt_threeQuarters : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
theorem unit1_negHalf_mem : (-1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
theorem unit1_posHalf_mem : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num

/-- Order-2 FOM `G = ξ_{1/4} + ξ_{3/4}` in `TaylorSobolevSpace 1 0 1` (`eq:exfom`). -/
def splineExFom : TaylorSobolev.TaylorSobolevSpace 1 0 1 :=
  RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 0 1) ⟨1 / 4, unit1_pt_quarter⟩ +
    RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 0 1) ⟨3 / 4, unit1_pt_threeQuarters⟩

/-- First spline GMT basis function `φ_0 = (2/√5) ξ_{1/4}` (`gmt_systems.tex:403`). -/
def splineExPhi0 : TaylorSobolev.TaylorSobolevSpace 1 0 1 :=
  (2 / Real.sqrt 5) •
    RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 0 1) ⟨1 / 4, unit1_pt_quarter⟩

/-- Second spline GMT basis function `φ_1 = √2 (ξ_{3/4} - ξ_{1/4})` (`gmt_systems.tex:407`). -/
def splineExPhi1 : TaylorSobolev.TaylorSobolevSpace 1 0 1 :=
  Real.sqrt 2 •
    (RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 0 1) ⟨3 / 4, unit1_pt_threeQuarters⟩ -
      RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 0 1) ⟨1 / 4, unit1_pt_quarter⟩)

theorem splineExPhi0_apply (t : Icc (0 : ℝ) 1) :
    splineExPhi0 t = 2 / Real.sqrt 5 + (2 / Real.sqrt 5) * min (t : ℝ) (1 / 4) := by
  rw [splineExPhi0]
  simp only [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, TaylorSobolev.scalarKer_unit1_apply,
    TaylorSobolev.unitKernel1_eq_one_add_min, min_comm]
  ring

theorem splineExPhi1_apply (t : Icc (0 : ℝ) 1) :
    splineExPhi1 t = Real.sqrt 2 * min (t : ℝ) (3 / 4) - Real.sqrt 2 * min (t : ℝ) (1 / 4) := by
  rw [splineExPhi1]
  simp only [RKHS.coe_smul, RKHS.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    TaylorSobolev.scalarKer_unit1_apply, TaylorSobolev.unitKernel1_eq_one_add_min,
    min_comm (3 / 4 : ℝ), min_comm (1 / 4 : ℝ)]
  ring

private lemma unit1_ker_inner (a b : Icc (0 : ℝ) 1) :
    ⟪RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 0 1) a,
      RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 0 1) b⟫_ℝ = 1 + min (a : ℝ) (b : ℝ) := by
  rw [RKHS.inner_scalarKer_left, TaylorSobolev.scalarKer_unit1_apply,
    TaylorSobolev.unitKernel1_eq_one_add_min, min_comm]

theorem splineExPhi_orthonormal :
    Orthonormal ℝ ![splineExPhi0, splineExPhi1] := by
  have h00 : ⟪splineExPhi0, splineExPhi0⟫_ℝ = 1 := by
    rw [splineExPhi0, real_inner_smul_left, real_inner_smul_right, unit1_ker_inner]
    have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hmin : min (1 / 4 : ℝ) (1 / 4) = 1 / 4 := min_self _
    change 2 / Real.sqrt 5 * (2 / Real.sqrt 5 * (1 + min (1 / 4 : ℝ) (1 / 4))) = 1
    rw [hmin]
    field_simp [h5]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have h01 : ⟪splineExPhi0, splineExPhi1⟫_ℝ = 0 := by
    rw [splineExPhi0, splineExPhi1, real_inner_smul_left, real_inner_smul_right,
      inner_sub_right, unit1_ker_inner, unit1_ker_inner]
    norm_num
  have h11 : ⟪splineExPhi1, splineExPhi1⟫_ℝ = 1 := by
    rw [splineExPhi1, real_inner_smul_left, real_inner_smul_right,
      inner_sub_left, inner_sub_right, inner_sub_right,
      unit1_ker_inner, unit1_ker_inner, unit1_ker_inner, unit1_ker_inner]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hmin1 : min (3 / 4 : ℝ) (3 / 4) = 3 / 4 := min_self _
    have hmin2 : min (3 / 4 : ℝ) (1 / 4) = 1 / 4 := min_eq_right (by norm_num)
    have hmin3 : min (1 / 4 : ℝ) (3 / 4) = 1 / 4 := min_eq_left (by norm_num)
    have hmin4 : min (1 / 4 : ℝ) (1 / 4) = 1 / 4 := min_self _
    change Real.sqrt 2 * (Real.sqrt 2 * ((1 + min (3 / 4 : ℝ) (3 / 4) -
      (1 + min (3 / 4 : ℝ) (1 / 4))) - (1 + min (1 / 4 : ℝ) (3 / 4) -
      (1 + min (1 / 4 : ℝ) (1 / 4))))) = 1
    rw [hmin1, hmin2, hmin3, hmin4]
    calc Real.sqrt 2 * (Real.sqrt 2 * (1 + 3 / 4 - (1 + 1 / 4) - (1 + 1 / 4 - (1 + 1 / 4))))
        = (Real.sqrt 2 * Real.sqrt 2) * (1 / 2) := by ring
      _ = 1 := by rw [hsq]; norm_num
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; exact h00
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]; exact h01
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide)), real_inner_comm]; exact h01
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; exact h11

private lemma realSeqGmtFun_zero_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v : ℕ → H) :
    realSeqGmtFun v 0 = (‖v 0‖)⁻¹ • v 0 ∧
      realSeqGmtFun v 1 =
        (‖v 1 - (⟪v 0, v 1⟫_ℝ / ‖v 0‖ ^ 2) • v 0‖)⁻¹ •
          (v 1 - (⟪v 0, v 1⟫_ℝ / ‖v 0‖ ^ 2) • v 0) := by
  have hgs0 : gramSchmidt ℝ v 0 = v 0 := by
    have hd := gramSchmidt_def'' ℝ v 0
    have hIio0 : Finset.Iio 0 = ∅ := rfl
    rw [hIio0, Finset.sum_empty, add_zero] at hd
    exact hd.symm
  have hgs1 : gramSchmidt ℝ v 1 = v 1 - (⟪v 0, v 1⟫_ℝ / ‖v 0‖ ^ 2) • v 0 := by
    have hd := gramSchmidt_def'' ℝ v 1
    have hIio1 : Finset.Iio 1 = {0} := rfl
    rw [hIio1, Finset.sum_singleton, hgs0] at hd
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hd
    exact eq_sub_of_add_eq hd.symm
  refine ⟨?_, ?_⟩
  · simp only [realSeqGmtFun, gramSchmidtNormed, hgs0, RCLike.ofReal_real_eq_id, id_eq]
  · simp only [realSeqGmtFun, gramSchmidtNormed, hgs1, RCLike.ofReal_real_eq_id, id_eq]

private lemma splineExPhi_eq_realSeqGmtFun_prefix (v : ℕ → TaylorSobolev.TaylorSobolevSpace 1 0 1)
    (hv0 : v 0 =
      RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 0 1) ⟨1 / 4, unit1_pt_quarter⟩)
    (hv1 : v 1 =
      RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 0 1) ⟨3 / 4, unit1_pt_threeQuarters⟩)
    (k : Fin 2) :
    ![splineExPhi0, splineExPhi1] k = realSeqGmtFun v k.1 := by
  obtain ⟨h0, h1⟩ := realSeqGmtFun_zero_one v
  have hnorm0_sq : ‖v 0‖ ^ 2 = 5 / 4 := by
    rw [← real_inner_self_eq_norm_sq, hv0, unit1_ker_inner]
    norm_num
  have hnorm0 : ‖v 0‖ = Real.sqrt 5 / 2 := by
    rw [← Real.sqrt_sq (norm_nonneg (v 0)), hnorm0_sq, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hin01 : ⟪v 0, v 1⟫_ℝ = 5 / 4 := by
    rw [hv0, hv1, unit1_ker_inner]; norm_num
  have hres_sq : ‖v 1 - (⟪v 0, v 1⟫_ℝ / ‖v 0‖ ^ 2) • v 0‖ ^ 2 = 1 / 2 := by
    rw [hin01, hnorm0_sq, show (5 / 4 : ℝ) / (5 / 4) = 1 by norm_num, one_smul,
      ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      hv0, hv1]
    simp_rw [unit1_ker_inner]
    norm_num
  have hres_norm : ‖v 1 - (⟪v 0, v 1⟫_ℝ / ‖v 0‖ ^ 2) • v 0‖ = (Real.sqrt 2)⁻¹ := by
    rw [← Real.sqrt_sq (norm_nonneg _), hres_sq, Real.sqrt_div (by norm_num), Real.sqrt_one,
      one_div]
  fin_cases k
  · change splineExPhi0 = realSeqGmtFun v 0
    rw [h0, hnorm0, hv0, splineExPhi0, inv_div]
  · change splineExPhi1 = realSeqGmtFun v 1
    rw [h1, hres_norm, inv_inv, hin01, hnorm0_sq,
      show (5 / 4 : ℝ) / (5 / 4) = 1 by norm_num, one_smul, hv0, hv1, splineExPhi1]

theorem splineExPhi_eq_realSeqGmtFun (k : Fin 2) :
    ![splineExPhi0, splineExPhi1] k =
      realSeqGmtFun (extendTuple
        ![RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 0 1) ⟨1 / 4, unit1_pt_quarter⟩,
          RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 0 1) ⟨3 / 4, unit1_pt_threeQuarters⟩]
        0) k.1 :=
  splineExPhi_eq_realSeqGmtFun_prefix _ rfl rfl k

/-- Exact GMT expansion `G = √5 φ_0 + (1/√2) φ_1` (`gmt_systems.tex:411-415`). -/
theorem splineExFom_expansion :
    ⟪splineExFom, splineExPhi0⟫_ℝ = Real.sqrt 5 ∧
      ⟪splineExFom, splineExPhi1⟫_ℝ = (Real.sqrt 2)⁻¹ ∧
      splineExFom = Real.sqrt 5 • splineExPhi0 + (Real.sqrt 2)⁻¹ • splineExPhi1 := by
  have h0 : ⟪splineExFom, splineExPhi0⟫_ℝ = Real.sqrt 5 := by
    rw [splineExFom, splineExPhi0, inner_add_left, real_inner_smul_right, real_inner_smul_right,
      unit1_ker_inner, unit1_ker_inner]
    have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h1 : min (1 / 4 : ℝ) (1 / 4) = 1 / 4 := min_self _
    have h2 : min (3 / 4 : ℝ) (1 / 4) = 1 / 4 := min_eq_right (by norm_num)
    change 2 / Real.sqrt 5 * (1 + min (1 / 4 : ℝ) (1 / 4)) +
        2 / Real.sqrt 5 * (1 + min (3 / 4 : ℝ) (1 / 4)) = Real.sqrt 5
    rw [h1, h2]
    field_simp [h5]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have h1 : ⟪splineExFom, splineExPhi1⟫_ℝ = (Real.sqrt 2)⁻¹ := by
    rw [splineExFom, splineExPhi1, inner_add_left, real_inner_smul_right, real_inner_smul_right,
      inner_sub_right, inner_sub_right]
    simp_rw [unit1_ker_inner]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have ha : min (1 / 4 : ℝ) (3 / 4) = 1 / 4 := min_eq_left (by norm_num)
    have hb : min (1 / 4 : ℝ) (1 / 4) = 1 / 4 := min_self _
    have hc : min (3 / 4 : ℝ) (3 / 4) = 3 / 4 := min_self _
    have hd : min (3 / 4 : ℝ) (1 / 4) = 1 / 4 := min_eq_right (by norm_num)
    change Real.sqrt 2 * (1 + min (1 / 4 : ℝ) (3 / 4) - (1 + min (1 / 4 : ℝ) (1 / 4))) +
        Real.sqrt 2 * (1 + min (3 / 4 : ℝ) (3 / 4) - (1 + min (3 / 4 : ℝ) (1 / 4))) =
      (Real.sqrt 2)⁻¹
    rw [ha, hb, hc, hd]
    field_simp [h2]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨h0, h1, ?_⟩
  let k0 := RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 0 1) ⟨1 / 4, unit1_pt_quarter⟩
  let k1 := RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 0 1) ⟨3 / 4, unit1_pt_threeQuarters⟩
  have h5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hk0 : k0 = (Real.sqrt 5 / 2) • splineExPhi0 := by
    rw [splineExPhi0, smul_smul, show Real.sqrt 5 / 2 * (2 / Real.sqrt 5) = 1 by field_simp [h5],
      one_smul]
  have hk1 : k1 = (Real.sqrt 5 / 2) • splineExPhi0 + (Real.sqrt 2)⁻¹ • splineExPhi1 := by
    rw [← hk0, splineExPhi1, smul_smul, inv_mul_cancel₀ h2, one_smul]
    abel
  rw [splineExFom]
  change k0 + k1 = Real.sqrt 5 • splineExPhi0 + (Real.sqrt 2)⁻¹ • splineExPhi1
  rw [hk0, hk1, ← add_assoc, ← add_smul,
    show Real.sqrt 5 / 2 + Real.sqrt 5 / 2 = Real.sqrt 5 by ring]

/-- Affine domain bijection `γ(t) = 2t - 1` mapping `(0, 1)` onto `(-1, 1)`
(`gmt_systems.tex:417`). -/
def splineExGamma (t : ℝ) : ℝ := 2 * t - 1

theorem splineExGamma_def (t : ℝ) : splineExGamma t = 2 * t - 1 := rfl

/-- Companion GMT basis vector `φ̂_0` in `RealDiskHardy`, satisfying `φ̂_0(t) = √3 / (2 + t)`
(`gmt_systems.tex:429`). -/
def splineExPhiHat0 : RealDiskHardy :=
  (Real.sqrt 3 / 2) • RKHS.scalarKer RealDiskHardy ⟨-1 / 2, unit1_negHalf_mem⟩

/-- Companion GMT basis vector `φ̂_1` in `RealDiskHardy`, satisfying
`φ̂_1(t) = (2 √3 t + √3) / (4 - t^2)` (`gmt_systems.tex:429`). -/
def splineExPhiHat1 : RealDiskHardy :=
  (5 * Real.sqrt 3 / 8) • RKHS.scalarKer RealDiskHardy ⟨1 / 2, unit1_posHalf_mem⟩ -
    (3 * Real.sqrt 3 / 8) • RKHS.scalarKer RealDiskHardy ⟨-1 / 2, unit1_negHalf_mem⟩

theorem splineExPhiHat0_apply (t : Ioo (-1 : ℝ) 1) :
    splineExPhiHat0 t = Real.sqrt 3 / (2 + (t : ℝ)) := by
  rw [splineExPhiHat0]
  simp only [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, scalarKer_realDiskHardy_apply]
  have hne : 2 + (t : ℝ) ≠ 0 := by linarith [t.2.1]
  have hne2 : 1 - (-1 / 2 : ℝ) * (t : ℝ) ≠ 0 := by linarith [t.2.1]
  field_simp [hne, hne2]
  ring

theorem splineExPhiHat1_apply (t : Ioo (-1 : ℝ) 1) :
    splineExPhiHat1 t = (2 * Real.sqrt 3 * (t : ℝ) + Real.sqrt 3) / (4 - (t : ℝ) ^ 2) := by
  rw [splineExPhiHat1]
  simp only [RKHS.coe_sub, RKHS.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    scalarKer_realDiskHardy_apply]
  have h1 : 2 - (t : ℝ) ≠ 0 := by linarith [t.2.2]
  have h2 : 2 + (t : ℝ) ≠ 0 := by linarith [t.2.1]
  have h3 : 4 - (t : ℝ) ^ 2 ≠ 0 := by nlinarith [t.2.1, t.2.2]
  have ha : (1 - (1 / 2 : ℝ) * (t : ℝ))⁻¹ = 2 / (2 - (t : ℝ)) := by
    have h1' : 1 - (1 / 2 : ℝ) * (t : ℝ) ≠ 0 := by linarith [t.2.2]
    field_simp [h1', h1]
  have hb : (1 - (-1 / 2 : ℝ) * (t : ℝ))⁻¹ = 2 / (2 + (t : ℝ)) := by
    have h2' : 1 - (-1 / 2 : ℝ) * (t : ℝ) ≠ 0 := by linarith [t.2.1]
    field_simp [h2', h2]; ring
  rw [ha, hb]
  field_simp [h1, h2, h3]
  ring

private lemma realDiskHardy_ker_inner (a b : Ioo (-1 : ℝ) 1) :
    ⟪RKHS.scalarKer RealDiskHardy a, RKHS.scalarKer RealDiskHardy b⟫_ℝ = (1 - a.1 * b.1)⁻¹ := by
  rw [RKHS.inner_scalarKer_left, scalarKer_realDiskHardy_apply, mul_comm]

theorem splineExPhiHat_orthonormal :
    Orthonormal ℝ ![splineExPhiHat0, splineExPhiHat1] := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h00 : ⟪splineExPhiHat0, splineExPhiHat0⟫_ℝ = 1 := by
    rw [splineExPhiHat0, real_inner_smul_left, real_inner_smul_right, realDiskHardy_ker_inner]
    norm_num
    calc (Real.sqrt 3 / 2) * ((Real.sqrt 3 / 2) * (4 / 3))
        = (Real.sqrt 3 * Real.sqrt 3) / 3 := by ring
      _ = 1 := by rw [hsq]; norm_num
  have h01 : ⟪splineExPhiHat0, splineExPhiHat1⟫_ℝ = 0 := by
    rw [splineExPhiHat0, splineExPhiHat1, real_inner_smul_left, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right,
      realDiskHardy_ker_inner, realDiskHardy_ker_inner]
    norm_num; ring
  have h11 : ⟪splineExPhiHat1, splineExPhiHat1⟫_ℝ = 1 := by
    rw [splineExPhiHat1, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      realDiskHardy_ker_inner, realDiskHardy_ker_inner,
      realDiskHardy_ker_inner, realDiskHardy_ker_inner]
    norm_num
    calc 5 * Real.sqrt 3 / 8 * (5 * Real.sqrt 3 / 8 * (4 / 3)) -
          5 * Real.sqrt 3 / 8 * (3 * Real.sqrt 3 / 8 * (4 / 5)) -
          (3 * Real.sqrt 3 / 8 * (5 * Real.sqrt 3 / 8 * (4 / 5)) -
            3 * Real.sqrt 3 / 8 * (3 * Real.sqrt 3 / 8 * (4 / 3)))
        = (Real.sqrt 3 * Real.sqrt 3) / 3 := by ring
      _ = 1 := by rw [hsq]; norm_num
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; exact h00
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]; exact h01
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide)), real_inner_comm]; exact h01
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; exact h11

private lemma splineExPhiHat_eq_realSeqGmtFun_prefix (w : ℕ → RealDiskHardy)
    (hw0 : w 0 = RKHS.scalarKer RealDiskHardy ⟨-1 / 2, unit1_negHalf_mem⟩)
    (hw1 : w 1 = RKHS.scalarKer RealDiskHardy ⟨1 / 2, unit1_posHalf_mem⟩) (k : Fin 2) :
    ![splineExPhiHat0, splineExPhiHat1] k = realSeqGmtFun w k.1 := by
  obtain ⟨h0, h1⟩ := realSeqGmtFun_zero_one w
  have hnorm0_sq : ‖w 0‖ ^ 2 = 4 / 3 := by
    rw [← real_inner_self_eq_norm_sq, hw0, realDiskHardy_ker_inner]
    norm_num
  have hnorm0 : ‖w 0‖ = 2 / Real.sqrt 3 := by
    rw [← Real.sqrt_sq (norm_nonneg (w 0)), hnorm0_sq, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hin01 : ⟪w 0, w 1⟫_ℝ = 4 / 5 := by
    rw [hw0, hw1, realDiskHardy_ker_inner]; norm_num
  have hratio : ⟪w 0, w 1⟫_ℝ / ‖w 0‖ ^ 2 = 3 / 5 := by
    rw [hin01, hnorm0_sq]; norm_num
  have hres_sq : ‖w 1 - (⟪w 0, w 1⟫_ℝ / ‖w 0‖ ^ 2) • w 0‖ ^ 2 = 64 / 75 := by
    rw [hratio, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      hw0, hw1, realDiskHardy_ker_inner, realDiskHardy_ker_inner,
      realDiskHardy_ker_inner, realDiskHardy_ker_inner]
    norm_num
  have hres_norm : ‖w 1 - (⟪w 0, w 1⟫_ℝ / ‖w 0‖ ^ 2) • w 0‖ = 8 / (5 * Real.sqrt 3) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hres_sq, Real.sqrt_div (by norm_num),
      show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (75 : ℝ) = 5 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  fin_cases k
  · change splineExPhiHat0 = realSeqGmtFun w 0
    rw [h0, hnorm0, hw0, splineExPhiHat0, inv_div]
  · change splineExPhiHat1 = realSeqGmtFun w 1
    rw [h1, hres_norm, inv_div, hratio, hw0, hw1, splineExPhiHat1,
      smul_sub, smul_smul, show 5 * Real.sqrt 3 / 8 * (3 / 5) = 3 * Real.sqrt 3 / 8 by ring]

private lemma realDiskHardy_scalarKer_linearIndependent {m : ℕ}
    {pts : Fin m → Ioo (-1 : ℝ) 1} (hpts : Function.Injective pts) :
    LinearIndependent ℝ (fun i : Fin m ↦ RKHS.scalarKer RealDiskHardy (pts i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let w : Fin m → ↥(Metric.ball (0 : ℂ) 1) := fun j ↦
    ⟨((pts j).1 : ℂ), by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact (pts j).2⟩
  have hw_inj : Function.Injective w := fun i j hij ↦
    hpts (Subtype.ext (Complex.ofReal_injective (congrArg Subtype.val hij)))
  let f : DiskHardy := ∑ j : Fin m, (c j : ℂ) • szegoKer (w j)
  let fReal : RealDiskHardy := ⟨f.val, realRational_mem_realDiskHardy c pts⟩
  have hfReal_eq : fReal = ∑ j : Fin m, c j • RKHS.scalarKer RealDiskHardy (pts j) := by
    apply RKHS.ext
    intro x
    have hf_eval : ∀ z : ↥(Metric.ball (0 : ℂ) 1),
        f z = ∑ j : Fin m, (c j : ℂ) * (1 - (pts j).1 * z.1)⁻¹ := fun z ↦ by
      rw [← RKHS.eval_apply z f]
      dsimp only [f]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, RKHS.eval_apply, ← scalarKer_diskHardy_eq,
        scalarKer_diskHardy_apply]
      have hstar : star (w j : ℂ) = ((pts j).1 : ℂ) := Complex.conj_ofReal _
      rw [hstar]
    let xBall : ↥(Metric.ball (0 : ℂ) 1) :=
      ⟨(x.1 : ℂ), by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact x.2⟩
    have hre_f : fReal x = (f xBall).re := rfl
    rw [hre_f, hf_eval xBall, Complex.re_sum]
    have hrhs : (∑ j : Fin m, c j • RKHS.scalarKer RealDiskHardy (pts j)) x =
        ∑ j : Fin m, c j * (1 - (pts j).1 * x.1)⁻¹ := by
      rw [← RKHS.eval_apply x _, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, RKHS.eval_apply, scalarKer_realDiskHardy_apply]
    rw [hrhs]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinv : ((1 - ((pts j).1 : ℂ) * (x.1 : ℂ))⁻¹ : ℂ) =
        (((1 - (pts j).1 * x.1)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hinv, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hc] at hfReal_eq
  have hf0 : f = 0 := by
    apply DiskHardy.ext
    exact congrArg RealDiskHardy.val hfReal_eq
  have hcz := Fintype.linearIndependent_iff.mp
    (szegoKer_linearIndependent hw_inj) (fun j ↦ (c j : ℂ)) hf0
  intro i
  exact Complex.ofReal_eq_zero.mp (hcz i)

/-- Transformed surrogate FOM `Ĝ = √5 φ̂_0 + (1/√2) φ̂_1 ∈ RealDiskHardy`
(`gmt_systems.tex:425`). -/
def splineExFomHat : RealDiskHardy :=
  Real.sqrt 5 • splineExPhiHat0 + (Real.sqrt 2)⁻¹ • splineExPhiHat1

theorem splineEx_weakSol_isometry (lamtilde0 : Ioo (0 : ℝ) 1)
    (hne1 : (lamtilde0 : ℝ) ≠ 1 / 4) (hne2 : (lamtilde0 : ℝ) ≠ 3 / 4) :
    let v : ℕ → TaylorSobolev.TaylorSobolevSpace 1 0 1 := extendTuple ![
      RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 0 1) ⟨1 / 4, unit1_pt_quarter⟩,
      RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 0 1) ⟨3 / 4, unit1_pt_threeQuarters⟩,
      RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 0 1)
        ⟨lamtilde0.1, Ioo_subset_Icc_self lamtilde0.2⟩] 0
    let w : ℕ → RealDiskHardy := extendTuple ![
      RKHS.scalarKer RealDiskHardy ⟨-1 / 2, unit1_negHalf_mem⟩,
      RKHS.scalarKer RealDiskHardy ⟨1 / 2, unit1_posHalf_mem⟩,
      RKHS.scalarKer RealDiskHardy ⟨splineExGamma lamtilde0.1, by
        dsimp [splineExGamma]; constructor <;> linarith [lamtilde0.2.1, lamtilde0.2.2]⟩] 0
    let Ghat_r : RealDiskHardy :=
      (Submodule.span ℝ {RKHS.scalarKer RealDiskHardy ⟨splineExGamma lamtilde0.1, by
        dsimp [splineExGamma]
        constructor <;> linarith [lamtilde0.2.1, lamtilde0.2.2]⟩}).starProjection
        splineExFomHat
    ∃ (hv : LinearIndependent ℝ (fun k : Fin 3 ↦ v k.1))
      (hw : LinearIndependent ℝ (fun k : Fin 3 ↦ w k.1))
      (hF : splineExFom ∈ Submodule.span ℝ (Set.range fun k : Fin 3 ↦ v k.1))
      (hFr : Ghat_r ∈ Submodule.span ℝ (Set.range fun k : Fin 3 ↦ w k.1)),
      (realGmtTransform v w 3 hv hw ⟨splineExFom, hF⟩ : RealDiskHardy) = splineExFomHat ∧
      ‖splineExFom - ((realGmtTransform v w 3 hv hw).symm ⟨Ghat_r, hFr⟩ :
          TaylorSobolev.TaylorSobolevSpace 1 0 1)‖ =
        ‖splineExFomHat - Ghat_r‖ := by
  intro v w Ghat_r
  let lamIcc : Fin 3 → Icc (0 : ℝ) 1 := ![
    ⟨1 / 4, unit1_pt_quarter⟩,
    ⟨3 / 4, unit1_pt_threeQuarters⟩,
    ⟨lamtilde0.1, Ioo_subset_Icc_self lamtilde0.2⟩]
  have hlamIcc_inj : Function.Injective lamIcc := by
    intro a b hab
    have hval := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b <;> dsimp [lamIcc] at hval
    · rfl
    · norm_num at hval
    · exact False.elim (hne1 hval.symm)
    · norm_num at hval
    · rfl
    · exact False.elim (hne2 hval.symm)
    · exact False.elim (hne1 hval)
    · exact False.elim (hne2 hval)
    · rfl
  have hv : LinearIndependent ℝ (fun k : Fin 3 ↦ v k.1) := by
    have heq : (fun k : Fin 3 ↦ v k.1) = fun k : Fin 3 ↦
        RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 0 1) (lamIcc k) := by
      ext k; fin_cases k <;> rfl
    rw [heq]
    exact taylorSobolev1_scalarKer_linearIndependent hlamIcc_inj
  let lamIoo : Fin 3 → Ioo (-1 : ℝ) 1 := ![
    ⟨-1 / 2, unit1_negHalf_mem⟩,
    ⟨1 / 2, unit1_posHalf_mem⟩,
    ⟨splineExGamma lamtilde0.1, by
      dsimp [splineExGamma]; constructor <;> linarith [lamtilde0.2.1, lamtilde0.2.2]⟩]
  have hlamIoo_inj : Function.Injective lamIoo := by
    intro a b hab
    have hval := congrArg Subtype.val hab
    have hne1' : splineExGamma lamtilde0.1 ≠ -1 / 2 := fun h ↦
      hne1 (by dsimp [splineExGamma] at h; linarith)
    have hne2' : splineExGamma lamtilde0.1 ≠ 1 / 2 := fun h ↦
      hne2 (by dsimp [splineExGamma] at h; linarith)
    fin_cases a <;> fin_cases b <;> dsimp [lamIoo] at hval
    · rfl
    · norm_num at hval
    · exact False.elim (hne1' hval.symm)
    · norm_num at hval
    · rfl
    · exact False.elim (hne2' hval.symm)
    · exact False.elim (hne1' hval)
    · exact False.elim (hne2' hval)
    · rfl
  have hw : LinearIndependent ℝ (fun k : Fin 3 ↦ w k.1) := by
    have heq : (fun k : Fin 3 ↦ w k.1) = fun k : Fin 3 ↦
        RKHS.scalarKer RealDiskHardy (lamIoo k) := by
      ext k; fin_cases k <;> rfl
    rw [heq]
    exact realDiskHardy_scalarKer_linearIndependent hlamIoo_inj
  let T := realGmtTransform v w 3 hv hw
  have hbasis_o : ∀ i : Fin 2, ![splineExPhi0, splineExPhi1] i = realSeqGmtFun v i.1 :=
    splineExPhi_eq_realSeqGmtFun_prefix v rfl rfl
  have hbasis_h : ∀ i : Fin 2, ![splineExPhiHat0, splineExPhiHat1] i = realSeqGmtFun w i.1 :=
    splineExPhiHat_eq_realSeqGmtFun_prefix w rfl rfl
  have hF : splineExFom ∈ Submodule.span ℝ (Set.range fun k : Fin 3 ↦ v k.1) := by
    rw [splineExFom]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨0, rfl⟩) (Submodule.subset_span ⟨1, rfl⟩)
  have hFr : Ghat_r ∈ Submodule.span ℝ (Set.range fun k : Fin 3 ↦ w k.1) := by
    refine Submodule.span_mono ?_ (Submodule.starProjection_apply_mem _ splineExFomHat)
    rintro _ rfl; exact ⟨2, rfl⟩
  have hTF : (T ⟨splineExFom, hF⟩ : RealDiskHardy) = splineExFomHat := by
    have h0'' : splineExPhi0 = realSeqGmtFun v 0 := hbasis_o 0
    have h1'' : splineExPhi1 = realSeqGmtFun v 1 := hbasis_o 1
    have hh0'' : splineExPhiHat0 = realSeqGmtFun w 0 := hbasis_h 0
    have hh1'' : splineExPhiHat1 = realSeqGmtFun w 1 := hbasis_h 1
    have hmem0 : realSeqGmtFun v 0 ∈ Submodule.span ℝ (Set.range fun k : Fin 3 ↦ v k.1) := by
      rw [← span_realSeqGmtFun_eq]; exact Submodule.subset_span ⟨0, rfl⟩
    have hmem1 : realSeqGmtFun v 1 ∈ Submodule.span ℝ (Set.range fun k : Fin 3 ↦ v k.1) := by
      rw [← span_realSeqGmtFun_eq]; exact Submodule.subset_span ⟨1, rfl⟩
    have hsub : (⟨splineExFom, hF⟩ : Submodule.span ℝ (Set.range fun k : Fin 3 ↦ v k.1)) =
        Real.sqrt 5 • ⟨realSeqGmtFun v 0, hmem0⟩ +
          (Real.sqrt 2)⁻¹ • ⟨realSeqGmtFun v 1, hmem1⟩ := by
      ext1
      change splineExFom = Real.sqrt 5 • realSeqGmtFun v 0 + (Real.sqrt 2)⁻¹ • realSeqGmtFun v 1
      rw [← h0'', ← h1'']
      exact splineExFom_expansion.2.2
    rw [hsub, map_add, map_smul, map_smul]
    simp only [Submodule.coe_add, SetLike.val_smul]
    have hT0 : (realGmtTransform v w 3 hv hw ⟨realSeqGmtFun v 0, hmem0⟩ : RealDiskHardy) =
        realSeqGmtFun w 0 :=
      realGmtTransform_apply_basis hv hw (0 : Fin 3) hmem0
    have hT1 : (realGmtTransform v w 3 hv hw ⟨realSeqGmtFun v 1, hmem1⟩ : RealDiskHardy) =
        realSeqGmtFun w 1 :=
      realGmtTransform_apply_basis hv hw (1 : Fin 3) hmem1
    dsimp only [T]
    rw [hT0, hT1, ← hh0'', ← hh1'', splineExFomHat]
  refine ⟨hv, hw, hF, hFr, hTF, ?_⟩
  change ‖(⟨splineExFom, hF⟩ : Submodule.span ℝ (Set.range fun k : Fin 3 ↦ v k.1)) -
      (realGmtTransform v w 3 hv hw).symm ⟨Ghat_r, hFr⟩‖ = _
  rw [← (realGmtTransform v w 3 hv hw).norm_map, LinearIsometryEquiv.map_sub,
    (realGmtTransform v w 3 hv hw).apply_symm_apply]
  change ‖(T ⟨splineExFom, hF⟩ : RealDiskHardy) - Ghat_r‖ = _
  rw [hTF]

end SplineMorExample

section ReLUAndEIM

/-- Componentwise ReLU activation on `ℝ^k` (`experiments.tex:646`). -/
def vecReLU {k : ℕ} (x : Fin k → ℝ) (i : Fin k) : ℝ := max (x i) 0

@[simp, grind =]
theorem vecReLU_apply {k : ℕ} (x : Fin k → ℝ) (i : Fin k) :
    vecReLU x i = max (x i) 0 := rfl

/-- Single hidden/output layer of a deep ReLU network with affine skip term `t c + b`
(`eq:reLUNet`, `experiments.tex:640-641`). -/
def reLUNetLayer {k_in k_out : ℕ} (A : Matrix (Fin k_out) (Fin k_in) ℝ)
    (b c : Fin k_in → ℝ) (prev : ℝ → Fin k_in → ℝ) (t : ℝ) : Fin k_out → ℝ :=
  A *ᵥ vecReLU (fun i ↦ prev t i + t * c i + b i)

/-- General multi-layer ReLU network hidden layers `F_{ℓ+1} : ℝ → ℝ^{dims (ℓ + 1)}`
(`eq:reLUNet`, `experiments.tex:637-643`): `F_1(t) = t A^{(1)} + b^{(1)}` and
`F_{ℓ+2}(t) = A^{(ℓ+2)} ReLU(F_{ℓ+1}(t) + t c^{(ℓ+2)} + b^{(ℓ+2)})`. -/
def reLUNetHidden (dims : ℕ → ℕ) (h0 : dims 0 = 1)
    (A : ∀ j : ℕ, Matrix (Fin (dims (j + 1))) (Fin (dims j)) ℝ)
    (b1 : Fin (dims 1) → ℝ)
    (b c : ∀ j : ℕ, Fin (dims (j + 1)) → ℝ) :
    (ℓ : ℕ) → ℝ → Fin (dims (ℓ + 1)) → ℝ
  | 0, t => fun i ↦ t * A 0 i ⟨0, h0 ▸ zero_lt_one⟩ + b1 i
  | ℓ + 1, t =>
    reLUNetLayer (A (ℓ + 1)) (b ℓ) (c ℓ) (reLUNetHidden dims h0 A b1 b c ℓ) t

/-- Scalar output of an `N`-layer feedforward ReLU network (`N ≥ 1`) with input dimension
`dims 0 = 1` and output dimension `dims N = 1` (`eq:reLUNet`). -/
def reLUNetEval (N : ℕ) [NeZero N] (dims : ℕ → ℕ) (h0 : dims 0 = 1)
    (A : ∀ j : ℕ, Matrix (Fin (dims (j + 1))) (Fin (dims j)) ℝ)
    (b1 : Fin (dims 1) → ℝ)
    (b c : ∀ j : ℕ, Fin (dims (j + 1)) → ℝ) (hN : dims N = 1) (t : ℝ) : ℝ :=
  reLUNetHidden dims h0 A b1 b c (N - 1) t
    ⟨0, by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne N)), hN]; exact zero_lt_one⟩

/-- Continuous piecewise-linear (CPL) spline representation `eq:CPL`
(`experiments.tex:656-658`). -/
def cplFun (q0 q1 : ℝ) {n : ℕ} (w lam : Fin n → ℝ) (t : ℝ) : ℝ :=
  q0 + q1 * t + ∑ k : Fin n, w k * max (t - lam k) 0

theorem cplFun_def (q0 q1 : ℝ) {n : ℕ} (w lam : Fin n → ℝ) (t : ℝ) :
    cplFun q0 q1 w lam t = q0 + q1 * t + ∑ k : Fin n, w k * max (t - lam k) 0 := rfl

/-- Exact decomposition `eq:kerNet` (`experiments.tex:677-694`): on `[Δ, T]` with knots
`lam k ∈ [Δ, T]`, every CPL function splits as `β_0 + β_1 t + G(t)` with
`G = ∑ k, (-w_k) ξ_{λ_k} ∈ TaylorSobolevSpace 1 Δ T`. -/
theorem cpl_eq_affine_add_taylorSobolev1 (Δ T : ℝ) [Fact (Δ < T)] (q0 q1 : ℝ) {n : ℕ}
    (w : Fin n → ℝ) (lam : Fin n → Icc Δ T) (t : Icc Δ T) :
    let β0 : ℝ := q0 + (1 - Δ) * ∑ k : Fin n, w k
    let β1 : ℝ := q1 + ∑ k : Fin n, w k
    let G : TaylorSobolev.TaylorSobolevSpace 1 Δ T :=
      ∑ k : Fin n, (-w k) • RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 Δ T) (lam k)
    cplFun q0 q1 w (fun k ↦ (lam k).1) t.1 = β0 + β1 * t.1 + G t := by
  intro β0 β1 G
  have hG_eval : G t = ∑ k : Fin n, (-w k) * (1 + min ((t : ℝ) - Δ) ((lam k : ℝ) - Δ)) := by
    rw [← RKHS.eval_apply t G]
    dsimp only [G]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, RKHS.eval_apply, scalarKer_taylorSobolev1_apply]
  have hmin_id : ∀ a b : ℝ, min a b = a - max (a - b) 0 := fun a b ↦ by
    rcases le_or_gt a b with hle | hlt
    · rw [min_eq_left hle, max_eq_right (sub_nonpos.mpr hle), sub_zero]
    · rw [min_eq_right hlt.le, max_eq_left (sub_nonneg.mpr hlt.le)]; ring
  rw [hG_eval, cplFun_def]
  simp_rw [hmin_id ((t : ℝ) - Δ) ((lam _ : ℝ) - Δ), sub_sub_sub_cancel_right]
  have hsplit : ∑ k : Fin n, (-w k) * (1 + ((t : ℝ) - Δ - max ((t : ℝ) - (lam k : ℝ)) 0)) =
      -((1 - Δ + (t : ℝ)) * ∑ k : Fin n, w k) +
        ∑ k : Fin n, w k * max ((t : ℝ) - (lam k : ℝ)) 0 := by
    simp_rw [show ∀ k : Fin n, (-w k) * (1 + ((t : ℝ) - Δ - max ((t : ℝ) - (lam k : ℝ)) 0)) =
        -(1 - Δ + (t : ℝ)) * w k + w k * max ((t : ℝ) - (lam k : ℝ)) 0 from fun _ ↦ by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [hsplit]
  dsimp only [β0, β1]
  ring

/-- Neuron importance pruning score `‖A^{(ℓ)}_{:, j}‖₂ · ‖(A^{(ℓ+1)}_{j, :})‖₂`
(`experiments.tex:712`). -/
def neuronPruneScore {k_prev k_curr k_next : ℕ}
    (A1 : Matrix (Fin k_curr) (Fin k_prev) ℝ)
    (A2 : Matrix (Fin k_next) (Fin k_curr) ℝ) (j : Fin k_curr) : ℝ :=
  Real.sqrt (∑ i : Fin k_prev, (A1 j i) ^ 2) * Real.sqrt (∑ i : Fin k_next, (A2 i j) ^ 2)

/-- Discrete grid mean squared error `(1/K) ∑_k (H(t_k) - H_r(t_k))^2` (`eq:relLsq`). -/
def gridMSE {K : ℕ} (t : Fin K → ℝ) (H Hr : ℝ → ℝ) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, (H (t k) - Hr (t k)) ^ 2

theorem gridMSE_def {K : ℕ} (t : Fin K → ℝ) (H Hr : ℝ → ℝ) :
    gridMSE t H Hr = (K : ℝ)⁻¹ * ∑ k : Fin K, (H (t k) - Hr (t k)) ^ 2 := rfl

/-- Logarithmic improvement metric relative to the EIM baseline (`experiments.tex:786-788`). -/
def eimLogImprovement (errMethod errEIM : ℝ) : ℝ :=
  Real.log errMethod / Real.log 10 - Real.log errEIM / Real.log 10

/-- Galerkin coefficient vector `c^{(j)} = (K^{(j)})⁻¹ g^{(j)}` in Algorithm `alg:eim`
(`experiments.tex:731-733`). -/
def kernelEIMCoeffs {Δ T : ℝ} [Fact (Δ < T)] {m : ℕ} (G : Icc Δ T → ℝ)
    (lam : Fin m → Icc Δ T) : Fin m → ℝ :=
  (Matrix.of fun i k : Fin m ↦
      RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 Δ T) (lam i) (lam k))⁻¹ *ᵥ
    (fun i : Fin m ↦ G (lam i))

/-- Linear kernel-slice expansion `∑ i, c_i ξ_{λ̃_i}` in `TaylorSobolevSpace 1 Δ T` (`alg:eim`). -/
def kernelEIMModel {Δ T : ℝ} [Fact (Δ < T)] {m : ℕ} (G : Icc Δ T → ℝ)
    (lam : Fin m → Icc Δ T) : TaylorSobolev.TaylorSobolevSpace 1 Δ T :=
  ∑ i : Fin m, kernelEIMCoeffs G lam i •
    RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 Δ T) (lam i)

/-- Exact interpolation property of the kernel-EIM step (`alg:eim` lines 8–10,
`experiments.tex:731-733`): whenever the selected knots `lam` are pairwise distinct, `G_{j+1}`
solves `K^{(j)} c^{(j)} = g^{(j)}` and satisfies `G_{j+1}(λ̃_i) = G(λ̃_i)` (`E_{j+1}(λ̃_i) = 0`)
for every selected knot `i`. -/
theorem kernelEIMModel_interp {Δ T : ℝ} [Fact (Δ < T)] {m : ℕ} (G : Icc Δ T → ℝ)
    {lam : Fin m → Icc Δ T} (hlam : Function.Injective lam) :
    (∀ i : Fin m, kernelEIMModel G lam (lam i) = G (lam i)) ∧
      (∀ i : Fin m, G (lam i) - kernelEIMModel G lam (lam i) = 0) := by
  let K : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i k : Fin m ↦
    RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 Δ T) (lam i) (lam k)
  have hK_pd : K.PosDef := taylorSobolev1_gramMatrix_posDef hlam
  have hK_unit : IsUnit K.det := hK_pd.det_pos.ne'.isUnit
  have hmul : K *ᵥ kernelEIMCoeffs G lam = fun i : Fin m ↦ G (lam i) := by
    change K *ᵥ (K⁻¹ *ᵥ fun i : Fin m ↦ G (lam i)) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv K hK_unit, Matrix.one_mulVec]
  have hinterp : ∀ i : Fin m, kernelEIMModel G lam (lam i) = G (lam i) := fun i ↦ by
    rw [← RKHS.eval_apply (lam i) (kernelEIMModel G lam)]
    rw [kernelEIMModel, map_sum]
    have hK_eq : ∑ k : Fin m,
        RKHS.eval (TaylorSobolev.TaylorSobolevSpace 1 Δ T) (lam i) (kernelEIMCoeffs G lam k •
          RKHS.scalarKer (TaylorSobolev.TaylorSobolevSpace 1 Δ T) (lam k)) =
        (K *ᵥ kernelEIMCoeffs G lam) i := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm, RKHS.eval_apply,
        real_scalarKer_symm (lam k) (lam i)]
      rfl
    rw [hK_eq, hmul]
  exact ⟨hinterp, fun i ↦ sub_eq_zero.mpr (hinterp i).symm⟩

end ReLUAndEIM

end Papers.arxiv_2610_28224
