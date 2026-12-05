module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyajyoti Achar, Md Hasan Ali Biswas,
   Ramesh Manna, "Characterization of Fourier transform of Hilbert space Valued functions",
   arXiv:2610.36957 (v1), https://arxiv.org/abs/2610.36957v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36957.ContinuousStep1

import PaperLib.Analysis.Distribution.TemperedSupport
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff

/-!
# Continuous Characterization Steps 2 and 3

This module formalizes Section 3 Step 2 (closure of constant distributions under `T'`) and
Step 3 (singleton point support of `T' (deltaCoord e x k)` and finite multi-index derivative
expansion) of `Fourier_Char.tex` (`arXiv:2610.36957v1`), valid for
every dimension `n : ℕ` (including `n = 0`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_36957.distTripleConv_constDist_tensorVec`: explicit evaluation of
  `(constDist v ⧆ (f • w)) ⊛ (g • u)`.
* `Papers.arxiv_2610_36957.step2_constDist_closed`: Step 2 constant-distribution closure.
* `Papers.arxiv_2610_36957.isOrthoTo_T'_iff`: `T'` preserves and reflects `IsOrthoTo · (e k)`.
* `Papers.arxiv_2610_36957.step3_delta_dsupport_singleton`,
  `Papers.arxiv_2610_36957.step3_delta_eq_sum`: Step 3 singleton point support and derivative
  expansion of `T' (δ_x^k)`.

## Source correspondence

* `Fourier_Char.tex` (arXiv:2610.36957v1):
  Section 3 Step 2 (`L569-645`) and Step 3 (`L658-706`).

## Formalization Notes

None in this module.
-/

public section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped BigOperators Convolution FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2610_36957

/-! ### Step 2: Closure of Constant Distributions -/

section Step2

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem scalarVecConv_tensorVec_right (ψ f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (w : H) :
    scalarVecConv ψ (reflectCLM _ H (tensorVec f w)) =
      tensorVec (scalarVecConv ψ (reflectCLM _ ℂ f)) w := by
  ext x
  let g := reflectCLM (EuclideanSpace ℝ (Fin n)) ℂ f
  have hint : Integrable (fun y ↦ ψ y • g (x - y)) :=
    (ψ.integrable.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 g)).mono'
      ((ψ.continuous.smul (g.continuous.comp
        (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ g _)
          (norm_nonneg _))
  have hEq : (fun y ↦ ψ y • (reflectCLM _ H (tensorVec f w)) (x - y)) =
      fun y ↦ (ContinuousLinearMap.toSpanSingleton ℂ w) (ψ y • g (x - y)) := by
    ext y; simp [g, reflectCLM_apply, tensorVec_apply, smul_smul]
  rw [scalarVecConv_apply, tensorVec_apply, scalarVecConv_apply, hEq,
    (ContinuousLinearMap.toSpanSingleton ℂ w).integral_comp_comm hint]
  rfl

private theorem distTripleConv_constDist_tensorVec_left (v w : H)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (q : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (constDist v) (tensorVec f w) q =
      constDist ((starRingEnd ℂ (inner ℂ v w * ∫ x, f x)) • ∫ y, q y) := by
  ext φ
  rw [distTripleConv_apply, scalarVecConv_tensorVec_right, constDist_tensorVec]
  let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) := hilbertConv φ (reflectCLM _ H q)
  have hconv_sc : (fun x : EuclideanSpace ℝ (Fin n) ↦ scalarVecConv ψ (reflectCLM _ ℂ f) x) =
      (ψ : EuclideanSpace ℝ (Fin n) → ℂ) ⋆[ContinuousLinearMap.mul ℝ ℂ] (reflectCLM _ ℂ f) := by
    ext x; rw [scalarVecConv_apply]; rfl
  rw [hconv_sc, MeasureTheory.integral_convolution (ContinuousLinearMap.mul ℝ ℂ)
    ψ.integrable (reflectCLM _ ℂ f).integrable]
  have hrf : ∫ x, reflectCLM _ ℂ f x = ∫ x, f x :=
    integral_neg_eq_self (μ := volume) (f : EuclideanSpace ℝ (Fin n) → ℂ)
  have hhil : ∫ y, ψ y = ∫ z, inner ℂ (∫ y, q y) (φ z) := by
    have hq_conv : (fun y : EuclideanSpace ℝ (Fin n) ↦ hilbertConv φ (reflectCLM _ H q) y) =
        (φ : EuclideanSpace ℝ (Fin n) → H) ⋆[bilinInnerRev H] (reflectCLM _ H q) := by
      ext y; rw [hilbertConv_apply]; rfl
    have hrq : ∫ y, reflectCLM _ H q y = ∫ y, q y :=
      integral_neg_eq_self (μ := volume) (q : EuclideanSpace ℝ (Fin n) → H)
    rw [hq_conv, MeasureTheory.integral_convolution (bilinInnerRev H) φ.integrable
      (reflectCLM _ H q).integrable, bilinInnerRev_apply, hrq]
    exact ((innerSL ℂ (∫ y, q y)).integral_comp_comm φ.integrable).symm
  change (∫ y, ψ y) * (∫ x, reflectCLM _ ℂ f x) * inner ℂ v w = _
  rw [hrf, hhil, constDist_apply]
  have hleft :
      (fun z ↦ inner ℂ ((starRingEnd ℂ (inner ℂ v w * ∫ x, f x)) • ∫ y, q y) (φ z)) =
        fun z ↦ (inner ℂ v w * ∫ x, f x) * inner ℂ (∫ y, q y) (φ z) := by
    ext z; simp [inner_smul_left]
  rw [hleft, integral_const_mul]; ring

/-- Explicit triple convolution formula `(constDist v ⧆ (f • w)) ⊛ (g • u)` (`L572`, `L614`,
`L645`, `L1303`). -/
theorem distTripleConv_constDist_tensorVec (v u w : H)
    (f g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    distTripleConv (constDist v) (tensorVec f w) (tensorVec g u) =
      constDist ((starRingEnd ℂ (inner ℂ v w * ∫ x, f x) * ∫ y, g y) • u) := by
  rw [distTripleConv_constDist_tensorVec_left,
    show (∫ y, (tensorVec g u : EuclideanSpace ℝ (Fin n) → H) y) = (∫ y, g y) • u from
      integral_smul_const (g : EuclideanSpace ℝ (Fin n) → ℂ) u, smul_smul]

/-- Step 2 (`L569-645`): `T'` maps every constant distribution `constDist u` to a constant
distribution `constDist v`, valid for all `n : ℕ`. -/
theorem step2_constDist_closed (e : HilbertBasis ℕ ℂ H)
    {T : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H)}
    {T' : SchwartzDual n H → SchwartzDual n H}
    (hext : ∀ f, T' (embedSchwartz f) = embedSchwartz (T f))
    (hconv : ∀ Λ g h, T' (distTripleConv Λ g h) = distTripleConv (T' Λ) (T g) (T h))
    (h_ortho : ∀ Λ k, IsOrthoTo Λ (e k) → IsOrthoTo (T' Λ) (e k))
    (h_const : ∀ k : ℕ, ∃ v : H, T' (constDist (e k)) = constDist v) (u : H) :
    ∃ v : H, T' (constDist u) = constDist v := by
  let f := stdGaussianScalar n
  have hid : distTripleConv (constDist (e 0)) (tensorVec f (e 0)) (tensorVec f u) =
      constDist u := by
    rw [distTripleConv_constDist_tensorVec, inner_basis_self, integral_stdGaussianScalar]; simp
  obtain ⟨v₀, hv₀⟩ := h_const 0
  let g₀ := innerProj (e 0) (T (tensorVec f (e 0)))
  have hTf_eq : T (tensorVec f (e 0)) = tensorVec g₀ (e 0) :=
    schwartz_eq_tensorVec_innerProj_of_isOrthoTo e fun l hl ↦ by
      rw [← hext]; exact h_ortho _ l (embedSchwartz_tensorVec_isOrthoTo e f hl)
  refine ⟨(starRingEnd ℂ (inner ℂ v₀ (e 0) * ∫ x, g₀ x)) • ∫ y, T (tensorVec f u) y, ?_⟩
  rw [← hid, hconv, hv₀, hTf_eq, distTripleConv_constDist_tensorVec_left]

end Step2

/-! ### Step 3: Singleton Point Support of `T' (deltaCoord e x k)` -/

section Step3

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Converse orthogonality preservation: `T'` preserves `IsOrthoTo · (e k)` iff it reflects it. -/
theorem isOrthoTo_T'_iff (e : HilbertBasis ℕ ℂ H)
    {T : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H)}
    {T' : SchwartzDual n H → SchwartzDual n H}
    (hT'_bij : Function.Bijective T')
    (hext : ∀ f, T' (embedSchwartz f) = embedSchwartz (T f))
    (hprod : ∀ Λ g h, T' (distTripleProd Λ g h) = distTripleProd (T' Λ) (T g) (T h))
    (h_ortho : ∀ Λ k, IsOrthoTo Λ (e k) → IsOrthoTo (T' Λ) (e k))
    (Λ : SchwartzDual n H) (k : ℕ) :
    IsOrthoTo (T' Λ) (e k) ↔ IsOrthoTo Λ (e k) := by
  refine ⟨fun hTΛ χ ↦ ?_, h_ortho Λ k⟩
  let φb : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let f_cut : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (φb x) ^ 2
  have hcut_cd : ContDiff ℝ (⊤ : ℕ∞) f_cut := φb.contDiff.pow 2
  have hcut_supp : HasCompactSupport f_cut :=
    φb.hasCompactSupport.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  have hcut1 : f_cut =ᶠ[𝓝 0] 1 := by
    filter_upwards [φb.eventuallyEq_one] with x hx; simp [f_cut, hx]
  have hseq (N : ℕ) : Λ (tensorVec (SchwartzMap.smulLeftCLM ℂ
      (fun x ↦ f_cut (((2 : ℝ) ^ N)⁻¹ • x)) χ) (e k)) = 0 := by
    have hc : ((2 : ℝ) ^ N)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    let ψ := realToSchwartz (φb.hasCompactSupport.comp_smul hc)
      (φb.contDiff.comp (contDiff_const_smul _))
    let v : 𝓢(EuclideanSpace ℝ (Fin n), H) := tensorVec ψ (e k)
    have hTv_eq : T v = tensorVec (innerProj (e k) (T v)) (e k) :=
      schwartz_eq_tensorVec_innerProj_of_isOrthoTo e fun l hl ↦ by
        rw [← hext]; exact h_ortho _ l (embedSchwartz_tensorVec_isOrthoTo e ψ hl)
    have hTp0 : T' (distTripleProd Λ v v) = T' 0 := by
      rw [hprod, t_zero_dist e h_ortho]; ext f
      rw [distTripleProd_apply, hTv_eq, zero_apply]
      have harg : scalarVecMul
          (hilbertProd f (reflectCLM _ H (tensorVec (innerProj (e k) (T v)) (e k))))
          (reflectCLM _ H (tensorVec (innerProj (e k) (T v)) (e k))) =
          tensorVec (scalarVecMul
            (hilbertProd f (reflectCLM _ H (tensorVec (innerProj (e k) (T v)) (e k))))
            (reflectCLM _ ℂ (innerProj (e k) (T v)))) (e k) := by
        ext x; simp [scalarVecMul_apply, reflectCLM_apply, tensorVec_apply, smul_smul]
      rw [harg]; exact hTΛ _
    have hp0 := congrArg (fun Δ : SchwartzDual n H ↦ Δ (tensorVec χ (e k)))
      (hT'_bij.injective hTp0)
    have htg : (fun x ↦ f_cut (((2 : ℝ) ^ N)⁻¹ • x)).HasTemperateGrowth :=
      (hcut_supp.comp_smul hc).hasTemperateGrowth (hcut_cd.comp (contDiff_const_smul _))
    have hsc :
        scalarVecMul (hilbertProd (tensorVec χ (e k)) (reflectCLM _ H v)) (reflectCLM _ H v) =
          tensorVec (SchwartzMap.smulLeftCLM ℂ
            (fun x ↦ f_cut (((2 : ℝ) ^ N)⁻¹ • x)) χ) (e k) := by
      ext x
      simp only [scalarVecMul_apply, hilbertProd_apply, reflectCLM_apply, neg_neg, v, ψ,
        tensorVec_apply, realToSchwartz_apply, SchwartzMap.smulLeftCLM_apply_apply htg,
        smul_neg, φb.neg, inner_smul_left, inner_smul_right, inner_basis_self, mul_one,
        Complex.conj_ofReal, smul_smul]
      congr 1; simp [f_cut, Algebra.smul_def, sq]; ring
    simpa [distTripleProd_apply, hsc] using hp0
  have htend := (Λ.continuous.comp (tensorVecCLM n (e k)).continuous).continuousAt.tendsto.comp
    ((SchwartzMap.tendsto_smulLeftCLM_comp_smul hcut_cd hcut_supp hcut1 χ).comp
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))))
  exact tendsto_nhds_unique htend
    (by simpa only [Function.comp_def, tensorVecCLM_apply, hseq] using
      tendsto_const_nhds (x := (0 : ℂ)) (f := (atTop : Filter ℕ)))

/-- Step 3 (`L658-698`): for every `x` and `k`, `dsupport (T' (deltaCoord e x k))` is a
singleton `{y}`, independent of `k`. -/
theorem step3_delta_dsupport_singleton (e : HilbertBasis ℕ ℂ H)
    {T : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H)}
    {T' : SchwartzDual n H → SchwartzDual n H}
    (hT_bij : Function.Bijective T) (hT'_bij : Function.Bijective T')
    (hext : ∀ f, T' (embedSchwartz f) = embedSchwartz (T f))
    (hprod : ∀ Λ g h, T' (distTripleProd Λ g h) = distTripleProd (T' Λ) (T g) (T h))
    (h_ortho : ∀ Λ k, IsOrthoTo Λ (e k) → IsOrthoTo (T' Λ) (e k))
    (h_refl : ∀ f, T (reflectCLM _ H f) = reflectCLM _ H (T f)) :
    (∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      ∃! y : EuclideanSpace ℝ (Fin n), Distribution.dsupport ⇑(T' (deltaCoord e x k)) = {y}) ∧
    ∀ (k l : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      Distribution.dsupport ⇑(T' (deltaCoord e x k)) =
        Distribution.dsupport ⇑(T' (deltaCoord e x l)) := by
  have hT'0 : T' 0 = 0 := t_zero_dist e h_ortho
  have hT0 : T 0 = 0 := embedSchwartz_injective (by rw [← hext, embedSchwartz_zero, hT'0])
  have hne0 (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) : T' (deltaCoord e x k) ≠ 0 := fun h0 ↦ by
    have hev := congrArg (fun Λ : SchwartzDual n H ↦ Λ (tensorVec (stdGaussianScalar n) (e k)))
      (hT'_bij.injective (h0.trans hT'0.symm))
    simp only [deltaCoord_apply, zero_apply, tensorVec_apply, inner_smul_right, inner_basis_self,
      mul_one] at hev
    exact stdGaussianScalar_ne_zero n x hev
  have h_orth (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
      ∀ l ≠ k, IsOrthoTo (T' (deltaCoord e x k)) (e l) := fun l hl ↦
    h_ortho _ l (isOrthoTo_deltaCoord e x hl)
  have hdsupp_eq (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
      Distribution.dsupport ⇑(T' (deltaCoord e x k)) =
        Distribution.dsupport ⇑((T' (deltaCoord e x k)).comp (tensorVecCLM n (e k))) :=
    dsupport_eq_dsupport_proj_of_isOrthoTo e (h_orth k x)
  have hnonempty (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
      (Distribution.dsupport ⇑(T' (deltaCoord e x k))).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; intro hemp
    let Ts : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
      ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) _ ℂ
        ((T' (deltaCoord e x k)).comp (tensorVecCLM n (e k)))
    have hemp' : Distribution.dsupport Ts = ∅ := by
      change Distribution.dsupport ⇑((T' (deltaCoord e x k)).comp (tensorVecCLM n (e k))) = ∅
      rwa [← hdsupp_eq k x]
    have hTs0 : Ts = 0 := (TemperedDistribution.dsupport_eq_empty_iff Ts).mp hemp'
    apply hne0 k x; ext φ; rw [apply_eq_apply_proj_of_isOrthoTo e (h_orth k x) φ]
    exact congrArg (fun S : 𝓢'(EuclideanSpace ℝ (Fin n), ℂ) ↦ S (innerProj (e k) φ)) hTs0
  have huniq_pts (k l : ℕ) (x y z : EuclideanSpace ℝ (Fin n))
      (hy : y ∈ Distribution.dsupport ⇑(T' (deltaCoord e x k)))
      (hz : z ∈ Distribution.dsupport ⇑(T' (deltaCoord e x l))) : y = z := by
    by_contra hyz
    have hr : 0 < dist y z / 2 := half_pos (dist_pos.mpr hyz)
    let Uy := Metric.ball y (dist y z / 2)
    let Uz := Metric.ball z (dist y z / 2)
    have hdisj : Disjoint Uy Uz := Metric.ball_disjoint_ball (by linarith)
    rw [hdsupp_eq k x] at hy; rw [hdsupp_eq l x] at hz
    obtain ⟨Gy, hGy_supp, hGy_ne⟩ :=
      (Distribution.mem_dsupport_iff_forall_exists_ne y).mp hy Uy (Metric.mem_ball_self hr)
        Metric.isOpen_ball
    obtain ⟨Gz, hGz_supp, hGz_ne⟩ :=
      (Distribution.mem_dsupport_iff_forall_exists_ne z).mp hz Uz (Metric.mem_ball_self hr)
        Metric.isOpen_ball
    let by_ : ContDiffBump y := ⟨dist y z / 2, dist y z, hr, half_lt_self (dist_pos.mpr hyz)⟩
    let bz_ : ContDiffBump z := ⟨dist y z / 2, dist y z, hr, half_lt_self (dist_pos.mpr hyz)⟩
    have hprod_ne (m : ℕ) (p₀ : EuclideanSpace ℝ (Fin n))
        (G₀ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (b₀ : ContDiffBump p₀)
        (hb₀_one : ∀ t ∈ Metric.ball p₀ (dist y z / 2), b₀ t = 1)
        (hG_supp : tsupport (G₀ : EuclideanSpace ℝ (Fin n) → ℂ) ⊆ Metric.ball p₀ (dist y z / 2))
        (hG_ne : T' (deltaCoord e x m) (tensorVec G₀ (e m)) ≠ 0) :
        ∃ f₀, T f₀ = reflectCLM _ H (tensorVec G₀ (e m)) ∧ inner ℂ (e m) (f₀ (-x)) ≠ 0 := by
      let g₀ := tensorVec G₀ (e m)
      let k₀ := tensorVec (bumpSchwartz b₀) (e m)
      have hrec : scalarVecMul (hilbertProd k₀ (reflectCLM _ H k₀))
          (reflectCLM _ H (reflectCLM _ H g₀)) = g₀ := by
        rw [reflectCLM_reflectCLM]; ext t
        by_cases ht : t ∈ tsupport (G₀ : EuclideanSpace ℝ (Fin n) → ℂ)
        · simp [scalarVecMul_apply, hilbertProd_apply, k₀, g₀, tensorVec_apply,
            bumpSchwartz_apply, hb₀_one t (hG_supp ht), e.orthonormal.1]
        · simp [scalarVecMul_apply, g₀, tensorVec_apply, image_eq_zero_of_notMem_tsupport ht]
      have hTp_ne : distTripleProd (T' (deltaCoord e x m)) (reflectCLM _ H g₀) k₀ ≠ 0 :=
        fun h0 ↦ by
          have hev := congrArg (fun Λ : SchwartzDual n H ↦ Λ k₀) h0
          rw [distTripleProd_apply, hrec, zero_apply] at hev; exact hG_ne hev
      obtain ⟨f₀, hf₀⟩ := hT_bij.surjective (reflectCLM _ H g₀)
      obtain ⟨h₀, hh₀⟩ := hT_bij.surjective k₀
      have hp_ne : distTripleProd (deltaCoord e x m) f₀ h₀ ≠ 0 := fun h0 ↦
        hTp_ne (by rw [← hf₀, ← hh₀, ← hprod, h0, hT'0])
      obtain ⟨ψ, hψ⟩ : ∃ ψ, distTripleProd (deltaCoord e x m) f₀ h₀ ψ ≠ 0 := by
        by_contra hall; push Not at hall; exact hp_ne (by ext ψ; exact hall ψ)
      rw [distTripleProd_apply, deltaCoord_apply, scalarVecMul_apply, reflectCLM_apply,
        inner_smul_right] at hψ
      exact ⟨f₀, hf₀, right_ne_zero_of_mul hψ⟩
    obtain ⟨fy, hfy, hfy_ne⟩ := hprod_ne k y Gy by_
      (fun t ht ↦ by_.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)) hGy_supp hGy_ne
    obtain ⟨fz, hfz, hfz_ne⟩ := hprod_ne l z Gz bz_
      (fun t ht ↦ bz_.one_of_mem_closedBall (Metric.ball_subset_closedBall ht)) hGz_supp hGz_ne
    let a₁ := tensorVec (stdGaussianScalar n) (e k)
    let p := scalarVecMul (hilbertProd fy (reflectCLM _ H a₁)) fz
    have hp_ne : p ≠ 0 := fun hp0 ↦ by
      have hev :=
        congrArg (fun f : 𝓢(EuclideanSpace ℝ (Fin n), H) ↦ inner ℂ (e l) (f (-x))) hp0
      simp only [p, scalarVecMul_apply, hilbertProd_apply, reflectCLM_apply, neg_neg, a₁,
        tensorVec_apply, inner_smul_right, inner_smul_left, zero_apply, inner_zero_right,
        mul_eq_zero] at hev
      rcases hev with (h | h) | h
      · exact stdGaussianScalar_ne_zero n (-x) (by simpa using h)
      · exact hfy_ne h
      · exact hfz_ne h
    have hTp_eq : T p = scalarVecMul (hilbertProd (reflectCLM _ H (tensorVec Gy (e k)))
        (reflectCLM _ H (T a₁))) (reflectCLM _ H (tensorVec Gz (e l))) := by
      apply embedSchwartz_injective
      have hTdp := congrArg T' (distTripleProd_embedSchwartz fy (reflectCLM _ H a₁) fz)
      rw [hprod, hext, hext, hfy, hfz, h_refl, distTripleProd_embedSchwartz] at hTdp
      exact hTdp.symm
    have hTp0 : T p = 0 := by
      ext t; rw [hTp_eq, scalarVecMul_apply, hilbertProd_apply, reflectCLM_apply, reflectCLM_apply]
      by_cases ht : -t ∈ Uy
      · have hG0 : Gz (-t) = 0 := image_eq_zero_of_notMem_tsupport
          (fun hmem ↦ hdisj.notMem_of_mem_left ht (hGz_supp hmem))
        simp [tensorVec_apply, hG0]
      · have hG0 : Gy (-t) = 0 := image_eq_zero_of_notMem_tsupport (fun hmem ↦ ht (hGy_supp hmem))
        simp [tensorVec_apply, hG0]
    exact hp_ne (hT_bij.injective (hTp0.trans hT0.symm))
  refine ⟨fun k x ↦ ?_, fun k l x ↦ ?_⟩
  · obtain ⟨y, hy⟩ := hnonempty k x
    refine ⟨y, ?_, fun y' hy' ↦ huniq_pts k k x y' y (hy'.symm ▸ Set.mem_singleton y') hy⟩
    ext z; exact ⟨fun hz ↦ Set.mem_singleton_iff.mpr (huniq_pts k k x z y hz hy),
      fun hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hy⟩
  · obtain ⟨y, hy⟩ := hnonempty k x
    obtain ⟨z, hz⟩ := hnonempty l x
    ext w; exact ⟨fun hw ↦ (huniq_pts k l x w z hw hz).symm ▸ hz,
      fun hw ↦ (huniq_pts l k x w y hw hy).symm ▸ hy⟩

/-- Step 3 derivative expansion (`L699-706`): each `T' (deltaCoord e x k)` is a finite linear
combination of `distMultiDeriv α (deltaCoord e (u x) k)`. -/
theorem step3_delta_eq_sum (e : HilbertBasis ℕ ℂ H)
    {T : 𝓢(EuclideanSpace ℝ (Fin n), H) → 𝓢(EuclideanSpace ℝ (Fin n), H)}
    {T' : SchwartzDual n H → SchwartzDual n H}
    (hT_bij : Function.Bijective T) (hT'_bij : Function.Bijective T')
    (hext : ∀ f, T' (embedSchwartz f) = embedSchwartz (T f))
    (hprod : ∀ Λ g h, T' (distTripleProd Λ g h) = distTripleProd (T' Λ) (T g) (T h))
    (h_ortho : ∀ Λ k, IsOrthoTo Λ (e k) → IsOrthoTo (T' Λ) (e k))
    (h_refl : ∀ f, T (reflectCLM _ H f) = reflectCLM _ H (T f)) :
    ∃ u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      (∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)),
        Distribution.dsupport ⇑(T' (deltaCoord e x k)) = {u x}) ∧
      ∀ (k : ℕ) (x : EuclideanSpace ℝ (Fin n)),
        ∃ (s : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℂ),
          T' (deltaCoord e x k) = ∑ α ∈ s, c α • distMultiDeriv α (deltaCoord e (u x) k) := by
  obtain ⟨huniq, hindep⟩ :=
    step3_delta_dsupport_singleton e hT_bij hT'_bij hext hprod h_ortho h_refl
  let u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ Classical.choose (huniq 0 x)
  have hu_spec (k : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
      Distribution.dsupport ⇑(T' (deltaCoord e x k)) = {u x} := by
    rw [hindep k 0 x]; exact (Classical.choose_spec (huniq 0 x)).1
  exact ⟨u, hu_spec, fun k x ↦ exists_eq_sum_distMultiDeriv_deltaCoord_of_dsupport_subset e
    (hu_spec k x).subset fun l hl ↦ h_ortho _ l (isOrthoTo_deltaCoord e x hl)⟩

end Step3

end Papers.arxiv_2610_36957
