module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Luo, "New inequalities for eigenvalues
   of the Dirichlet Laplacian on the hyperbolic space", arXiv:2604.20343,
   https://arxiv.org/abs/2604.20343. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.DirichletBuckling
public import Papers.arxiv_2604_20343.ChengYang
public import Papers.arxiv_2604_20343.Conformal

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Hyperbolic Upper-Half-Space Frame Operators on `SobolevH10`

Constructs the bounded $L^2$ orthonormal-frame derivative operators `uhsFrameHorizLp`
($w \mapsto x_n \partial_p w$) and `uhsFrameVertLp` ($w \mapsto x_n \partial_n w$) on
`TauCeti.Manifold.SobolevH10` over domains in `TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m))`,
establishes the Parseval Dirichlet-energy decomposition, and specializes `gradNormMul` and
`chengYangDiv` to the test functions `coordFun`, `logHeightFun`, and `arsinhRatioFun`.

## Main declarations

* `uhsFrameCompLp`, `uhsFrameHorizLp`, `uhsFrameVertLp`: bounded $L^2$ frame derivative
  operators on `SobolevH10`.
* `uhsFrameCompLp_ae_eq_zero_of_notMem`: vanishing almost everywhere outside `Ω`.
* `dirichletForm_eq_sum_norm_sq_uhsFrame`: Parseval identity for `SobolevH10.dirichletForm`.
* `norm_sq_gradNormMul_coordFun_eq`, `norm_sq_chengYangDiv_coordFun_le`: bounds for `f_p = x_p`.
* `norm_sq_gradNormMul_logHeightFun_eq`, `norm_sq_chengYangDiv_logHeightFun_eq`: exact
  identities for `f_n = \ln x_n`.
* `norm_sq_gradNormMul_arsinhRatioFun_eq`, `norm_sq_chengYangDiv_arsinhRatioFun_eq`: exact
  identities for `f_p = \mathrm{arsinh}(x_p / x_n)`.

## Source correspondence

* Supports the proof of Theorem 1 (`\ref{main thm1}`, `L169–209`) and Theorem 2 (`\ref{main thm2}`,
  `L213–291`) of `arXiv:2604.20343`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TopologicalSpace TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

namespace Papers.arxiv_2604_20343

section UHSFrameSection

section FrameDefs

variable (m : ℕ)

local notation "Em" => EuclideanSpace ℝ (Fin m)
local notation "Pm" => WithLp 2 (Em × ℝ)
local notation "Jm" => 𝓘(ℝ, Pm)

private lemma continuous_inner_uhsFrame_mgradient (i : Fin m ⊕ Unit)
    {u : TauCeti.UpperHalfSpace Em → ℝ} (hu : ContMDiff Jm 𝓘(ℝ) 1 u) :
    Continuous (fun x : TauCeti.UpperHalfSpace Em ↦
      inner ℝ (uhsFrame m x i) (mgradient Jm u x)) := by
  cases i with
  | inl p =>
    have heq : (fun x : TauCeti.UpperHalfSpace Em ↦
          inner ℝ (uhsFrame m x (Sum.inl p)) (mgradient Jm u x)) =
        fun x ↦ (TauCeti.UpperHalfSpace.height x)⁻¹ *
          inner ℝ (mgradient Jm (coordFun m p) x) (mgradient Jm u x) := by
      ext x
      rw [inner_mgradient_coordFun]
      have hpos : TauCeti.UpperHalfSpace.height x ≠ 0 :=
        (TauCeti.UpperHalfSpace.height_pos x).ne'
      field_simp [hpos]
    rw [heq]
    refine (Continuous.inv₀ contMDiff_height.continuous fun x ↦
      (TauCeti.UpperHalfSpace.height_pos x).ne').mul ?_
    exact continuous_inner_mgradient ((contMDiff_coordFun m p).of_le (by simp)) hu
  | inr v =>
    cases v
    have heq : (fun x : TauCeti.UpperHalfSpace Em ↦
          inner ℝ (uhsFrame m x (Sum.inr ())) (mgradient Jm u x)) =
        fun x ↦ inner ℝ (mgradient Jm (logHeightFun m) x) (mgradient Jm u x) := by
      ext x
      exact (inner_mgradient_logHeightFun m x).symm
    rw [heq]
    exact continuous_inner_mgradient ((contMDiff_logHeightFun m).of_le (by simp)) hu

variable [MeasurableSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))]
  [BorelSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))]

private lemma memLp_uhsFrameComp {Ω : Opens (TauCeti.UpperHalfSpace Em)} (i : Fin m ⊕ Unit)
    (φ : SmoothCompactSupport Jm Ω) :
    MemLp (fun x ↦ inner ℝ (uhsFrame m x i) (mgradient Jm (φ : TauCeti.UpperHalfSpace Em → ℝ) x))
      2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
  (continuous_inner_uhsFrame_mgradient m i (φ.contMDiff.of_le (by simp))
    ).memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact fun x hx ↦ by
      by_contra hnot
      exact hx (by simp [mgradient_eq_zero_of_notMem_tsupport Jm hnot]))

private def preUHSFrameCompLinear (Ω : Opens (TauCeti.UpperHalfSpace Em)) (i : Fin m ⊕ Unit) :
    PreSobolevH10 Jm Ω →ₗ[ℝ] Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) where
  toFun u :=
    let φ := PreSobolevH10.ofPre u
    (memLp_uhsFrameComp m i φ).toLp _
  map_add' u₁ u₂ := by
    let φ₁ := PreSobolevH10.ofPre u₁
    let φ₂ := PreSobolevH10.ofPre u₂
    have hcoe : ((PreSobolevH10.ofPre (u₁ + u₂) : SmoothCompactSupport Jm Ω) :
          TauCeti.UpperHalfSpace Em → ℝ) =
        (φ₁ : TauCeti.UpperHalfSpace Em → ℝ) + (φ₂ : TauCeti.UpperHalfSpace Em → ℝ) := by
      rw [map_add, SmoothCompactSupport.coe_add]
    have hm : mgradient Jm ((PreSobolevH10.ofPre (u₁ + u₂) : SmoothCompactSupport Jm Ω) :
          TauCeti.UpperHalfSpace Em → ℝ) =
        mgradient Jm (φ₁ : TauCeti.UpperHalfSpace Em → ℝ) +
          mgradient Jm (φ₂ : TauCeti.UpperHalfSpace Em → ℝ) := by
      rw [hcoe]
      exact mgradient_add ((φ₁.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)
        ((φ₂.contMDiff.of_le (by simp)).mdifferentiable one_ne_zero)
    apply Lp.ext
    filter_upwards [(memLp_uhsFrameComp m i (PreSobolevH10.ofPre (u₁ + u₂))).coeFn_toLp,
      Lp.coeFn_add ((memLp_uhsFrameComp m i φ₁).toLp _) ((memLp_uhsFrameComp m i φ₂).toLp _),
      (memLp_uhsFrameComp m i φ₁).coeFn_toLp,
      (memLp_uhsFrameComp m i φ₂).coeFn_toLp] with x h1 h2 h3 h4
    have hlin : inner ℝ (uhsFrame m x i)
          (mgradient Jm ((PreSobolevH10.ofPre (u₁ + u₂) : SmoothCompactSupport Jm Ω) :
            TauCeti.UpperHalfSpace Em → ℝ) x) =
        inner ℝ (uhsFrame m x i) (mgradient Jm (φ₁ : TauCeti.UpperHalfSpace Em → ℝ) x) +
          inner ℝ (uhsFrame m x i) (mgradient Jm (φ₂ : TauCeti.UpperHalfSpace Em → ℝ) x) := by
      rw [hm, Pi.add_apply, inner_add_right]
    exact h1.trans (hlin.trans (by rw [h2, Pi.add_apply, h3, h4]))
  map_smul' c u := by
    let φ := PreSobolevH10.ofPre u
    have hcoe : ((PreSobolevH10.ofPre (c • u) : SmoothCompactSupport Jm Ω) :
          TauCeti.UpperHalfSpace Em → ℝ) =
        c • (φ : TauCeti.UpperHalfSpace Em → ℝ) := by
      rw [map_smul, SmoothCompactSupport.coe_smul]
    have hm : mgradient Jm ((PreSobolevH10.ofPre (c • u) : SmoothCompactSupport Jm Ω) :
          TauCeti.UpperHalfSpace Em → ℝ) =
        c • mgradient Jm (φ : TauCeti.UpperHalfSpace Em → ℝ) := by
      rw [hcoe, mgradient_smul]
    apply Lp.ext
    filter_upwards [(memLp_uhsFrameComp m i (PreSobolevH10.ofPre (c • u))).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_uhsFrameComp m i φ).toLp _),
      (memLp_uhsFrameComp m i φ).coeFn_toLp] with x h1 h2 h3
    have hlin : inner ℝ (uhsFrame m x i)
          (mgradient Jm ((PreSobolevH10.ofPre (c • u) : SmoothCompactSupport Jm Ω) :
            TauCeti.UpperHalfSpace Em → ℝ) x) =
        c * inner ℝ (uhsFrame m x i) (mgradient Jm (φ : TauCeti.UpperHalfSpace Em → ℝ) x) := by
      rw [hm, Pi.smul_apply, real_inner_smul_right]
    simp only [RingHom.id_apply]
    exact h1.trans (hlin.trans (by rw [h2, Pi.smul_apply, smul_eq_mul, h3]))

/-- Bounded $L^2$ orthonormal-frame derivative operator `w ↦ ⟪uhsFrame m x i, ∇w x⟫` on
`SobolevH10 Jm Ω`. -/
def uhsFrameCompLp (Ω : Opens (TauCeti.UpperHalfSpace Em)) (i : Fin m ⊕ Unit) :
    SobolevH10 Jm Ω →L[ℝ] Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
  (LinearMap.mkContinuous (preUHSFrameCompLinear m Ω i) 1 fun u ↦ by
    let φ := PreSobolevH10.ofPre u
    have hpt : ∀ x, ‖inner ℝ (uhsFrame m x i)
          (mgradient Jm (φ : TauCeti.UpperHalfSpace Em → ℝ) x)‖ ^ 2 ≤
        ‖mgradient Jm (φ : TauCeti.UpperHalfSpace Em → ℝ) x‖ ^ 2 := fun x ↦ by
      have hcs := abs_real_inner_le_norm (uhsFrame m x i)
        (mgradient Jm (φ : TauCeti.UpperHalfSpace Em → ℝ) x)
      rw [(uhsFrame m x).orthonormal.norm_eq_one i, one_mul, ← Real.norm_eq_abs] at hcs
      exact pow_le_pow_left₀ (norm_nonneg _) hcs 2
    have hi1 : Integrable (fun x ↦ ‖inner ℝ (uhsFrame m x i)
          (mgradient Jm (φ : TauCeti.UpperHalfSpace Em → ℝ) x)‖ ^ 2)
        (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
      (memLp_uhsFrameComp m i φ).norm.integrable_sq
    have hi2 : Integrable (fun x ↦ ‖mgradient Jm (φ : TauCeti.UpperHalfSpace Em → ℝ) x‖ ^ 2)
        (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
      (integrable_inner_mgradient_smoothCompact Jm φ φ).congr
        (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq _)
    have hsq_u : ∫ x, ‖mgradient Jm (φ : TauCeti.UpperHalfSpace Em → ℝ) x‖ ^ 2
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) ≤ ‖u‖ ^ 2 := by
      have hdin : ‖u‖ ^ 2 = massBilinForm Jm Ω φ φ + dirichletBilinForm Jm Ω φ φ := by
        rw [← real_inner_self_eq_norm_sq, ← PreSobolevH10.toPre_ofPre u, PreSobolevH10.inner_toPre]
      have hd_eq : dirichletBilinForm Jm Ω φ φ =
          ∫ x, ‖mgradient Jm (φ : TauCeti.UpperHalfSpace Em → ℝ) x‖ ^ 2
            ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) := by
        rw [dirichletBilinForm_apply]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq _)
      linarith [massBilinForm_self_nonneg Ω φ]
    have hsq : ‖preUHSFrameCompLinear m Ω i u‖ ^ 2 ≤ (1 * ‖u‖) ^ 2 := by
      change ‖(memLp_uhsFrameComp m i φ).toLp _‖ ^ 2 ≤ _
      rw [(memLp_uhsFrameComp m i φ).norm_toLp_sq, one_mul]
      exact (integral_mono hi1 hi2 hpt).trans hsq_u
    exact (sq_le_sq₀ (norm_nonneg (preUHSFrameCompLinear m Ω i u))
      (mul_nonneg zero_le_one (norm_nonneg u))).mp hsq).fromCompletion

/-- Horizontal orthonormal-frame derivative operator `w ↦ ⟪uhsFrame m x (inl p), ∇w x⟫`. -/
def uhsFrameHorizLp (Ω : Opens (TauCeti.UpperHalfSpace Em)) (p : Fin m) :
    SobolevH10 Jm Ω →L[ℝ] Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
  uhsFrameCompLp m Ω (Sum.inl p)

/-- Vertical orthonormal-frame derivative operator `w ↦ ⟪uhsFrame m x (inr ()), ∇w x⟫`. -/
def uhsFrameVertLp (Ω : Opens (TauCeti.UpperHalfSpace Em)) :
    SobolevH10 Jm Ω →L[ℝ] Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
  uhsFrameCompLp m Ω (Sum.inr ())

end FrameDefs

variable {m : ℕ}

local notation "Em" => EuclideanSpace ℝ (Fin m)
local notation "Pm" => WithLp 2 (Em × ℝ)
local notation "Jm" => 𝓘(ℝ, Pm)

theorem uhsFrameCompLp_ofSmoothCompact_ae_eq (Ω : Opens (TauCeti.UpperHalfSpace Em))
    [MeasurableSpace (TauCeti.UpperHalfSpace Em)] [BorelSpace (TauCeti.UpperHalfSpace Em)]
    (i : Fin m ⊕ Unit) (φ : SmoothCompactSupport Jm Ω) :
    uhsFrameCompLp m Ω i (SobolevH10.ofSmoothCompact φ) =ᵐ[riemannianVolume Jm
        (TauCeti.UpperHalfSpace Em)]
      fun x ↦ inner ℝ (uhsFrame m x i)
        (mgradient Jm (φ : TauCeti.UpperHalfSpace Em → ℝ) x) := by
  rw [uhsFrameCompLp, SobolevH10.ofSmoothCompact_apply,
    ContinuousLinearMap.fromCompletion_apply_coe, LinearMap.mkContinuous_apply]
  dsimp only [preUHSFrameCompLinear, LinearMap.coe_mk, AddHom.coe_mk]
  rw [PreSobolevH10.ofPre_toPre]
  exact (memLp_uhsFrameComp m i φ).coeFn_toLp

theorem uhsFrameCompLp_ae_eq_zero_of_notMem (Ω : Opens (TauCeti.UpperHalfSpace Em))
    [MeasurableSpace (TauCeti.UpperHalfSpace Em)] [BorelSpace (TauCeti.UpperHalfSpace Em)]
    (i : Fin m ⊕ Unit) (w : SobolevH10 Jm Ω) :
    ∀ᵐ x ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em),
      x ∉ (Ω : Set (TauCeti.UpperHalfSpace Em)) → uhsFrameCompLp m Ω i w x = 0 := by
  let R : SobolevH10 Jm Ω →L[ℝ]
      Lp ℝ 2 ((riemannianVolume Jm (TauCeti.UpperHalfSpace Em)).restrict
        (Ω : Set (TauCeti.UpperHalfSpace Em))ᶜ) :=
    (LpToLpRestrictCLM (TauCeti.UpperHalfSpace Em) ℝ ℝ
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) 2
      (Ω : Set (TauCeti.UpperHalfSpace Em))ᶜ).comp (uhsFrameCompLp m Ω i)
  have hR_zero : R w = 0 := by
    induction w using SobolevH10.induction_on with
    | hp => exact isClosed_eq R.continuous continuous_const
    | h φ =>
      apply Lp.ext
      have hsub := LpToLpRestrictCLM_coeFn ℝ (Ω : Set (TauCeti.UpperHalfSpace Em))ᶜ
        (uhsFrameCompLp m Ω i (SobolevH10.ofSmoothCompact φ))
      have hae : uhsFrameCompLp m Ω i (SobolevH10.ofSmoothCompact φ) =ᵐ[(riemannianVolume Jm
            (TauCeti.UpperHalfSpace Em)).restrict (Ω : Set (TauCeti.UpperHalfSpace Em))ᶜ]
          fun x ↦ inner ℝ (uhsFrame m x i)
            (mgradient Jm (φ : TauCeti.UpperHalfSpace Em → ℝ) x) :=
        ae_restrict_of_ae (uhsFrameCompLp_ofSmoothCompact_ae_eq Ω i φ)
      have h0 : (fun x ↦ inner ℝ (uhsFrame m x i)
            (mgradient Jm (φ : TauCeti.UpperHalfSpace Em → ℝ) x)) =ᵐ[(riemannianVolume Jm
            (TauCeti.UpperHalfSpace Em)).restrict (Ω : Set (TauCeti.UpperHalfSpace Em))ᶜ]
          (0 : TauCeti.UpperHalfSpace Em → ℝ) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.isClosed_compl.measurableSet]
        exact Eventually.of_forall fun x hx ↦ by
          have hnot : x ∉ tsupport (φ : TauCeti.UpperHalfSpace Em → ℝ) :=
            fun h ↦ hx (φ.tsupport_subset h)
          simp [mgradient_eq_zero_of_notMem_tsupport Jm hnot]
      exact (hsub.trans (hae.trans h0)).trans (Lp.coeFn_zero _ _ _).symm
  have hae := LpToLpRestrictCLM_coeFn ℝ (Ω : Set (TauCeti.UpperHalfSpace Em))ᶜ
    (uhsFrameCompLp m Ω i w)
  have hz : (R w : TauCeti.UpperHalfSpace Em → ℝ) =ᵐ[(riemannianVolume Jm
        (TauCeti.UpperHalfSpace Em)).restrict (Ω : Set (TauCeti.UpperHalfSpace Em))ᶜ]
      (0 : TauCeti.UpperHalfSpace Em → ℝ) := by
    rw [hR_zero]; exact Lp.coeFn_zero _ _ _
  have hcomb : ∀ᵐ x ∂(riemannianVolume Jm (TauCeti.UpperHalfSpace Em)).restrict
      (Ω : Set (TauCeti.UpperHalfSpace Em))ᶜ, uhsFrameCompLp m Ω i w x = 0 := by
    filter_upwards [hae, hz] with x h1 h2; exact h1.symm.trans h2
  exact (ae_restrict_iff' Ω.isOpen.isClosed_compl.measurableSet).mp hcomb

/-- Horizontal frame derivative `uhsFrameHorizLp` vanishes almost everywhere outside `Ω`. -/
theorem uhsFrameHorizLp_ae_eq_zero_of_notMem (Ω : Opens (TauCeti.UpperHalfSpace Em))
    [MeasurableSpace (TauCeti.UpperHalfSpace Em)] [BorelSpace (TauCeti.UpperHalfSpace Em)]
    (p : Fin m) (w : SobolevH10 Jm Ω) :
    ∀ᵐ x ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em),
      x ∉ (Ω : Set (TauCeti.UpperHalfSpace Em)) → uhsFrameHorizLp m Ω p w x = 0 :=
  uhsFrameCompLp_ae_eq_zero_of_notMem Ω (Sum.inl p) w

/-- Vertical frame derivative `uhsFrameVertLp` vanishes almost everywhere outside `Ω`. -/
theorem uhsFrameVertLp_ae_eq_zero_of_notMem (Ω : Opens (TauCeti.UpperHalfSpace Em))
    [MeasurableSpace (TauCeti.UpperHalfSpace Em)] [BorelSpace (TauCeti.UpperHalfSpace Em)]
    (w : SobolevH10 Jm Ω) :
    ∀ᵐ x ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em),
      x ∉ (Ω : Set (TauCeti.UpperHalfSpace Em)) → uhsFrameVertLp m Ω w x = 0 :=
  uhsFrameCompLp_ae_eq_zero_of_notMem Ω (Sum.inr ()) w

/-- Parseval decomposition of the Dirichlet energy on `SobolevH10 Jm Ω`:
`D(w, w) = ∑ p, ‖x_n ∂_p w‖² + ‖x_n ∂_n w‖²`. -/
theorem dirichletForm_eq_sum_norm_sq_uhsFrame (Ω : Opens (TauCeti.UpperHalfSpace Em))
    [MeasurableSpace (TauCeti.UpperHalfSpace Em)] [BorelSpace (TauCeti.UpperHalfSpace Em)]
    (w : SobolevH10 Jm Ω) :
    SobolevH10.dirichletForm w w =
      (∑ p : Fin m, ‖uhsFrameHorizLp m Ω p w‖ ^ 2) + ‖uhsFrameVertLp m Ω w‖ ^ 2 := by
  induction w using SobolevH10.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | h φ =>
    rw [SobolevH10.dirichletForm_ofSmoothCompact, dirichletBilinForm_apply]
    simp_rw [real_inner_self_eq_norm_sq]
    have hnorm_i : ∀ i : Fin m ⊕ Unit, ‖uhsFrameCompLp m Ω i (SobolevH10.ofSmoothCompact φ)‖ ^ 2 =
        ∫ x, inner ℝ (uhsFrame m x i)
          (mgradient Jm (φ : TauCeti.UpperHalfSpace Em → ℝ) x) ^ 2
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) := fun i ↦ by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [uhsFrameCompLp_ofSmoothCompact_ae_eq Ω i φ] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    have hi : ∀ i : Fin m ⊕ Unit, Integrable (fun x ↦ inner ℝ (uhsFrame m x i)
          (mgradient Jm (φ : TauCeti.UpperHalfSpace Em → ℝ) x) ^ 2)
        (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) := fun i ↦ by
      simpa only [Real.norm_eq_abs, sq_abs] using (memLp_uhsFrameComp m i φ).norm.integrable_sq
    simp_rw [uhsFrameHorizLp, uhsFrameVertLp, hnorm_i]
    rw [← integral_finsetSum Finset.univ (fun p _ ↦ hi (Sum.inl p)),
      ← integral_add (integrable_finsetSum Finset.univ fun p _ ↦ hi (Sum.inl p)) (hi (Sum.inr ()))]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    have hpars := (uhsFrame m x).sum_sq_norm_inner_right
      (mgradient Jm (φ : TauCeti.UpperHalfSpace Em → ℝ) x)
    simp only [Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, Real.norm_eq_abs, sq_abs] at hpars
    exact hpars.symm

section
variable [MeasurableSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))]
  [BorelSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))]

private lemma memLp_uhs_bounded_mul {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    {a : TauCeti.UpperHalfSpace Em → ℝ}
    (ha : Continuous a) {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x ∈ (Ω : Set _), |a x| ≤ C)
    (g : Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em))) :
    MemLp (fun x ↦ (Ω : Set (TauCeti.UpperHalfSpace Em)).indicator a x * g x) 2
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) := by
  have hm : Measurable ((Ω : Set (TauCeti.UpperHalfSpace Em)).indicator a) :=
    ha.measurable.indicator Ω.isOpen.measurableSet
  refine (Lp.memLp g).of_le_mul (c := C)
    (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  by_cases hx : x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em))
  · rw [indicator_of_mem hx]
    exact mul_le_mul_of_nonneg_right (hbound x hx) (abs_nonneg _)
  · rw [indicator_of_notMem hx, abs_zero, zero_mul]
    positivity

private def preUhsLpMulLinear (Ω : Opens (TauCeti.UpperHalfSpace Em))
    {a : TauCeti.UpperHalfSpace Em → ℝ} (ha : Continuous a) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)), |a x| ≤ C) :
    Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) →ₗ[ℝ]
      Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) where
  toFun g := (memLp_uhs_bounded_mul ha hC hbound g).toLp _
  map_add' g₁ g₂ := by
    apply Lp.ext
    filter_upwards [(memLp_uhs_bounded_mul ha hC hbound (g₁ + g₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_uhs_bounded_mul ha hC hbound g₁).toLp _)
        ((memLp_uhs_bounded_mul ha hC hbound g₂).toLp _),
      (memLp_uhs_bounded_mul ha hC hbound g₁).coeFn_toLp,
      (memLp_uhs_bounded_mul ha hC hbound g₂).coeFn_toLp,
      Lp.coeFn_add g₁ g₂] with x h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h2 h5
    rw [h1, h2, h3, h4, h5, mul_add]
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [(memLp_uhs_bounded_mul ha hC hbound (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_uhs_bounded_mul ha hC hbound g).toLp _),
      (memLp_uhs_bounded_mul ha hC hbound g).coeFn_toLp,
      Lp.coeFn_smul c g] with x h1 h2 h3 h4
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
    rw [h1, h2, h3, h4]; ring

private def uhsLpMulCLM (Ω : Opens (TauCeti.UpperHalfSpace Em))
    {a : TauCeti.UpperHalfSpace Em → ℝ} (ha : Continuous a) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)), |a x| ≤ C) :
    Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) →L[ℝ]
      Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
  LinearMap.mkContinuous (preUhsLpMulLinear Ω ha hC hbound) C fun g ↦ by
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [(memLp_uhs_bounded_mul ha hC hbound g).coeFn_toLp] with x hx
    dsimp only [preUhsLpMulLinear, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hx, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    by_cases hxm : x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em))
    · rw [indicator_of_mem hxm]
      exact mul_le_mul_of_nonneg_right (hbound x hxm) (abs_nonneg _)
    · rw [indicator_of_notMem hxm, abs_zero, zero_mul]
      positivity

private lemma uhsLpMulCLM_apply (Ω : Opens (TauCeti.UpperHalfSpace Em))
    {a : TauCeti.UpperHalfSpace Em → ℝ} (ha : Continuous a) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)), |a x| ≤ C)
    (g : Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em))) :
    uhsLpMulCLM Ω ha hC hbound g = (memLp_uhs_bounded_mul ha hC hbound g).toLp _ :=
  rfl

private lemma uhsLpMulCLM_ae_eq {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    {a : TauCeti.UpperHalfSpace Em → ℝ} (ha : Continuous a) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)), |a x| ≤ C)
    {g : Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em))}
    (hg0 : ∀ᵐ x ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em),
      x ∉ (Ω : Set (TauCeti.UpperHalfSpace Em)) → g x = 0) :
    uhsLpMulCLM Ω ha hC hbound g =ᵐ[riemannianVolume Jm (TauCeti.UpperHalfSpace Em)]
      fun x ↦ a x * g x := by
  filter_upwards [(memLp_uhs_bounded_mul ha hC hbound g).coeFn_toLp, hg0] with x hx hzero
  rw [uhsLpMulCLM_apply, hx]
  by_cases hxm : x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em))
  · rw [indicator_of_mem hxm]
  · rw [indicator_of_notMem hxm, hzero hxm, zero_mul, mul_zero]

end

/-- For `f_p = x_p`, `‖gradNormMul f_p w‖² = ∫ (toLp w)² x_n² dV`. -/
theorem norm_sq_gradNormMul_coordFun_eq (Ω : Opens (TauCeti.UpperHalfSpace Em))
    [MeasurableSpace (TauCeti.UpperHalfSpace Em)] [BorelSpace (TauCeti.UpperHalfSpace Em)]
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em)))) (p : Fin m)
    (w : SobolevH10 Jm Ω) :
    ‖gradNormMul Ω hcomp ((contMDiff_coordFun m p).of_le (by simp)) w‖ ^ 2 =
      ∫ x, SobolevH10.toLp w x ^ 2 * TauCeti.UpperHalfSpace.height x ^ 2
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) := by
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  rw [norm_sq_gradNormMul_eq]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_sq_mgradient_coordFun m p x]

section
variable [MeasurableSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))]
  [BorelSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))]

private lemma chengYangDiv_coordFun_ae_eq_empty (Ω : Opens (TauCeti.UpperHalfSpace Em))
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em)))) (p : Fin m)
    (w : SobolevH10 Jm Ω) (hemp : closure (Ω : Set (TauCeti.UpperHalfSpace Em)) = ∅) :
    chengYangDiv Ω hcomp ((contMDiff_coordFun m p).of_le (by simp)) w =ᵐ[riemannianVolume Jm
        (TauCeti.UpperHalfSpace Em)]
      fun x ↦ 2 * TauCeti.UpperHalfSpace.height x * uhsFrameHorizLp m Ω p w x := by
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  have hempΩ : (Ω : Set (TauCeti.UpperHalfSpace Em)) = ∅ :=
    Set.eq_empty_of_subset subset_closure hemp
  have hCg : 0 ≤ (0 : ℝ) := le_rfl
  have hCl : 0 ≤ (0 : ℝ) := le_rfl
  have hg_b : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)),
      ‖mgradient Jm (coordFun m p) x‖ ≤ (0 : ℝ) := fun x hx ↦ by
    rw [hempΩ] at hx; exact hx.elim
  have hl_b : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)),
      |laplaceBeltrami Jm (coordFun m p) x| ≤ (0 : ℝ) := fun x hx ↦ by
    rw [hempΩ] at hx; exact hx.elim
  rw [chengYangDiv_eq_chengYangDivOp Ω hcomp ((contMDiff_coordFun m p).of_le (by simp))
    hCg hCl hg_b hl_b]
  have hzero_op : chengYangDivOp Ω ((contMDiff_coordFun m p).of_le (by simp)) hCg hCl hg_b hl_b
      w = 0 := by
    have hnorm : ‖chengYangDivOp Ω ((contMDiff_coordFun m p).of_le (by simp))
        hCg hCl hg_b hl_b w‖ ^ 2 = 0 := by
      induction w using SobolevH10.induction_on with
      | hp => exact isClosed_eq (by fun_prop) continuous_const
      | h φ =>
        rw [← Lp.integral_norm_sq_eq_norm_sq]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [chengYangDivOp_ofSmoothCompact_ae_eq Ω
          ((contMDiff_coordFun m p).of_le (by simp)) hCg hCl hg_b hl_b φ] with x hx
        have hφ0 : φ x = 0 := φ.eq_zero_of_notMem (by rw [hempΩ]; exact id)
        have hnot : x ∉ tsupport (φ : TauCeti.UpperHalfSpace Em → ℝ) :=
          fun h ↦ by have := φ.tsupport_subset h; rw [hempΩ] at this; exact this
        have hx0 : chengYangDivOp Ω ((contMDiff_coordFun m p).of_le (by simp)) hCg hCl hg_b hl_b
            (SobolevH10.ofSmoothCompact φ) x = 0 := by
          refine hx.trans ?_
          rw [hφ0, mgradient_eq_zero_of_notMem_tsupport Jm hnot, inner_zero_right, mul_zero,
            zero_mul, add_zero]
        rw [hx0, norm_zero, zero_pow two_ne_zero]; rfl
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  filter_upwards [uhsFrameCompLp_ae_eq_zero_of_notMem Ω (Sum.inl p) w,
    Lp.coeFn_zero ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em))] with x hx h0_ae
  have hnot : x ∉ (Ω : Set (TauCeti.UpperHalfSpace Em)) := by rw [hempΩ]; exact id
  have h0_eq : (0 : Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em))) x = 0 := h0_ae
  have hlhs : (chengYangDivOp Ω ((contMDiff_coordFun m p).of_le (by simp)) hCg hCl hg_b hl_b
      w : TauCeti.UpperHalfSpace Em → ℝ) x = 0 :=
    (congrFun (congrArg (fun z : Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) ↦
      (z : TauCeti.UpperHalfSpace Em → ℝ)) hzero_op) x).trans h0_eq
  exact hlhs.trans (by rw [uhsFrameHorizLp, hx hnot, mul_zero])

private lemma chengYangDiv_coordFun_ae_eq_nonempty (Ω : Opens (TauCeti.UpperHalfSpace Em))
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em)))) (p : Fin m)
    (w : SobolevH10 Jm Ω) (hne : (closure (Ω : Set (TauCeti.UpperHalfSpace Em))).Nonempty) :
    chengYangDiv Ω hcomp ((contMDiff_coordFun m p).of_le (by simp)) w =ᵐ[riemannianVolume Jm
        (TauCeti.UpperHalfSpace Em)]
      fun x ↦ 2 * TauCeti.UpperHalfSpace.height x * uhsFrameHorizLp m Ω p w x := by
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  obtain ⟨x₀, _, hx₀⟩ := hcomp.exists_isMaxOn hne contMDiff_height.continuous.continuousOn
  let Cg : ℝ := TauCeti.UpperHalfSpace.height x₀
  have hCg : 0 ≤ Cg := (TauCeti.UpperHalfSpace.height_pos x₀).le
  have hg_b : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)),
      ‖mgradient Jm (coordFun m p) x‖ ≤ Cg := fun x hx ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_mgradient_coordFun,
      Real.sqrt_sq (TauCeti.UpperHalfSpace.height_pos x).le]
    exact hx₀ (subset_closure hx)
  have h_ht_b : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)),
      |TauCeti.UpperHalfSpace.height x| ≤ Cg := fun x hx ↦ by
    rw [abs_of_pos (TauCeti.UpperHalfSpace.height_pos x)]
    exact hx₀ (subset_closure hx)
  have hl_b : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)),
      |laplaceBeltrami Jm (coordFun m p) x| ≤ (0 : ℝ) := fun x _ ↦ by
    rw [laplaceBeltrami_coordFun, abs_zero]
  rw [chengYangDiv_eq_chengYangDivOp Ω hcomp ((contMDiff_coordFun m p).of_le (by simp))
    hCg le_rfl hg_b hl_b]
  let Mh := uhsLpMulCLM Ω contMDiff_height.continuous hCg h_ht_b
  let L₁ : SobolevH10 Jm Ω →L[ℝ] Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
    chengYangDivOp Ω ((contMDiff_coordFun m p).of_le (by simp)) hCg le_rfl hg_b hl_b
  let L₂ : SobolevH10 Jm Ω →L[ℝ] Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
    ((2 : ℝ) • Mh).comp (uhsFrameHorizLp m Ω p)
  have hL : L₁ = L₂ := by
    apply DFunLike.coe_injective
    refine SobolevH10.denseRange_ofSmoothCompact.equalizer L₁.continuous L₂.continuous ?_
    funext φ
    simp only [Function.comp_apply, L₁, L₂, ContinuousLinearMap.comp_apply, smul_apply]
    apply Lp.ext
    have hzφ : ∀ᵐ x ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em),
        x ∉ (Ω : Set (TauCeti.UpperHalfSpace Em)) →
          uhsFrameHorizLp m Ω p (SobolevH10.ofSmoothCompact φ) x = 0 :=
      uhsFrameCompLp_ae_eq_zero_of_notMem Ω (Sum.inl p) (SobolevH10.ofSmoothCompact φ)
    filter_upwards [chengYangDivOp_ofSmoothCompact_ae_eq Ω
        ((contMDiff_coordFun m p).of_le (by simp)) hCg le_rfl hg_b hl_b φ,
      Lp.coeFn_smul (2 : ℝ) (Mh (uhsFrameHorizLp m Ω p (SobolevH10.ofSmoothCompact φ))),
      uhsLpMulCLM_ae_eq contMDiff_height.continuous hCg h_ht_b hzφ,
      uhsFrameCompLp_ofSmoothCompact_ae_eq Ω (Sum.inl p) φ] with x h1 h2 h3 h4
    have hmid : 2 * inner ℝ (mgradient Jm (coordFun m p) x)
          (mgradient Jm (φ : TauCeti.UpperHalfSpace Em → ℝ) x) +
          φ x * laplaceBeltrami Jm (coordFun m p) x =
        2 * (TauCeti.UpperHalfSpace.height x *
          uhsFrameHorizLp m Ω p (SobolevH10.ofSmoothCompact φ) x) := by
      rw [laplaceBeltrami_coordFun, mul_zero, add_zero, inner_mgradient_coordFun, uhsFrameHorizLp,
        h4]
    have h2' : ((2 : ℝ) • Mh (uhsFrameHorizLp m Ω p (SobolevH10.ofSmoothCompact φ))) x =
        2 * Mh (uhsFrameHorizLp m Ω p (SobolevH10.ofSmoothCompact φ)) x := h2
    exact h1.trans (hmid.trans ((congrArg (2 * ·) h3).symm.trans h2'.symm))
  have hLw : L₁ w = (2 : ℝ) • Mh (uhsFrameHorizLp m Ω p w) := by
    have h0 := DFunLike.congr_fun hL w
    rw [ContinuousLinearMap.comp_apply, smul_apply] at h0
    exact h0
  have hzw : ∀ᵐ x ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em),
      x ∉ (Ω : Set (TauCeti.UpperHalfSpace Em)) → uhsFrameHorizLp m Ω p w x = 0 :=
    uhsFrameCompLp_ae_eq_zero_of_notMem Ω (Sum.inl p) w
  filter_upwards [Lp.coeFn_smul (2 : ℝ) (Mh (uhsFrameHorizLp m Ω p w)),
    uhsLpMulCLM_ae_eq contMDiff_height.continuous hCg h_ht_b hzw] with x h1 h2
  have hlhs : (L₁ w : TauCeti.UpperHalfSpace Em → ℝ) x =
      2 * Mh (uhsFrameHorizLp m Ω p w) x :=
    (congrFun (congrArg (fun z : Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) ↦
      (z : TauCeti.UpperHalfSpace Em → ℝ)) hLw) x).trans h1
  exact hlhs.trans ((congrArg (2 * ·) h2).trans (by ring))

end

/-- For `f_p = x_p`, `chengYangDiv f_p w = 2 x_n (x_n ∂_p w)` almost everywhere. -/
theorem chengYangDiv_coordFun_ae_eq (Ω : Opens (TauCeti.UpperHalfSpace Em))
    [MeasurableSpace (TauCeti.UpperHalfSpace Em)] [BorelSpace (TauCeti.UpperHalfSpace Em)]
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em)))) (p : Fin m)
    (w : SobolevH10 Jm Ω) :
    chengYangDiv Ω hcomp ((contMDiff_coordFun m p).of_le (by simp)) w =ᵐ[riemannianVolume Jm
        (TauCeti.UpperHalfSpace Em)]
      fun x ↦ 2 * TauCeti.UpperHalfSpace.height x * uhsFrameHorizLp m Ω p w x := by
  rcases (closure (Ω : Set (TauCeti.UpperHalfSpace Em))).eq_empty_or_nonempty with hemp | hne
  · exact chengYangDiv_coordFun_ae_eq_empty Ω hcomp p w hemp
  · exact chengYangDiv_coordFun_ae_eq_nonempty Ω hcomp p w hne

/-- Upper bound for `‖chengYangDiv (coordFun m p) w‖²` in terms of `tMax` and `uhsFrameHorizLp`. -/
theorem norm_sq_chengYangDiv_coordFun_le (Ω : Opens (TauCeti.UpperHalfSpace Em))
    [MeasurableSpace (TauCeti.UpperHalfSpace Em)] [BorelSpace (TauCeti.UpperHalfSpace Em)]
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em)))) (p : Fin m)
    {tMax : ℝ}
    (hbound : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)), TauCeti.UpperHalfSpace.height x ≤ tMax)
    (w : SobolevH10 Jm Ω) :
    ‖chengYangDiv Ω hcomp ((contMDiff_coordFun m p).of_le (by simp)) w‖ ^ 2 ≤
      4 * tMax ^ 2 * ‖uhsFrameHorizLp m Ω p w‖ ^ 2 := by
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  have h1 : ‖chengYangDiv Ω hcomp ((contMDiff_coordFun m p).of_le (by simp)) w‖ ^ 2 =
      ∫ x, (2 * TauCeti.UpperHalfSpace.height x * uhsFrameHorizLp m Ω p w x) ^ 2
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [chengYangDiv_coordFun_ae_eq Ω hcomp p w] with x hx
    exact (congrArg (fun t : ℝ ↦ ‖t‖ ^ 2) hx).trans (by rw [Real.norm_eq_abs, sq_abs])
  have h2 : 4 * tMax ^ 2 * ‖uhsFrameHorizLp m Ω p w‖ ^ 2 =
      ∫ x, (4 * tMax ^ 2) * uhsFrameHorizLp m Ω p w x ^ 2
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, sq_abs]
  have hi1 : Integrable (fun x ↦ (2 * TauCeti.UpperHalfSpace.height x *
        uhsFrameHorizLp m Ω p w x) ^ 2)
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) := by
    have heq : (fun x ↦ ‖chengYangDiv Ω hcomp ((contMDiff_coordFun m p).of_le (by simp)) w x‖ ^ 2)
        =ᵐ[riemannianVolume Jm (TauCeti.UpperHalfSpace Em)]
        fun x ↦ (2 * TauCeti.UpperHalfSpace.height x * uhsFrameHorizLp m Ω p w x) ^ 2 := by
      filter_upwards [chengYangDiv_coordFun_ae_eq Ω hcomp p w] with x hx
      exact (congrArg (fun t : ℝ ↦ ‖t‖ ^ 2) hx).trans (by rw [Real.norm_eq_abs, sq_abs])
    exact ((Lp.memLp _).norm.integrable_sq).congr heq
  have hi2 : Integrable (fun x ↦ (4 * tMax ^ 2) * uhsFrameHorizLp m Ω p w x ^ 2)
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) := by
    have hint : Integrable (fun x ↦ uhsFrameHorizLp m Ω p w x ^ 2)
        (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
      ((Lp.memLp (uhsFrameHorizLp m Ω p w)).norm.integrable_sq).congr
        (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
    exact hint.const_mul _
  rw [h1, h2]
  refine integral_mono_ae hi1 hi2 ?_
  filter_upwards [uhsFrameCompLp_ae_eq_zero_of_notMem Ω (Sum.inl p) w] with x hzero
  by_cases hx : x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em))
  · have hht : TauCeti.UpperHalfSpace.height x ^ 2 ≤ tMax ^ 2 :=
      pow_le_pow_left₀ (TauCeti.UpperHalfSpace.height_pos x).le (hbound x hx) 2
    have hsq_u : 0 ≤ uhsFrameHorizLp m Ω p w x ^ 2 := sq_nonneg _
    nlinarith
  · have h0 : uhsFrameHorizLp m Ω p w x = 0 := hzero hx
    rw [h0]
    simp

/-- For `f_n = ln (height x)`, `‖gradNormMul f_n w‖² = massForm w w`. -/
theorem norm_sq_gradNormMul_logHeightFun_eq (Ω : Opens (TauCeti.UpperHalfSpace Em))
    [MeasurableSpace (TauCeti.UpperHalfSpace Em)] [BorelSpace (TauCeti.UpperHalfSpace Em)]
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em))))
    (w : SobolevH10 Jm Ω) :
    ‖gradNormMul Ω hcomp ((contMDiff_logHeightFun m).of_le (by simp)) w‖ ^ 2 =
      SobolevH10.massForm w w := by
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  rw [norm_sq_gradNormMul_eq, SobolevH10.massForm_apply, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_sq_mgradient_logHeightFun, mul_one, RCLike.inner_apply, conj_trivial, sq]

/-- For `f_n = ln (height x)`, `‖chengYangDiv f_n w‖² = 4 ‖x_n ∂_n w‖² - m² ‖toLp w‖²`. -/
theorem norm_sq_chengYangDiv_logHeightFun_eq (Ω : Opens (TauCeti.UpperHalfSpace Em))
    [MeasurableSpace (TauCeti.UpperHalfSpace Em)] [BorelSpace (TauCeti.UpperHalfSpace Em)]
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em))))
    (w : SobolevH10 Jm Ω) :
    ‖chengYangDiv Ω hcomp ((contMDiff_logHeightFun m).of_le (by simp)) w‖ ^ 2 =
      4 * ‖uhsFrameVertLp m Ω w‖ ^ 2 - (m : ℝ) ^ 2 * SobolevH10.massForm w w := by
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  have hCg : 0 ≤ (1 : ℝ) := zero_le_one
  have hg_b : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)),
      ‖mgradient Jm (logHeightFun m) x‖ ≤ (1 : ℝ) := fun x _ ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_mgradient_logHeightFun, Real.sqrt_one]
  have hCl : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hl_b : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)),
      |laplaceBeltrami Jm (logHeightFun m) x| ≤ (m : ℝ) := fun x _ ↦ by
    rw [laplaceBeltrami_logHeightFun, abs_neg, Nat.abs_cast]
  have hconst : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)),
      laplaceBeltrami Jm (logHeightFun m) x = -(m : ℝ) := fun x _ ↦
    laplaceBeltrami_logHeightFun m x
  rw [chengYangDiv_eq_chengYangDivOp Ω hcomp ((contMDiff_logHeightFun m).of_le (by simp))
      hCg hCl hg_b hl_b,
    norm_sq_chengYangDivOp_const_laplace Ω ((contMDiff_logHeightFun m).of_le (by simp))
      hCg hCl hg_b hl_b hconst w]
  have hdot : gradDotLp Ω ((contMDiff_logHeightFun m).of_le (by simp)) hCg hg_b =
      uhsFrameVertLp m Ω := by
    apply DFunLike.coe_injective
    refine SobolevH10.denseRange_ofSmoothCompact.equalizer
      (gradDotLp Ω ((contMDiff_logHeightFun m).of_le (by simp)) hCg hg_b).continuous
      (uhsFrameVertLp m Ω).continuous ?_
    funext φ
    simp only [Function.comp_apply]
    apply Lp.ext
    filter_upwards [gradDotLp_ofSmoothCompact_ae_eq Ω
        ((contMDiff_logHeightFun m).of_le (by simp)) hCg hg_b φ,
      uhsFrameCompLp_ofSmoothCompact_ae_eq Ω (Sum.inr ()) φ] with x h1 h2
    exact h1.trans ((inner_mgradient_logHeightFun m x (u := (φ : _))).trans h2.symm)
  rw [hdot, neg_sq, SobolevH10.massForm_apply, real_inner_self_eq_norm_sq]

/-- For `f_p = arsinh(x_p / x_n)`, `‖gradNormMul f_p w‖² = massForm w w`. -/
theorem norm_sq_gradNormMul_arsinhRatioFun_eq (Ω : Opens (TauCeti.UpperHalfSpace Em))
    [MeasurableSpace (TauCeti.UpperHalfSpace Em)] [BorelSpace (TauCeti.UpperHalfSpace Em)]
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em)))) (p : Fin m)
    (w : SobolevH10 Jm Ω) :
    ‖gradNormMul Ω hcomp ((contMDiff_arsinhRatioFun m p).of_le (by simp)) w‖ ^ 2 =
      SobolevH10.massForm w w := by
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  rw [norm_sq_gradNormMul_eq, SobolevH10.massForm_apply, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_sq_mgradient_arsinhRatioFun, mul_one, RCLike.inner_apply, conj_trivial, sq]

section
variable [MeasurableSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))]
  [BorelSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))]

omit [MeasurableSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))]
  [BorelSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))] in
private lemma inv_sqrt_one_add_sq_le_one (v : ℝ) :
    |(Real.sqrt (1 + v ^ 2))⁻¹| ≤ 1 := by
  have hge : 1 ≤ Real.sqrt (1 + v ^ 2) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg v))
  rw [abs_of_pos (inv_pos.mpr (by positivity))]
  exact inv_le_one_of_one_le₀ hge

omit [MeasurableSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))]
  [BorelSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))] in
private lemma ratio_div_sqrt_abs_le_one (v : ℝ) :
    |v / Real.sqrt (1 + v ^ 2)| ≤ 1 := by
  have hpos : 0 < Real.sqrt (1 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hpos, div_le_one hpos, ← Real.sqrt_sq_eq_abs v]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)

private lemma gradDotLp_arsinhRatioFun_ae_eq (Ω : Opens (TauCeti.UpperHalfSpace Em)) (p : Fin m)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg_b : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)),
      ‖mgradient Jm (arsinhRatioFun m p) x‖ ≤ Cg)
    (w : SobolevH10 Jm Ω) :
    gradDotLp Ω ((contMDiff_arsinhRatioFun m p).of_le (by simp)) hCg hg_b w =ᵐ[riemannianVolume Jm
        (TauCeti.UpperHalfSpace Em)]
      fun x ↦ (Real.sqrt (1 + ratioFun m p x ^ 2))⁻¹ *
        (uhsFrameHorizLp m Ω p w x - ratioFun m p x * uhsFrameVertLp m Ω w x) := by
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  let a₁ : TauCeti.UpperHalfSpace Em → ℝ := fun x ↦ (Real.sqrt (1 + ratioFun m p x ^ 2))⁻¹
  let a₂ : TauCeti.UpperHalfSpace Em → ℝ :=
    fun x ↦ ratioFun m p x / Real.sqrt (1 + ratioFun m p x ^ 2)
  have ha₁ : Continuous a₁ := Continuous.inv₀
    ((continuous_const.add ((contMDiff_ratioFun m p).continuous.pow 2)).sqrt)
    fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have ha₂ : Continuous a₂ :=
    ((contMDiff_ratioFun m p).continuous).div
      ((continuous_const.add ((contMDiff_ratioFun m p).continuous.pow 2)).sqrt)
      fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hb₁ : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)), |a₁ x| ≤ 1 :=
    fun x _ ↦ inv_sqrt_one_add_sq_le_one _
  have hb₂ : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)), |a₂ x| ≤ 1 :=
    fun x _ ↦ ratio_div_sqrt_abs_le_one _
  let M₁ := uhsLpMulCLM Ω ha₁ zero_le_one hb₁
  let M₂ := uhsLpMulCLM Ω ha₂ zero_le_one hb₂
  let L₁ := gradDotLp Ω ((contMDiff_arsinhRatioFun m p).of_le (by simp)) hCg hg_b
  let L₂ := M₁.comp (uhsFrameHorizLp m Ω p) - M₂.comp (uhsFrameVertLp m Ω)
  have hL : L₁ = L₂ := by
    apply DFunLike.coe_injective
    refine SobolevH10.denseRange_ofSmoothCompact.equalizer L₁.continuous L₂.continuous ?_
    funext φ
    simp only [Function.comp_apply, L₁, L₂, sub_apply, ContinuousLinearMap.comp_apply]
    apply Lp.ext
    have hzφ₁ : ∀ᵐ x ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em),
        x ∉ (Ω : Set (TauCeti.UpperHalfSpace Em)) →
          uhsFrameHorizLp m Ω p (SobolevH10.ofSmoothCompact φ) x = 0 :=
      uhsFrameCompLp_ae_eq_zero_of_notMem Ω (Sum.inl p) (SobolevH10.ofSmoothCompact φ)
    have hzφ₂ : ∀ᵐ x ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em),
        x ∉ (Ω : Set (TauCeti.UpperHalfSpace Em)) →
          uhsFrameVertLp m Ω (SobolevH10.ofSmoothCompact φ) x = 0 :=
      uhsFrameCompLp_ae_eq_zero_of_notMem Ω (Sum.inr ()) (SobolevH10.ofSmoothCompact φ)
    filter_upwards [gradDotLp_ofSmoothCompact_ae_eq Ω
        ((contMDiff_arsinhRatioFun m p).of_le (by simp)) hCg hg_b φ,
      Lp.coeFn_sub (M₁ (uhsFrameHorizLp m Ω p (SobolevH10.ofSmoothCompact φ)))
        (M₂ (uhsFrameVertLp m Ω (SobolevH10.ofSmoothCompact φ))),
      uhsLpMulCLM_ae_eq ha₁ zero_le_one hb₁ hzφ₁,
      uhsLpMulCLM_ae_eq ha₂ zero_le_one hb₂ hzφ₂,
      uhsFrameCompLp_ofSmoothCompact_ae_eq Ω (Sum.inl p) φ,
      uhsFrameCompLp_ofSmoothCompact_ae_eq Ω (Sum.inr ()) φ] with x h1 h2 h3 h4 h5 h6
    have h2' : (M₁ (uhsFrameHorizLp m Ω p (SobolevH10.ofSmoothCompact φ)) -
          M₂ (uhsFrameVertLp m Ω (SobolevH10.ofSmoothCompact φ))) x =
        M₁ (uhsFrameHorizLp m Ω p (SobolevH10.ofSmoothCompact φ)) x -
          M₂ (uhsFrameVertLp m Ω (SobolevH10.ofSmoothCompact φ)) x := h2
    have hmid := inner_mgradient_arsinhRatioFun m p x (u := (φ : TauCeti.UpperHalfSpace Em → ℝ))
    have hc1 : inner ℝ (mgradient Jm (φ : TauCeti.UpperHalfSpace Em → ℝ) x)
          (uhsFrame m x (Sum.inl p)) =
        uhsFrameHorizLp m Ω p (SobolevH10.ofSmoothCompact φ) x :=
      (real_inner_comm (uhsFrame m x (Sum.inl p)) _).trans h5.symm
    have hc2 : inner ℝ (mgradient Jm (φ : TauCeti.UpperHalfSpace Em → ℝ) x)
          (uhsFrame m x (Sum.inr ())) =
        uhsFrameVertLp m Ω (SobolevH10.ofSmoothCompact φ) x :=
      (real_inner_comm (uhsFrame m x (Sum.inr ())) _).trans h6.symm
    have hrhs : (M₁ (uhsFrameHorizLp m Ω p (SobolevH10.ofSmoothCompact φ)) -
          M₂ (uhsFrameVertLp m Ω (SobolevH10.ofSmoothCompact φ))) x =
        a₁ x * uhsFrameHorizLp m Ω p (SobolevH10.ofSmoothCompact φ) x -
          a₂ x * uhsFrameVertLp m Ω (SobolevH10.ofSmoothCompact φ) x :=
      h2'.trans (congrArg₂ (· - ·) h3 h4)
    refine h1.trans (hmid.trans ?_)
    rw [hc1, hc2, hrhs]
    dsimp only [a₁, a₂]
    ring
  have hLw : L₁ w = M₁ (uhsFrameHorizLp m Ω p w) - M₂ (uhsFrameVertLp m Ω w) := by
    have h0 := DFunLike.congr_fun hL w
    rw [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at h0
    exact h0
  have hzw₁ : ∀ᵐ x ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em),
      x ∉ (Ω : Set (TauCeti.UpperHalfSpace Em)) → uhsFrameHorizLp m Ω p w x = 0 :=
    uhsFrameCompLp_ae_eq_zero_of_notMem Ω (Sum.inl p) w
  have hzw₂ : ∀ᵐ x ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em),
      x ∉ (Ω : Set (TauCeti.UpperHalfSpace Em)) → uhsFrameVertLp m Ω w x = 0 :=
    uhsFrameCompLp_ae_eq_zero_of_notMem Ω (Sum.inr ()) w
  filter_upwards [Lp.coeFn_sub (M₁ (uhsFrameHorizLp m Ω p w)) (M₂ (uhsFrameVertLp m Ω w)),
    uhsLpMulCLM_ae_eq ha₁ zero_le_one hb₁ hzw₁,
    uhsLpMulCLM_ae_eq ha₂ zero_le_one hb₂ hzw₂] with x h1 h2 h3
  have hlhs : (L₁ w : TauCeti.UpperHalfSpace Em → ℝ) x =
      M₁ (uhsFrameHorizLp m Ω p w) x - M₂ (uhsFrameVertLp m Ω w) x :=
    (congrFun (congrArg (fun z : Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) ↦
      (z : TauCeti.UpperHalfSpace Em → ℝ)) hLw) x).trans h1
  refine hlhs.trans ((congrArg₂ (· - ·) h2 h3).trans ?_)
  dsimp only [a₁, a₂]
  ring

omit [MeasurableSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))]
  [BorelSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))] in
private lemma contMDiff_laplaceBeltrami_arsinhRatioFun (p : Fin m) :
    ContMDiff Jm 𝓘(ℝ) 1 (laplaceBeltrami Jm (arsinhRatioFun m p)) := by
  have heq : laplaceBeltrami Jm (arsinhRatioFun m p) =
      fun x ↦ (m : ℝ) * Real.tanh (arsinhRatioFun m p x) :=
    funext fun x ↦ by
      rw [laplaceBeltrami_arsinhRatioFun_eq_tanh, Real.tanh_eq_sinh_div_cosh]
  have htanh : ContDiff ℝ 1 Real.tanh := by
    have heq_t : Real.tanh = fun s ↦ Real.sinh s / Real.cosh s :=
      funext fun s ↦ Real.tanh_eq_sinh_div_cosh s
    rw [heq_t]
    exact (Real.contDiff_sinh.div Real.contDiff_cosh fun s ↦ (Real.cosh_pos s).ne').of_le
      le_top
  rw [heq]
  exact (contDiff_const.mul htanh).contMDiff.comp ((contMDiff_arsinhRatioFun m p).of_le (by simp))

private lemma integral_inner_grad_laplace_arsinhRatioFun (Ω : Opens (TauCeti.UpperHalfSpace Em))
    (p : Fin m) (w : SobolevH10 Jm Ω) :
    ∫ x, SobolevH10.toLp w x ^ 2 *
          inner ℝ (mgradient Jm (arsinhRatioFun m p) x)
            (mgradient Jm (laplaceBeltrami Jm (arsinhRatioFun m p)) x)
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) =
      (m : ℝ) * ∫ x, SobolevH10.toLp w x ^ 2 * (1 + ratioFun m p x ^ 2)⁻¹
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) := by
  refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans
    (integral_const_mul (m : ℝ) _)
  rw [inner_mgradient_arsinhRatioFun_laplaceBeltrami m p x, div_eq_mul_inv]
  ring

private lemma norm_sq_laplaceMulLp_arsinhRatioFun (Ω : Opens (TauCeti.UpperHalfSpace Em))
    (p : Fin m) {Cl : ℝ} (hCl : 0 ≤ Cl)
    (hl_b : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)),
      |laplaceBeltrami Jm (arsinhRatioFun m p) x| ≤ Cl)
    (w : SobolevH10 Jm Ω) :
    ‖laplaceMulLp Ω ((contMDiff_arsinhRatioFun m p).of_le (by simp)) hCl hl_b w‖ ^ 2 =
      (m : ℝ) ^ 2 * ∫ x, SobolevH10.toLp w x ^ 2 *
          (ratioFun m p x ^ 2 / (1 + ratioFun m p x ^ 2))
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) := by
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine (integral_congr_ae ?_).trans (integral_const_mul ((m : ℝ) ^ 2) _)
  filter_upwards [laplaceMulLp_ae_eq Ω
      ((contMDiff_arsinhRatioFun m p).of_le (by simp)) hCl hl_b w] with x hx
  have hsq : ‖laplaceMulLp Ω ((contMDiff_arsinhRatioFun m p).of_le (by simp)) hCl hl_b w x‖ ^ 2 =
      (laplaceBeltrami Jm (arsinhRatioFun m p) x * SobolevH10.toLp w x) ^ 2 :=
    (congrArg (fun t : ℝ ↦ ‖t‖ ^ 2) hx).trans (by rw [Real.norm_eq_abs, sq_abs])
  refine hsq.trans ?_
  rw [laplaceBeltrami_arsinhRatioFun, mul_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity)]
  ring

private lemma norm_sq_gradDotLp_arsinhRatioFun (Ω : Opens (TauCeti.UpperHalfSpace Em))
    (p : Fin m) {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hg_b : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)),
      ‖mgradient Jm (arsinhRatioFun m p) x‖ ≤ Cg)
    (w : SobolevH10 Jm Ω) :
    ‖gradDotLp Ω ((contMDiff_arsinhRatioFun m p).of_le (by simp)) hCg hg_b w‖ ^ 2 =
      ∫ x, (1 + ratioFun m p x ^ 2)⁻¹ *
          (uhsFrameHorizLp m Ω p w x - ratioFun m p x * uhsFrameVertLp m Ω w x) ^ 2
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) := by
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  rw [← Lp.integral_norm_sq_eq_norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [gradDotLp_arsinhRatioFun_ae_eq Ω p hCg hg_b w] with x hx
  have hsq : ‖gradDotLp Ω ((contMDiff_arsinhRatioFun m p).of_le (by simp)) hCg hg_b w x‖ ^ 2 =
      ((Real.sqrt (1 + ratioFun m p x ^ 2))⁻¹ *
        (uhsFrameHorizLp m Ω p w x - ratioFun m p x * uhsFrameVertLp m Ω w x)) ^ 2 :=
    (congrArg (fun t : ℝ ↦ ‖t‖ ^ 2) hx).trans (by rw [Real.norm_eq_abs, sq_abs])
  refine hsq.trans ?_
  rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]

end

/-- Exact `chengYangDiv` norm identity for `f_p = arsinh (x_p / x_n)` (`\ref{main ine4}`). -/
theorem norm_sq_chengYangDiv_arsinhRatioFun_eq (Ω : Opens (TauCeti.UpperHalfSpace Em))
    [MeasurableSpace (TauCeti.UpperHalfSpace Em)] [BorelSpace (TauCeti.UpperHalfSpace Em)]
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em)))) (p : Fin m)
    (w : SobolevH10 Jm Ω) :
    ‖chengYangDiv Ω hcomp ((contMDiff_arsinhRatioFun m p).of_le (by simp)) w‖ ^ 2 =
      4 * ∫ x, (1 + ratioFun m p x ^ 2)⁻¹ *
            (uhsFrameHorizLp m Ω p w x - ratioFun m p x * uhsFrameVertLp m Ω w x) ^ 2
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) -
        (m : ℝ) ^ 2 * ∫ x, SobolevH10.toLp w x ^ 2 *
            (ratioFun m p x ^ 2 / (1 + ratioFun m p x ^ 2))
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) -
        2 * (m : ℝ) * ∫ x, SobolevH10.toLp w x ^ 2 * (1 + ratioFun m p x ^ 2)⁻¹
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) := by
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  have hCg : 0 ≤ (1 : ℝ) := zero_le_one
  have hg_b : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)),
      ‖mgradient Jm (arsinhRatioFun m p) x‖ ≤ (1 : ℝ) := fun x _ ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_mgradient_arsinhRatioFun, Real.sqrt_one]
  have hCl : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hl_b : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)),
      |laplaceBeltrami Jm (arsinhRatioFun m p) x| ≤ (m : ℝ) := fun x _ ↦ by
    rw [laplaceBeltrami_arsinhRatioFun, abs_mul, Nat.abs_cast]
    exact mul_le_of_le_one_right (Nat.cast_nonneg m) (ratio_div_sqrt_abs_le_one _)
  have hCgl : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hgl_b : ∀ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)),
      |inner ℝ (mgradient Jm (arsinhRatioFun m p) x)
        (mgradient Jm (laplaceBeltrami Jm (arsinhRatioFun m p)) x)| ≤ (m : ℝ) := fun x _ ↦ by
    rw [inner_mgradient_arsinhRatioFun_laplaceBeltrami m p x, abs_div, Nat.abs_cast,
      abs_of_pos (by positivity)]
    exact div_le_self (Nat.cast_nonneg m) (by linarith [sq_nonneg (ratioFun m p x)])
  have hdiv := chengYangDiv_eq_chengYangDivOp Ω hcomp
    ((contMDiff_arsinhRatioFun m p).of_le (by simp)) hCg hCl hg_b hl_b
  have hexp := norm_sq_chengYangDivOp_of_bounded_grad_laplace Ω
    ((contMDiff_arsinhRatioFun m p).of_le (by simp))
    (contMDiff_laplaceBeltrami_arsinhRatioFun p) hCg hCl hCgl hg_b hl_b hgl_b w
  have hGD := norm_sq_gradDotLp_arsinhRatioFun Ω p hCg hg_b w
  have hIGL := integral_inner_grad_laplace_arsinhRatioFun Ω p w
  have hLM := norm_sq_laplaceMulLp_arsinhRatioFun Ω p hCl hl_b w
  have hsq : ‖chengYangDiv Ω hcomp ((contMDiff_arsinhRatioFun m p).of_le (by simp)) w‖ ^ 2 =
      ‖chengYangDivOp Ω ((contMDiff_arsinhRatioFun m p).of_le (by simp))
        hCg hCl hg_b hl_b w‖ ^ 2 :=
    congrArg (fun t : Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) ↦ ‖t‖ ^ 2)
      (DFunLike.congr_fun hdiv w)
  have hIGL' : ∫ x, SobolevH10.toLp w x ^ 2 *
        inner ℝ (mgradient Jm (arsinhRatioFun m p) x)
          (mgradient Jm (laplaceBeltrami Jm (arsinhRatioFun m p)) x)
      ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) =
    (m : ℝ) * ∫ x, SobolevH10.toLp w x ^ 2 * (1 + ratioFun m p x ^ 2)⁻¹
      ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) := hIGL
  have hfin : ‖chengYangDivOp Ω ((contMDiff_arsinhRatioFun m p).of_le (by simp))
        hCg hCl hg_b hl_b w‖ ^ 2 =
      4 * ∫ x, (1 + ratioFun m p x ^ 2)⁻¹ *
            (uhsFrameHorizLp m Ω p w x - ratioFun m p x * uhsFrameVertLp m Ω w x) ^ 2
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) -
        2 * ((m : ℝ) * ∫ x, SobolevH10.toLp w x ^ 2 * (1 + ratioFun m p x ^ 2)⁻¹
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) -
        (m : ℝ) ^ 2 * ∫ x, SobolevH10.toLp w x ^ 2 *
            (ratioFun m p x ^ 2 / (1 + ratioFun m p x ^ 2))
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) :=
    hexp.trans (congrArg₂ (· - ·)
      (congrArg₂ (· - ·) (congrArg (4 * ·) hGD) (congrArg (2 * ·) hIGL')) hLM)
  have hassoc : 4 * ∫ x, (1 + ratioFun m p x ^ 2)⁻¹ *
          (uhsFrameHorizLp m Ω p w x - ratioFun m p x * uhsFrameVertLp m Ω w x) ^ 2
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) -
        2 * ((m : ℝ) * ∫ x, SobolevH10.toLp w x ^ 2 * (1 + ratioFun m p x ^ 2)⁻¹
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) -
        (m : ℝ) ^ 2 * ∫ x, SobolevH10.toLp w x ^ 2 *
            (ratioFun m p x ^ 2 / (1 + ratioFun m p x ^ 2))
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) =
      4 * ∫ x, (1 + ratioFun m p x ^ 2)⁻¹ *
          (uhsFrameHorizLp m Ω p w x - ratioFun m p x * uhsFrameVertLp m Ω w x) ^ 2
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) -
        (m : ℝ) ^ 2 * ∫ x, SobolevH10.toLp w x ^ 2 *
            (ratioFun m p x ^ 2 / (1 + ratioFun m p x ^ 2))
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) -
        2 * (m : ℝ) * ∫ x, SobolevH10.toLp w x ^ 2 * (1 + ratioFun m p x ^ 2)⁻¹
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) := by
    ring
  exact hsq.trans (hfin.trans hassoc)

end UHSFrameSection

end Papers.arxiv_2604_20343

end
