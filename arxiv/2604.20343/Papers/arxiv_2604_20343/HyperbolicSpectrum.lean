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

public import PaperLib.Analysis.Spectral.CompactCoercive
public import PaperLib.Analysis.Spectral.VariationalInertia
public import PaperLib.Geometry.Riemannian.DirichletBuckling
public import Papers.arxiv_2604_20343.HyperbolicPoincare

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Discrete Dirichlet Eigenbasis on Bounded Hyperbolic Domains

Constructs the orthonormal $L^2(\Omega)$ Dirichlet Laplacian eigenbasis and identifies its
eigenvalue sequence with the Courant–Fischer variational sequence `dirichletEigenvalue Jm Ω k`
for any nonempty bounded open domain `Ω : Opens (UpperHalfSpace (EuclideanSpace ℝ (Fin m)))`
($m \ge 0$, dimension $n = m + 1 \ge 1$).

## Strategy

Rather than proving Rellich–Kondrachov from scratch on `UpperHalfSpace`, we transfer via the
canonical open embedding `UpperHalfSpace.coe : UpperHalfSpace Em → WithLp 2 (Em × ℝ)` to the
bounded Euclidean open set `uhsToModelOpens Ω`, factor `SobolevH10.toLp` through
`TauCeti.W1p0.valueL`, invoke `TauCeti.W1p0.isCompactOperator_valueL`, and apply
`IsCoercive.exists_hilbertBasis_rangeClosure_nat_forall_apply_eq_smul_inner` together with
`LinearMap.BilinForm.courantFischer_eq_eigenvalue_of_b_orthonormal`.

## Main declarations

* `uhsToModelOpens`: bounded open image of `Ω` in the Euclidean model space `WithLp 2 (Em × ℝ)`.
* `isCompactOperator_toLp_uhs`: Rellich–Kondrachov compactness of `SobolevH10.toLp` on bounded `Ω`.
* `not_finiteDimensional_rangeClosure_toLp_uhs`: infinite dimensionality of the `L²` range closure.
* `exists_hyperbolic_dirichlet_eigenbasis`: full `ℕ`-indexed orthonormal Dirichlet eigenbasis
  realizing `dirichletEigenvalue Jm Ω k` together with the orthogonal-complement Rayleigh lower
  bound needed for the Cheng–Yang inequality.

## Source correspondence

* Supports the spectral setup (`L49–52`, `L108–125`, `L155–165`) for Theorem 1 (`\ref{main thm1}`),
  Corollary 1, and Theorem 2 (`\ref{main thm2}`) of `arXiv:2604.20343`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TopologicalSpace TauCeti TauCeti.Manifold
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Topology

namespace Papers.arxiv_2604_20343

section CompactEmbedding

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

variable {m : ℕ}

local notation "Em" => EuclideanSpace ℝ (Fin m)
local notation "Pm" => WithLp 2 (Em × ℝ)
local notation "Jm" => 𝓘(ℝ, Pm)

/-- Open image of `Ω : Opens (UpperHalfSpace Em)` inside the flat Euclidean model space
`Pm = WithLp 2 (Em × ℝ)`. -/
def uhsToModelOpens (Ω : Opens (TauCeti.UpperHalfSpace Em)) : Opens Pm :=
  ⟨TauCeti.UpperHalfSpace.coe '' (Ω : Set (TauCeti.UpperHalfSpace Em)),
    (TauCeti.isOpenEmbedding_upperHalfSpace_coe (E := Em)).isOpenMap _ Ω.isOpen⟩

theorem mem_uhsToModelOpens_iff {Ω : Opens (TauCeti.UpperHalfSpace Em)} {p : Pm} :
    p ∈ (uhsToModelOpens Ω : Set Pm) ↔
      ∃ x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)), (x : Pm) = p :=
  Iff.rfl

theorem height_pos_of_mem_uhsToModelOpens {Ω : Opens (TauCeti.UpperHalfSpace Em)} {p : Pm}
    (hp : p ∈ (uhsToModelOpens Ω : Set Pm)) : 0 < p.snd := by
  obtain ⟨x, _, rfl⟩ := (mem_uhsToModelOpens_iff.mp hp)
  rw [TauCeti.UpperHalfSpace.snd_coe]
  exact TauCeti.UpperHalfSpace.height_pos x

theorem isBounded_uhsToModelOpens {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em)))) :
    Bornology.IsBounded (uhsToModelOpens Ω : Set Pm) := by
  have himg_comp : IsCompact (TauCeti.UpperHalfSpace.coe ''
      closure (Ω : Set (TauCeti.UpperHalfSpace Em))) :=
    hcomp.image TauCeti.UpperHalfSpace.contMDiff_coe.continuous
  exact himg_comp.isBounded.subset (image_mono subset_closure)

private lemma coe_preimage_eq_of_subset_pos {K : Set Pm} (hK : K ⊆ {p : Pm | 0 < p.snd}) :
    TauCeti.UpperHalfSpace.coe '' (TauCeti.UpperHalfSpace.coe ⁻¹' K) = K := by
  ext p
  simp only [mem_image, mem_preimage]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact hx
  · intro hp
    exact ⟨TauCeti.UpperHalfSpace.mk p (hK hp), by simpa using hp,
      TauCeti.UpperHalfSpace.coe_mk p _⟩

private lemma isCompact_preimage_coe_of_isCompact {K : Set Pm} (hK_comp : IsCompact K)
    (hK_pos : K ⊆ {p : Pm | 0 < p.snd}) :
    IsCompact ((TauCeti.UpperHalfSpace.coe : TauCeti.UpperHalfSpace Em → Pm) ⁻¹' K) := by
  rw [(TauCeti.isOpenEmbedding_upperHalfSpace_coe (E := Em)).isInducing.isCompact_iff,
    coe_preimage_eq_of_subset_pos hK_pos]
  exact hK_comp

private def extTestFun {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (φ : SmoothCompactSupport Jm Ω) : Pm → ℝ :=
  fun p ↦ if hp : 0 < p.snd then φ (TauCeti.UpperHalfSpace.mk p hp) else 0

private lemma extTestFun_coe {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (φ : SmoothCompactSupport Jm Ω) (x : TauCeti.UpperHalfSpace Em) :
    extTestFun φ (x : Pm) = φ x := by
  have hp : 0 < (x : Pm).snd := by
    rw [TauCeti.UpperHalfSpace.snd_coe]
    exact TauCeti.UpperHalfSpace.height_pos x
  change (if hp' : 0 < (x : Pm).snd then φ (TauCeti.UpperHalfSpace.mk (x : Pm) hp') else 0) = φ x
  rw [dite_eq_left_of_eq_true (eq_true hp), TauCeti.UpperHalfSpace.mk_coe]

private lemma extTestFun_eq_zero_of_notMem {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (φ : SmoothCompactSupport Jm Ω) {p : Pm}
    (hp : p ∉ TauCeti.UpperHalfSpace.coe '' tsupport (φ : TauCeti.UpperHalfSpace Em → ℝ)) :
    extTestFun φ p = 0 := by
  dsimp only [extTestFun]
  split_ifs with hpos
  · apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact hp ⟨TauCeti.UpperHalfSpace.mk p hpos, hmem, TauCeti.UpperHalfSpace.coe_mk p hpos⟩
  · rfl

private lemma tsupport_extTestFun_subset_image {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (φ : SmoothCompactSupport Jm Ω) :
    tsupport (extTestFun φ) ⊆
      TauCeti.UpperHalfSpace.coe '' tsupport (φ : TauCeti.UpperHalfSpace Em → ℝ) := by
  have hK_comp : IsCompact
      (TauCeti.UpperHalfSpace.coe '' tsupport (φ : TauCeti.UpperHalfSpace Em → ℝ)) :=
    φ.hasCompactSupport.isCompact.image TauCeti.UpperHalfSpace.contMDiff_coe.continuous
  refine closure_minimal (fun p hp ↦ ?_) hK_comp.isClosed
  by_contra hnot
  exact hp (extTestFun_eq_zero_of_notMem φ hnot)

private lemma hasCompactSupport_extTestFun {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (φ : SmoothCompactSupport Jm Ω) : HasCompactSupport (extTestFun φ) :=
  HasCompactSupport.of_support_subset_isCompact
    (φ.hasCompactSupport.isCompact.image TauCeti.UpperHalfSpace.contMDiff_coe.continuous)
    (fun _ hp ↦ (subset_tsupport _).trans (tsupport_extTestFun_subset_image φ) hp)

private lemma tsupport_extTestFun_subset_opens {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (φ : SmoothCompactSupport Jm Ω) :
    tsupport (extTestFun φ) ⊆ (uhsToModelOpens Ω : Set Pm) :=
  (tsupport_extTestFun_subset_image φ).trans (image_mono φ.tsupport_subset)

private lemma contDiff_extTestFun {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (φ : SmoothCompactSupport Jm Ω) : ContDiff ℝ ∞ (extTestFun φ) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : 0 < p.snd
  · let g : TauCeti.upperHalfSpaceOpens Em → ℝ :=
      fun y ↦ φ (TauCeti.UpperHalfSpace.mk y.1 (TauCeti.mem_upperHalfSpaceOpens.mp y.2))
    have h_eq_ext : extTestFun φ = Subtype.val.extend g (0 : Pm → ℝ) := by
      ext q
      by_cases hq : 0 < q.snd
      · let y : TauCeti.upperHalfSpaceOpens Em := ⟨q, TauCeti.mem_upperHalfSpaceOpens.mpr hq⟩
        have h1 : extTestFun φ q = φ (TauCeti.UpperHalfSpace.mk q hq) :=
          dite_eq_left_of_eq_true (eq_true hq)
        have h2 : Subtype.val.extend g (0 : Pm → ℝ) q = g y :=
          Subtype.val_injective.extend_apply g (0 : Pm → ℝ) y
        exact h1.trans h2.symm
      · have hnot : q ∉ Set.range (Subtype.val : TauCeti.upperHalfSpaceOpens Em → Pm) := by
          rintro ⟨y, rfl⟩
          exact hq (TauCeti.mem_upperHalfSpaceOpens.mp y.2)
        refine (dite_eq_right_of_eq_false (eq_false hq)).trans ?_
        exact (Function.extend_apply' g (0 : Pm → ℝ) q hnot).symm
    let x : TauCeti.upperHalfSpaceOpens Em := ⟨p, TauCeti.mem_upperHalfSpaceOpens.mpr hp⟩
    have hmk_coe : TauCeti.UpperHalfSpace.coe ∘
        (fun y : TauCeti.upperHalfSpaceOpens Em ↦
          TauCeti.UpperHalfSpace.mk y.1 (TauCeti.mem_upperHalfSpaceOpens.mp y.2)) =
        (Subtype.val : TauCeti.upperHalfSpaceOpens Em → Pm) :=
      funext fun y ↦ TauCeti.UpperHalfSpace.coe_mk y.1 _
    have hmk : ContMDiff Jm Jm ∞
        (fun y : TauCeti.upperHalfSpaceOpens Em ↦
          TauCeti.UpperHalfSpace.mk y.1 (TauCeti.mem_upperHalfSpaceOpens.mp y.2)) :=
      TauCeti.UpperHalfSpace.contMDiff_coe_comp_iff.1 (by
        rw [hmk_coe]
        exact contMDiff_subtype_val (I := Jm))
    have hg_cont : ContMDiffAt Jm 𝓘(ℝ) ∞ g x :=
      ((φ.contMDiff).comp hmk).contMDiffAt
    have hcontM : ContMDiffAt Jm 𝓘(ℝ) ∞ (extTestFun φ) (x : Pm) := by
      rw [h_eq_ext]
      exact hg_cont.extend_subtypeVal 0
    exact contMDiffAt_iff_contDiffAt.mp hcontM
  · have hK_comp : IsCompact
        (TauCeti.UpperHalfSpace.coe '' tsupport (φ : TauCeti.UpperHalfSpace Em → ℝ)) :=
      φ.hasCompactSupport.isCompact.image TauCeti.UpperHalfSpace.contMDiff_coe.continuous
    have hp_not : p ∉
        TauCeti.UpperHalfSpace.coe '' tsupport (φ : TauCeti.UpperHalfSpace Em → ℝ) := by
      rintro ⟨x, _, rfl⟩
      exact hp (by rw [TauCeti.UpperHalfSpace.snd_coe]; exact TauCeti.UpperHalfSpace.height_pos x)
    have hev : extTestFun φ =ᶠ[𝓝 p] 0 := by
      filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hp_not] with q hq
      exact extTestFun_eq_zero_of_notMem φ hq
    exact contDiffAt_const.congr_of_eventuallyEq hev

private def smoothToTestFun {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (φ : SmoothCompactSupport Jm Ω) : 𝓓(uhsToModelOpens Ω, ℝ) :=
  ⟨extTestFun φ, contDiff_extTestFun φ, hasCompactSupport_extTestFun φ,
    tsupport_extTestFun_subset_opens φ⟩

private lemma smoothToTestFun_coe {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (φ : SmoothCompactSupport Jm Ω) (p : Pm) :
    (smoothToTestFun φ : Pm → ℝ) p = extTestFun φ p :=
  rfl

private lemma smoothToTestFun_add {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (φ₁ φ₂ : SmoothCompactSupport Jm Ω) :
    smoothToTestFun (φ₁ + φ₂) = smoothToTestFun φ₁ + smoothToTestFun φ₂ := by
  ext p
  change extTestFun (φ₁ + φ₂) p = extTestFun φ₁ p + extTestFun φ₂ p
  dsimp only [extTestFun]
  split_ifs <;> simp

private lemma smoothToTestFun_smul {Ω : Opens (TauCeti.UpperHalfSpace Em)} (c : ℝ)
    (φ : SmoothCompactSupport Jm Ω) :
    smoothToTestFun (c • φ) = c • smoothToTestFun φ := by
  ext p
  change extTestFun (c • φ) p = c * extTestFun φ p
  dsimp only [extTestFun]
  split_ifs <;> simp

section

variable [MeasurableSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))]
  [BorelSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))]

private lemma setIntegral_uhsToModelOpens_eq {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    {g : Pm → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ p, 0 ≤ g p)
    (hg_supp : HasCompactSupport g) (hg_sub : tsupport g ⊆ (uhsToModelOpens Ω : Set Pm)) :
    ∫ p in (uhsToModelOpens Ω : Set Pm), g p ∂volume =
      ∫ x : TauCeti.UpperHalfSpace Em,
        TauCeti.UpperHalfSpace.height x ^ (m + 1) * g (x : Pm)
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) := by
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  have hK_pos : tsupport g ⊆ {p : Pm | 0 < p.snd} := fun p hp ↦
    height_pos_of_mem_uhsToModelOpens (hg_sub hp)
  have hsupp_coe : HasCompactSupport (fun x : TauCeti.UpperHalfSpace Em ↦
      TauCeti.UpperHalfSpace.height x ^ (m + 1) * g (x : Pm)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_preimage_coe_of_isCompact hg_supp.isCompact hK_pos) fun x hx ↦ ?_
    exact subset_tsupport g (fun h0 ↦ hx (by simp [h0]))
  have hint_R : Integrable (fun x : TauCeti.UpperHalfSpace Em ↦
      TauCeti.UpperHalfSpace.height x ^ (m + 1) * g (x : Pm))
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
    ((contMDiff_height.continuous.pow (m + 1)).mul
      (hg_cont.comp TauCeti.UpperHalfSpace.contMDiff_coe.continuous)
      ).integrable_of_hasCompactSupport hsupp_coe
  have hint_L : IntegrableOn g (uhsToModelOpens Ω : Set Pm) volume :=
    (hg_cont.integrable_of_hasCompactSupport hg_supp).integrableOn
  have h_nn_R : ∀ᵐ x ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em),
      0 ≤ TauCeti.UpperHalfSpace.height x ^ (m + 1) * g (x : Pm) :=
    Eventually.of_forall fun x ↦
      mul_nonneg (pow_nonneg (TauCeti.UpperHalfSpace.height_pos x).le _) (hg_nn (x : Pm))
  have h_nn_L : ∀ᵐ p ∂volume.restrict (uhsToModelOpens Ω : Set Pm), 0 ≤ g p :=
    Eventually.of_forall hg_nn
  have hF_meas : Measurable (fun p : Pm ↦ ENNReal.ofReal (p.snd ^ (m + 1) * g p)) :=
    (((WithLp.sndL 2 ℝ Em ℝ).continuous.pow (m + 1)).mul hg_cont).measurable.ennreal_ofReal
  have hpos_meas : MeasurableSet {p : Pm | 0 < p.snd} :=
    (isOpen_lt continuous_const (WithLp.sndL 2 ℝ Em ℝ).continuous).measurableSet
  have hlint_R : ∫⁻ x : TauCeti.UpperHalfSpace Em,
        ENNReal.ofReal (TauCeti.UpperHalfSpace.height x ^ (m + 1) * g (x : Pm))
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) =
      ∫⁻ p in (uhsToModelOpens Ω : Set Pm), ENNReal.ofReal (g p) ∂volume := by
    have hstep1 := lintegral_riemannianVolume_upperHalfSpace Em hF_meas
    simp only [TauCeti.UpperHalfSpace.snd_coe] at hstep1
    rw [hstep1]
    have hhalf_eq : ∫⁻ p in {p : Pm | 0 < p.snd},
          ENNReal.ofReal (p.snd⁻¹ ^ (Module.finrank ℝ Em + 1)) *
            ENNReal.ofReal (p.snd ^ (m + 1) * g p) ∂volume =
        ∫⁻ p in {p : Pm | 0 < p.snd}, ENNReal.ofReal (g p) ∂volume := by
      refine setLIntegral_congr_fun hpos_meas fun p (hp : 0 < p.snd) ↦ ?_
      have hdim : Module.finrank ℝ Em = m := finrank_euclideanSpace_fin
      rw [hdim, ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hp.le) _), ← mul_assoc,
        ← mul_pow, inv_mul_cancel₀ hp.ne', one_pow, one_mul]
    rw [hhalf_eq]
    have hsub_open : (uhsToModelOpens Ω : Set Pm) ⊆ {p : Pm | 0 < p.snd} :=
      fun _ hp ↦ height_pos_of_mem_uhsToModelOpens hp
    rw [← lintegral_indicator hpos_meas,
      ← lintegral_indicator (uhsToModelOpens Ω).isOpen.measurableSet]
    refine lintegral_congr fun p ↦ ?_
    by_cases hpΩ : p ∈ (uhsToModelOpens Ω : Set Pm)
    · rw [indicator_of_mem hpΩ, indicator_of_mem (hsub_open hpΩ)]
    · have hg0 : g p = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hpΩ (hg_sub h)
      rw [indicator_of_notMem hpΩ]
      by_cases hp0 : 0 < p.snd <;> simp [hp0, hg0]
  have hnn_L : 0 ≤ ∫ p in (uhsToModelOpens Ω : Set Pm), g p ∂volume :=
    integral_nonneg fun p ↦ hg_nn p
  have hnn_R : 0 ≤ ∫ x : TauCeti.UpperHalfSpace Em,
      TauCeti.UpperHalfSpace.height x ^ (m + 1) * g (x : Pm)
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) :=
    integral_nonneg fun x ↦
      mul_nonneg (pow_nonneg (TauCeti.UpperHalfSpace.height_pos x).le _) (hg_nn (x : Pm))
  have hofReal_eq : ENNReal.ofReal (∫ p in (uhsToModelOpens Ω : Set Pm), g p ∂volume) =
      ENNReal.ofReal (∫ x : TauCeti.UpperHalfSpace Em,
        TauCeti.UpperHalfSpace.height x ^ (m + 1) * g (x : Pm)
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_L h_nn_L,
      ofReal_integral_eq_lintegral_ofReal hint_R h_nn_R]
    exact hlint_R.symm
  exact le_antisymm
    ((ENNReal.ofReal_le_ofReal_iff hnn_R).mp hofReal_eq.le)
    ((ENNReal.ofReal_le_ofReal_iff hnn_L).mp hofReal_eq.symm.le)

private def preToW1p0Linear (Ω : Opens (TauCeti.UpperHalfSpace Em)) :
    PreSobolevH10 Jm Ω →ₗ[ℝ] W1p0 (volume : Measure Pm) (uhsToModelOpens Ω) 2 where
  toFun u :=
    let φ := PreSobolevH10.ofPre u
    ⟨W1p.ofTestFunctionₗ volume (uhsToModelOpens Ω) 2 (smoothToTestFun φ),
      W1p.ofTestFunctionₗ_mem_w1p0Submodule (smoothToTestFun φ)⟩
  map_add' u₁ u₂ := by
    refine Subtype.ext ?_
    have h1 : PreSobolevH10.ofPre (u₁ + u₂) =
        PreSobolevH10.ofPre u₁ + PreSobolevH10.ofPre u₂ :=
      (PreSobolevH10.ofPre (I := Jm) (Ω := Ω)).map_add u₁ u₂
    have h2 : smoothToTestFun (PreSobolevH10.ofPre (u₁ + u₂)) =
        smoothToTestFun (PreSobolevH10.ofPre u₁) +
          smoothToTestFun (PreSobolevH10.ofPre u₂) := by
      rw [h1, smoothToTestFun_add]
    exact (congrArg (W1p.ofTestFunctionₗ volume (uhsToModelOpens Ω) 2) h2).trans
      ((W1p.ofTestFunctionₗ volume (uhsToModelOpens Ω) 2).map_add _ _)
  map_smul' c u := by
    refine Subtype.ext ?_
    have h1 : PreSobolevH10.ofPre (c • u) = c • PreSobolevH10.ofPre u :=
      (PreSobolevH10.ofPre (I := Jm) (Ω := Ω)).map_smul c u
    have h2 : smoothToTestFun (PreSobolevH10.ofPre (c • u)) =
        c • smoothToTestFun (PreSobolevH10.ofPre u) := by
      rw [h1, smoothToTestFun_smul]
    exact (congrArg (W1p.ofTestFunctionₗ volume (uhsToModelOpens Ω) 2) h2).trans
      ((W1p.ofTestFunctionₗ volume (uhsToModelOpens Ω) 2).map_smul c _)

omit [MeasurableSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))]
  [BorelSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))] in
private lemma preToW1p0Linear_coe (Ω : Opens (TauCeti.UpperHalfSpace Em))
    (u : PreSobolevH10 Jm Ω) :
    ((preToW1p0Linear Ω u : W1p0 (volume : Measure Pm) (uhsToModelOpens Ω) 2) :
        W1p (volume : Measure Pm) (uhsToModelOpens Ω) 2) =
      W1p.ofTestFunctionₗ volume (uhsToModelOpens Ω) 2
        (smoothToTestFun (PreSobolevH10.ofPre u)) :=
  rfl

private lemma preToW1p0Linear_val_sq_le {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em))))
    (φ : SmoothCompactSupport Jm Ω) :
    ‖W1p.value (W1p.ofTestFunctionₗ volume (uhsToModelOpens Ω) 2 (smoothToTestFun φ))‖ ^ 2 ≤
      tMax Ω ^ (m + 1) * massBilinForm Jm Ω φ φ := by
  let _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  let ψ := smoothToTestFun φ
  have hval_int :
      ‖W1p.value (W1p.ofTestFunctionₗ volume (uhsToModelOpens Ω) 2 ψ)‖ ^ 2 =
        ∫ p in (uhsToModelOpens Ω : Set Pm), ψ p ^ 2 ∂volume := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) ψ] with p hp
    rw [hp]
  have hval_sub : tsupport (fun p : Pm ↦ ψ p ^ 2) ⊆ (uhsToModelOpens Ω : Set Pm) := by
    refine (closure_mono ?_).trans ψ.tsupport_subset
    intro p hp h0
    exact hp (by simp [h0])
  have hval_hyp : ∫ p in (uhsToModelOpens Ω : Set Pm), ψ p ^ 2 ∂volume =
      ∫ x : TauCeti.UpperHalfSpace Em,
        TauCeti.UpperHalfSpace.height x ^ (m + 1) * φ x ^ 2
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) := by
    have h1 := setIntegral_uhsToModelOpens_eq (Ω := Ω) (g := fun p : Pm ↦ ψ p ^ 2)
      (ψ.continuous.pow 2) (fun _ ↦ sq_nonneg _)
      (HasCompactSupport.comp_left ψ.hasCompactSupport (zero_pow two_ne_zero)) hval_sub
    refine h1.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
    dsimp only
    rw [smoothToTestFun_coe, extTestFun_coe]
  rw [hval_int, hval_hyp, massBilinForm_apply, ← integral_const_mul]
  refine integral_mono ?_ ((integrable_mul_smoothCompact Jm φ φ).const_mul _) fun x ↦ ?_
  · refine ((contMDiff_height.continuous.pow (m + 1)).mul (φ.continuous.pow 2)
      ).integrable_of_hasCompactSupport ?_
    exact HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact
      fun y hy ↦ subset_tsupport _ (fun h0 ↦ hy (by simp [h0]))
  · by_cases hx : x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em))
    · have hht : TauCeti.UpperHalfSpace.height x ≤ tMax Ω := height_le_tMax hcomp hx
      have hpow : TauCeti.UpperHalfSpace.height x ^ (m + 1) ≤ tMax Ω ^ (m + 1) :=
        pow_le_pow_left₀ (TauCeti.UpperHalfSpace.height_pos x).le hht _
      simpa only [sq] using mul_le_mul_of_nonneg_right hpow (sq_nonneg (φ x))
    · have h0 : φ x = 0 := φ.eq_zero_of_notMem hx
      simp [h0]

private lemma preToW1p0Linear_grad_sq_le {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em))))
    (φ : SmoothCompactSupport Jm Ω) :
    ‖W1p.gradient (W1p.ofTestFunctionₗ volume (uhsToModelOpens Ω) 2 (smoothToTestFun φ))‖ ^ 2 ≤
      ((tMin Ω)⁻¹ ^ 2 * tMax Ω ^ (m + 1)) * dirichletBilinForm Jm Ω φ φ := by
  let _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  have htmin : 0 < tMin Ω := tMin_pos hne hcomp
  let ψ := smoothToTestFun φ
  have hgrad_int :
      ‖W1p.gradient (W1p.ofTestFunctionₗ volume (uhsToModelOpens Ω) 2 ψ)‖ ^ 2 =
        ∫ p in (uhsToModelOpens Ω : Set Pm), ‖∇ (ψ : Pm → ℝ) p‖ ^ 2 ∂volume := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) (Omega := uhsToModelOpens Ω)
      2 ψ] with p hp
    rw [W1p.gradient_ofTestFunctionₗ, hp]
  have hgrad_supp : HasCompactSupport (fun p : Pm ↦ ‖∇ (ψ : Pm → ℝ) p‖ ^ 2) :=
    HasCompactSupport.comp_left
      (HasCompactSupport.comp_left ψ.hasCompactSupport.gradient norm_zero)
      (zero_pow two_ne_zero)
  have hgrad_sub : tsupport (fun p : Pm ↦ ‖∇ (ψ : Pm → ℝ) p‖ ^ 2) ⊆
      (uhsToModelOpens Ω : Set Pm) := by
    refine (closure_minimal ?_ (isClosed_tsupport (ψ : Pm → ℝ))).trans ψ.tsupport_subset
    intro p hp
    by_contra hnot
    exact hp (by simp [TauCeti.gradient_of_notMem_tsupport hnot])
  have hgrad_hyp : ∫ p in (uhsToModelOpens Ω : Set Pm), ‖∇ (ψ : Pm → ℝ) p‖ ^ 2 ∂volume =
      ∫ x : TauCeti.UpperHalfSpace Em,
        TauCeti.UpperHalfSpace.height x ^ (m + 1) * ‖∇ (ψ : Pm → ℝ) (x : Pm)‖ ^ 2
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) :=
    setIntegral_uhsToModelOpens_eq (Ω := Ω) (g := fun p : Pm ↦ ‖∇ (ψ : Pm → ℝ) p‖ ^ 2)
      ((continuous_gradient_testFunction ψ).norm.pow 2) (fun _ ↦ sq_nonneg _)
      hgrad_supp hgrad_sub
  have hgrad_id : ∀ x : TauCeti.UpperHalfSpace Em,
      TauCeti.UpperHalfSpace.height x ^ 2 * ‖∇ (ψ : Pm → ℝ) (x : Pm)‖ ^ 2 =
        ‖mgradient Jm (φ : TauCeti.UpperHalfSpace Em → ℝ) x‖ ^ 2 := fun x ↦ by
    have heq_fun : (ψ : Pm → ℝ) ∘ TauCeti.UpperHalfSpace.coe =
        (φ : TauCeti.UpperHalfSpace Em → ℝ) :=
      funext fun y ↦ (smoothToTestFun_coe φ (y : Pm)).trans (extTestFun_coe φ y)
    have hdiff : DifferentiableAt ℝ (ψ : Pm → ℝ) (x : Pm) :=
      (ψ.contDiff.differentiable (by simp)) (x : Pm)
    have hinner := inner_mgradient_upperHalfSpace_comp_coe hdiff hdiff
    rw [heq_fun] at hinner
    simpa only [real_inner_self_eq_norm_sq] using hinner.symm
  have hgrad_int_hyp : Integrable (fun x : TauCeti.UpperHalfSpace Em ↦
      TauCeti.UpperHalfSpace.height x ^ (m + 1) * ‖∇ (ψ : Pm → ℝ) (x : Pm)‖ ^ 2)
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) := by
    refine ((contMDiff_height.continuous.pow (m + 1)).mul
      ((continuous_gradient_testFunction ψ).norm.pow 2 |>.comp
        TauCeti.UpperHalfSpace.contMDiff_coe.continuous)).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_preimage_coe_of_isCompact hgrad_supp.isCompact
        (fun _ hp ↦ height_pos_of_mem_uhsToModelOpens (hgrad_sub hp))) fun x hx ↦ ?_
    exact subset_tsupport _ (fun h0 ↦ hx (by simp [h0]))
  rw [hgrad_int, hgrad_hyp, dirichletBilinForm_apply, ← integral_const_mul]
  refine integral_mono hgrad_int_hyp
    ((integrable_inner_mgradient_smoothCompact Jm φ φ).const_mul _) fun x ↦ ?_
  rw [real_inner_self_eq_norm_sq, ← hgrad_id x]
  by_cases hx : x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em))
  · have hlo : tMin Ω ≤ TauCeti.UpperHalfSpace.height x := tMin_le_height hcomp hx
    have hhi : TauCeti.UpperHalfSpace.height x ≤ tMax Ω := height_le_tMax hcomp hx
    have h1 : 1 ≤ (tMin Ω)⁻¹ ^ 2 * TauCeti.UpperHalfSpace.height x ^ 2 := by
      have hinv : (tMin Ω)⁻¹ * TauCeti.UpperHalfSpace.height x ≥ 1 := by
        rw [ge_iff_le, inv_mul_eq_div, one_le_div htmin]; exact hlo
      nlinarith [sq_nonneg ((tMin Ω)⁻¹ * TauCeti.UpperHalfSpace.height x - 1)]
    have hpow : TauCeti.UpperHalfSpace.height x ^ (m + 1) ≤ tMax Ω ^ (m + 1) :=
      pow_le_pow_left₀ (TauCeti.UpperHalfSpace.height_pos x).le hhi _
    have hmult : TauCeti.UpperHalfSpace.height x ^ (m + 1) ≤
        ((tMin Ω)⁻¹ ^ 2 * tMax Ω ^ (m + 1)) * TauCeti.UpperHalfSpace.height x ^ 2 := by
      calc TauCeti.UpperHalfSpace.height x ^ (m + 1)
          = 1 * TauCeti.UpperHalfSpace.height x ^ (m + 1) := (one_mul _).symm
        _ ≤ ((tMin Ω)⁻¹ ^ 2 * TauCeti.UpperHalfSpace.height x ^ 2) * (tMax Ω ^ (m + 1)) :=
            mul_le_mul h1 hpow (pow_nonneg (TauCeti.UpperHalfSpace.height_pos x).le _)
              (by positivity)
        _ = ((tMin Ω)⁻¹ ^ 2 * tMax Ω ^ (m + 1)) * TauCeti.UpperHalfSpace.height x ^ 2 := by
            ring
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hmult (sq_nonneg _)
  · have heq_f : TauCeti.UpperHalfSpace.height x ^ 2 * ‖∇ (ψ : Pm → ℝ) (x : Pm)‖ ^ 2 = 0 := by
      rw [hgrad_id x]
      have hnot : x ∉ tsupport (φ : TauCeti.UpperHalfSpace Em → ℝ) :=
        fun h ↦ hx (φ.tsupport_subset h)
      rw [mgradient_eq_zero_of_notMem_tsupport Jm hnot, norm_zero, zero_pow two_ne_zero]
    have hnorm0 : ‖∇ (ψ : Pm → ℝ) (x : Pm)‖ ^ 2 = 0 :=
      (mul_eq_zero.mp heq_f).resolve_left
        (pow_ne_zero 2 (TauCeti.UpperHalfSpace.height_pos x).ne')
    simp [hnorm0]

private lemma norm_preToW1p0Linear_le {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em))))
    (u : PreSobolevH10 Jm Ω) :
    ‖preToW1p0Linear Ω u‖ ≤
      Real.sqrt (max (tMax Ω ^ (m + 1)) ((tMin Ω)⁻¹ ^ 2 * tMax Ω ^ (m + 1))) * ‖u‖ := by
  let _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  let φ := PreSobolevH10.ofPre u
  let w : W1p (volume : Measure Pm) (uhsToModelOpens Ω) 2 :=
    W1p.ofTestFunctionₗ volume (uhsToModelOpens Ω) 2 (smoothToTestFun φ)
  have hnorm_w : ‖preToW1p0Linear Ω u‖ ^ 2 = ‖W1p.value w‖ ^ 2 + ‖W1p.gradient w‖ ^ 2 := by
    rw [← Submodule.norm_coe (x := preToW1p0Linear Ω u), preToW1p0Linear_coe]
    exact W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w
  have hval_le := preToW1p0Linear_val_sq_le hcomp φ
  have hgrad_le := preToW1p0Linear_grad_sq_le hne hcomp φ
  have htmax_nn : 0 ≤ tMax Ω := (tMax_pos hne hcomp).le
  have hCval_nn : 0 ≤ tMax Ω ^ (m + 1) := pow_nonneg htmax_nn _
  have hmax_nn : 0 ≤ max (tMax Ω ^ (m + 1)) ((tMin Ω)⁻¹ ^ 2 * tMax Ω ^ (m + 1)) :=
    le_trans hCval_nn (le_max_left _ _)
  have hsq_u : ‖u‖ ^ 2 = massBilinForm Jm Ω φ φ + dirichletBilinForm Jm Ω φ φ := by
    rw [← real_inner_self_eq_norm_sq, ← PreSobolevH10.toPre_ofPre u, PreSobolevH10.inner_toPre]
  have hsq_le : ‖preToW1p0Linear Ω u‖ ^ 2 ≤
      (Real.sqrt (max (tMax Ω ^ (m + 1)) ((tMin Ω)⁻¹ ^ 2 * tMax Ω ^ (m + 1))) * ‖u‖) ^ 2 := by
    calc ‖preToW1p0Linear Ω u‖ ^ 2
        = ‖W1p.value w‖ ^ 2 + ‖W1p.gradient w‖ ^ 2 := hnorm_w
      _ ≤ tMax Ω ^ (m + 1) * massBilinForm Jm Ω φ φ +
            ((tMin Ω)⁻¹ ^ 2 * tMax Ω ^ (m + 1)) * dirichletBilinForm Jm Ω φ φ :=
          add_le_add hval_le hgrad_le
      _ ≤ max (tMax Ω ^ (m + 1)) ((tMin Ω)⁻¹ ^ 2 * tMax Ω ^ (m + 1)) *
              massBilinForm Jm Ω φ φ +
            max (tMax Ω ^ (m + 1)) ((tMin Ω)⁻¹ ^ 2 * tMax Ω ^ (m + 1)) *
              dirichletBilinForm Jm Ω φ φ :=
          add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (massBilinForm_self_nonneg Ω φ))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (dirichletBilinForm_self_nonneg Ω φ))
      _ = max (tMax Ω ^ (m + 1)) ((tMin Ω)⁻¹ ^ 2 * tMax Ω ^ (m + 1)) *
            (massBilinForm Jm Ω φ φ + dirichletBilinForm Jm Ω φ φ) := by ring
      _ = (Real.sqrt (max (tMax Ω ^ (m + 1)) ((tMin Ω)⁻¹ ^ 2 * tMax Ω ^ (m + 1))) *
            ‖u‖) ^ 2 := by
          rw [← hsq_u, mul_pow, Real.sq_sqrt hmax_nn]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))).mp hsq_le

private def preToW1p0 (Ω : Opens (TauCeti.UpperHalfSpace Em))
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em)))) :
    PreSobolevH10 Jm Ω →L[ℝ] W1p0 (volume : Measure Pm) (uhsToModelOpens Ω) 2 :=
  LinearMap.mkContinuous (preToW1p0Linear Ω)
    (Real.sqrt (max (tMax Ω ^ (m + 1)) ((tMin Ω)⁻¹ ^ 2 * tMax Ω ^ (m + 1))))
    (norm_preToW1p0Linear_le hne hcomp)

private def uhsToW1p0 (Ω : Opens (TauCeti.UpperHalfSpace Em))
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em)))) :
    SobolevH10 Jm Ω →L[ℝ] W1p0 (volume : Measure Pm) (uhsToModelOpens Ω) 2 :=
  (preToW1p0 Ω hne hcomp).fromCompletion

private lemma uhsToW1p0_ofSmoothCompact {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em))))
    (φ : SmoothCompactSupport Jm Ω) :
    (uhsToW1p0 Ω hne hcomp (SobolevH10.ofSmoothCompact φ) :
        W1p (volume : Measure Pm) (uhsToModelOpens Ω) 2) =
      W1p.ofTestFunctionₗ volume (uhsToModelOpens Ω) 2 (smoothToTestFun φ) := by
  have h1 : uhsToW1p0 Ω hne hcomp (SobolevH10.ofSmoothCompact φ) =
      preToW1p0 Ω hne hcomp (PreSobolevH10.toPre φ) :=
    (congrArg (preToW1p0 Ω hne hcomp).fromCompletion
      (SobolevH10.ofSmoothCompact_apply (I := Jm) (Ω := Ω) φ)).trans
      ((preToW1p0 Ω hne hcomp).fromCompletion_apply_coe (PreSobolevH10.toPre φ))
  have h2a : preToW1p0 Ω hne hcomp (PreSobolevH10.toPre φ) =
      preToW1p0Linear Ω (PreSobolevH10.toPre φ) :=
    LinearMap.mkContinuous_apply (preToW1p0Linear Ω) _ (norm_preToW1p0Linear_le hne hcomp)
      (PreSobolevH10.toPre φ)
  have h2b : ((preToW1p0Linear Ω (PreSobolevH10.toPre φ) :
        W1p0 (volume : Measure Pm) (uhsToModelOpens Ω) 2) :
        W1p (volume : Measure Pm) (uhsToModelOpens Ω) 2) =
      W1p.ofTestFunctionₗ volume (uhsToModelOpens Ω) 2
        (smoothToTestFun (PreSobolevH10.ofPre (PreSobolevH10.toPre φ))) :=
    preToW1p0Linear_coe Ω (PreSobolevH10.toPre φ)
  have h2c : smoothToTestFun (PreSobolevH10.ofPre (PreSobolevH10.toPre φ)) =
      smoothToTestFun φ :=
    congrArg smoothToTestFun (PreSobolevH10.ofPre_toPre φ)
  have h2 : (preToW1p0 Ω hne hcomp (PreSobolevH10.toPre φ) :
        W1p (volume : Measure Pm) (uhsToModelOpens Ω) 2) =
      W1p.ofTestFunctionₗ volume (uhsToModelOpens Ω) 2 (smoothToTestFun φ) :=
    (congrArg Subtype.val h2a).trans (h2b.trans
      (congrArg (W1p.ofTestFunctionₗ volume (uhsToModelOpens Ω) 2) h2c))
  exact (congrArg Subtype.val h1).trans h2

private lemma indicator_coe_ae_eq_of_ae_eq {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    {f₁ f₂ : Pm → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hae : f₁ =ᵐ[(volume : Measure Pm).restrict (uhsToModelOpens Ω : Set Pm)] f₂) :
    (fun x : TauCeti.UpperHalfSpace Em ↦
        (Ω : Set _).indicator (f₁ ∘ TauCeti.UpperHalfSpace.coe) x)
      =ᵐ[riemannianVolume Jm (TauCeti.UpperHalfSpace Em)]
    fun x : TauCeti.UpperHalfSpace Em ↦
        (Ω : Set _).indicator (f₂ ∘ TauCeti.UpperHalfSpace.coe) x := by
  classical
  let _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  let S : Set Pm := {p : Pm | p ∈ (uhsToModelOpens Ω : Set Pm) ∧ f₁ p ≠ f₂ p}
  have hne_meas : MeasurableSet {p : Pm | f₁ p ≠ f₂ p} := by
    have h0 : {p : Pm | f₁ p ≠ f₂ p} = (fun p ↦ f₁ p - f₂ p) ⁻¹' {(0 : ℝ)}ᶜ := by
      ext p; simp [sub_eq_zero]
    rw [h0]
    exact (measurableSet_singleton (0 : ℝ)).compl.preimage (hf₁.sub hf₂)
  have hS_meas : MeasurableSet S := (uhsToModelOpens Ω).isOpen.measurableSet.inter hne_meas
  have hS_vol : (volume : Measure Pm) S = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hae
    have hsub : S ∩ (uhsToModelOpens Ω : Set Pm) = S := inter_eq_left.mpr fun p hp ↦ hp.1
    have hsub2 : S ⊆ {x | ¬f₁ x = f₂ x} := fun p hp ↦ hp.2
    have h2 : (volume : Measure Pm).restrict (uhsToModelOpens Ω : Set Pm) S = 0 :=
      measure_mono_null hsub2 hae
    rwa [Measure.restrict_apply hS_meas, hsub] at h2
  have h_meas_ind : Measurable (fun p : Pm ↦ if p ∈ S then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite hS_meas measurable_const measurable_const
  have hpos_meas : MeasurableSet {p : Pm | 0 < p.snd} :=
    (isOpen_lt continuous_const (WithLp.sndL 2 ℝ Em ℝ).continuous).measurableSet
  have h_lint : riemannianVolume Jm (TauCeti.UpperHalfSpace Em)
      {x : TauCeti.UpperHalfSpace Em | (x : Pm) ∈ S} = 0 := by
    have h1 := lintegral_riemannianVolume_upperHalfSpace Em h_meas_ind
    have hprod_meas : Measurable (fun p : Pm ↦
        ENNReal.ofReal (p.snd⁻¹ ^ (Module.finrank ℝ Em + 1)) *
          (if p ∈ S then (1 : ℝ≥0∞) else 0)) :=
      (((WithLp.sndL 2 ℝ Em ℝ).continuous.measurable.inv.pow_const _).ennreal_ofReal.mul
        h_meas_ind)
    have hzero : ∫⁻ p in {p : Pm | 0 < p.snd},
          ENNReal.ofReal (p.snd⁻¹ ^ (Module.finrank ℝ Em + 1)) *
            (if p ∈ S then (1 : ℝ≥0∞) else 0) ∂volume = 0 := by
      rw [← lintegral_indicator hpos_meas]
      refine (lintegral_eq_zero_iff (hprod_meas.indicator hpos_meas)).mpr ?_
      have haeS : ∀ᵐ p ∂(volume : Measure Pm), p ∉ S := by
        rw [ae_iff]
        simpa using hS_vol
      filter_upwards [haeS] with p hp
      by_cases hpos : 0 < p.snd
      · simp [indicator_of_mem (show p ∈ {q : Pm | 0 < q.snd} from hpos), hp]
      · simp [indicator_of_notMem (show p ∉ {q : Pm | 0 < q.snd} from hpos)]
    have hset : riemannianVolume Jm (TauCeti.UpperHalfSpace Em)
          {x : TauCeti.UpperHalfSpace Em | (x : Pm) ∈ S} =
        ∫⁻ x : TauCeti.UpperHalfSpace Em,
          (if (x : Pm) ∈ S then (1 : ℝ≥0∞) else 0)
            ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) := by
      have hm : MeasurableSet {x : TauCeti.UpperHalfSpace Em | (x : Pm) ∈ S} :=
        hS_meas.preimage TauCeti.UpperHalfSpace.contMDiff_coe.continuous.measurable
      rw [← lintegral_indicator_one hm]
      congr 1; ext x; by_cases hx : (x : Pm) ∈ S <;> simp [indicator, hx]
    exact hset.trans (h1.trans hzero)
  rw [Filter.EventuallyEq, ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) h_lint
  by_cases hxΩ : x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em))
  · refine ⟨⟨x, hxΩ, rfl⟩, fun heq ↦ hx ?_⟩
    simp [indicator_of_mem hxΩ, heq]
  · exfalso; apply hx
    simp [indicator_of_notMem hxΩ]

private lemma lintegral_pullback_sq_le {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em))))
    {f : Pm → ℝ} (hf : Measurable f) :
    ∫⁻ x : TauCeti.UpperHalfSpace Em,
        ENNReal.ofReal
          (((Ω : Set _).indicator (f ∘ TauCeti.UpperHalfSpace.coe) x) ^ 2)
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) ≤
      ENNReal.ofReal ((tMin Ω)⁻¹ ^ (m + 1)) *
        ∫⁻ p in (uhsToModelOpens Ω : Set Pm), ENNReal.ofReal (f p ^ 2) ∂volume := by
  classical
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  have htmin : 0 < tMin Ω := tMin_pos hne hcomp
  let M : ℝ := (tMin Ω)⁻¹ ^ (m + 1)
  have hpos_meas : MeasurableSet {p : Pm | 0 < p.snd} :=
    (isOpen_lt continuous_const (WithLp.sndL 2 ℝ Em ℝ).continuous).measurableSet
  have hF_meas : Measurable (fun p : Pm ↦
      if p ∈ (uhsToModelOpens Ω : Set Pm) then ENNReal.ofReal (f p ^ 2) else 0) :=
    Measurable.ite (uhsToModelOpens Ω).isOpen.measurableSet
      ((hf.pow_const 2).ennreal_ofReal) measurable_const
  have h_eq : (∫⁻ x : TauCeti.UpperHalfSpace Em,
        ENNReal.ofReal
          (((Ω : Set _).indicator (f ∘ TauCeti.UpperHalfSpace.coe) x) ^ 2)
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) =
      ∫⁻ p in {p : Pm | 0 < p.snd},
        ENNReal.ofReal (p.snd⁻¹ ^ (Module.finrank ℝ Em + 1)) *
          (if p ∈ (uhsToModelOpens Ω : Set Pm) then ENNReal.ofReal (f p ^ 2) else 0)
        ∂volume := by
    have hcongr : (fun x : TauCeti.UpperHalfSpace Em ↦ ENNReal.ofReal
          (((Ω : Set _).indicator (f ∘ TauCeti.UpperHalfSpace.coe) x) ^ 2)) =
        fun x : TauCeti.UpperHalfSpace Em ↦
          if (x : Pm) ∈ (uhsToModelOpens Ω : Set Pm)
            then ENNReal.ofReal (f (x : Pm) ^ 2) else 0 := by
      ext x
      by_cases hx : x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em))
      · have hx' : (x : Pm) ∈ (uhsToModelOpens Ω : Set Pm) :=
          mem_uhsToModelOpens_iff.mpr ⟨x, hx, rfl⟩
        simp [indicator_of_mem hx, hx']
      · have hx' : (x : Pm) ∉ (uhsToModelOpens Ω : Set Pm) := by
          intro hmem
          obtain ⟨y, hy, hyx⟩ := mem_uhsToModelOpens_iff.mp hmem
          exact hx ((TauCeti.UpperHalfSpace.coe_injective hyx) ▸ hy)
        simp [indicator_of_notMem hx, hx']
    rw [hcongr]
    exact lintegral_riemannianVolume_upperHalfSpace Em hF_meas
  have hfn_meas : Measurable (fun p : Pm ↦
      (uhsToModelOpens Ω : Set Pm).indicator (fun q ↦ ENNReal.ofReal (f q ^ 2)) p) :=
    ((hf.pow_const 2).ennreal_ofReal).indicator (uhsToModelOpens Ω).isOpen.measurableSet
  rw [h_eq, ← lintegral_indicator hpos_meas,
    ← lintegral_indicator (uhsToModelOpens Ω).isOpen.measurableSet,
    ← lintegral_const_mul _ hfn_meas]
  refine lintegral_mono fun p ↦ ?_
  by_cases hpΩ : p ∈ (uhsToModelOpens Ω : Set Pm)
  · have hp0 : 0 < p.snd := height_pos_of_mem_uhsToModelOpens hpΩ
    obtain ⟨x, hxΩ, rfl⟩ := mem_uhsToModelOpens_iff.mp hpΩ
    have hlo : tMin Ω ≤ TauCeti.UpperHalfSpace.height x := tMin_le_height hcomp hxΩ
    have hinv : (x : Pm).snd⁻¹ ≤ (tMin Ω)⁻¹ := by
      rw [TauCeti.UpperHalfSpace.snd_coe]
      exact inv_anti₀ htmin hlo
    have hpow : (x : Pm).snd⁻¹ ^ (Module.finrank ℝ Em + 1) ≤ M := by
      rw [finrank_euclideanSpace_fin]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (by
        rw [TauCeti.UpperHalfSpace.snd_coe]
        exact (TauCeti.UpperHalfSpace.height_pos x).le)) hinv _
    simp only [hpΩ, ↓reduceIte, indicator_of_mem hpΩ,
      indicator_of_mem (show (x : Pm) ∈ {q : Pm | 0 < q.snd} from hp0)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hpow) zero_le
  · rw [indicator_of_notMem hpΩ, mul_zero]
    by_cases hp0 : 0 < p.snd
    · rw [indicator_of_mem (show p ∈ {q : Pm | 0 < q.snd} from hp0)]
      simp [hpΩ]
    · rw [indicator_of_notMem (show p ∉ {q : Pm | 0 < q.snd} from hp0)]

private lemma memLp_pullback_modelL2 {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em))))
    (f : Lp ℝ 2 ((volume : Measure Pm).restrict (uhsToModelOpens Ω : Set Pm))) :
    MemLp (fun x : TauCeti.UpperHalfSpace Em ↦
        (Ω : Set _).indicator (f ∘ TauCeti.UpperHalfSpace.coe) x)
      2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) := by
  classical
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  have hm : Measurable (fun x : TauCeti.UpperHalfSpace Em ↦
      (Ω : Set _).indicator (f ∘ TauCeti.UpperHalfSpace.coe) x) :=
    ((Lp.stronglyMeasurable f).measurable.comp
      TauCeti.UpperHalfSpace.contMDiff_coe.continuous.measurable).indicator Ω.isOpen.measurableSet
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs]
  have hcongr_hyp : (∫⁻ x : TauCeti.UpperHalfSpace Em,
        (ENNReal.ofReal |(Ω : Set _).indicator (f ∘ TauCeti.UpperHalfSpace.coe) x|) ^ (2 : ℕ)
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) =
      ∫⁻ x : TauCeti.UpperHalfSpace Em,
        ENNReal.ofReal (((Ω : Set _).indicator (f ∘ TauCeti.UpperHalfSpace.coe) x) ^ 2)
          ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) := by
    congr 1; ext x; rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hlt_model : ∫⁻ p in (uhsToModelOpens Ω : Set Pm), ENNReal.ofReal (f p ^ 2) ∂volume < ⊤ := by
    have hf_lt : eLpNorm (f : Pm → ℝ) 2
        ((volume : Measure Pm).restrict (uhsToModelOpens Ω : Set Pm)) < ⊤ :=
      (Lp.memLp f).eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable f)] at hf_lt
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs] at hf_lt
    have hcongr_mod : (∫⁻ p in (uhsToModelOpens Ω : Set Pm),
          (ENNReal.ofReal |(f : Pm → ℝ) p|) ^ (2 : ℕ) ∂volume) =
        ∫⁻ p in (uhsToModelOpens Ω : Set Pm), ENNReal.ofReal (f p ^ 2) ∂volume := by
      congr 1; ext p; rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rwa [← hcongr_mod]
  rw [hcongr_hyp]
  exact (lintegral_pullback_sq_le hne hcomp (Lp.stronglyMeasurable f).measurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt_model)

private lemma norm_pullback_modelL2_le {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em))))
    (f : Lp ℝ 2 ((volume : Measure Pm).restrict (uhsToModelOpens Ω : Set Pm))) :
    ‖(memLp_pullback_modelL2 hne hcomp f).toLp _‖ ≤
      Real.sqrt ((tMin Ω)⁻¹ ^ (m + 1)) * ‖f‖ := by
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  have htmin : 0 < tMin Ω := tMin_pos hne hcomp
  let M : ℝ := (tMin Ω)⁻¹ ^ (m + 1)
  have hM : 0 ≤ M := pow_nonneg (inv_nonneg.mpr htmin.le) _
  have hle_lint := lintegral_pullback_sq_le hne hcomp (Lp.stronglyMeasurable f).measurable
  have hint_hyp : Integrable (fun x : TauCeti.UpperHalfSpace Em ↦
      ((Ω : Set _).indicator (f ∘ TauCeti.UpperHalfSpace.coe) x) ^ 2)
      (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
    ((memLp_pullback_modelL2 hne hcomp f).norm.integrable_sq).congr
      (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hint_mod : IntegrableOn (fun p : Pm ↦ (f p) ^ 2) (uhsToModelOpens Ω : Set Pm) volume :=
    ((Lp.memLp f).norm.integrable_sq).congr
      (Eventually.of_forall fun p ↦ by dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hsq_hyp : ‖(memLp_pullback_modelL2 hne hcomp f).toLp _‖ ^ 2 =
      ∫ x, ((Ω : Set _).indicator (f ∘ TauCeti.UpperHalfSpace.coe) x) ^ 2
        ∂riemannianVolume Jm (TauCeti.UpperHalfSpace Em) := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_pullback_modelL2 hne hcomp f).coeFn_toLp] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  have hsq_mod : ‖f‖ ^ 2 = ∫ p in (uhsToModelOpens Ω : Set Pm), (f p) ^ 2 ∂volume := by
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only; rw [Real.norm_eq_abs, sq_abs]
  have hle_real : ‖(memLp_pullback_modelL2 hne hcomp f).toLp _‖ ^ 2 ≤ M * ‖f‖ ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (sq_nonneg ‖f‖)),
      hsq_hyp, hsq_mod, ENNReal.ofReal_mul hM,
      ofReal_integral_eq_lintegral_ofReal hint_hyp (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hint_mod (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact hle_lint
  have hsq_rhs : (Real.sqrt M * ‖f‖) ^ 2 = M * ‖f‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hM]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg M) (norm_nonneg f))).mp
    (hle_real.trans_eq hsq_rhs.symm)

private def modelL2ToUhsL2Linear (Ω : Opens (TauCeti.UpperHalfSpace Em))
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em)))) :
    Lp ℝ 2 ((volume : Measure Pm).restrict (uhsToModelOpens Ω : Set Pm)) →ₗ[ℝ]
      Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) where
  toFun f := (memLp_pullback_modelL2 hne hcomp f).toLp _
  map_add' f₁ f₂ := by
    have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
    apply Lp.ext
    have hae := indicator_coe_ae_eq_of_ae_eq (Ω := Ω)
      (Lp.stronglyMeasurable (f₁ + f₂)).measurable
      ((Lp.stronglyMeasurable f₁).measurable.add (Lp.stronglyMeasurable f₂).measurable)
      (Lp.coeFn_add f₁ f₂)
    filter_upwards [(memLp_pullback_modelL2 hne hcomp (f₁ + f₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_pullback_modelL2 hne hcomp f₁).toLp _)
        ((memLp_pullback_modelL2 hne hcomp f₂).toLp _),
      (memLp_pullback_modelL2 hne hcomp f₁).coeFn_toLp,
      (memLp_pullback_modelL2 hne hcomp f₂).coeFn_toLp, hae] with x h1 h2 h3 h4 h5
    have h12 : ((Ω : Set _).indicator
          (((f₁ + f₂ : Lp ℝ 2 _) : Pm → ℝ) ∘ TauCeti.UpperHalfSpace.coe) x) =
        ((Ω : Set _).indicator
          ((((f₁ : Pm → ℝ) + (f₂ : Pm → ℝ)) ∘ TauCeti.UpperHalfSpace.coe)) x) := h5
    have hadd_ind : ((Ω : Set _).indicator
          ((((f₁ : Pm → ℝ) + (f₂ : Pm → ℝ)) ∘ TauCeti.UpperHalfSpace.coe)) x) =
        (Ω : Set _).indicator ((f₁ : Pm → ℝ) ∘ TauCeti.UpperHalfSpace.coe) x +
          (Ω : Set _).indicator ((f₂ : Pm → ℝ) ∘ TauCeti.UpperHalfSpace.coe) x := by
      by_cases hx : x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)) <;> simp [hx]
    have hrhs : (((memLp_pullback_modelL2 hne hcomp f₁).toLp _ +
          (memLp_pullback_modelL2 hne hcomp f₂).toLp _) x) =
        (Ω : Set _).indicator ((f₁ : Pm → ℝ) ∘ TauCeti.UpperHalfSpace.coe) x +
          (Ω : Set _).indicator ((f₂ : Pm → ℝ) ∘ TauCeti.UpperHalfSpace.coe) x :=
      h2.trans (congrArg₂ (· + ·) h3 h4)
    exact h1.trans (h12.trans (hadd_ind.trans hrhs.symm))
  map_smul' c f := by
    have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
    apply Lp.ext
    have hae := indicator_coe_ae_eq_of_ae_eq (Ω := Ω)
      (Lp.stronglyMeasurable (c • f)).measurable
      ((Lp.stronglyMeasurable f).measurable.const_smul c)
      (Lp.coeFn_smul c f)
    filter_upwards [(memLp_pullback_modelL2 hne hcomp (c • f)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_pullback_modelL2 hne hcomp f).toLp _),
      (memLp_pullback_modelL2 hne hcomp f).coeFn_toLp, hae] with x h1 h2 h3 h4
    have h12 : ((Ω : Set _).indicator
          (((c • f : Lp ℝ 2 _) : Pm → ℝ) ∘ TauCeti.UpperHalfSpace.coe) x) =
        ((Ω : Set _).indicator
          (((c • (f : Pm → ℝ)) ∘ TauCeti.UpperHalfSpace.coe)) x) := h4
    have hsmul_ind : ((Ω : Set _).indicator
          (((c • (f : Pm → ℝ)) ∘ TauCeti.UpperHalfSpace.coe)) x) =
        c * (Ω : Set _).indicator ((f : Pm → ℝ) ∘ TauCeti.UpperHalfSpace.coe) x := by
      by_cases hx : x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em)) <;> simp [hx]
    have hrhs : (c • (memLp_pullback_modelL2 hne hcomp f).toLp _) x =
        c * (Ω : Set _).indicator ((f : Pm → ℝ) ∘ TauCeti.UpperHalfSpace.coe) x :=
      h2.trans (congrArg (c * ·) h3)
    simp only [RingHom.id_apply]
    exact h1.trans (h12.trans (hsmul_ind.trans hrhs.symm))

private def modelL2ToUhsL2 (Ω : Opens (TauCeti.UpperHalfSpace Em))
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em)))) :
    Lp ℝ 2 ((volume : Measure Pm).restrict (uhsToModelOpens Ω : Set Pm)) →L[ℝ]
      Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)) :=
  LinearMap.mkContinuous (modelL2ToUhsL2Linear Ω hne hcomp)
    (Real.sqrt ((tMin Ω)⁻¹ ^ (m + 1))) (norm_pullback_modelL2_le hne hcomp)

private lemma modelL2ToUhsL2_apply (Ω : Opens (TauCeti.UpperHalfSpace Em))
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em))))
    (f : Lp ℝ 2 ((volume : Measure Pm).restrict (uhsToModelOpens Ω : Set Pm))) :
    modelL2ToUhsL2 Ω hne hcomp f = (memLp_pullback_modelL2 hne hcomp f).toLp _ :=
  rfl

private lemma toLp_eq_comp_uhsToW1p0 (Ω : Opens (TauCeti.UpperHalfSpace Em))
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em)))) :
    (SobolevH10.toLp (I := Jm) (Ω := Ω)) =
      (modelL2ToUhsL2 Ω hne hcomp).comp
        ((W1p0.valueL (mu := volume) (Omega := uhsToModelOpens Ω) (p := 2)).comp
          (uhsToW1p0 Ω hne hcomp)) := by
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  apply DFunLike.coe_injective
  refine SobolevH10.denseRange_ofSmoothCompact.equalizer SobolevH10.toLp.continuous
    ((modelL2ToUhsL2 Ω hne hcomp).comp
      ((W1p0.valueL (mu := volume) (Omega := uhsToModelOpens Ω) (p := 2)).comp
        (uhsToW1p0 Ω hne hcomp))).continuous ?_
  funext φ
  apply Lp.ext
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
  have hval : W1p0.valueL (uhsToW1p0 Ω hne hcomp (SobolevH10.ofSmoothCompact φ)) =
      W1p.value (W1p.ofTestFunctionₗ volume (uhsToModelOpens Ω) 2 (smoothToTestFun φ)) := by
    rw [W1p0.valueL_apply, uhsToW1p0_ofSmoothCompact]
  have hae_val : ((W1p0.valueL (uhsToW1p0 Ω hne hcomp (SobolevH10.ofSmoothCompact φ)) :
          Lp ℝ 2 _) : Pm → ℝ) =ᵐ[(volume : Measure Pm).restrict (uhsToModelOpens Ω : Set Pm)]
        (smoothToTestFun φ : Pm → ℝ) := by
    rw [hval]
    exact W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := 2) (smoothToTestFun φ)
  have hae_ind := indicator_coe_ae_eq_of_ae_eq (Ω := Ω)
    (Lp.stronglyMeasurable
      (W1p0.valueL (uhsToW1p0 Ω hne hcomp (SobolevH10.ofSmoothCompact φ)))).measurable
    (smoothToTestFun φ).contDiff.continuous.measurable hae_val
  have hcomp_eq : ((Ω : Set (TauCeti.UpperHalfSpace Em)).indicator
        ((smoothToTestFun φ : Pm → ℝ) ∘ TauCeti.UpperHalfSpace.coe)) =
      (φ : TauCeti.UpperHalfSpace Em → ℝ) := by
    ext x
    by_cases hx : x ∈ (Ω : Set (TauCeti.UpperHalfSpace Em))
    · rw [indicator_of_mem hx, Function.comp_apply, smoothToTestFun_coe, extTestFun_coe]
    · rw [indicator_of_notMem hx, φ.eq_zero_of_notMem hx]
  have hae_model :
      ((modelL2ToUhsL2 Ω hne hcomp
          (W1p0.valueL (uhsToW1p0 Ω hne hcomp (SobolevH10.ofSmoothCompact φ))) :
            Lp ℝ 2 _) : TauCeti.UpperHalfSpace Em → ℝ) =ᵐ[riemannianVolume Jm
          (TauCeti.UpperHalfSpace Em)]
        (φ : TauCeti.UpperHalfSpace Em → ℝ) := by
    have hm := (memLp_pullback_modelL2 hne hcomp
      (W1p0.valueL (uhsToW1p0 Ω hne hcomp (SobolevH10.ofSmoothCompact φ)))).coeFn_toLp
    rw [modelL2ToUhsL2_apply]
    filter_upwards [hm, hae_ind] with x hx1 hx2
    exact hx1.trans (hx2.trans (congrFun hcomp_eq x))
  exact (SobolevH10.toLp_ofSmoothCompact_ae_eq φ).trans hae_model.symm

end

/-- **Rellich–Kondrachov compactness** on bounded hyperbolic domains: `SobolevH10.toLp` is a
compact operator whenever `Ω` is nonempty and `closure Ω` is compact. -/
theorem isCompactOperator_toLp_uhs (Ω : Opens (TauCeti.UpperHalfSpace Em))
    [MeasurableSpace (TauCeti.UpperHalfSpace Em)] [BorelSpace (TauCeti.UpperHalfSpace Em)]
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em)))) :
    IsCompactOperator (SobolevH10.toLp (I := Jm) (Ω := Ω) :
      SobolevH10 Jm Ω → Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em))) := by
  have hval : IsCompactOperator
      (W1p0.valueL (mu := volume) (Omega := uhsToModelOpens Ω) (p := 2) :
        W1p0 (volume : Measure Pm) (uhsToModelOpens Ω) 2 → _) :=
    W1p0.isCompactOperator_valueL (mu := volume) (Omega := uhsToModelOpens Ω)
      (p := 2) ENNReal.ofNat_ne_top (isBounded_uhsToModelOpens hcomp)
  have hcomp_op : IsCompactOperator ((modelL2ToUhsL2 Ω hne hcomp).comp
      ((W1p0.valueL (mu := volume) (Omega := uhsToModelOpens Ω) (p := 2)).comp
        (uhsToW1p0 Ω hne hcomp)) :
      SobolevH10 Jm Ω → _) :=
    (hval.comp_clm (uhsToW1p0 Ω hne hcomp)).clm_comp (modelL2ToUhsL2 Ω hne hcomp)
  rw [toLp_eq_comp_uhsToW1p0 Ω hne hcomp]
  exact hcomp_op

/-- On any nonempty open domain `Ω ⊆ ℍ^{m+1}`, the topological closure of the range of
`SobolevH10.toLp` is infinite-dimensional. -/
theorem not_finiteDimensional_rangeClosure_toLp_uhs
    (Ω : Opens (TauCeti.UpperHalfSpace Em))
    [MeasurableSpace (TauCeti.UpperHalfSpace Em)] [BorelSpace (TauCeti.UpperHalfSpace Em)]
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty) :
    ¬ FiniteDimensional ℝ
      (LinearMap.range (SobolevH10.toLp (I := Jm) (Ω := Ω) :
        SobolevH10 Jm Ω →ₗ[ℝ]
          Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)))).topologicalClosure := by
  have _ : SigmaCompactSpace (TauCeti.UpperHalfSpace Em) := instSigmaCompactSpaceUpperHalfSpace
  obtain ⟨x₀, hx₀⟩ := hne
  have hp₀ : (x₀ : Pm) ∈ (uhsToModelOpens Ω : Set Pm) := ⟨x₀, hx₀, rfl⟩
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp (uhsToModelOpens Ω).isOpen (x₀ : Pm) hp₀
  let v : Pm := WithLp.toLp 2 (0, 1)
  have hv_norm : ‖v‖ = 1 := by
    rw [WithLp.prod_norm_eq_of_L2]
    simp [v]
  let c : ℕ → Pm := fun k ↦ (x₀ : Pm) + (r / ((k : ℝ) + 2)) • v
  let ρ : ℕ → ℝ := fun k ↦ r / (3 * ((k : ℝ) + 2) * ((k : ℝ) + 3))
  have hρ_pos : ∀ k : ℕ, 0 < ρ k := fun k ↦ by positivity
  have hB_sub : ∀ k : ℕ, Metric.ball (c k) (ρ k) ⊆ (uhsToModelOpens Ω : Set Pm) := fun k y hy ↦ by
    apply hr_sub
    rw [Metric.mem_ball] at hy ⊢
    have hdist : dist (c k) (x₀ : Pm) = r / ((k : ℝ) + 2) := by
      dsimp only [c]
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv_norm, mul_one,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hsum_lt : ρ k + r / ((k : ℝ) + 2) < r := by
      have h1 : 3 * ((k : ℝ) + 2) * ((k : ℝ) + 3) ≥ 18 := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
      have h2 : (k : ℝ) + 2 ≥ 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have ha : ρ k ≤ r / 18 := div_le_div_of_nonneg_left hr.le (by norm_num) h1
      have hb : r / ((k : ℝ) + 2) ≤ r / 2 := div_le_div_of_nonneg_left hr.le (by norm_num) h2
      linarith
    exact (dist_triangle y (c k) (x₀ : Pm)).trans_lt (by linarith)
  have hdisj : ∀ j k : ℕ, j ≠ k → Disjoint (Metric.ball (c j) (ρ j)) (Metric.ball (c k) (ρ k)) := by
    intro j k hjk
    wlog hlt : j < k generalizing j k
    · exact (this k j hjk.symm ((Nat.lt_or_gt_of_ne hjk).resolve_left hlt)).symm
    rw [Set.disjoint_left]
    intro y hyj hyk
    rw [Metric.mem_ball] at hyj hyk
    have hjk1 : (j : ℝ) + 3 ≤ (k : ℝ) + 2 := by
      exact_mod_cast Nat.add_le_add_right (Nat.succ_le_of_lt hlt) 2
    have hρ_mono : ρ k ≤ ρ j := by
      refine div_le_div_of_nonneg_left hr.le (by positivity) ?_
      have h32 : (j : ℝ) + 2 ≤ (k : ℝ) + 2 := by linarith
      have h33 : (j : ℝ) + 3 ≤ (k : ℝ) + 3 := by linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k]
    have hcd : dist (c j) (c k) = r / ((j : ℝ) + 2) - r / ((k : ℝ) + 2) := by
      dsimp only [c]
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hv_norm, mul_one,
        Real.norm_eq_abs, abs_of_nonneg]
      rw [sub_nonneg]
      exact div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)
    have hcd_ge : r / (((j : ℝ) + 2) * ((j : ℝ) + 3)) ≤ dist (c j) (c k) := by
      rw [hcd]
      have hle : r / ((k : ℝ) + 2) ≤ r / ((j : ℝ) + 3) :=
        div_le_div_of_nonneg_left hr.le (by positivity) hjk1
      have hdiff : r / ((j : ℝ) + 2) - r / ((j : ℝ) + 3) =
          r / (((j : ℝ) + 2) * ((j : ℝ) + 3)) := by
        have h1 : (j : ℝ) + 2 ≠ 0 := by positivity
        have h2 : (j : ℝ) + 3 ≠ 0 := by positivity
        field_simp [h1, h2]
        ring
      linarith
    have htri := dist_triangle (c j) y (c k)
    have hsum_ρ : ρ j + ρ k < r / (((j : ℝ) + 2) * ((j : ℝ) + 3)) := by
      have h2ρ : 2 * ρ j = 2 / 3 * (r / (((j : ℝ) + 2) * ((j : ℝ) + 3))) := by
        dsimp only [ρ]
        have h1 : (j : ℝ) + 2 ≠ 0 := by positivity
        have h2 : (j : ℝ) + 3 ≠ 0 := by positivity
        field_simp [h1, h2]
      have hpos_gap : 0 < r / (((j : ℝ) + 2) * ((j : ℝ) + 3)) := by positivity
      linarith
    rw [dist_comm y (c j)] at hyj
    linarith
  have hstep : ∀ k : ℕ, ∃ f : Pm → ℝ,
      tsupport f ⊆ Metric.ball (c k) (ρ k) ∧ HasCompactSupport f ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧
        f (c k) = 1 := fun k ↦ by
    obtain ⟨f, hf1, hf2, hf3, _, hf5⟩ := exists_contDiff_tsupport_subset
      (E := Pm) (s := Metric.ball (c k) (ρ k)) (x := c k) (n := (⊤ : ℕ∞))
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hρ_pos k)))
    exact ⟨f, hf1, hf2, hf3, hf5⟩
  choose f hf_tsupp hf_comp hf_cd hf_one using hstep
  have hts_pos : ∀ k : ℕ, tsupport (f k) ⊆ {p : Pm | 0 < p.snd} := fun k p hp ↦
    height_pos_of_mem_uhsToModelOpens (hB_sub k (hf_tsupp k hp))
  let φMap : ℕ → C^∞⟮Jm, TauCeti.UpperHalfSpace Em; ℝ⟯ := fun k ↦
    ⟨f k ∘ (TauCeti.UpperHalfSpace.coe : TauCeti.UpperHalfSpace Em → Pm),
      (hf_cd k).contMDiff.comp ((TauCeti.UpperHalfSpace.contMDiff_coe (E := Em)).of_le (by simp))⟩
  let φ : ℕ → SmoothCompactSupport Jm Ω := fun k ↦
    SmoothCompactSupport.mk (I := Jm) (Ω := Ω) (φMap k)
      (by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_preimage_coe_of_isCompact (hf_comp k).isCompact (hts_pos k))
          fun x (hx : f k (x : Pm) ≠ 0) ↦ ?_
        exact subset_tsupport (f k) hx)
      (fun x hx ↦ by
        have hts_sub : tsupport (f k ∘ (TauCeti.UpperHalfSpace.coe :
              TauCeti.UpperHalfSpace Em → Pm)) ⊆
            TauCeti.UpperHalfSpace.coe ⁻¹' tsupport (f k) :=
          closure_minimal (fun y hy ↦ subset_tsupport (f k) hy)
            ((isClosed_tsupport (f k)).preimage
              TauCeti.UpperHalfSpace.contMDiff_coe.continuous)
        have hmem : (x : Pm) ∈ tsupport (f k) := hts_sub hx
        obtain ⟨y, hyΩ, hyx⟩ := mem_uhsToModelOpens_iff.mp (hB_sub k (hf_tsupp k hmem))
        rwa [← TauCeti.UpperHalfSpace.coe_injective hyx])
  have hφ_apply : ∀ (k : ℕ) (x : TauCeti.UpperHalfSpace Em), φ k x = f k (x : Pm) :=
    fun k x ↦ congrFun (SmoothCompactSupport.coe_mk (φMap k) _ _) x
  let M := (LinearMap.range (SobolevH10.toLp (I := Jm) (Ω := Ω) :
    SobolevH10 Jm Ω →ₗ[ℝ]
      Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)))).topologicalClosure
  let w : ℕ → M := fun k ↦
    ⟨SobolevH10.toLp (SobolevH10.ofSmoothCompact (φ k)),
      Submodule.le_topologicalClosure _ ⟨SobolevH10.ofSmoothCompact (φ k), rfl⟩⟩
  have hw_ne : ∀ k : ℕ, w k ≠ 0 := fun k hwk ↦ by
    have hc_pos : 0 < (c k).snd :=
      height_pos_of_mem_uhsToModelOpens (hB_sub k (Metric.mem_ball_self (hρ_pos k)))
    let yk : TauCeti.UpperHalfSpace Em := TauCeti.UpperHalfSpace.mk (c k) hc_pos
    have hφ_ne : φ k ≠ 0 := fun h0 ↦ by
      have h1 : φ k yk = 1 := by
        rw [hφ_apply, TauCeti.UpperHalfSpace.coe_mk]
        exact hf_one k
      rw [h0] at h1
      simp at h1
    have hpos_m : 0 < massBilinForm Jm Ω (φ k) (φ k) :=
      massBilinForm_isPosDefOn Ω (φ k) trivial hφ_ne
    have h0_m : massBilinForm Jm Ω (φ k) (φ k) = 0 := by
      have hcoe : SobolevH10.toLp (SobolevH10.ofSmoothCompact (φ k)) = 0 :=
        congrArg (fun z : M ↦ (z : Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)))) hwk
      rw [← SobolevH10.inner_toLp_ofSmoothCompact, hcoe, inner_zero_left]
    linarith
  have hw_orth : Pairwise fun j k ↦ ⟪w j, w k⟫_ℝ = 0 := fun j k hjk ↦ by
    dsimp only
    rw [Submodule.coe_inner]
    change ⟪SobolevH10.toLp (SobolevH10.ofSmoothCompact (φ j)),
      SobolevH10.toLp (SobolevH10.ofSmoothCompact (φ k))⟫_ℝ = 0
    rw [SobolevH10.inner_toLp_ofSmoothCompact, massBilinForm_apply]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    change φ j x * φ k x = 0
    by_cases hfj : f j (x : Pm) = 0
    · rw [hφ_apply, hfj, zero_mul]
    · have hxj : (x : Pm) ∈ Metric.ball (c j) (ρ j) :=
        hf_tsupp j (subset_tsupport _ hfj)
      have hxk : (x : Pm) ∉ Metric.ball (c k) (ρ k) :=
        (Set.disjoint_left.mp (hdisj j k hjk)) hxj
      have hfk : f k (x : Pm) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hxk (hf_tsupp k hmem)
      rw [hφ_apply k x, hfk, mul_zero]
  intro hfin
  have hli : LinearIndependent ℝ w :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hw_ne hw_orth
  exact Module.Finite.not_linearIndependent_of_infinite w hli

end CompactEmbedding

section SpectrumBasis

variable {m : ℕ}

local notation "Em" => EuclideanSpace ℝ (Fin m)
local notation "Pm" => WithLp 2 (Em × ℝ)
local notation "Jm" => 𝓘(ℝ, Pm)

section
variable [MeasurableSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))]
  [BorelSpace (TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin m)))]

private lemma isCoercive_dirichletForm_uhs {Ω : Opens (TauCeti.UpperHalfSpace Em)}
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em)))) :
    IsCoercive (SobolevH10.dirichletForm (I := Jm) (Ω := Ω)) := by
  have hpc_pos : 0 < poincareConst Ω := poincareConst_pos hne hcomp
  have hpoinc : ∀ w : SobolevH10 Jm Ω,
      SobolevH10.massForm w w ≤ poincareConst Ω * SobolevH10.dirichletForm w w := fun w ↦ by
    induction w using SobolevH10.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | h φ =>
      simpa only [SobolevH10.massForm_ofSmoothCompact, SobolevH10.dirichletForm_ofSmoothCompact]
        using poincare_smoothCompactSupport_uhs Ω hne hcomp φ
  refine ⟨(poincareConst Ω + 1)⁻¹, by positivity, fun w ↦ ?_⟩
  have hnorm_eq : ‖w‖ ^ 2 = SobolevH10.massForm w w + SobolevH10.dirichletForm w w := by
    rw [← real_inner_self_eq_norm_sq, SobolevH10.dirichletForm_apply, SobolevH10.massForm_apply]
    ring
  have h1 : ‖w‖ ^ 2 ≤ (poincareConst Ω + 1) * SobolevH10.dirichletForm w w := by
    linarith [hpoinc w]
  have hpos : 0 < poincareConst Ω + 1 := by linarith
  have h2 : (poincareConst Ω + 1)⁻¹ * ‖w‖ ^ 2 ≤ SobolevH10.dirichletForm w w := by
    rw [inv_mul_eq_div, div_le_iff₀ hpos]
    linarith
  simpa only [sq, mul_assoc] using h2

private lemma dirichletForm_comm_uhs (Ω : Opens (TauCeti.UpperHalfSpace Em))
    (u v : SobolevH10 Jm Ω) :
    SobolevH10.dirichletForm u v = SobolevH10.dirichletForm v u := by
  simp only [SobolevH10.dirichletForm_apply, real_inner_comm]

private lemma dirichletForm_sum_left {Ω : Opens (TauCeti.UpperHalfSpace Em)} {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (u : ι → SobolevH10 Jm Ω) (v : SobolevH10 Jm Ω) :
    SobolevH10.dirichletForm (∑ n ∈ s, c n • u n) v =
      ∑ n ∈ s, c n * SobolevH10.dirichletForm (u n) v := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, map_add, FunLike.coe_add, Pi.add_apply,
      map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ih,
      Finset.sum_insert ha]

private lemma dirichletForm_sum_right {Ω : Opens (TauCeti.UpperHalfSpace Em)} {ι : Type*}
    (s : Finset ι) (u : SobolevH10 Jm Ω) (c : ι → ℝ) (v : ι → SobolevH10 Jm Ω) :
    SobolevH10.dirichletForm u (∑ n ∈ s, c n • v n) =
      ∑ n ∈ s, c n * SobolevH10.dirichletForm u (v n) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, map_add, map_smul, smul_eq_mul, ih, Finset.sum_insert ha]

end

/-- **Complete discrete Dirichlet eigenbasis on a bounded hyperbolic domain** `Ω ⊆ ℍ^{m+1}`:
yields an `ℕ`-indexed sequence `(u, μ)` of `L²`-orthonormal eigenfunctions in `SobolevH10 Jm Ω`
and variational eigenvalues `μ n = dirichletEigenvalue Jm Ω n`, satisfying
`m² / 4 ≤ μ n`, monotonicity, `μ n → ∞`, weak eigenvalue equation, and the orthogonal-complement
Rayleigh lower bound `μ k * massForm v v ≤ dirichletForm v v`. -/
theorem exists_hyperbolic_dirichlet_eigenbasis
    (Ω : Opens (TauCeti.UpperHalfSpace Em))
    [MeasurableSpace (TauCeti.UpperHalfSpace Em)] [BorelSpace (TauCeti.UpperHalfSpace Em)]
    (hne : (Ω : Set (TauCeti.UpperHalfSpace Em)).Nonempty)
    (hcomp : IsCompact (closure (Ω : Set (TauCeti.UpperHalfSpace Em)))) :
    ∃ (u : ℕ → SobolevH10 Jm Ω) (μ : ℕ → ℝ),
      (∀ n, μ n = dirichletEigenvalue Jm Ω n) ∧
      (∀ n, (m : ℝ) ^ 2 / 4 ≤ μ n) ∧
      Monotone μ ∧
      Tendsto μ atTop atTop ∧
      (∀ i j, SobolevH10.massForm (u i) (u j) = if i = j then 1 else 0) ∧
      (∀ n v, SobolevH10.dirichletForm (u n) v = μ n * SobolevH10.massForm (u n) v) ∧
      (∀ (k : ℕ) (v : SobolevH10 Jm Ω),
        (∀ i : Fin k, SobolevH10.massForm (u i.1) v = 0) →
        μ k * SobolevH10.massForm v v ≤ SobolevH10.dirichletForm v v) := by
  have hB : IsCoercive (SobolevH10.dirichletForm (I := Jm) (Ω := Ω)) :=
    isCoercive_dirichletForm_uhs hne hcomp
  have hJ : IsCompactOperator (SobolevH10.toLp (I := Jm) (Ω := Ω) :
      SobolevH10 Jm Ω → Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em))) :=
    isCompactOperator_toLp_uhs Ω hne hcomp
  have hinf := not_finiteDimensional_rangeClosure_toLp_uhs Ω hne
  obtain ⟨basis, μ, u, _, hmono, htend, hJeq, heig⟩ :=
    hB.exists_hilbertBasis_rangeClosure_nat_forall_apply_eq_smul_inner
      hJ (dirichletForm_comm_uhs Ω) hinf
  have hortho_all : ∀ i j : ℕ, SobolevH10.massForm (u i) (u j) = if i = j then 1 else 0 := by
    intro i j
    rw [SobolevH10.massForm_apply]
    have hinner_coe : ⟪(basis i : Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em))),
        (basis j : Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)))⟫_ℝ =
        ⟪basis i, basis j⟫_ℝ :=
      rfl
    exact (congrArg₂ (inner ℝ) (hJeq i) (hJeq j)).trans
      (hinner_coe.trans (orthonormal_iff_ite.mp basis.orthonormal i j))
  have heig_all : ∀ (n : ℕ) (v : SobolevH10 Jm Ω),
      SobolevH10.dirichletForm (u n) v = μ n * SobolevH10.massForm (u n) v := fun n v ↦ by
    simpa only [SobolevH10.massForm_apply] using heig n v
  have hcomp_all : ∀ (k : ℕ) (v : SobolevH10 Jm Ω),
      (∀ i : Fin k, SobolevH10.massForm (u i.1) v = 0) →
      μ k * SobolevH10.massForm v v ≤ SobolevH10.dirichletForm v v := by
    intro k v hvk
    let c : ℕ → ℝ := fun n ↦ SobolevH10.massForm (u n) v
    have hfinite_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, μ n * c n ^ 2 ≤
        SobolevH10.dirichletForm v v := fun N ↦ by
      let s : SobolevH10 Jm Ω := ∑ n ∈ Finset.range N, c n • u n
      have hnn : 0 ≤ SobolevH10.dirichletForm (v - s) (v - s) :=
        SobolevH10.dirichletForm_self_nonneg (v - s)
      have hDs_v : SobolevH10.dirichletForm s v = ∑ n ∈ Finset.range N, μ n * c n ^ 2 := by
        dsimp only [s]
        rw [dirichletForm_sum_left]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [heig_all]
        dsimp only [c]; ring
      have hDv_s : SobolevH10.dirichletForm v s = ∑ n ∈ Finset.range N, μ n * c n ^ 2 := by
        rw [dirichletForm_comm_uhs, hDs_v]
      have hDs_s : SobolevH10.dirichletForm s s = ∑ n ∈ Finset.range N, μ n * c n ^ 2 := by
        dsimp only [s]
        rw [dirichletForm_sum_left]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        rw [dirichletForm_sum_right]
        have hinner : ∑ j ∈ Finset.range N, c j * SobolevH10.dirichletForm (u n) (u j) =
            c n * μ n := by
          rw [Finset.sum_eq_single n]
          · simp [heig_all, hortho_all]
          · intro j _ hjn
            simp [heig_all, hortho_all, hjn.symm]
          · intro hnotin; exact False.elim (hnotin hn)
        rw [hinner]
        dsimp only [c]; ring
      have hexp : SobolevH10.dirichletForm (v - s) (v - s) =
          SobolevH10.dirichletForm v v - ∑ n ∈ Finset.range N, μ n * c n ^ 2 := by
        simp only [map_sub, sub_apply, hDs_v, hDv_s, hDs_s]
        ring
      linarith
    have hμk_le : ∀ N : ℕ, μ k * ∑ n ∈ Finset.range N, c n ^ 2 ≤
        SobolevH10.dirichletForm v v := fun N ↦ by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun n _ ↦ ?_).trans (hfinite_le N)
      by_cases hnk : n < k
      · have hcn : c n = 0 := hvk ⟨n, hnk⟩
        simp [hcn]
      · have hkn : k ≤ n := not_lt.mp hnk
        exact mul_le_mul_of_nonneg_right (hmono hkn) (sq_nonneg _)
    let y : (LinearMap.range (SobolevH10.toLp (I := Jm) (Ω := Ω) :
        SobolevH10 Jm Ω →ₗ[ℝ]
          Lp ℝ 2 (riemannianVolume Jm (TauCeti.UpperHalfSpace Em)))).topologicalClosure :=
      ⟨SobolevH10.toLp v, Submodule.le_topologicalClosure _ ⟨v, rfl⟩⟩
    have hterm : ∀ n : ℕ, ⟪y, basis n⟫_ℝ * ⟪basis n, y⟫_ℝ = c n ^ 2 := fun n ↦ by
      have hc1 : ⟪basis n, y⟫_ℝ = c n :=
        ((congrArg (⟪·, SobolevH10.toLp v⟫_ℝ) (hJeq n)).symm).trans
          (SobolevH10.massForm_apply (u n) v).symm
      have hc2 : ⟪y, basis n⟫_ℝ = c n :=
        (real_inner_comm (basis n) y).trans hc1
      exact (congrArg₂ (· * ·) hc2 hc1).trans (sq (c n)).symm
    have hlim_eq : ⟪y, y⟫_ℝ = SobolevH10.massForm v v := (SobolevH10.massForm_apply v v).symm
    have htend_base := (basis.hasSum_inner_mul_inner y y).tendsto_sum_nat.const_mul (μ k)
    have htend_base2 : Tendsto (fun N : ℕ ↦ μ k * ∑ n ∈ Finset.range N,
        ⟪y, basis n⟫_ℝ * ⟪basis n, y⟫_ℝ) atTop (𝓝 (μ k * SobolevH10.massForm v v)) :=
      (congrArg (fun r ↦ Tendsto (fun N : ℕ ↦ μ k * ∑ n ∈ Finset.range N,
        ⟪y, basis n⟫_ℝ * ⟪basis n, y⟫_ℝ) atTop (𝓝 (μ k * r))) hlim_eq).mp htend_base
    have htend_sum : Tendsto (fun N : ℕ ↦ μ k * ∑ n ∈ Finset.range N, c n ^ 2)
        atTop (𝓝 (μ k * SobolevH10.massForm v v)) :=
      htend_base2.congr' (Eventually.of_forall fun N ↦
        congrArg (μ k * ·) (Finset.sum_congr rfl fun n _ ↦ hterm n))
    exact le_of_tendsto htend_sum (Eventually.of_forall hμk_le)
  have hμ_eq : ∀ k : ℕ, μ k = dirichletEigenvalue Jm Ω k := fun k ↦ by
    rw [dirichletEigenvalue_def]
    refine (LinearMap.BilinForm.courantFischer_eq_eigenvalue_of_b_orthonormal
      (a := (SobolevH10.dirichletForm (I := Jm) (Ω := Ω)).toBilinForm)
      (b := (SobolevH10.massForm (I := Jm) (Ω := Ω)).toBilinForm)
      (V := ⊤) SobolevH10.isPosDefOn_massForm
      (e := fun i : Fin (k + 1) ↦ u i.1) (μ := fun i : Fin (k + 1) ↦ μ i.1)
      (fun i j hij ↦ hmono hij)
      (fun i ↦ ⟨trivial, fun v _ ↦ heig_all i.1 v⟩)
      (fun i j ↦ by simp [Fin.ext_iff, hortho_all i.1 j.1])
      (fun v _ hv ↦ hcomp_all k v hv)).symm
  have hbarta : ∀ n : ℕ, (m : ℝ) ^ 2 / 4 ≤ μ n := fun n ↦ by
    have h1 := barta_massForm_le_dirichletForm Ω (u n)
    have hnorm1 : SobolevH10.massForm (u n) (u n) = 1 := by
      simpa using hortho_all n n
    have heig1 : SobolevH10.dirichletForm (u n) (u n) = μ n := by
      rw [heig_all n (u n), hnorm1, mul_one]
    rw [hnorm1, mul_one, heig1] at h1
    exact h1
  exact ⟨u, μ, hμ_eq, hbarta, hmono, htend, hortho_all, heig_all, hcomp_all⟩

end SpectrumBasis

end Papers.arxiv_2604_20343

end

