module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Ge Chen, Yong Liu, Juncheng Wei, Wen
   Yang, "On Sirakov's equal-frequency uniqueness conjecture", arXiv:2607.28279,
   https://arxiv.org/abs/2607.28279. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.28279/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2607_28279.Basic

import PaperLib.Analysis.SemilinearEllipticSplitting.KwongUniqueProof
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Papers.arxiv_2607_28279.MovingPlanes
import Papers.arxiv_2607_28279.RadialAsymptotics
import Papers.arxiv_2607_28279.Regularity
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Scalar Kwong Ground State, Synchronised Solutions, and Endpoint Sharpness

Establishes existence and uniqueness of the positive radial scalar ground state
$w \in H^1_{\mathrm{rad}}(\mathbb{R}^N)$ solving $-\Delta w + w = w^3$ in dimensions
$N \in \{2, 3\}$ together with orbital uniqueness up to spatial translation, constructs the
positive radial synchronised solution pair $(\lambda_1 w, \lambda_2 w)$ of the coupled
equal-frequency cubic nonlinear Schrödinger system across the weak- and strong-coupling regimes,
bridges moving-planes radial symmetry to $H^1(\mathbb{R}^N)$ translations, and proves the
endpoint sharpness results at $\beta = 0$ and at the isotropic threshold
$\mu_1 = \mu_2 = \beta = \mu > 0$.

## Main declarations

* `existsUnique_pos_radial_cubicNLS`, `kwongProfile`: existence and uniqueness of the positive
  radial weak solution $w \in H^1(\mathbb{R}^N)$ of $-\Delta w + w = w^3$ for $N \in \{2, 3\}$.
* `kwongProfile_isRadialW1p`, `kwongProfile_isPosW1p`, `kwongProfile_isWeakCubicNLS`,
  `kwongProfile_ne_zero`, `eq_kwongProfile_of_isPosRadialCubicNLS`,
  `translateH1_kwongProfile_injective`, `existsUnique_translateH1_kwongProfile_of_isWeakCubicNLS`:
  structural properties and orbital uniqueness of `kwongProfile`.
* `syncSol₁`, `syncSol₂`, `syncSol₁_swap`, `syncSol₂_swap`, `syncSol_isPosRadialSol_of_quot_pos`,
  `syncSol_isPosRadialSol`, `syncSol_weakCoupling_spec`: the synchronised pair
  $(\lambda_1 w, \lambda_2 w)$ and its swap symmetry, positivity, radiality, and weak-solution
  properties.
* `exists_translateH1_pos_radial_of_isWeakCubicSystemSol`: reduction of arbitrary positive
  $H^1(\mathbb{R}^N)$ weak solutions to positive radial weak solutions via simultaneous spatial
  translation when $\mu_1, \mu_2, \beta > 0$.
* `decoupled_sync_isPosRadialSol`, `decoupled_pos_radial_unique`,
  `decoupled_not_unique_mod_simultaneous_translation`: radial uniqueness versus failure of
  uniqueness modulo simultaneous translation at the decoupled endpoint $\beta = 0$.
* `isotropic_family_isPosRadialSol`, `isotropic_endpoint_radial_not_unique`,
  `isotropic_endpoint_pos_radial_classification`,
  `isotropic_endpoint_pos_classification_mod_translation`: non-uniqueness and complete
  one-parameter classification $\mu^{-1/2}(\cos\vartheta\,w, \sin\vartheta\,w)$
  ($0 < \vartheta < \pi / 2$) at the isotropic upper endpoint $\mu_1 = \mu_2 = \beta = \mu > 0$.

## Source correspondence

From `Weak-coupling_uniqueness-revised5.tex` (`arXiv:2607.28279`):

* `\label{1-5}` (lines 113–118 and 158–161) — `existsUnique_pos_radial_cubicNLS`, `kwongProfile`,
  `eq_kwongProfile_of_isPosRadialCubicNLS`,
  `existsUnique_translateH1_kwongProfile_of_isWeakCubicNLS`.
* `\label{11}`, `\label{1-4}`, Remark after `\label{theorem1-1}` (lines 118–126, 164–168), and
  existence half of `\label{section6}` (lines 1438–1484) — `syncSol₁`, `syncSol₂`,
  `syncSol_isPosRadialSol_of_quot_pos`, `syncSol_isPosRadialSol`, `syncSol_weakCoupling_spec`.
* `\label{cor1-3}` moving-planes step (lines 170–186, 1487–1489) —
  `exists_translateH1_pos_radial_of_isWeakCubicSystemSol`.
* Endpoint discussion (lines 189–195) and Remark around `\label{6.1}` (lines 1501–1528) —
  `decoupled_sync_isPosRadialSol`, `decoupled_pos_radial_unique`,
  `decoupled_not_unique_mod_simultaneous_translation`, `isotropic_family_isPosRadialSol`,
  `isotropic_endpoint_radial_not_unique`, `isotropic_endpoint_pos_radial_classification`,
  `isotropic_endpoint_pos_classification_mod_translation`.
-/

public section
noncomputable section

namespace Papers.arxiv_2607_28279

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal InnerProductSpace Topology

local notation "ℝ^[" N "]" => EuclideanSpace ℝ (Fin N)
local notation "⊤Ω[" N "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin N)))
local notation "H¹(" Ω ")" => W1p volume Ω 2
local notation "H₀¹(" Ω ")" => W1p0 volume Ω 2

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Unique positive radial scalar ground state $w$ of $-\Delta w + w = w^3$ -/

section KwongScalarGroundState

private lemma isEnergySubcritical_four {N : ℕ} (hN : N = 2 ∨ N = 3) :
    IsEnergySubcritical N 4 :=
  isEnergySubcritical_iff.mpr ⟨by omega, by norm_num, fun h3 ↦ by
    have hN3 : N = 3 := by omega
    subst hN3; rw [sobolevCriticalExp_def]; norm_num⟩

private lemma ofW1pTop_coe_w1p0 {N : ℕ} (w₀ : H₀¹(⊤Ω[N])) :
    ofW1pTop (w₀ : H¹(⊤Ω[N])) = w₀ :=
  Subtype.ext (ofW1pTop_coe (w₀ : H¹(⊤Ω[N])))

private lemma translateH1_coe_w1p0 {N : ℕ} (y : ℝ^[N]) (w₀ : H₀¹(⊤Ω[N])) :
    translateH1 y (w₀ : H¹(⊤Ω[N])) = (W1p0.translateUniv y w₀ : H¹(⊤Ω[N])) := by
  rw [translateH1_def]
  simp only [LinearIsometryEquiv.trans_apply, ofW1pTop_coe_w1p0, ofW1pTop_symm_apply]

private lemma value_translateH1_radial_ae {N : ℕ} (y : ℝ^[N]) {w : H¹(⊤Ω[N])} {w_rad : ℝ → ℝ}
    (hw_ae : (W1p.value w : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x‖) :
    (W1p.value (translateH1 y w) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x - y‖ := by
  have htr := (measurePreserving_sub_right (volume : Measure ℝ^[N]) y
    ).quasiMeasurePreserving.ae_eq_comp hw_ae
  filter_upwards [value_translateH1_ae y w, htr] with x hx1 hx2
  exact hx1.trans hx2

private lemma eq_zero_of_isRadialW1p_translateH1 {N : ℕ} {w : H¹(⊤Ω[N])} {w_rad : ℝ → ℝ}
    (hrad_cd : ContDiff ℝ 2 w_rad) (hrad_anti : StrictAntiOn w_rad (Ici 0))
    (hw_ae : (W1p.value w : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x‖)
    {y : ℝ^[N]} (hv_rad : IsRadialW1p (translateH1 y w)) :
    y = 0 := by
  let Q : ℝ^[N] ≃ₗᵢ[ℝ] ℝ^[N] := LinearIsometryEquiv.neg ℝ
  have hQ_ae := (isRadialW1p_iff_value_ae (translateH1 y w)).mp hv_rad Q
  have hv_ae := value_translateH1_radial_ae y hw_ae
  have hcomp_ae : (fun x : ℝ^[N] ↦ W1p.value (translateH1 y w) (Q x)) =ᵐ[volume]
      fun x : ℝ^[N] ↦ w_rad ‖Q x - y‖ :=
    Q.measurePreserving.quasiMeasurePreserving.ae_eq_comp hv_ae
  have hrad_eq_ae : (fun x : ℝ^[N] ↦ w_rad ‖Q x - y‖) =ᵐ[volume]
      fun x : ℝ^[N] ↦ w_rad ‖x - y‖ :=
    hcomp_ae.symm.trans (hQ_ae.trans hv_ae)
  have hcont1 : Continuous (fun x : ℝ^[N] ↦ w_rad ‖Q x - y‖) :=
    hrad_cd.continuous.comp ((Q.continuous.sub continuous_const).norm)
  have hcont2 : Continuous (fun x : ℝ^[N] ↦ w_rad ‖x - y‖) :=
    hrad_cd.continuous.comp ((continuous_id.sub continuous_const).norm)
  have hpt := congrFun (MeasureTheory.Measure.eq_of_ae_eq hrad_eq_ae hcont1 hcont2) y
  have hQ_neg : Q y = -y := rfl
  have hneg2 : -y - y = -((2 : ℝ) • y) := by rw [two_smul, neg_add_rev, ← sub_eq_add_neg]
  rw [hQ_neg, sub_self, norm_zero, hneg2, norm_neg, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hpt
  have hinj := hrad_anti.injOn (mem_Ici.mpr (by positivity : (0 : ℝ) ≤ 2 * ‖y‖))
    (mem_Ici.mpr le_rfl) hpt
  exact norm_eq_zero.mp (by linarith)

private lemma kwong_ground_state_data {N : ℕ} (hN : N = 2 ∨ N = 3) :
    ∃ (w : H¹(⊤Ω[N])) (w_rad : ℝ → ℝ),
      ContDiff ℝ 2 w_rad ∧
      StrictAntiOn w_rad (Ici 0) ∧
      ((W1p.value w : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ w_rad ‖x‖) ∧
      IsRadialW1p w ∧
      IsPosW1p w ∧
      IsWeakCubicNLS w ∧
      ∀ v : H¹(⊤Ω[N]), IsPosW1p v → IsWeakCubicNLS v → ∃ y : ℝ^[N], v = translateH1 y w := by
  obtain ⟨w₀, w_rad, _, hrad_cd, hw₀_sol, hrad_pos, hrad_anti, hw₀_ae, huniq_orb, _⟩ :=
    kwong_fixedFreq_uniqueness_proof (isEnergySubcritical_four hN) zero_lt_one
  let w : H¹(⊤Ω[N]) := (w₀ : H¹(⊤Ω[N]))
  have hw_rad : IsRadialW1p w :=
    (isRadialW1p_iff_exists_radialProfile (by omega) w).mpr ⟨w_rad, hw₀_ae⟩
  have hw_pos : IsPosW1p w :=
    isPosW1p_iff.mpr (hw₀_ae.mono fun x hx ↦ hx.symm ▸ hrad_pos ‖x‖ (norm_nonneg x))
  have hw_sol : IsWeakCubicNLS w :=
    (isWeakCubicNLS_iff_isAutonomousLimitSol hw_pos.ae_nonneg).mpr
      (by dsimp only [w]; rw [ofW1pTop_coe_w1p0]; exact hw₀_sol)
  refine ⟨w, w_rad, hrad_cd, hrad_anti, hw₀_ae, hw_rad, hw_pos, hw_sol, ?_⟩
  intro v hv_pos hv_sol
  have hv₀_ne : ofW1pTop v ≠ 0 :=
    fun h0 ↦ hv_pos.ne_zero (ofW1pTop.injective (h0.trans (map_zero _).symm))
  have hv₀_nn : ∀ᵐ x : ℝ^[N], 0 ≤ W1p.value (ofW1pTop v : H¹(⊤Ω[N])) x := by
    rw [ofW1pTop_coe]
    exact hv_pos.ae_nonneg
  have hv₀_sol : IsAutonomousLimitSol 4 1 (ofW1pTop v) :=
    (isWeakCubicNLS_iff_isAutonomousLimitSol hv_pos.ae_nonneg).mp hv_sol
  obtain ⟨y, hy⟩ := huniq_orb (ofW1pTop v) hv₀_ne hv₀_nn hv₀_sol
  refine ⟨y, ?_⟩
  calc v = (ofW1pTop v : H¹(⊤Ω[N])) := (ofW1pTop_coe v).symm
    _ = (W1p0.translateUniv y w₀ : H¹(⊤Ω[N])) := congrArg Subtype.val hy
    _ = translateH1 y w := (translateH1_coe_w1p0 y w₀).symm

/-- In dimensions $N \in \{2, 3\}$, the scalar cubic equation $-\Delta w + w = w^3$ admits a
unique positive radial weak solution $w \in H^1(\mathbb{R}^N)$. -/
theorem existsUnique_pos_radial_cubicNLS {N : ℕ} (hN : N = 2 ∨ N = 3) :
    ∃! w : H¹(⊤Ω[N]), IsRadialW1p w ∧ IsPosW1p w ∧ IsWeakCubicNLS w := by
  obtain ⟨w, w_rad, hrad_cd, hrad_anti, hw_ae, hw_rad, hw_pos, hw_sol, horb⟩ :=
    kwong_ground_state_data hN
  refine ⟨w, ⟨hw_rad, hw_pos, hw_sol⟩, ?_⟩
  rintro v ⟨hv_rad, hv_pos, hv_sol⟩
  obtain ⟨y, hv_eq⟩ := horb v hv_pos hv_sol
  have hy0 : y = 0 :=
    eq_zero_of_isRadialW1p_translateH1 hrad_cd hrad_anti hw_ae (hv_eq ▸ hv_rad)
  rw [hv_eq, hy0, translateH1_zero, LinearIsometryEquiv.coe_refl, id_eq]

/-- The unique positive radial weak solution $w \in H^1(\mathbb{R}^N)$ of $-\Delta w + w = w^3$
in dimensions $N \in \{2, 3\}$. -/
def kwongProfile {N : ℕ} (hN : N = 2 ∨ N = 3) : H¹(⊤Ω[N]) :=
  (existsUnique_pos_radial_cubicNLS hN).choose

/-- Definitional equality for `kwongProfile`. -/
theorem kwongProfile_def {N : ℕ} (hN : N = 2 ∨ N = 3) :
    kwongProfile hN = (existsUnique_pos_radial_cubicNLS hN).choose := by rfl

/-- The scalar ground state `kwongProfile` is radially symmetric in $H^1(\mathbb{R}^N)$. -/
theorem kwongProfile_isRadialW1p {N : ℕ} (hN : N = 2 ∨ N = 3) :
    IsRadialW1p (kwongProfile hN) :=
  (existsUnique_pos_radial_cubicNLS hN).choose_spec.1.1

/-- The scalar ground state `kwongProfile` is almost everywhere strictly positive on
$\mathbb{R}^N$. -/
theorem kwongProfile_isPosW1p {N : ℕ} (hN : N = 2 ∨ N = 3) :
    IsPosW1p (kwongProfile hN) :=
  (existsUnique_pos_radial_cubicNLS hN).choose_spec.1.2.1

/-- The scalar ground state `kwongProfile` is a weak solution of $-\Delta w + w = w^3$ on
$\mathbb{R}^N$. -/
theorem kwongProfile_isWeakCubicNLS {N : ℕ} (hN : N = 2 ∨ N = 3) :
    IsWeakCubicNLS (kwongProfile hN) :=
  (existsUnique_pos_radial_cubicNLS hN).choose_spec.1.2.2

/-- The scalar ground state `kwongProfile` is nonzero in $H^1(\mathbb{R}^N)$. -/
theorem kwongProfile_ne_zero {N : ℕ} (hN : N = 2 ∨ N = 3) :
    kwongProfile hN ≠ 0 :=
  (kwongProfile_isPosW1p hN).ne_zero

/-- Every positive radial weak solution of $-\Delta v + v = v^3$ in $H^1(\mathbb{R}^N)$
($N \in \{2, 3\}$) coincides with `kwongProfile`. -/
theorem eq_kwongProfile_of_isPosRadialCubicNLS {N : ℕ} (hN : N = 2 ∨ N = 3) {v : H¹(⊤Ω[N])}
    (hv_rad : IsRadialW1p v) (hv_pos : IsPosW1p v) (hv_sol : IsWeakCubicNLS v) :
    v = kwongProfile hN :=
  (existsUnique_pos_radial_cubicNLS hN).choose_spec.2 v ⟨hv_rad, hv_pos, hv_sol⟩

/-- Spatial translation of `kwongProfile` is injective on $\mathbb{R}^N$ for $N \in \{2, 3\}$. -/
theorem translateH1_kwongProfile_injective {N : ℕ} (hN : N = 2 ∨ N = 3) :
    Function.Injective (fun y : ℝ^[N] ↦ translateH1 y (kwongProfile hN)) := by
  obtain ⟨w, w_rad, hrad_cd, hrad_anti, hw_ae, hw_rad, hw_pos, hw_sol, _⟩ :=
    kwong_ground_state_data hN
  have hw_eq : kwongProfile hN = w :=
    (eq_kwongProfile_of_isPosRadialCubicNLS hN hw_rad hw_pos hw_sol).symm
  intro y₁ y₂ heq
  dsimp only at heq
  rw [hw_eq] at heq
  have hae₁ := value_translateH1_radial_ae y₁ hw_ae
  have hae₂ := value_translateH1_radial_ae y₂ hw_ae
  rw [heq] at hae₁
  have hrad_eq_ae : (fun x : ℝ^[N] ↦ w_rad ‖x - y₁‖) =ᵐ[volume]
      fun x : ℝ^[N] ↦ w_rad ‖x - y₂‖ := hae₁.symm.trans hae₂
  have hcont1 : Continuous (fun x : ℝ^[N] ↦ w_rad ‖x - y₁‖) :=
    hrad_cd.continuous.comp ((continuous_id.sub continuous_const).norm)
  have hcont2 : Continuous (fun x : ℝ^[N] ↦ w_rad ‖x - y₂‖) :=
    hrad_cd.continuous.comp ((continuous_id.sub continuous_const).norm)
  have hpt := congrFun (MeasureTheory.Measure.eq_of_ae_eq hrad_eq_ae hcont1 hcont2) y₂
  rw [sub_self, norm_zero] at hpt
  have hinj := hrad_anti.injOn (mem_Ici.mpr (norm_nonneg (y₂ - y₁))) (mem_Ici.mpr le_rfl) hpt
  exact (sub_eq_zero.mp (norm_eq_zero.mp hinj)).symm

/-- Every positive weak solution $v \in H^1(\mathbb{R}^N)$ ($N \in \{2, 3\}$) of
$-\Delta v + v = v^3$ is a spatial translate of `kwongProfile` by a unique vector
$y \in \mathbb{R}^N$. -/
theorem existsUnique_translateH1_kwongProfile_of_isWeakCubicNLS {N : ℕ} (hN : N = 2 ∨ N = 3)
    {v : H¹(⊤Ω[N])} (hv_pos : IsPosW1p v) (hv_sol : IsWeakCubicNLS v) :
    ∃! y : ℝ^[N], v = translateH1 y (kwongProfile hN) := by
  obtain ⟨w, _, _, _, _, hw_rad, hw_pos, hw_sol, horb⟩ := kwong_ground_state_data hN
  have hw_eq : w = kwongProfile hN :=
    eq_kwongProfile_of_isPosRadialCubicNLS hN hw_rad hw_pos hw_sol
  obtain ⟨y, hy⟩ := horb v hv_pos hv_sol
  rw [hw_eq] at hy
  exact ⟨y, hy, fun y' hy' ↦ translateH1_kwongProfile_injective hN (hy'.symm.trans hy)⟩

end KwongScalarGroundState

/-! ### Synchronised positive radial solution pair $(\lambda_1 w, \lambda_2 w)$ -/

section SynchronizedState

private lemma value_smul_ae_vol {N : ℕ} (c : ℝ) (z : H¹(⊤Ω[N])) :
    (W1p.value (c • z) : ℝ^[N] → ℝ) =ᵐ[volume] fun x ↦ c * W1p.value z x :=
  ((W1p.value_smul_ae c z).filter_mono
    (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))).mono fun _ hx ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul] using hx

private lemma h1_inner_smul_left {N : ℕ} (c : ℝ) (z φ : H¹(⊤Ω[N])) :
    ⟪W1p.gradient (c • z), W1p.gradient φ⟫_ℝ + ⟪W1p.value (c • z), W1p.value φ⟫_ℝ =
      c * (⟪W1p.gradient z, W1p.gradient φ⟫_ℝ + ⟪W1p.value z, W1p.value φ⟫_ℝ) := by
  rw [W1p.gradient_smul, W1p.value_smul, real_inner_smul_left, real_inner_smul_left, ← mul_add]

private lemma isWeakCubicSystemSol_smul_of_isWeakCubicNLS {N : ℕ} {w : H¹(⊤Ω[N])}
    (hw : IsWeakCubicNLS w) {μ₁ μ₂ β a b : ℝ}
    (ha : μ₁ * a ^ 3 + β * a * b ^ 2 = a)
    (hb : μ₂ * b ^ 3 + β * a ^ 2 * b = b) :
    IsWeakCubicSystemSol μ₁ μ₂ β (a • w) (b • w) := by
  refine isWeakCubicSystemSol_iff.mpr fun φ ↦ ?_
  obtain ⟨hi, he⟩ := isWeakCubicNLS_iff.mp hw φ
  have hae_a := value_smul_ae_vol a w
  have hae_b := value_smul_ae_vol b w
  have hae₁ : (fun x ↦ (μ₁ * W1p.value (a • w) x ^ 3 +
        β * W1p.value (a • w) x * W1p.value (b • w) x ^ 2) * W1p.value φ x) =ᵐ[volume]
      fun x ↦ a * (W1p.value w x ^ 3 * W1p.value φ x) := by
    filter_upwards [hae_a, hae_b] with x hxa hxb
    rw [hxa, hxb]
    calc (μ₁ * (a * W1p.value w x) ^ 3 + β * (a * W1p.value w x) * (b * W1p.value w x) ^ 2) *
            W1p.value φ x
        = (μ₁ * a ^ 3 + β * a * b ^ 2) * (W1p.value w x ^ 3 * W1p.value φ x) := by ring
      _ = a * (W1p.value w x ^ 3 * W1p.value φ x) := by rw [ha]
  have hae₂ : (fun x ↦ (μ₂ * W1p.value (b • w) x ^ 3 +
        β * W1p.value (a • w) x ^ 2 * W1p.value (b • w) x) * W1p.value φ x) =ᵐ[volume]
      fun x ↦ b * (W1p.value w x ^ 3 * W1p.value φ x) := by
    filter_upwards [hae_a, hae_b] with x hxa hxb
    rw [hxa, hxb]
    calc (μ₂ * (b * W1p.value w x) ^ 3 + β * (a * W1p.value w x) ^ 2 * (b * W1p.value w x)) *
            W1p.value φ x
        = (μ₂ * b ^ 3 + β * a ^ 2 * b) * (W1p.value w x ^ 3 * W1p.value φ x) := by ring
      _ = b * (W1p.value w x ^ 3 * W1p.value φ x) := by rw [hb]
  refine ⟨(hi.const_mul a).congr hae₁.symm, (hi.const_mul b).congr hae₂.symm, ?_, ?_⟩
  · rw [h1_inner_smul_left, he, integral_congr_ae hae₁, integral_const_mul]
  · rw [h1_inner_smul_left, he, integral_congr_ae hae₂, integral_const_mul]

/-- First component $u_* := \lambda_1 w = \sqrt{(\mu_2 - \beta) / (\mu_1 \mu_2 - \beta^2)}\,w$ of
the synchronised radial state in dimensions $N \in \{2, 3\}$. -/
def syncSol₁ {N : ℕ} (hN : N = 2 ∨ N = 3) (μ₁ μ₂ β : ℝ) : H¹(⊤Ω[N]) :=
  normScale₁ μ₁ μ₂ β • kwongProfile hN

/-- Definitional equality for `syncSol₁`. -/
theorem syncSol₁_def {N : ℕ} (hN : N = 2 ∨ N = 3) (μ₁ μ₂ β : ℝ) :
    syncSol₁ hN μ₁ μ₂ β = normScale₁ μ₁ μ₂ β • kwongProfile hN := by rfl

/-- Second component $v_* := \lambda_2 w = \sqrt{(\mu_1 - \beta) / (\mu_1 \mu_2 - \beta^2)}\,w$ of
the synchronised radial state in dimensions $N \in \{2, 3\}$. -/
def syncSol₂ {N : ℕ} (hN : N = 2 ∨ N = 3) (μ₁ μ₂ β : ℝ) : H¹(⊤Ω[N]) :=
  normScale₂ μ₁ μ₂ β • kwongProfile hN

/-- Definitional equality for `syncSol₂`. -/
theorem syncSol₂_def {N : ℕ} (hN : N = 2 ∨ N = 3) (μ₁ μ₂ β : ℝ) :
    syncSol₂ hN μ₁ μ₂ β = normScale₂ μ₁ μ₂ β • kwongProfile hN := by rfl

/-- Exchanging $\mu_1$ and $\mu_2$ swaps `syncSol₁` with `syncSol₂`. -/
theorem syncSol₁_swap {N : ℕ} (hN : N = 2 ∨ N = 3) (μ₁ μ₂ β : ℝ) :
    syncSol₁ hN μ₂ μ₁ β = syncSol₂ hN μ₁ μ₂ β := by
  rw [syncSol₁_def, syncSol₂_def, normScale₁_swap]

/-- Exchanging $\mu_1$ and $\mu_2$ swaps `syncSol₂` with `syncSol₁`. -/
theorem syncSol₂_swap {N : ℕ} (hN : N = 2 ∨ N = 3) (μ₁ μ₂ β : ℝ) :
    syncSol₂ hN μ₂ μ₁ β = syncSol₁ hN μ₁ μ₂ β := by
  rw [syncSol₂_def, syncSol₁_def, normScale₂_swap]

/-- Whenever both normalisation quotients $(\mu_2 - \beta) / D$ and $(\mu_1 - \beta) / D$ are
strictly positive, `(syncSol₁ hN μ₁ μ₂ β, syncSol₂ hN μ₁ μ₂ β)` is a positive radial weak solution
of the coupled cubic system. -/
theorem syncSol_isPosRadialSol_of_quot_pos {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ β : ℝ}
    (h₁ : 0 < (μ₂ - β) / normDet μ₁ μ₂ β) (h₂ : 0 < (μ₁ - β) / normDet μ₁ μ₂ β) :
    IsRadialW1p (syncSol₁ hN μ₁ μ₂ β) ∧ IsRadialW1p (syncSol₂ hN μ₁ μ₂ β) ∧
      IsPosW1p (syncSol₁ hN μ₁ μ₂ β) ∧ IsPosW1p (syncSol₂ hN μ₁ μ₂ β) ∧
      IsWeakCubicSystemSol μ₁ μ₂ β (syncSol₁ hN μ₁ μ₂ β) (syncSol₂ hN μ₁ μ₂ β) := by
  have hD : normDet μ₁ μ₂ β ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at h₁; exact lt_irrefl 0 h₁
  have hlam₁_pos : 0 < normScale₁ μ₁ μ₂ β := by rw [normScale₁_def]; exact Real.sqrt_pos.mpr h₁
  have hlam₂_pos : 0 < normScale₂ μ₁ μ₂ β := by rw [normScale₂_def]; exact Real.sqrt_pos.mpr h₂
  have hs₁ : normScale₁ μ₁ μ₂ β ^ 2 = (μ₂ - β) / normDet μ₁ μ₂ β := by
    rw [normScale₁_def, Real.sq_sqrt h₁.le]
  have hs₂ : normScale₂ μ₁ μ₂ β ^ 2 = (μ₁ - β) / normDet μ₁ μ₂ β := by
    rw [normScale₂_def, Real.sq_sqrt h₂.le]
  have hcomb₁ : μ₁ * normScale₁ μ₁ μ₂ β ^ 2 + β * normScale₂ μ₁ μ₂ β ^ 2 = 1 := by
    rw [hs₁, hs₂, mul_div_assoc', mul_div_assoc', ← add_div,
      show μ₁ * (μ₂ - β) + β * (μ₁ - β) = normDet μ₁ μ₂ β by rw [normDet_def]; ring,
      div_self hD]
  have hcomb₂ : μ₂ * normScale₂ μ₁ μ₂ β ^ 2 + β * normScale₁ μ₁ μ₂ β ^ 2 = 1 := by
    rw [hs₁, hs₂, mul_div_assoc', mul_div_assoc', ← add_div,
      show μ₂ * (μ₁ - β) + β * (μ₂ - β) = normDet μ₁ μ₂ β by rw [normDet_def]; ring,
      div_self hD]
  rw [syncSol₁_def, syncSol₂_def]
  refine ⟨(kwongProfile_isRadialW1p hN).smul _, (kwongProfile_isRadialW1p hN).smul _,
    (kwongProfile_isPosW1p hN).smul_pos hlam₁_pos,
    (kwongProfile_isPosW1p hN).smul_pos hlam₂_pos,
    isWeakCubicSystemSol_smul_of_isWeakCubicNLS (kwongProfile_isWeakCubicNLS hN) ?_ ?_⟩
  · calc μ₁ * normScale₁ μ₁ μ₂ β ^ 3 + β * normScale₁ μ₁ μ₂ β * normScale₂ μ₁ μ₂ β ^ 2
        = normScale₁ μ₁ μ₂ β * (μ₁ * normScale₁ μ₁ μ₂ β ^ 2 + β * normScale₂ μ₁ μ₂ β ^ 2) := by
          ring
      _ = normScale₁ μ₁ μ₂ β := by rw [hcomb₁, mul_one]
  · calc μ₂ * normScale₂ μ₁ μ₂ β ^ 3 + β * normScale₁ μ₁ μ₂ β ^ 2 * normScale₂ μ₁ μ₂ β
        = normScale₂ μ₁ μ₂ β * (μ₂ * normScale₂ μ₁ μ₂ β ^ 2 + β * normScale₁ μ₁ μ₂ β ^ 2) := by
          ring
      _ = normScale₂ μ₁ μ₂ β := by rw [hcomb₂, mul_one]

/-- For $\mu_1, \mu_2, \beta > 0$ with $\beta \notin [\min\{\mu_1, \mu_2\}, \max\{\mu_1, \mu_2\}]$
(covering both the weak-coupling range $0 < \beta < \min\{\mu_1, \mu_2\}$ and the strong-coupling
range $\beta > \max\{\mu_1, \mu_2\}$), `(syncSol₁ hN μ₁ μ₂ β, syncSol₂ hN μ₁ μ₂ β)` is a positive
radial weak solution of `IsWeakCubicSystemSol μ₁ μ₂ β`. -/
theorem syncSol_isPosRadialSol {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ β : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hβ : 0 < β)
    (hβ_out : β ∉ Set.Icc (min μ₁ μ₂) (max μ₁ μ₂)) :
    IsRadialW1p (syncSol₁ hN μ₁ μ₂ β) ∧ IsRadialW1p (syncSol₂ hN μ₁ μ₂ β) ∧
      IsPosW1p (syncSol₁ hN μ₁ μ₂ β) ∧ IsPosW1p (syncSol₂ hN μ₁ μ₂ β) ∧
      IsWeakCubicSystemSol μ₁ μ₂ β (syncSol₁ hN μ₁ μ₂ β) (syncSol₂ hN μ₁ μ₂ β) := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hβ_out
  rcases hβ_out with hweak | hstrong
  · have h₁ : β < μ₁ := lt_of_lt_of_le hweak (min_le_left _ _)
    have h₂ : β < μ₂ := lt_of_lt_of_le hweak (min_le_right _ _)
    have hD : 0 < normDet μ₁ μ₂ β := (lemma3_1_params hβ hweak).1
    exact syncSol_isPosRadialSol_of_quot_pos hN (div_pos (sub_pos.mpr h₂) hD)
      (div_pos (sub_pos.mpr h₁) hD)
  · have h₁ : μ₁ < β := lt_of_le_of_lt (le_max_left _ _) hstrong
    have h₂ : μ₂ < β := lt_of_le_of_lt (le_max_right _ _) hstrong
    have hD_neg : normDet μ₁ μ₂ β < 0 := by
      rw [normDet_def, sq]
      exact sub_neg.mpr (mul_lt_mul'' h₁ h₂ hμ₁.le hμ₂.le)
    exact syncSol_isPosRadialSol_of_quot_pos hN
      (div_pos_of_neg_of_neg (sub_neg.mpr h₂) hD_neg)
      (div_pos_of_neg_of_neg (sub_neg.mpr h₁) hD_neg)

/-- In the weak-coupling regime $0 < \beta < \min\{\mu_1, \mu_2\}$ ($N \in \{2, 3\}$), the
synchronised pair `(syncSol₁ hN μ₁ μ₂ β, syncSol₂ hN μ₁ μ₂ β)` is a positive radial weak solution
of `IsWeakCubicSystemSol μ₁ μ₂ β`. -/
theorem syncSol_weakCoupling_spec {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ β : ℝ}
    (hβ : 0 < β) (hmin : β < min μ₁ μ₂) :
    IsRadialW1p (syncSol₁ hN μ₁ μ₂ β) ∧ IsRadialW1p (syncSol₂ hN μ₁ μ₂ β) ∧
      IsPosW1p (syncSol₁ hN μ₁ μ₂ β) ∧ IsPosW1p (syncSol₂ hN μ₁ μ₂ β) ∧
      IsWeakCubicSystemSol μ₁ μ₂ β (syncSol₁ hN μ₁ μ₂ β) (syncSol₂ hN μ₁ μ₂ β) :=
  syncSol_isPosRadialSol hN
    (hβ.trans (lt_of_lt_of_le hmin (min_le_left _ _)))
    (hβ.trans (lt_of_lt_of_le hmin (min_le_right _ _)))
    hβ (fun hmem ↦ hmin.not_ge hmem.1)

end SynchronizedState

/-! ### Moving-planes bridge to $H^1(\mathbb{R}^N)$ translations -/

section MovingPlanesBridge

/-- For $N \in \{2, 3\}$ and $\mu_1, \mu_2, \beta > 0$, every positive weak solution
$(u, v) \in H^1(\mathbb{R}^N) \times H^1(\mathbb{R}^N)$ of `IsWeakCubicSystemSol μ₁ μ₂ β` is the
simultaneous spatial translate by some $x_0 \in \mathbb{R}^N$ of a positive radial weak solution
$(u_0, v_0)$. -/
theorem exists_translateH1_pos_radial_of_isWeakCubicSystemSol {N : ℕ} (hN : N = 2 ∨ N = 3)
    {μ₁ μ₂ β : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hβ : 0 < β) {u v : H¹(⊤Ω[N])}
    (hu_pos : IsPosW1p u) (hv_pos : IsPosW1p v)
    (hsol : IsWeakCubicSystemSol μ₁ μ₂ β u v) :
    ∃ (x₀ : ℝ^[N]) (u₀ v₀ : H¹(⊤Ω[N])),
      IsRadialW1p u₀ ∧ IsRadialW1p v₀ ∧ IsPosW1p u₀ ∧ IsPosW1p v₀ ∧
      IsWeakCubicSystemSol μ₁ μ₂ β u₀ v₀ ∧
      u = translateH1 x₀ u₀ ∧ v = translateH1 x₀ v₀ := by
  obtain ⟨hg₁_inf, hg₂_inf, hug₁, hug₂, hg_pos, hpde₁, hpde₂, hg₁_lim, hg₂_lim, _⟩ :=
    exists_classical_pos_smooth_of_isWeakCubicSystemSol hN μ₁ μ₂ β hsol
      hu_pos.ne_zero hv_pos.ne_zero hu_pos.ae_nonneg hv_pos.ae_nonneg
  obtain ⟨x₀, uRad, vRad, _, _, _, _, _, huRad_rep, hvRad_rep⟩ :=
    coupled_movingPlanes_radial N (by omega) μ₁ μ₂ β hμ₁ hμ₂ hβ
      (hg₁_inf.of_le (by norm_num)) (hg₂_inf.of_le (by norm_num))
      (fun x ↦ (hg_pos x).1) (fun x ↦ (hg_pos x).2) hpde₁ hpde₂ hg₁_lim hg₂_lim
  let u₀ : H¹(⊤Ω[N]) := translateH1 (-x₀) u
  let v₀ : H¹(⊤Ω[N]) := translateH1 (-x₀) v
  have hu₀_rad : IsRadialW1p u₀ := by
    refine (isRadialW1p_iff_exists_radialProfile (by omega) u₀).mpr ⟨uRad, ?_⟩
    have htr := (measurePreserving_add_right (volume : Measure ℝ^[N]) x₀
      ).quasiMeasurePreserving.ae_eq_comp hug₁
    filter_upwards [value_translateH1_ae (-x₀) u, htr] with x hx1 hx2
    have hx2' : W1p.value u (x + x₀) =
        TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u) (x + x₀) := hx2
    rw [hx1, sub_neg_eq_add, hx2', huRad_rep (x + x₀), add_sub_cancel_right]
  have hv₀_rad : IsRadialW1p v₀ := by
    refine (isRadialW1p_iff_exists_radialProfile (by omega) v₀).mpr ⟨vRad, ?_⟩
    have htr := (measurePreserving_add_right (volume : Measure ℝ^[N]) x₀
      ).quasiMeasurePreserving.ae_eq_comp hug₂
    filter_upwards [value_translateH1_ae (-x₀) v, htr] with x hx1 hx2
    have hx2' : W1p.value v (x + x₀) =
        TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value v) (x + x₀) := hx2
    rw [hx1, sub_neg_eq_add, hx2', hvRad_rep (x + x₀), add_sub_cancel_right]
  have hu_inv : u = translateH1 x₀ u₀ := by
    dsimp only [u₀]
    rw [translateH1_add, add_neg_cancel, translateH1_zero, LinearIsometryEquiv.coe_refl, id_eq]
  have hv_inv : v = translateH1 x₀ v₀ := by
    dsimp only [v₀]
    rw [translateH1_add, add_neg_cancel, translateH1_zero, LinearIsometryEquiv.coe_refl, id_eq]
  exact ⟨x₀, u₀, v₀, hu₀_rad, hv₀_rad, hu_pos.translateH1 (-x₀), hv_pos.translateH1 (-x₀),
    hsol.translateH1 (-x₀), hu_inv, hv_inv⟩

end MovingPlanesBridge

/-! ### Decoupled lower endpoint $\beta = 0$ -/

section DecoupledEndpoint

private lemma isWeakCubicNLS_sqrt_smul_of_cubic_eq {N : ℕ} {μ : ℝ} (hμ : 0 < μ)
    {z : H¹(⊤Ω[N])}
    (hz : ∀ φ : H¹(⊤Ω[N]),
      Integrable (fun x ↦ μ * W1p.value z x ^ 3 * W1p.value φ x) volume ∧
      ⟪W1p.gradient z, W1p.gradient φ⟫_ℝ + ⟪W1p.value z, W1p.value φ⟫_ℝ =
        ∫ x, μ * W1p.value z x ^ 3 * W1p.value φ x) :
    IsWeakCubicNLS (Real.sqrt μ • z) := by
  refine isWeakCubicNLS_iff.mpr fun φ ↦ ?_
  obtain ⟨hi, he⟩ := hz φ
  have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have hae : (fun x ↦ W1p.value (Real.sqrt μ • z) x ^ 3 * W1p.value φ x) =ᵐ[volume]
      fun x ↦ Real.sqrt μ * (μ * W1p.value z x ^ 3 * W1p.value φ x) := by
    filter_upwards [value_smul_ae_vol (Real.sqrt μ) z] with x hx
    rw [hx]
    calc (Real.sqrt μ * W1p.value z x) ^ 3 * W1p.value φ x
        = Real.sqrt μ * (Real.sqrt μ ^ 2 * W1p.value z x ^ 3 * W1p.value φ x) := by ring
      _ = Real.sqrt μ * (μ * W1p.value z x ^ 3 * W1p.value φ x) := by rw [hsq]
  refine ⟨(hi.const_mul (Real.sqrt μ)).congr hae.symm, ?_⟩
  rw [h1_inner_smul_left, he, integral_congr_ae hae, integral_const_mul]

private lemma isWeakCubicSystemSol_zero_iff {N : ℕ} {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {u v : H¹(⊤Ω[N])} :
    IsWeakCubicSystemSol μ₁ μ₂ 0 u v ↔
      IsWeakCubicNLS (Real.sqrt μ₁ • u) ∧ IsWeakCubicNLS (Real.sqrt μ₂ • v) := by
  constructor
  · intro hsol
    refine ⟨isWeakCubicNLS_sqrt_smul_of_cubic_eq hμ₁ fun φ ↦ ?_,
      isWeakCubicNLS_sqrt_smul_of_cubic_eq hμ₂ fun φ ↦ ?_⟩
    · obtain ⟨hi₁, _, he₁, _⟩ := isWeakCubicSystemSol_iff.mp hsol φ
      simp only [zero_mul, add_zero] at hi₁ he₁
      exact ⟨hi₁, he₁⟩
    · obtain ⟨_, hi₂, _, he₂⟩ := isWeakCubicSystemSol_iff.mp hsol φ
      simp only [zero_mul, add_zero] at hi₂ he₂
      exact ⟨hi₂, he₂⟩
  · rintro ⟨hu_nls, hv_nls⟩
    refine isWeakCubicSystemSol_iff.mpr fun φ ↦ ?_
    have hs₁_pos : 0 < Real.sqrt μ₁ := Real.sqrt_pos.mpr hμ₁
    have hs₂_pos : 0 < Real.sqrt μ₂ := Real.sqrt_pos.mpr hμ₂
    have hs₁_sq : Real.sqrt μ₁ ^ 2 = μ₁ := Real.sq_sqrt hμ₁.le
    have hs₂_sq : Real.sqrt μ₂ ^ 2 = μ₂ := Real.sq_sqrt hμ₂.le
    obtain ⟨hi₁, he₁⟩ := isWeakCubicNLS_iff.mp hu_nls φ
    obtain ⟨hi₂, he₂⟩ := isWeakCubicNLS_iff.mp hv_nls φ
    have hae₁ : (fun x ↦ (μ₁ * W1p.value u x ^ 3 + 0 * W1p.value u x * W1p.value v x ^ 2) *
          W1p.value φ x) =ᵐ[volume]
        fun x ↦ (Real.sqrt μ₁)⁻¹ * (W1p.value (Real.sqrt μ₁ • u) x ^ 3 * W1p.value φ x) := by
      filter_upwards [value_smul_ae_vol (Real.sqrt μ₁) u] with x hx
      rw [hx]
      have hcube : (Real.sqrt μ₁ * W1p.value u x) ^ 3 =
          Real.sqrt μ₁ * (μ₁ * W1p.value u x ^ 3) := by
        calc (Real.sqrt μ₁ * W1p.value u x) ^ 3
            = Real.sqrt μ₁ * (Real.sqrt μ₁ ^ 2 * W1p.value u x ^ 3) := by ring
          _ = Real.sqrt μ₁ * (μ₁ * W1p.value u x ^ 3) := by rw [hs₁_sq]
      rw [hcube, zero_mul, zero_mul, add_zero, ← mul_assoc, ← mul_assoc,
        inv_mul_cancel₀ hs₁_pos.ne', one_mul]
    have hae₂ : (fun x ↦ (μ₂ * W1p.value v x ^ 3 + 0 * W1p.value u x ^ 2 * W1p.value v x) *
          W1p.value φ x) =ᵐ[volume]
        fun x ↦ (Real.sqrt μ₂)⁻¹ * (W1p.value (Real.sqrt μ₂ • v) x ^ 3 * W1p.value φ x) := by
      filter_upwards [value_smul_ae_vol (Real.sqrt μ₂) v] with x hx
      rw [hx]
      have hcube : (Real.sqrt μ₂ * W1p.value v x) ^ 3 =
          Real.sqrt μ₂ * (μ₂ * W1p.value v x ^ 3) := by
        calc (Real.sqrt μ₂ * W1p.value v x) ^ 3
            = Real.sqrt μ₂ * (Real.sqrt μ₂ ^ 2 * W1p.value v x ^ 3) := by ring
          _ = Real.sqrt μ₂ * (μ₂ * W1p.value v x ^ 3) := by rw [hs₂_sq]
      rw [hcube, zero_mul, zero_mul, add_zero, ← mul_assoc, ← mul_assoc,
        inv_mul_cancel₀ hs₂_pos.ne', one_mul]
    rw [h1_inner_smul_left] at he₁ he₂
    refine ⟨(hi₁.const_mul _).congr hae₁.symm, (hi₂.const_mul _).congr hae₂.symm, ?_, ?_⟩
    · rw [integral_congr_ae hae₁, integral_const_mul, ← he₁,
        inv_mul_cancel_left₀ hs₁_pos.ne']
    · rw [integral_congr_ae hae₂, integral_const_mul, ← he₂,
        inv_mul_cancel_left₀ hs₂_pos.ne']

private lemma smul_inv_smul_w1p {N : ℕ} {c : ℝ} (hc : c ≠ 0) (z : H¹(⊤Ω[N])) :
    c • (c⁻¹ • z) = z := by
  rw [smul_smul, mul_inv_cancel₀ hc, one_smul]

private lemma smul_translateH1_inv_smul {N : ℕ} (x : ℝ^[N]) {c : ℝ} (hc : c ≠ 0)
    (z : H¹(⊤Ω[N])) :
    c • translateH1 x (c⁻¹ • z) = translateH1 x z := by
  rw [← translateH1_smul, smul_inv_smul_w1p hc]

/-- At the decoupled endpoint $\beta = 0$ ($\mu_1, \mu_2 > 0$, $N \in \{2, 3\}$), the pair
$(\mu_1^{-1/2} w, \mu_2^{-1/2} w)$ is a positive radial weak solution of
`IsWeakCubicSystemSol μ₁ μ₂ 0`. -/
theorem decoupled_sync_isPosRadialSol {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    let u := (Real.sqrt μ₁)⁻¹ • kwongProfile hN
    let v := (Real.sqrt μ₂)⁻¹ • kwongProfile hN
    IsRadialW1p u ∧ IsRadialW1p v ∧ IsPosW1p u ∧ IsPosW1p v ∧
      IsWeakCubicSystemSol μ₁ μ₂ 0 u v := by
  dsimp only
  have hs₁ : 0 < Real.sqrt μ₁ := Real.sqrt_pos.mpr hμ₁
  have hs₂ : 0 < Real.sqrt μ₂ := Real.sqrt_pos.mpr hμ₂
  refine ⟨(kwongProfile_isRadialW1p hN).smul _, (kwongProfile_isRadialW1p hN).smul _,
    (kwongProfile_isPosW1p hN).smul_pos (inv_pos.mpr hs₁),
    (kwongProfile_isPosW1p hN).smul_pos (inv_pos.mpr hs₂), ?_⟩
  rw [isWeakCubicSystemSol_zero_iff hμ₁ hμ₂, smul_inv_smul_w1p hs₁.ne',
    smul_inv_smul_w1p hs₂.ne']
  exact ⟨kwongProfile_isWeakCubicNLS hN, kwongProfile_isWeakCubicNLS hN⟩

/-- At the decoupled endpoint $\beta = 0$ ($\mu_1, \mu_2 > 0$, $N \in \{2, 3\}$), every positive
radial weak solution $(u, v)$ of `IsWeakCubicSystemSol μ₁ μ₂ 0` equals
$(\mu_1^{-1/2} w, \mu_2^{-1/2} w)$. -/
theorem decoupled_pos_radial_unique {N : ℕ} (hN : N = 2 ∨ N = 3) {μ₁ μ₂ : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) {u v : H¹(⊤Ω[N])}
    (hu_rad : IsRadialW1p u) (hv_rad : IsRadialW1p v)
    (hu_pos : IsPosW1p u) (hv_pos : IsPosW1p v)
    (hsol : IsWeakCubicSystemSol μ₁ μ₂ 0 u v) :
    u = (Real.sqrt μ₁)⁻¹ • kwongProfile hN ∧ v = (Real.sqrt μ₂)⁻¹ • kwongProfile hN := by
  have hs₁ : 0 < Real.sqrt μ₁ := Real.sqrt_pos.mpr hμ₁
  have hs₂ : 0 < Real.sqrt μ₂ := Real.sqrt_pos.mpr hμ₂
  obtain ⟨hu_nls, hv_nls⟩ := (isWeakCubicSystemSol_zero_iff hμ₁ hμ₂).mp hsol
  have hu_eq := eq_kwongProfile_of_isPosRadialCubicNLS hN
    (hu_rad.smul (Real.sqrt μ₁)) (hu_pos.smul_pos hs₁) hu_nls
  have hv_eq := eq_kwongProfile_of_isPosRadialCubicNLS hN
    (hv_rad.smul (Real.sqrt μ₂)) (hv_pos.smul_pos hs₂) hv_nls
  exact ⟨by rw [← hu_eq, smul_smul, inv_mul_cancel₀ hs₁.ne', one_smul],
    by rw [← hv_eq, smul_smul, inv_mul_cancel₀ hs₂.ne', one_smul]⟩

/-- At the decoupled endpoint $\beta = 0$ ($\mu_1, \mu_2 > 0$, $N \in \{2, 3\}$), uniqueness up to
simultaneous spatial translation fails: there exists a positive weak solution $(u, v)$ of
`IsWeakCubicSystemSol μ₁ μ₂ 0` that is not a common translate of
$(\mu_1^{-1/2} w, \mu_2^{-1/2} w)$. -/
theorem decoupled_not_unique_mod_simultaneous_translation {N : ℕ} (hN : N = 2 ∨ N = 3)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    ∃ u v : H¹(⊤Ω[N]), IsPosW1p u ∧ IsPosW1p v ∧ IsWeakCubicSystemSol μ₁ μ₂ 0 u v ∧
      ¬ ∃ x₀ : ℝ^[N],
        u = translateH1 x₀ ((Real.sqrt μ₁)⁻¹ • kwongProfile hN) ∧
        v = translateH1 x₀ ((Real.sqrt μ₂)⁻¹ • kwongProfile hN) := by
  let e₀ : ℝ^[N] := EuclideanSpace.basisFun (Fin N) ℝ ⟨0, by omega⟩
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have h1 : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin N) ℝ).norm_eq_one ⟨0, by omega⟩
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have hs₁ : 0 < Real.sqrt μ₁ := Real.sqrt_pos.mpr hμ₁
  have hs₂ : 0 < Real.sqrt μ₂ := Real.sqrt_pos.mpr hμ₂
  let u : H¹(⊤Ω[N]) := (Real.sqrt μ₁)⁻¹ • kwongProfile hN
  let v : H¹(⊤Ω[N]) := translateH1 e₀ ((Real.sqrt μ₂)⁻¹ • kwongProfile hN)
  have hu_eq : Real.sqrt μ₁ • u = kwongProfile hN := smul_inv_smul_w1p hs₁.ne' (kwongProfile hN)
  have hv_eq : Real.sqrt μ₂ • v = translateH1 e₀ (kwongProfile hN) :=
    smul_translateH1_inv_smul e₀ hs₂.ne' (kwongProfile hN)
  refine ⟨u, v, (kwongProfile_isPosW1p hN).smul_pos (inv_pos.mpr hs₁),
    ((kwongProfile_isPosW1p hN).smul_pos (inv_pos.mpr hs₂)).translateH1 e₀, ?_, ?_⟩
  · rw [isWeakCubicSystemSol_zero_iff hμ₁ hμ₂, hu_eq, hv_eq]
    exact ⟨kwongProfile_isWeakCubicNLS hN, (kwongProfile_isWeakCubicNLS hN).translateH1 e₀⟩
  · rintro ⟨x₀, hx₁, hx₂⟩
    have htr₁ : translateH1 0 (kwongProfile hN) = translateH1 x₀ (kwongProfile hN) := by
      have h1 : Real.sqrt μ₁ • u =
          Real.sqrt μ₁ • translateH1 x₀ ((Real.sqrt μ₁)⁻¹ • kwongProfile hN) :=
        congrArg (fun z : H¹(⊤Ω[N]) ↦ Real.sqrt μ₁ • z) hx₁
      rw [hu_eq, smul_translateH1_inv_smul x₀ hs₁.ne'] at h1
      simpa only [translateH1_zero, LinearIsometryEquiv.coe_refl, id_eq] using h1
    have hx₀_zero : x₀ = 0 := (translateH1_kwongProfile_injective hN htr₁).symm
    have htr₂ : translateH1 e₀ (kwongProfile hN) = translateH1 x₀ (kwongProfile hN) := by
      have h2 : Real.sqrt μ₂ • v =
          Real.sqrt μ₂ • translateH1 x₀ ((Real.sqrt μ₂)⁻¹ • kwongProfile hN) :=
        congrArg (fun z : H¹(⊤Ω[N]) ↦ Real.sqrt μ₂ • z) hx₂
      rw [hv_eq, smul_translateH1_inv_smul x₀ hs₂.ne'] at h2
      exact h2
    exact he₀_ne ((translateH1_kwongProfile_injective hN htr₂).trans hx₀_zero)

end DecoupledEndpoint

/-! ### Isotropic upper endpoint $\mu_1 = \mu_2 = \beta = \mu > 0$ -/

section IsotropicEndpoint

/-- At the isotropic endpoint $\mu_1 = \mu_2 = \beta = \mu > 0$ ($N \in \{2, 3\}$), for every
mixing angle $\vartheta \in (0, \pi / 2)$, the pair
$(\mu^{-1/2} \cos\vartheta\,w, \mu^{-1/2} \sin\vartheta\,w)$ is a positive radial weak solution of
`IsWeakCubicSystemSol μ μ μ`. -/
theorem isotropic_family_isPosRadialSol {N : ℕ} (hN : N = 2 ∨ N = 3) {μ ϑ : ℝ}
    (hμ : 0 < μ) (hϑ : ϑ ∈ Set.Ioo 0 (Real.pi / 2)) :
    let u := ((Real.sqrt μ)⁻¹ * Real.cos ϑ) • kwongProfile hN
    let v := ((Real.sqrt μ)⁻¹ * Real.sin ϑ) • kwongProfile hN
    IsRadialW1p u ∧ IsRadialW1p v ∧ IsPosW1p u ∧ IsPosW1p v ∧
      IsWeakCubicSystemSol μ μ μ u v := by
  dsimp only
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hcos : 0 < Real.cos ϑ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hϑ.1, Real.pi_pos], hϑ.2⟩
  have hsin : 0 < Real.sin ϑ :=
    Real.sin_pos_of_pos_of_lt_pi hϑ.1 (by linarith [hϑ.2, Real.pi_pos])
  let a : ℝ := (Real.sqrt μ)⁻¹ * Real.cos ϑ
  let b : ℝ := (Real.sqrt μ)⁻¹ * Real.sin ϑ
  have ha_pos : 0 < a := mul_pos (inv_pos.mpr hs) hcos
  have hb_pos : 0 < b := mul_pos (inv_pos.mpr hs) hsin
  have hsq_sum : μ * (a ^ 2 + b ^ 2) = 1 := by
    dsimp only [a, b]
    calc μ * (((Real.sqrt μ)⁻¹ * Real.cos ϑ) ^ 2 + ((Real.sqrt μ)⁻¹ * Real.sin ϑ) ^ 2)
        = μ * ((Real.sqrt μ ^ 2)⁻¹ * (Real.cos ϑ ^ 2 + Real.sin ϑ ^ 2)) := by ring
      _ = μ * (μ⁻¹ * 1) := by rw [Real.sq_sqrt hμ.le, Real.cos_sq_add_sin_sq]
      _ = 1 := by rw [mul_one, mul_inv_cancel₀ hμ.ne']
  refine ⟨(kwongProfile_isRadialW1p hN).smul a, (kwongProfile_isRadialW1p hN).smul b,
    (kwongProfile_isPosW1p hN).smul_pos ha_pos, (kwongProfile_isPosW1p hN).smul_pos hb_pos,
    isWeakCubicSystemSol_smul_of_isWeakCubicNLS (kwongProfile_isWeakCubicNLS hN) ?_ ?_⟩
  · calc μ * a ^ 3 + μ * a * b ^ 2 = a * (μ * (a ^ 2 + b ^ 2)) := by ring
      _ = a := by rw [hsq_sum, mul_one]
  · calc μ * b ^ 3 + μ * a ^ 2 * b = b * (μ * (a ^ 2 + b ^ 2)) := by ring
      _ = b := by rw [hsq_sum, mul_one]

/-- At the isotropic endpoint $\mu_1 = \mu_2 = \beta = \mu > 0$ ($N \in \{2, 3\}$), positive radial
solutions are not unique: there exist two distinct positive radial weak solutions of
`IsWeakCubicSystemSol μ μ μ`. -/
theorem isotropic_endpoint_radial_not_unique {N : ℕ} (hN : N = 2 ∨ N = 3) {μ : ℝ}
    (hμ : 0 < μ) :
    ∃ u₁ v₁ u₂ v₂ : H¹(⊤Ω[N]),
      (u₁, v₁) ≠ (u₂, v₂) ∧
      IsRadialW1p u₁ ∧ IsRadialW1p v₁ ∧ IsPosW1p u₁ ∧ IsPosW1p v₁ ∧
      IsWeakCubicSystemSol μ μ μ u₁ v₁ ∧
      IsRadialW1p u₂ ∧ IsRadialW1p v₂ ∧ IsPosW1p u₂ ∧ IsPosW1p v₂ ∧
      IsWeakCubicSystemSol μ μ μ u₂ v₂ := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have h1 : Real.pi / 6 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have h2 : Real.pi / 3 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hs1 := isotropic_family_isPosRadialSol hN hμ h1
  have hs2 := isotropic_family_isPosRadialSol hN hμ h2
  dsimp only at hs1 hs2
  refine ⟨_, _, _, _, ?_, hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, hs1.2.2.2.2,
    hs2.1, hs2.2.1, hs2.2.2.1, hs2.2.2.2.1, hs2.2.2.2.2⟩
  intro heq
  have hv_eq : ((Real.sqrt μ)⁻¹ * Real.sin (Real.pi / 6)) • kwongProfile hN =
      ((Real.sqrt μ)⁻¹ * Real.sin (Real.pi / 3)) • kwongProfile hN := congrArg Prod.snd heq
  have hsub : (((Real.sqrt μ)⁻¹ * Real.sin (Real.pi / 6)) -
      ((Real.sqrt μ)⁻¹ * Real.sin (Real.pi / 3))) • kwongProfile hN = 0 := by
    rw [sub_smul, hv_eq, sub_self]
  have hsc : (Real.sqrt μ)⁻¹ * Real.sin (Real.pi / 6) =
      (Real.sqrt μ)⁻¹ * Real.sin (Real.pi / 3) :=
    sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (kwongProfile_ne_zero hN))
  have hsin_eq : Real.sin (Real.pi / 6) = Real.sin (Real.pi / 3) :=
    mul_left_cancel₀ (inv_ne_zero (Real.sqrt_pos.mpr hμ).ne') hsc
  rw [Real.sin_pi_div_six, Real.sin_pi_div_three] at hsin_eq
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma deriv_zero_of_even_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf_even : ∀ r : ℝ, f (-r) = f r) : deriv f 0 = 0 := by
  have hf_diff : Differentiable ℝ f := hf.differentiable (by simp)
  have h1 : HasDerivAt (fun s : ℝ ↦ f (-s)) (-deriv f (-0)) 0 := by
    simpa only [Function.comp_def, smul_eq_mul, mul_neg, mul_one, neg_mul, one_mul] using
      (hf_diff (-0)).hasDerivAt.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have hfun : (fun s : ℝ ↦ f (-s)) = f := funext hf_even
  rw [hfun, neg_zero] at h1
  linarith [h1.unique (hf_diff 0).hasDerivAt]

private lemma fderiv_fderiv_eq_second_deriv_line {N : ℕ} {g : ℝ^[N] → ℝ} (hg : ContDiff ℝ ∞ g)
    (x v : ℝ^[N]) :
    fderiv ℝ (fun y ↦ fderiv ℝ g y v) x v = deriv (deriv (fun t : ℝ ↦ g (x + t • v))) 0 := by
  let φ : ℝ → ℝ := fun t ↦ g (x + t • v)
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • v) v t := fun t ↦
    (((hasDerivAt_id t).smul_const v).const_add x).congr_deriv (one_smul ℝ v)
  have hφ_deriv : deriv φ = fun t : ℝ ↦ fderiv ℝ g (x + t • v) v := funext fun t ↦
    ((hg.differentiable (by simp) (x + t • v)).hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  have hfd_diff : DifferentiableAt ℝ (fun y : ℝ^[N] ↦ fderiv ℝ g y v) (x + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact ((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).clm_apply
      (differentiableAt_const v)
  have hchain := (hfd_diff.hasFDerivAt.comp_hasDerivAt 0 (hline 0)).deriv
  rw [zero_smul, add_zero] at hchain
  rw [hφ_deriv]
  exact hchain.symm

private lemma laplacian_radial_ray_pos {N : ℕ} (hN : 0 < N) {g : ℝ^[N] → ℝ}
    (hg : ContDiff ℝ ∞ g) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hrep : ∀ x : ℝ^[N], g x = f ‖x‖) {r : ℝ} (hr : 0 < r) :
    Δ g (r • EuclideanSpace.basisFun (Fin N) ℝ ⟨0, hN⟩) =
      deriv (deriv f) r + (((N - 1 : ℕ) : ℝ) / r) * deriv f r := by
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  let i₀ : Fin N := ⟨0, hN⟩
  let e₀ : ℝ^[N] := b i₀
  have he₀ : ‖e₀‖ = 1 := b.norm_eq_one i₀
  have hg_diff : DifferentiableAt ℝ (fderiv ℝ g) (r • e₀) :=
    (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (r • e₀)
  rw [laplacian_eq_sum_fderiv_fderiv_apply b hg_diff,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hterm0 : fderiv ℝ (fun y ↦ fderiv ℝ g y (b i₀)) (r • e₀) (b i₀) = deriv (deriv f) r := by
    rw [fderiv_fderiv_eq_second_deriv_line hg (r • e₀) e₀]
    have hev1 : deriv (fun t : ℝ ↦ g (r • e₀ + t • e₀)) =ᶠ[𝓝 0] fun t : ℝ ↦ deriv f (r + t) := by
      filter_upwards [Ioi_mem_nhds (neg_lt_zero.mpr hr)] with t ht
      have hnb : (fun s : ℝ ↦ g (r • e₀ + s • e₀)) =ᶠ[𝓝 t] fun s : ℝ ↦ f (r + s) := by
        filter_upwards [Ioi_mem_nhds (Set.mem_Ioi.mp ht)] with s hs
        have hrs : 0 < r + s := by linarith [Set.mem_Ioi.mp hs]
        rw [← add_smul, hrep, norm_smul, Real.norm_of_nonneg hrs.le, he₀, mul_one]
      rw [hnb.deriv_eq]
      exact (((hf.differentiable (by simp) (r + t)).hasDerivAt.comp t
        ((hasDerivAt_id t).const_add r)).congr_deriv (mul_one _)).deriv
    rw [hev1.deriv_eq]
    have hdf_at : DifferentiableAt ℝ (deriv f) (r + id (0 : ℝ)) := by
      rw [id_eq, add_zero]
      exact (contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) r
    have hcomp := hdf_at.hasDerivAt.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add r)
    rw [id_eq, add_zero, mul_one] at hcomp
    exact hcomp.deriv
  have htermj : ∀ j ∈ Finset.univ.erase i₀,
      fderiv ℝ (fun y ↦ fderiv ℝ g y (b j)) (r • e₀) (b j) = deriv f r / r := by
    intro j hj
    rw [fderiv_fderiv_eq_second_deriv_line hg (r • e₀) (b j)]
    have hortho : ∀ t : ℝ, ‖r • e₀ + t • b j‖ = √(r ^ 2 + t ^ 2) := fun t ↦ by
      have hbj : ‖b j‖ = 1 := b.norm_eq_one j
      have hinner : ⟪e₀, b j⟫_ℝ = 0 := b.orthonormal.2 (Finset.ne_of_mem_erase hj).symm
      have hsq : ‖r • e₀ + t • b j‖ ^ 2 = r ^ 2 + t ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he₀, hbj,
          mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hinner,
          mul_zero, mul_zero, mul_zero, add_zero]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hfun : (fun t : ℝ ↦ g (r • e₀ + t • b j)) = fun t : ℝ ↦ f √(r ^ 2 + t ^ 2) :=
      funext fun t ↦ by rw [hrep, hortho t]
    rw [hfun]
    let ψ : ℝ → ℝ := fun t ↦ √(r ^ 2 + t ^ 2)
    have hψ_pos : ∀ t : ℝ, 0 < r ^ 2 + t ^ 2 := fun t ↦ by positivity
    have hψ_cd : ContDiff ℝ ∞ ψ :=
      (contDiff_const.add (contDiff_id.pow 2)).sqrt fun t ↦ (hψ_pos t).ne'
    have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (t / ψ t) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ r ^ 2 + s ^ 2) (2 * t) t :=
        ((hasDerivAt_pow 2 t).const_add (r ^ 2)).congr_deriv (by simp)
      exact (h1.sqrt (hψ_pos t).ne').congr_deriv (by dsimp only [ψ]; ring)
    have hcomp_deriv : deriv (fun t : ℝ ↦ f (ψ t)) = fun t : ℝ ↦ deriv f (ψ t) * (t / ψ t) :=
      funext fun t ↦ ((hf.differentiable (by simp) (ψ t)).hasDerivAt.comp t (hψ_deriv t)).deriv
    have hu_diff : DifferentiableAt ℝ (fun t : ℝ ↦ deriv f (ψ t)) 0 :=
      ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) (ψ 0)).comp 0
        (hψ_cd.differentiable (by simp) 0)
    have hψ0 : ψ 0 = r := by simp [ψ, Real.sqrt_sq hr.le]
    have hw_deriv : HasDerivAt (fun t : ℝ ↦ t / ψ t) (1 / r) 0 := by
      have h := HasDerivAt.div (hasDerivAt_id (0 : ℝ)) (hψ_deriv 0) (by rw [hψ0]; exact hr.ne')
      exact h.congr_deriv (by rw [hψ0]; dsimp only [id_eq]; field_simp [hr.ne']; ring)
    have hprod := (hu_diff.hasDerivAt.mul hw_deriv).congr_deriv (by
      rw [show (0 : ℝ) / ψ 0 = 0 from zero_div _, mul_zero, zero_add, hψ0])
    rw [hcomp_deriv]
    change deriv ((fun t ↦ deriv f (ψ t)) * fun t ↦ t / ψ t) 0 = deriv f r / r
    rw [hprod.deriv]
    ring
  rw [hterm0, Finset.sum_congr rfl htermj, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma radial_wronskian_proportional {m : ℕ} {μ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContDiff ℝ ∞ f₁) (hf₂ : ContDiff ℝ ∞ f₂) (hf₁_pos : ∀ r : ℝ, 0 < f₁ r)
    (hd₁_zero : deriv f₁ 0 = 0) (hd₂_zero : deriv f₂ 0 = 0)
    (hode₁ : ∀ r : ℝ, 0 < r →
      deriv (deriv f₁) r + ((m : ℝ) / r) * deriv f₁ r - f₁ r +
        μ * (f₁ r ^ 2 + f₂ r ^ 2) * f₁ r = 0)
    (hode₂ : ∀ r : ℝ, 0 < r →
      deriv (deriv f₂) r + ((m : ℝ) / r) * deriv f₂ r - f₂ r +
        μ * (f₁ r ^ 2 + f₂ r ^ 2) * f₂ r = 0) :
    ∀ r : ℝ, 0 ≤ r → f₂ r = (f₂ 0 / f₁ 0) * f₁ r := by
  let wron : ℝ → ℝ := fun r ↦ f₁ r * deriv f₂ r - f₂ r * deriv f₁ r
  let W : ℝ → ℝ := fun r ↦ r ^ m * wron r
  have hdf₁ : ContDiff ℝ ∞ (deriv f₁) := (contDiff_infty_iff_deriv.mp hf₁).2
  have hdf₂ : ContDiff ℝ ∞ (deriv f₂) := (contDiff_infty_iff_deriv.mp hf₂).2
  have hwron_cont : Continuous wron :=
    (hf₁.continuous.mul hdf₂.continuous).sub (hf₂.continuous.mul hdf₁.continuous)
  have hW_cont : Continuous W := (continuous_id.pow m).mul hwron_cont
  have hwron_zero : wron 0 = 0 := by
    dsimp only [wron]
    rw [hd₁_zero, hd₂_zero, mul_zero, mul_zero, sub_self]
  have hW_zero : W 0 = 0 := by dsimp only [W]; rw [hwron_zero, mul_zero]
  have hW_deriv : ∀ r : ℝ, 0 < r → HasDerivAt W 0 r := fun r hr ↦ by
    have hd_f₁ : HasDerivAt f₁ (deriv f₁ r) r := (hf₁.differentiable (by simp) r).hasDerivAt
    have hd_f₂ : HasDerivAt f₂ (deriv f₂ r) r := (hf₂.differentiable (by simp) r).hasDerivAt
    have hdd_f₁ : HasDerivAt (deriv f₁) (deriv (deriv f₁) r) r :=
      (hdf₁.differentiable (by simp) r).hasDerivAt
    have hdd_f₂ : HasDerivAt (deriv f₂) (deriv (deriv f₂) r) r :=
      (hdf₂.differentiable (by simp) r).hasDerivAt
    have hwron_d : HasDerivAt wron (-((m : ℝ) / r) * wron r) r := by
      refine ((hd_f₁.mul hdd_f₂).sub (hd_f₂.mul hdd_f₁)).congr_deriv ?_
      have h1 := hode₁ r hr
      have h2 := hode₂ r hr
      have hdd1 : deriv (deriv f₁) r =
          -((m : ℝ) / r) * deriv f₁ r + f₁ r - μ * (f₁ r ^ 2 + f₂ r ^ 2) * f₁ r := by linarith
      have hdd2 : deriv (deriv f₂) r =
          -((m : ℝ) / r) * deriv f₂ r + f₂ r - μ * (f₁ r ^ 2 + f₂ r ^ 2) * f₂ r := by linarith
      dsimp only [wron]
      rw [hdd1, hdd2]
      ring
    have hpow_d : HasDerivAt (fun s : ℝ ↦ s ^ m) ((m : ℝ) * r ^ (m - 1)) r := by
      simpa using hasDerivAt_pow m r
    refine (hpow_d.mul hwron_d).congr_deriv ?_
    cases m with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, show r ^ (k + 1) = r ^ k * r by ring]
      field_simp [hr.ne']
      ring
  have hwron_eq_zero : ∀ r : ℝ, 0 ≤ r → wron r = 0 := fun r hr ↦ by
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · exact hwron_zero
    · obtain ⟨_, _, hsl⟩ := exists_hasDerivAt_eq_slope W (fun _ ↦ (0 : ℝ)) hr_pos
        hW_cont.continuousOn (fun s hs ↦ hW_deriv s hs.1)
      rw [hW_zero, sub_zero, sub_zero] at hsl
      have hWr : W r = 0 := (div_eq_zero_iff.mp hsl.symm).resolve_right hr_pos.ne'
      exact (mul_eq_zero.mp hWr).resolve_left (pow_pos hr_pos m).ne'
  let q : ℝ → ℝ := fun r ↦ f₂ r / f₁ r
  have hq_cont : Continuous q := hf₂.continuous.div hf₁.continuous fun r ↦ (hf₁_pos r).ne'
  have hq_deriv : ∀ r : ℝ, 0 < r → HasDerivAt q 0 r := fun r hr ↦ by
    have hd_f₁ : HasDerivAt f₁ (deriv f₁ r) r := (hf₁.differentiable (by simp) r).hasDerivAt
    have hd_f₂ : HasDerivAt f₂ (deriv f₂ r) r := (hf₂.differentiable (by simp) r).hasDerivAt
    refine (hd_f₂.div hd_f₁ (hf₁_pos r).ne').congr_deriv ?_
    have h0 := hwron_eq_zero r hr.le
    dsimp only [wron] at h0
    have hnum : deriv f₂ r * f₁ r - f₂ r * deriv f₁ r = 0 := by linarith
    rw [hnum, zero_div]
  intro r hr
  have hqr : q r = q 0 := by
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · rfl
    · obtain ⟨_, _, hsl⟩ := exists_hasDerivAt_eq_slope q (fun _ ↦ (0 : ℝ)) hr_pos
        hq_cont.continuousOn (fun s hs ↦ hq_deriv s hs.1)
      rw [sub_zero] at hsl
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hsl.symm).resolve_right hr_pos.ne')
  dsimp only [q] at hqr
  exact (div_eq_iff (hf₁_pos r).ne').mp hqr

/-- At the isotropic upper endpoint $\mu_1 = \mu_2 = \beta = \mu > 0$ ($N \in \{2, 3\}$), every
positive radial weak solution $(u, v)$ of `IsWeakCubicSystemSol μ μ μ` belongs to the
one-parameter family $(\mu^{-1/2} \cos\vartheta\,w, \mu^{-1/2} \sin\vartheta\,w)$ for some
$\vartheta \in (0, \pi / 2)$. -/
theorem isotropic_endpoint_pos_radial_classification {N : ℕ} (hN : N = 2 ∨ N = 3) {μ : ℝ}
    (hμ : 0 < μ) {u v : H¹(⊤Ω[N])}
    (hu_rad : IsRadialW1p u) (hv_rad : IsRadialW1p v)
    (hu_pos : IsPosW1p u) (hv_pos : IsPosW1p v)
    (hsol : IsWeakCubicSystemSol μ μ μ u v) :
    ∃ ϑ ∈ Set.Ioo 0 (Real.pi / 2),
      u = ((Real.sqrt μ)⁻¹ * Real.cos ϑ) • kwongProfile hN ∧
      v = ((Real.sqrt μ)⁻¹ * Real.sin ϑ) • kwongProfile hN := by
  have hN0 : 0 < N := by omega
  obtain ⟨hg₁_inf, hg₂_inf, hug₁, hug₂, hg_pos, hpde₁, hpde₂, _, _, _⟩ :=
    exists_classical_pos_smooth_of_isWeakCubicSystemSol hN μ μ μ hsol
      hu_pos.ne_zero hv_pos.ne_zero hu_pos.ae_nonneg hv_pos.ae_nonneg
  let g₁ := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value u)
  let g₂ := TauCeti.MeasureTheory.preciseRepresentative volume (W1p.value v)
  let f₁ := radialProfile hN0 u
  let f₂ := radialProfile hN0 v
  let e₀ : ℝ^[N] := EuclideanSpace.basisFun (Fin N) ℝ ⟨0, hN0⟩
  have hray_cd : ContDiff ℝ ∞ (fun r : ℝ ↦ r • e₀) := contDiff_id.smul contDiff_const
  have hf₁_inf : ContDiff ℝ ∞ f₁ := by
    change ContDiff ℝ ∞ (radialProfile hN0 u)
    rw [radialProfile_def]
    exact hg₁_inf.comp hray_cd
  have hf₂_inf : ContDiff ℝ ∞ f₂ := by
    change ContDiff ℝ ∞ (radialProfile hN0 v)
    rw [radialProfile_def]
    exact hg₂_inf.comp hray_cd
  have hf₁_even : ∀ r : ℝ, f₁ (-r) = f₁ r :=
    hu_rad.radialProfile_even hN0 hug₁ hg₁_inf.continuous
  have hf₂_even : ∀ r : ℝ, f₂ (-r) = f₂ r :=
    hv_rad.radialProfile_even hN0 hug₂ hg₂_inf.continuous
  have hrep₁ : ∀ x : ℝ^[N], g₁ x = f₁ ‖x‖ :=
    hu_rad.preciseRepresentative_eq_radialProfile hN0 hug₁ hg₁_inf.continuous
  have hrep₂ : ∀ x : ℝ^[N], g₂ x = f₂ ‖x‖ :=
    hv_rad.preciseRepresentative_eq_radialProfile hN0 hug₂ hg₂_inf.continuous
  have hf₁_pos : ∀ r : ℝ, 0 < f₁ r := fun r ↦ by
    change 0 < radialProfile hN0 u r
    rw [radialProfile_apply]
    exact (hg_pos (r • e₀)).1
  have hf₂_pos : ∀ r : ℝ, 0 < f₂ r := fun r ↦ by
    change 0 < radialProfile hN0 v r
    rw [radialProfile_apply]
    exact (hg_pos (r • e₀)).2
  have hode₁ : ∀ r : ℝ, 0 < r →
      deriv (deriv f₁) r + (((N - 1 : ℕ) : ℝ) / r) * deriv f₁ r - f₁ r +
        μ * (f₁ r ^ 2 + f₂ r ^ 2) * f₁ r = 0 := fun r hr ↦ by
    have hΔ := laplacian_radial_ray_pos hN0 hg₁_inf f₁ hf₁_inf hrep₁ hr
    have hp := hpde₁ (r • e₀)
    have hr1 : g₁ (r • e₀) = f₁ r := (radialProfile_apply hN0 u r).symm
    have hr2 : g₂ (r • e₀) = f₂ r := (radialProfile_apply hN0 v r).symm
    change -Δ g₁ (r • e₀) + g₁ (r • e₀) =
      μ * g₁ (r • e₀) ^ 3 + μ * g₁ (r • e₀) * g₂ (r • e₀) ^ 2 at hp
    rw [hΔ, hr1, hr2] at hp
    linarith
  have hode₂ : ∀ r : ℝ, 0 < r →
      deriv (deriv f₂) r + (((N - 1 : ℕ) : ℝ) / r) * deriv f₂ r - f₂ r +
        μ * (f₁ r ^ 2 + f₂ r ^ 2) * f₂ r = 0 := fun r hr ↦ by
    have hΔ := laplacian_radial_ray_pos hN0 hg₂_inf f₂ hf₂_inf hrep₂ hr
    have hp := hpde₂ (r • e₀)
    have hr1 : g₁ (r • e₀) = f₁ r := (radialProfile_apply hN0 u r).symm
    have hr2 : g₂ (r • e₀) = f₂ r := (radialProfile_apply hN0 v r).symm
    change -Δ g₂ (r • e₀) + g₂ (r • e₀) =
      μ * g₂ (r • e₀) ^ 3 + μ * g₁ (r • e₀) ^ 2 * g₂ (r • e₀) at hp
    rw [hΔ, hr1, hr2] at hp
    linarith
  let k : ℝ := f₂ 0 / f₁ 0
  have hk_pos : 0 < k := div_pos (hf₂_pos 0) (hf₁_pos 0)
  have hprop : ∀ r : ℝ, 0 ≤ r → f₂ r = k * f₁ r :=
    radial_wronskian_proportional hf₁_inf hf₂_inf hf₁_pos
      (deriv_zero_of_even_smooth hf₁_inf hf₁_even)
      (deriv_zero_of_even_smooth hf₂_inf hf₂_even) hode₁ hode₂
  have hv_eq_ku : v = k • u := by
    refine W1p.ext_value (Lp.ext (ae_restrict_of_ae ?_))
    filter_upwards [hug₁, hug₂, value_smul_ae_vol k u] with x hx₁ hx₂ hxk
    rw [hx₂, hxk, hx₁]
    change g₂ x = k * g₁ x
    rw [hrep₂ x, hrep₁ x, hprop ‖x‖ (norm_nonneg x)]
  have hμk_pos : 0 < μ * (1 + k ^ 2) := mul_pos hμ (by positivity)
  have hu_scaled_nls : IsWeakCubicNLS (Real.sqrt (μ * (1 + k ^ 2)) • u) := by
    refine isWeakCubicNLS_sqrt_smul_of_cubic_eq hμk_pos fun φ ↦ ?_
    obtain ⟨hi₁, _, he₁, _⟩ := isWeakCubicSystemSol_iff.mp hsol φ
    have hae : (fun x ↦ (μ * W1p.value u x ^ 3 + μ * W1p.value u x * W1p.value v x ^ 2) *
          W1p.value φ x) =ᵐ[volume]
        fun x ↦ μ * (1 + k ^ 2) * W1p.value u x ^ 3 * W1p.value φ x := by
      rw [hv_eq_ku]
      filter_upwards [value_smul_ae_vol k u] with x hxk
      rw [hxk]; ring
    exact ⟨hi₁.congr hae, he₁.trans (integral_congr_ae hae)⟩
  have hs_pos : 0 < Real.sqrt (μ * (1 + k ^ 2)) := Real.sqrt_pos.mpr hμk_pos
  have hu_kwong : Real.sqrt (μ * (1 + k ^ 2)) • u = kwongProfile hN :=
    eq_kwongProfile_of_isPosRadialCubicNLS hN
      (hu_rad.smul _) (hu_pos.smul_pos hs_pos) hu_scaled_nls
  have hu_form : u = (Real.sqrt (μ * (1 + k ^ 2)))⁻¹ • kwongProfile hN := by
    rw [← hu_kwong, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
  let ϑ : ℝ := Real.arctan k
  have hϑ_mem : ϑ ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.mpr hk_pos, Real.arctan_lt_pi_div_two k⟩
  have hsqrt_mul : Real.sqrt (μ * (1 + k ^ 2)) = Real.sqrt μ * Real.sqrt (1 + k ^ 2) :=
    Real.sqrt_mul hμ.le (1 + k ^ 2)
  refine ⟨ϑ, hϑ_mem, ?_, ?_⟩
  · dsimp only [ϑ]
    rw [hu_form, Real.cos_arctan, hsqrt_mul, mul_inv, one_div]
  · dsimp only [ϑ]
    rw [hv_eq_ku, hu_form, smul_smul, Real.sin_arctan, hsqrt_mul, mul_inv]
    congr 1
    ring

/-- At the isotropic upper endpoint $\mu_1 = \mu_2 = \beta = \mu > 0$ ($N \in \{2, 3\}$), every
positive weak solution $(u, v) \in H^1(\mathbb{R}^N) \times H^1(\mathbb{R}^N)$ of
`IsWeakCubicSystemSol μ μ μ` is a simultaneous spatial translate of
$(\mu^{-1/2} \cos\vartheta\,w, \mu^{-1/2} \sin\vartheta\,w)$ for some $x_0 \in \mathbb{R}^N$ and
$\vartheta \in (0, \pi / 2)$. -/
theorem isotropic_endpoint_pos_classification_mod_translation {N : ℕ} (hN : N = 2 ∨ N = 3)
    {μ : ℝ} (hμ : 0 < μ) {u v : H¹(⊤Ω[N])}
    (hu_pos : IsPosW1p u) (hv_pos : IsPosW1p v)
    (hsol : IsWeakCubicSystemSol μ μ μ u v) :
    ∃ (x₀ : ℝ^[N]) (ϑ : ℝ), ϑ ∈ Set.Ioo 0 (Real.pi / 2) ∧
      u = translateH1 x₀ (((Real.sqrt μ)⁻¹ * Real.cos ϑ) • kwongProfile hN) ∧
      v = translateH1 x₀ (((Real.sqrt μ)⁻¹ * Real.sin ϑ) • kwongProfile hN) := by
  obtain ⟨x₀, u₀, v₀, hu₀_rad, hv₀_rad, hu₀_pos, hv₀_pos, hsol₀, rfl, rfl⟩ :=
    exists_translateH1_pos_radial_of_isWeakCubicSystemSol hN hμ hμ hμ hu_pos hv_pos hsol
  obtain ⟨ϑ, hϑ, rfl, rfl⟩ :=
    isotropic_endpoint_pos_radial_classification hN hμ hu₀_rad hv₀_rad hu₀_pos hv₀_pos hsol₀
  exact ⟨x₀, ϑ, hϑ, rfl, rfl⟩

end IsotropicEndpoint

end Papers.arxiv_2607_28279

end
end
