module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Abbas, Abdelhalim Azzouz, Gauhar
   Rahman, Khidir Shaib Mohamed, "A fractional variational problem on a continuous-discrete time
   scale: coercivity and weak solvability", arXiv:2603.14178v2, https://arxiv.org/abs/2603.14178.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».arxiv_2603_14178.HybridTimeScaleExample
public import PaperLib.Analysis.Sobolev.GagliardoHilbert.Lipschitz

/-!
# Reduced Galerkin Subspace on $\mathbb{T} = [0, 1] \cup \{2, 3\}$ (Section 5.2)

This module formalizes the reduced $m = 1$ affine Galerkin subspace from Section 5.2 (lines
819–829) of Hafida Abbas, Abdelhalim Azzouz, Gauhar Rahman, and Khidir Shaib Mohamed, *A
fractional variational problem on a continuous-discrete time scale: coercivity and weak
solvability* (`arXiv:2603.14178v2`), establishing four-dimensionality of
$\mathcal{X}_{\mathrm{red}} = \{(mx + c, a, b) : m, c, a, b \in \mathbb{R}\}$ and existence and
uniqueness of the Galerkin minimizer.

## Main declarations

- `Papers.«arxiv-2603.14178».affineLipschitzWith`,
  `Papers.«arxiv-2603.14178».affineGagliardoH`,
  `Papers.«arxiv-2603.14178».affineGagliardoH_def`,
  `Papers.«arxiv-2603.14178».affineGagliardoH_add`,
  `Papers.«arxiv-2603.14178».affineGagliardoH_smul`.
- `Papers.«arxiv-2603.14178».reducedGalerkinParamMap`,
  `Papers.«arxiv-2603.14178».reducedGalerkinSubspace`,
  `Papers.«arxiv-2603.14178».mem_reducedGalerkinSubspace_iff`,
  `Papers.«arxiv-2603.14178».reducedGalerkinParamMap_injective`,
  `Papers.«arxiv-2603.14178».finrank_reducedGalerkinSubspace`,
  `Papers.«arxiv-2603.14178».instFiniteDimensionalReducedGalerkinSubspace`,
  `Papers.«arxiv-2603.14178».instCompleteSpaceReducedGalerkinSubspace`,
  `Papers.«arxiv-2603.14178».existsUnique_reducedGalerkin_minimizer`.

## Source correspondence

Formalizes the $m = 1$ Galerkin subspace specialization of Section 5.2 (lines 819–829 of
`A_non_local_transmission.tex`) of Hafida Abbas, Abdelhalim Azzouz, Gauhar Rahman, and Khidir
Shaib Mohamed, *A fractional variational problem on a continuous-discrete time scale: coercivity and
weak solvability* (`arXiv:2603.14178v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_14178

open MeasureTheory
open scoped ENNReal InnerProductSpace NNReal

/-! ### 4. Reduced Galerkin approximation (Section 5.2) -/

/-- Any affine map $x \mapsto m x + c$ is globally $|m|$-Lipschitz on $\mathbb{R}$. -/
theorem affineLipschitzWith (m c : ℝ) : LipschitzWith ‖m‖₊ (fun x : ℝ ↦ m * x + c) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [Real.dist_eq, add_sub_add_right_eq_sub, ← mul_sub, abs_mul, coe_nnNorm,
      Real.norm_eq_abs]
    exact le_rfl

/-- Canonical $H^\alpha(0, 1)$ element represented by the affine function $v(x) = m x + c$ for
$\alpha < 1$. -/
def affineGagliardoH {α : ℝ} (hα : α < 1) (m c : ℝ) : GagliardoH α (Set.Ioo (0 : ℝ) 1) :=
  GagliardoH.ofLipschitzWith hα (Metric.isBounded_Ioo 0 1) (affineLipschitzWith m c)

theorem affineGagliardoH_def {α : ℝ} (hα : α < 1) (m c : ℝ) :
    affineGagliardoH hα m c =
      GagliardoH.ofLipschitzWith hα (Metric.isBounded_Ioo 0 1) (affineLipschitzWith m c) := by
  unfold affineGagliardoH; rfl

theorem affineGagliardoH_add {α : ℝ} (hα : α < 1) (m₁ c₁ m₂ c₂ : ℝ) :
    affineGagliardoH hα (m₁ + m₂) (c₁ + c₂) =
      affineGagliardoH hα m₁ c₁ + affineGagliardoH hα m₂ c₂ := by
  apply GagliardoH.toLp_injective
  rw [GagliardoH.toLp_add]
  apply Lp.ext
  have h1 := GagliardoH.coeFn_ofLipschitzWith (Ω := Set.Ioo (0 : ℝ) 1) hα
    (Metric.isBounded_Ioo 0 1) (affineLipschitzWith (m₁ + m₂) (c₁ + c₂))
  have h2 := GagliardoH.coeFn_ofLipschitzWith (Ω := Set.Ioo (0 : ℝ) 1) hα
    (Metric.isBounded_Ioo 0 1) (affineLipschitzWith m₁ c₁)
  have h3 := GagliardoH.coeFn_ofLipschitzWith (Ω := Set.Ioo (0 : ℝ) 1) hα
    (Metric.isBounded_Ioo 0 1) (affineLipschitzWith m₂ c₂)
  have hadd := Lp.coeFn_add (affineGagliardoH hα m₁ c₁).toLp (affineGagliardoH hα m₂ c₂).toLp
  filter_upwards [h1, h2, h3, hadd] with x hx1 hx2 hx3 hxadd
  dsimp only [affineGagliardoH] at hxadd ⊢
  rw [hx1, hxadd, Pi.add_apply, hx2, hx3]
  ring

theorem affineGagliardoH_smul {α : ℝ} (hα : α < 1) (r m c : ℝ) :
    affineGagliardoH hα (r * m) (r * c) = r • affineGagliardoH hα m c := by
  apply GagliardoH.toLp_injective
  rw [GagliardoH.toLp_smul]
  apply Lp.ext
  have h1 := GagliardoH.coeFn_ofLipschitzWith (Ω := Set.Ioo (0 : ℝ) 1) hα
    (Metric.isBounded_Ioo 0 1) (affineLipschitzWith (r * m) (r * c))
  have h2 := GagliardoH.coeFn_ofLipschitzWith (Ω := Set.Ioo (0 : ℝ) 1) hα
    (Metric.isBounded_Ioo 0 1) (affineLipschitzWith m c)
  have hsmul := Lp.coeFn_smul r (affineGagliardoH hα m c).toLp
  filter_upwards [h1, h2, hsmul] with x hx1 hx2 hxsmul
  dsimp only [affineGagliardoH] at hxsmul ⊢
  rw [hx1, hxsmul, Pi.smul_apply, smul_eq_mul, hx2]
  ring

/-- Linear parameterization $(m, c, a, b) \mapsto (m x + c, a, b)$ into
$\mathcal{H}_\alpha(\mathbb{T})$. -/
def reducedGalerkinParamMap {α : ℝ} (hα : α < 1) : (ℝ × ℝ × ℝ × ℝ) →ₗ[ℝ] HybridSpace 2 α where
  toFun p := mkTimeScaleElement α (affineGagliardoH hα p.1 p.2.1) p.2.2.1 p.2.2.2
  map_add' p q := by
    apply HybridSpace.ext
    · rw [mkTimeScaleElement_cont, HybridSpace.add_cont, mkTimeScaleElement_cont,
        mkTimeScaleElement_cont]
      exact affineGagliardoH_add hα p.1 p.2.1 q.1 q.2.1
    · rw [mkTimeScaleElement_disc, HybridSpace.add_disc, mkTimeScaleElement_disc,
        mkTimeScaleElement_disc]
      ext i
      rw [PiLp.add_apply]
      fin_cases i <;> rfl
  map_smul' r p := by
    apply HybridSpace.ext
    · rw [mkTimeScaleElement_cont, RingHom.id_apply, HybridSpace.smul_cont,
        mkTimeScaleElement_cont]
      exact affineGagliardoH_smul hα r p.1 p.2.1
    · rw [mkTimeScaleElement_disc, RingHom.id_apply, HybridSpace.smul_disc,
        mkTimeScaleElement_disc]
      ext i
      rw [PiLp.smul_apply, smul_eq_mul]
      fin_cases i <;> rfl

/-- The reduced four-dimensional Galerkin subspace
$\mathcal{X}_{\mathrm{red}} = \{(mx + c, a, b) : m, c, a, b \in \mathbb{R}\} \subset
\mathcal{H}_\alpha(\mathbb{T})$ (Section 5.2, lines 821–829, $m = 1$). -/
def reducedGalerkinSubspace {α : ℝ} (hα : α < 1) : Submodule ℝ (HybridSpace 2 α) :=
  LinearMap.range (reducedGalerkinParamMap hα)

theorem mem_reducedGalerkinSubspace_iff {α : ℝ} (hα : α < 1) (u : HybridSpace 2 α) :
    u ∈ reducedGalerkinSubspace hα ↔
      ∃ m c a b : ℝ, u = mkTimeScaleElement α (affineGagliardoH hα m c) a b := by
  simp only [reducedGalerkinSubspace, LinearMap.mem_range, reducedGalerkinParamMap,
    LinearMap.coe_mk, AddHom.coe_mk, Prod.exists]
  exact ⟨fun ⟨m, c, a, b, h⟩ ↦ ⟨m, c, a, b, h.symm⟩, fun ⟨m, c, a, b, h⟩ ↦ ⟨m, c, a, b, h.symm⟩⟩

theorem reducedGalerkinParamMap_injective {α : ℝ} (hα : α < 1) :
    Function.Injective (reducedGalerkinParamMap hα) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨m, c, a, b⟩ hp
  dsimp only [reducedGalerkinParamMap, LinearMap.coe_mk, AddHom.coe_mk] at hp
  have hcont : affineGagliardoH hα m c = 0 := by
    have h := congrArg HybridSpace.cont hp
    rwa [mkTimeScaleElement_cont, HybridSpace.zero_cont] at h
  have h02 : (0 : HybridSpace 2 α).coeff 2 = 0 := by rw [HybridSpace.coeff_def]; simp
  have h03 : (0 : HybridSpace 2 α).coeff 3 = 0 := by rw [HybridSpace.coeff_def]; simp
  have ha : a = 0 := by
    have h := congrArg (fun u : HybridSpace 2 α ↦ u.coeff 2) hp
    rwa [mkTimeScaleElement_coeff_two, h02] at h
  have hb : b = 0 := by
    have h := congrArg (fun u : HybridSpace 2 α ↦ u.coeff 3) hp
    rwa [mkTimeScaleElement_coeff_three, h03] at h
  have hae : (fun x : ℝ ↦ m * x + c) =ᵐ[
      (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)] fun _ : ℝ ↦ (0 : ℝ) := by
    have h1 := GagliardoH.coeFn_ofLipschitzWith (Ω := Set.Ioo (0 : ℝ) 1) hα
      (Metric.isBounded_Ioo 0 1) (affineLipschitzWith m c)
    have h2 : ((affineGagliardoH hα m c).toLp : ℝ → ℝ) =ᵐ[
        (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)] fun _ : ℝ ↦ (0 : ℝ) := by
      rw [hcont, GagliardoH.toLp_zero]
      exact Lp.coeFn_zero ℝ 2 _
    exact h1.symm.trans h2
  have heqOn := volume.eqOn_open_of_ae_eq hae isOpen_Ioo (by fun_prop) continuousOn_const
  have hq1 : m * (1 / 4 : ℝ) + c = 0 := heqOn (by norm_num : (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
  have hq2 : m * (3 / 4 : ℝ) + c = 0 := heqOn (by norm_num : (3 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ) 1)
  have hm : m = 0 := by linarith
  have hc : c = 0 := by linarith
  simp [hm, hc, ha, hb]

/-- Dimension of the reduced Galerkin subspace $\mathcal{X}_{\mathrm{red}}$ (Section 5.2,
lines 821–829): $\dim_{\mathbb{R}} \mathcal{X}_{\mathrm{red}} = 4$. -/
theorem finrank_reducedGalerkinSubspace {α : ℝ} (hα : α < 1) :
    Module.finrank ℝ (reducedGalerkinSubspace hα) = 4 := by
  have hequiv : (ℝ × ℝ × ℝ × ℝ) ≃ₗ[ℝ] reducedGalerkinSubspace hα :=
    LinearEquiv.ofInjective (reducedGalerkinParamMap hα) (reducedGalerkinParamMap_injective hα)
  rw [← hequiv.finrank_eq]
  simp [Module.finrank_prod]

instance instFiniteDimensionalReducedGalerkinSubspace {α : ℝ} (hα : α < 1) :
    FiniteDimensional ℝ (reducedGalerkinSubspace hα) :=
  LinearMap.finiteDimensional_range (reducedGalerkinParamMap hα)

instance instCompleteSpaceReducedGalerkinSubspace {α : ℝ} (hα : α < 1) :
    CompleteSpace (reducedGalerkinSubspace hα) :=
  (Submodule.isComplete_of_finiteDimensional (reducedGalerkinSubspace hα)).completeSpace_coe

/-- Existence and uniqueness of the reduced Galerkin minimizer of $\mathcal{J}$ on
$\mathcal{X}_{\mathrm{red}}$ (Section 5.2). -/
theorem existsUnique_reducedGalerkin_minimizer {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {lam : ℝ} (hlam : 0 < lam)
    (f₀ : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) (F G : ℝ) :
    ∃! u : reducedGalerkinSubspace hα₁,
      ∀ w : reducedGalerkinSubspace hα₁,
        timeScaleFunctional α lam f₀ F G u.1 ≤ timeScaleFunctional α lam f₀ F G w.1 := by
  have hbilin_right_smul : ∀ (c : ℝ) (x y : HybridSpace 2 α),
      hybridBilin α x (c • y) = c * hybridBilin α x y := fun c x y ↦ by
    rw [hybridBilin_comm, hybridBilin_smul_left α, hybridBilin_comm]
  let ι : reducedGalerkinSubspace hα₁ →L[ℝ] HybridSpace 2 α :=
    (reducedGalerkinSubspace hα₁).subtypeL
  let Bred : reducedGalerkinSubspace hα₁ →L[ℝ] reducedGalerkinSubspace hα₁ →L[ℝ] ℝ :=
    (hybridWeakFormBilin 2 α lam).bilinearComp ι ι
  let ℓred : StrongDual ℝ (reducedGalerkinSubspace hα₁) :=
    (hybridRhsFunctional 2 α (timeScaleSource f₀ F G)).comp ι
  have hBred_coerc : IsCoercive Bred := by
    rcases hybridWeakFormBilin_isCoercive (N := 2) (by decide : 1 ≤ 2) hα₀ hlam with
      ⟨c, hc, hcoerc⟩
    refine ⟨c, hc, fun u ↦ ?_⟩
    have hnorm : ‖(u : HybridSpace 2 α)‖ = ‖u‖ := rfl
    simpa only [Bred, ι, ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, hnorm] using hcoerc u.1
  obtain ⟨u₀, hu₀_weak, hu₀_uniq⟩ := hBred_coerc.existsUnique_forall_eq ℓred
  have hweak_to_min : ∀ u : reducedGalerkinSubspace hα₁,
      (∀ φ : reducedGalerkinSubspace hα₁, Bred u φ = ℓred φ) →
      ∀ w : reducedGalerkinSubspace hα₁,
        timeScaleFunctional α lam f₀ F G u.1 ≤ timeScaleFunctional α lam f₀ F G w.1 := by
    intro u hu w
    have hdiff := hybridFunctional_add_sub lam (timeScaleSource f₀ F G) u.1 (w.1 - u.1)
    have hlin : hybridBilin α u.1 (w.1 - u.1) +
        lam * ⟪u.1.toHybridL2, (w.1 - u.1).toHybridL2⟫_ℝ -
        ⟪timeScaleSource f₀ F G, (w.1 - u.1).toHybridL2⟫_ℝ = 0 := by
      have hwu := hu (w - u)
      simp only [Bred, ℓred, ι, ContinuousLinearMap.bilinearComp_apply,
        ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
        Submodule.coe_sub, hybridWeakFormBilin_apply, hybridRhsFunctional_apply] at hwu
      linarith
    have hquad : 0 ≤ (1 / 2 : ℝ) *
        (hybridEnergy α (w.1 - u.1) + lam * ‖(w.1 - u.1).toHybridL2‖ ^ 2) :=
      mul_nonneg (by positivity)
        (add_nonneg (hybridEnergy_nonneg α _) (mul_nonneg hlam.le (sq_nonneg _)))
    have hadd_sub : u.1 + (w.1 - u.1) = w.1 := add_sub_cancel u.1 w.1
    rw [hadd_sub] at hdiff
    rw [timeScaleFunctional_def, timeScaleFunctional_def]
    linarith
  refine ⟨u₀, hweak_to_min u₀ hu₀_weak, fun u hu ↦ hu₀_uniq u fun φ ↦ ?_⟩
  have hplus := hu (u + φ)
  have hminus := hu (u - φ)
  have hdiff_p := hybridFunctional_add_sub lam (timeScaleSource f₀ F G) u.1 φ.1
  have hdiff_m := hybridFunctional_add_sub lam (timeScaleSource f₀ F G) u.1 (-φ.1)
  rw [timeScaleFunctional_def, timeScaleFunctional_def] at hplus hminus
  have hsub_eq : (u - φ).1 = u.1 + -φ.1 := sub_eq_add_neg u.1 φ.1
  rw [hsub_eq] at hminus
  have hneg_bilin : hybridBilin α u.1 (-φ.1) = -hybridBilin α u.1 φ.1 := by
    have h := hbilin_right_smul (-1 : ℝ) u.1 φ.1
    have hneg1 : (-1 : ℝ) • φ.1 = -φ.1 := neg_one_smul ℝ φ.1
    rw [hneg1] at h
    linarith
  have hneg_inner :
      ⟪u.1.toHybridL2, (-φ.1).toHybridL2⟫_ℝ = -⟪u.1.toHybridL2, φ.1.toHybridL2⟫_ℝ := by
    rw [HybridSpace.toHybridL2_neg, inner_neg_right]
  have hneg_rhs :
      ⟪timeScaleSource f₀ F G, (-φ.1).toHybridL2⟫_ℝ =
        -⟪timeScaleSource f₀ F G, φ.1.toHybridL2⟫_ℝ := by
    rw [HybridSpace.toHybridL2_neg, inner_neg_right]
  have hneg_energy : hybridEnergy α (-φ.1) = hybridEnergy α φ.1 := by
    have hneg1 : (-1 : ℝ) • φ.1 = -φ.1 := neg_one_smul ℝ φ.1
    rw [← hybridBilin_self, ← hybridBilin_self, ← hneg1, hybridBilin_smul_left α (-1 : ℝ),
      hbilin_right_smul (-1 : ℝ)]
    ring
  have hneg_norm : ‖(-φ.1).toHybridL2‖ ^ 2 = ‖φ.1.toHybridL2‖ ^ 2 := by
    rw [HybridSpace.toHybridL2_neg, norm_neg]
  rw [hneg_bilin, hneg_inner, hneg_rhs, hneg_energy, hneg_norm] at hdiff_m
  set L : ℝ := hybridBilin α u.1 φ.1 + lam * ⟪u.1.toHybridL2, φ.1.toHybridL2⟫_ℝ -
    ⟪timeScaleSource f₀ F G, φ.1.toHybridL2⟫_ℝ
  set Q : ℝ := (1 / 2 : ℝ) * (hybridEnergy α φ.1 + lam * ‖φ.1.toHybridL2‖ ^ 2)
  have hL0 : L = 0 := by
    by_contra hLne
    have hQ_pos : 0 < Q := by
      have hpos_norm : 0 < ‖φ.1‖ := by
        rcases eq_or_ne φ.1 0 with hφ0 | hφne
        · exfalso
          apply hLne
          dsimp only [L]
          rw [hφ0, HybridSpace.toHybridL2_zero, inner_zero_right, inner_zero_right]
          have hb0 : hybridBilin α u.1 0 = 0 := by
            have h := hbilin_right_smul 0 u.1 0
            simp only [zero_smul, zero_mul] at h
            exact h
          rw [hb0]
          ring
        · exact norm_pos_iff.mpr hφne
      rcases hybridEnergy_add_mul_L2_coercive (N := 2) (by decide : 1 ≤ 2) hα₀ hlam with
        ⟨c, hc, hcoerc⟩
      have h1 := hcoerc φ.1
      have h2 : 0 < c * ‖φ.1‖ ^ 2 := mul_pos hc (sq_pos_of_pos hpos_norm)
      dsimp only [Q]
      linarith
    set t : ℝ := -L / (2 * Q)
    have hdt := hybridFunctional_add_sub lam (timeScaleSource f₀ F G) u.1 (t • φ.1)
    have hsmul_bilin : hybridBilin α u.1 (t • φ.1) = t * hybridBilin α u.1 φ.1 :=
      hbilin_right_smul t u.1 φ.1
    have hsmul_inner :
        ⟪u.1.toHybridL2, (t • φ.1).toHybridL2⟫_ℝ = t * ⟪u.1.toHybridL2, φ.1.toHybridL2⟫_ℝ := by
      rw [HybridSpace.toHybridL2_smul, real_inner_smul_right]
    have hsmul_rhs :
        ⟪timeScaleSource f₀ F G, (t • φ.1).toHybridL2⟫_ℝ =
          t * ⟪timeScaleSource f₀ F G, φ.1.toHybridL2⟫_ℝ := by
      rw [HybridSpace.toHybridL2_smul, real_inner_smul_right]
    have hsmul_energy : hybridEnergy α (t • φ.1) = t ^ 2 * hybridEnergy α φ.1 := by
      rw [← hybridBilin_self, ← hybridBilin_self, hybridBilin_smul_left α t,
        hbilin_right_smul t]
      ring
    have hsmul_norm : ‖(t • φ.1).toHybridL2‖ ^ 2 = t ^ 2 * ‖φ.1.toHybridL2‖ ^ 2 := by
      rw [HybridSpace.toHybridL2_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hsmul_bilin, hsmul_inner, hsmul_rhs, hsmul_energy, hsmul_norm] at hdt
    have hmin_t := hu (u + t • φ)
    rw [timeScaleFunctional_def, timeScaleFunctional_def] at hmin_t
    simp only [Submodule.coe_add, Submodule.coe_smul] at hmin_t
    have ht_eval : t * L + t ^ 2 * Q = -(L ^ 2 / (4 * Q)) := by
      dsimp only [t]
      field_simp [hQ_pos.ne']
      ring
    have hneg_sq : 0 < L ^ 2 / (4 * Q) := div_pos (sq_pos_of_ne_zero hLne) (by linarith)
    have hpoly : t * hybridBilin α u.1 φ.1 + lam * (t * ⟪u.1.toHybridL2, φ.1.toHybridL2⟫_ℝ) -
          t * ⟪timeScaleSource f₀ F G, φ.1.toHybridL2⟫_ℝ +
        (1 / 2 : ℝ) * (t ^ 2 * hybridEnergy α φ.1 + lam * (t ^ 2 * ‖φ.1.toHybridL2‖ ^ 2)) =
        t * L + t ^ 2 * Q := by
      dsimp only [L, Q]
      ring
    rw [hpoly] at hdt
    linarith
  simp only [Bred, ℓred, ι, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    hybridWeakFormBilin_apply, hybridRhsFunctional_apply]
  dsimp only [L] at hL0
  linarith

end Papers.arxiv_2603_14178
