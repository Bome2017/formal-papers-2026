module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Di Gregorio, Guido Carnevale,
   Giuseppe Notarstefano, "Safe Control of Feedback-Interconnected Systems via Singular
   Perturbations", arXiv:2604.02132, https://arxiv.org/abs/2604.02132. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02132.CompositeBounds

import PaperLib.Analysis.ODE.NagumoViability

/-!
# Singular Perturbations for Safety: Main Theorem

Formalization of Theorem 1 (`\label{th:SP}`, Section V) and its Nagumo viability proof on the
flattened Euclidean product space (`\label{sec:proof}`, Appendix) of `arXiv:2604.02132`.

## Main declarations

* `Papers.arxiv_2604_02132.exists_eps_bar_isForwardInvariant_compositeSafeSet`
* `Papers.arxiv_2604_02132.exists_eps_bar_isClosedLoopInterconnectedSafe`

## Formalization Notes

- Formalization note on `\label{th:SP}` (lines 1429--1462) and `\label{sec:proof}` (line 1809):
  uniqueness and local existence of closed-loop solutions on the state space invoke local
  Lipschitz continuity of the feedback controller $\pi$ across $\partial\mathcal{C}$ (stated in
  `\label{lemma:cbf}` and line 1809); `LocallyLipschitz π` is recorded explicitly.
-/

@[expose] public section

namespace Papers.arxiv_2604_02132

open Filter Function InnerProductSpace Metric ODE Set
open scoped NNReal RealInnerProductSpace Topology

section MainResult

variable {n p m : ℕ}

section FlattenedBarrier

variable {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
    EuclideanSpace ℝ (Fin p)}
  {Sx : Set (EuclideanSpace ℝ (Fin n))} {Uset : Set (EuclideanSpace ℝ (Fin m))}
  {h : EuclideanSpace ℝ (Fin n) → ℝ} {U : EuclideanSpace ℝ (Fin p) → ℝ}
  {zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)}
  {π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
  {α : ℝ → ℝ} {Lf Lg Lπ Lα η b₁ b₂ b₃ b₄ ε : ℝ}

private noncomputable def prodEquiv (n p : ℕ) :
    EuclideanSpace ℝ (Fin (n + p)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) :=
  EuclideanSpace.finAddEquivProd

private noncomputable def prodCLM (n p : ℕ) :
    EuclideanSpace ℝ (Fin (n + p)) →L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) :=
  (prodEquiv n p).toContinuousLinearMap

private noncomputable def prodSymmCLM (n p : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin (n + p)) :=
  (prodEquiv n p).symm.toContinuousLinearMap

private noncomputable def flatCompositeBarrier
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (U : EuclideanSpace ℝ (Fin p) → ℝ)
    (zeq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin (n + p))) : ℝ :=
  compositeBarrier h U zeq π (prodEquiv n p y).1 (prodEquiv n p y).2

private noncomputable def flatClosedLoopField
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin p))
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    (y : EuclideanSpace ℝ (Fin (n + p))) : EuclideanSpace ℝ (Fin (n + p)) :=
  (prodEquiv n p).symm (closedLoopInterconnectedField f g π ε (prodEquiv n p y))

private lemma flatClosedLoopField_locallyLipschitz
    (hlip : IsLipschitzInterconnected f g Lf Lg) (hπ_loc : LocallyLipschitz π) (ε : ℝ) :
    LocallyLipschitz (flatClosedLoopField f g π ε) := by
  intro y₀
  obtain ⟨Kπ, tπ, htπ_mem, htπ_lip⟩ := hπ_loc (prodEquiv n p y₀).1
  let U_y : Set (EuclideanSpace ℝ (Fin (n + p))) :=
    (fun y' : EuclideanSpace ℝ (Fin (n + p)) ↦ (prodEquiv n p y').1) ⁻¹' tπ
  have hcont_fst : Continuous (fun y' : EuclideanSpace ℝ (Fin (n + p)) ↦ (prodEquiv n p y').1) :=
    continuous_fst.comp (prodEquiv n p).continuous
  let K : ℝ≥0 := ‖prodSymmCLM n p‖₊ *
    (Real.toNNReal (Lf + |ε⁻¹| * Lg) * (2 + Kπ) * ‖prodCLM n p‖₊)
  refine ⟨K, U_y, hcont_fst.continuousAt htπ_mem, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have h1 : ‖(prodEquiv n p y₁).1 - (prodEquiv n p y₂).1‖ ≤ ‖prodCLM n p‖ * ‖y₁ - y₂‖ := by
    have hsub : (prodEquiv n p y₁).1 - (prodEquiv n p y₂).1 = (prodEquiv n p (y₁ - y₂)).1 := by
      rw [map_sub, Prod.fst_sub]
    rw [hsub]
    exact (norm_fst_le (prodEquiv n p (y₁ - y₂))).trans ((prodCLM n p).le_opNorm _)
  have h2 : ‖(prodEquiv n p y₁).2 - (prodEquiv n p y₂).2‖ ≤ ‖prodCLM n p‖ * ‖y₁ - y₂‖ := by
    have hsub : (prodEquiv n p y₁).2 - (prodEquiv n p y₂).2 = (prodEquiv n p (y₁ - y₂)).2 := by
      rw [map_sub, Prod.snd_sub]
    rw [hsub]
    exact (norm_snd_le (prodEquiv n p (y₁ - y₂))).trans ((prodCLM n p).le_opNorm _)
  have hπ_d : ‖π (prodEquiv n p y₁).1 - π (prodEquiv n p y₂).1‖ ≤
      (Kπ : ℝ) * (‖prodCLM n p‖ * ‖y₁ - y₂‖) := by
    have hd := htπ_lip.dist_le_mul (prodEquiv n p y₁).1 hy₁ (prodEquiv n p y₂).1 hy₂
    rw [dist_eq_norm, dist_eq_norm] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left h1 Kπ.coe_nonneg)
  have hf_d : ‖f (prodEquiv n p y₁).1 (prodEquiv n p y₁).2 (π (prodEquiv n p y₁).1) -
      f (prodEquiv n p y₂).1 (prodEquiv n p y₂).2 (π (prodEquiv n p y₂).1)‖ ≤
      Lf * ((2 + (Kπ : ℝ)) * (‖prodCLM n p‖ * ‖y₁ - y₂‖)) := by
    refine (hlip.norm_f_sub_le _ _ _ _ _ _).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨?_, ?_⟩) hlip.pos_Lf.le
    · have : 0 ≤ (Kπ : ℝ) := Kπ.coe_nonneg
      have : 0 ≤ ‖prodCLM n p‖ := norm_nonneg _
      have : 0 ≤ ‖y₁ - y₂‖ := norm_nonneg _
      positivity
    · have hsum : ‖(prodEquiv n p y₁).1 - (prodEquiv n p y₂).1‖ +
          ‖(prodEquiv n p y₁).2 - (prodEquiv n p y₂).2‖ +
          ‖π (prodEquiv n p y₁).1 - π (prodEquiv n p y₂).1‖ ≤
          (2 + (Kπ : ℝ)) * (‖prodCLM n p‖ * ‖y₁ - y₂‖) := by linarith
      have ha : 0 ≤ ‖(prodEquiv n p y₁).1 - (prodEquiv n p y₂).1‖ := norm_nonneg _
      have hb : 0 ≤ ‖(prodEquiv n p y₁).2 - (prodEquiv n p y₂).2‖ := norm_nonneg _
      have hc : 0 ≤ ‖π (prodEquiv n p y₁).1 - π (prodEquiv n p y₂).1‖ := norm_nonneg _
      nlinarith
  have hg_d : ‖ε⁻¹ • g (prodEquiv n p y₁).2 (prodEquiv n p y₁).1 (π (prodEquiv n p y₁).1) -
      ε⁻¹ • g (prodEquiv n p y₂).2 (prodEquiv n p y₂).1 (π (prodEquiv n p y₂).1)‖ ≤
      |ε⁻¹| * Lg * ((2 + (Kπ : ℝ)) * (‖prodCLM n p‖ * ‖y₁ - y₂‖)) := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    have hg0 : ‖g (prodEquiv n p y₁).2 (prodEquiv n p y₁).1 (π (prodEquiv n p y₁).1) -
        g (prodEquiv n p y₂).2 (prodEquiv n p y₂).1 (π (prodEquiv n p y₂).1)‖ ≤
        Lg * ((2 + (Kπ : ℝ)) * (‖prodCLM n p‖ * ‖y₁ - y₂‖)) := by
      refine (hlip.norm_g_sub_le _ _ _ _ _ _).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨?_, ?_⟩) hlip.pos_Lg.le
      · have : 0 ≤ (Kπ : ℝ) := Kπ.coe_nonneg
        have : 0 ≤ ‖prodCLM n p‖ := norm_nonneg _
        have : 0 ≤ ‖y₁ - y₂‖ := norm_nonneg _
        positivity
      · have hsum : ‖(prodEquiv n p y₁).2 - (prodEquiv n p y₂).2‖ +
            ‖(prodEquiv n p y₁).1 - (prodEquiv n p y₂).1‖ +
            ‖π (prodEquiv n p y₁).1 - π (prodEquiv n p y₂).1‖ ≤
            (2 + (Kπ : ℝ)) * (‖prodCLM n p‖ * ‖y₁ - y₂‖) := by linarith
        have ha : 0 ≤ ‖(prodEquiv n p y₁).2 - (prodEquiv n p y₂).2‖ := norm_nonneg _
        have hb : 0 ≤ ‖(prodEquiv n p y₁).1 - (prodEquiv n p y₂).1‖ := norm_nonneg _
        have hc : 0 ≤ ‖π (prodEquiv n p y₁).1 - π (prodEquiv n p y₂).1‖ := norm_nonneg _
        nlinarith
    calc |ε⁻¹| * ‖g (prodEquiv n p y₁).2 (prodEquiv n p y₁).1 (π (prodEquiv n p y₁).1) -
            g (prodEquiv n p y₂).2 (prodEquiv n p y₂).1 (π (prodEquiv n p y₂).1)‖
        ≤ |ε⁻¹| * (Lg * ((2 + (Kπ : ℝ)) * (‖prodCLM n p‖ * ‖y₁ - y₂‖))) :=
          mul_le_mul_of_nonneg_left hg0 (abs_nonneg _)
      _ = |ε⁻¹| * Lg * ((2 + (Kπ : ℝ)) * (‖prodCLM n p‖ * ‖y₁ - y₂‖)) := by ring
  have hpair_d : ‖closedLoopInterconnectedField f g π ε (prodEquiv n p y₁) -
      closedLoopInterconnectedField f g π ε (prodEquiv n p y₂)‖ ≤
      (Lf + |ε⁻¹| * Lg) * ((2 + (Kπ : ℝ)) * (‖prodCLM n p‖ * ‖y₁ - y₂‖)) := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
      closedLoopInterconnectedField_apply, closedLoopInterconnectedField_apply]
    have hnonneg : 0 ≤ (2 + (Kπ : ℝ)) * (‖prodCLM n p‖ * ‖y₁ - y₂‖) := by
      have : 0 ≤ (Kπ : ℝ) := Kπ.coe_nonneg
      have : 0 ≤ ‖prodCLM n p‖ := norm_nonneg _
      have : 0 ≤ ‖y₁ - y₂‖ := norm_nonneg _
      positivity
    refine max_le ?_ ?_
    · exact hf_d.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hlip.pos_Lg.le)) hnonneg)
    · exact hg_d.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hlip.pos_Lf.le) hnonneg)
  have hL_nonneg : 0 ≤ Lf + |ε⁻¹| * Lg :=
    add_nonneg hlip.pos_Lf.le (mul_nonneg (abs_nonneg _) hlip.pos_Lg.le)
  calc ‖flatClosedLoopField f g π ε y₁ - flatClosedLoopField f g π ε y₂‖
      = ‖(prodSymmCLM n p) (closedLoopInterconnectedField f g π ε (prodEquiv n p y₁) -
          closedLoopInterconnectedField f g π ε (prodEquiv n p y₂))‖ := by
        dsimp only [flatClosedLoopField, prodSymmCLM]
        rw [ContinuousLinearEquiv.coe_coe, ← map_sub]
    _ ≤ ‖prodSymmCLM n p‖ *
          ‖closedLoopInterconnectedField f g π ε (prodEquiv n p y₁) -
            closedLoopInterconnectedField f g π ε (prodEquiv n p y₂)‖ :=
        (prodSymmCLM n p).le_opNorm _
    _ ≤ ‖prodSymmCLM n p‖ *
          ((Lf + |ε⁻¹| * Lg) * ((2 + (Kπ : ℝ)) * (‖prodCLM n p‖ * ‖y₁ - y₂‖))) :=
        mul_le_mul_of_nonneg_left hpair_d (norm_nonneg _)
    _ = (K : ℝ) * ‖y₁ - y₂‖ := by
        dsimp only [K]
        push_cast
        rw [Real.coe_toNNReal _ hL_nonneg]
        ring

private lemma continuousAt_flatCompositeBarrier_of_mem
    (heq : IsFastEquilibriumMap g Sx Uset zeq)
    (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η)
    (hU : IsBoundaryLayerLyapunov g zeq Sx Uset U b₁ b₂ b₃ b₄)
    (hπ_loc : LocallyLipschitz π)
    {y : EuclideanSpace ℝ (Fin (n + p))}
    (hy : prodEquiv n p y ∈ compositeSafeSet h U zeq π) :
    ContinuousAt (flatCompositeBarrier h U zeq π) y := by
  have hx : (prodEquiv n p y).1 ∈ zeroSuperlevelSet h :=
    fst_mem_zeroSuperlevelSet_of_mem_compositeSafeSet hU.nonneg hy
  have hzeq_at : ContinuousAt (Function.uncurry zeq)
      ((prodEquiv n p y).1, π (prodEquiv n p y).1) :=
    heq.continuousAt (hcbf.zeroSuperlevelSet_subset hx) (hcbf.mapsTo_π hx)
  have h1 : ContinuousAt (fun y' : EuclideanSpace ℝ (Fin (n + p)) ↦ (prodEquiv n p y').1) y :=
    continuous_fst.continuousAt.comp (prodEquiv n p).continuous.continuousAt
  have h2 : ContinuousAt (fun y' : EuclideanSpace ℝ (Fin (n + p)) ↦ (prodEquiv n p y').2) y :=
    continuous_snd.continuousAt.comp (prodEquiv n p).continuous.continuousAt
  have hzeq_y : ContinuousAt (fun y' : EuclideanSpace ℝ (Fin (n + p)) ↦
      closedLoopEquilibrium zeq π (prodEquiv n p y').1) y :=
    ContinuousAt.comp (g := Function.uncurry zeq)
      (f := fun y' : EuclideanSpace ℝ (Fin (n + p)) ↦
        ((prodEquiv n p y').1, π (prodEquiv n p y').1))
      hzeq_at (h1.prodMk (hπ_loc.continuous.continuousAt.comp h1))
  exact (hcbf.contDiff_h.continuous.continuousAt.comp h1).sub
    (hU.continuous.continuousAt.comp (h2.sub hzeq_y))

private lemma hasFDerivAt_flatCompositeBarrier_of_mem
    (heq : IsFastEquilibriumMap g Sx Uset zeq)
    (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η)
    (hU : IsBoundaryLayerLyapunov g zeq Sx Uset U b₁ b₂ b₃ b₄)
    (hπ_loc : LocallyLipschitz π)
    {y : EuclideanSpace ℝ (Fin (n + p))}
    (hy : prodEquiv n p y ∈ compositeSafeSet h U zeq π) :
    ∃ L : EuclideanSpace ℝ (Fin (n + p)) →L[ℝ] ℝ,
      HasFDerivAt (flatCompositeBarrier h U zeq π) L y ∧
      L (flatClosedLoopField f g π ε y) =
        ⟪gradient h (prodEquiv n p y).1, f (prodEquiv n p y).1 (prodEquiv n p y).2
          (π (prodEquiv n p y).1)⟫_ℝ -
          ⟪gradient U ((prodEquiv n p y).2 -
            closedLoopEquilibrium zeq π (prodEquiv n p y).1),
            ε⁻¹ • g (prodEquiv n p y).2 (prodEquiv n p y).1 (π (prodEquiv n p y).1) -
              fderivWithin ℝ (closedLoopEquilibrium zeq π) (zeroSuperlevelSet h)
                (prodEquiv n p y).1
                (f (prodEquiv n p y).1 (prodEquiv n p y).2 (π (prodEquiv n p y).1))⟫_ℝ ∧
      (flatCompositeBarrier h U zeq π y = 0 → L ≠ 0) := by
  let fstL : EuclideanSpace ℝ (Fin (n + p)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))).comp
      (prodCLM n p)
  let sndL : EuclideanSpace ℝ (Fin (n + p)) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin p))).comp
      (prodCLM n p)
  set x : EuclideanSpace ℝ (Fin n) := (prodEquiv n p y).1
  set z : EuclideanSpace ℝ (Fin p) := (prodEquiv n p y).2
  have hx : x ∈ zeroSuperlevelSet h :=
    fst_mem_zeroSuperlevelSet_of_mem_compositeSafeSet hU.nonneg hy
  have hhd : HasFDerivAt (fun y' ↦ h (prodEquiv n p y').1) ((fderiv ℝ h x).comp fstL) y :=
    ((hcbf.contDiff_h.differentiable one_ne_zero x).hasFDerivAt).comp y fstL.hasFDerivAt
  rcases (mem_zeroSuperlevelSet_iff.mp hx).eq_or_lt with hx0 | hpos
  · have hzl : x ∈ zeroLevelSet h := mem_zeroLevelSet_iff.mpr hx0.symm
    have hU_le0 : U (z - closedLoopEquilibrium zeq π x) ≤ 0 := by
      have hcb : 0 ≤ h x - U (z - closedLoopEquilibrium zeq π x) := mem_compositeSafeSet_iff.mp hy
      linarith [hx0.symm]
    have hzt0 : z - closedLoopEquilibrium zeq π x = 0 := by
      have h1 : b₁ * ‖z - closedLoopEquilibrium zeq π x‖ ^ 2 ≤ 0 :=
        (hU.lower_bound _).trans hU_le0
      have hsq0 : ‖z - closedLoopEquilibrium zeq π x‖ ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right h1 hU.pos_b₁
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
    have hgradU0 : gradient U (z - closedLoopEquilibrium zeq π x) = 0 := by
      rw [hzt0]; have h1 := hU.norm_gradient_le 0; simp only [norm_zero, mul_zero] at h1
      exact norm_le_zero_iff.mp h1
    have hU_zero_fderiv :
        HasFDerivAt (fun y' ↦ U ((prodEquiv n p y').2 -
          closedLoopEquilibrium zeq π (prodEquiv n p y').1))
          (0 : EuclideanSpace ℝ (Fin (n + p)) →L[ℝ] ℝ) y := by
      rw [hasFDerivAt_iff_isLittleO_nhds_zero]
      obtain ⟨Kπ, tπ, htπ_mem, htπ_lip⟩ := hπ_loc x
      have hzeq_cd := heq.contDiffAt (hcbf.zeroSuperlevelSet_subset hx) (hcbf.mapsTo_π hx)
      obtain ⟨Kzeq, szeq, hszeq_mem, hszeq_lip⟩ := hzeq_cd.exists_lipschitzOnWith
      have hcont_x : ContinuousAt
          (fun d : EuclideanSpace ℝ (Fin (n + p)) ↦ (prodEquiv n p (y + d)).1) 0 :=
        ContinuousAt.comp
          (g := fun w : EuclideanSpace ℝ (Fin (n + p)) ↦ (prodEquiv n p w).1)
          (f := fun d : EuclideanSpace ℝ (Fin (n + p)) ↦ y + d)
          (continuous_fst.continuousAt.comp (prodEquiv n p).continuous.continuousAt)
          (continuous_const.add continuous_id).continuousAt
      have hcont_pair : ContinuousAt (fun d : EuclideanSpace ℝ (Fin (n + p)) ↦
          ((prodEquiv n p (y + d)).1, π (prodEquiv n p (y + d)).1)) 0 :=
        hcont_x.prodMk (hπ_loc.continuous.continuousAt.comp hcont_x)
      have hev_t : ∀ᶠ d in 𝓝 (0 : EuclideanSpace ℝ (Fin (n + p))),
          (prodEquiv n p (y + d)).1 ∈ tπ :=
        hcont_x (by simpa using htπ_mem)
      have hev_s : ∀ᶠ d in 𝓝 (0 : EuclideanSpace ℝ (Fin (n + p))),
          ((prodEquiv n p (y + d)).1, π (prodEquiv n p (y + d)).1) ∈ szeq :=
        hcont_pair (by simpa using hszeq_mem)
      let C : ℝ := ‖prodCLM n p‖ * (1 + (Kzeq : ℝ) * (1 + (Kπ : ℝ)))
      have hC_nn : 0 ≤ C := by dsimp [C]; positivity
      refine Asymptotics.IsBigO.trans_isLittleO (g := fun d : EuclideanSpace ℝ (Fin (n + p)) ↦
          (b₂ * C ^ 2) * ‖d‖ ^ 2) ?_ ?_
      · rw [Asymptotics.isBigO_iff]
        refine ⟨1, ?_⟩
        filter_upwards [hev_t, hev_s] with d hdt hds
        have hx_in : x ∈ tπ := mem_of_mem_nhds htπ_mem
        have hp_in : (x, π x) ∈ szeq := mem_of_mem_nhds hszeq_mem
        have hd_pair : (prodEquiv n p (y + d)).1 - x = (prodEquiv n p d).1 ∧
            (prodEquiv n p (y + d)).2 - z = (prodEquiv n p d).2 := by
          simp only [map_add, Prod.fst_add, Prod.snd_add, add_sub_cancel_left, x, z, and_self]
        have hπ_diff : ‖π (prodEquiv n p (y + d)).1 - π x‖ ≤
            (Kπ : ℝ) * ‖(prodEquiv n p d).1‖ := by
          have h1 := htπ_lip.dist_le_mul (prodEquiv n p (y + d)).1 hdt x hx_in
          rwa [dist_eq_norm, dist_eq_norm, hd_pair.1] at h1
        have hzeq_diff : ‖closedLoopEquilibrium zeq π (prodEquiv n p (y + d)).1 -
            closedLoopEquilibrium zeq π x‖ ≤
            (Kzeq : ℝ) * (1 + (Kπ : ℝ)) * ‖(prodEquiv n p d).1‖ := by
          have h1 := hszeq_lip.dist_le_mul
            ((prodEquiv n p (y + d)).1, π (prodEquiv n p (y + d)).1) hds (x, π x) hp_in
          rw [dist_eq_norm, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub,
            hd_pair.1] at h1
          have hmax : max ‖(prodEquiv n p d).1‖ ‖π (prodEquiv n p (y + d)).1 - π x‖ ≤
              (1 + (Kπ : ℝ)) * ‖(prodEquiv n p d).1‖ :=
            max_le (by nlinarith [Kπ.coe_nonneg, norm_nonneg (prodEquiv n p d).1])
              (hπ_diff.trans (by nlinarith [norm_nonneg (prodEquiv n p d).1]))
          calc ‖closedLoopEquilibrium zeq π (prodEquiv n p (y + d)).1 -
                  closedLoopEquilibrium zeq π x‖
              ≤ (Kzeq : ℝ) * max ‖(prodEquiv n p d).1‖ ‖π (prodEquiv n p (y + d)).1 - π x‖ := h1
            _ ≤ (Kzeq : ℝ) * ((1 + (Kπ : ℝ)) * ‖(prodEquiv n p d).1‖) :=
                mul_le_mul_of_nonneg_left hmax Kzeq.coe_nonneg
            _ = (Kzeq : ℝ) * (1 + (Kπ : ℝ)) * ‖(prodEquiv n p d).1‖ := by ring
        have hw_eq : (prodEquiv n p (y + d)).2 -
            closedLoopEquilibrium zeq π (prodEquiv n p (y + d)).1 =
            (prodEquiv n p d).2 - (closedLoopEquilibrium zeq π (prodEquiv n p (y + d)).1 -
              closedLoopEquilibrium zeq π x) := by
          have hz_sub : (prodEquiv n p (y + d)).2 = z + (prodEquiv n p d).2 := by
            simp only [map_add, Prod.snd_add, z]
          have hzz : z = closedLoopEquilibrium zeq π x := sub_eq_zero.mp hzt0
          rw [hz_sub, hzz]; abel
        have hw_norm : ‖(prodEquiv n p (y + d)).2 -
            closedLoopEquilibrium zeq π (prodEquiv n p (y + d)).1‖ ≤ C * ‖d‖ := by
          rw [hw_eq]
          have htri := norm_sub_le (prodEquiv n p d).2
            (closedLoopEquilibrium zeq π (prodEquiv n p (y + d)).1 -
              closedLoopEquilibrium zeq π x)
          have he1 : ‖(prodEquiv n p d).1‖ ≤ ‖prodCLM n p‖ * ‖d‖ :=
            (norm_fst_le (prodEquiv n p d)).trans ((prodCLM n p).le_opNorm d)
          have he2 : ‖(prodEquiv n p d).2‖ ≤ ‖prodCLM n p‖ * ‖d‖ :=
            (norm_snd_le (prodEquiv n p d)).trans ((prodCLM n p).le_opNorm d)
          have hK_nn : 0 ≤ (Kzeq : ℝ) * (1 + (Kπ : ℝ)) := by positivity
          calc ‖(prodEquiv n p d).2 - (closedLoopEquilibrium zeq π (prodEquiv n p (y + d)).1 -
                  closedLoopEquilibrium zeq π x)‖
              ≤ ‖(prodEquiv n p d).2‖ +
                  ‖closedLoopEquilibrium zeq π (prodEquiv n p (y + d)).1 -
                    closedLoopEquilibrium zeq π x‖ := htri
            _ ≤ ‖prodCLM n p‖ * ‖d‖ +
                  (Kzeq : ℝ) * (1 + (Kπ : ℝ)) * (‖prodCLM n p‖ * ‖d‖) :=
                add_le_add he2 (hzeq_diff.trans (mul_le_mul_of_nonneg_left he1 hK_nn))
            _ = C * ‖d‖ := by dsimp [C]; ring
        have hU0_eq : U ((prodEquiv n p y).2 - closedLoopEquilibrium zeq π (prodEquiv n p y).1) =
            0 := by
          change U (z - closedLoopEquilibrium zeq π x) = 0; rw [hzt0, hU.apply_zero]
        simp only [zero_apply, sub_zero, hU0_eq, Real.norm_eq_abs,
          abs_of_nonneg (hU.nonneg _), one_mul]
        have hsq_le : ‖(prodEquiv n p (y + d)).2 -
            closedLoopEquilibrium zeq π (prodEquiv n p (y + d)).1‖ ^ 2 ≤ (C * ‖d‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
        calc U ((prodEquiv n p (y + d)).2 - closedLoopEquilibrium zeq π (prodEquiv n p (y + d)).1)
            ≤ b₂ * ‖(prodEquiv n p (y + d)).2 -
                closedLoopEquilibrium zeq π (prodEquiv n p (y + d)).1‖ ^ 2 :=
              hU.upper_bound _
          _ ≤ b₂ * (C * ‖d‖) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_le hU.pos_b₂.le
          _ = b₂ * C ^ 2 * ‖d‖ ^ 2 := by ring
          _ ≤ |b₂ * C ^ 2 * ‖d‖ ^ 2| := le_abs_self _
      · have hsq_o : (fun d : EuclideanSpace ℝ (Fin (n + p)) ↦ ‖d‖ ^ 2) =o[𝓝 0]
            (fun d : EuclideanSpace ℝ (Fin (n + p)) ↦ d) := by
          have h1 : (fun d : EuclideanSpace ℝ (Fin (n + p)) ↦ ‖d‖ * ‖d‖) =o[𝓝 0]
              (fun d : EuclideanSpace ℝ (Fin (n + p)) ↦ ‖d‖ * (1 : ℝ)) :=
            (Asymptotics.isBigO_refl (fun d : EuclideanSpace ℝ (Fin (n + p)) ↦ ‖d‖)
              (𝓝 0)).mul_isLittleO Asymptotics.isLittleO_id_one.norm_left
          have h2 : (fun d : EuclideanSpace ℝ (Fin (n + p)) ↦ ‖d‖ ^ 2) =o[𝓝 0]
              (fun d : EuclideanSpace ℝ (Fin (n + p)) ↦ ‖d‖) := by
            simpa only [sq, mul_one] using h1
          exact h2.trans_isBigO (Asymptotics.isBigO_refl _ _).norm_left
        exact (hsq_o.const_mul_left (b₂ * C ^ 2)).congr_left (fun d ↦ by ring)
    refine ⟨(fderiv ℝ h x).comp fstL - 0, hhd.sub hU_zero_fderiv, ?_, ?_⟩
    · simp only [sub_zero, ContinuousLinearMap.comp_apply, hgradU0, inner_zero_left]
      have hfst_val : fstL (flatClosedLoopField f g π ε y) = f x z (π x) := by
        dsimp only [fstL, prodCLM, flatClosedLoopField, x, z]
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          (prodEquiv n p).apply_symm_apply, closedLoopInterconnectedField_apply]
        rfl
      rw [hfst_val, inner_gradient_left]
    · intro _ hL0
      have hne := hcbf.gradient_ne_zero_of_mem_zeroLevelSet hzl
      have heval : ((fderiv ℝ h x).comp fstL - 0) ((prodEquiv n p).symm (gradient h x, 0)) =
          ‖gradient h x‖ ^ 2 := by
        simp only [sub_zero, ContinuousLinearMap.comp_apply]
        have hfst_g : fstL ((prodEquiv n p).symm (gradient h x, 0)) = gradient h x := by
          dsimp only [fstL, prodCLM]
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            (prodEquiv n p).apply_symm_apply]
          rfl
        rw [hfst_g, ← inner_gradient_left, real_inner_self_eq_norm_sq]
      rw [hL0, zero_apply] at heval
      exact hne (norm_eq_zero.mp (sq_eq_zero_iff.mp heval.symm))
  · have hnhds : zeroSuperlevelSet h ∈ 𝓝 x :=
      mem_interior_iff_mem_nhds.mp
        (strictPos_subset_interior_zeroSuperlevelSet hcbf.contDiff_h.continuous hpos)
    have hzeq_fd : HasFDerivAt (closedLoopEquilibrium zeq π)
        (fderivWithin ℝ (closedLoopEquilibrium zeq π) (zeroSuperlevelSet h) x) x :=
      ((hasFDerivWithinAt_closedLoopEquilibrium heq hcbf hx).mono_of_mem_nhdsWithin
        (nhdsWithin_le_nhds hnhds)).hasFDerivAt hnhds |>.congr_fderiv
        (fderivWithin_closedLoopEquilibrium_eq heq hcbf hx).symm
    have hzeq_y_fd : HasFDerivAt (fun y' ↦ closedLoopEquilibrium zeq π (prodEquiv n p y').1)
        ((fderivWithin ℝ (closedLoopEquilibrium zeq π) (zeroSuperlevelSet h) x).comp fstL) y := by
      have hcomp : HasFDerivAt (closedLoopEquilibrium zeq π ∘ fstL)
          ((fderivWithin ℝ (closedLoopEquilibrium zeq π) (zeroSuperlevelSet h) x).comp fstL) y :=
        hzeq_fd.comp y fstL.hasFDerivAt
      exact hcomp
    have herr_fd : HasFDerivAt
        (fun y' ↦ (prodEquiv n p y').2 - closedLoopEquilibrium zeq π (prodEquiv n p y').1)
        (sndL - (fderivWithin ℝ (closedLoopEquilibrium zeq π) (zeroSuperlevelSet h) x).comp fstL)
        y :=
      sndL.hasFDerivAt.sub hzeq_y_fd
    have hU_fd : HasFDerivAt
        (fun y' ↦ U ((prodEquiv n p y').2 - closedLoopEquilibrium zeq π (prodEquiv n p y').1))
        ((fderiv ℝ U (z - closedLoopEquilibrium zeq π x)).comp
          (sndL - (fderivWithin ℝ (closedLoopEquilibrium zeq π) (zeroSuperlevelSet h) x).comp
            fstL)) y :=
      (hU.differentiable _).hasFDerivAt.comp y herr_fd
    let L := (fderiv ℝ h x).comp fstL -
      (fderiv ℝ U (z - closedLoopEquilibrium zeq π x)).comp
        (sndL - (fderivWithin ℝ (closedLoopEquilibrium zeq π) (zeroSuperlevelSet h) x).comp fstL)
    refine ⟨L, hhd.sub hU_fd, ?_, ?_⟩
    · dsimp only [L]
      have hfst_val : fstL (flatClosedLoopField f g π ε y) = f x z (π x) := by
        dsimp only [fstL, prodCLM, flatClosedLoopField, x, z]
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          (prodEquiv n p).apply_symm_apply, closedLoopInterconnectedField_apply]
        rfl
      have hsnd_val : sndL (flatClosedLoopField f g π ε y) = ε⁻¹ • g z x (π x) := by
        dsimp only [sndL, prodCLM, flatClosedLoopField, x, z]
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          (prodEquiv n p).apply_symm_apply, closedLoopInterconnectedField_apply]
        rfl
      simp only [sub_apply, ContinuousLinearMap.comp_apply,
        hfst_val, hsnd_val, inner_gradient_left]
    · intro hV0 hL0
      set ztilde := z - closedLoopEquilibrium zeq π x
      have hU_pos : 0 < U ztilde := by
        have hcb : flatCompositeBarrier h U zeq π y = h x - U ztilde := rfl
        linarith
      have hzt_ne : ztilde ≠ 0 := by
        intro h0; rw [h0, hU.apply_zero] at hU_pos; exact lt_irrefl 0 hU_pos
      have hgU_ne : gradient U ztilde ≠ 0 := by
        intro hg0
        have hlie := hU.lie_le ztilde (hcbf.zeroSuperlevelSet_subset hx) (hcbf.mapsTo_π hx)
        rw [hg0, inner_zero_left] at hlie
        have : 0 < b₃ * ‖ztilde‖ ^ 2 :=
          mul_pos hU.pos_b₃ (sq_pos_of_pos (norm_pos_iff.mpr hzt_ne))
        linarith
      have heval : L ((prodEquiv n p).symm (0, gradient U ztilde)) =
          -‖gradient U ztilde‖ ^ 2 := by
        dsimp only [L]
        have hfst_g : fstL ((prodEquiv n p).symm (0, gradient U ztilde)) = 0 := by
          dsimp only [fstL, prodCLM]
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            (prodEquiv n p).apply_symm_apply]
          rfl
        have hsnd_g : sndL ((prodEquiv n p).symm (0, gradient U ztilde)) = gradient U ztilde := by
          dsimp only [sndL, prodCLM]
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            (prodEquiv n p).apply_symm_apply]
          rfl
        simp only [sub_apply, ContinuousLinearMap.comp_apply, hfst_g, hsnd_g, map_zero, sub_zero]
        rw [← inner_gradient_left, real_inner_self_eq_norm_sq]; ring
      rw [hL0, zero_apply] at heval
      have : ‖gradient U ztilde‖ ^ 2 = 0 := by linarith
      exact hgU_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp this))

/-- **Main Theorem (`\label{th:SP}`, Section V)**:
Under Lipschitz continuity of `f` and `g` (`IsLipschitzInterconnected`), $C^1$ fast equilibrium
map `zeq` (`IsFastEquilibriumMap`), reduced-order robust CBF certificate (`IsReducedOrderRobustCBF`)
with locally Lipschitz feedback controller `π`, and uniform quadratic boundary-layer Lyapunov
function `U` (`IsBoundaryLayerLyapunov`), there exists a critical timescale threshold `εbar > 0`
such that for every `ε ∈ (0, εbar)`, the composite safe set `compositeSafeSet h U zeq π` is
forward invariant for the closed-loop interconnected system `closedLoopInterconnectedField f g π ε`.
-/
theorem exists_eps_bar_isForwardInvariant_compositeSafeSet
    (hlip : IsLipschitzInterconnected f g Lf Lg)
    (heq : IsFastEquilibriumMap g Sx Uset zeq)
    (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η)
    (hU : IsBoundaryLayerLyapunov g zeq Sx Uset U b₁ b₂ b₃ b₄)
    (hπ_loc : LocallyLipschitz π) :
    ∃ εbar > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < εbar →
      IsForwardInvariant (closedLoopInterconnectedField f g π ε) (compositeSafeSet h U zeq π) := by
  obtain ⟨Lrs, Lh, Lzeq, hLrs_nn, hLh_nn, hLzeq_nn, hLrs, hLh, hLzeq⟩ :=
    exists_compact_reduced_bounds hlip heq hcbf
  let εbar := singularPerturbationThreshold b₂ b₃ b₄ Lf Lα η Lrs Lh Lzeq
  refine ⟨εbar, pos_singularPerturbationThreshold hU.pos_b₂ hU.pos_b₃ hU.pos_b₄ hlip.pos_Lf
    hcbf.pos_Lα hcbf.pos_η hLrs_nn hLh_nn hLzeq_nn, fun ε hε_pos hε_lt ↦ ?_⟩
  let S_flat : Set (EuclideanSpace ℝ (Fin (n + p))) :=
    (prodEquiv n p) ⁻¹' compositeSafeSet h U zeq π
  have hS_closed : IsClosed S_flat :=
    (isCompact_compositeSafeSet heq hcbf hU).isClosed.preimage (prodEquiv n p).continuous
  have htan : ∀ y ∈ S_flat,
      flatClosedLoopField f g π ε y ∈ tangentConeAt ℝ≥0 S_flat y := by
    intro y hy
    have hV_nn : 0 ≤ flatCompositeBarrier h U zeq π y := mem_compositeSafeSet_iff.mp hy
    rcases hV_nn.eq_or_lt with hV0 | hVpos
    · obtain ⟨L, hLd, hLeval, hLne⟩ :=
        hasFDerivAt_flatCompositeBarrier_of_mem (ε := ε) heq hcbf hU hπ_loc hy
      have hfd_eq : fderiv ℝ (flatCompositeBarrier h U zeq π) y = L := hLd.fderiv
      have hgrad_ne : gradient (flatCompositeBarrier h U zeq π) y ≠ 0 := by
        intro hg0
        apply hLne hV0.symm
        ext w
        rw [← hfd_eq, ← inner_gradient_left, hg0, inner_zero_left, zero_apply]
      have hlie_nonneg : 0 ≤ ⟪gradient (flatCompositeBarrier h U zeq π) y,
          flatClosedLoopField f g π ε y⟫_ℝ := by
        rw [inner_gradient_left, hfd_eq, hLeval]
        have hb : -α (flatCompositeBarrier h U zeq π y) ≤
            ⟪gradient h (prodEquiv n p y).1, f (prodEquiv n p y).1 (prodEquiv n p y).2
              (π (prodEquiv n p y).1)⟫_ℝ -
              ⟪gradient U ((prodEquiv n p y).2 -
                closedLoopEquilibrium zeq π (prodEquiv n p y).1),
                ε⁻¹ • g (prodEquiv n p y).2 (prodEquiv n p y).1 (π (prodEquiv n p y).1) -
                  fderivWithin ℝ (closedLoopEquilibrium zeq π) (zeroSuperlevelSet h)
                    (prodEquiv n p y).1
                    (f (prodEquiv n p y).1 (prodEquiv n p y).2 (π (prodEquiv n p y).1))⟫_ℝ :=
          compositeBarrier_lie_bound hlip hcbf hU hLrs_nn hLh_nn hLzeq_nn
            hLrs hLh hLzeq hε_pos hε_lt hy
        rw [← hV0, hcbf.isClassKInf_α.isClassK.map_zero, neg_zero] at hb
        exact hb
      have hsub_set : zeroSuperlevelSet (flatCompositeBarrier h U zeq π) ⊆ S_flat :=
        fun _ h' ↦ h'
      exact tangentConeAt_mono hsub_set <|
        mem_tangentConeAt_zeroSuperlevelSet_of_mem_zeroLevelSet hLd.differentiableAt
          (mem_zeroLevelSet_iff.mpr hV0.symm) hgrad_ne hlie_nonneg
    · have hcont := continuousAt_flatCompositeBarrier_of_mem heq hcbf hU hπ_loc hy
      have hmem_int : y ∈ interior S_flat :=
        mem_interior_iff_mem_nhds.mpr <| by
          filter_upwards [hcont (Ioi_mem_nhds hVpos)] with y' hy'
          exact mem_compositeSafeSet_iff.mpr (le_of_lt hy')
      rw [tangentConeAt_eq_univ_of_mem_interior hmem_int]
      exact mem_univ _
  rw [isForwardInvariant_iff]
  intro xz₀ hxz₀ xz hsol t ht
  have hv_loc : LocallyLipschitz (flatClosedLoopField f g π ε) :=
    flatClosedLoopField_locallyLipschitz hlip hπ_loc ε
  let y_sol : ℝ → EuclideanSpace ℝ (Fin (n + p)) := fun s ↦ (prodEquiv n p).symm (xz s)
  let y₀ : EuclideanSpace ℝ (Fin (n + p)) := (prodEquiv n p).symm xz₀
  have hsol_loc : IsLocalForwardODESol (closedLoopInterconnectedField f g π ε) univ xz₀ t xz :=
    hsol.restrict_Icc ht
  have hy_sol : IsLocalForwardODESol (flatClosedLoopField f g π ε) univ y₀ t y_sol := by
    refine ⟨ht, by simp [y_sol, y₀, hsol.apply_zero], fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
    have hd := (prodEquiv n p).symm.hasFDerivAt.comp_hasDerivWithinAt s
      (hsol_loc.hasDerivWithinAt hs)
    change HasDerivWithinAt y_sol (flatClosedLoopField f g π ε (y_sol s)) (Icc 0 t) s
    convert hd using 1
    · rfl
    · dsimp only [flatClosedLoopField, y_sol]
      rw [(prodEquiv n p).apply_symm_apply]
      rfl
  obtain ⟨R₀, hR₀⟩ :=
    (isCompact_Icc.image_of_continuousOn hy_sol.continuousOn).isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hy_norm : ∀ s ∈ Icc 0 t, ‖y_sol s‖ ≤ R := fun s hs ↦
    (mem_closedBall_zero_iff.mp (hR₀ ⟨s, hs, rfl⟩)).trans (le_max_left R₀ 0)
  let φ : EuclideanSpace ℝ (Fin (n + p)) → ℝ := fun w ↦ max 0 (min 1 (R + 1 - ‖w‖))
  have hφ_bounds : ∀ w, 0 ≤ φ w ∧ φ w ≤ 1 := fun w ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hφ_one : ∀ w, ‖w‖ ≤ R → φ w = 1 := fun w hw ↦ by
    simp [φ, min_eq_left (by linarith : 1 ≤ R + 1 - ‖w‖)]
  have hφ_zero : ∀ w, R + 1 ≤ ‖w‖ → φ w = 0 := fun w hw ↦
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hnorm_lip : LipschitzWith 1 (fun w : EuclideanSpace ℝ (Fin (n + p)) ↦ ‖w‖) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le a b
  have hφ_lip : LipschitzWith 1 φ := by
    have hsub : LipschitzWith 1 (fun w : EuclideanSpace ℝ (Fin (n + p)) ↦ R + 1 - ‖w‖) := by
      simpa using (LipschitzWith.const (R + 1)).sub hnorm_lip
    simpa [φ] using (LipschitzWith.const (0 : ℝ)).max ((LipschitzWith.const (1 : ℝ)).min hsub)
  have hK_comp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin (n + p))) (R + 1)) :=
    isCompact_closedBall 0 (R + 1)
  obtain ⟨Lv, hLv⟩ := hv_loc.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK_comp
  obtain ⟨M, hM_raw⟩ := (hK_comp.image_of_continuousOn hLv.continuousOn.norm).bddAbove
  let M₀ : ℝ := max M 0
  have hM : ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + p))) (R + 1),
      ‖flatClosedLoopField f g π ε w‖ ≤ M₀ := fun w hw ↦
    (hM_raw ⟨w, hw, rfl⟩).trans (le_max_left M 0)
  let Lcut : ℝ≥0 := Real.toNNReal M₀ + Lv
  have hLcut_coe : (Lcut : ℝ) = M₀ + Lv := by
    change (Real.toNNReal M₀ : ℝ) + (Lv : ℝ) = M₀ + (Lv : ℝ)
    rw [Real.coe_toNNReal _ (le_max_right M 0)]
  have hw_lip : LipschitzWith Lcut (fun w ↦ φ w • flatClosedLoopField f g π ε w) := by
    have hout : ∀ a b, a ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + p))) (R + 1) →
        b ∉ closedBall (0 : EuclideanSpace ℝ (Fin (n + p))) (R + 1) →
        ‖φ a • flatClosedLoopField f g π ε a - φ b • flatClosedLoopField f g π ε b‖ ≤
          (Lcut : ℝ) * dist a b := fun a b ha hb ↦ by
      have hb_gt : R + 1 ≤ ‖b‖ :=
        le_of_lt (not_le.mp fun hle ↦ hb (mem_closedBall_zero_iff.mpr hle))
      have hφb : φ b = 0 := hφ_zero b hb_gt
      have hφa : φ a ≤ dist a b := by
        have h0 : |φ a - φ b| ≤ dist a b := by simpa [Real.dist_eq] using hφ_lip.dist_le_mul a b
        rwa [hφb, sub_zero, abs_of_nonneg (hφ_bounds a).1] at h0
      rw [hφb, zero_smul, sub_zero, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hφ_bounds a).1, hLcut_coe, add_mul]
      have h1 : φ a * ‖flatClosedLoopField f g π ε a‖ ≤ M₀ * dist a b :=
        (mul_le_mul hφa (hM a ha) (norm_nonneg _) dist_nonneg).trans_eq (mul_comm _ _)
      nlinarith [Lv.coe_nonneg, dist_nonneg (x := a) (y := b)]
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [dist_eq_norm]
    by_cases ha : a ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + p))) (R + 1)
    · by_cases hb : b ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + p))) (R + 1)
      · have hφ_dist : |φ a - φ b| ≤ dist a b := by
          simpa [Real.dist_eq] using hφ_lip.dist_le_mul a b
        have hsplit : φ a • flatClosedLoopField f g π ε a - φ b • flatClosedLoopField f g π ε b =
            (φ a - φ b) • flatClosedLoopField f g π ε a +
              φ b • (flatClosedLoopField f g π ε a - flatClosedLoopField f g π ε b) := by
          rw [sub_smul, smul_sub]; abel
        have htri := hsplit ▸ norm_add_le
          ((φ a - φ b) • flatClosedLoopField f g π ε a)
          (φ b • (flatClosedLoopField f g π ε a - flatClosedLoopField f g π ε b))
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (hφ_bounds b).1] at htri
        have h1 : |φ a - φ b| * ‖flatClosedLoopField f g π ε a‖ ≤ M₀ * dist a b :=
          (mul_le_mul hφ_dist (hM a ha) (norm_nonneg _) dist_nonneg).trans_eq (mul_comm _ _)
        have hvy : ‖flatClosedLoopField f g π ε a - flatClosedLoopField f g π ε b‖ ≤
            (Lv : ℝ) * dist a b := by
          simpa [dist_eq_norm] using hLv.dist_le_mul a ha b hb
        have h2 : φ b * ‖flatClosedLoopField f g π ε a - flatClosedLoopField f g π ε b‖ ≤
            (Lv : ℝ) * dist a b :=
          (mul_le_mul (hφ_bounds b).2 hvy (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        rw [hLcut_coe, add_mul]; linarith
      · exact hout a b ha hb
    · by_cases hb : b ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + p))) (R + 1)
      · simpa [norm_sub_rev, dist_comm] using hout b a hb ha
      · have ha0 := hφ_zero a (le_of_lt (not_le.mp fun hle ↦ ha (mem_closedBall_zero_iff.mpr hle)))
        have hb0 := hφ_zero b (le_of_lt (not_le.mp fun hle ↦ hb (mem_closedBall_zero_iff.mpr hle)))
        simp only [ha0, hb0, zero_smul, sub_self, norm_zero]
        positivity
  let w_field := fun w ↦ φ w • flatClosedLoopField f g π ε w
  have htan_w : ∀ w ∈ S_flat, w_field w ∈ tangentConeAt ℝ≥0 S_flat w := by
    intro w hw
    let c : ℝ≥0 := Real.toNNReal (φ w)
    have hc : c • flatClosedLoopField f g π ε w = w_field w := by
      rw [NNReal.smul_def, Real.coe_toNNReal _ (hφ_bounds w).1]
    exact hc ▸ smul_mem_tangentConeAt (htan w hw) c
  let γ : ℝ → EuclideanSpace ℝ (Fin (n + p)) := fun s ↦ TauCeti.flowOfLipschitz w_field hw_lip s y₀
  have hγ0 : γ 0 = y₀ := Flow.map_zero_apply _ y₀
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (w_field (γ s)) s :=
    TauCeti.hasDerivAt_flowOfLipschitz hw_lip y₀
  have hy_w : IsLocalForwardODESol w_field univ y₀ t y_sol :=
    ⟨ht, hy_sol.apply_zero, fun _ _ ↦ mem_univ _, fun s hs ↦ by
      have heq : w_field (y_sol s) = flatClosedLoopField f g π ε (y_sol s) := by
        dsimp [w_field]; rw [hφ_one (y_sol s) (hy_norm s hs), one_smul]
      rw [heq]; exact hy_sol.hasDerivWithinAt hs⟩
  have hγ_w : IsLocalForwardODESol w_field univ y₀ t γ :=
    ⟨ht, hγ0, fun _ _ ↦ mem_univ _, fun s _ ↦ (hγ_deriv s).hasDerivWithinAt⟩
  have heq_sol : EqOn y_sol γ (Icc 0 t) :=
    eqOn_Icc_of_locallyLipschitzOn hw_lip.locallyLipschitz.locallyLipschitzOn hy_w hγ_w
  have hy₀_mem : y₀ ∈ S_flat := by
    change prodEquiv n p ((prodEquiv n p).symm xz₀) ∈ compositeSafeSet h U zeq π
    rw [(prodEquiv n p).apply_symm_apply]; exact hxz₀
  have hγ_mem : ∀ s ∈ Icc 0 t, γ s ∈ S_flat :=
    nagumo_viability hS_closed hw_lip htan_w (hγ0.symm ▸ hy₀_mem) (fun s _ ↦ hγ_deriv s)
  have hyt_mem : y_sol t ∈ S_flat := heq_sol ⟨ht, le_rfl⟩ ▸ hγ_mem t ⟨ht, le_rfl⟩
  change prodEquiv n p ((prodEquiv n p).symm (xz t)) ∈ compositeSafeSet h U zeq π at hyt_mem
  rwa [(prodEquiv n p).apply_symm_apply] at hyt_mem

/-- **Interconnected Safety Corollary (`\label{th:SP}`, Section V)**:
Under the hypotheses of `exists_eps_bar_isForwardInvariant_compositeSafeSet`, there exists
`εbar > 0` such that for every `ε ∈ (0, εbar)`, `compositeSafeSet h U zeq π` is a compact
forward-invariant subset of `interconnectedSafeSet Sx` under the closed-loop interconnected
dynamics, and every trajectory starting in `compositeSafeSet h U zeq π` satisfies `x t ∈ Sx`
for all `t ≥ 0`. -/
theorem exists_eps_bar_isClosedLoopInterconnectedSafe
    (hlip : IsLipschitzInterconnected f g Lf Lg)
    (heq : IsFastEquilibriumMap g Sx Uset zeq)
    (hcbf : IsReducedOrderRobustCBF f zeq Sx Uset h π α Lπ Lα η)
    (hU : IsBoundaryLayerLyapunov g zeq Sx Uset U b₁ b₂ b₃ b₄)
    (hπ_loc : LocallyLipschitz π) :
    ∃ εbar > (0 : ℝ), IsCompact (compositeSafeSet h U zeq π) ∧
      compositeSafeSet h U zeq π ⊆ interconnectedSafeSet Sx ∧
      ∀ ε : ℝ, 0 < ε → ε < εbar →
        IsForwardInvariant (closedLoopInterconnectedField f g π ε) (compositeSafeSet h U zeq π) ∧
        ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (z₀ : EuclideanSpace ℝ (Fin p))
          (x : ℝ → EuclideanSpace ℝ (Fin n)) (z : ℝ → EuclideanSpace ℝ (Fin p)),
          (x₀, z₀) ∈ compositeSafeSet h U zeq π →
          IsClosedLoopInterconnectedSol f g π ε x₀ z₀ x z →
          ∀ t ≥ (0 : ℝ), (x t, z t) ∈ compositeSafeSet h U zeq π ∧ x t ∈ Sx := by
  obtain ⟨εbar, hεbar, hinv⟩ :=
    exists_eps_bar_isForwardInvariant_compositeSafeSet hlip heq hcbf hU hπ_loc
  have hcomp := isCompact_compositeSafeSet heq hcbf hU
  have hsub : compositeSafeSet h U zeq π ⊆ interconnectedSafeSet Sx :=
    compositeSafeSet_subset_interconnectedSafeSet hcbf.zeroSuperlevelSet_subset hU.nonneg
  refine ⟨εbar, hεbar, hcomp, hsub, fun ε hε0 hεlt ↦ ⟨hinv ε hε0 hεlt, ?_⟩⟩
  intro x₀ z₀ x z hxz₀ hsol t ht
  have hsol' : IsGlobalForwardODESol (closedLoopInterconnectedField f g π ε) univ (x₀, z₀)
      (fun s ↦ (x s, z s)) :=
    isGlobalForwardODESol_closedLoopInterconnectedField_iff.mpr hsol
  have hmem :=
    isForwardInvariant_iff.mp (hinv ε hε0 hεlt) (x₀, z₀) hxz₀ (fun s ↦ (x s, z s)) hsol' t ht
  exact ⟨hmem, mem_interconnectedSafeSet_iff.mp (hsub hmem)⟩

end FlattenedBarrier

end MainResult

end Papers.arxiv_2604_02132
