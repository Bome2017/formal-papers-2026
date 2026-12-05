module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, "On the computation of fold
   and cusp bifurcations in mass action networks via dual equations", arXiv:2609.07265,
   https://arxiv.org/abs/2609.07265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07265.BifurcationConditions

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Reparameterisation of Local Equilibria Bifurcations

Formalization of Section 3.3 (`\label{prop:reparam}`, *Local bifurcations of equilibria*) of
Murad Banaji, *"On the computation of fold and cusp bifurcations in mass action networks via dual
equations"* (`arXiv:2609.07265`), inside `namespace Papers.arxiv_2609_07265`.

## Main declarations
- `reparam_bifurcationFun_general`, `reparam_bifurcationFun`, `reparam_bifurcationFun_of_eqOn`:
  transversality invariance for general bifurcation functions
  $F(y, \beta) = \widehat{F}(y, \Theta(\beta))$ under a parameter submersion $\Theta$.
- `reparam_satisfiesB0`–`reparam_satisfiesB5`, `reparam_fold_cusp`: equivalence of Conditions
  B0–B5 and unfolded fold/cusp bifurcations under smooth parameter reparameterisation.

## Source correspondence
- `FoldCusp.tex` (`arXiv:2609.07265`), Section 3.3,
  Proposition `\label{prop:reparam}` (lines 279–295).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_07265

open Filter Set Topology
open scoped ContDiff

section SliceTransport

private lemma prod_eventuallyEq_slices {E₁ P₁ P₂ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace P₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f : E₁ × P₁ → E₂} {f_hat : E₁ × P₂ → E₂} {Θ : P₁ → P₂} {y₀ : E₁} {β₀ : P₁}
    (heq : ∀ᶠ p in 𝓝 (y₀, β₀), f p = f_hat (p.1, Θ p.2)) :
    (fun y ↦ f (y, β₀)) =ᶠ[𝓝 y₀] (fun y ↦ f_hat (y, Θ β₀)) ∧
      (∀ᶠ β in 𝓝 β₀, fderiv ℝ (fun y ↦ f (y, β)) y₀ = fderiv ℝ (fun y ↦ f_hat (y, Θ β)) y₀) ∧
      (fun β ↦ f (y₀, β)) =ᶠ[𝓝 β₀] (fun β ↦ f_hat (y₀, Θ β)) := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp heq
  refine ⟨by filter_upwards [hU] with y hy; exact hUV (Set.mk_mem_prod hy (mem_of_mem_nhds hV)),
    by filter_upwards [hV] with β hβ
       have hslice : (fun y ↦ f (y, β)) =ᶠ[𝓝 y₀] (fun y ↦ f_hat (y, Θ β)) := by
         filter_upwards [hU] with y hy; exact hUV (Set.mk_mem_prod hy hβ)
       exact hslice.fderiv_eq,
    by filter_upwards [hV] with β hβ; exact hUV (Set.mk_mem_prod (mem_of_mem_nhds hU) hβ)⟩

/-- General bifurcation-function transversality reparameterisation over arbitrary normed spaces. -/
theorem reparam_bifurcationFun_general {E₁ P₁ P₂ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup P₁] [NormedSpace ℝ P₁]
    [NormedAddCommGroup P₂] [NormedSpace ℝ P₂] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {F : E₁ × P₁ → E₂} {F_hat : E₁ × P₂ → E₂} {Θ : P₁ → P₂} {y₀ : E₁} {β₀ : P₁}
    (heq : ∀ᶠ p in 𝓝 (y₀, β₀), F p = F_hat (p.1, Θ p.2))
    (hF_hat : ContDiffAt ℝ 1 F_hat (y₀, Θ β₀)) (hΘ : ContDiffAt ℝ 1 Θ β₀)
    (hΘ_surj : Function.Surjective (fderiv ℝ Θ β₀)) :
    (Function.Injective (fderiv ℝ (fun y ↦ F (y, β₀)) y₀) ∧
        Function.Surjective (fderiv ℝ F (y₀, β₀))) ↔
      (Function.Injective (fderiv ℝ (fun y ↦ F_hat (y, Θ β₀)) y₀) ∧
        Function.Surjective (fderiv ℝ F_hat (y₀, Θ β₀))) := by
  have hstate : fderiv ℝ (fun y ↦ F (y, β₀)) y₀ = fderiv ℝ (fun y ↦ F_hat (y, Θ β₀)) y₀ :=
    (prod_eventuallyEq_slices heq).1.fderiv_eq
  let M : (E₁ × P₁) →L[ℝ] (E₁ × P₂) := (ContinuousLinearMap.id ℝ E₁).prodMap (fderiv ℝ Θ β₀)
  have hM_diff : HasFDerivAt (fun p : E₁ × P₁ ↦ (p.1, Θ p.2)) M (y₀, β₀) :=
    hasFDerivAt_fst.prodMk ((hΘ.differentiableAt one_ne_zero).hasFDerivAt.comp _ hasFDerivAt_snd)
  have heq' : F =ᶠ[𝓝 (y₀, β₀)] fun p ↦ F_hat (p.1, Θ p.2) := heq
  have hchain : fderiv ℝ F (y₀, β₀) = (fderiv ℝ F_hat (y₀, Θ β₀)).comp M := by
    rw [heq'.fderiv_eq]
    exact ((hF_hat.differentiableAt one_ne_zero).hasFDerivAt.comp (y₀, β₀) hM_diff).fderiv
  have hM_surj : Function.Surjective M := fun ⟨y, θ⟩ ↦
    let ⟨β, hβ⟩ := hΘ_surj θ; ⟨(y, β), hβ ▸ rfl⟩
  have hsurj_iff : Function.Surjective (fderiv ℝ F (y₀, β₀)) ↔
      Function.Surjective (fderiv ℝ F_hat (y₀, Θ β₀)) := by
    rw [hchain, ContinuousLinearMap.coe_comp]
    exact ⟨fun h c ↦ let ⟨a, ha⟩ := h c; ⟨M a, ha⟩, fun h ↦ h.comp hM_surj⟩
  rw [hstate, hsurj_iff]

end SliceTransport

section FiniteParamReparam

section ReparamHelpers

private lemma exists_ker_eq_range_and_rightInv {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (J : E₁ →L[ℝ] E₂) (hcodim : Module.finrank ℝ (E₂ ⧸ LinearMap.range J.toLinearMap) = 1) :
    (∃ ψ : E₂ →ₗ[ℝ] ℝ, LinearMap.ker ψ = LinearMap.range J.toLinearMap) ∧
      (∃ R : E₂ →ₗ[ℝ] E₁, ∀ y ∈ LinearMap.range J.toLinearMap, J (R y) = y) := by
  refine ⟨?_, ?_⟩
  · have hfin : Module.Finite ℝ (E₂ ⧸ LinearMap.range J.toLinearMap) :=
      Module.finite_of_finrank_pos (hcodim ▸ Nat.one_pos)
    let e : (E₂ ⧸ LinearMap.range J.toLinearMap) ≃ₗ[ℝ] ℝ :=
      LinearEquiv.ofFinrankEq _ _ (by simp [hcodim])
    refine ⟨e.toLinearMap.comp (Submodule.mkQ (LinearMap.range J.toLinearMap)), ?_⟩
    ext x; simp only [LinearMap.mem_ker, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, Submodule.mkQ_apply, LinearEquiv.map_eq_zero_iff,
      Submodule.Quotient.mk_eq_zero]
  · obtain ⟨S, hS⟩ := J.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
      J.toLinearMap.range_rangeRestrict
    obtain ⟨C, hC⟩ := (LinearMap.range J.toLinearMap).exists_isCompl
    refine ⟨S.comp (Submodule.projectionOnto _ C hC), fun y hy ↦ ?_⟩
    change J (S (Submodule.projectionOnto _ C hC y)) = y
    rw [Submodule.projectionOnto_apply_left hC ⟨y, hy⟩]
    exact congrArg Subtype.val (LinearMap.congr_fun hS ⟨y, hy⟩)

private lemma surjective_iff_exists_pair_linIndep {m : ℕ} (T : (Fin m → ℝ) →ₗ[ℝ] ℝ × ℝ) :
    (∃ i j : Fin m, ∀ K₁ K₂ : ℝ, (K₁, K₂) ≠ (0, 0) →
        K₁ • T (Pi.single i 1) + K₂ • T (Pi.single j 1) ≠ 0) ↔ Function.Surjective T := by
  constructor
  · rintro ⟨i, j, hij⟩
    have hi_ne : T (Pi.single i 1) ≠ 0 := by simpa using hij 1 0 (by simp)
    have hj_not : T (Pi.single j 1) ∉ Submodule.span ℝ {T (Pi.single i 1)} := fun hmem ↦ by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      apply hij c (-1) (by simp); rw [← hc]; simp [smul_smul]
    have hsp1 : Submodule.span ℝ {T (Pi.single i 1)} <
        Submodule.span ℝ ({T (Pi.single i 1), T (Pi.single j 1)} : Set (ℝ × ℝ)) :=
      lt_of_le_of_ne (Submodule.span_mono (by simp)) fun heq ↦
        hj_not (heq ▸ Submodule.subset_span (by simp))
    have hlt : 1 < Module.finrank ℝ
        (Submodule.span ℝ ({T (Pi.single i 1), T (Pi.single j 1)} : Set (ℝ × ℝ))) :=
      (finrank_span_singleton hi_ne : Module.finrank ℝ _ = 1) ▸
        Submodule.finrank_lt_finrank_of_lt hsp1
    have hle : Module.finrank ℝ
        (Submodule.span ℝ ({T (Pi.single i 1), T (Pi.single j 1)} : Set (ℝ × ℝ))) ≤ 2 :=
      (Submodule.finrank_le _).trans_eq (by simp)
    have htop := Submodule.eq_top_of_finrank_eq
      (show Module.finrank ℝ (Submodule.span ℝ ({T (Pi.single i 1), T (Pi.single j 1)} :
        Set (ℝ × ℝ))) = Module.finrank ℝ (ℝ × ℝ) by
        rw [show Module.finrank ℝ (ℝ × ℝ) = 2 from by simp]; omega)
    have hle_ran : Submodule.span ℝ ({T (Pi.single i 1), T (Pi.single j 1)} : Set (ℝ × ℝ)) ≤
        LinearMap.range T := by rw [Submodule.span_le]; rintro w (rfl | rfl) <;> exact ⟨_, rfl⟩
    rw [htop, top_le_iff] at hle_ran; exact LinearMap.range_eq_top.mp hle_ran
  · intro hsurj; classical
    have hspan_top : Submodule.span ℝ (Set.range fun i : Fin m ↦ T (Pi.single i 1)) = ⊤ := by
      rw [eq_top_iff, ← LinearMap.range_eq_top.mpr hsurj]; rintro _ ⟨v, rfl⟩
      have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : ℝ) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      exact Submodule.sum_mem _ fun i _ ↦ by
        rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨i, hi_ne⟩ : ∃ i : Fin m, T (Pi.single i 1) ≠ 0 := by
      by_contra h0; push Not at h0
      have hsub : Submodule.span ℝ (Set.range fun i : Fin m ↦ T (Pi.single i 1)) = ⊥ := by
        rw [Submodule.span_eq_bot]; rintro _ ⟨i, rfl⟩; exact h0 i
      have hm : ((1 : ℝ), (0 : ℝ)) ∈ (⊥ : Submodule ℝ (ℝ × ℝ)) := hsub ▸ hspan_top ▸ trivial
      simp at hm
    obtain ⟨j, hj_not⟩ : ∃ j : Fin m, T (Pi.single j 1) ∉ Submodule.span ℝ {T (Pi.single i 1)} := by
      by_contra h0; push Not at h0
      have hle : Submodule.span ℝ (Set.range fun r : Fin m ↦ T (Pi.single r 1)) ≤
          Submodule.span ℝ {T (Pi.single i 1)} := by
        rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact h0 j
      rw [hspan_top, top_le_iff] at hle
      have hfin := hle ▸ (finrank_span_singleton hi_ne : Module.finrank ℝ _ = 1)
      rw [finrank_top, show Module.finrank ℝ (ℝ × ℝ) = 2 from by simp] at hfin; omega
    refine ⟨i, j, fun K₁ K₂ hK h0 ↦ ?_⟩
    by_cases hK2 : K₂ = 0
    · subst hK2; simp only [zero_smul, add_zero, smul_eq_zero] at h0
      exact h0.elim (fun h1 ↦ hK (Prod.ext h1 rfl)) hi_ne
    · apply hj_not; rw [Submodule.mem_span_singleton]; refine ⟨-K₁ / K₂, ?_⟩
      have hsum : K₂ • T (Pi.single j 1) = (-K₁) • T (Pi.single i 1) := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h0
      rw [div_eq_mul_inv, mul_comm, mul_smul, ← hsum, ← mul_smul, inv_mul_cancel₀ hK2, one_smul]

private noncomputable def cuspTransversalityMap {E₁ E₂ : Type*} {m : ℕ}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (f : E₁ × (Fin m → ℝ) → E₂) (p₀ : E₁ × (Fin m → ℝ)) (q : E₁)
    (ψ : E₂ →ₗ[ℝ] ℝ) (R : E₂ →ₗ[ℝ] E₁) : (Fin m → ℝ) →ₗ[ℝ] ℝ × ℝ :=
  LinearMap.prod
    (ψ.comp (paramDeriv f p₀).toLinearMap)
    (ψ.comp ((fderiv ℝ (fun β ↦ stateJac f (p₀.1, β) q) p₀.2).toLinearMap -
      ({ toFun := fun x ↦ quadForm f p₀ q x
         map_add' := quadForm_add_right f p₀ q
         map_smul' := fun c x ↦ quadForm_smul_right f p₀ c q x } : E₁ →ₗ[ℝ] E₂).comp
        (R.comp (paramDeriv f p₀).toLinearMap)))

private lemma satisfiesB5_iff_surjective_prod {E₁ E₂ : Type*} {m : ℕ}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f : E₁ × (Fin m → ℝ) → E₂} {p₀ : E₁ × (Fin m → ℝ)}
    (hB0 : SatisfiesB0 f p₀) (hB2 : SatisfiesB2 f p₀)
    {q : E₁} (hq_ker : q ∈ LinearMap.ker (stateJac f p₀).toLinearMap) (hq_ne : q ≠ 0)
    {ψ : E₂ →ₗ[ℝ] ℝ} (hψ : LinearMap.ker ψ = LinearMap.range (stateJac f p₀).toLinearMap)
    {R : E₂ →ₗ[ℝ] E₁}
    (hR : ∀ y ∈ LinearMap.range (stateJac f p₀).toLinearMap, stateJac f p₀ (R y) = y) :
    SatisfiesB5 f p₀ ↔ Function.Surjective (cuspTransversalityMap f p₀ q ψ R) := by
  let T := cuspTransversalityMap f p₀ q ψ R
  have hB5By_iff : ∀ i j : Fin m, SatisfiesB5By f p₀ i j ↔ ∀ K₁ K₂ : ℝ, (K₁, K₂) ≠ (0, 0) →
      K₁ • T (Pi.single i 1) + K₂ • T (Pi.single j 1) ≠ 0 := by
    intro i j; rw [satisfiesB5By_iff_of_ne_zero hB0 hB2 hq_ker hq_ne i j]
    refine forall₃_congr fun K₁ K₂ _ ↦ ?_
    let v : Fin m → ℝ := K₁ • Pi.single i 1 + K₂ • Pi.single j 1
    have hTv : T v = K₁ • T (Pi.single i 1) + K₂ • T (Pi.single j 1) := by
      rw [map_add, map_smul, map_smul]
    have hL1 : (T v).1 = 0 ↔
        dirParamDeriv f p₀ i j K₁ K₂ ∈ LinearMap.range (stateJac f p₀).toLinearMap := by
      rw [← hψ, LinearMap.mem_ker]; simp [T, cuspTransversalityMap, dirParamDeriv_eq_paramDeriv, v]
    have hL2 : (T v).2 =
        ψ (dirParamStateJac f p₀ i j K₁ K₂ q - quadForm f p₀ q (R (paramDeriv f p₀ v))) := by
      simp [T, cuspTransversalityMap, dirParamStateJac_eq_fderiv, v]
    constructor
    · rintro (hnot | ⟨h, hh, hres⟩)
      · rw [← hTv]; intro h0; exact hnot (hL1.mp (congrArg Prod.fst h0))
      · rw [← hTv]; intro h0
        have hmem_p : paramDeriv f p₀ v ∈ LinearMap.range (stateJac f p₀).toLinearMap := by
          rw [← dirParamDeriv_eq_paramDeriv]; exact hL1.mp (congrArg Prod.fst h0)
        let h₀ : E₁ := R (paramDeriv f p₀ v)
        have hh₀ : stateJac f p₀ h₀ = dirParamDeriv f p₀ i j K₁ K₂ :=
          (hR _ hmem_p).trans (dirParamDeriv_eq_paramDeriv f p₀ i j K₁ K₂).symm
        have hdiff_mem : dirParamStateJac f p₀ i j K₁ K₂ q - quadForm f p₀ q h₀ ∈
            LinearMap.range (stateJac f p₀).toLinearMap := by
          rw [← hψ, LinearMap.mem_ker, ← hL2]; exact congrArg Prod.snd h0
        have hsub := sub_smul_quadForm_mem_range_iff hB0 hB2 hq_ker hq_ne (hh₀.trans hh.symm)
          (1 : ℝ) (dirParamStateJac f p₀ i j K₁ K₂ q)
        simp only [one_smul] at hsub; exact hres (hsub.mpr hdiff_mem)
    · intro hne; by_cases h1 : (T v).1 = 0
      · have hmem_p : paramDeriv f p₀ v ∈ LinearMap.range (stateJac f p₀).toLinearMap := by
          rw [← dirParamDeriv_eq_paramDeriv]; exact hL1.mp h1
        let h₀ : E₁ := R (paramDeriv f p₀ v)
        refine Or.inr ⟨h₀,
          (hR _ hmem_p).trans (dirParamDeriv_eq_paramDeriv f p₀ i j K₁ K₂).symm, ?_⟩
        rw [← hψ, LinearMap.mem_ker, ← hL2]; intro h2; exact hne (hTv ▸ Prod.ext h1 h2)
      · exact Or.inl (mt hL1.mpr h1)
  rw [satisfiesB5_iff]; simp only [hB5By_iff]; exact surjective_iff_exists_pair_linIndep T

end ReparamHelpers

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {m k : ℕ}

/-- Bifurcation-function transversality reparameterisation in terms of `stateJac`. -/
theorem reparam_bifurcationFun {F : E₁ × (Fin m → ℝ) → E₂} {F_hat : E₁ × (Fin k → ℝ) → E₂}
    {Θ : (Fin m → ℝ) → (Fin k → ℝ)} {y₀ : E₁} {β₀ : Fin m → ℝ}
    (heq : ∀ᶠ p in 𝓝 (y₀, β₀), F p = F_hat (p.1, Θ p.2))
    (hF_hat : ContDiffAt ℝ 1 F_hat (y₀, Θ β₀)) (hΘ : ContDiffAt ℝ 1 Θ β₀)
    (hΘ_surj : Function.Surjective (fderiv ℝ Θ β₀)) :
    (Function.Injective (stateJac F (y₀, β₀)) ∧ Function.Surjective (fderiv ℝ F (y₀, β₀))) ↔
      (Function.Injective (stateJac F_hat (y₀, Θ β₀)) ∧
        Function.Surjective (fderiv ℝ F_hat (y₀, Θ β₀))) := by
  simpa only [stateJac_def] using reparam_bifurcationFun_general heq hF_hat hΘ hΘ_surj

/-- Open-neighborhood variant of `reparam_bifurcationFun` on $U \times V$. -/
theorem reparam_bifurcationFun_of_eqOn {F : E₁ × (Fin m → ℝ) → E₂}
    {F_hat : E₁ × (Fin k → ℝ) → E₂} {Θ : (Fin m → ℝ) → (Fin k → ℝ)}
    {U : Set E₁} {V : Set (Fin m → ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    {y₀ : E₁} {β₀ : Fin m → ℝ} (hy₀ : y₀ ∈ U) (hβ₀ : β₀ ∈ V)
    (heq : ∀ y ∈ U, ∀ β ∈ V, F (y, β) = F_hat (y, Θ β))
    (hF_hat : ContDiffAt ℝ 1 F_hat (y₀, Θ β₀)) (hΘ : ContDiffAt ℝ 1 Θ β₀)
    (hΘ_surj : Function.Surjective (fderiv ℝ Θ β₀)) :
    (Function.Injective (stateJac F (y₀, β₀)) ∧ Function.Surjective (fderiv ℝ F (y₀, β₀))) ↔
      (Function.Injective (stateJac F_hat (y₀, Θ β₀)) ∧
        Function.Surjective (fderiv ℝ F_hat (y₀, Θ β₀))) :=
  reparam_bifurcationFun (by
    filter_upwards [(hU.prod hV).mem_nhds ⟨hy₀, hβ₀⟩] with p hp; exact heq p.1 hp.1 p.2 hp.2)
    hF_hat hΘ hΘ_surj

section ReparamMaps

variable {f : E₁ × (Fin m → ℝ) → E₂} {f_hat : E₁ × (Fin k → ℝ) → E₂}
  {Θ : (Fin m → ℝ) → (Fin k → ℝ)} {y₀ : E₁} {β₀ : Fin m → ℝ}

/-- Under $f(y, \beta) = \hat{f}(y, \Theta(\beta))$ near $(y_0, \beta_0)$, `stateJac` agrees. -/
theorem reparam_stateJac (heq : ∀ᶠ p in 𝓝 (y₀, β₀), f p = f_hat (p.1, Θ p.2)) :
    stateJac f (y₀, β₀) = stateJac f_hat (y₀, Θ β₀) := by
  rw [stateJac_def, stateJac_def]; exact (prod_eventuallyEq_slices heq).1.fderiv_eq
/-- Under $f(y, \beta) = \hat{f}(y, \Theta(\beta))$ near $(y_0, \beta_0)$, `quadForm` agrees. -/
theorem reparam_quadForm (heq : ∀ᶠ p in 𝓝 (y₀, β₀), f p = f_hat (p.1, Θ p.2)) (u v : E₁) :
    quadForm f (y₀, β₀) u v = quadForm f_hat (y₀, Θ β₀) u v := by
  rw [quadForm_def, quadForm_def]
  exact congrArg (fun M ↦ M ![u, v])
    ((prod_eventuallyEq_slices heq).1.iteratedFDeriv ℝ 2).eq_of_nhds
/-- Under $f(y, \beta) = \hat{f}(y, \Theta(\beta))$ near $(y_0, \beta_0)$, `cubicForm` agrees. -/
theorem reparam_cubicForm (heq : ∀ᶠ p in 𝓝 (y₀, β₀), f p = f_hat (p.1, Θ p.2)) (u₁ u₂ u₃ : E₁) :
    cubicForm f (y₀, β₀) u₁ u₂ u₃ = cubicForm f_hat (y₀, Θ β₀) u₁ u₂ u₃ := by
  rw [cubicForm_def, cubicForm_def]
  exact congrArg (fun M ↦ M ![u₁, u₂, u₃])
    ((prod_eventuallyEq_slices heq).1.iteratedFDeriv ℝ 3).eq_of_nhds
/-- Reparameterisation equivalence for Condition B0. -/
theorem reparam_satisfiesB0 (heq : ∀ᶠ p in 𝓝 (y₀, β₀), f p = f_hat (p.1, Θ p.2)) :
    SatisfiesB0 f (y₀, β₀) ↔ SatisfiesB0 f_hat (y₀, Θ β₀) := by
  simp only [satisfiesB0_iff]; rw [reparam_stateJac heq]
/-- Reparameterisation equivalence for Condition B2. -/
theorem reparam_satisfiesB2 (heq : ∀ᶠ p in 𝓝 (y₀, β₀), f p = f_hat (p.1, Θ p.2)) :
    SatisfiesB2 f (y₀, β₀) ↔ SatisfiesB2 f_hat (y₀, Θ β₀) := by
  simp only [satisfiesB2_iff, reparam_stateJac heq, reparam_quadForm heq]

private lemma reparam_paramDeriv (heq : ∀ᶠ p in 𝓝 (y₀, β₀), f p = f_hat (p.1, Θ p.2))
    (hf_hat : ContDiffAt ℝ 1 f_hat (y₀, Θ β₀)) (hΘ : ContDiffAt ℝ 1 Θ β₀) :
    paramDeriv f (y₀, β₀) = (paramDeriv f_hat (y₀, Θ β₀)).comp (fderiv ℝ Θ β₀) := by
  have hf_hat_θ := (hf_hat.comp (Θ β₀) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt
    one_ne_zero
  rw [paramDeriv_def, paramDeriv_def, (prod_eventuallyEq_slices heq).2.2.fderiv_eq]
  exact (hf_hat_θ.hasFDerivAt.comp β₀ (hΘ.differentiableAt one_ne_zero).hasFDerivAt).fderiv

/-- Reparameterisation equivalence for Condition B3. -/
theorem reparam_satisfiesB3 (heq : ∀ᶠ p in 𝓝 (y₀, β₀), f p = f_hat (p.1, Θ p.2))
    (hf_hat : ContDiffAt ℝ 1 f_hat (y₀, Θ β₀)) (hΘ : ContDiffAt ℝ 1 Θ β₀)
    (hΘ_surj : Function.Surjective (fderiv ℝ Θ β₀)) :
    SatisfiesB3 f (y₀, β₀) ↔ SatisfiesB3 f_hat (y₀, Θ β₀) := by
  rw [satisfiesB3_iff_range_not_le, satisfiesB3_iff_range_not_le, reparam_stateJac heq]
  have hparam := reparam_paramDeriv heq hf_hat hΘ
  have hrange : LinearMap.range (paramDeriv f (y₀, β₀)).toLinearMap =
      LinearMap.range (paramDeriv f_hat (y₀, Θ β₀)).toLinearMap := by
    ext y; refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · subst hv; exact ⟨fderiv ℝ Θ β₀ v, by simp [hparam]⟩
    · subst hw; obtain ⟨v, hv⟩ := hΘ_surj w; exact ⟨v, by simp [hparam, hv]⟩
  rw [hrange]
/-- Reparameterisation equivalence for Condition B4. -/
theorem reparam_satisfiesB4 (heq : ∀ᶠ p in 𝓝 (y₀, β₀), f p = f_hat (p.1, Θ p.2)) :
    SatisfiesB4 f (y₀, β₀) ↔ SatisfiesB4 f_hat (y₀, Θ β₀) := by
  simp only [satisfiesB4_iff, reparam_stateJac heq, reparam_quadForm heq, reparam_cubicForm heq]

/-- Reparameterisation equivalence for Condition B5 in general spaces with $\dim(E_2 /
\mathrm{im}\,J) = 1$, assuming B0 and B2. -/
theorem reparam_satisfiesB5_of_codim_one (heq : ∀ᶠ p in 𝓝 (y₀, β₀), f p = f_hat (p.1, Θ p.2))
    (hf_hat : ContDiffAt ℝ 2 f_hat (y₀, Θ β₀)) (hΘ : ContDiffAt ℝ 1 Θ β₀)
    (hΘ_surj : Function.Surjective (fderiv ℝ Θ β₀)) (hB0 : SatisfiesB0 f (y₀, β₀))
    (hcodim : Module.finrank ℝ (E₂ ⧸ LinearMap.range (stateJac f (y₀, β₀)).toLinearMap) = 1)
    (hB2 : SatisfiesB2 f (y₀, β₀)) :
    SatisfiesB5 f (y₀, β₀) ↔ SatisfiesB5 f_hat (y₀, Θ β₀) := by
  have hB0_hat := (reparam_satisfiesB0 heq).mp hB0
  have hB2_hat := (reparam_satisfiesB2 heq).mp hB2
  obtain ⟨q, hq_ker, hq_ne⟩ := hB0.exists_ne_zero_mem_ker
  have hJ := reparam_stateJac heq
  obtain ⟨⟨ψ, hψ⟩, ⟨R, hR⟩⟩ := exists_ker_eq_range_and_rightInv (stateJac f (y₀, β₀)) hcodim
  rw [satisfiesB5_iff_surjective_prod hB0 hB2 hq_ker hq_ne hψ hR,
    satisfiesB5_iff_surjective_prod hB0_hat hB2_hat (hJ ▸ hq_ker) hq_ne (hJ ▸ hψ)
      (fun y hy ↦ by rw [← hJ]; exact hR y (hJ ▸ hy))]
  have hparam := reparam_paramDeriv heq (hf_hat.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) hΘ
  have hjac_θ : DifferentiableAt ℝ (fun θ ↦ stateJac f_hat (y₀, θ) q) (Θ β₀) := by
    let g : (Fin k → ℝ) → E₁ → E₂ := fun θ y ↦ f_hat (y, θ)
    have hg : ContDiffAt ℝ 2 (Function.uncurry g) (Θ β₀, y₀) :=
      hf_hat.comp (Θ β₀, y₀) (contDiffAt_snd.prodMk contDiffAt_fst)
    have hfg : (fun θ ↦ stateJac f_hat (y₀, θ) q) = fun θ ↦ fderiv ℝ (g θ) y₀ q := by
      ext θ; rw [stateJac_apply]
    rw [hfg]
    exact ((hg.fderiv contDiffAt_const (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).clm_apply
      contDiffAt_const).differentiableAt one_ne_zero
  have hev_jac : (fun β ↦ stateJac f (y₀, β) q) =ᶠ[𝓝 β₀] fun β ↦ stateJac f_hat (y₀, Θ β) q :=
    (prod_eventuallyEq_slices heq).2.1.mono fun β hβ ↦ by
      dsimp only; rw [stateJac_apply, stateJac_apply, hβ]
  have hDq : fderiv ℝ (fun β ↦ stateJac f (y₀, β) q) β₀ =
      (fderiv ℝ (fun θ ↦ stateJac f_hat (y₀, θ) q) (Θ β₀)).comp (fderiv ℝ Θ β₀) := by
    rw [hev_jac.fderiv_eq]
    exact (hjac_θ.hasFDerivAt.comp β₀ (hΘ.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have hcomp : cuspTransversalityMap f (y₀, β₀) q ψ R =
      (cuspTransversalityMap f_hat (y₀, Θ β₀) q ψ R).comp (fderiv ℝ Θ β₀).toLinearMap := by
    ext v <;> simp [cuspTransversalityMap, hparam, hDq, reparam_quadForm heq q]
  rw [hcomp, LinearMap.coe_comp]
  exact ⟨fun h c ↦ let ⟨v, hv⟩ := h c; ⟨fderiv ℝ Θ β₀ v, hv⟩, fun h ↦ h.comp hΘ_surj⟩

end ReparamMaps

end FiniteParamReparam

section EndomorphismReparam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m k : ℕ}
  {f : E × (Fin m → ℝ) → E} {f_hat : E × (Fin k → ℝ) → E}
  {Θ : (Fin m → ℝ) → (Fin k → ℝ)} {y₀ : E} {β₀ : Fin m → ℝ}

/-- Reparameterisation equivalence for Condition B1. -/
theorem reparam_satisfiesB1 (heq : ∀ᶠ p in 𝓝 (y₀, β₀), f p = f_hat (p.1, Θ p.2)) :
    SatisfiesB1 f (y₀, β₀) ↔ SatisfiesB1 f_hat (y₀, Θ β₀) := by
  simp only [satisfiesB1_iff, reparam_stateJac heq]
/-- Reparameterisation equivalence for Condition B5 on $E$, assuming B0 and B2. -/
theorem reparam_satisfiesB5 (heq : ∀ᶠ p in 𝓝 (y₀, β₀), f p = f_hat (p.1, Θ p.2))
    (hf_hat : ContDiffAt ℝ 2 f_hat (y₀, Θ β₀)) (hΘ : ContDiffAt ℝ 1 Θ β₀)
    (hΘ_surj : Function.Surjective (fderiv ℝ Θ β₀)) (hB0 : SatisfiesB0 f (y₀, β₀))
    (hB2 : SatisfiesB2 f (y₀, β₀)) : SatisfiesB5 f (y₀, β₀) ↔ SatisfiesB5 f_hat (y₀, Θ β₀) :=
  reparam_satisfiesB5_of_codim_one heq hf_hat hΘ hΘ_surj hB0 hB0.finrank_quotient_range hB2
/-- Reparameterisation equivalence for nondegenerate fold bifurcations. -/
theorem reparam_hasNondegenerateFoldAt (heq : ∀ᶠ p in 𝓝 (y₀, β₀), f p = f_hat (p.1, Θ p.2)) :
    HasNondegenerateFoldAt f (y₀, β₀) ↔ HasNondegenerateFoldAt f_hat (y₀, Θ β₀) := by
  simp only [hasNondegenerateFoldAt_iff, heq.self_of_nhds, reparam_satisfiesB1 heq,
    reparam_satisfiesB2 heq]
/-- Reparameterisation equivalence for unfolded fold bifurcations. -/
theorem reparam_hasUnfoldedFoldAt (heq : ∀ᶠ p in 𝓝 (y₀, β₀), f p = f_hat (p.1, Θ p.2))
    (hf_hat : ContDiffAt ℝ 1 f_hat (y₀, Θ β₀)) (hΘ : ContDiffAt ℝ 1 Θ β₀)
    (hΘ_surj : Function.Surjective (fderiv ℝ Θ β₀)) :
    HasUnfoldedFoldAt f (y₀, β₀) ↔ HasUnfoldedFoldAt f_hat (y₀, Θ β₀) := by
  rw [hasUnfoldedFoldAt_iff, hasUnfoldedFoldAt_iff, reparam_hasNondegenerateFoldAt heq,
    reparam_satisfiesB3 heq hf_hat hΘ hΘ_surj]
/-- Reparameterisation equivalence for potential cusp points. -/
theorem reparam_isPotentialCuspPointAt (heq : ∀ᶠ p in 𝓝 (y₀, β₀), f p = f_hat (p.1, Θ p.2)) :
    IsPotentialCuspPointAt f (y₀, β₀) ↔ IsPotentialCuspPointAt f_hat (y₀, Θ β₀) := by
  simp only [isPotentialCuspPointAt_iff, heq.self_of_nhds, reparam_satisfiesB1 heq,
    reparam_satisfiesB2 heq]
/-- Reparameterisation equivalence for nondegenerate cusp bifurcations. -/
theorem reparam_hasNondegenerateCuspAt (heq : ∀ᶠ p in 𝓝 (y₀, β₀), f p = f_hat (p.1, Θ p.2)) :
    HasNondegenerateCuspAt f (y₀, β₀) ↔ HasNondegenerateCuspAt f_hat (y₀, Θ β₀) := by
  rw [hasNondegenerateCuspAt_iff, hasNondegenerateCuspAt_iff,
    reparam_isPotentialCuspPointAt heq, reparam_satisfiesB4 heq]
/-- Reparameterisation equivalence for unfolded cusp bifurcations. -/
theorem reparam_hasUnfoldedCuspAt (heq : ∀ᶠ p in 𝓝 (y₀, β₀), f p = f_hat (p.1, Θ p.2))
    (hf_hat : ContDiffAt ℝ 2 f_hat (y₀, Θ β₀)) (hΘ : ContDiffAt ℝ 1 Θ β₀)
    (hΘ_surj : Function.Surjective (fderiv ℝ Θ β₀)) :
    HasUnfoldedCuspAt f (y₀, β₀) ↔ HasUnfoldedCuspAt f_hat (y₀, Θ β₀) := by
  rw [hasUnfoldedCuspAt_iff, hasUnfoldedCuspAt_iff]
  refine ⟨fun ⟨hc, hB5⟩ ↦ ?_, fun ⟨hc_hat, hB5_hat⟩ ↦ ?_⟩
  · have hc' := (reparam_hasNondegenerateCuspAt heq).mp hc
    have hpc := isPotentialCuspPointAt_iff.mp (hasNondegenerateCuspAt_iff.mp hc).1
    exact ⟨hc', (reparam_satisfiesB5 heq hf_hat hΘ hΘ_surj hpc.2.1.satisfiesB0 hpc.2.2).mp hB5⟩
  · have hc := (reparam_hasNondegenerateCuspAt heq).mpr hc_hat
    have hpc := isPotentialCuspPointAt_iff.mp (hasNondegenerateCuspAt_iff.mp hc).1
    exact ⟨hc, (reparam_satisfiesB5 heq hf_hat hΘ hΘ_surj hpc.2.1.satisfiesB0 hpc.2.2).mpr hB5_hat⟩

/-- **Reparameterisation theorem for fold and cusp bifurcations**: if
$f(y, \beta) = \hat{f}(y, \Theta(\beta))$ near $(y_0, \beta_0)$ with $\hat{f}$ of class $C^2$,
$\Theta$ of class $C^1$, and $D\Theta(\beta_0)$ surjective, then at $\theta_0 = \Theta(\beta_0)$
all conditions B0–B4, condition B5 (under B0 and B2), and unfolded fold and cusp bifurcations
are equivalent for $f$ at $(y_0, \beta_0)$ and $\hat{f}$ at $(y_0, \theta_0)$. -/
theorem reparam_fold_cusp (heq : ∀ᶠ p in 𝓝 (y₀, β₀), f p = f_hat (p.1, Θ p.2))
    (hf_hat : ContDiffAt ℝ 2 f_hat (y₀, Θ β₀)) (hΘ : ContDiffAt ℝ 1 Θ β₀)
    (hΘ_surj : Function.Surjective (fderiv ℝ Θ β₀)) :
    (SatisfiesB0 f (y₀, β₀) ↔ SatisfiesB0 f_hat (y₀, Θ β₀)) ∧
    (SatisfiesB1 f (y₀, β₀) ↔ SatisfiesB1 f_hat (y₀, Θ β₀)) ∧
    (SatisfiesB2 f (y₀, β₀) ↔ SatisfiesB2 f_hat (y₀, Θ β₀)) ∧
    (SatisfiesB3 f (y₀, β₀) ↔ SatisfiesB3 f_hat (y₀, Θ β₀)) ∧
    (SatisfiesB4 f (y₀, β₀) ↔ SatisfiesB4 f_hat (y₀, Θ β₀)) ∧
    (SatisfiesB0 f (y₀, β₀) → SatisfiesB2 f (y₀, β₀) →
      (SatisfiesB5 f (y₀, β₀) ↔ SatisfiesB5 f_hat (y₀, Θ β₀))) ∧
    (HasUnfoldedFoldAt f (y₀, β₀) ↔ HasUnfoldedFoldAt f_hat (y₀, Θ β₀)) ∧
    (HasUnfoldedCuspAt f (y₀, β₀) ↔ HasUnfoldedCuspAt f_hat (y₀, Θ β₀)) :=
  ⟨reparam_satisfiesB0 heq, reparam_satisfiesB1 heq, reparam_satisfiesB2 heq,
    reparam_satisfiesB3 heq (hf_hat.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) hΘ hΘ_surj,
    reparam_satisfiesB4 heq, fun hB0 hB2 ↦ reparam_satisfiesB5 heq hf_hat hΘ hΘ_surj hB0 hB2,
    reparam_hasUnfoldedFoldAt heq (hf_hat.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) hΘ hΘ_surj,
    reparam_hasUnfoldedCuspAt heq hf_hat hΘ hΘ_surj⟩

end EndomorphismReparam

end Papers.arxiv_2609_07265
