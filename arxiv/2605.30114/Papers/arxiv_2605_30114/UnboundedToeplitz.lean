/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Ransford, "On the coefficient
   formula for de Branges-Rovnyak norms", arXiv:2605.30114 (v3),
   https://arxiv.org/abs/2605.30114v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30114.LimitFormula
public import Mathlib.LinearAlgebra.LinearPMap

/-!
# Unbounded Coanalytic Toeplitz Operator (`arXiv:2605.30114v3`, Corollary `\label{C:Tapprox}`)

Formalizes Corollary `\label{C:Tapprox}` (`\eqref{E:Tphibar}`, `arXiv_R2.tex:1327-1354`) of
Thomas Ransford, *"On the coefficient formula for de Branges--Rovnyak norms"*,
`arXiv:2605.30114v3`:

* `coanalyticToeplitzDomain`: domain
  $\mathcal{D}(T_{\overline{\phi}}) := \{f \in H^2 : \liminf_{\varepsilon \to 0^+}
  \|T_{\overline{\phi}_\varepsilon} f\|_{H^2} < \infty\}$.
* `coanalyticToeplitzDomain_eq_range`: identification
  $\mathcal{D}(T_{\overline{\phi}}) = \mathcal{H}(b)$.
* `coanalyticToeplitzOp`: the unbounded linear operator
  $T_{\overline{\phi}} : \mathcal{D}(T_{\overline{\phi}}) \to H^2$ (`LinearPMap`) defined by
  $T_{\overline{\phi}} f := \lim_{\varepsilon \to 0^+} T_{\overline{\phi}_\varepsilon} f$.
* `corollary_tapprox`: well-definedness (norm convergence in `TauCeti.HardySpace`), domain
  characterization $\mathcal{D}(T_{\overline{\phi}}) = \mathcal{H}(b)$, and norm identity
  $\|f\|_{\mathcal{H}(b)}^2 = \|f\|_{H^2}^2 + \|T_{\overline{\phi}} f\|_{H^2}^2$
  (`\eqref{E:Tphibar}`).

## Main declarations

* `Papers.arxiv_2605_30114.coanalyticToeplitzDomain`
* `Papers.arxiv_2605_30114.coanalyticToeplitzDomain_eq_range`
* `Papers.arxiv_2605_30114.coanalyticToeplitzOp`
* `Papers.arxiv_2605_30114.corollary_tapprox`

## Source correspondence

* `arXiv_R2.tex`:
  - `\label{C:Tapprox}`, `\eqref{E:Tphibar}` (`arXiv_R2.tex:1327-1354`):
    `coanalyticToeplitzDomain`, `coanalyticToeplitzDomain_eq_range`, `coanalyticToeplitzOp`,
    `corollary_tapprox`.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_30114

open Complex ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace NNReal

open TauCeti DeBrangesRovnyak

/-- Domain of the unbounded coanalytic Toeplitz operator $T_{\overline{\phi}}$ on $H^2$
defined via outer truncations $a_\varepsilon$ (`arXiv:2605.30114v3`, Corollary `\label{C:Tapprox}`):
$\mathcal{D}(T_{\overline{\phi}}) := \{f \in H^2 : \liminf_{\varepsilon \to 0^+}
\|T_{\overline{\phi}_\varepsilon} f\|_{H^2} < \infty\}$. -/
def coanalyticToeplitzDomain
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (aε : ℝ → Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) : Set HardySpace :=
  {f : HardySpace |
    Filter.liminf
      (fun ε : ℝ ↦ ‖((analyticToeplitz (b * Ring.inverse (aε ε)))†) f‖ₑ)
      (𝓝[>] (0 : ℝ)) < ⊤}

/-- Unfolding lemma for `coanalyticToeplitzDomain`. -/
theorem coanalyticToeplitzDomain_def
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (aε : ℝ → Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) :
    coanalyticToeplitzDomain b aε =
      {f : HardySpace |
        Filter.liminf
          (fun ε : ℝ ↦ ‖((analyticToeplitz (b * Ring.inverse (aε ε)))†) f‖ₑ)
          (𝓝[>] (0 : ℝ)) < ⊤} := by rfl

/-- Membership characterization of `coanalyticToeplitzDomain`. -/
@[simp] theorem mem_coanalyticToeplitzDomain_iff
    (b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (aε : ℝ → Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (f : HardySpace) :
    f ∈ coanalyticToeplitzDomain b aε ↔
      Filter.liminf
        (fun ε : ℝ ↦ ‖((analyticToeplitz (b * Ring.inverse (aε ε)))†) f‖ₑ)
        (𝓝[>] (0 : ℝ)) < ⊤ := by exact Iff.rfl

/-- Domain identification $\mathcal{D}(T_{\overline{\phi}}) = \mathcal{H}(b)$
(`arXiv:2605.30114v3`, Corollary `\label{C:Tapprox}`). -/
theorem coanalyticToeplitzDomain_eq_range
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b)
    (aε : ℝ → Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (haε : ∀ ε : ℝ, 0 < ε → IsOuterTruncation a ε (aε ε)) :
    coanalyticToeplitzDomain b aε =
      ((DeBrangesRovnyakSpace.toHardy b).range : Set HardySpace) := by
  ext f
  constructor
  · intro hf_dom
    by_contra hf_not
    have hnorm := tendsto_norm_adjoint_analyticToeplitz_outerTruncation_not_mem_hB
      hab aε haε hf_not
    have henorm : Tendsto
        (fun ε : ℝ ↦ ‖((analyticToeplitz (b * Ring.inverse (aε ε)))†) f‖ₑ)
        (𝓝[>] (0 : ℝ)) (𝓝 ⊤) := by
      rw [ENNReal.tendsto_nhds_top_iff_nnreal]
      intro M
      filter_upwards [hnorm.eventually_gt_atTop (M : ℝ)] with ε hε
      rw [eNorm_eq_nnNorm]
      exact ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hε)
    rw [mem_coanalyticToeplitzDomain_iff, henorm.liminf_eq] at hf_dom
    exact lt_irrefl ⊤ hf_dom
  · rintro ⟨F, hF⟩
    simp only [ContinuousLinearMap.coe_coe] at hF
    subst hF
    obtain ⟨g, hg⟩ := (sarason_tb_ta_iff hab (DeBrangesRovnyakSpace.toHardy b F)).mp ⟨F, rfl⟩
    have hlim := tendsto_adjoint_analyticToeplitz_outerTruncation hab aε haε F hg
    have henorm : Tendsto
        (fun ε : ℝ ↦ ‖((analyticToeplitz (b * Ring.inverse (aε ε)))†)
          (DeBrangesRovnyakSpace.toHardy b F)‖ₑ)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖g‖ₑ) :=
      (continuous_eNorm.tendsto g).comp hlim
    rw [mem_coanalyticToeplitzDomain_iff, henorm.liminf_eq]
    exact eNorm_lt_top

private lemma tendsto_coanalyticToeplitz_limUnder
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b)
    (aε : ℝ → Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (haε : ∀ ε : ℝ, 0 < ε → IsOuterTruncation a ε (aε ε))
    {f : HardySpace} (hf : f ∈ coanalyticToeplitzDomain b aε) :
    Tendsto (fun ε : ℝ ↦ ((analyticToeplitz (b * Ring.inverse (aε ε)))†) f)
      (𝓝[>] (0 : ℝ))
      (𝓝 (limUnder (𝓝[>] (0 : ℝ))
        (fun ε : ℝ ↦ ((analyticToeplitz (b * Ring.inverse (aε ε)))†) f))) := by
  rw [coanalyticToeplitzDomain_eq_range hab aε haε] at hf
  obtain ⟨F, hF⟩ := hf
  simp only [ContinuousLinearMap.coe_coe] at hF
  subst hF
  obtain ⟨g, hg⟩ := (sarason_tb_ta_iff hab (DeBrangesRovnyakSpace.toHardy b F)).mp ⟨F, rfl⟩
  have hlim := tendsto_adjoint_analyticToeplitz_outerTruncation hab aε haε F hg
  rwa [hlim.limUnder_eq]

/-- The unbounded coanalytic Toeplitz operator
$T_{\overline{\phi}} : \mathcal{D}(T_{\overline{\phi}}) \to H^2$ (`arXiv:2605.30114v3`, Corollary
`\label{C:Tapprox}`), with domain `coanalyticToeplitzDomain b aε` and action
$T_{\overline{\phi}} f = \lim_{\varepsilon \to 0^+} T_{\overline{\phi}_\varepsilon} f$. -/
def coanalyticToeplitzOp
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b)
    (aε : ℝ → Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (haε : ∀ ε : ℝ, 0 < ε → IsOuterTruncation a ε (aε ε)) :
    HardySpace →ₗ.[ℂ] HardySpace where
  domain :=
    { carrier := coanalyticToeplitzDomain b aε
      add_mem' := by
        intro x y hx hy
        rw [coanalyticToeplitzDomain_eq_range hab aε haε] at hx hy ⊢
        exact Submodule.add_mem _ hx hy
      zero_mem' := by
        rw [coanalyticToeplitzDomain_eq_range hab aε haε]
        exact Submodule.zero_mem _
      smul_mem' := by
        intro c x hx
        rw [coanalyticToeplitzDomain_eq_range hab aε haε] at hx ⊢
        exact Submodule.smul_mem _ c hx }
  toFun :=
    { toFun := fun x ↦
        limUnder (𝓝[>] (0 : ℝ))
          (fun ε : ℝ ↦ ((analyticToeplitz (b * Ring.inverse (aε ε)))†) (x : HardySpace))
      map_add' := fun x y ↦ by
        have hx := tendsto_coanalyticToeplitz_limUnder hab aε haε x.2
        have hy := tendsto_coanalyticToeplitz_limUnder hab aε haε y.2
        have hadd : Tendsto
            (fun ε : ℝ ↦ ((analyticToeplitz (b * Ring.inverse (aε ε)))†)
              ((x : HardySpace) + (y : HardySpace)))
            (𝓝[>] (0 : ℝ))
            (𝓝 (limUnder (𝓝[>] (0 : ℝ))
                (fun ε : ℝ ↦ ((analyticToeplitz (b * Ring.inverse (aε ε)))†) (x : HardySpace)) +
              limUnder (𝓝[>] (0 : ℝ))
                (fun ε : ℝ ↦ ((analyticToeplitz (b * Ring.inverse (aε ε)))†) (y : HardySpace)))) :=
          (hx.add hy).congr fun ε ↦ (map_add _ _ _).symm
        exact hadd.limUnder_eq
      map_smul' := fun c x ↦ by
        have hx := tendsto_coanalyticToeplitz_limUnder hab aε haε x.2
        have hsmul : Tendsto
            (fun ε : ℝ ↦ ((analyticToeplitz (b * Ring.inverse (aε ε)))†)
              (↑(c • x) : HardySpace))
            (𝓝[>] (0 : ℝ))
            (𝓝 (c • limUnder (𝓝[>] (0 : ℝ))
              (fun ε : ℝ ↦ ((analyticToeplitz (b * Ring.inverse (aε ε)))†) (x : HardySpace)))) :=
          (hx.const_smul c).congr fun ε ↦ by rw [SetLike.val_smul, map_smul]
        simpa only [RingHom.id_apply] using hsmul.limUnder_eq }

/-- The underlying set of `(coanalyticToeplitzOp hab aε haε).domain` is
`coanalyticToeplitzDomain b aε`. -/
@[simp] theorem coanalyticToeplitzOp_domain_carrier
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b)
    (aε : ℝ → Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (haε : ∀ ε : ℝ, 0 < ε → IsOuterTruncation a ε (aε ε)) :
    ((coanalyticToeplitzOp hab aε haε).domain : Set HardySpace) =
      coanalyticToeplitzDomain b aε := by rfl

/-- Evaluation formula for `coanalyticToeplitzOp`. -/
theorem coanalyticToeplitzOp_apply
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b)
    (aε : ℝ → Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (haε : ∀ ε : ℝ, 0 < ε → IsOuterTruncation a ε (aε ε))
    (x : (coanalyticToeplitzOp hab aε haε).domain) :
    coanalyticToeplitzOp hab aε haε x =
      limUnder (𝓝[>] (0 : ℝ))
        (fun ε : ℝ ↦ ((analyticToeplitz (b * Ring.inverse (aε ε)))†) (x : HardySpace)) := by rfl

/-- **Unbounded coanalytic Toeplitz operator interpretation of the limit formula**
(`arXiv:2605.30114v3`, Corollary `\label{C:Tapprox}`, `\eqref{E:Tphibar}`): for any Pythagorean
pair `(a, b)` (paper `(b, a)`) and outer truncations `aε ε`,
1. $T_{\overline{\phi}} f = \lim_{\varepsilon \to 0^+} T_{\overline{\phi}_\varepsilon} f$
   exists in `HardySpace` for every $f \in \mathcal{D}(T_{\overline{\phi}})$,
2. $\mathcal{D}(T_{\overline{\phi}}) = \mathcal{H}(b)$, and
3. $\|f\|_{\mathcal{H}(b)}^2 = \|f\|_{H^2}^2 + \|T_{\overline{\phi}} f\|_{H^2}^2$ for all
   $f \in \mathcal{H}(b)$. -/
theorem corollary_tapprox
    {a b : Complex.HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hab : Complex.IsPythagoreanPair a b)
    (aε : ℝ → Complex.HInftyBanachAlg (ball (0 : ℂ) 1))
    (haε : ∀ ε : ℝ, 0 < ε → IsOuterTruncation a ε (aε ε)) :
    (∀ (f : HardySpace) (hf : f ∈ (coanalyticToeplitzOp hab aε haε).domain),
      Tendsto (fun ε : ℝ ↦ ((analyticToeplitz (b * Ring.inverse (aε ε)))†) f)
        (𝓝[>] (0 : ℝ)) (𝓝 (coanalyticToeplitzOp hab aε haε ⟨f, hf⟩))) ∧
    (coanalyticToeplitzOp hab aε haε).domain = (DeBrangesRovnyakSpace.toHardy b).range ∧
    ∀ (F : DeBrangesRovnyakSpace b)
      (hmem : DeBrangesRovnyakSpace.toHardy b F ∈ (coanalyticToeplitzOp hab aε haε).domain),
      ‖F‖ ^ 2 = ‖DeBrangesRovnyakSpace.toHardy b F‖ ^ 2 +
        ‖coanalyticToeplitzOp hab aε haε ⟨DeBrangesRovnyakSpace.toHardy b F, hmem⟩‖ ^ 2 := by
  refine ⟨fun f hf ↦ tendsto_coanalyticToeplitz_limUnder hab aε haε hf,
    SetLike.ext' (coanalyticToeplitzDomain_eq_range hab aε haε), fun F hmem ↦ ?_⟩
  let f : HardySpace := DeBrangesRovnyakSpace.toHardy b F
  obtain ⟨g, hg⟩ := (sarason_tb_ta_iff hab f).mp ⟨F, rfl⟩
  obtain ⟨_, F', ⟨hF'_eq, hF'_norm⟩, _⟩ := sarason_tb_ta_unique_norm_sq hab hg
  have hFF' : F = F' := DeBrangesRovnyakSpace.injective_toHardy b hF'_eq.symm
  have hlim := tendsto_adjoint_analyticToeplitz_outerTruncation hab aε haε F hg
  have hop_eq : coanalyticToeplitzOp hab aε haε ⟨f, hmem⟩ = g := by
    rw [coanalyticToeplitzOp_apply]
    exact hlim.limUnder_eq
  rw [hop_eq, hFF', hF'_norm, hF'_eq]

end Papers.arxiv_2605_30114

end
