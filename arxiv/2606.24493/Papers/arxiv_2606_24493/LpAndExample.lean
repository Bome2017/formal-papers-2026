module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jona Klemenc, Alessandro Scagliotti,
   "Trade-off invariance for weighted scalarizations in multi-objective optimization",
   arXiv:2606.24493, https://arxiv.org/abs/2606.24493. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24493.GenericUniqueness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# `L^p`-Scalarizations and Linear Pareto Front Example

Formalizes Remark 5 (`L^p`-scalarizations) and Example 1 (a linear Pareto front) from Subsection
3.1 of Jona Klemenc and Alessandro Scagliotti,
"Trade-off invariance for weighted scalarizations in multi-objective optimization"
(`arXiv:2606.24493v2`).

## Main declarations

- `Papers.arxiv_2606_24493.idealPoint`, `Papers.arxiv_2606_24493.idealPointReal`,
  `Papers.arxiv_2606_24493.lpTransformedObj`, `Papers.arxiv_2606_24493.lpScalarization`,
  `Papers.arxiv_2606_24493.lpValueFun`, `Papers.arxiv_2606_24493.lpMinimizers`,
  `Papers.arxiv_2606_24493.lpMinimizers_eq_minimizers`,
  `Papers.arxiv_2606_24493.lpScalarization_objective_invariance_minimizers`,
  `Papers.arxiv_2606_24493.isEfficient_of_mem_lpMinimizers`,
  `Papers.arxiv_2606_24493.lpScalarization_one_eq`.
- `Papers.arxiv_2606_24493.linearFrontReal`, `Papers.arxiv_2606_24493.linearFrontObj`,
  `Papers.arxiv_2606_24493.linearFront_attainableSet`,
  `Papers.arxiv_2606_24493.linearFront_all_nondominated`,
  `Papers.arxiv_2606_24493.linearFront_minimizers_gt`,
  `Papers.arxiv_2606_24493.linearFront_minimizers_lt`,
  `Papers.arxiv_2606_24493.linearFront_minimizers_half`,
  `Papers.arxiv_2606_24493.linearFrontLpMinimizerPoint`,
  `Papers.arxiv_2606_24493.linearFront_lpMinimizer_unique`,
  `Papers.arxiv_2606_24493.linearFront_lpMinimizer_surjective_interior`.
-/

public section

namespace Papers.arxiv_2606_24493

open scoped Topology ENNReal MeasureTheory
open Set Filter MeasureTheory MeasureTheory.Measure Multiobjective

/-! ### Remark 5: `L^p`-scalarizations -/

section LpScalarizations

variable {U : Type*} {N : ℕ}

/-- Ideal point `z^{id} ∈ [-∞, +∞]^N` defined by `z_i^{id} = inf_{u ∈ dom f} f_i(u)`
(`main.tex:498-505`). -/
noncomputable def idealPoint (f : Fin N → U → WithTop ℝ) (i : Fin N) : EReal :=
  ⨅ u : domain f, withTopToEReal (f i u.1)

/-- Real-valued ideal point component `z_i^{id} ∈ ℝ` when `idealPoint f i` is finite. -/
noncomputable def idealPointReal (f : Fin N → U → WithTop ℝ) (i : Fin N) : ℝ :=
  (idealPoint f i).toReal

theorem idealPoint_lt_top (f : Fin N → U → WithTop ℝ) (hdom : (domain f).Nonempty) (i : Fin N) :
    idealPoint f i < ⊤ := by
  obtain ⟨u₀, hu₀⟩ := hdom
  cases h : f i u₀ with
  | top => exact absurd h (hu₀ i)
  | coe r =>
    calc
      idealPoint f i ≤ withTopToEReal (f i u₀) :=
        iInf_le (fun u : domain f ↦ withTopToEReal (f i u.1)) ⟨u₀, hu₀⟩
      _ = (r : EReal) := by rw [h, withTopToEReal_coe]
      _ < ⊤ := EReal.coe_lt_top r

theorem idealPointReal_coe_eq (f : Fin N → U → WithTop ℝ) (hdom : (domain f).Nonempty)
    (hz : ∀ i, ⊥ < idealPoint f i) (i : Fin N) :
    (idealPointReal f i : EReal) = idealPoint f i :=
  EReal.coe_toReal (idealPoint_lt_top f hdom i).ne (hz i).ne'

theorem idealPointReal_le_of_mem_domain (f : Fin N → U → WithTop ℝ)
    (hz : ∀ i, ⊥ < idealPoint f i) {u : U} (hu : u ∈ domain f) (i : Fin N) :
    (idealPointReal f i : WithTop ℝ) ≤ f i u := by
  cases h : f i u with
  | top => exact le_top
  | coe r =>
    have hdom : (domain f).Nonempty := ⟨u, hu⟩
    have hle : (idealPointReal f i : EReal) ≤ (r : EReal) := by
      rw [idealPointReal_coe_eq f hdom hz i]
      calc
        idealPoint f i ≤ withTopToEReal (f i u) :=
          iInf_le (fun v : domain f ↦ withTopToEReal (f i v.1)) ⟨u, hu⟩
        _ = (r : EReal) := by rw [h, withTopToEReal_coe]
    rw [EReal.coe_le_coe_iff] at hle
    exact WithTop.coe_le_coe.mpr hle

/-- Transformed objective `g_i(u) = (f_i(u) - z_i^{id})^p` (`main.tex:518-523`), evaluated to `⊤`
when `f_i(u) = ⊤`. -/
noncomputable def lpTransformedObj (f : Fin N → U → WithTop ℝ) (p : ℝ) (i : Fin N) (u : U) :
    WithTop ℝ :=
  match f i u with
  | ⊤ => ⊤
  | (r : ℝ) => (((r - idealPointReal f i) ^ p : ℝ) : WithTop ℝ)

theorem domain_lpTransformedObj (f : Fin N → U → WithTop ℝ) (p : ℝ) :
    domain (lpTransformedObj f p) = domain f := by
  ext u
  simp only [mem_domain_iff]
  refine forall_congr' fun i ↦ ?_
  cases h : f i u <;> simp [lpTransformedObj, h]

/-- `L^p`-scalarization `H_{λ,p}(u) = (∑_{i=1}^N λ_i (f_i(u) - z_i^{id})^p)^{1/p}`
(`main.tex:508-514`), evaluated to `⊤` outside `domain f`. -/
noncomputable def lpScalarization (f : Fin N → U → WithTop ℝ) (lam : Fin N → ℝ) (p : ℝ)
    (u : U) : WithTop ℝ :=
  match weightedSum (lpTransformedObj f p) lam u with
  | ⊤ => ⊤
  | (r : ℝ) => ((r ^ p⁻¹ : ℝ) : WithTop ℝ)

/-- Value function `inf_{u ∈ U} H_{λ,p}(u)` of the `L^p`-scalarization. -/
noncomputable def lpValueFun (f : Fin N → U → WithTop ℝ) (lam : Fin N → ℝ) (p : ℝ) : EReal :=
  ⨅ u, withTopToEReal (lpScalarization f lam p u)

/-- Minimizer set `argmin_{u ∈ U} H_{λ,p}(u)` of the `L^p`-scalarization. -/
noncomputable def lpMinimizers (f : Fin N → U → WithTop ℝ) (lam : Fin N → ℝ) (p : ℝ) : Set U :=
  {u | withTopToEReal (lpScalarization f lam p u) = lpValueFun f lam p}

private lemma weightedSum_lpTransformedObj_nonneg {f : Fin N → U → WithTop ℝ}
    (hz : ∀ i, ⊥ < idealPoint f i) {lam : Fin N → ℝ} (hlam : ∀ i, 0 ≤ lam i) (p : ℝ)
    {u : U} (hu : u ∈ domain f) :
    0 ≤ ∑ i, lam i * (lpTransformedObj f p i u).untopD 0 := by
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam i) ?_
  cases h : f i u with
  | top => exact absurd h (hu i)
  | coe r =>
    have hle := idealPointReal_le_of_mem_domain f hz hu i
    rw [h, WithTop.coe_le_coe] at hle
    have hsub : 0 ≤ r - idealPointReal f i := sub_nonneg.mpr hle
    simpa [lpTransformedObj, h] using Real.rpow_nonneg hsub p

private lemma lpScalarization_eq_top_of_notMem_domain {f : Fin N → U → WithTop ℝ}
    (lam : Fin N → ℝ) (p : ℝ) {u : U} (hu : u ∉ domain f) :
    lpScalarization f lam p u = ⊤ := by
  have hu_g : u ∉ domain (lpTransformedObj f p) := by
    rwa [domain_lpTransformedObj]
  rw [lpScalarization, weightedSum_eq_top_of_notMem_domain lam hu_g]

private lemma lpScalarization_coe_of_mem_domain {f : Fin N → U → WithTop ℝ}
    (lam : Fin N → ℝ) (p : ℝ) {u : U} (hu : u ∈ domain f) :
    lpScalarization f lam p u =
      ((((∑ i, lam i * (lpTransformedObj f p i u).untopD 0) ^ p⁻¹ : ℝ)) : WithTop ℝ) := by
  have hu_g : u ∈ domain (lpTransformedObj f p) := (domain_lpTransformedObj f p).symm ▸ hu
  rw [lpScalarization, weightedSum_coe_of_mem_domain hu_g]

theorem lpMinimizers_eq_minimizers {f : Fin N → U → WithTop ℝ} (hdom : (domain f).Nonempty)
    (hz : ∀ i, ⊥ < idealPoint f i) {lam : Fin N → ℝ} (hlam : lam ∈ openSimplex N)
    {p : ℝ} (hp : 1 ≤ p) :
    lpMinimizers f lam p = minimizers (lpTransformedObj f p) lam := by
  have hp_pos : 0 < p := by linarith
  have hpinv_pos : 0 < p⁻¹ := inv_pos.mpr hp_pos
  have hdom_g : (domain (lpTransformedObj f p)).Nonempty := by
    rwa [domain_lpTransformedObj]
  have hV_lt : valueFun (lpTransformedObj f p) lam < ⊤ :=
    valueFun_lt_top_of_domain_nonempty hdom_g lam
  have hV_nonneg : (0 : EReal) ≤ valueFun (lpTransformedObj f p) lam := by
    refine le_iInf fun u ↦ ?_
    by_cases hu : u ∈ domain f
    · have hu_g : u ∈ domain (lpTransformedObj f p) := (domain_lpTransformedObj f p).symm ▸ hu
      rw [weightedSum_coe_of_mem_domain hu_g, withTopToEReal_coe, EReal.coe_nonneg]
      exact weightedSum_lpTransformedObj_nonneg hz (fun i ↦ (hlam.1 i).le) p hu
    · have hu_g : u ∉ domain (lpTransformedObj f p) := by rwa [domain_lpTransformedObj]
      rw [weightedSum_eq_top_of_notMem_domain lam hu_g, withTopToEReal_top]
      exact le_top
  have hV_ne_bot : valueFun (lpTransformedObj f p) lam ≠ ⊥ := by
    intro hbot
    rw [hbot] at hV_nonneg
    exact absurd hV_nonneg (by decide)
  set v : ℝ := (valueFun (lpTransformedObj f p) lam).toReal
  have hv_eq : valueFun (lpTransformedObj f p) lam = (v : EReal) :=
    (EReal.coe_toReal hV_lt.ne hV_ne_bot).symm
  have hv_nonneg : 0 ≤ v := by
    rw [hv_eq, EReal.coe_nonneg] at hV_nonneg
    exact hV_nonneg
  have hlpV_eq : lpValueFun f lam p = ((v ^ p⁻¹ : ℝ) : EReal) := by
    apply le_antisymm
    · refine le_of_not_gt fun hlt ↦ ?_
      have hlt_real : v ^ p⁻¹ < (lpValueFun f lam p).toReal := by
        cases h : lpValueFun f lam p with
        | bot =>
          rw [h] at hlt
          exact absurd hlt (not_lt_of_ge bot_le)
        | top =>
          obtain ⟨u₀, hu₀⟩ := hdom
          have hle : lpValueFun f lam p ≤ withTopToEReal (lpScalarization f lam p u₀) :=
            iInf_le _ u₀
          rw [lpScalarization_coe_of_mem_domain lam p hu₀, withTopToEReal_coe, h] at hle
          exact absurd hle (not_le_of_gt (EReal.coe_lt_top _))
        | coe r =>
          rw [h, EReal.coe_lt_coe_iff] at hlt
          simpa [h] using hlt
      have hpow_lt : v < ((lpValueFun f lam p).toReal) ^ p := by
        have h1 : (v ^ p⁻¹) ^ p < ((lpValueFun f lam p).toReal) ^ p :=
          Real.rpow_lt_rpow (Real.rpow_nonneg hv_nonneg _) hlt_real hp_pos
        rwa [Real.rpow_inv_rpow hv_nonneg hp_pos.ne'] at h1
      have hlp_ne_top : lpValueFun f lam p ≠ ⊤ := by
        obtain ⟨u₀, hu₀⟩ := hdom
        have hle : lpValueFun f lam p ≤ withTopToEReal (lpScalarization f lam p u₀) := iInf_le _ u₀
        rw [lpScalarization_coe_of_mem_domain lam p hu₀, withTopToEReal_coe] at hle
        exact (hle.trans_lt (EReal.coe_lt_top _)).ne
      have hlp_ne_bot : lpValueFun f lam p ≠ ⊥ := by
        intro hbot
        rw [hbot] at hlt
        exact absurd hlt (not_lt_of_ge bot_le)
      have hlp_coe : lpValueFun f lam p = (((lpValueFun f lam p).toReal : ℝ) : EReal) :=
        (EReal.coe_toReal hlp_ne_top hlp_ne_bot).symm
      have h_le_all : (((lpValueFun f lam p).toReal ^ p : ℝ) : EReal) ≤
          valueFun (lpTransformedObj f p) lam := by
        refine le_iInf fun u ↦ ?_
        by_cases hu : u ∈ domain f
        · have hu_g : u ∈ domain (lpTransformedObj f p) := (domain_lpTransformedObj f p).symm ▸ hu
          have hle_u : lpValueFun f lam p ≤ withTopToEReal (lpScalarization f lam p u) :=
            iInf_le _ u
          rw [lpScalarization_coe_of_mem_domain lam p hu, withTopToEReal_coe, hlp_coe,
            EReal.coe_le_coe_iff] at hle_u
          have hnn := weightedSum_lpTransformedObj_nonneg hz (fun i ↦ (hlam.1 i).le) p hu
          have h0 : 0 ≤ (lpValueFun f lam p).toReal :=
            (Real.rpow_nonneg hv_nonneg _).trans hlt_real.le
          have hpow := Real.rpow_le_rpow h0 hle_u hp_pos.le
          rw [Real.rpow_inv_rpow hnn hp_pos.ne'] at hpow
          rw [weightedSum_coe_of_mem_domain hu_g, withTopToEReal_coe, EReal.coe_le_coe_iff]
          exact hpow
        · have hu_g : u ∉ domain (lpTransformedObj f p) := by rwa [domain_lpTransformedObj]
          rw [weightedSum_eq_top_of_notMem_domain lam hu_g, withTopToEReal_top]
          exact le_top
      rw [hv_eq, EReal.coe_le_coe_iff] at h_le_all
      linarith
    · refine le_iInf fun u ↦ ?_
      by_cases hu : u ∈ domain f
      · have hu_g : u ∈ domain (lpTransformedObj f p) := (domain_lpTransformedObj f p).symm ▸ hu
        have hle_u : valueFun (lpTransformedObj f p) lam ≤
            withTopToEReal (weightedSum (lpTransformedObj f p) lam u) := iInf_le _ u
        rw [hv_eq, weightedSum_coe_of_mem_domain hu_g, withTopToEReal_coe,
          EReal.coe_le_coe_iff] at hle_u
        have hpow := Real.rpow_le_rpow hv_nonneg hle_u hpinv_pos.le
        rw [lpScalarization_coe_of_mem_domain lam p hu, withTopToEReal_coe,
          EReal.coe_le_coe_iff]
        exact hpow
      · rw [lpScalarization_eq_top_of_notMem_domain lam p hu, withTopToEReal_top]
        exact le_top
  ext u
  rw [lpMinimizers, mem_ofPred_eq, mem_minimizers_iff, hlpV_eq, hv_eq]
  by_cases hu : u ∈ domain f
  · have hu_g : u ∈ domain (lpTransformedObj f p) := (domain_lpTransformedObj f p).symm ▸ hu
    rw [lpScalarization_coe_of_mem_domain lam p hu, weightedSum_coe_of_mem_domain hu_g,
      withTopToEReal_coe, withTopToEReal_coe, EReal.coe_eq_coe_iff, EReal.coe_eq_coe_iff]
    have hnn := weightedSum_lpTransformedObj_nonneg hz (fun i ↦ (hlam.1 i).le) p hu
    constructor
    · intro h
      have h1 := congrArg (fun x : ℝ ↦ x ^ p) h
      rwa [Real.rpow_inv_rpow hnn hp_pos.ne', Real.rpow_inv_rpow hv_nonneg hp_pos.ne'] at h1
    · intro h
      rw [h]
  · have hu_g : u ∉ domain (lpTransformedObj f p) := by rwa [domain_lpTransformedObj]
    rw [lpScalarization_eq_top_of_notMem_domain lam p hu,
      weightedSum_eq_top_of_notMem_domain lam hu_g, withTopToEReal_top]
    simp [EReal.top_ne_coe]

/-- **Remark 5 (`L^p`-scalarization objective-space uniqueness)**:
for `2 ≤ N`, `1 ≤ p`, `(domain f).Nonempty`, and finite ideal point `z^{id} ∈ ℝ^N`, for almost
every `λ ∈ Δ_N^∘`, all minimizers of `H_{λ,p}` yield the exact same objective vector
(`main.tex:496-526`). -/
theorem lpScalarization_objective_invariance_minimizers (hN : 2 ≤ N)
    (f : Fin N → U → WithTop ℝ) (hdom : (domain f).Nonempty)
    (hz : ∀ i, ⊥ < idealPoint f i) {p : ℝ} (hp : 1 ≤ p) :
    ∀ᵐ lam ∂(hausdorffMeasure (N - 1 : ℕ)).restrict (openSimplex N),
      ∀ u₁ ∈ lpMinimizers f lam p, ∀ u₂ ∈ lpMinimizers f lam p,
        objectiveVec f u₁ = objectiveVec f u₂ := by
  have hp_pos : 0 < p := by linarith
  have hdom_g : (domain (lpTransformedObj f p)).Nonempty := by
    rwa [domain_lpTransformedObj]
  have h_ae := objective_invariance_minimizers hN (lpTransformedObj f p) hdom_g
  rw [ae_restrict_iff' (by rw [openSimplex_def]; exact measurableSet_openSimplexSet)] at h_ae ⊢
  filter_upwards [h_ae] with lam hlam hlam_mem u₁ hu₁ u₂ hu₂
  rw [lpMinimizers_eq_minimizers hdom hz hlam_mem hp] at hu₁ hu₂
  have hg_eq := hlam hlam_mem u₁ hu₁ u₂ hu₂
  have hu₁_dom : u₁ ∈ domain f :=
    (domain_lpTransformedObj f p) ▸ minimizers_subset_domain hdom_g lam hu₁
  have hu₂_dom : u₂ ∈ domain f :=
    (domain_lpTransformedObj f p) ▸ minimizers_subset_domain hdom_g lam hu₂
  ext i
  have hi : lpTransformedObj f p i u₁ = lpTransformedObj f p i u₂ := by
    simpa only [objectiveVec_apply] using congrFun hg_eq i
  cases h1 : f i u₁ with
  | top => exact absurd h1 (hu₁_dom i)
  | coe r1 =>
    cases h2 : f i u₂ with
    | top => exact absurd h2 (hu₂_dom i)
    | coe r2 =>
      have hle1 := idealPointReal_le_of_mem_domain f hz hu₁_dom i
      have hle2 := idealPointReal_le_of_mem_domain f hz hu₂_dom i
      rw [h1, WithTop.coe_le_coe] at hle1
      rw [h2, WithTop.coe_le_coe] at hle2
      simp only [lpTransformedObj, h1, h2, WithTop.coe_inj] at hi
      have hsub : r1 - idealPointReal f i = r2 - idealPointReal f i := by
        apply le_antisymm
        · exact (Real.rpow_le_rpow_iff (sub_nonneg.mpr hle1) (sub_nonneg.mpr hle2) hp_pos).mp hi.le
        · exact (Real.rpow_le_rpow_iff (sub_nonneg.mpr hle2) (sub_nonneg.mpr hle1) hp_pos).mp hi.ge
      have : r1 = r2 := by linarith
      simp only [objectiveVec_apply, h1, h2, this]

/-- **Remark 5 (Pareto efficiency of `L^p`-minimizers)**:
every minimizer of `H_{λ,p}` (`1 ≤ p`, `λ ∈ Δ_N^∘`) is Pareto efficient on `domain f`
(`main.tex:527`). -/
theorem isEfficient_of_mem_lpMinimizers (f : Fin N → U → WithTop ℝ)
    (hdom : (domain f).Nonempty) (hz : ∀ i, ⊥ < idealPoint f i)
    {lam : Fin N → ℝ} (hlam : lam ∈ openSimplex N) {p : ℝ} (hp : 1 ≤ p) {u : U}
    (hu : u ∈ lpMinimizers f lam p) :
    IsEfficient (domain f) (objectiveVec f) u := by
  have hp_pos : 0 < p := by linarith
  have hdom_g : (domain (lpTransformedObj f p)).Nonempty := by
    rwa [domain_lpTransformedObj]
  rw [lpMinimizers_eq_minimizers hdom hz hlam hp] at hu
  have h_eff_g := isEfficient_of_mem_minimizers (lpTransformedObj f p) hdom_g hlam hu
  have hu_dom : u ∈ domain f := (domain_lpTransformedObj f p) ▸ h_eff_g.mem
  refine ⟨hu_dom, fun v hv hlt ↦ ?_⟩
  have hv_g : v ∈ domain (lpTransformedObj f p) := (domain_lpTransformedObj f p).symm ▸ hv
  apply h_eff_g.not_lt hv_g
  rw [Pi.lt_def] at hlt ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hi : f i v ≤ f i u := by simpa only [objectiveVec_apply] using hlt.1 i
    cases h1 : f i v with
    | top => exact absurd h1 (hv i)
    | coe r1 =>
      cases h2 : f i u with
      | top => exact absurd h2 (hu_dom i)
      | coe r2 =>
        have hle1 := idealPointReal_le_of_mem_domain f hz hv i
        rw [h1, WithTop.coe_le_coe] at hle1
        rw [h1, h2, WithTop.coe_le_coe] at hi
        simp only [objectiveVec_apply, lpTransformedObj, h1, h2, WithTop.coe_le_coe]
        exact Real.rpow_le_rpow (sub_nonneg.mpr hle1) (sub_le_sub_right hi _) hp_pos.le
  · obtain ⟨i₀, hi₀⟩ := hlt.2
    refine ⟨i₀, ?_⟩
    have hi₀' : f i₀ v < f i₀ u := by simpa only [objectiveVec_apply] using hi₀
    cases h1 : f i₀ v with
    | top => exact absurd h1 (hv i₀)
    | coe r1 =>
      cases h2 : f i₀ u with
      | top => exact absurd h2 (hu_dom i₀)
      | coe r2 =>
        have hle1 := idealPointReal_le_of_mem_domain f hz hv i₀
        rw [h1, WithTop.coe_le_coe] at hle1
        rw [h1, h2, WithTop.coe_lt_coe] at hi₀'
        simp only [objectiveVec_apply, lpTransformedObj, h1, h2, WithTop.coe_lt_coe]
        exact Real.rpow_lt_rpow (sub_nonneg.mpr hle1) (sub_lt_sub_right hi₀' _) hp_pos

/-- **Remark 5 (`p = 1` shift identity)**:
for `p = 1` and `u ∈ domain f`, `H_{λ,1}(u)` differs from `H_λ(u)` by the constant
`∑_{i=1}^N λ_i z_i^{id}` (`main.tex:528`). -/
theorem lpScalarization_one_eq (f : Fin N → U → WithTop ℝ) (lam : Fin N → ℝ)
    {u : U} (hu : u ∈ domain f) :
    lpScalarization f lam 1 u + ((∑ i, lam i * idealPointReal f i : ℝ) : WithTop ℝ) =
      weightedSum f lam u := by
  rw [lpScalarization_coe_of_mem_domain lam 1 hu, inv_one, Real.rpow_one,
    weightedSum_coe_of_mem_domain hu, ← WithTop.coe_add, WithTop.coe_inj]
  have hterm : ∀ i : Fin N,
      lam i * (lpTransformedObj f 1 i u).untopD 0 + lam i * idealPointReal f i =
        lam i * (f i u).untopD 0 := fun i ↦ by
    cases h : f i u with
    | top => exact absurd h (hu i)
    | coe r =>
      simp only [lpTransformedObj, h, Real.rpow_one, WithTop.untopD_coe]
      ring
  calc
    (∑ i, lam i * (lpTransformedObj f 1 i u).untopD 0) + ∑ i, lam i * idealPointReal f i
      = ∑ i, (lam i * (lpTransformedObj f 1 i u).untopD 0 + lam i * idealPointReal f i) :=
          Finset.sum_add_distrib.symm
    _ = ∑ i, lam i * (f i u).untopD 0 := Finset.sum_congr rfl fun i _ ↦ hterm i

end LpScalarizations

/-! ### Example 1: A linear Pareto front -/

section LinearParetoFront

/-- Objective map `f(t) = (t, 1 - t)` on `U = [0, 1]` of Example 1 (`main.tex:534-541`). -/
def linearFrontReal (t : Set.Icc (0 : ℝ) 1) : Fin 2 → ℝ := ![t.1, 1 - t.1]

/-- Extended-real objective family `f : Fin 2 → [0, 1] → WithTop ℝ` of Example 1. -/
def linearFrontObj : Fin 2 → Set.Icc (0 : ℝ) 1 → WithTop ℝ :=
  fun i t ↦ (linearFrontReal t i : WithTop ℝ)

theorem linearFrontObj_domain : domain linearFrontObj = Set.univ := by
  ext t
  simp [mem_domain_iff, linearFrontObj]

theorem linearFront_attainableSet :
    attainableSet linearFrontObj = {y : Fin 2 → ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, y = ![t, 1 - t]} := by
  ext y
  simp only [mem_attainableSet_iff, linearFrontObj_domain, mem_univ, true_and, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨t, ht⟩, hy⟩
    refine ⟨t, ht, funext fun i ↦ ?_⟩
    fin_cases i
    · have h0 := hy 0
      simp only [linearFrontObj, linearFrontReal, Matrix.cons_val_zero, WithTop.coe_inj] at h0
      exact h0.symm
    · have h1 := hy 1
      simp only [linearFrontObj, linearFrontReal, Matrix.cons_val_one, WithTop.coe_inj] at h1
      exact h1.symm
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, ht⟩, fun i ↦ ?_⟩
    fin_cases i <;> rfl

theorem linearFront_all_nondominated {y : Fin 2 → ℝ} (hy : y ∈ attainableSet linearFrontObj)
    {z : Fin 2 → ℝ} (hz : z ∈ attainableSet linearFrontObj) (hle : ∀ i, z i ≤ y i) :
    z = y := by
  rw [linearFront_attainableSet] at hy hz
  obtain ⟨t, _, rfl⟩ := hy
  obtain ⟨s, _, rfl⟩ := hz
  have h0 : s ≤ t := by simpa using hle 0
  have h1 : 1 - s ≤ 1 - t := by simpa using hle 1
  have hst : s = t := by linarith
  subst hst
  rfl

theorem linearFront_weightedSum_eq (lam : Fin 2 → ℝ) (t : Set.Icc (0 : ℝ) 1) :
    weightedSum linearFrontObj lam t = ((lam 1 + (lam 0 - lam 1) * t.1 : ℝ) : WithTop ℝ) := by
  simp only [weightedSum_def, linearFrontObj, linearFrontReal, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, posSMulWithTop_coe, ← WithTop.coe_add,
    WithTop.coe_inj]
  ring

theorem linearFront_minimizers_gt {lam : Fin 2 → ℝ} (hlt : lam 1 < lam 0) :
    minimizers linearFrontObj lam = {(⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)} := by
  have hval : valueFun linearFrontObj lam = ((lam 1 : ℝ) : EReal) := by
    apply le_antisymm
    · calc
        valueFun linearFrontObj lam ≤
            withTopToEReal (weightedSum linearFrontObj lam ⟨0, by norm_num⟩) :=
          iInf_le _ (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)
        _ = ((lam 1 : ℝ) : EReal) := by
          rw [linearFront_weightedSum_eq, withTopToEReal_coe]
          norm_num
    · refine le_iInf fun t ↦ ?_
      rw [linearFront_weightedSum_eq, withTopToEReal_coe, EReal.coe_le_coe_iff]
      have hdiff : 0 < lam 0 - lam 1 := sub_pos.mpr hlt
      nlinarith [t.2.1]
  ext t
  rw [mem_minimizers_iff, linearFront_weightedSum_eq, withTopToEReal_coe, hval,
    EReal.coe_eq_coe_iff, mem_singleton_iff, Subtype.ext_iff]
  have hdiff : lam 0 - lam 1 ≠ 0 := (sub_pos.mpr hlt).ne'
  constructor
  · intro h
    have hmul : (lam 0 - lam 1) * t.1 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hdiff
  · intro h
    rw [h]
    norm_num

theorem linearFront_minimizers_lt {lam : Fin 2 → ℝ} (hlt : lam 0 < lam 1) :
    minimizers linearFrontObj lam = {(⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)} := by
  have hval : valueFun linearFrontObj lam = ((lam 0 : ℝ) : EReal) := by
    apply le_antisymm
    · calc
        valueFun linearFrontObj lam ≤
            withTopToEReal (weightedSum linearFrontObj lam ⟨1, by norm_num⟩) :=
          iInf_le _ (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)
        _ = ((lam 0 : ℝ) : EReal) := by
          rw [linearFront_weightedSum_eq, withTopToEReal_coe]
          norm_num
    · refine le_iInf fun t ↦ ?_
      rw [linearFront_weightedSum_eq, withTopToEReal_coe, EReal.coe_le_coe_iff]
      have hdiff : lam 0 - lam 1 < 0 := sub_neg.mpr hlt
      nlinarith [t.2.2]
  ext t
  rw [mem_minimizers_iff, linearFront_weightedSum_eq, withTopToEReal_coe, hval,
    EReal.coe_eq_coe_iff, mem_singleton_iff, Subtype.ext_iff]
  have hdiff : lam 0 - lam 1 ≠ 0 := (sub_neg.mpr hlt).ne
  constructor
  · intro h
    have hmul : (lam 0 - lam 1) * (t.1 - 1) = 0 := by linarith
    have ht1 : t.1 - 1 = 0 := (mul_eq_zero.mp hmul).resolve_left hdiff
    linarith
  · intro h
    rw [h]
    norm_num

theorem linearFront_minimizers_half :
    minimizers linearFrontObj ![1 / 2, 1 / 2] = Set.univ ∧
      exposedSet linearFrontObj ![1 / 2, 1 / 2] = attainableSet linearFrontObj := by
  have hval : valueFun linearFrontObj ![1 / 2, 1 / 2] = ((1 / 2 : ℝ) : EReal) := by
    apply le_antisymm
    · calc
        valueFun linearFrontObj ![1 / 2, 1 / 2] ≤
            withTopToEReal (weightedSum linearFrontObj ![1 / 2, 1 / 2] ⟨0, by norm_num⟩) :=
          iInf_le _ (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)
        _ = ((1 / 2 : ℝ) : EReal) := by
          rw [linearFront_weightedSum_eq, withTopToEReal_coe]
          norm_num
    · refine le_iInf fun t ↦ ?_
      rw [linearFront_weightedSum_eq, withTopToEReal_coe]
      norm_num
  have hmin : minimizers linearFrontObj ![1 / 2, 1 / 2] = Set.univ := by
    ext t
    rw [mem_minimizers_iff, linearFront_weightedSum_eq, withTopToEReal_coe, hval]
    norm_num
  refine ⟨hmin, ?_⟩
  have hdom : (domain linearFrontObj).Nonempty :=
    ⟨⟨0, by norm_num⟩, by simp [linearFrontObj_domain]⟩
  rw [exposedSet_eq_image hdom, hmin, attainableSet_eq_image, linearFrontObj_domain]

theorem linearFront_idealPoint (i : Fin 2) :
    idealPoint linearFrontObj i = (0 : EReal) ∧ idealPointReal linearFrontObj i = 0 := by
  have h0 : idealPoint linearFrontObj i = (0 : EReal) := by
    apply le_antisymm
    · fin_cases i
      · calc
          idealPoint linearFrontObj 0 ≤
              withTopToEReal (linearFrontObj 0 ⟨0, by norm_num⟩) :=
            iInf_le (fun t : domain linearFrontObj ↦ withTopToEReal (linearFrontObj 0 t.1))
              ⟨⟨0, by norm_num⟩, by simp [linearFrontObj_domain]⟩
          _ = (0 : EReal) := by
            simp [linearFrontObj, linearFrontReal, withTopToEReal_def]
      · calc
          idealPoint linearFrontObj 1 ≤
              withTopToEReal (linearFrontObj 1 ⟨1, by norm_num⟩) :=
            iInf_le (fun t : domain linearFrontObj ↦ withTopToEReal (linearFrontObj 1 t.1))
              ⟨⟨1, by norm_num⟩, by simp [linearFrontObj_domain]⟩
          _ = (0 : EReal) := by
            simp [linearFrontObj, linearFrontReal, withTopToEReal_def]
    · refine le_iInf fun ⟨t, _⟩ ↦ ?_
      fin_cases i
      · simp only [linearFrontObj, linearFrontReal, withTopToEReal_coe, EReal.coe_nonneg]
        exact t.2.1
      · simp only [linearFrontObj, linearFrontReal, withTopToEReal_coe, EReal.coe_nonneg]
        exact sub_nonneg.mpr t.2.2
  exact ⟨h0, by simp [idealPointReal, h0]⟩

/-- Unique `L^p`-minimizer coordinate `t_λ = λ_2^{1/(p-1)} / (λ_1^{1/(p-1)} + λ_2^{1/(p-1)})`
for the linear Pareto front (`main.tex:570-576`). -/
@[expose] noncomputable def linearFrontLpMinimizerPoint (lam : Fin 2 → ℝ) (p : ℝ) : ℝ :=
  lam 1 ^ (p - 1)⁻¹ / (lam 0 ^ (p - 1)⁻¹ + lam 1 ^ (p - 1)⁻¹)

theorem linearFrontLpMinimizerPoint_mem_Ioo {lam : Fin 2 → ℝ} (hlam : lam ∈ openSimplex 2)
    (p : ℝ) :
    linearFrontLpMinimizerPoint lam p ∈ Set.Ioo (0 : ℝ) 1 := by
  have h0 : 0 < lam 0 ^ (p - 1)⁻¹ := Real.rpow_pos_of_pos (hlam.1 0) _
  have h1 : 0 < lam 1 ^ (p - 1)⁻¹ := Real.rpow_pos_of_pos (hlam.1 1) _
  dsimp only [linearFrontLpMinimizerPoint]
  refine ⟨div_pos h1 (add_pos h0 h1), ?_⟩
  rw [div_lt_one (add_pos h0 h1)]
  linarith

private lemma linearFront_lpTransformedObj_apply (p : ℝ) (i : Fin 2) (t : Set.Icc (0 : ℝ) 1) :
    lpTransformedObj linearFrontObj p i t =
      (((linearFrontReal t i) ^ p : ℝ) : WithTop ℝ) := by
  have hz : idealPointReal linearFrontObj i = 0 := (linearFront_idealPoint i).2
  simp [lpTransformedObj, linearFrontObj, hz]

theorem linearFront_lpMinimizer_unique {lam : Fin 2 → ℝ} (hlam : lam ∈ openSimplex 2)
    {p : ℝ} (hp : 1 < p) :
    let tStar := linearFrontLpMinimizerPoint lam p
    ∃ ht : tStar ∈ Set.Icc (0 : ℝ) 1,
      lpMinimizers linearFrontObj lam p = {⟨tStar, ht⟩} := by
  intro tStar
  have ht_oo := linearFrontLpMinimizerPoint_mem_Ioo hlam p
  have ht_cc : tStar ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_oo.1.le, ht_oo.2.le⟩
  refine ⟨ht_cc, ?_⟩
  have hdom : (domain linearFrontObj).Nonempty :=
    ⟨⟨0, by norm_num⟩, by simp [linearFrontObj_domain]⟩
  have hz : ∀ i, ⊥ < idealPoint linearFrontObj i := fun i ↦ by
    rw [(linearFront_idealPoint i).1]
    exact EReal.bot_lt_coe 0
  rw [lpMinimizers_eq_minimizers hdom hz hlam hp.le]
  let φ : ℝ → ℝ := fun x ↦ lam 0 * x ^ p + lam 1 * (1 - x) ^ p
  have hsum_eq : ∀ t : Set.Icc (0 : ℝ) 1,
      weightedSum (lpTransformedObj linearFrontObj p) lam t = ((φ t.1 : ℝ) : WithTop ℝ) := by
    intro t
    simp only [weightedSum_def, linearFront_lpTransformedObj_apply, linearFrontReal,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, posSMulWithTop_coe,
      ← WithTop.coe_add, φ]
  have hderiv : ∀ x : ℝ,
      HasDerivAt φ (p * (lam 0 * x ^ (p - 1) - lam 1 * (1 - x) ^ (p - 1))) x := by
    intro x
    have hx1 : HasDerivAt (fun y : ℝ ↦ y ^ p) (p * x ^ (p - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inr hp.le)
    have hx2 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ p) (p * (1 - x) ^ (p - 1) * (-1)) x :=
      (Real.hasDerivAt_rpow_const (Or.inr hp.le)).comp x ((hasDerivAt_id x).const_sub 1)
    have hmul := (hx1.const_mul (lam 0)).add (hx2.const_mul (lam 1))
    convert hmul using 1
    ring
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  let D : ℝ := lam 0 ^ (p - 1)⁻¹ + lam 1 ^ (p - 1)⁻¹
  have hD_pos : 0 < D :=
    add_pos (Real.rpow_pos_of_pos (hlam.1 0) _) (Real.rpow_pos_of_pos (hlam.1 1) _)
  have h1sub : 1 - tStar = lam 0 ^ (p - 1)⁻¹ / D := by
    change 1 - lam 1 ^ (p - 1)⁻¹ / D = lam 0 ^ (p - 1)⁻¹ / D
    have hD_ne : D ≠ 0 := hD_pos.ne'
    dsimp only [D] at hD_ne ⊢
    field_simp [hD_ne]
    ring
  have hcrit : lam 0 * tStar ^ (p - 1) = lam 1 * (1 - tStar) ^ (p - 1) := by
    have ht_eq : tStar ^ (p - 1) = lam 1 / D ^ (p - 1) := by
      change (lam 1 ^ (p - 1)⁻¹ / D) ^ (p - 1) = lam 1 / D ^ (p - 1)
      rw [Real.div_rpow (Real.rpow_nonneg (hlam.1 1).le _) hD_pos.le,
        Real.rpow_inv_rpow (hlam.1 1).le hp1_pos.ne']
    have h1t_eq : (1 - tStar) ^ (p - 1) = lam 0 / D ^ (p - 1) := by
      rw [h1sub, Real.div_rpow (Real.rpow_nonneg (hlam.1 0).le _) hD_pos.le,
        Real.rpow_inv_rpow (hlam.1 0).le hp1_pos.ne']
    rw [ht_eq, h1t_eq]
    ring
  have hstrict : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ≠ tStar → φ tStar < φ x := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcont : ContinuousOn φ (Set.Icc x tStar) :=
        fun y _ ↦ (hderiv y).continuousAt.continuousWithinAt
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ
        (fun y ↦ p * (lam 0 * y ^ (p - 1) - lam 1 * (1 - y) ^ (p - 1))) hlt hcont
        (fun y _ ↦ hderiv y)
      have hc0 : 0 ≤ c := hx.1.trans hc_mem.1.le
      have h1c : 0 ≤ 1 - tStar := sub_nonneg.mpr ht_cc.2
      have hpow1 : c ^ (p - 1) < tStar ^ (p - 1) :=
        Real.rpow_lt_rpow hc0 hc_mem.2 hp1_pos
      have hpow2 : (1 - tStar) ^ (p - 1) < (1 - c) ^ (p - 1) :=
        Real.rpow_lt_rpow h1c (by linarith [hc_mem.2]) hp1_pos
      have hder_neg : p * (lam 0 * c ^ (p - 1) - lam 1 * (1 - c) ^ (p - 1)) < 0 := by
        have hlt1 : lam 0 * c ^ (p - 1) < lam 0 * tStar ^ (p - 1) :=
          mul_lt_mul_of_pos_left hpow1 (hlam.1 0)
        have hlt2 : lam 1 * (1 - tStar) ^ (p - 1) < lam 1 * (1 - c) ^ (p - 1) :=
          mul_lt_mul_of_pos_left hpow2 (hlam.1 1)
        nlinarith [hcrit]
      have hslope_neg : (φ tStar - φ x) / (tStar - x) < 0 := hc_eq.symm ▸ hder_neg
      have hden_pos : 0 < tStar - x := sub_pos.mpr hlt
      have hnum_neg : φ tStar - φ x < 0 := (div_neg_iff.mp hslope_neg).elim
        (fun ⟨_, h⟩ ↦ absurd h hden_pos.not_gt) And.left
      linarith
    · have hcont : ContinuousOn φ (Set.Icc tStar x) :=
        fun y _ ↦ (hderiv y).continuousAt.continuousWithinAt
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ
        (fun y ↦ p * (lam 0 * y ^ (p - 1) - lam 1 * (1 - y) ^ (p - 1))) hgt hcont
        (fun y _ ↦ hderiv y)
      have ht0 : 0 ≤ tStar := ht_cc.1
      have h1c : 0 ≤ 1 - c := sub_nonneg.mpr (hc_mem.2.le.trans hx.2)
      have hpow1 : tStar ^ (p - 1) < c ^ (p - 1) :=
        Real.rpow_lt_rpow ht0 hc_mem.1 hp1_pos
      have hpow2 : (1 - c) ^ (p - 1) < (1 - tStar) ^ (p - 1) :=
        Real.rpow_lt_rpow h1c (by linarith [hc_mem.1]) hp1_pos
      have hder_pos : 0 < p * (lam 0 * c ^ (p - 1) - lam 1 * (1 - c) ^ (p - 1)) := by
        have hlt1 : lam 0 * tStar ^ (p - 1) < lam 0 * c ^ (p - 1) :=
          mul_lt_mul_of_pos_left hpow1 (hlam.1 0)
        have hlt2 : lam 1 * (1 - c) ^ (p - 1) < lam 1 * (1 - tStar) ^ (p - 1) :=
          mul_lt_mul_of_pos_left hpow2 (hlam.1 1)
        nlinarith [hcrit]
      have hslope_pos : 0 < (φ x - φ tStar) / (x - tStar) := hc_eq.symm ▸ hder_pos
      have hden_pos : 0 < x - tStar := sub_pos.mpr hgt
      have hnum_pos : 0 < φ x - φ tStar := by
        rw [lt_div_iff₀ hden_pos, zero_mul] at hslope_pos
        exact hslope_pos
      linarith
  have hval : valueFun (lpTransformedObj linearFrontObj p) lam = ((φ tStar : ℝ) : EReal) := by
    apply le_antisymm
    · calc
        valueFun (lpTransformedObj linearFrontObj p) lam ≤
            withTopToEReal
              (weightedSum (lpTransformedObj linearFrontObj p) lam ⟨tStar, ht_cc⟩) := by
          rw [valueFun_def]
          exact iInf_le (fun t : Set.Icc (0 : ℝ) 1 ↦
            withTopToEReal (weightedSum (lpTransformedObj linearFrontObj p) lam t)) ⟨tStar, ht_cc⟩
        _ = ((φ tStar : ℝ) : EReal) := by rw [hsum_eq, withTopToEReal_coe]
    · refine le_iInf fun t ↦ ?_
      rw [hsum_eq, withTopToEReal_coe, EReal.coe_le_coe_iff]
      by_cases h : t.1 = tStar
      · rw [h]
      · exact (hstrict t.1 t.2 h).le
  ext t
  rw [mem_minimizers_iff, hsum_eq, withTopToEReal_coe, hval, EReal.coe_eq_coe_iff,
    mem_singleton_iff, Subtype.ext_iff]
  constructor
  · intro h
    by_contra hne
    exact (hstrict t.1 t.2 hne).ne' h
  · intro h
    rw [h]

/-- **Example 1 (`L^p`-scalarizations cover the relative interior of the Pareto front)**:
for `1 < p`, every interior point `t ∈ (0, 1)` is the unique `L^p`-minimizer for a suitable
weight `λ ∈ Δ_2^∘`, so `f(t_λ)` ranges over the relative interior `{(t, 1 - t) | t ∈ (0, 1)}`
(`main.tex:570-578`). -/
theorem linearFront_lpMinimizer_surjective_interior {p : ℝ} (hp : 1 < p)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ lam ∈ openSimplex 2,
      lpMinimizers linearFrontObj lam p = {⟨t, ht.1.le, ht.2.le⟩} := by
  have ht0 : 0 < t := ht.1
  have ht1 : 0 < 1 - t := sub_pos.mpr ht.2
  let a : ℝ := (1 - t) ^ (p - 1)
  let b : ℝ := t ^ (p - 1)
  have ha : 0 < a := Real.rpow_pos_of_pos ht1 _
  have hb : 0 < b := Real.rpow_pos_of_pos ht0 _
  have hab : 0 < a + b := add_pos ha hb
  let lam : Fin 2 → ℝ := ![a / (a + b), b / (a + b)]
  have hlam : lam ∈ openSimplex 2 := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact div_pos ha hab
      · exact div_pos hb hab
    · simp only [lam, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hne : a + b ≠ 0 := hab.ne'
      field_simp [hne]
  refine ⟨lam, hlam, ?_⟩
  obtain ⟨ht', huniq⟩ := linearFront_lpMinimizer_unique hlam hp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  have hpt : linearFrontLpMinimizerPoint lam p = t := by
    dsimp only [linearFrontLpMinimizerPoint, lam, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0_pow : (a / (a + b)) ^ (p - 1)⁻¹ = (1 - t) / (a + b) ^ (p - 1)⁻¹ := by
      rw [Real.div_rpow ha.le hab.le]
      congr 1
      exact Real.rpow_rpow_inv ht1.le hp1_pos.ne'
    have h1_pow : (b / (a + b)) ^ (p - 1)⁻¹ = t / (a + b) ^ (p - 1)⁻¹ := by
      rw [Real.div_rpow hb.le hab.le]
      congr 1
      exact Real.rpow_rpow_inv ht0.le hp1_pos.ne'
    rw [h0_pow, h1_pow]
    have hden_ne : (a + b) ^ (p - 1)⁻¹ ≠ 0 := (Real.rpow_pos_of_pos hab _).ne'
    field_simp [hden_ne]
    ring
  rw [huniq]
  congr 1
  exact Subtype.ext hpt

end LinearParetoFront

end Papers.arxiv_2606_24493
