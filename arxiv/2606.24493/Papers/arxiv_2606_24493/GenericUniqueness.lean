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

public import Papers.arxiv_2606_24493.Basic

import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.MetricSpace.Basic

/-!
# Generic Objective-Space Uniqueness and Asymptotically Exposed Objective Vectors

Formalizes Section 3 (Theorems 3.1–3.2, Corollary 3.3, Subsection 3.1 Remarks 3–4, and
Subsection 3.2) of Jona Klemenc and Alessandro Scagliotti,
"Trade-off invariance for weighted scalarizations in multi-objective optimization"
(`arXiv:2606.24493v2`). Remark 5 (`L^p`-scalarizations) and Example 1 (linear Pareto front) are
formalized in `Papers.arxiv_2606_24493.LpAndExample`.

## Main declarations

- `Papers.arxiv_2606_24493.objective_invariance_minimizers` and
  `Papers.arxiv_2606_24493.objective_invariance_minimizers_subsingleton`.
- `Papers.arxiv_2606_24493.objective_invariance_min_seq`.
- `Papers.arxiv_2606_24493.bi_objective_countable_exceptional` and
  `Papers.arxiv_2606_24493.bi_objective_anchored_countable_exceptional`.
- `Papers.arxiv_2606_24493.attainableSet`, `Papers.arxiv_2606_24493.exposedSet`,
  `Papers.arxiv_2606_24493.valueFun_eq_iInf_attainableSet`,
  `Papers.arxiv_2606_24493.exposedSet_eq_inter`,
  `Papers.arxiv_2606_24493.exposedSet_subsingleton_ae`,
  `Papers.arxiv_2606_24493.isEfficient_of_mem_minimizers`,
  `Papers.arxiv_2606_24493.nondominated_of_mem_exposedSet`.
- `Papers.arxiv_2606_24493.asymptoticallyExposed`,
  `Papers.arxiv_2606_24493.asymptoticallyExposed_eq_closure_inter`,
  `Papers.arxiv_2606_24493.asymptoticallyExposed_unique_ae`,
  `Papers.arxiv_2606_24493.nondominated_of_mem_asymptoticallyExposed`.
- `Papers.arxiv_2606_24493.intended_domain_witness_nonvacuous`.
-/

public section

namespace Papers.arxiv_2606_24493

open scoped Topology ENNReal MeasureTheory
open Set Filter MeasureTheory MeasureTheory.Measure Multiobjective

/-! ### Generic objective-space uniqueness for minimizers and minimizing sequences -/

section GenericUniqueness

variable {U : Type*} {N : ℕ}

/-- Vector-valued objective evaluation `u ↦ (f_1(u), ..., f_N(u))`. -/
@[expose] def objectiveVec (f : Fin N → U → WithTop ℝ) (u : U) : Fin N → WithTop ℝ :=
  fun i ↦ f i u

theorem objectiveVec_apply (f : Fin N → U → WithTop ℝ) (u : U) (i : Fin N) :
    objectiveVec f u i = f i u := rfl

private lemma domain_eq_anchoredDomain (f : Fin N → U → WithTop ℝ) (ℓ : Fin N) :
    domain f = anchoredDomain (f ℓ) (fun i : {i : Fin N // i ≠ ℓ} ↦ f i.1) := by
  ext u
  simp only [mem_domain_iff, mem_anchoredDomain_iff, Subtype.forall]
  constructor
  · intro h; exact ⟨h ℓ, fun i _ ↦ h i⟩
  · rintro ⟨hℓ, hi⟩ i
    by_cases h : i = ℓ
    · subst h; exact hℓ
    · exact hi i h

/-- **Theorem 3.1 (Objective-space invariance for minimizers)**: for almost every `λ ∈ Δ_N^∘`
with respect to the
`(N - 1)`-dimensional Hausdorff/Lebesgue measure on `Δ_N^∘`, any two minimizers `u₁, u₂ ∈ M_λ`
have the exact same objective vector `f(u₁) = f(u₂)`. -/
theorem objective_invariance_minimizers (hN : 2 ≤ N) (f : Fin N → U → WithTop ℝ)
    (hdom : (domain f).Nonempty) :
    ∀ᵐ lam ∂(hausdorffMeasure (N - 1 : ℕ)).restrict (openSimplex N),
      ∀ u₁ ∈ minimizers f lam, ∀ u₂ ∈ minimizers f lam, objectiveVec f u₁ = objectiveVec f u₂ := by
  let ℓ : Fin N := ⟨0, by omega⟩
  let F := f ℓ
  let G : {i : Fin N // i ≠ ℓ} → U → WithTop ℝ := fun i ↦ f i.1
  have hdom' : (anchoredDomain F G).Nonempty := by
    rwa [← domain_eq_anchoredDomain f ℓ]
  obtain ⟨Eℓ, hEℓ_sub, hEℓ_null, hEℓ_prop⟩ := volume_exceptional_multi_param F G hdom'
  let EΔ := simplexPullback ℓ Eℓ
  have hEΔ_null : hausdorffMeasure (N - 1 : ℕ) EΔ = 0 :=
    negligible_normalization ℓ hEℓ_sub hEℓ_null
  rw [ae_restrict_iff' (by rw [openSimplex_def]; exact measurableSet_openSimplexSet)]
  rw [ae_iff]
  refine measure_mono_null (fun lam hlam ↦ ?_) hEΔ_null
  simp only [not_imp, not_forall] at hlam
  obtain ⟨hlam_simplex, u₁, hu₁, u₂, hu₂, hne_obj⟩ := hlam
  refine ⟨hlam_simplex, ?_⟩
  by_contra hnotE
  let alpha : {i : Fin N // i ≠ ℓ} → ℝ := fun i ↦ lam i.1 / lam ℓ
  have halpha_pos : alpha ∈ posOrthantSet {i : Fin N // i ≠ ℓ} := fun i ↦
    div_pos (hlam_simplex.1 i.1) (hlam_simplex.1 ℓ)
  have hred := reduction_to_anchored f hlam_simplex ℓ
  have hu₁' : u₁ ∈ anchoredMinimizers F G alpha := hred.1 ▸ hu₁
  have hu₂' : u₂ ∈ anchoredMinimizers F G alpha := hred.1 ▸ hu₂
  have hV_gt : ⊥ < anchoredValueFun F G alpha := by
    rw [← hu₁']
    exact bot_lt_iff_ne_bot.mpr (withTopToEReal_ne_bot _)
  obtain ⟨-, -, hG_eq⟩ := hEℓ_prop alpha ⟨halpha_pos, hnotE⟩ hV_gt
  have h_other : ∀ i : Fin N, i ≠ ℓ → f i u₁ = f i u₂ := fun i hi ↦
    hG_eq ⟨i, hi⟩ u₁ hu₁' u₂ hu₂'
  -- Deduce f ℓ u₁ = f ℓ u₂ from H_λ(u₁) = H_λ(u₂) < +∞
  have hV_lt : valueFun f lam < ⊤ := valueFun_lt_top_of_domain_nonempty hdom lam
  have hsum_eq : weightedSum f lam u₁ = weightedSum f lam u₂ :=
    withTopToEReal_inj.mp (hu₁.trans hu₂.symm)
  have hsum_ne_top : weightedSum f lam u₁ ≠ ⊤ := by
    intro htop
    rw [mem_minimizers_iff, htop, withTopToEReal_top] at hu₁
    exact hV_lt.ne hu₁.symm
  have hdom₁ : u₁ ∈ domain f := by
    intro i htop
    apply hsum_ne_top
    rw [weightedSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), htop,
      posSMulWithTop_top (lam i), WithTop.top_add]
  have hdom₂ : u₂ ∈ domain f := by
    intro i htop
    have hsum₂_ne_top : weightedSum f lam u₂ ≠ ⊤ := hsum_eq ▸ hsum_ne_top
    apply hsum₂_ne_top
    rw [weightedSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), htop,
      posSMulWithTop_top (lam i), WithTop.top_add]
  have hℓ_eq : f ℓ u₁ = f ℓ u₂ := by
    rw [weightedSum_coe_of_mem_domain hdom₁, weightedSum_coe_of_mem_domain hdom₂,
      WithTop.coe_inj] at hsum_eq
    have hsplit₁ := (Finset.add_sum_erase Finset.univ
      (fun i ↦ lam i * (f i u₁).untopD 0) (Finset.mem_univ ℓ)).symm
    have hsplit₂ := (Finset.add_sum_erase Finset.univ
      (fun i ↦ lam i * (f i u₂).untopD 0) (Finset.mem_univ ℓ)).symm
    have herase_eq : ∑ i ∈ Finset.univ.erase ℓ, lam i * (f i u₁).untopD 0 =
        ∑ i ∈ Finset.univ.erase ℓ, lam i * (f i u₂).untopD 0 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [h_other i (Finset.ne_of_mem_erase hi)]
    have hmul_eq : lam ℓ * (f ℓ u₁).untopD 0 = lam ℓ * (f ℓ u₂).untopD 0 := by
      linarith
    have huntop : (f ℓ u₁).untopD 0 = (f ℓ u₂).untopD 0 :=
      mul_left_cancel₀ (hlam_simplex.1 ℓ).ne' hmul_eq
    cases h1 : f ℓ u₁ with
    | top => exact absurd h1 (hdom₁ ℓ)
    | coe r₁ =>
      cases h2 : f ℓ u₂ with
      | top => exact absurd h2 (hdom₂ ℓ)
      | coe r₂ =>
        rw [h1, h2, WithTop.untopD_coe, WithTop.untopD_coe] at huntop
        simp [huntop]
  apply hne_obj
  ext i
  by_cases hi : i = ℓ
  · subst hi; exact hℓ_eq
  · exact h_other i hi

/-- Equivalent subsingleton formulation of Theorem 3.1: for almost every `λ ∈ Δ_N^∘`, the image
`f(M_λ)`
contains at most one point. -/
theorem objective_invariance_minimizers_subsingleton (hN : 2 ≤ N) (f : Fin N → U → WithTop ℝ)
    (hdom : (domain f).Nonempty) :
    ∀ᵐ lam ∂(hausdorffMeasure (N - 1 : ℕ)).restrict (openSimplex N),
      (objectiveVec f '' minimizers f lam).Subsingleton := by
  filter_upwards [objective_invariance_minimizers hN f hdom] with lam hlam
  rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩
  exact hlam u₁ hu₁ u₂ hu₂

/-- **Theorem 3.2 (Objective-space invariance for minimizing sequences)**: for almost every `λ ∈
Δ_N^∘`, if `V(λ) > -∞`, then
there exists `y_λ ∈ [-∞, +∞]^N` (`Fin N → EReal`) such that for every minimizing sequence
`(u_k)_{k ∈ ℕ}` for `H_λ`, `lim_{k → ∞} f_i(u_k) = y_{λ, i}` for every `i = 1, ..., N`. -/
theorem objective_invariance_min_seq (hN : 2 ≤ N) (f : Fin N → U → WithTop ℝ)
    (hdom : (domain f).Nonempty) :
    ∀ᵐ lam ∂(hausdorffMeasure (N - 1 : ℕ)).restrict (openSimplex N),
      ⊥ < valueFun f lam →
        ∃ y : Fin N → EReal,
          ∀ u : ℕ → U, IsMinimizingSeq f lam u →
            ∀ i : Fin N, Tendsto (fun k ↦ withTopToEReal (f i (u k))) atTop (nhds (y i)) := by
  have h_each : ∀ ℓ : Fin N,
      ∃ Eℓ : Set ({i : Fin N // i ≠ ℓ} → ℝ),
        Eℓ ⊆ posOrthantSet {i : Fin N // i ≠ ℓ} ∧
        volume Eℓ = 0 ∧
        ∀ alpha ∈ posOrthantSet {i : Fin N // i ≠ ℓ} \ Eℓ,
          ⊥ < anchoredValueFun (f ℓ) (fun i : {i : Fin N // i ≠ ℓ} ↦ f i.1) alpha →
          ∃ g : {i : Fin N // i ≠ ℓ} → ℝ,
            (∀ u : ℕ → U,
              IsAnchoredMinSeq (f ℓ) (fun i : {i : Fin N // i ≠ ℓ} ↦ f i.1) alpha u →
              ∀ j : {i : Fin N // i ≠ ℓ},
                Tendsto (fun k ↦ withTopToEReal (f j.1 (u k))) atTop (nhds (g j : EReal))) ∧
            (∀ j : {i : Fin N // i ≠ ℓ},
              ∀ u₁ ∈ anchoredMinimizers (f ℓ) (fun i : {i : Fin N // i ≠ ℓ} ↦ f i.1) alpha,
              ∀ u₂ ∈ anchoredMinimizers (f ℓ) (fun i : {i : Fin N // i ≠ ℓ} ↦ f i.1) alpha,
                f j.1 u₁ = f j.1 u₂) := fun ℓ ↦ by
    have hdom' : (anchoredDomain (f ℓ) (fun i : {i : Fin N // i ≠ ℓ} ↦ f i.1)).Nonempty := by
      rwa [← domain_eq_anchoredDomain f ℓ]
    exact volume_exceptional_multi_param (f ℓ) (fun i : {i : Fin N // i ≠ ℓ} ↦ f i.1) hdom'
  choose Eℓ hEℓ_sub hEℓ_null hEℓ_prop using h_each
  let EΔ : Set (Fin N → ℝ) := ⋃ ℓ : Fin N, simplexPullback ℓ (Eℓ ℓ)
  have hEΔ_null : hausdorffMeasure (N - 1 : ℕ) EΔ = 0 :=
    measure_iUnion_null fun ℓ ↦ negligible_normalization ℓ (hEℓ_sub ℓ) (hEℓ_null ℓ)
  rw [ae_restrict_iff' (by rw [openSimplex_def]; exact measurableSet_openSimplexSet), ae_iff]
  refine measure_mono_null (fun lam hlam ↦ ?_) hEΔ_null
  simp only [not_imp, not_exists, not_forall] at hlam
  obtain ⟨hlam_simplex, hV_gt, hbad⟩ := hlam
  by_contra hnotEΔ
  -- For each i : Fin N, choose ℓ ≠ i and extract the unique limit g_{ℓ, i}
  have hex_i : ∀ i : Fin N, ∃ yi : EReal,
      ∀ u : ℕ → U, IsMinimizingSeq f lam u →
        Tendsto (fun k ↦ withTopToEReal (f i (u k))) atTop (nhds yi) := by
    intro i
    have hN_pos : 1 < N := by omega
    have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
    obtain ⟨ℓ, hℓi⟩ := exists_ne i
    have hnotEℓ : (fun j : {j : Fin N // j ≠ ℓ} ↦ lam j.1 / lam ℓ) ∉ Eℓ ℓ := fun hmem ↦
      hnotEΔ (mem_iUnion.mpr ⟨ℓ, ⟨hlam_simplex, hmem⟩⟩)
    let alpha : {j : Fin N // j ≠ ℓ} → ℝ := fun j ↦ lam j.1 / lam ℓ
    have halpha_pos : alpha ∈ posOrthantSet {j : Fin N // j ≠ ℓ} := fun j ↦
      div_pos (hlam_simplex.1 j.1) (hlam_simplex.1 ℓ)
    have hk_pos : 0 < lam ℓ := hlam_simplex.1 ℓ
    have hval_eq : valueFun f lam =
        (lam ℓ : EReal) * anchoredValueFun (f ℓ) (fun j : {j : Fin N // j ≠ ℓ} ↦ f j.1) alpha := by
      rw [valueFun_def, anchoredValueFun_def]
      simp_rw [weightedSum_eq_posSMul_anchored f lam ℓ hk_pos.ne', withTopToEReal_posSMul hk_pos,
        ← erealMulPosOrderIso_apply hk_pos]
      exact ((erealMulPosOrderIso hk_pos).map_iInf _).symm
    have hV_anc_gt :
        ⊥ < anchoredValueFun (f ℓ) (fun j : {j : Fin N // j ≠ ℓ} ↦ f j.1) alpha := by
      by_contra hle
      rw [not_lt, le_bot_iff] at hle
      rw [hval_eq, hle, EReal.coe_mul_bot_of_pos hk_pos] at hV_gt
      exact lt_irrefl ⊥ hV_gt
    obtain ⟨g, hg_lim, -⟩ := hEℓ_prop ℓ alpha ⟨halpha_pos, hnotEℓ⟩ hV_anc_gt
    refine ⟨(g ⟨i, hℓi.symm⟩ : EReal), fun u hu ↦ ?_⟩
    have hu' := (reduction_to_anchored f hlam_simplex ℓ).2 u |>.mp hu
    exact hg_lim u hu' ⟨i, hℓi.symm⟩
  choose y hy using hex_i
  obtain ⟨u, hu, i, hi⟩ := hbad y
  exact hi (hy i u hu)

/-- **Corollary 3.3 (The bi-objective case)**:
for `N = 2`, outside an at most countable exceptional set of ratios `α = λ_2 / λ_1 ∈ (0, +∞)`,
both minimizer objective-uniqueness and minimizing-sequence objective-limit-uniqueness hold for
the one-parameter scalarization `f_1 + α f_2`. -/
theorem bi_objective_anchored_countable_exceptional (f : Fin 2 → U → WithTop ℝ)
    (hdom : (domain f).Nonempty) :
    ∃ E : Set ℝ, E ⊆ Ioi (0 : ℝ) ∧ E.Countable ∧
      ∀ α ∈ Ioi (0 : ℝ) \ E,
        (∀ u₁ ∈ anchoredMinimizers (f 0) (fun _ : Unit ↦ f 1) (fun _ ↦ α),
          ∀ u₂ ∈ anchoredMinimizers (f 0) (fun _ : Unit ↦ f 1) (fun _ ↦ α),
            objectiveVec f u₁ = objectiveVec f u₂) ∧
        (⊥ < anchoredValueFun (f 0) (fun _ : Unit ↦ f 1) (fun _ ↦ α) →
          ∃ y : Fin 2 → EReal,
            ∀ u : ℕ → U, IsAnchoredMinSeq (f 0) (fun _ : Unit ↦ f 1) (fun _ ↦ α) u →
              ∀ i : Fin 2, Tendsto (fun k ↦ withTopToEReal (f i (u k))) atTop (nhds (y i))) := by
  have hdom' : (anchoredDomain (f 0) (fun _ : Unit ↦ f 1)).Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hdom
    exact ⟨u₀, hu₀ 0, fun _ ↦ hu₀ 1⟩
  obtain ⟨E, hE_sub, hE_count, hE_prop⟩ := countable_exceptional_one_param (f 0) (f 1) hdom'
  refine ⟨E, hE_sub, hE_count, fun α hα ↦ ?_⟩
  let G : Unit → U → WithTop ℝ := fun _ ↦ f 1
  refine ⟨?_, ?_⟩
  · intro u₁ hu₁ u₂ hu₂
    have hV_gt : ⊥ < anchoredValueFun (f 0) G (fun _ ↦ α) := by
      rw [← hu₁]
      exact bot_lt_iff_ne_bot.mpr (withTopToEReal_ne_bot _)
    obtain ⟨-, -, h1_eq⟩ := hE_prop α hα hV_gt
    have hf1 : f 1 u₁ = f 1 u₂ := h1_eq u₁ hu₁ u₂ hu₂
    have hobj_eq : withTopToEReal (anchoredObj (f 0) G (fun _ ↦ α) u₁) =
        withTopToEReal (anchoredObj (f 0) G (fun _ ↦ α) u₂) := hu₁.trans hu₂.symm
    rw [withTopToEReal_inj] at hobj_eq
    have hV_lt : anchoredValueFun (f 0) G (fun _ ↦ α) < ⊤ :=
      anchoredValueFun_lt_top_of_nonempty hdom' (fun _ ↦ α)
    have hne_top₁ : anchoredObj (f 0) G (fun _ ↦ α) u₁ ≠ ⊤ := by
      intro htop
      rw [mem_anchoredMinimizers_iff, htop, withTopToEReal_top] at hu₁
      exact hV_lt.ne hu₁.symm
    have hu₁_dom : u₁ ∈ anchoredDomain (f 0) G := by
      by_contra hndom
      exact hne_top₁ (anchoredObj_eq_top_of_notMem_anchoredDomain hndom)
    have hu₂_dom : u₂ ∈ anchoredDomain (f 0) G := by
      by_contra hndom
      apply (hobj_eq ▸ hne_top₁)
      exact anchoredObj_eq_top_of_notMem_anchoredDomain hndom
    rw [anchoredObj_coe_of_mem_anchoredDomain hu₁_dom,
      anchoredObj_coe_of_mem_anchoredDomain hu₂_dom, WithTop.coe_inj] at hobj_eq
    simp only [Fintype.univ_punit, Finset.sum_singleton, G] at hobj_eq
    have hf0 : f 0 u₁ = f 0 u₂ := by
      cases h0₁ : f 0 u₁ with
      | top => exact absurd h0₁ hu₁_dom.1
      | coe r0₁ =>
        cases h0₂ : f 0 u₂ with
        | top => exact absurd h0₂ hu₂_dom.1
        | coe r0₂ =>
          rw [h0₁, h0₂, WithTop.untopD_coe, WithTop.untopD_coe, hf1] at hobj_eq
          have : r0₁ = r0₂ := by linarith
          simp [this]
    ext i
    fin_cases i
    · exact hf0
    · exact hf1
  · intro hV_gt
    obtain ⟨g₁, hg₁_lim, -⟩ := hE_prop α hα hV_gt
    have hV_lt : anchoredValueFun (f 0) G (fun _ ↦ α) < ⊤ :=
      anchoredValueFun_lt_top_of_nonempty hdom' (fun _ ↦ α)
    set v : ℝ := (anchoredValueFun (f 0) G (fun _ ↦ α)).toReal
    have hv_eq : anchoredValueFun (f 0) G (fun _ ↦ α) = (v : EReal) :=
      (EReal.coe_toReal hV_lt.ne hV_gt.ne').symm
    refine ⟨![((v - α * g₁ : ℝ) : EReal), (g₁ : EReal)], fun u hu i ↦ ?_⟩
    have hG_lim := hg₁_lim u hu
    obtain ⟨hG_fin, hG_real⟩ := tendsto_withTopToEReal_coe_iff.mp hG_lim
    have hobj_lim : Tendsto (fun k ↦ withTopToEReal (anchoredObj (f 0) G (fun _ ↦ α) (u k)))
        atTop (nhds (v : EReal)) := hv_eq ▸ hu
    obtain ⟨hobj_fin, hobj_real⟩ := tendsto_withTopToEReal_coe_iff.mp hobj_lim
    fin_cases i
    · change Tendsto (fun k ↦ withTopToEReal (f 0 (u k))) atTop (nhds ((v - α * g₁ : ℝ) : EReal))
      rw [tendsto_withTopToEReal_coe_iff]
      have hf0_fin : ∀ᶠ k in atTop, f 0 (u k) ≠ ⊤ := by
        filter_upwards [hobj_fin] with k hk htop
        apply hk
        rw [anchoredObj_def, htop, WithTop.top_add]
      refine ⟨hf0_fin, ?_⟩
      have heq_real : ∀ᶠ k in atTop,
          (f 0 (u k)).untopD 0 =
            (anchoredObj (f 0) G (fun _ ↦ α) (u k)).untopD 0 - α * (f 1 (u k)).untopD 0 := by
        filter_upwards [hf0_fin, hG_fin] with k hk0 hk1
        have hdom_k : u k ∈ anchoredDomain (f 0) G := ⟨hk0, fun _ ↦ hk1⟩
        rw [anchoredObj_coe_of_mem_anchoredDomain hdom_k, WithTop.untopD_coe]
        simp only [Fintype.univ_punit, Finset.sum_singleton, G]
        ring
      refine Tendsto.congr' (EventuallyEq.symm heq_real) ?_
      exact hobj_real.sub (hG_real.const_mul α)
    · change Tendsto (fun k ↦ withTopToEReal (f 1 (u k))) atTop (nhds (g₁ : EReal))
      exact hG_lim

/-- **Corollary 3.3 on `Δ_2^∘`**: for `N = 2`, the exceptional set of
weights `λ ∈ Δ_2^∘` for which either Theorem 3.1 or Theorem 3.2 may fail is at most countable. -/
theorem bi_objective_countable_exceptional (f : Fin 2 → U → WithTop ℝ)
    (hdom : (domain f).Nonempty) :
    ∃ EΔ : Set (Fin 2 → ℝ), EΔ ⊆ openSimplex 2 ∧ EΔ.Countable ∧
      ∀ lam ∈ openSimplex 2 \ EΔ,
        (∀ u₁ ∈ minimizers f lam, ∀ u₂ ∈ minimizers f lam, objectiveVec f u₁ = objectiveVec f u₂) ∧
        (⊥ < valueFun f lam →
          ∃ y : Fin 2 → EReal,
            ∀ u : ℕ → U, IsMinimizingSeq f lam u →
              ∀ i : Fin 2, Tendsto (fun k ↦ withTopToEReal (f i (u k))) atTop (nhds (y i))) := by
  obtain ⟨E, hE_sub, hE_count, hE_prop⟩ := bi_objective_anchored_countable_exceptional f hdom
  let φ : ℝ → Fin 2 → ℝ := fun α ↦ ![(1 + α)⁻¹, α / (1 + α)]
  let EΔ : Set (Fin 2 → ℝ) := φ '' E
  refine ⟨EΔ, ?_, hE_count.image φ, ?_⟩
  · rintro _ ⟨α, hα, rfl⟩
    have hα_pos : 0 < α := hE_sub hα
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact inv_pos.mpr (by linarith)
      · exact div_pos hα_pos (by linarith)
    · simp only [φ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hne : (1 + α : ℝ) ≠ 0 := by linarith
      field_simp [hne]
  · intro lam ⟨hlam_simplex, hlam_notE⟩
    let α : ℝ := lam 1 / lam 0
    have hα_pos : 0 < α := div_pos (hlam_simplex.1 1) (hlam_simplex.1 0)
    have hlam_eq_φ : φ α = lam := by
      have hsum : lam 0 + lam 1 = 1 := by simpa [Fin.sum_univ_two] using hlam_simplex.2
      have h0_ne : lam 0 ≠ 0 := (hlam_simplex.1 0).ne'
      have h1α : 1 + α = (lam 0)⁻¹ := by
        dsimp [α]
        field_simp [h0_ne]
        linarith
      ext i
      fin_cases i
      · dsimp only [φ]
        change (1 + α)⁻¹ = lam 0
        rw [h1α, inv_inv]
      · dsimp only [φ, α]
        change (lam 1 / lam 0) / (1 + lam 1 / lam 0) = lam 1
        calc
          (lam 1 / lam 0) / (1 + lam 1 / lam 0) = lam 1 / (lam 0 + lam 1) := by
            field_simp [h0_ne]
          _ = lam 1 := by rw [hsum, div_one]
    have hα_notE : α ∉ E := fun hαE ↦ hlam_notE ⟨α, hαE, hlam_eq_φ⟩
    obtain ⟨hmin_prop, hseq_prop⟩ := hE_prop α ⟨hα_pos, hα_notE⟩
    have hred := reduction_to_anchored f hlam_simplex 0
    -- Identify `{i : Fin 2 // i ≠ 0} → ℝ` with `Unit → ℝ` via `⟨1, _⟩`
    let idx1 : {i : Fin 2 // i ≠ 0} := ⟨1, by decide⟩
    have h_obj_eq : ∀ u, anchoredWeightedSum f 0 (fun j ↦ lam j.1 / lam 0) u =
        anchoredObj (f 0) (fun _ : Unit ↦ f 1) (fun _ ↦ α) u := fun u ↦ by
      rw [anchoredWeightedSum_def, anchoredObj_def, anchoredObj_def]
      simp only [Fintype.univ_punit, Finset.sum_singleton]
      have huniv : (Finset.univ : Finset {i : Fin 2 // i ≠ 0}) = {idx1} := by
        ext ⟨i, hi⟩
        rcases i with ⟨_ | _ | i, hlt⟩
        · exact absurd rfl hi
        · simp [idx1]
        · omega
      rw [huniv, Finset.sum_singleton]
    have h_val_eq : anchoredValueFun (f 0) (fun j : {i : Fin 2 // i ≠ 0} ↦ f j.1)
        (fun j ↦ lam j.1 / lam 0) =
        anchoredValueFun (f 0) (fun _ : Unit ↦ f 1) (fun _ ↦ α) :=
      iInf_congr fun u ↦ congrArg withTopToEReal (h_obj_eq u)
    have h_min_eq : anchoredMinimizers (f 0) (fun j : {i : Fin 2 // i ≠ 0} ↦ f j.1)
        (fun j ↦ lam j.1 / lam 0) =
        anchoredMinimizers (f 0) (fun _ : Unit ↦ f 1) (fun _ ↦ α) := by
      ext u
      rw [mem_anchoredMinimizers_iff, mem_anchoredMinimizers_iff, h_val_eq]
      have hobj_u : anchoredObj (f 0) (fun j : {i : Fin 2 // i ≠ 0} ↦ f j.1)
          (fun j ↦ lam j.1 / lam 0) u =
          anchoredObj (f 0) (fun _ : Unit ↦ f 1) (fun _ ↦ α) u := h_obj_eq u
      rw [hobj_u]
    refine ⟨?_, ?_⟩
    · intro u₁ hu₁ u₂ hu₂
      have hu₁' : u₁ ∈ anchoredMinimizers (f 0) (fun _ : Unit ↦ f 1) (fun _ ↦ α) :=
        h_min_eq ▸ (hred.1 ▸ hu₁)
      have hu₂' : u₂ ∈ anchoredMinimizers (f 0) (fun _ : Unit ↦ f 1) (fun _ ↦ α) :=
        h_min_eq ▸ (hred.1 ▸ hu₂)
      exact hmin_prop u₁ hu₁' u₂ hu₂'
    · intro hV_gt
      have h0_pos : 0 < lam 0 := hlam_simplex.1 0
      have hval_rel : valueFun f lam =
          (lam 0 : EReal) * anchoredValueFun (f 0) (fun _ : Unit ↦ f 1) (fun _ ↦ α) := by
        rw [← h_val_eq, valueFun_def, anchoredValueFun_def]
        simp_rw [weightedSum_eq_posSMul_anchored f lam 0 h0_pos.ne', withTopToEReal_posSMul h0_pos,
          ← erealMulPosOrderIso_apply h0_pos]
        exact ((erealMulPosOrderIso h0_pos).map_iInf _).symm
      have hV_anc_gt : ⊥ < anchoredValueFun (f 0) (fun _ : Unit ↦ f 1) (fun _ ↦ α) := by
        by_contra hle
        rw [not_lt, le_bot_iff] at hle
        rw [hval_rel, hle, EReal.coe_mul_bot_of_pos h0_pos] at hV_gt
        exact lt_irrefl ⊥ hV_gt
      obtain ⟨y, hy⟩ := hseq_prop hV_anc_gt
      refine ⟨y, fun u hu i ↦ ?_⟩
      have hu' : IsAnchoredMinSeq (f 0) (fun _ : Unit ↦ f 1) (fun _ ↦ α) u := by
        have h1 := (hred.2 u).mp hu
        rw [isAnchoredMinSeq_iff] at h1 ⊢
        simp_rw [← h_obj_eq]
        rw [← h_val_eq]
        exact h1
      exact hy u hu' i

end GenericUniqueness

/-! ### Subsection 3.1: Geometric interpretation in the objective space -/

section GeometricInterpretation

variable {U : Type*} {N : ℕ}

/-- Real-valued objective evaluation `u ↦ (f_1(u), ..., f_N(u))` on `dom f` via
`WithTop.untopD 0` (intended for `u ∈ domain f`). -/
def domObjectiveVec (f : Fin N → U → WithTop ℝ) (u : U) : Fin N → ℝ :=
  fun i ↦ (f i u).untopD 0

/-- Attainable objective set `Y = f(dom f) ⊂ ℝ^N` (`main.tex:198-203`). -/
def attainableSet (f : Fin N → U → WithTop ℝ) : Set (Fin N → ℝ) :=
  {y | ∃ u ∈ domain f, ∀ i, f i u = (y i : WithTop ℝ)}

theorem mem_attainableSet_iff {f : Fin N → U → WithTop ℝ} {y : Fin N → ℝ} :
    y ∈ attainableSet f ↔ ∃ u ∈ domain f, ∀ i, f i u = (y i : WithTop ℝ) := Iff.rfl

theorem attainableSet_eq_image (f : Fin N → U → WithTop ℝ) :
    attainableSet f = domObjectiveVec f '' domain f := by
  ext y
  constructor
  · rintro ⟨u, hu, hy⟩
    refine ⟨u, hu, ?_⟩
    ext i
    simp [domObjectiveVec, hy i]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, hu, fun i ↦ ?_⟩
    cases h : f i u with
    | top => exact absurd h (hu i)
    | coe r => simp [domObjectiveVec, h]

theorem weightedSum_eq_top_of_notMem_domain {f : Fin N → U → WithTop ℝ}
    (lam : Fin N → ℝ) {u : U} (hu : u ∉ domain f) :
    weightedSum f lam u = ⊤ := by
  simp only [mem_domain_iff, not_forall, not_ne_iff] at hu
  obtain ⟨i, hi⟩ := hu
  rw [weightedSum_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hi,
    posSMulWithTop_top (lam i), WithTop.top_add]

theorem minimizers_subset_domain {f : Fin N → U → WithTop ℝ} (hdom : (domain f).Nonempty)
    (lam : Fin N → ℝ) : minimizers f lam ⊆ domain f := by
  intro u hu
  by_contra hndom
  have hV_lt : valueFun f lam < ⊤ := valueFun_lt_top_of_domain_nonempty hdom lam
  rw [mem_minimizers_iff, weightedSum_eq_top_of_notMem_domain lam hndom, withTopToEReal_top] at hu
  exact hV_lt.ne hu.symm

/-- Value function identity `V(λ) = inf_{u ∈ U} λ · f(u) = inf_{y ∈ Y} λ · y`
(`main.tex:464-467`): infeasible points `u ∈ U \ dom f` evaluate to `+∞` and do not affect
the infimum. -/
theorem valueFun_eq_iInf_attainableSet (f : Fin N → U → WithTop ℝ) (lam : Fin N → ℝ) :
    valueFun f lam = ⨅ y : attainableSet f, ((∑ i, lam i * y.1 i : ℝ) : EReal) := by
  apply le_antisymm
  · refine le_iInf fun ⟨y, u, hu_dom, hy⟩ ↦ ?_
    have hsum : weightedSum f lam u = ((∑ i, lam i * y i : ℝ) : WithTop ℝ) := by
      rw [weightedSum_coe_of_mem_domain hu_dom]
      simp [hy]
    calc
      valueFun f lam ≤ withTopToEReal (weightedSum f lam u) := iInf_le _ u
      _ = ((∑ i, lam i * y i : ℝ) : EReal) := by rw [hsum, withTopToEReal_coe]
  · refine le_iInf fun u ↦ ?_
    by_cases hu : u ∈ domain f
    · have hy_mem : domObjectiveVec f u ∈ attainableSet f := by
        rw [attainableSet_eq_image]
        exact ⟨u, hu, rfl⟩
      have hsum : withTopToEReal (weightedSum f lam u) =
          ((∑ i, lam i * domObjectiveVec f u i : ℝ) : EReal) := by
        rw [weightedSum_coe_of_mem_domain hu, withTopToEReal_coe]
        rfl
      rw [hsum]
      exact iInf_le (fun y : attainableSet f ↦ ((∑ i, lam i * y.1 i : ℝ) : EReal))
        ⟨domObjectiveVec f u, hy_mem⟩
    · rw [weightedSum_eq_top_of_notMem_domain lam hu, withTopToEReal_top]
      exact le_top

/-- Exposed objective set `Y_λ = f(M_λ) ⊆ Y ⊂ ℝ^N` selected by the scalarization `H_λ`
(`main.tex:468-478`). -/
noncomputable def exposedSet (f : Fin N → U → WithTop ℝ) (lam : Fin N → ℝ) :
    Set (Fin N → ℝ) :=
  {y | ∃ u ∈ minimizers f lam, ∀ i, f i u = (y i : WithTop ℝ)}

theorem mem_exposedSet_iff {f : Fin N → U → WithTop ℝ} {lam : Fin N → ℝ} {y : Fin N → ℝ} :
    y ∈ exposedSet f lam ↔ ∃ u ∈ minimizers f lam, ∀ i, f i u = (y i : WithTop ℝ) := Iff.rfl

theorem exposedSet_eq_image {f : Fin N → U → WithTop ℝ} (hdom : (domain f).Nonempty)
    (lam : Fin N → ℝ) :
    exposedSet f lam = domObjectiveVec f '' minimizers f lam := by
  ext y
  constructor
  · rintro ⟨u, hu, hy⟩
    refine ⟨u, hu, ?_⟩
    ext i
    simp [domObjectiveVec, hy i]
  · rintro ⟨u, hu, rfl⟩
    have hu_dom : u ∈ domain f := minimizers_subset_domain hdom lam hu
    refine ⟨u, hu, fun i ↦ ?_⟩
    cases h : f i u with
    | top => exact absurd h (hu_dom i)
    | coe r => simp [domObjectiveVec, h]

/-- Identity `Y_λ = {y ∈ Y | λ · y = V(λ)}` (`main.tex:470-478`). -/
theorem exposedSet_eq_inter (f : Fin N → U → WithTop ℝ) (lam : Fin N → ℝ) :
    exposedSet f lam =
      {y ∈ attainableSet f | ((∑ i, lam i * y i : ℝ) : EReal) = valueFun f lam} := by
  ext y
  simp only [mem_exposedSet_iff, mem_minimizers_iff, mem_ofPred_eq, mem_attainableSet_iff]
  constructor
  · rintro ⟨u, hu, hy⟩
    have hu_dom : u ∈ domain f := fun i htop ↦ by simp [hy i] at htop
    have hsum : withTopToEReal (weightedSum f lam u) = ((∑ i, lam i * y i : ℝ) : EReal) := by
      rw [weightedSum_coe_of_mem_domain hu_dom, withTopToEReal_coe]
      simp [hy]
    exact ⟨⟨u, hu_dom, hy⟩, hsum.symm.trans hu⟩
  · rintro ⟨⟨u, hu_dom, hy⟩, hdot⟩
    have hsum : withTopToEReal (weightedSum f lam u) = ((∑ i, lam i * y i : ℝ) : EReal) := by
      rw [weightedSum_coe_of_mem_domain hu_dom, withTopToEReal_coe]
      simp [hy]
    exact ⟨u, hsum.trans hdot, hy⟩

/-- **Remark 3**: for almost every `λ ∈ Δ_N^∘`, the
exposed set `Y_λ` contains at most one point (`main.tex:481-485`). -/
theorem exposedSet_subsingleton_ae (hN : 2 ≤ N) (f : Fin N → U → WithTop ℝ)
    (hdom : (domain f).Nonempty) :
    ∀ᵐ lam ∂(hausdorffMeasure (N - 1 : ℕ)).restrict (openSimplex N),
      (exposedSet f lam).Subsingleton := by
  filter_upwards [objective_invariance_minimizers hN f hdom] with lam hlam
  rintro y₁ ⟨u₁, hu₁, hy₁⟩ y₂ ⟨u₂, hu₂, hy₂⟩
  have hobj := hlam u₁ hu₁ u₂ hu₂
  ext i
  have hi : f i u₁ = f i u₂ := congrFun hobj i
  rw [hy₁ i, hy₂ i, WithTop.coe_inj] at hi
  exact hi

/-- **Remark 4 (Relation with classical efficiency notions)**:
for an extended-real multi-objective problem `f : Fin N → U → WithTop ℝ` with
`(domain f).Nonempty` and `λ ∈ Δ_N^∘`, every minimizer `u ∈ M_λ` lies in `domain f` and is
Pareto efficient on `domain f` (`main.tex:205-216, 488-494`). -/
theorem isEfficient_of_mem_minimizers (f : Fin N → U → WithTop ℝ)
    (hdom : (domain f).Nonempty) {lam : Fin N → ℝ} (hlam : lam ∈ openSimplex N) {u : U}
    (hu : u ∈ minimizers f lam) :
    IsEfficient (domain f) (objectiveVec f) u := by
  have hu_dom : u ∈ domain f := minimizers_subset_domain hdom lam hu
  have h_eff : IsEfficient (domain f) (domObjectiveVec f) u := by
    refine isEfficient_of_isMinOn_weightedObj hu_dom hlam.1 fun v hv ↦ ?_
    have hle : withTopToEReal (weightedSum f lam u) ≤ withTopToEReal (weightedSum f lam v) := by
      rw [mem_minimizers_iff.mp hu]
      exact iInf_le _ v
    rw [weightedSum_coe_of_mem_domain hu_dom, weightedSum_coe_of_mem_domain hv,
      withTopToEReal_coe, withTopToEReal_coe, EReal.coe_le_coe_iff] at hle
    simpa [weightedObj_apply, domObjectiveVec, smul_eq_mul] using hle
  refine ⟨hu_dom, fun v hv hlt ↦ ?_⟩
  apply h_eff.not_lt hv
  rw [Pi.lt_def] at hlt ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hi : f i v ≤ f i u := hlt.1 i
    cases h1 : f i v with
    | top => exact absurd h1 (hv i)
    | coe r1 =>
      cases h2 : f i u with
      | top => exact absurd h2 (hu_dom i)
      | coe r2 =>
        rw [h1, h2, WithTop.coe_le_coe] at hi
        simpa [domObjectiveVec, h1, h2] using hi
  · obtain ⟨i₀, hi₀⟩ := hlt.2
    refine ⟨i₀, ?_⟩
    have hi₀' : f i₀ v < f i₀ u := hi₀
    cases h1 : f i₀ v with
    | top => exact absurd h1 (hv i₀)
    | coe r1 =>
      cases h2 : f i₀ u with
      | top => exact absurd h2 (hu_dom i₀)
      | coe r2 =>
        rw [h1, h2, WithTop.coe_lt_coe] at hi₀'
        simpa [domObjectiveVec, h1, h2] using hi₀'

/-- **Remark 4 (Nondominance of exposed objective vectors)**:
for `λ ∈ Δ_N^∘`, every exposed vector `y ∈ Y_λ` is nondominated in `Y = attainableSet f`
(`main.tex:205-216, 491`). -/
theorem nondominated_of_mem_exposedSet (f : Fin N → U → WithTop ℝ)
    {lam : Fin N → ℝ} (hlam : lam ∈ openSimplex N) {y : Fin N → ℝ}
    (hy : y ∈ exposedSet f lam) {z : Fin N → ℝ} (hz : z ∈ attainableSet f)
    (hle : ∀ i, z i ≤ y i) : z = y := by
  rw [exposedSet_eq_inter] at hy
  by_contra hne
  have hex : ∃ i₀ : Fin N, z i₀ < y i₀ := by
    by_contra hall
    push Not at hall
    exact hne (funext fun i ↦ le_antisymm (hle i) (hall i))
  obtain ⟨i₀, hi₀⟩ := hex
  have hdot_lt : ∑ i, lam i * z i < ∑ i, lam i * y i := by
    refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hlam.1 i).le) ?_
    exact ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hi₀ (hlam.1 i₀)⟩
  have hVz_le : valueFun f lam ≤ ((∑ i, lam i * z i : ℝ) : EReal) := by
    rw [valueFun_eq_iInf_attainableSet]
    exact iInf_le (fun w : attainableSet f ↦ ((∑ i, lam i * w.1 i : ℝ) : EReal)) ⟨z, hz⟩
  rw [← hy.2, EReal.coe_le_coe_iff] at hVz_le
  linarith

end GeometricInterpretation

/-! ### Subsection 3.2: Asymptotically exposed objective vectors -/

section AsymptoticallyExposed

variable {U : Type*} {N : ℕ}

/-- Real attainable objective set `Y = f(U) ⊆ ℝ^N` in the finite-valued setting. -/
def realAttainableSet (fReal : U → Fin N → ℝ) : Set (Fin N → ℝ) :=
  Set.range fReal

/-- **Definition 1 (Asymptotically exposed objective vectors)**: for `λ ∈ Δ_N^∘`, `AExp_λ(Y)` is
the set of `y ∈ ℝ^N` reached as limits
of sequences `(y_k)_{k ∈ ℕ} ⊆ Y` satisfying `λ · y_k → V(λ)`. -/
def asymptoticallyExposed (fReal : U → Fin N → ℝ) (lam : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {y | ∃ ySeq : ℕ → Fin N → ℝ,
    (∀ k, ySeq k ∈ realAttainableSet fReal) ∧
    Tendsto ySeq atTop (nhds y) ∧
    Tendsto (fun k ↦ ((∑ i, lam i * ySeq k i : ℝ) : EReal)) atTop
      (nhds (valueFun (fun i u ↦ (fReal u i : WithTop ℝ)) lam))}

/-- **Proposition 3.4 (Asymptotic exposure and the closure of `Y`)**: for `Y ⊆ ℝ^N` and every `λ
∈ Δ_N^∘`,
`AExp_λ(Y) = {y ∈ closure Y | λ · y = V(λ)}`. -/
theorem asymptoticallyExposed_eq_closure_inter (fReal : U → Fin N → ℝ) (lam : Fin N → ℝ) :
    asymptoticallyExposed fReal lam =
      {y ∈ closure (realAttainableSet fReal) |
        ((∑ i, lam i * y i : ℝ) : EReal) =
          valueFun (fun i u ↦ (fReal u i : WithTop ℝ)) lam} := by
  ext y
  simp only [asymptoticallyExposed, mem_ofPred_eq]
  constructor
  · rintro ⟨ySeq, hySeq_mem, hySeq_lim, hdot_lim⟩
    have hy_clos : y ∈ closure (realAttainableSet fReal) :=
      mem_closure_of_tendsto hySeq_lim (Eventually.of_forall hySeq_mem)
    have hcont : Continuous (fun z : Fin N → ℝ ↦ ((∑ i, lam i * z i : ℝ) : EReal)) :=
      EReal.continuous_coe_iff.mpr
        (by fun_prop : Continuous (fun z : Fin N → ℝ ↦ ∑ i, lam i * z i))
    have hdot_y : Tendsto (fun k ↦ ((∑ i, lam i * ySeq k i : ℝ) : EReal)) atTop
        (nhds ((∑ i, lam i * y i : ℝ) : EReal)) :=
      (hcont.tendsto y).comp hySeq_lim
    exact ⟨hy_clos, tendsto_nhds_unique hdot_y hdot_lim⟩
  · rintro ⟨hy_clos, hdot_eq⟩
    obtain ⟨ySeq, hySeq_mem, hySeq_lim⟩ := mem_closure_iff_seq_limit.mp hy_clos
    refine ⟨ySeq, hySeq_mem, hySeq_lim, ?_⟩
    rw [← hdot_eq]
    have hcont : Continuous (fun z : Fin N → ℝ ↦ ((∑ i, lam i * z i : ℝ) : EReal)) :=
      EReal.continuous_coe_iff.mpr
        (by fun_prop : Continuous (fun z : Fin N → ℝ ↦ ∑ i, lam i * z i))
    exact (hcont.tendsto y).comp hySeq_lim

/-- **Corollary 3.5 (Generic uniqueness of asymptotically exposed objective vectors)**: assuming
`Y ⊆ ℝ^N` (`[Nonempty U]`, `2 ≤ N`), for almost every
`λ ∈ Δ_N^∘` with `V(λ) > -∞`, `AExp_λ(Y)` contains at most one point. -/
theorem asymptoticallyExposed_unique_ae (hN : 2 ≤ N) [Nonempty U] (fReal : U → Fin N → ℝ) :
    ∀ᵐ lam ∂(hausdorffMeasure (N - 1 : ℕ)).restrict (openSimplex N),
      ⊥ < valueFun (fun i u ↦ (fReal u i : WithTop ℝ)) lam →
        (asymptoticallyExposed fReal lam).Subsingleton := by
  let f : Fin N → U → WithTop ℝ := fun i u ↦ (fReal u i : WithTop ℝ)
  have hdom : (domain f).Nonempty := ⟨Classical.arbitrary U, fun i ↦ WithTop.coe_ne_top⟩
  filter_upwards [objective_invariance_min_seq hN f hdom] with lam hlam hV_gt
  intro y hy z hz
  obtain ⟨ySeq, hySeq_mem, hySeq_lim, hy_dot⟩ := hy
  obtain ⟨zSeq, hzSeq_mem, hzSeq_lim, hz_dot⟩ := hz
  choose u hu using hySeq_mem
  choose v hv using hzSeq_mem
  have hu_min : IsMinimizingSeq f lam u := by
    rw [isMinimizingSeq_iff]
    dsimp only [f]
    simp only [weightedSum_def, hu, posSMulWithTop_coe, ← WithTop.coe_sum, withTopToEReal_coe]
    exact hy_dot
  have hv_min : IsMinimizingSeq f lam v := by
    rw [isMinimizingSeq_iff]
    dsimp only [f]
    simp only [weightedSum_def, hv, posSMulWithTop_coe, ← WithTop.coe_sum, withTopToEReal_coe]
    exact hz_dot
  obtain ⟨w, hw⟩ := hlam hV_gt
  ext i
  have hu' : (fun k ↦ fReal (u k) i) = (fun k ↦ ySeq k i) := funext fun k ↦ congrFun (hu k) i
  have hv' : (fun k ↦ fReal (v k) i) = (fun k ↦ zSeq k i) := funext fun k ↦ congrFun (hv k) i
  have hyi : Tendsto (fun k ↦ (fReal (u k) i : EReal)) atTop (nhds (y i : EReal)) := by
    have hcont : Continuous (fun r : ℝ ↦ (r : EReal)) := EReal.continuous_coe_iff.mpr continuous_id
    have h1 : Tendsto (fun k ↦ (ySeq k i : EReal)) atTop (nhds (y i : EReal)) :=
      (hcont.tendsto (y i)).comp (((continuous_apply i).tendsto y).comp hySeq_lim)
    exact h1.congr' (Eventually.of_forall fun k ↦
      congrArg (fun r : ℝ ↦ (r : EReal)) (congrFun (hu k) i).symm)
  have hzi : Tendsto (fun k ↦ (fReal (v k) i : EReal)) atTop (nhds (z i : EReal)) := by
    have hcont : Continuous (fun r : ℝ ↦ (r : EReal)) := EReal.continuous_coe_iff.mpr continuous_id
    have h1 : Tendsto (fun k ↦ (zSeq k i : EReal)) atTop (nhds (z i : EReal)) :=
      (hcont.tendsto (z i)).comp (((continuous_apply i).tendsto z).comp hzSeq_lim)
    exact h1.congr' (Eventually.of_forall fun k ↦
      congrArg (fun r : ℝ ↦ (r : EReal)) (congrFun (hv k) i).symm)
  have hwu : Tendsto (fun k ↦ (fReal (u k) i : EReal)) atTop (nhds (w i)) := by
    simpa only [f, withTopToEReal_coe] using hw u hu_min i
  have hwv : Tendsto (fun k ↦ (fReal (v k) i : EReal)) atTop (nhds (w i)) := by
    simpa only [f, withTopToEReal_coe] using hw v hv_min i
  have heq_y : (y i : EReal) = w i := tendsto_nhds_unique hyi hwu
  have heq_z : (z i : EReal) = w i := tendsto_nhds_unique hzi hwv
  exact EReal.coe_eq_coe_iff.mp (heq_y.trans heq_z.symm)

/-- **Remark 6 (Asymptotic exposure and nondominance)**:
every `y ∈ AExp_λ(Y)` (for `λ ∈ Δ_N^∘`) is nondominated in `closure Y`. -/
theorem nondominated_of_mem_asymptoticallyExposed (fReal : U → Fin N → ℝ) {lam : Fin N → ℝ}
    (hlam : lam ∈ openSimplex N) {y : Fin N → ℝ} (hy : y ∈ asymptoticallyExposed fReal lam)
    {z : Fin N → ℝ} (hz : z ∈ closure (realAttainableSet fReal)) (hle : ∀ i, z i ≤ y i) :
    z = y := by
  rw [asymptoticallyExposed_eq_closure_inter] at hy
  by_contra hne
  have hex : ∃ i₀ : Fin N, z i₀ < y i₀ := by
    by_contra hall
    push Not at hall
    apply hne
    ext i
    exact le_antisymm (hle i) (hall i)
  obtain ⟨i₀, hi₀⟩ := hex
  have hdot_lt : ∑ i, lam i * z i < ∑ i, lam i * y i := by
    refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hlam.1 i).le) ?_
    exact ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left hi₀ (hlam.1 i₀)⟩
  have hVz_le : valueFun (fun i u ↦ (fReal u i : WithTop ℝ)) lam ≤
      ((∑ i, lam i * z i : ℝ) : EReal) := by
    obtain ⟨zSeq, hzSeq_mem, hzSeq_lim⟩ := mem_closure_iff_seq_limit.mp hz
    have hcont : Continuous (fun w : Fin N → ℝ ↦ ((∑ i, lam i * w i : ℝ) : EReal)) :=
      EReal.continuous_coe_iff.mpr
        (by fun_prop : Continuous (fun w : Fin N → ℝ ↦ ∑ i, lam i * w i))
    have hlim : Tendsto (fun k ↦ ((∑ i, lam i * zSeq k i : ℝ) : EReal)) atTop
        (nhds ((∑ i, lam i * z i : ℝ) : EReal)) := (hcont.tendsto z).comp hzSeq_lim
    refine ge_of_tendsto' hlim fun k ↦ ?_
    obtain ⟨u, hu⟩ := hzSeq_mem k
    calc
      valueFun (fun i w ↦ (fReal w i : WithTop ℝ)) lam
        ≤ withTopToEReal (weightedSum (fun i w ↦ (fReal w i : WithTop ℝ)) lam u) := iInf_le _ u
      _ = ((∑ i, lam i * zSeq k i : ℝ) : EReal) := by
        simp only [weightedSum_def, hu, posSMulWithTop_coe, ← WithTop.coe_sum, withTopToEReal_coe]
  rw [← hy.2, EReal.coe_le_coe_iff] at hVz_le
  linarith

end AsymptoticallyExposed

/-! ### Intended-domain non-vacuity witness -/

section NonVacuity

/-- Concrete non-degenerate bi-objective witness (`U = ℝ`, `N = 2`, `f(u) = (u^2, (u - 1)^2)`):
verifies that all standing and main-theorem hypotheses are jointly inhabited on a genuine
continuous multi-objective problem, and at `λ = (1/2, 1/2) ∈ Δ_2^∘`, the exposed and
asymptotically exposed sets reduce to the singleton `{(1/4, 1/4)}`. -/
theorem intended_domain_witness_nonvacuous :
    let fReal : ℝ → Fin 2 → ℝ := fun u ↦ ![u ^ 2, (u - 1) ^ 2]
    let f : Fin 2 → ℝ → WithTop ℝ := fun i u ↦ (fReal u i : WithTop ℝ)
    let lam : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    (domain f).Nonempty ∧
      lam ∈ openSimplex 2 ∧
      ⊥ < valueFun f lam ∧
      (exposedSet f lam).Subsingleton ∧
      (asymptoticallyExposed fReal lam).Subsingleton ∧
      ![(1 / 4 : ℝ), 1 / 4] ∈ asymptoticallyExposed fReal lam := by
  intro fReal f lam
  have hdom : (domain f).Nonempty := ⟨0, fun i ↦ WithTop.coe_ne_top⟩
  have hlam : lam ∈ openSimplex 2 := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [lam]
    · norm_num [Fin.sum_univ_two, lam]
  have hlower : ∀ u : ℝ, (1 / 4 : ℝ) ≤ (1 / 2) * u ^ 2 + (1 / 2) * (u - 1) ^ 2 := fun u ↦ by
    nlinarith [sq_nonneg (u - 1 / 2)]
  have hval : valueFun f lam = ((1 / 4 : ℝ) : EReal) := by
    apply le_antisymm
    · calc
        valueFun f lam ≤ withTopToEReal (weightedSum f lam (1 / 2)) := iInf_le _ (1 / 2)
        _ = ((1 / 4 : ℝ) : EReal) := by
          simp only [weightedSum_def, f, fReal, lam, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, posSMulWithTop_coe, ← WithTop.coe_add, withTopToEReal_coe]
          norm_num
    · refine le_iInf fun u ↦ ?_
      simp only [weightedSum_def, f, fReal, lam, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, posSMulWithTop_coe, ← WithTop.coe_add, withTopToEReal_coe,
        EReal.coe_le_coe_iff]
      exact hlower u
  have hV_gt : ⊥ < valueFun f lam := by
    rw [hval]
    exact EReal.bot_lt_coe _
  have hmin_eq : minimizers f lam = {1 / 2} := by
    ext u
    simp only [mem_minimizers_iff, hval, mem_singleton_iff, weightedSum_def, f, fReal, lam,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, posSMulWithTop_coe,
      ← WithTop.coe_add, withTopToEReal_coe, EReal.coe_eq_coe_iff]
    constructor
    · intro h
      have hsq : (u - 1 / 2) ^ 2 = 0 := by linarith [show (1 / 2 : ℝ) * u ^ 2 +
        (1 / 2) * (u - 1) ^ 2 = (u - 1 / 2) ^ 2 + 1 / 4 by ring]
      linarith [sq_eq_zero_iff.mp hsq]
    · rintro rfl
      norm_num
  have hexp_sub : (exposedSet f lam).Subsingleton := by
    rw [exposedSet_eq_image hdom, hmin_eq, Set.image_singleton]
    exact subsingleton_singleton
  have haexp_mem : ![(1 / 4 : ℝ), 1 / 4] ∈ asymptoticallyExposed fReal lam := by
    rw [asymptoticallyExposed_eq_closure_inter]
    refine ⟨subset_closure ⟨1 / 2, ?_⟩, ?_⟩
    · ext i
      fin_cases i <;> norm_num [fReal]
    · simp only [lam, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hval]
      norm_num
  have haexp_sub : (asymptoticallyExposed fReal lam).Subsingleton := by
    intro y hy z hz
    rw [asymptoticallyExposed_eq_closure_inter] at hy hz
    have hy_clos : ∀ w ∈ closure (realAttainableSet fReal),
        (1 / 4 : ℝ) ≤ (1 / 2) * w 0 + (1 / 2) * w 1 := by
      intro w hw
      obtain ⟨wSeq, hwSeq_mem, hwSeq_lim⟩ := mem_closure_iff_seq_limit.mp hw
      have hcont : Continuous (fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * x 0 + (1 / 2) * x 1) := by
        fun_prop
      refine ge_of_tendsto' ((hcont.tendsto w).comp hwSeq_lim) fun k ↦ ?_
      obtain ⟨u, hu⟩ := hwSeq_mem k
      dsimp only [Function.comp_apply]
      rw [← hu]
      simpa [fReal] using hlower u
    have hy_dot : (1 / 2 : ℝ) * y 0 + (1 / 2) * y 1 = 1 / 4 := by
      have h := hy.2
      dsimp only [lam] at h
      rw [hval] at h
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        EReal.coe_eq_coe_iff] at h
      exact h
    have hz_dot : (1 / 2 : ℝ) * z 0 + (1 / 2) * z 1 = 1 / 4 := by
      have h := hz.2
      dsimp only [lam] at h
      rw [hval] at h
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        EReal.coe_eq_coe_iff] at h
      exact h
    have h_unique_val : ∀ w ∈ closure (realAttainableSet fReal),
        (1 / 2 : ℝ) * w 0 + (1 / 2) * w 1 = 1 / 4 → w = ![(1 / 4 : ℝ), 1 / 4] := by
      intro w hw hdot
      obtain ⟨wSeq, hwSeq_mem, hwSeq_lim⟩ := mem_closure_iff_seq_limit.mp hw
      choose u hu using hwSeq_mem
      have hu_lim : Tendsto (fun k ↦ (u k - 1 / 2) ^ 2) atTop (nhds 0) := by
        have h1 : Tendsto (fun k ↦ (1 / 2 : ℝ) * wSeq k 0 + (1 / 2) * wSeq k 1) atTop
            (nhds ((1 / 2 : ℝ) * w 0 + (1 / 2) * w 1)) := by
          have hcont : Continuous (fun x : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * x 0 + (1 / 2) * x 1) := by
            fun_prop
          exact (hcont.tendsto w).comp hwSeq_lim
        rw [hdot] at h1
        have h0 : Tendsto (fun _ : ℕ ↦ (1 / 4 : ℝ)) atTop (nhds (1 / 4)) := tendsto_const_nhds
        have heq : ∀ k, (u k - 1 / 2) ^ 2 =
            ((1 / 2 : ℝ) * wSeq k 0 + (1 / 2) * wSeq k 1) - 1 / 4 := fun k ↦ by
          rw [← hu k]
          simp only [fReal, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        simp_rw [heq]
        simpa using h1.sub h0
      have hu_half : Tendsto u atTop (nhds (1 / 2)) := by
        rw [Metric.tendsto_nhds] at hu_lim ⊢
        intro ε hε
        filter_upwards [hu_lim (ε ^ 2) (sq_pos_of_pos hε)] with k hk
        rw [Real.dist_eq, sub_zero] at hk
        have hsq : |u k - 1 / 2| ^ 2 < ε ^ 2 := by simpa [sq_abs] using hk
        rw [Real.dist_eq]
        nlinarith [abs_nonneg (u k - 1 / 2)]
      have hw_lim2 : Tendsto wSeq atTop (nhds ![(1 / 4 : ℝ), 1 / 4]) := by
        rw [tendsto_pi_nhds]
        intro i
        fin_cases i
        · have heq0 : ∀ k, wSeq k 0 = (u k) ^ 2 := fun k ↦ by
            have h0 := congrFun (hu k) 0
            dsimp only [fReal] at h0
            exact h0.symm
          have h2 := hu_half.pow 2
          norm_num at h2
          exact h2.congr' (Eventually.of_forall fun k ↦ (heq0 k).symm)
        · have heq1 : ∀ k, wSeq k 1 = (u k - 1) ^ 2 := fun k ↦ by
            have h1 := congrFun (hu k) 1
            dsimp only [fReal] at h1
            exact h1.symm
          have hsub : Tendsto (fun k ↦ u k - 1) atTop (nhds (1 / 2 - 1)) :=
            hu_half.sub tendsto_const_nhds
          have h2 := hsub.pow 2
          norm_num at h2
          exact h2.congr' (Eventually.of_forall fun k ↦ (heq1 k).symm)
      exact tendsto_nhds_unique hwSeq_lim hw_lim2
    exact (h_unique_val y hy.1 hy_dot).trans (h_unique_val z hz.1 hz_dot).symm
  exact ⟨hdom, hlam, hV_gt, hexp_sub, haexp_sub, haexp_mem⟩

end NonVacuity

end Papers.arxiv_2606_24493
