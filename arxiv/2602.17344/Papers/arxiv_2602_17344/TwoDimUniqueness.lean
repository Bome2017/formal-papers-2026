module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Elbau, Noemi Naujoks, "Invertibility
   of the Fourier diffraction relation in raster scan diffraction tomography", arXiv:2602.17344,
   https://arxiv.org/abs/2602.17344, DOI: https://doi.org/10.1088/1361-6420/aea594. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2602_17344.TwoDimGraph

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Two-Dimensional Uniqueness and Non-Uniqueness for the Fourier Diffraction Relation

Analysis of the two-dimensional homogeneous Fourier diffraction system (`d = 2`) on the coupling
graph `(𝒴₂, E)`: the four-cycle system matrix `B_{η,σ}` and its one-dimensional kernel, existence
of nontrivial homogeneous solutions on every connected component disjoint from `𝒴₁` (in particular
on four-edge components), the two-dimensional Lebesgue measure-zero theorem for degenerate vertices
`𝒴₂ \ 𝒴₂'`, and the sharp almost-everywhere uniqueness / non-uniqueness dichotomy on `𝒴₁ ∪ tildeY`
and `𝒴₂ \ (𝒴₁ ∪ tildeY)`.

## Main declarations

* `fourCycleMatrix`, `fourCycleMatrix_mulVec_eq_zero_iff`, `ker_fourCycleMatrix_mulVecLin`:
  four-cycle linear system matrix `B_{η,σ}` and its one-dimensional kernel spanned by
  `(1, -b(σ), b(σ) b(-η), -b(-η))`.
* `notMem_regionYOne_of_isFourEdgeComponent`: every four-edge connected component is disjoint from
  `regionYOne`.
* `exists_isHomSolution_ne_zero_of_component`: existence of a homogeneous solution nonvanishing on
  every vertex of a connected component meeting `nondegYTwo` and disjoint from `regionYOne`.
* `exists_isHomSolution_ne_zero_of_isFourEdgeComponent`: non-uniqueness on four-edge connected
  components (`\label{thm:circle_system}`).
* `volume_regionYTwo_sdiff_nondegYTwo_eq_zero`: two-dimensional Lebesgue measure zero of the
  degenerate vertex set `regionYTwo \ nondegYTwo`.
* `measurableSet_regionYOne`, `measurableSet_regionYTwo`, `measurableSet_tildeY`: Borel
  measurability of `𝒴₁`, `𝒴₂`, and `tildeY`.
* `zero_notMem_tildeY`, `tildeY_subset_regionYTwo`, `tildeY_subset_regionYTwo_sdiff_regionYOne`:
  inclusion `tildeY ⊆ 𝒴₂ \ 𝒴₁`.
* `eq_zero_on_regionYOne_union_tildeY`, `ae_eq_zero_on_regionYOne_union_tildeY`,
  `volume_ne_zero_on_regionYOne_union_tildeY_eq_zero`: pointwise and almost-everywhere vanishing of
  every homogeneous solution on `𝒴₁ ∪ tildeY` (`\label{thm:uq1}` (i)).
* `exists_isHomSolution_ne_zero_on_nondegYTwo_sdiff`,
  `ae_exists_isHomSolution_ne_zero_on_regionYTwo_sdiff`,
  `volume_not_exists_isHomSolution_ne_zero_on_regionYTwo_sdiff_eq_zero`: non-uniqueness everywhere
  on `𝒴₂' \ (𝒴₁ ∪ tildeY)` and almost everywhere on `𝒴₂ \ (𝒴₁ ∪ tildeY)` (`\label{thm:uq1}` (ii)).

## Source correspondence

`uniqueness.tex` (Section 6.2):
* `\label{eq:tildeY}`: `tildeY_subset_regionYTwo_sdiff_regionYOne`.
* `\label{thm:circle_system}`: `fourCycleMatrix`, `fourCycleMatrix_mulVec_eq_zero_iff`,
  `ker_fourCycleMatrix_mulVecLin`, `exists_isHomSolution_ne_zero_of_isFourEdgeComponent`.
* `\label{thm:uq1}`: `ae_eq_zero_on_regionYOne_union_tildeY`,
  `ae_exists_isHomSolution_ne_zero_on_regionYTwo_sdiff`.

## Formalization notes

* `problem.tex` (`\label{pr:main}`, line 138): states the problem with `b : Σ_{2,χ} → ℂ \ {0}`
  radially constant (`IsRadialOnSigmaTwo`), omitting the reciprocity identity
  `b(τ) b(H_ν τ) = 1` on `Σ₂` (`IsReciprocalOnSigmaTwo`, which holds whenever
  `b(σ) = a(σ) / a(H_ν σ)`). Without `IsReciprocalOnSigmaTwo`, both `\label{thm:circle_system}`
  (`uniqueness.tex:488`) and `\label{thm:uq1}` (ii) (`uniqueness.tex:532`) fail: for example,
  `b ≡ 2` satisfies `b ≠ 0` and radial constancy, yet `2 g(η - σ) + g(η - H_ν σ) = 0` and
  `2 g(η - H_ν σ) + g(η - σ) = 0` force `g = 0` identically on `𝒴₂`. Similarly, the proof of
  `\label{thm:circle_system}` (`uniqueness.tex:496-518`) writes only four of the eight coupled
  equations (forming `B_{η,σ}`); the remaining four reverse-edge equations require
  `IsReciprocalOnSigmaTwo`.
* `problem.tex` (line 171): writes `𝒴₂ \ tildeY` in the overview of the two-dimensional theorem,
  omitting `𝒴₁`; `\label{thm:uq1}` (ii) (`uniqueness.tex:532`) states the intended set
  `𝒴₂ \ (𝒴₁ ∪ tildeY)`.
-/

@[expose] public section

open scoped EuclideanSpace InnerProductSpace Matrix RealInnerProductSpace

open scoped Pointwise

namespace Papers.arxiv_2602_17344

/-! ### Four-cycle matrix and kernel (`\label{thm:circle_system}`) -/

/-- The `4 × 4` coefficient matrix `B_{η,σ}` governing the coupled homogeneous equations on a
four-cycle `{η - σ, η - H_ν σ, H_ν η - H_ν σ, H_ν η - σ}`. -/
noncomputable def fourCycleMatrix (b : Euc 2 → ℂ) (η σ : Euc 2) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![
    ![b σ, 1, 0, 0],
    ![b (-η), 0, 0, 1],
    ![0, 0, 1, b σ],
    ![0, b (-η), 1, 0]
  ]

theorem fourCycleMatrix_def (b : Euc 2 → ℂ) (η σ : Euc 2) :
    fourCycleMatrix b η σ =
      Matrix.of ![
        ![b σ, 1, 0, 0],
        ![b (-η), 0, 0, 1],
        ![0, 0, 1, b σ],
        ![0, b (-η), 1, 0]
      ] :=
  rfl

@[simp]
theorem fourCycleMatrix_mulVec (b : Euc 2 → ℂ) (η σ : Euc 2) (v : Fin 4 → ℂ) :
    fourCycleMatrix b η σ *ᵥ v =
      ![b σ * v 0 + v 1, b (-η) * v 0 + v 3, v 2 + b σ * v 3, b (-η) * v 1 + v 2] := by
  ext i
  fin_cases i <;>
    simp [fourCycleMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Characterization of the kernel of `fourCycleMatrix b η σ`: `B_{η,σ} v = 0` iff `v` is the
`v 0`-multiple of `(1, -b(σ), b(σ) b(-η), -b(-η))`. -/
theorem fourCycleMatrix_mulVec_eq_zero_iff (b : Euc 2 → ℂ) (η σ : Euc 2) (v : Fin 4 → ℂ) :
    fourCycleMatrix b η σ *ᵥ v = 0 ↔
      v = v 0 • ![1, -b σ, b σ * b (-η), -b (-η)] := by
  rw [fourCycleMatrix_mulVec]
  constructor
  · intro hv
    have h0 : b σ * v 0 + v 1 = 0 := congrArg (fun f ↦ f 0) hv
    have h1 : b (-η) * v 0 + v 3 = 0 := congrArg (fun f ↦ f 1) hv
    have h2 : v 2 + b σ * v 3 = 0 := congrArg (fun f ↦ f 2) hv
    have hv1 : v 1 = v 0 * -b σ := by linear_combination h0
    have hv3 : v 3 = v 0 * -b (-η) := by linear_combination h1
    have hv2 : v 2 = v 0 * (b σ * b (-η)) := by linear_combination h2 - b σ * hv3
    ext i
    fin_cases i
    · simp
    · simpa using hv1
    · simpa using hv2
    · simpa using hv3
  · intro hv
    rw [hv]
    ext i
    fin_cases i <;> simp <;> ring

/-- The kernel of `fourCycleMatrix b η σ` as a linear map on `ℂ⁴` is spanned by
`(1, -b(σ), b(σ) b(-η), -b(-η))`. -/
theorem ker_fourCycleMatrix_mulVecLin (b : Euc 2 → ℂ) (η σ : Euc 2) :
    LinearMap.ker (Matrix.mulVecLin (fourCycleMatrix b η σ)) =
      Submodule.span ℂ {![1, -b σ, b σ * b (-η), -b (-η)]} := by
  ext v
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, fourCycleMatrix_mulVec_eq_zero_iff,
    Submodule.mem_span_singleton]
  constructor
  · intro hv
    exact ⟨v 0, hv.symm⟩
  · rintro ⟨c, rfl⟩
    simp

/-! ### Non-trivial solutions on connected components disjoint from `regionYOne` -/

private lemma isOneEdgeComponent_of_inter_regionYOne {k₀ : ℝ} {ω ν : Euc 2} (hν : ‖ν‖ = 1)
    {C : (couplingGraph k₀ ω ν).ConnectedComponent}
    (hC_nd : ∃ u ∈ C, u.1 ∈ nondegYTwo k₀ ω ν)
    (hC_Y1 : ∃ v ∈ C, v.1 ∈ regionYOne k₀ ω ν) :
    IsOneEdgeComponent k₀ ω ν C := by
  rcases component_inter_regionYOne_eq hν hC_nd hC_Y1 with
    ⟨η, hη, σ, hσ, hnd, _, hsupp, hedge, _⟩
  have hnot : η ∉ -sigmaTwo k₀ ω ν := fun hmem ↦
    (Set.disjoint_left.1 (disjoint_sigmaOne_sigmaTwo k₀ ω ν))
      (Set.mem_neg.1 hη.1) (Set.mem_neg.1 hmem)
  exact (isOneEdgeComponent_def k₀ ω ν C).2
    ⟨η, hη.2, σ, hσ.1, Or.inl hnot, hnd, hsupp, hedge⟩

/-- Every four-edge connected component of `couplingGraph k₀ ω ν` is disjoint from `regionYOne`. -/
theorem notMem_regionYOne_of_isFourEdgeComponent {k₀ : ℝ} {ω ν : Euc 2} (hν : ‖ν‖ = 1)
    {C : (couplingGraph k₀ ω ν).ConnectedComponent} (hC : IsFourEdgeComponent k₀ ω ν C) :
    ∀ v ∈ C, v.1 ∉ regionYOne k₀ ω ν := by
  rcases (isFourEdgeComponent_def k₀ ω ν C).1 hC with
    ⟨η, _, σ, _, _, _, hnd, hsupp, _⟩
  have hu_ex : ∃ u ∈ C, u.1 = η - σ := by
    have hmem : η - σ ∈ Subtype.val '' C.supp := by rw [hsupp]; simp
    exact hmem
  rcases hu_ex with ⟨u, huC, hu_eq⟩
  intro v hvC hv_Y1
  have h1 : IsOneEdgeComponent k₀ ω ν C :=
    isOneEdgeComponent_of_inter_regionYOne hν ⟨u, huC, hu_eq ▸ hnd⟩ ⟨v, hvC, hv_Y1⟩
  exact (connectedComponent_cases_mutually_exclusive hν C).2.2.1 ⟨h1, hC⟩

private lemma isHomSolution_of_supported_on_component {k₀ : ℝ} {ω ν : Euc 2} (hν : ‖ν‖ = 1)
    {b g : Euc 2 → ℂ} {C : (couplingGraph k₀ ω ν).ConnectedComponent}
    (hC_nd : ∃ u ∈ C, u.1 ∈ nondegYTwo k₀ ω ν)
    (hC_disj : ∀ v ∈ C, v.1 ∉ regionYOne k₀ ω ν)
    (hzero : ∀ x, x ∉ Subtype.val '' C.supp → g x = 0)
    (heq : ∀ η' ∈ hemisphere k₀ (stdLastBasis 2), ∀ σ' ∈ sigmaTwo k₀ ω ν,
      η' - σ' ∈ Subtype.val '' C.supp →
        b σ' * g (η' - σ') + g (η' - householderReflect ν σ') = 0) :
    IsHomSolution k₀ ω ν b g := by
  rcases hC_nd with ⟨u₀, hu₀C, hu₀_nd⟩
  have hν0 : ν ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hν
    norm_num at hν
  refine (isHomSolution_def k₀ ω ν b g).2 ⟨?_, ?_⟩
  · intro η' hη' σ' hσ'
    apply hzero
    rintro ⟨v, hvC, hveq⟩
    exact hC_disj v hvC ⟨η', hη', σ', hσ', hveq⟩
  · intro η' hη' σ' hσ'
    by_cases hmem : η' - σ' ∈ Subtype.val '' C.supp
    · exact heq η' hη' σ' hσ' hmem
    · have hmemH : η' - householderReflect ν σ' ∉ Subtype.val '' C.supp := by
        rintro ⟨v, hvC, hv_eq⟩
        have hv_nd : v.1 ∈ nondegYTwo k₀ ω ν :=
          mem_nondegYTwo_of_mem_component hν (C.reachable_of_mem_supp hu₀C hvC) hu₀_nd
        let u' : regionYTwo k₀ ω ν := ⟨η' - σ', ⟨η', hη', σ', hσ', rfl⟩⟩
        have huv : u'.1 ≠ v.1 := by
          intro heq_uv
          have hσ_eq : σ' = householderReflect ν σ' := sub_right_inj.1 (heq_uv.trans hv_eq)
          have hinner : ⟪σ', ν⟫_ℝ = 0 := (householderReflect_eq_self_iff hν0).1 hσ_eq.symm
          have hbad : v.1 ∈ badSetS k₀ ω ν :=
            ⟨η', hη', σ', hσ', heq_uv.symm, Or.inr hinner⟩
          exact (mem_nondegYTwo.1 hv_nd).2.2.1 hbad
        have hadj : (couplingGraph k₀ ω ν).Adj v u' := by
          rw [couplingGraph_adj_iff hν]
          refine ⟨huv.symm, ⟨η', hη', householderReflect ν σ',
            (householderReflect_mem_sigmaTwo_iff hν).2 hσ', hv_eq, ?_⟩⟩
          rw [householderReflect_householderReflect hν]
        have hu'C : u' ∈ C := (C.mem_supp_congr_adj hadj).1 hvC
        exact hmem ⟨u', hu'C, rfl⟩
      rw [hzero _ hmem, hzero _ hmemH, mul_zero, add_zero]

private lemma coupling_mem_supp_of_mem_supp {k₀ : ℝ} {ω ν : Euc 2} (hν : ‖ν‖ = 1)
    {C : (couplingGraph k₀ ω ν).ConnectedComponent}
    (hC_nd : ∃ u ∈ C, u.1 ∈ nondegYTwo k₀ ω ν)
    {η' σ' : Euc 2} (hη' : η' ∈ hemisphere k₀ (stdLastBasis 2)) (hσ' : σ' ∈ sigmaTwo k₀ ω ν)
    (hmem : η' - σ' ∈ Subtype.val '' C.supp) :
    η' - householderReflect ν σ' ∈ Subtype.val '' C.supp := by
  rcases hC_nd with ⟨u₀, hu₀C, hu₀_nd⟩
  rcases hmem with ⟨u, huC, hu_eq⟩
  have hu_nd : u.1 ∈ nondegYTwo k₀ ω ν :=
    mem_nondegYTwo_of_mem_component hν (C.reachable_of_mem_supp hu₀C huC) hu₀_nd
  have hν0 : ν ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hν
    norm_num at hν
  let v : regionYTwo k₀ ω ν :=
    ⟨η' - householderReflect ν σ', ⟨η', hη', householderReflect ν σ',
      (householderReflect_mem_sigmaTwo_iff hν).2 hσ', rfl⟩⟩
  have huv : u.1 ≠ v.1 := by
    intro heq_uv
    have hσ_eq : σ' = householderReflect ν σ' := sub_right_inj.1 (hu_eq.symm.trans heq_uv)
    have hinner : ⟪σ', ν⟫_ℝ = 0 := (householderReflect_eq_self_iff hν0).1 hσ_eq.symm
    exact (mem_nondegYTwo.1 hu_nd).2.2.1 ⟨η', hη', σ', hσ', hu_eq, Or.inr hinner⟩
  have hadj : (couplingGraph k₀ ω ν).Adj u v := by
    rw [couplingGraph_adj_iff hν]
    exact ⟨huv, ⟨η', hη', σ', hσ', hu_eq, rfl⟩⟩
  exact ⟨v, (C.mem_supp_congr_adj hadj).1 huC, rfl⟩

private lemma exists_isHomSolution_ne_zero_of_isOneEdgeComponent {k₀ : ℝ} {ω ν : Euc 2}
    (hν : ‖ν‖ = 1) {b : Euc 2 → ℂ} (hb_rec : IsReciprocalOnSigmaTwo k₀ ω ν b)
    (hb_ne : ∀ σ ∈ sigmaTwo k₀ ω ν, b σ ≠ 0)
    {C : (couplingGraph k₀ ω ν).ConnectedComponent}
    (hC : IsOneEdgeComponent k₀ ω ν C)
    (hC_disj : ∀ v ∈ C, v.1 ∉ regionYOne k₀ ω ν) :
    ∃ g : Euc 2 → ℂ, IsHomSolution k₀ ω ν b g ∧ ∀ v ∈ C, g v.1 ≠ 0 := by
  classical
  rcases (isOneEdgeComponent_def k₀ ω ν C).1 hC with
    ⟨η, hη, σ, hσ, hcond, hnd, hsupp, _⟩
  have hnz := nondegYTwo_quadruple_ne_zero hnd
  have hne := nondegYTwo_quadruple_pairwise_ne hν hnd hη hσ
  have hηn : ‖η‖ = k₀ := norm_eq_of_mem_hemisphere hη
  have hσn : ‖σ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
  have hHσn : ‖householderReflect ν σ‖ = k₀ := by rw [norm_householderReflect hν, hσn]
  have hu_ex : ∃ u ∈ C, u.1 ∈ nondegYTwo k₀ ω ν := by
    have hmem : η - σ ∈ Subtype.val '' C.supp := by rw [hsupp]; simp
    rcases hmem with ⟨u, huC, hu_eq⟩
    exact ⟨u, huC, hu_eq ▸ hnd⟩
  let g : Euc 2 → ℂ := fun x ↦
    if x = η - σ then 1
    else if x = η - householderReflect ν σ then -b σ
    else 0
  have gp0 : g (η - σ) = 1 := by dsimp only [g]; rw [ite_eq_left rfl]
  have gp1 : g (η - householderReflect ν σ) = -b σ := by
    dsimp only [g]
    rw [ite_eq_right hne.1.symm, ite_eq_left rfl]
  refine ⟨g, isHomSolution_of_supported_on_component hν hu_ex hC_disj ?_ ?_, ?_⟩
  · intro x hx
    have hx' : x ≠ η - σ ∧ x ≠ η - householderReflect ν σ := by
      simpa [hsupp] using hx
    dsimp only [g]
    rw [ite_eq_right hx'.1, ite_eq_right hx'.2]
  · intro η' hη' σ' hσ' hmem
    have hη'n : ‖η'‖ = k₀ := norm_eq_of_mem_hemisphere hη'
    have hσ'n : ‖σ'‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ')
    rw [hsupp] at hmem
    rcases hmem with h0 | h1
    · rcases two_dim_sphere_diff_eq_cases hnz.1 hηn hσn hη'n hσ'n rfl h0 with
        ⟨hη_eq, hσ_eq⟩ | ⟨hη'_eq, hσ'_eq⟩
      · rw [hη_eq, hσ_eq, gp0, gp1]
        ring
      · exfalso
        have h1' : η ∈ -sigmaTwo k₀ ω ν := Set.mem_neg.2 (by simpa [hσ'_eq] using hσ')
        have h2' : σ ∈ hemisphere k₀ (-stdLastBasis 2) :=
          neg_mem_hemisphere_iff.1 (hη'_eq ▸ hη')
        rcases hcond with hn | ⟨hn, _⟩ <;> exact hn (by assumption)
    · rw [Set.mem_singleton_iff] at h1
      rcases two_dim_sphere_diff_eq_cases hnz.2.1 hηn hHσn hη'n hσ'n rfl h1 with
        ⟨hη_eq, hσ_eq⟩ | ⟨hη'_eq, hσ'_eq⟩
      · have hrec := (isReciprocalOnSigmaTwo_def k₀ ω ν b).1 hb_rec σ hσ
        rw [hη_eq, hσ_eq, householderReflect_householderReflect hν, gp1, gp0]
        linear_combination -hrec
      · exfalso
        have h1' : η ∈ -sigmaTwo k₀ ω ν := Set.mem_neg.2 (by simpa [hσ'_eq] using hσ')
        have h2' : householderReflect ν σ ∈ hemisphere k₀ (-stdLastBasis 2) :=
          neg_mem_hemisphere_iff.1 (hη'_eq ▸ hη')
        rcases hcond with hn | ⟨_, hn⟩ <;> exact hn (by assumption)
  · intro v hvC
    have hv_mem : v.1 ∈ ({η - σ, η - householderReflect ν σ} : Set (Euc 2)) := by
      rw [← hsupp]; exact ⟨v, hvC, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_mem
    rcases hv_mem with hv0 | hv1
    · rw [hv0, gp0]
      exact one_ne_zero
    · rw [hv1, gp1]
      exact neg_ne_zero.2 (hb_ne σ hσ)

private lemma exists_isHomSolution_ne_zero_of_quadruple_subset {k₀ : ℝ} {ω ν η σ : Euc 2}
    (hν : ‖ν‖ = 1) {b : Euc 2 → ℂ} (hb_rec : IsReciprocalOnSigmaTwo k₀ ω ν b)
    (hb_ne : ∀ τ ∈ sigmaTwo k₀ ω ν, b τ ≠ 0)
    {C : (couplingGraph k₀ ω ν).ConnectedComponent}
    (hC_disj : ∀ v ∈ C, v.1 ∉ regionYOne k₀ ω ν)
    (hη : η ∈ (-sigmaTwo k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2))
    (hσ : σ ∈ sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2))
    (hnd : η - σ ∈ nondegYTwo k₀ ω ν)
    (hsub : Subtype.val '' C.supp ⊆
      {η - σ, η - householderReflect ν σ, householderReflect ν η - σ,
        householderReflect ν η - householderReflect ν σ})
    (hp₀_mem : η - σ ∈ Subtype.val '' C.supp) :
    ∃ g : Euc 2 → ℂ, IsHomSolution k₀ ω ν b g ∧ ∀ v ∈ C, g v.1 ≠ 0 := by
  classical
  have hnz := nondegYTwo_quadruple_ne_zero hnd
  have hne := nondegYTwo_quadruple_pairwise_ne hν hnd hη.2 hσ.1
  have hηn : ‖η‖ = k₀ := norm_eq_of_mem_hemisphere hη.2
  have hσn : ‖σ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ.1)
  have hHηn : ‖householderReflect ν η‖ = k₀ := by rw [norm_householderReflect hν, hηn]
  have hHσn : ‖householderReflect ν σ‖ = k₀ := by rw [norm_householderReflect hν, hσn]
  have hneg_η : -η ∈ sigmaTwo k₀ ω ν := Set.mem_neg.1 hη.1
  have hu_ex : ∃ u ∈ C, u.1 ∈ nondegYTwo k₀ ω ν := by
    rcases hp₀_mem with ⟨u, huC, hu_eq⟩
    exact ⟨u, huC, hu_eq ▸ hnd⟩
  let p₀ := η - σ
  let p₁ := η - householderReflect ν σ
  let p₂ := householderReflect ν η - σ
  let p₃ := householderReflect ν η - householderReflect ν σ
  let w : Fin 4 → ℂ := ![1, -b σ, b σ * b (-η), -b (-η)]
  have hBw : fourCycleMatrix b η σ *ᵥ w = 0 :=
    (fourCycleMatrix_mulVec_eq_zero_iff b η σ w).2 (by ext i; fin_cases i <;> simp [w])
  have hrow0 : b σ * 1 + (-b σ) = 0 := by
    have h := congrArg (fun f : Fin 4 → ℂ ↦ f 0) hBw
    rw [fourCycleMatrix_mulVec] at h
    exact h
  have hrow1 : b (-η) * 1 + (-b (-η)) = 0 := by
    have h := congrArg (fun f : Fin 4 → ℂ ↦ f 1) hBw
    rw [fourCycleMatrix_mulVec] at h
    exact h
  have hrow2 : (b σ * b (-η)) + b σ * (-b (-η)) = 0 := by
    have h := congrArg (fun f : Fin 4 → ℂ ↦ f 2) hBw
    rw [fourCycleMatrix_mulVec] at h
    exact h
  have hrow3 : b (-η) * (-b σ) + (b σ * b (-η)) = 0 := by
    have h := congrArg (fun f : Fin 4 → ℂ ↦ f 3) hBw
    rw [fourCycleMatrix_mulVec] at h
    exact h
  have hrec_σ := (isReciprocalOnSigmaTwo_def k₀ ω ν b).1 hb_rec σ hσ.1
  have hrec_η := (isReciprocalOnSigmaTwo_def k₀ ω ν b).1 hb_rec (-η) hneg_η
  let g : Euc 2 → ℂ := fun x ↦
    if x ∉ Subtype.val '' C.supp then 0
    else if x = p₀ then 1
    else if x = p₁ then -b σ
    else if x = p₂ then -b (-η)
    else if x = p₃ then b σ * b (-η)
    else 0
  have gp₀ : p₀ ∈ Subtype.val '' C.supp → g p₀ = 1 := fun h ↦ by
    dsimp only [g]
    rw [ite_eq_right (not_not.2 h), ite_eq_left rfl]
  have gp₁ : p₁ ∈ Subtype.val '' C.supp → g p₁ = -b σ := fun h ↦ by
    dsimp only [g]
    rw [ite_eq_right (not_not.2 h), ite_eq_right hne.1.symm, ite_eq_left rfl]
  have gp₂ : p₂ ∈ Subtype.val '' C.supp → g p₂ = -b (-η) := fun h ↦ by
    dsimp only [g]
    rw [ite_eq_right (not_not.2 h), ite_eq_right hne.2.1.symm, ite_eq_right hne.2.2.2.1.symm,
      ite_eq_left rfl]
  have gp₃ : p₃ ∈ Subtype.val '' C.supp → g p₃ = b σ * b (-η) := fun h ↦ by
    dsimp only [g]
    rw [ite_eq_right (not_not.2 h), ite_eq_right hne.2.2.1.symm, ite_eq_right hne.2.2.2.2.1.symm,
      ite_eq_right hne.2.2.2.2.2.symm, ite_eq_left rfl]
  refine ⟨g, isHomSolution_of_supported_on_component hν hu_ex hC_disj ?_ ?_, ?_⟩
  · intro x hx
    dsimp only [g]
    exact ite_eq_left hx
  · intro η' hη' σ' hσ' hmem
    have hmemH := coupling_mem_supp_of_mem_supp hν hu_ex hη' hσ' hmem
    have hη'n : ‖η'‖ = k₀ := norm_eq_of_mem_hemisphere hη'
    have hσ'n : ‖σ'‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ')
    have hquad := hsub hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hquad
    rcases hquad with hx0 | hx1 | hx2 | hx3
    · rcases two_dim_sphere_diff_eq_cases hnz.1 hηn hσn hη'n hσ'n rfl hx0 with
        ⟨hη_eq, hσ_eq⟩ | ⟨hη_eq, hσ_eq⟩
      · have hp0 : p₀ ∈ Subtype.val '' C.supp := by
          change η - σ ∈ _; rw [← hx0]; exact hmem
        have hp1 : p₁ ∈ Subtype.val '' C.supp := by
          change η - householderReflect ν σ ∈ _; rw [← hη_eq, ← hσ_eq]; exact hmemH
        rw [hx0, hη_eq, hσ_eq, gp₀ hp0, gp₁ hp1]
        exact hrow0
      · have hp0 : p₀ ∈ Subtype.val '' C.supp := by
          change η - σ ∈ _; rw [← hx0]; exact hmem
        have hH_eq : η' - householderReflect ν σ' = p₂ := by
          rw [hη_eq, hσ_eq, householderReflect_neg]; dsimp [p₂]; abel
        rw [hx0, hH_eq, hσ_eq, gp₀ hp0, gp₂ (hH_eq ▸ hmemH)]
        exact hrow1
    · rcases two_dim_sphere_diff_eq_cases hnz.2.1 hηn hHσn hη'n hσ'n rfl hx1 with
        ⟨hη_eq, hσ_eq⟩ | ⟨hη_eq, hσ_eq⟩
      · have hp1 : p₁ ∈ Subtype.val '' C.supp := by
          change η - householderReflect ν σ ∈ _; rw [← hx1]; exact hmem
        have hH_eq : η' - householderReflect ν σ' = p₀ := by
          rw [hη_eq, hσ_eq, householderReflect_householderReflect hν]
        rw [hx1, hH_eq, hσ_eq, gp₁ hp1, gp₀ (hH_eq ▸ hmemH)]
        linear_combination -hrec_σ
      · have hp1 : p₁ ∈ Subtype.val '' C.supp := by
          change η - householderReflect ν σ ∈ _; rw [← hx1]; exact hmem
        have hH_eq : η' - householderReflect ν σ' = p₃ := by
          rw [hη_eq, hσ_eq, householderReflect_neg]; dsimp [p₃]; abel
        rw [hx1, hH_eq, hσ_eq, gp₁ hp1, gp₃ (hH_eq ▸ hmemH)]
        exact hrow3
    · rcases two_dim_sphere_diff_eq_cases hnz.2.2.1 hHηn hσn hη'n hσ'n rfl hx2 with
        ⟨hη_eq, hσ_eq⟩ | ⟨hη_eq, hσ_eq⟩
      · have hp2 : p₂ ∈ Subtype.val '' C.supp := by
          change householderReflect ν η - σ ∈ _; rw [← hx2]; exact hmem
        have hH_eq : η' - householderReflect ν σ' = p₃ := by rw [hη_eq, hσ_eq]
        rw [hx2, hH_eq, hσ_eq, gp₂ hp2, gp₃ (hH_eq ▸ hmemH)]
        linear_combination hrow2
      · have hp2 : p₂ ∈ Subtype.val '' C.supp := by
          change householderReflect ν η - σ ∈ _; rw [← hx2]; exact hmem
        have hH_eq : η' - householderReflect ν σ' = p₀ := by
          rw [hη_eq, hσ_eq, householderReflect_neg, householderReflect_householderReflect hν]
          dsimp [p₀]; abel
        rw [hx2, hH_eq, hσ_eq, gp₂ hp2, gp₀ (hH_eq ▸ hmemH), ← householderReflect_neg]
        linear_combination -hrec_η
    · rcases two_dim_sphere_diff_eq_cases hnz.2.2.2 hHηn hHσn hη'n hσ'n rfl hx3 with
        ⟨hη_eq, hσ_eq⟩ | ⟨hη_eq, hσ_eq⟩
      · have hp3 : p₃ ∈ Subtype.val '' C.supp := by
          change householderReflect ν η - householderReflect ν σ ∈ _; rw [← hx3]; exact hmem
        have hH_eq : η' - householderReflect ν σ' = p₂ := by
          rw [hη_eq, hσ_eq, householderReflect_householderReflect hν]
        rw [hx3, hH_eq, hσ_eq, gp₃ hp3, gp₂ (hH_eq ▸ hmemH)]
        linear_combination b (-η) * hrec_σ
      · have hp3 : p₃ ∈ Subtype.val '' C.supp := by
          change householderReflect ν η - householderReflect ν σ ∈ _; rw [← hx3]; exact hmem
        have hH_eq : η' - householderReflect ν σ' = p₁ := by
          rw [hη_eq, hσ_eq, householderReflect_neg, householderReflect_householderReflect hν]
          dsimp [p₁]; abel
        rw [hx3, hH_eq, hσ_eq, gp₃ hp3, gp₁ (hH_eq ▸ hmemH), ← householderReflect_neg]
        linear_combination b σ * hrec_η
  · intro v hvC
    have hv_supp : v.1 ∈ Subtype.val '' C.supp := ⟨v, hvC, rfl⟩
    have hv_quad := hsub hv_supp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_quad
    rcases hv_quad with hv0 | hv1 | hv2 | hv3
    · have hp : p₀ ∈ Subtype.val '' C.supp := by change η - σ ∈ _; rw [← hv0]; exact hv_supp
      rw [hv0, gp₀ hp]
      exact one_ne_zero
    · have hp : p₁ ∈ Subtype.val '' C.supp := by
        change η - householderReflect ν σ ∈ _; rw [← hv1]; exact hv_supp
      rw [hv1, gp₁ hp]
      exact neg_ne_zero.2 (hb_ne σ hσ.1)
    · have hp : p₂ ∈ Subtype.val '' C.supp := by
        change householderReflect ν η - σ ∈ _; rw [← hv2]; exact hv_supp
      rw [hv2, gp₂ hp]
      exact neg_ne_zero.2 (hb_ne (-η) hneg_η)
    · have hp : p₃ ∈ Subtype.val '' C.supp := by
        change householderReflect ν η - householderReflect ν σ ∈ _; rw [← hv3]; exact hv_supp
      rw [hv3, gp₃ hp]
      exact mul_ne_zero (hb_ne σ hσ.1) (hb_ne (-η) hneg_η)

/-- Existence of a homogeneous solution nonvanishing on an entire connected component `C` of
`couplingGraph k₀ ω ν` whenever `C` meets `nondegYTwo k₀ ω ν` and is disjoint from
`regionYOne k₀ ω ν`. -/
theorem exists_isHomSolution_ne_zero_of_component {k₀ : ℝ} {ω ν : Euc 2} (hν : ‖ν‖ = 1)
    {b : Euc 2 → ℂ} (hb_rec : IsReciprocalOnSigmaTwo k₀ ω ν b)
    (hb_ne : ∀ σ ∈ sigmaTwo k₀ ω ν, b σ ≠ 0)
    {C : (couplingGraph k₀ ω ν).ConnectedComponent}
    (hC_nd : ∃ u ∈ C, u.1 ∈ nondegYTwo k₀ ω ν)
    (hC_disj : ∀ v ∈ C, v.1 ∉ regionYOne k₀ ω ν) :
    ∃ g : Euc 2 → ℂ, IsHomSolution k₀ ω ν b g ∧ ∀ v ∈ C, g v.1 ≠ 0 := by
  rcases connectedComponent_classification_of_mem_nondegYTwo hν hC_nd with
    h1 | h2 | h3 | h4
  · exact exists_isHomSolution_ne_zero_of_isOneEdgeComponent hν hb_rec hb_ne h1 hC_disj
  · rcases (isTwoEdgeComponent_def k₀ ω ν C).1 h2 with
      ⟨η, hη, σ, hσ, _, _, hnd, hsupp, _⟩
    refine exists_isHomSolution_ne_zero_of_quadruple_subset hν hb_rec hb_ne hC_disj hη hσ hnd
      ?_ (by rw [hsupp]; simp)
    rw [hsupp]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  · rcases (isThreeEdgeComponent_def k₀ ω ν C).1 h3 with
      ⟨η, hη, σ, hσ, _, _, hnd, hsupp, _⟩
    exact exists_isHomSolution_ne_zero_of_quadruple_subset hν hb_rec hb_ne hC_disj hη hσ hnd
      (by rw [hsupp]) (by rw [hsupp]; simp)
  · rcases (isFourEdgeComponent_def k₀ ω ν C).1 h4 with
      ⟨η, hη, σ, hσ, _, _, hnd, hsupp, _⟩
    exact exists_isHomSolution_ne_zero_of_quadruple_subset hν hb_rec hb_ne hC_disj hη hσ hnd
      (by rw [hsupp]) (by rw [hsupp]; simp)

/-- Non-uniqueness on four-edge connected components (`\label{thm:circle_system}`): every vertex
in a four-edge component admits a homogeneous solution nonvanishing at that vertex. -/
theorem exists_isHomSolution_ne_zero_of_isFourEdgeComponent {k₀ : ℝ} {ω ν : Euc 2}
    (hν : ‖ν‖ = 1) {b : Euc 2 → ℂ} (hb_rec : IsReciprocalOnSigmaTwo k₀ ω ν b)
    (hb_ne : ∀ σ ∈ sigmaTwo k₀ ω ν, b σ ≠ 0)
    {C : (couplingGraph k₀ ω ν).ConnectedComponent}
    (hC : IsFourEdgeComponent k₀ ω ν C) :
    ∀ y ∈ Subtype.val '' C.supp, ∃ g : Euc 2 → ℂ, IsHomSolution k₀ ω ν b g ∧ g y ≠ 0 := by
  rcases (isFourEdgeComponent_def k₀ ω ν C).1 hC with
    ⟨η, _, σ, _, _, _, hnd, hsupp, _⟩
  have hmem : η - σ ∈ Subtype.val '' C.supp := by rw [hsupp]; simp
  rcases hmem with ⟨u, huC, hu_eq⟩
  obtain ⟨g, hg_sol, hg_ne⟩ := exists_isHomSolution_ne_zero_of_component hν hb_rec hb_ne
    ⟨u, huC, hu_eq ▸ hnd⟩ (notMem_regionYOne_of_isFourEdgeComponent hν hC)
  rintro y ⟨v, hvC, rfl⟩
  exact ⟨g, hg_sol, hg_ne v hvC⟩

/-! ### Measure-zero degenerate set in two dimensions -/

private lemma volume_badSetS_eq_zero {k₀ : ℝ} {ω ν : Euc 2} (hν : ‖ν‖ = 1) :
    MeasureTheory.volume (badSetS k₀ ω ν) = 0 := by
  let νPerp : Euc 2 := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -ν 1 else ν 0)
  have hν0 : ν ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hν
    norm_num at hν
  have hνPerp_norm : ‖νPerp‖ = 1 := by
    have hsq : ‖νPerp‖ ^ 2 = ‖ν‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [νPerp]
      ring
    rw [hν, one_pow] at hsq
    nlinarith [norm_nonneg νPerp]
  have hνPerp0 : νPerp ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hνPerp_norm
    norm_num at hνPerp_norm
  have hνPerp_inner : ⟪ν, νPerp⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [νPerp]
    ring
  have hcircle_orth : ∀ x : Euc 2, ‖x‖ = k₀ → ⟪x, ν⟫_ℝ = 0 →
      x = k₀ • νPerp ∨ x = -(k₀ • νPerp) := by
    intro x hxn hx_inner
    have hk₀ : 0 ≤ k₀ := hxn ▸ norm_nonneg x
    have hx_orth : ⟪ν, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact hx_inner
    have hx_span : x ∈ ℝ ∙ νPerp :=
      Submodule.mem_span_singleton_of_inner_eq_zero_of_inner_eq_zero hν0 hνPerp0 hx_orth
        hνPerp_inner
    rcases Submodule.mem_span_singleton.1 hx_span with ⟨c, rfl⟩
    have hc_abs : |c| = k₀ := by
      rw [norm_smul, Real.norm_eq_abs, hνPerp_norm, mul_one] at hxn
      exact hxn
    rcases (abs_eq hk₀).1 hc_abs with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (neg_smul k₀ νPerp)
  have hsub : badSetS k₀ ω ν ⊆
      Metric.sphere (k₀ • νPerp) k₀ ∪ Metric.sphere (-(k₀ • νPerp)) k₀ := by
    intro y hy
    rcases (mem_badSetS).1 hy with ⟨η, hη, σ, hσ, rfl, h0 | h0⟩
    · have hηn : ‖η‖ = k₀ := norm_eq_of_mem_hemisphere hη
      have hσn : ‖σ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
      rcases hcircle_orth η hηn h0 with hpos | hneg
      · left; rw [Metric.mem_sphere, dist_eq_norm, ← hpos]; simp [hσn]
      · right; rw [Metric.mem_sphere, dist_eq_norm, ← hneg]; simp [hσn]
    · have hηn : ‖η‖ = k₀ := norm_eq_of_mem_hemisphere hη
      have hσn : ‖σ‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ)
      rcases hcircle_orth σ hσn h0 with hpos | hneg
      · right; rw [Metric.mem_sphere, dist_eq_norm, ← hpos]; simp [hηn]
      · left; rw [Metric.mem_sphere, dist_eq_norm, hneg]; simp [hηn]
  refine MeasureTheory.measure_mono_null hsub ?_
  exact MeasureTheory.measure_union_null
    (MeasureTheory.Measure.addHaar_sphere MeasureTheory.volume (k₀ • νPerp) k₀)
    (MeasureTheory.Measure.addHaar_sphere MeasureTheory.volume (-(k₀ • νPerp)) k₀)

/-- The degenerate points `regionYTwo k₀ ω ν \ nondegYTwo k₀ ω ν` have two-dimensional Lebesgue
measure zero whenever `‖ν‖ = 1`. -/
theorem volume_regionYTwo_sdiff_nondegYTwo_eq_zero (k₀ : ℝ) (ω : Euc 2) {ν : Euc 2}
    (hν : ‖ν‖ = 1) :
    MeasureTheory.volume (regionYTwo k₀ ω ν \ nondegYTwo k₀ ω ν) = 0 := by
  have hsub : regionYTwo k₀ ω ν \ nondegYTwo k₀ ω ν ⊆
      Metric.sphere (0 : Euc 2) (2 * k₀) ∪ badSetS k₀ ω ν ∪
        ((ℝ ∙ ν : Submodule ℝ (Euc 2))ᗮ : Set (Euc 2)) ∪
        ((ℝ ∙ ν : Submodule ℝ (Euc 2)) : Set (Euc 2)) := by
    rintro y ⟨hy_reg, hy_not⟩
    rw [mem_nondegYTwo] at hy_not
    have hnorm : ‖y‖ ≤ 2 * k₀ := norm_le_of_mem_regionYTwo hy_reg
    by_cases hlt : ‖y‖ < 2 * k₀
    · by_cases hbad : y ∈ badSetS k₀ ω ν
      · left; left; right; exact hbad
      · by_cases hinner : ⟪y, ν⟫_ℝ = 0
        · left; right
          rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
          exact hinner
        · right
          by_contra hspan
          exact hy_not ⟨hy_reg, hlt, hbad, hinner, hspan⟩
    · left; left; left
      rw [Metric.mem_sphere, dist_zero_right]
      exact le_antisymm hnorm (not_lt.1 hlt)
  have horth_ne : (ℝ ∙ ν : Submodule ℝ (Euc 2))ᗮ ≠ ⊤ := by
    intro htop
    have hmem : ν ∈ (ℝ ∙ ν : Submodule ℝ (Euc 2))ᗮ := htop ▸ Submodule.mem_top
    have h0 : ⟪ν, ν⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal_singleton_iff_inner_left).1 hmem
    rw [real_inner_self_eq_norm_sq, hν, one_pow] at h0
    norm_num at h0
  have hspan_ne : (ℝ ∙ ν : Submodule ℝ (Euc 2)) ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank ℝ (Euc 2) ≤ 1 := by
      calc
        Module.finrank ℝ (Euc 2) = Module.finrank ℝ (⊤ : Submodule ℝ (Euc 2)) :=
          (_root_.finrank_top ℝ (Euc 2)).symm
        _ = Module.finrank ℝ (ℝ ∙ ν : Submodule ℝ (Euc 2)) := by rw [← htop]
        _ ≤ ({ν} : Set (Euc 2)).ncard := finrank_span_le_ncard _ (Set.finite_singleton ν)
        _ ≤ 1 := by simp
    have h2 : Module.finrank ℝ (Euc 2) = 2 := finrank_euclideanSpace_fin
    linarith
  refine MeasureTheory.measure_mono_null hsub ?_
  refine MeasureTheory.measure_union_null (MeasureTheory.measure_union_null
    (MeasureTheory.measure_union_null
      (MeasureTheory.Measure.addHaar_sphere MeasureTheory.volume 0 (2 * k₀))
      (volume_badSetS_eq_zero hν))
    (MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _ horth_ne))
    (MeasureTheory.Measure.addHaar_submodule MeasureTheory.volume _ hspan_ne)

/-! ### Measurability of `regionYOne`, `regionYTwo`, and `tildeY` -/

private lemma isSigmaCompact_hemisphere (k₀ : ℝ) (v : Euc 2) :
    IsSigmaCompact (hemisphere k₀ v) := by
  have heq : hemisphere k₀ v =
      ⋃ n : ℕ, Metric.sphere (0 : Euc 2) k₀ ∩ {x | (1 / ((n : ℝ) + 1)) ≤ ⟪x, v⟫_ℝ} := by
    ext x
    simp only [mem_hemisphere, Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_sphere,
      dist_zero_right, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hpos⟩
      rcases exists_nat_one_div_lt hpos with ⟨n, hn⟩
      exact ⟨n, hx, hn.le⟩
    · rintro ⟨n, hx, hn⟩
      exact ⟨hx, lt_of_lt_of_le (by positivity) hn⟩
  rw [heq]
  refine isSigmaCompact_iUnion_of_isCompact _ fun n ↦ (isCompact_sphere (0 : Euc 2) k₀).inter_right
    (isClosed_le continuous_const (continuous_id.inner continuous_const))

private lemma isSigmaCompact_inter_of_isSigmaCompact {s t : Set (Euc 2)}
    (hs : IsSigmaCompact s) (ht : IsSigmaCompact t) : IsSigmaCompact (s ∩ t) := by
  rcases hs with ⟨K, hK, rfl⟩
  rcases ht with ⟨L, hL, rfl⟩
  have heq : (⋃ m, K m) ∩ (⋃ n, L n) = ⋃ p : ℕ × ℕ, K p.1 ∩ L p.2 := by
    ext x
    simp [Set.mem_iUnion]
  rw [heq]
  exact isSigmaCompact_iUnion_of_isCompact _ fun p ↦ (hK p.1).inter (hL p.2)

private lemma isSigmaCompact_inter_iUnion_isClosed {s : Set (Euc 2)} {F : ℕ → Set (Euc 2)}
    (hs : IsSigmaCompact s) (hF : ∀ n, IsClosed (F n)) : IsSigmaCompact (s ∩ ⋃ n, F n) := by
  rcases hs with ⟨K, hK, rfl⟩
  have heq : (⋃ m, K m) ∩ (⋃ n, F n) = ⋃ p : ℕ × ℕ, K p.1 ∩ F p.2 := by
    ext x
    simp [Set.mem_iUnion]
  rw [heq]
  exact isSigmaCompact_iUnion_of_isCompact _ fun p ↦ (hK p.1).inter_right (hF p.2)

private lemma isSigmaCompact_inter_hemisphere_compl {s : Set (Euc 2)} (hs : IsSigmaCompact s)
    (k₀ : ℝ) (ν v : Euc 2) :
    IsSigmaCompact (s ∩ (householderReflect ν) ⁻¹' (hemisphere k₀ v)ᶜ) := by
  let F : ℕ → Set (Euc 2) := fun n ↦
    {x | ⟪x, v⟫_ℝ ≤ 0} ∪ {x | ‖x‖ ≤ k₀ - 1 / ((n : ℝ) + 1)} ∪
      {x | k₀ + 1 / ((n : ℝ) + 1) ≤ ‖x‖}
  have hF_closed : ∀ n, IsClosed ((householderReflect ν) ⁻¹' F n) := by
    intro n
    refine ((isClosed_le (continuous_id.inner continuous_const) continuous_const).union
      (isClosed_le continuous_norm continuous_const)).union
      (isClosed_le continuous_const continuous_norm) |>.preimage (continuous_householderReflect ν)
  have hcompl : (hemisphere k₀ v)ᶜ = ⋃ n, F n := by
    ext x
    simp only [Set.mem_compl_iff, mem_hemisphere, not_and, not_lt, Set.mem_iUnion,
      Set.mem_union, Set.mem_ofPred_eq, F]
    constructor
    · intro hx
      by_cases hnorm : ‖x‖ = k₀
      · exact ⟨0, Or.inl (Or.inl (hx hnorm))⟩
      · rcases ne_iff_lt_or_gt.1 hnorm with hlt | hgt
        · rcases exists_nat_one_div_lt (sub_pos.2 hlt) with ⟨n, hn⟩
          exact ⟨n, Or.inl (Or.inr (by linarith))⟩
        · rcases exists_nat_one_div_lt (sub_pos.2 hgt) with ⟨n, hn⟩
          exact ⟨n, Or.inr (by linarith)⟩
    · rintro ⟨n, (hinner | hlt) | hgt⟩ hnorm
      · exact hinner
      · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
  rw [hcompl, Set.preimage_iUnion]
  exact isSigmaCompact_inter_iUnion_isClosed hs hF_closed

private lemma isSigmaCompact_sigmaTwo (k₀ : ℝ) (ω ν : Euc 2) :
    IsSigmaCompact (sigmaTwo k₀ ω ν) := by
  have heq : sigmaTwo k₀ ω ν =
      hemisphere k₀ ω ∩
        ⋃ n : ℕ, (householderReflect ν) ⁻¹'
          (Metric.sphere (0 : Euc 2) k₀ ∩ {x | 1 / ((n : ℝ) + 1) ≤ ⟪x, ω⟫_ℝ}) := by
    ext x
    simp only [mem_sigmaTwo, mem_hemisphere, Set.mem_inter_iff, Set.mem_iUnion,
      Set.mem_preimage, Metric.mem_sphere, dist_zero_right, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, ⟨hH1, hH2⟩⟩
      rcases exists_nat_one_div_lt hH2 with ⟨n, hn⟩
      exact ⟨⟨hx1, hx2⟩, n, hH1, hn.le⟩
    · rintro ⟨⟨hx1, hx2⟩, n, hH1, hn⟩
      exact ⟨⟨hx1, hx2⟩, hH1, lt_of_lt_of_le (by positivity) hn⟩
  rw [heq]
  refine isSigmaCompact_inter_iUnion_isClosed (isSigmaCompact_hemisphere k₀ ω) fun n ↦ ?_
  exact ((Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : Euc 2) k₀)).inter
    (isClosed_le continuous_const (continuous_id.inner continuous_const))).preimage
    (continuous_householderReflect ν)

private lemma isSigmaCompact_sigmaOne (k₀ : ℝ) (ω ν : Euc 2) :
    IsSigmaCompact (sigmaOne k₀ ω ν) := by
  have heq : sigmaOne k₀ ω ν =
      hemisphere k₀ ω ∩ (householderReflect ν) ⁻¹' (hemisphere k₀ ω)ᶜ := by
    ext x
    simp [mem_sigmaOne]
  rw [heq]
  exact isSigmaCompact_inter_hemisphere_compl (isSigmaCompact_hemisphere k₀ ω) k₀ ν ω

private lemma isSigmaCompact_prod {s t : Set (Euc 2)}
    (hs : IsSigmaCompact s) (ht : IsSigmaCompact t) : IsSigmaCompact (s ×ˢ t) := by
  rcases hs with ⟨K, hK, rfl⟩
  rcases ht with ⟨L, hL, rfl⟩
  have heq : (⋃ m, K m) ×ˢ (⋃ n, L n) = ⋃ p : ℕ × ℕ, K p.1 ×ˢ L p.2 := by
    ext ⟨x, y⟩
    simp [Set.mem_iUnion]
  rw [heq]
  exact isSigmaCompact_iUnion_of_isCompact _ fun p ↦ (hK p.1).prod (hL p.2)

private lemma isSigmaCompact_measurableSet {s : Set (Euc 2)} (hs : IsSigmaCompact s) :
    MeasurableSet s := by
  rcases hs with ⟨K, hK, rfl⟩
  exact MeasurableSet.iUnion fun n ↦ (hK n).measurableSet

/-- Borel measurability of `regionYOne k₀ ω ν` in `Euc 2`. -/
theorem measurableSet_regionYOne (k₀ : ℝ) (ω ν : Euc 2) :
    MeasurableSet (regionYOne k₀ ω ν) := by
  have himg : regionYOne k₀ ω ν =
      (fun p : Euc 2 × Euc 2 ↦ p.1 - p.2) ''
        (hemisphere k₀ (stdLastBasis 2) ×ˢ sigmaOne k₀ ω ν) := by
    ext y
    simp only [mem_regionYOne, Set.mem_image, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨η, hη, σ, hσ, rfl⟩; exact ⟨η, σ, ⟨hη, hσ⟩, rfl⟩
    · rintro ⟨η, σ, ⟨hη, hσ⟩, rfl⟩; exact ⟨η, hη, σ, hσ, rfl⟩
  rw [himg]
  refine isSigmaCompact_measurableSet ((isSigmaCompact_prod
    (isSigmaCompact_hemisphere k₀ (stdLastBasis 2)) (isSigmaCompact_sigmaOne k₀ ω ν)).image
    (continuous_fst.sub continuous_snd))

/-- Borel measurability of `regionYTwo k₀ ω ν` in `Euc 2`. -/
theorem measurableSet_regionYTwo (k₀ : ℝ) (ω ν : Euc 2) :
    MeasurableSet (regionYTwo k₀ ω ν) := by
  have himg : regionYTwo k₀ ω ν =
      (fun p : Euc 2 × Euc 2 ↦ p.1 - p.2) ''
        (hemisphere k₀ (stdLastBasis 2) ×ˢ sigmaTwo k₀ ω ν) := by
    ext y
    simp only [mem_regionYTwo, Set.mem_image, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨η, hη, σ, hσ, rfl⟩; exact ⟨η, σ, ⟨hη, hσ⟩, rfl⟩
    · rintro ⟨η, σ, ⟨hη, hσ⟩, rfl⟩; exact ⟨η, hη, σ, hσ, rfl⟩
  rw [himg]
  refine isSigmaCompact_measurableSet ((isSigmaCompact_prod
    (isSigmaCompact_hemisphere k₀ (stdLastBasis 2)) (isSigmaCompact_sigmaTwo k₀ ω ν)).image
    (continuous_fst.sub continuous_snd))

/-- Borel measurability of `tildeY k₀ ω ν` in `Euc 2`. -/
theorem measurableSet_tildeY (k₀ : ℝ) (ω ν : Euc 2) :
    MeasurableSet (tildeY k₀ ω ν) := by
  have hneg : IsSigmaCompact (-sigmaOne k₀ ω ν) := by
    have heq : -sigmaOne k₀ ω ν = (fun x : Euc 2 ↦ -x) '' sigmaOne k₀ ω ν := by
      ext x
      simp only [Set.mem_neg, Set.mem_image]
      constructor
      · intro hx; exact ⟨-x, hx, neg_neg x⟩
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    rw [heq]
    exact (isSigmaCompact_sigmaOne k₀ ω ν).image continuous_neg
  have hleft : IsSigmaCompact ((-sigmaOne k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2)) :=
    isSigmaCompact_inter_of_isSigmaCompact hneg (isSigmaCompact_hemisphere k₀ (stdLastBasis 2))
  have hright : IsSigmaCompact
      (sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2) ∩
        (householderReflect ν) ⁻¹' (hemisphere k₀ (-stdLastBasis 2))ᶜ) :=
    isSigmaCompact_inter_hemisphere_compl
      (isSigmaCompact_inter_of_isSigmaCompact (isSigmaCompact_sigmaTwo k₀ ω ν)
        (isSigmaCompact_hemisphere k₀ (-stdLastBasis 2)))
      k₀ ν (-stdLastBasis 2)
  have himg : tildeY k₀ ω ν =
      (fun p : Euc 2 × Euc 2 ↦ p.1 - householderReflect ν p.2) ''
        (((-sigmaOne k₀ ω ν) ∩ hemisphere k₀ (stdLastBasis 2)) ×ˢ
          (sigmaTwo k₀ ω ν ∩ hemisphere k₀ (-stdLastBasis 2) ∩
            (householderReflect ν) ⁻¹' (hemisphere k₀ (-stdLastBasis 2))ᶜ)) := by
    ext y
    simp only [mem_tildeY, Set.mem_image, Set.mem_prod, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_compl_iff, Prod.exists]
    constructor
    · rintro ⟨η, hη, σ, hσ, hH, rfl⟩
      exact ⟨η, σ, ⟨hη, ⟨hσ, hH⟩⟩, rfl⟩
    · rintro ⟨η, σ, ⟨hη, ⟨hσ, hH⟩⟩, rfl⟩
      exact ⟨η, hη, σ, hσ, hH, rfl⟩
  rw [himg]
  exact isSigmaCompact_measurableSet
    ((isSigmaCompact_prod hleft hright).image
      (continuous_fst.sub ((continuous_householderReflect ν).comp continuous_snd)))

/-! ### Characterization and uniqueness theorem (`\label{thm:uq1}`) -/

/-- The origin `0` never belongs to `tildeY k₀ ω ν`. -/
theorem zero_notMem_tildeY (k₀ : ℝ) (ω ν : Euc 2) :
    (0 : Euc 2) ∉ tildeY k₀ ω ν := by
  intro hy
  rcases mem_tildeY.1 hy with ⟨η, hη, σ, hσ, _, h0⟩
  have heq : η = householderReflect ν σ := eq_of_sub_eq_zero h0.symm
  have hpos1 : 0 < ⟪-η, ω⟫_ℝ :=
    inner_pos_of_mem_hemisphere (sigmaOne_subset_hemisphere _ _ _ (Set.mem_neg.1 hη.1))
  have hpos2 : 0 < ⟪householderReflect ν σ, ω⟫_ℝ :=
    inner_pos_of_mem_hemisphere (mem_sigmaTwo.1 hσ.1).2
  rw [inner_neg_left, heq] at hpos1
  linarith

/-- Whenever `‖ν‖ = 1`, `tildeY k₀ ω ν` is a subset of `regionYTwo k₀ ω ν`. -/
theorem tildeY_subset_regionYTwo (k₀ : ℝ) (ω : Euc 2) {ν : Euc 2} (hν : ‖ν‖ = 1) :
    tildeY k₀ ω ν ⊆ regionYTwo k₀ ω ν := by
  intro y hy
  rcases mem_tildeY.1 hy with ⟨η, hη, σ, hσ, _, rfl⟩
  exact mem_regionYTwo.2
    ⟨η, hη.2, householderReflect ν σ, (householderReflect_mem_sigmaTwo_iff hν).2 hσ.1, rfl⟩

/-- Whenever `‖ν‖ = 1`, `tildeY k₀ ω ν` is a subset of `regionYTwo k₀ ω ν \ regionYOne k₀ ω ν`. -/
theorem tildeY_subset_regionYTwo_sdiff_regionYOne (k₀ : ℝ) (ω : Euc 2) {ν : Euc 2}
    (hν : ‖ν‖ = 1) :
    tildeY k₀ ω ν ⊆ regionYTwo k₀ ω ν \ regionYOne k₀ ω ν := by
  intro y hy
  refine ⟨tildeY_subset_regionYTwo k₀ ω hν hy, fun hy_Y1 ↦ ?_⟩
  have hy_nz : y ≠ 0 := fun h0 ↦ zero_notMem_tildeY k₀ ω ν (h0 ▸ hy)
  have hy_int : y ∈ (regionYOne k₀ ω ν ∩ regionYTwo k₀ ω ν) \ {0} :=
    ⟨⟨hy_Y1, tildeY_subset_regionYTwo k₀ ω hν hy⟩, hy_nz⟩
  rw [regionYOne_inter_regionYTwo_sdiff_zero] at hy_int
  rcases hy_int with ⟨η', hη', σ', hσ', hy_eq1⟩
  rcases mem_tildeY.1 hy with ⟨η, hη, σ, hσ, hH_not, hy_eq2⟩
  have hηn : ‖η‖ = k₀ := norm_eq_of_mem_hemisphere hη.2
  have hHσn : ‖householderReflect ν σ‖ = k₀ := by
    rw [norm_householderReflect hν]
    exact norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ.1)
  have hη'n : ‖η'‖ = k₀ := norm_eq_of_mem_hemisphere hη'.2
  have hσ'n : ‖σ'‖ = k₀ := norm_eq_of_mem_hemisphere (sigmaTwo_subset_hemisphere _ _ _ hσ'.1)
  rcases two_dim_sphere_diff_eq_cases hy_nz hηn hHσn hη'n hσ'n hy_eq2.symm hy_eq1.symm with
    ⟨_, hσ_eq⟩ | ⟨_, hσ_eq⟩
  · exact hH_not (hσ_eq ▸ hσ'.2)
  · have hη_S1 : -η ∈ sigmaOne k₀ ω ν := Set.mem_neg.1 hη.1
    have hη_S2 : -η ∈ sigmaTwo k₀ ω ν := hσ_eq.symm ▸ hσ'.1
    exact (Set.disjoint_left.1 (disjoint_sigmaOne_sigmaTwo k₀ ω ν)) hη_S1 hη_S2

/-- Every homogeneous solution vanishes everywhere on `regionYOne k₀ ω ν ∪ tildeY k₀ ω ν`
whenever `‖ν‖ = 1` and `b` vanishes nowhere on `sigmaTwo k₀ ω ν`. -/
theorem eq_zero_on_regionYOne_union_tildeY {k₀ : ℝ} {ω ν : Euc 2} (hν : ‖ν‖ = 1)
    {b g : Euc 2 → ℂ} (hb_ne : ∀ σ ∈ sigmaTwo k₀ ω ν, b σ ≠ 0)
    (hg : IsHomSolution k₀ ω ν b g) :
    ∀ y ∈ regionYOne k₀ ω ν ∪ tildeY k₀ ω ν, g y = 0 := by
  rintro y (hy1 | hy2)
  · exact eq_zero_on_regionYOne_of_isHomSolution hg y hy1
  · rcases mem_tildeY.1 hy2 with ⟨η, hη, σ, hσ, _, rfl⟩
    have hHσ : householderReflect ν σ ∈ sigmaTwo k₀ ω ν :=
      (householderReflect_mem_sigmaTwo_iff hν).2 hσ.1
    have heq := ((isHomSolution_def k₀ ω ν b g).1 hg).2 η hη.2 (householderReflect ν σ) hHσ
    rw [householderReflect_householderReflect hν] at heq
    have hY1 : η - σ ∈ regionYOne k₀ ω ν :=
      mem_regionYOne.2 ⟨-σ, neg_mem_hemisphere_iff.2 hσ.2, -η, Set.mem_neg.1 hη.1, by abel⟩
    rw [eq_zero_on_regionYOne_of_isHomSolution hg _ hY1, add_zero, mul_eq_zero] at heq
    exact heq.resolve_left (hb_ne _ hHσ)

/-- Uniqueness on `regionYOne k₀ ω ν ∪ tildeY k₀ ω ν` (`\label{thm:uq1}` (i)): every homogeneous
solution vanishes Lebesgue almost everywhere on `regionYOne k₀ ω ν ∪ tildeY k₀ ω ν`. -/
theorem ae_eq_zero_on_regionYOne_union_tildeY {k₀ : ℝ} {ω ν : Euc 2} (hν : ‖ν‖ = 1)
    {b g : Euc 2 → ℂ} (hb_ne : ∀ σ ∈ sigmaTwo k₀ ω ν, b σ ≠ 0)
    (hg : IsHomSolution k₀ ω ν b g) :
    ∀ᵐ y ∂(MeasureTheory.volume.restrict (regionYOne k₀ ω ν ∪ tildeY k₀ ω ν)), g y = 0 :=
  MeasureTheory.ae_restrict_of_forall_mem
    ((measurableSet_regionYOne k₀ ω ν).union (measurableSet_tildeY k₀ ω ν))
    (eq_zero_on_regionYOne_union_tildeY hν hb_ne hg)

/-- Measure-zero formulation of `\label{thm:uq1}` (i): the nonvanishing set of any homogeneous
solution inside `regionYOne k₀ ω ν ∪ tildeY k₀ ω ν` has Lebesgue measure zero. -/
theorem volume_ne_zero_on_regionYOne_union_tildeY_eq_zero {k₀ : ℝ} {ω ν : Euc 2} (hν : ‖ν‖ = 1)
    {b g : Euc 2 → ℂ} (hb_ne : ∀ σ ∈ sigmaTwo k₀ ω ν, b σ ≠ 0)
    (hg : IsHomSolution k₀ ω ν b g) :
    MeasureTheory.volume {y ∈ regionYOne k₀ ω ν ∪ tildeY k₀ ω ν | g y ≠ 0} = 0 := by
  have hempty : {y ∈ regionYOne k₀ ω ν ∪ tildeY k₀ ω ν | g y ≠ 0} = ∅ := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    exact eq_zero_on_regionYOne_union_tildeY hν hb_ne hg y
  rw [hempty, MeasureTheory.measure_empty]

/-- Pointwise non-uniqueness on `nondegYTwo k₀ ω ν \ (regionYOne k₀ ω ν ∪ tildeY k₀ ω ν)`: for
every such point `y`, there exists a homogeneous solution `g` with `g y ≠ 0`. -/
theorem exists_isHomSolution_ne_zero_on_nondegYTwo_sdiff {k₀ : ℝ} {ω ν : Euc 2} (hν : ‖ν‖ = 1)
    {b : Euc 2 → ℂ} (hb_rec : IsReciprocalOnSigmaTwo k₀ ω ν b)
    (hb_ne : ∀ σ ∈ sigmaTwo k₀ ω ν, b σ ≠ 0) :
    ∀ y ∈ nondegYTwo k₀ ω ν \ (regionYOne k₀ ω ν ∪ tildeY k₀ ω ν),
      ∃ g : Euc 2 → ℂ, IsHomSolution k₀ ω ν b g ∧ g y ≠ 0 := by
  rintro y ⟨hy_nd, hy_not⟩
  have hy_not_Y1 : y ∉ regionYOne k₀ ω ν := fun h ↦ hy_not (Or.inl h)
  have hy_not_tilde : y ∉ tildeY k₀ ω ν := fun h ↦ hy_not (Or.inr h)
  let u : regionYTwo k₀ ω ν := ⟨y, nondegYTwo_subset_regionYTwo k₀ ω ν hy_nd⟩
  let C := (couplingGraph k₀ ω ν).connectedComponentMk u
  have huC : u ∈ C := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
  have hdisj : ∀ v ∈ C, v.1 ∉ regionYOne k₀ ω ν := by
    intro v hvC hv_Y1
    rcases component_inter_regionYOne_eq hν ⟨u, huC, hy_nd⟩ ⟨v, hvC, hv_Y1⟩ with
      ⟨η, hη, σ, hσ, _, _, hsupp, _, hsub_iff⟩
    have hy_mem : y ∈ ({η - σ, η - householderReflect ν σ} : Set (Euc 2)) := by
      rw [← hsupp]; exact ⟨u, huC, rfl⟩
    rcases hy_mem with rfl | hy_eq
    · exact hy_not_Y1
        (mem_regionYOne.2 ⟨-σ, neg_mem_hemisphere_iff.2 hσ.2, -η, Set.mem_neg.1 hη.1, by abel⟩)
    · by_cases hHσ : householderReflect ν σ ∈ hemisphere k₀ (-stdLastBasis 2)
      · have hmem_Y1 : η - householderReflect ν σ ∈ regionYOne k₀ ω ν :=
          (hsub_iff.2 hHσ) (by rw [hsupp]; simp)
        exact hy_not_Y1 (hy_eq ▸ hmem_Y1)
      · exact hy_not_tilde (mem_tildeY.2 ⟨η, hη, σ, hσ, hHσ, hy_eq⟩)
  obtain ⟨g, hg_sol, hg_ne⟩ := exists_isHomSolution_ne_zero_of_component hν hb_rec hb_ne
    ⟨u, huC, hy_nd⟩ hdisj
  exact ⟨g, hg_sol, hg_ne u huC⟩

/-- Non-uniqueness on `regionYTwo k₀ ω ν \ (regionYOne k₀ ω ν ∪ tildeY k₀ ω ν)`
(`\label{thm:uq1}` (ii)): for Lebesgue almost every point `y` in this set, there exists a
homogeneous solution `g` with `g y ≠ 0`. -/
theorem ae_exists_isHomSolution_ne_zero_on_regionYTwo_sdiff {k₀ : ℝ} {ω ν : Euc 2}
    (hν : ‖ν‖ = 1) {b : Euc 2 → ℂ} (hb_rec : IsReciprocalOnSigmaTwo k₀ ω ν b)
    (hb_ne : ∀ σ ∈ sigmaTwo k₀ ω ν, b σ ≠ 0) :
    ∀ᵐ y ∂(MeasureTheory.volume.restrict
        (regionYTwo k₀ ω ν \ (regionYOne k₀ ω ν ∪ tildeY k₀ ω ν))),
      ∃ g : Euc 2 → ℂ, IsHomSolution k₀ ω ν b g ∧ g y ≠ 0 := by
  have hs_meas : MeasurableSet (regionYTwo k₀ ω ν \ (regionYOne k₀ ω ν ∪ tildeY k₀ ω ν)) :=
    (measurableSet_regionYTwo k₀ ω ν).diff
      ((measurableSet_regionYOne k₀ ω ν).union (measurableSet_tildeY k₀ ω ν))
  have hae_mem : ∀ᵐ y ∂(MeasureTheory.volume.restrict
      (regionYTwo k₀ ω ν \ (regionYOne k₀ ω ν ∪ tildeY k₀ ω ν))),
      y ∈ regionYTwo k₀ ω ν \ (regionYOne k₀ ω ν ∪ tildeY k₀ ω ν) :=
    MeasureTheory.ae_restrict_mem hs_meas
  have hae_not_bad : ∀ᵐ y ∂(MeasureTheory.volume.restrict
      (regionYTwo k₀ ω ν \ (regionYOne k₀ ω ν ∪ tildeY k₀ ω ν))),
      y ∉ regionYTwo k₀ ω ν \ nondegYTwo k₀ ω ν := by
    refine MeasureTheory.ae_restrict_of_ae ?_
    rw [MeasureTheory.ae_iff]
    have heq : {y : Euc 2 | ¬y ∉ regionYTwo k₀ ω ν \ nondegYTwo k₀ ω ν} =
        regionYTwo k₀ ω ν \ nondegYTwo k₀ ω ν := by
      ext y
      simp
    rw [heq]
    exact volume_regionYTwo_sdiff_nondegYTwo_eq_zero k₀ ω hν
  refine (hae_mem.and hae_not_bad).mono fun y ⟨⟨hy_reg, hy_not⟩, hy_good⟩ ↦ ?_
  have hy_nd : y ∈ nondegYTwo k₀ ω ν := by
    by_contra h
    exact hy_good ⟨hy_reg, h⟩
  exact exists_isHomSolution_ne_zero_on_nondegYTwo_sdiff hν hb_rec hb_ne y ⟨hy_nd, hy_not⟩

/-- Measure-zero formulation of `\label{thm:uq1}` (ii): the points in
`regionYTwo k₀ ω ν \ (regionYOne k₀ ω ν ∪ tildeY k₀ ω ν)` where every homogeneous solution vanishes
have two-dimensional Lebesgue measure zero. -/
theorem volume_not_exists_isHomSolution_ne_zero_on_regionYTwo_sdiff_eq_zero
    {k₀ : ℝ} {ω ν : Euc 2} (hν : ‖ν‖ = 1) {b : Euc 2 → ℂ}
    (hb_rec : IsReciprocalOnSigmaTwo k₀ ω ν b) (hb_ne : ∀ σ ∈ sigmaTwo k₀ ω ν, b σ ≠ 0) :
    MeasureTheory.volume {y ∈ regionYTwo k₀ ω ν \ (regionYOne k₀ ω ν ∪ tildeY k₀ ω ν) |
      ¬ ∃ g : Euc 2 → ℂ, IsHomSolution k₀ ω ν b g ∧ g y ≠ 0} = 0 := by
  refine MeasureTheory.measure_mono_null (fun y hy ↦ ?_)
    (volume_regionYTwo_sdiff_nondegYTwo_eq_zero k₀ ω hν)
  rcases hy with ⟨⟨hy_reg, hy_not⟩, hno⟩
  refine ⟨hy_reg, fun hy_nd ↦ hno ?_⟩
  exact exists_isHomSolution_ne_zero_on_nondegYTwo_sdiff hν hb_rec hb_ne y ⟨hy_nd, hy_not⟩

end Papers.arxiv_2602_17344

end
