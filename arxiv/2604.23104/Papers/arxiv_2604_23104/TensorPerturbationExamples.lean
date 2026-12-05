module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Linghao Zhang, Ioana Dumitriu, and Jiawang Nie,
"Rank One Completion for Higher Order Tensors", arXiv:2604.23104 (v1),
https://arxiv.org/abs/2604.23104. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2604_23104.TensorPerturbation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Errata Counterexamples and Non-Vacuity Witness for Theorem 5.1

Formalizes the Section 5 errata counterexamples and `3 × 3 × 3` tree non-vacuity witness for
`arXiv:2604.23104v1` inside `namespace Papers.arxiv_2604_23104`, under standard Lean axioms:

1. **General vacuity disproof of literal Hypothesis 5.1(b)**:
   `not_allStepsMinSVGap_of_completable` and `not_allStepsMinSVGap_of_determinable`.
2. **Concrete `3 × 3 × 3` cycle-instability counterexample**:
   `cyclePerturbCounterexample_step1_unstable`.
3. **Intended-domain `3 × 3 × 3` tree non-vacuity witness**:
   `treePerturbWitness_nonvacuous`.

## Formalization Notes

* In Theorem 5.1 (`\label{thm:tensor_perturb}`, `arXiv:2604.23104v1` lines 1766–1805), under the
  standing hypotheses (`m ≥ 2`, mode-full `Ω`, nonzero observed entries, rank-one completable
  `(A, Ω)`), every mode flattening `B_j^{(i)}` has a nontrivial nullvector and hence
  `minSingularValue (B_j^{(i)}) = 0`, so literal Hypothesis (b)
  (`min_{i ≠ k_j} σ_min(B_j^{(i)}) ≥ σ_min(B_j^{(k_j)}) + μ_j` with `μ_j > 0`) is unsatisfiable
  (`not_allStepsMinSVGap_of_completable`, `not_allStepsMinSVGap_of_determinable`).
* Moreover, when `Ω_j^{(k_j)}` contains an observation `4`-cycle while another flattening has an
  isolated underdetermined `K_{2,1}` component, arbitrarily small perturbations can raise
  `σ_min(\widetilde{B}_j^{(k_j)}) > 0` while `σ_min(\widetilde{B}_j^{(i)}) = 0`, causing unmodified
  Step 1 of Algorithm 4.1 to switch modes even when `singularValueGap` is strictly separated
  (`cyclePerturbCounterexample_step1_unstable`).
* Conversely, `treePerturbWitness_nonvacuous` exhibits a genuine incomplete `7`-entry `3 × 3 × 3`
  tree-flattening tensor satisfying all hypotheses of `thm_tensor_perturb_tree` and its
  perturbation bounds.
-/

public section

namespace Papers.arxiv_2604_23104

open Matrix
open scoped InnerProductSpace

section CounterexamplesAndWitnesses

/-- **General vacuity disproof of literal Hypothesis 5.1(b)**: for every nonempty observation set
`Ω` with nonzero observed entries on a rank-one completable tensor `(A, Ω)`, `¬ c.AllStepsMinSVGap`
holds for **every** execution chain `c : AlgChain P A Ω`. -/
theorem not_allStepsMinSVGap_of_completable {P : ModePred} {m : ℕ} {n : Fin m → ℕ}
    {A : ((t : Fin m) → Fin (n t)) → ℝ} {Ω : Finset ((t : Fin m) → Fin (n t))}
    (hΩ : Ω.Nonempty) (hA : ∀ idx ∈ Ω, A idx ≠ 0) (hcomp : IsTensorRankOneCompletable A Ω)
    (c : AlgChain P A Ω) : ¬ c.AllStepsMinSVGap := by
  revert hΩ hA hcomp
  induction c using AlgChain.induct with
  | @base n A Ω k₀ =>
    intro hΩ hA hcomp hmin; rw [AlgChain.allStepsMinSVGap_base] at hmin
    obtain ⟨μ, hμ, hgap⟩ := hmin
    let i : Fin 2 := ⟨1 - k₀.1, by omega⟩
    have hle := hgap i (by intro h; have := congrArg Fin.val h; dsimp [i] at this; omega)
    rw [minSingularValue_flatSysMatrix_eq_zero_of_completable hcomp hA hΩ k₀,
      minSingularValue_flatSysMatrix_eq_zero_of_completable hcomp hA hΩ i] at hle
    linarith
  | @step d n A Ω k₀ =>
    intro hΩ hA hcomp hmin; rw [AlgChain.allStepsMinSVGap_step] at hmin
    obtain ⟨⟨μ, hμ, hgap⟩, _⟩ := hmin
    let i : Fin (d + 3) := if k₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hi : i ≠ k₀ := by
      intro h; have hv := congrArg Fin.val h
      by_cases hk0 : k₀.1 = 0 <;> simp [i, hk0] at hv; exact hk0 hv.symm
    have hle := hgap i hi
    rw [minSingularValue_flatSysMatrix_eq_zero_of_completable hcomp hA hΩ k₀,
      minSingularValue_flatSysMatrix_eq_zero_of_completable hcomp hA hΩ i] at hle
    linarith

/-- Specialization of `not_allStepsMinSVGap_of_completable` under `IsRankOneDeterminable A Ω`. -/
theorem not_allStepsMinSVGap_of_determinable {P : ModePred} {m : ℕ} {n : Fin m → ℕ}
    {A : ((t : Fin m) → Fin (n t)) → ℝ} {Ω : Finset ((t : Fin m) → Fin (n t))}
    (hdet : IsRankOneDeterminable A Ω) (hA : ∀ idx ∈ Ω, A idx ≠ 0)
    (hcomp : IsTensorRankOneCompletable A Ω) (c : AlgChain P A Ω) : ¬ c.AllStepsMinSVGap :=
  not_allStepsMinSVGap_of_completable hdet.two_le_and_nonempty.2 hA hcomp c

private lemma obsSubmatrix_invariance_and_hub_connected {R_idx C_idx : Type*}
    [Fintype R_idx] [DecidableEq R_idx] [LinearOrder R_idx] [Fintype C_idx] [DecidableEq C_idx]
    (A : Matrix R_idx C_idx ℝ) {Ω : Finset (R_idx × C_idx)} {r₀ : R_idx}
    (hΩ : Ω.Nonempty) (hhub : ∀ j ∈ obsCols Ω, (r₀, j) ∈ Ω) :
    let A_sub : Matrix (obsRows Ω) (obsCols Ω) ℝ := Matrix.of fun i j ↦ A i.1 j.1
    let Ω_sub : Finset (obsRows Ω × obsCols Ω) := Finset.univ.filter fun p ↦ (p.1.1, p.2.1) ∈ Ω
    (obsBipartiteGraph Ω_sub).Connected ∧
      (IsRankOneExtractable A Ω ↔ IsRankOneExtractable A_sub Ω_sub) ∧
      (extractableSysMatrix A Ω).minSingularValue =
        (extractableSysMatrix A_sub Ω_sub).minSingularValue := by
  intro A_sub Ω_sub
  obtain ⟨⟨i_ne, j_ne⟩, hij_ne⟩ := hΩ
  let v₀ : obsRows Ω := ⟨r₀, mem_obsRows.mpr ⟨j_ne, hhub j_ne (mem_obsCols.mpr ⟨i_ne, hij_ne⟩)⟩⟩
  have hconn : (obsBipartiteGraph Ω_sub).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl v₀, fun w ↦ ?_⟩
    rcases w with r | c
    · obtain ⟨j, hj⟩ := mem_obsRows.mp r.2
      let cj : obsCols Ω := ⟨j, mem_obsCols.mpr ⟨r.1, hj⟩⟩
      exact (((obsBipartiteGraph_adj_inl_inr Ω_sub v₀ cj).mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhub j cj.2⟩)).reachable).trans
        (((obsBipartiteGraph_adj_inr_inl Ω_sub cj r).mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)).reachable)
    · exact ((obsBipartiteGraph_adj_inl_inr Ω_sub v₀ c).mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhub c.1 c.2⟩)).reachable
  let eObsR : obsRows Ω_sub ≃ obsRows Ω :=
    ⟨fun r ↦ r.1, fun r ↦ ⟨r, by
      obtain ⟨j, hj⟩ := mem_obsRows.mp r.2
      exact mem_obsRows.mpr ⟨⟨j, mem_obsCols.mpr ⟨r.1, hj⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  let eObsC : obsCols Ω_sub ≃ obsCols Ω :=
    ⟨fun c ↦ c.1, fun c ↦ ⟨c, by
      obtain ⟨i, hi⟩ := mem_obsCols.mp c.2
      exact mem_obsCols.mpr ⟨⟨i, mem_obsRows.mpr ⟨c.1, hi⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  let eSysR : ExtractableRowIdx Ω_sub ≃ ExtractableRowIdx Ω :=
    ⟨fun r ↦ ⟨(r.1.1.1, r.1.2.1.1, r.1.2.2.1),
      (Finset.mem_filter.mp r.2.1).2, (Finset.mem_filter.mp r.2.2.1).2, r.2.2.2⟩,
     fun r ↦ ⟨(⟨r.1.1, mem_obsCols.mpr ⟨r.1.2.1, r.2.1⟩⟩,
        ⟨r.1.2.1, mem_obsRows.mpr ⟨r.1.1, r.2.1⟩⟩, ⟨r.1.2.2, mem_obsRows.mpr ⟨r.1.1, r.2.2.1⟩⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2.2.1⟩, r.2.2.2⟩,
     fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  have hfin : Module.finrank ℝ (extractableSolSubspace A_sub Ω_sub) =
      Module.finrank ℝ (extractableSolSubspace A Ω) :=
    finrank_extractableSolSubspace_eq_of_obsEquiv eObsR eObsC
      (fun _ _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      (fun _ _ _ ↦ rfl)
  have hsub : extractableSysMatrix A_sub Ω_sub =
      (extractableSysMatrix A Ω).submatrix eSysR eObsR := by
    ext r s; simp [extractableSysMatrix_apply, A_sub, eSysR, eObsR]
  exact ⟨hconn, by rw [isRankOneExtractable_iff, isRankOneExtractable_iff, hfin],
    by rw [hsub, minSingularValue_submatrix_equiv]⟩

private lemma isRankOneExtractable_of_hub_row {R_idx C_idx : Type*}
    [Finite R_idx] [DecidableEq R_idx] [LinearOrder R_idx] [Finite C_idx] [DecidableEq C_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)} {r₀ : R_idx}
    (hΩ : Ω.Nonempty) (hhub : ∀ j ∈ obsCols Ω, (r₀, j) ∈ Ω)
    (hA : ∀ p ∈ Ω, A p.1 p.2 ≠ 0) (hcomp : IsMatrixRankOneCompletable A Ω) :
    IsRankOneExtractable A Ω := by
  cases nonempty_fintype R_idx; cases nonempty_fintype C_idx
  obtain ⟨hconn, hext_iff, _⟩ := obsSubmatrix_invariance_and_hub_connected A hΩ hhub
  obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := hΩ
  have : Nonempty (obsRows Ω) := ⟨⟨i₀, mem_obsRows.mpr ⟨j₀, hij₀⟩⟩⟩
  have : Nonempty (obsCols Ω) := ⟨⟨j₀, mem_obsCols.mpr ⟨i₀, hij₀⟩⟩⟩
  obtain ⟨a, b, hab⟩ := isMatrixRankOneCompletable_iff.mp hcomp
  exact hext_iff.mpr (isRankOneExtractable_of_connected_of_completable
    (fun p hp ↦ hA _ (Finset.mem_filter.mp hp).2) hconn
    (isMatrixRankOneCompletable_iff.mpr ⟨fun i ↦ a i.1, fun j ↦ b j.1,
      isMatrixRankOneCompletion_iff.mpr fun p hp ↦
        isMatrixRankOneCompletion_iff.mp hab _ (Finset.mem_filter.mp hp).2⟩))

private lemma minSingularValue_pos_of_hub_row_of_four_cycle_mismatch {R_idx C_idx : Type*}
    [Fintype R_idx] [DecidableEq R_idx] [LinearOrder R_idx] [Fintype C_idx] [DecidableEq C_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)} {r₀ i₁ i₂ : R_idx} {j₁ j₂ : C_idx}
    (hΩ : Ω.Nonempty) (hhub : ∀ j ∈ obsCols Ω, (r₀, j) ∈ Ω) (hA : ∀ p ∈ Ω, A p.1 p.2 ≠ 0)
    (hi₁j₁ : (i₁, j₁) ∈ Ω) (hi₂j₁ : (i₂, j₁) ∈ Ω)
    (hi₁j₂ : (i₁, j₂) ∈ Ω) (hi₂j₂ : (i₂, j₂) ∈ Ω)
    (hmismatch : A i₁ j₁ * A i₂ j₂ ≠ A i₂ j₁ * A i₁ j₂) :
    0 < (extractableSysMatrix A Ω).minSingularValue := by
  obtain ⟨hconn, _, hmin_eq⟩ := obsSubmatrix_invariance_and_hub_connected A hΩ hhub
  rw [hmin_eq]
  exact minSingularValue_extractableSysMatrix_pos_of_connected_of_four_cycle_mismatch hconn
    (fun p hp ↦ hA _ (Finset.mem_filter.mp hp).2)
    (i₁ := ⟨i₁, mem_obsRows.mpr ⟨j₁, hi₁j₁⟩⟩) (i₂ := ⟨i₂, mem_obsRows.mpr ⟨j₁, hi₂j₁⟩⟩)
    (j₁ := ⟨j₁, mem_obsCols.mpr ⟨i₁, hi₁j₁⟩⟩) (j₂ := ⟨j₂, mem_obsCols.mpr ⟨i₁, hi₁j₂⟩⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁j₁⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₂j₁⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₁j₂⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₂j₂⟩) hmismatch

private lemma singularValueGap_eq_zero_of_isolated_col_pair_of_completable {R_idx C_idx : Type*}
    [Fintype R_idx] [DecidableEq R_idx] [LinearOrder R_idx] [Fintype C_idx] [DecidableEq C_idx]
    {A : Matrix R_idx C_idx ℝ} {Ω : Finset (R_idx × C_idx)} {i₁ i₂ i₃ : R_idx} {j₀ j₃ : C_idx}
    (hcomp : IsMatrixRankOneCompletable A Ω) (hA : ∀ p ∈ Ω, A p.1 p.2 ≠ 0)
    (hi₁ : (i₁, j₀) ∈ Ω) (hi₂ : (i₂, j₀) ∈ Ω) (hne : i₁ ≠ i₂)
    (hcol : ∀ i : R_idx, (i, j₀) ∈ Ω → i = i₁ ∨ i = i₂)
    (hrow : ∀ j : C_idx, ((i₁, j) ∈ Ω → j = j₀) ∧ ((i₂, j) ∈ Ω → j = j₀))
    (hi₃ : (i₃, j₃) ∈ Ω) (hi₃_1 : i₃ ≠ i₁) (hi₃_2 : i₃ ≠ i₂) :
    singularValueGap (extractableSysMatrix A Ω) = 0 := by
  obtain ⟨a, b, hab⟩ := isMatrixRankOneCompletable_iff.mp hcomp
  obtain ⟨hU_mem, hU_nz⟩ := obsRow_factor_mem_extractableSolSubspace_and_entirelyNonzero hab hA
  let r₁ : obsRows Ω := ⟨i₁, mem_obsRows.mpr ⟨j₀, hi₁⟩⟩
  let r₂ : obsRows Ω := ⟨i₂, mem_obsRows.mpr ⟨j₀, hi₂⟩⟩
  let r₃ : obsRows Ω := ⟨i₃, mem_obsRows.mpr ⟨j₃, hi₃⟩⟩
  have hr_ne : r₂ ≠ r₁ := fun h ↦ hne (congrArg Subtype.val h).symm
  let x : obsRows Ω → ℝ := fun s ↦ if s = r₁ then A i₁ j₀ else if s = r₂ then A i₂ j₀ else 0
  have hx_mem : x ∈ extractableSolSubspace A Ω :=
    mem_extractableSolSubspace_iff_forall.mpr fun u v j hu hv ↦ by
      by_cases hj : j = j₀
      · subst hj
        have hu' : u = r₁ ∨ u = r₂ := by
          rcases hcol u.1 hu with h | h; exacts [Or.inl (Subtype.ext h), Or.inr (Subtype.ext h)]
        have hv' : v = r₁ ∨ v = r₂ := by
          rcases hcol v.1 hv with h | h; exacts [Or.inl (Subtype.ext h), Or.inr (Subtype.ext h)]
        rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> simp [x, r₁, r₂, hr_ne] <;> ring
      · have hu₁ : u ≠ r₁ := by rintro rfl; exact hj ((hrow j).1 hu)
        have hu₂ : u ≠ r₂ := by rintro rfl; exact hj ((hrow j).2 hu)
        have hv₁ : v ≠ r₁ := by rintro rfl; exact hj ((hrow j).1 hv)
        have hv₂ : v ≠ r₂ := by rintro rfl; exact hj ((hrow j).2 hv)
        simp [x, hu₁, hu₂, hv₁, hv₂]
  have hx_ne : x ≠ 0 := fun h0 ↦ hA (i₁, j₀) hi₁ (by simpa [x] using congrFun h0 r₁)
  have hnot_ext : ¬ IsRankOneExtractable A Ω := fun hext ↦ by
    obtain ⟨c, hc⟩ := hext.exists_smul_eq hU_mem
      (fun h0 ↦ isEntirelyNonzero_iff.mp hU_nz r₃ (congrFun h0 r₃)) hx_mem
    have hr₃_0 : x r₃ = 0 := by
      simp [x, show r₃ ≠ r₁ from fun h ↦ hi₃_1 (congrArg Subtype.val h),
        show r₃ ≠ r₂ from fun h ↦ hi₃_2 (congrArg Subtype.val h)]
    have hc0 := (mul_eq_zero.mp (hr₃_0 ▸ congrFun hc r₃).symm).resolve_right
      (isEntirelyNonzero_iff.mp hU_nz r₃)
    exact hx_ne (by simp [hc, hc0])
  by_cases hcard : Fintype.card (obsRows Ω) ≤ 1
  · exact singularValueGap_of_card_le_one _ hcard
  · by_contra hgap_ne
    have hrk := (singularValueGap_pos_iff_rank_add_one_eq (by omega)
      (minSingularValue_extractableSysMatrix_eq_zero_of_isolated_col_pair
        A hi₁ hi₂ hne hcol hrow)).mp
      (lt_of_le_of_ne (singularValueGap_nonneg _) (Ne.symm hgap_ne))
    rw [Fintype.card_coe] at hrk
    exact hnot_ext ((isRankOneExtractable_iff_rank_add_one A Ω).mpr hrk)

/-- Factor tuple `![![1, -1, 1], ![-1, 1, 1], ![1, 1, -1]]` for the cycle counterexample. -/
def cycleCounterexampleFactors : (t : Fin 3) → Fin 3 → ℝ :=
  ![![1, -1, 1], ![-1, 1, 1], ![1, 1, -1]]

theorem cycleCounterexampleFactors_def :
    cycleCounterexampleFactors = ![![1, -1, 1], ![-1, 1, 1], ![1, 1, -1]] := by rfl

/-- Exact `3 × 3 × 3` rank-one tensor `outerProd cycleCounterexampleFactors`. -/
def cycleCounterexampleTensor : (Fin 3 → Fin 3) → ℝ := outerProd cycleCounterexampleFactors

theorem cycleCounterexampleTensor_def :
    cycleCounterexampleTensor = outerProd cycleCounterexampleFactors := by rfl

@[simp] theorem cycleCounterexampleTensor_apply (idx : Fin 3 → Fin 3) :
    cycleCounterexampleTensor idx =
      cycleCounterexampleFactors 0 (idx 0) * cycleCounterexampleFactors 1 (idx 1) *
        cycleCounterexampleFactors 2 (idx 2) := by
  simp [cycleCounterexampleTensor, outerProd_apply, Fin.prod_univ_three, mul_assoc]

/-- Nine-entry `3 × 3 × 3` observation set with a mode-`2` `4`-cycle and isolated `K_{2,1}` pairs
in modes `0` and `1`. -/
def cycleCounterexampleObs : Finset (Fin 3 → Fin 3) :=
  {![0, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 2, 1], ![2, 0, 1],
   ![1, 2, 2], ![2, 0, 2], ![2, 1, 2], ![0, 0, 2]}

theorem cycleCounterexampleObs_def : cycleCounterexampleObs =
    {![0, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 2, 1], ![2, 0, 1],
     ![1, 2, 2], ![2, 0, 2], ![2, 1, 2], ![0, 0, 2]} := by rfl

/-- Factor tuple `![![1, 1, 2], ![1, 1, 2], ![1, 1, 1]]` for the tree non-vacuity witness. -/
def treePerturbFactors : (t : Fin 3) → Fin 3 → ℝ := ![![1, 1, 2], ![1, 1, 2], ![1, 1, 1]]

theorem treePerturbFactors_def :
    treePerturbFactors = ![![1, 1, 2], ![1, 1, 2], ![1, 1, 1]] := by rfl

/-- Incomplete `3 × 3 × 3` rank-one benchmark tensor `outerProd treePerturbFactors`. -/
def treePerturbTensor : (Fin 3 → Fin 3) → ℝ := outerProd treePerturbFactors

theorem treePerturbTensor_def : treePerturbTensor = outerProd treePerturbFactors := by rfl

@[simp] theorem treePerturbTensor_apply (idx : Fin 3 → Fin 3) :
    treePerturbTensor idx =
      treePerturbFactors 0 (idx 0) * treePerturbFactors 1 (idx 1) *
        treePerturbFactors 2 (idx 2) := by
  simp [treePerturbTensor, outerProd_apply, Fin.prod_univ_three, mul_assoc]

/-- Seven-entry incomplete `3 × 3 × 3` tree-flattening observation set (`7 < 27`). -/
def treePerturbObs : Finset (Fin 3 → Fin 3) :=
  {![0, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 2, 1], ![2, 0, 1], ![1, 2, 2], ![2, 0, 2]}

theorem treePerturbObs_def : treePerturbObs =
    {![0, 0, 0], ![1, 1, 0], ![2, 0, 0], ![0, 2, 1], ![2, 0, 1], ![1, 2, 2], ![2, 0, 2]} := by
  rfl

private lemma fin2_cases (k : Fin 2) : k = 0 ∨ k = 1 := by revert k; decide

private lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide

private lemma orderTwoIdx_zero {n : Fin 2 → ℕ} (i : Fin (n 0)) (j : Fin (n 1)) :
    orderTwoIdx (n := n) i j 0 = i := rfl

private lemma orderTwoIdx_one {n : Fin 2 → ℕ} (i : Fin (n 0)) (j : Fin (n 1)) :
    orderTwoIdx (n := n) i j 1 = j := rfl

private lemma orderTwoIdx_three_eq (a b : Fin 3) :
    orderTwoIdx (n := dropModeDim (fun _ : Fin 3 ↦ 3) 2) a b = ![a, b] := by
  ext t
  rcases fin2_cases t with rfl | rfl <;> rfl

@[simp] private lemma modeSplitEquiv_symm_three_zero
    (s : (t : Fin (3 - 1)) → Fin (dropModeDim (fun _ : Fin 3 ↦ 3) 0 t)) (j : Fin 3) :
    (modeSplitEquiv (fun _ : Fin 3 ↦ 3) 0).symm (s, j) = ![j, s 0, s 1] := by
  ext t; fin_cases t
  · exact Fin.ext_iff.mp (modeSplitEquiv_symm_self (m := 3) (fun _ ↦ 3) 0 s j)
  · exact Fin.ext_iff.mp (modeSplitEquiv_symm_succAbovePred (m := 3) (fun _ ↦ 3) 0 s j 0)
  · exact Fin.ext_iff.mp (modeSplitEquiv_symm_succAbovePred (m := 3) (fun _ ↦ 3) 0 s j 1)

@[simp] private lemma modeSplitEquiv_symm_three_one
    (s : (t : Fin (3 - 1)) → Fin (dropModeDim (fun _ : Fin 3 ↦ 3) 1 t)) (j : Fin 3) :
    (modeSplitEquiv (fun _ : Fin 3 ↦ 3) 1).symm (s, j) = ![s 0, j, s 1] := by
  ext t; fin_cases t
  · exact Fin.ext_iff.mp (modeSplitEquiv_symm_succAbovePred (m := 3) (fun _ ↦ 3) 1 s j 0)
  · exact Fin.ext_iff.mp (modeSplitEquiv_symm_self (m := 3) (fun _ ↦ 3) 1 s j)
  · exact Fin.ext_iff.mp (modeSplitEquiv_symm_succAbovePred (m := 3) (fun _ ↦ 3) 1 s j 1)

@[simp] private lemma modeSplitEquiv_symm_three_two
    (s : (t : Fin (3 - 1)) → Fin (dropModeDim (fun _ : Fin 3 ↦ 3) 2 t)) (j : Fin 3) :
    (modeSplitEquiv (fun _ : Fin 3 ↦ 3) 2).symm (s, j) = ![s 0, s 1, j] := by
  ext t; fin_cases t
  · exact Fin.ext_iff.mp (modeSplitEquiv_symm_succAbovePred (m := 3) (fun _ ↦ 3) 2 s j 0)
  · exact Fin.ext_iff.mp (modeSplitEquiv_symm_succAbovePred (m := 3) (fun _ ↦ 3) 2 s j 1)
  · exact Fin.ext_iff.mp (modeSplitEquiv_symm_self (m := 3) (fun _ ↦ 3) 2 s j)

private lemma five_edge_tree_connected {Ω₂ : Finset (Fin 3 × Fin 3)}
    (h00 : (0, 0) ∈ Ω₂) (h11 : (1, 1) ∈ Ω₂) (h20 : (2, 0) ∈ Ω₂)
    (h02 : (0, 2) ∈ Ω₂) (h12 : (1, 2) ∈ Ω₂) : (obsBipartiteGraph Ω₂).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  have e00 := ((obsBipartiteGraph_adj_inl_inr Ω₂ 0 0).mpr h00).reachable
  have e11 := ((obsBipartiteGraph_adj_inl_inr Ω₂ 1 1).mpr h11).reachable
  have e20 := ((obsBipartiteGraph_adj_inl_inr Ω₂ 2 0).mpr h20).reachable
  have e02 := ((obsBipartiteGraph_adj_inl_inr Ω₂ 0 2).mpr h02).reachable
  have e12 := ((obsBipartiteGraph_adj_inl_inr Ω₂ 1 2).mpr h12).reachable
  refine ⟨Sum.inl 0, fun w ↦ ?_⟩
  rcases w with i | j
  · fin_cases i; exacts [.rfl, e02.trans e12.symm, e00.trans e20.symm]
  · fin_cases j; exacts [e00, (e02.trans e12.symm).trans e11, e02]

private lemma isolated_pair_mode0 {Ω : Finset (Fin 3 → Fin 3)}
    (hsub_lo : treePerturbObs ⊆ Ω) (hsub_hi : Ω ⊆ cycleCounterexampleObs) :
    (toLex (![1, 0] : Fin 2 → Fin 3), (1 : Fin 3)) ∈ flatObs Ω 0 ∧
      (toLex (![2, 2] : Fin 2 → Fin 3), (1 : Fin 3)) ∈ flatObs Ω 0 ∧
      (∀ r : FlatRowIdx (fun _ ↦ 3) 0,
        (r, (1 : Fin 3)) ∈ flatObs Ω 0 →
          r = toLex (![1, 0] : Fin 2 → Fin 3) ∨ r = toLex (![2, 2] : Fin 2 → Fin 3)) ∧
      (∀ j : Fin 3, ((toLex (![1, 0] : Fin 2 → Fin 3), j) ∈ flatObs Ω 0 → j = 1) ∧
        ((toLex (![2, 2] : Fin 2 → Fin 3), j) ∈ flatObs Ω 0 → j = 1)) := by
  refine ⟨by rw [mem_flatObs, ofLex_toLex, modeSplitEquiv_symm_three_zero]
             exact hsub_lo (by decide),
    by rw [mem_flatObs, ofLex_toLex, modeSplitEquiv_symm_three_zero]; exact hsub_lo (by decide),
    ?_, ?_⟩
  · intro r hr
    have hc : ![1, ofLex r 0, ofLex r 1] ∈ cycleCounterexampleObs := by
      rw [mem_flatObs, modeSplitEquiv_symm_three_zero] at hr; exact hsub_hi hr
    suffices (ofLex r 0).1 = 1 ∧ (ofLex r 1).1 = 0 ∨
        (ofLex r 0).1 = 2 ∧ (ofLex r 1).1 = 2 by
      rcases this with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> [left; right] <;>
        exact toLex.symm.injective (by ext t; fin_cases t; exacts [h0, h1])
    exact (by
      intro a b h
      fin_cases a <;> fin_cases b <;> revert h <;> decide :
        ∀ a b : Fin 3, ![1, a, b] ∈ cycleCounterexampleObs →
          a.1 = 1 ∧ b.1 = 0 ∨ a.1 = 2 ∧ b.1 = 2) (ofLex r 0) (ofLex r 1) hc
  · intro j; constructor <;> intro hj
    · have hc : ![j, 1, 0] ∈ cycleCounterexampleObs := by
        rw [mem_flatObs, ofLex_toLex, modeSplitEquiv_symm_three_zero] at hj
        exact hsub_hi (by simpa using hj)
      revert hc; fin_cases j <;> decide
    · have hc : ![j, 2, 2] ∈ cycleCounterexampleObs := by
        rw [mem_flatObs, ofLex_toLex, modeSplitEquiv_symm_three_zero] at hj
        exact hsub_hi (by simpa using hj)
      revert hc; fin_cases j <;> decide

private lemma isolated_pair_mode1 {Ω : Finset (Fin 3 → Fin 3)}
    (hsub_lo : treePerturbObs ⊆ Ω) (hsub_hi : Ω ⊆ cycleCounterexampleObs) :
    (toLex (![0, 1] : Fin 2 → Fin 3), (2 : Fin 3)) ∈ flatObs Ω 1 ∧
      (toLex (![1, 2] : Fin 2 → Fin 3), (2 : Fin 3)) ∈ flatObs Ω 1 ∧
      (∀ r : FlatRowIdx (fun _ ↦ 3) 1,
        (r, (2 : Fin 3)) ∈ flatObs Ω 1 →
          r = toLex (![0, 1] : Fin 2 → Fin 3) ∨ r = toLex (![1, 2] : Fin 2 → Fin 3)) ∧
      (∀ j : Fin 3, ((toLex (![0, 1] : Fin 2 → Fin 3), j) ∈ flatObs Ω 1 → j = 2) ∧
        ((toLex (![1, 2] : Fin 2 → Fin 3), j) ∈ flatObs Ω 1 → j = 2)) := by
  refine ⟨by rw [mem_flatObs, ofLex_toLex, modeSplitEquiv_symm_three_one]
             exact hsub_lo (by decide),
    by rw [mem_flatObs, ofLex_toLex, modeSplitEquiv_symm_three_one]; exact hsub_lo (by decide),
    ?_, ?_⟩
  · intro r hr
    have hc : ![ofLex r 0, 2, ofLex r 1] ∈ cycleCounterexampleObs := by
      rw [mem_flatObs, modeSplitEquiv_symm_three_one] at hr; exact hsub_hi hr
    suffices (ofLex r 0).1 = 0 ∧ (ofLex r 1).1 = 1 ∨
        (ofLex r 0).1 = 1 ∧ (ofLex r 1).1 = 2 by
      rcases this with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> [left; right] <;>
        exact toLex.symm.injective (by ext t; fin_cases t; exacts [h0, h1])
    exact (by
      intro a b h
      fin_cases a <;> fin_cases b <;> revert h <;> decide :
        ∀ a b : Fin 3, ![a, 2, b] ∈ cycleCounterexampleObs →
          a.1 = 0 ∧ b.1 = 1 ∨ a.1 = 1 ∧ b.1 = 2) (ofLex r 0) (ofLex r 1) hc
  · intro j; constructor <;> intro hj
    · have hc : ![0, j, 1] ∈ cycleCounterexampleObs := by
        rw [mem_flatObs, ofLex_toLex, modeSplitEquiv_symm_three_one] at hj
        exact hsub_hi (by simpa using hj)
      revert hc; fin_cases j <;> decide
    · have hc : ![1, j, 2] ∈ cycleCounterexampleObs := by
        rw [mem_flatObs, ofLex_toLex, modeSplitEquiv_symm_three_one] at hj
        exact hsub_hi (by simpa using hj)
      revert hc; fin_cases j <;> decide

private lemma threeByThree_base_props {u : (t : Fin 3) → Fin 3 → ℝ}
    (hu_nz : ∀ t i, u t i ≠ 0) {Ω : Finset (Fin 3 → Fin 3)}
    (hsub_lo : treePerturbObs ⊆ Ω) (hsub_hi : Ω ⊆ cycleCounterexampleObs) :
    (∀ t : Fin 3, IsModeFull Ω t) ∧
      (∀ idx ∈ Ω, outerProd u idx ≠ 0) ∧
      (∀ j ∈ obsCols (flatObs Ω 2), (toLex (![2, 0] : Fin 2 → Fin 3), j) ∈ flatObs Ω 2) ∧
      IsRankOneExtractable (flatMatrix (outerProd u) 2) (flatObs Ω 2) ∧
      IsRankOneDeterminable (outerProd u) Ω ∧
      singularValueGap (flatSysMatrix (outerProd u) Ω 0) = 0 ∧
      singularValueGap (flatSysMatrix (outerProd u) Ω 1) = 0 ∧
      0 < singularValueGap (flatSysMatrix (outerProd u) Ω 2) ∧
      (∀ k : Fin 3, IsStep1Mode (outerProd u) Ω k ↔ k = 2) := by
  let A : (Fin 3 → Fin 3) → ℝ := outerProd u
  have hfull : ∀ t : Fin 3, IsModeFull Ω t := fun t ↦ isModeFull_iff.mpr fun c ↦ by
    have hmem (x : Fin 3 → Fin 3) (hx : x ∈ treePerturbObs) : x ∈ Ω := hsub_lo hx
    fin_cases t <;> fin_cases c <;> first
      | exact ⟨![0, 0, 0], hmem _ (by decide), rfl⟩
      | exact ⟨![1, 1, 0], hmem _ (by decide), rfl⟩
      | exact ⟨![2, 0, 0], hmem _ (by decide), rfl⟩
      | exact ⟨![0, 2, 1], hmem _ (by decide), rfl⟩
      | exact ⟨![1, 2, 2], hmem _ (by decide), rfl⟩
  have hA : ∀ idx ∈ Ω, A idx ≠ 0 := fun idx _ ↦ by
    simp only [A, outerProd_apply]; exact Finset.prod_ne_zero_iff.mpr fun t _ ↦ hu_nz t (idx t)
  have hcomp : IsTensorRankOneCompletion A Ω u := isTensorRankOneCompletion_iff.mpr fun _ _ ↦ rfl
  have hcomp_ex : IsTensorRankOneCompletable A Ω := isTensorRankOneCompletable_iff.mpr ⟨u, hcomp⟩
  have hΩ_ne : Ω.Nonempty := ⟨![0, 0, 0], hsub_lo (by decide)⟩
  have hhub2 : ∀ j ∈ obsCols (flatObs Ω 2),
      (toLex (![2, 0] : Fin 2 → Fin 3), j) ∈ flatObs Ω 2 := fun j _ ↦ by
    rw [mem_flatObs, ofLex_toLex, modeSplitEquiv_symm_three_two]
    dsimp only
    exact hsub_lo (by fin_cases j <;> decide)
  have hmat_comp (i : Fin 3) : IsMatrixRankOneCompletable (flatMatrix A i) (flatObs Ω i) :=
    isMatrixRankOneCompletable_iff.mpr ⟨_, _, isMatrixRankOneCompletion_flatMatrix_iff.mpr
      ((insertModeTuple_drop_self i u).symm ▸ hcomp)⟩
  have hmat_nz (i : Fin 3) : ∀ p ∈ flatObs Ω i, flatMatrix A i p.1 p.2 ≠ 0 :=
    fun p hp ↦ by rw [flatMatrix_apply]; exact hA _ (mem_flatObs.mp hp)
  have hext2 : IsRankOneExtractable (flatMatrix A 2) (flatObs Ω 2) :=
    isRankOneExtractable_of_hub_row (flatObs_nonempty_iff.mpr hΩ_ne) hhub2 (hmat_nz 2) (hmat_comp 2)
  have hmem_ord2 (a b j : Fin 3) (h : ![a, b, j] ∈ treePerturbObs) :
      (a, b) ∈ orderTwoObs (reshapeObsSet Ω 2) := by
    rw [mem_orderTwoObs, mem_reshapeObsSet, mem_obsRows]
    refine ⟨j, ?_⟩
    rw [mem_flatObs, ofLex_toLex, orderTwoIdx_three_eq, modeSplitEquiv_symm_three_two]
    simpa using hsub_lo h
  have hdet : IsRankOneDeterminable A Ω := by
    rw [isRankOneDeterminable_iff_exists_of_three_le (by decide)]
    let u_rem : (s : Fin 2) → Fin 3 → ℝ := fun s ↦ u (succAbovePred 2 s)
    let U : obsRows (flatObs Ω 2) → ℝ := fun r ↦ outerProd u_rem (ofLex r.1)
    have hu_mat := isMatrixRankOneCompletion_flatMatrix_iff.mpr
      ((insertModeTuple_drop_self 2 u).symm ▸ hcomp)
    obtain ⟨hU_mem, hU_nz⟩ :=
      obsRow_factor_mem_extractableSolSubspace_and_entirelyNonzero hu_mat (hmat_nz 2)
    obtain ⟨r₀, hr₀⟩ := hext2.obsRows_nonempty
    refine ⟨2, hext2, U, hU_mem,
      fun h0 ↦ isEntirelyNonzero_iff.mp hU_nz ⟨r₀, hr₀⟩ (congrFun h0 _),
      isRankOneDeterminable_two_iff.mpr (Or.inl ?_)⟩
    refine isRankOneExtractable_of_connected_of_completable
      (fun p hp ↦ by
        rw [orderTwoMatrix_apply, reshapeObsTensor_of_mem U (mem_orderTwoObs.mp hp)]
        exact isEntirelyNonzero_iff.mp hU_nz _)
      (five_edge_tree_connected
        (hmem_ord2 0 0 0 (by decide)) (hmem_ord2 1 1 0 (by decide))
        (hmem_ord2 2 0 0 (by decide)) (hmem_ord2 0 2 1 (by decide))
        (hmem_ord2 1 2 2 (by decide)))
      (isMatrixRankOneCompletable_iff.mpr ⟨u_rem 0, u_rem 1, isMatrixRankOneCompletion_iff.mpr
        fun p hp ↦ by
          rw [orderTwoMatrix_apply, reshapeObsTensor_of_mem U (mem_orderTwoObs.mp hp)]
          dsimp only [U]
          rw [ofLex_toLex, outerProd_apply, Fin.prod_univ_two, orderTwoIdx_zero,
            orderTwoIdx_one]⟩)
  obtain ⟨hi0_1, hi0_2, hcol0, hrow0⟩ := isolated_pair_mode0 hsub_lo hsub_hi
  obtain ⟨hi1_1, hi1_2, hcol1, hrow1⟩ := isolated_pair_mode1 hsub_lo hsub_hi
  have hgap0 : singularValueGap (flatSysMatrix A Ω 0) = 0 := by
    rw [flatSysMatrix_def]
    exact singularValueGap_eq_zero_of_isolated_col_pair_of_completable (hmat_comp 0) (hmat_nz 0)
      hi0_1 hi0_2 (by decide) hcol0 hrow0 (i₃ := toLex (![0, 0] : Fin 2 → Fin 3)) (j₃ := 0)
      (by rw [mem_flatObs, ofLex_toLex, modeSplitEquiv_symm_three_zero]
          exact hsub_lo (by decide)) (by decide) (by decide)
  have hgap1 : singularValueGap (flatSysMatrix A Ω 1) = 0 := by
    rw [flatSysMatrix_def]
    exact singularValueGap_eq_zero_of_isolated_col_pair_of_completable (hmat_comp 1) (hmat_nz 1)
      hi1_1 hi1_2 (by decide) hcol1 hrow1 (i₃ := toLex (![0, 0] : Fin 2 → Fin 3)) (j₃ := 0)
      (by rw [mem_flatObs, ofLex_toLex, modeSplitEquiv_symm_three_one]
          exact hsub_lo (by decide)) (by decide) (by decide)
  have hmin_all := minSingularValue_flatSysMatrix_eq_zero_of_completable hcomp_ex hA hΩ_ne
  have hcard2 : 2 ≤ Fintype.card (obsRows (flatObs Ω 2)) := by
    rw [Fintype.card_coe]
    exact Finset.one_lt_card.mpr
      ⟨toLex (![0, 0] : Fin 2 → Fin 3), mem_obsRows.mpr ⟨0,
        by rw [mem_flatObs, ofLex_toLex, modeSplitEquiv_symm_three_two]; exact hsub_lo (by decide)⟩,
       toLex (![2, 0] : Fin 2 → Fin 3), mem_obsRows.mpr ⟨0,
        by rw [mem_flatObs, ofLex_toLex, modeSplitEquiv_symm_three_two]; exact hsub_lo (by decide)⟩,
       by decide⟩
  have hgap2_pos : 0 < singularValueGap (flatSysMatrix A Ω 2) := by
    rw [singularValueGap_pos_iff_rank_add_one_eq hcard2 (hmin_all 2), Fintype.card_coe,
      flatSysMatrix_def]
    exact (isRankOneExtractable_iff_rank_add_one _ _).mp hext2
  have hstep1_iff : ∀ k : Fin 3, IsStep1Mode A Ω k ↔ k = 2 := fun k ↦
    ⟨fun hk ↦ by
      rw [isStep1Mode_iff] at hk
      rcases fin3_cases k with rfl | rfl | rfl
      · linarith [hk.2 2 (by simp [hmin_all]), hgap0, hgap2_pos]
      · linarith [hk.2 2 (by simp [hmin_all]), hgap1, hgap2_pos]
      · rfl,
     by rintro rfl; rw [isStep1Mode_iff]; refine ⟨fun i ↦ by simp [hmin_all], fun i _ ↦ ?_⟩
        rcases fin3_cases i with rfl | rfl | rfl <;>
          linarith [hgap0, hgap1, hgap2_pos]⟩
  exact ⟨hfull, hA, hhub2, hext2, hdet, hgap0, hgap1, hgap2_pos, hstep1_iff⟩

/-- **Concrete `3 × 3 × 3` cycle-instability counterexample**: `(cycleCounterexampleTensor,
cycleCounterexampleObs)` satisfies every standing hypothesis of Theorem 5.1 and has strictly
separated `singularValueGap` at Step 1 (`k₀ = 2`), yet arbitrarily small perturbations `δA` force
`¬ IsStep1Mode (cycleCounterexampleTensor + δA) cycleCounterexampleObs 2` (`c'.origMode 0 ≠ 2`). -/
theorem cyclePerturbCounterexample_step1_unstable :
    (∀ t : Fin 3, IsModeFull cycleCounterexampleObs t) ∧
      (∀ idx ∈ cycleCounterexampleObs, cycleCounterexampleTensor idx ≠ 0) ∧
      IsTensorRankOneCompletion cycleCounterexampleTensor cycleCounterexampleObs
        cycleCounterexampleFactors ∧
      IsRankOneDeterminable cycleCounterexampleTensor cycleCounterexampleObs ∧
      IsRankOneExtractable (flatMatrix cycleCounterexampleTensor 2)
        (flatObs cycleCounterexampleObs 2) ∧
      (∀ k : Fin 3, IsStep1Mode cycleCounterexampleTensor cycleCounterexampleObs k ↔ k = 2) ∧
      (∃ μ₀ > 0, ∀ i : Fin 3, i ≠ 2 →
        singularValueGap (flatSysMatrix cycleCounterexampleTensor cycleCounterexampleObs i) +
            μ₀ ≤
          singularValueGap (flatSysMatrix cycleCounterexampleTensor cycleCounterexampleObs 2)) ∧
      (∀ ε > 0, ∃ δA : (Fin 3 → Fin 3) → ℝ,
        0 < tensorObsNorm δA cycleCounterexampleObs ∧
          tensorObsNorm δA cycleCounterexampleObs < ε ∧
          ¬ IsStep1Mode (cycleCounterexampleTensor + δA) cycleCounterexampleObs 2 ∧
          ∀ c' : RecursiveChain (cycleCounterexampleTensor + δA) cycleCounterexampleObs,
            c'.origMode ⟨0, by decide⟩ ≠ 2) := by
  have hfac_nz : ∀ t i : Fin 3, cycleCounterexampleFactors t i ≠ 0 := by
    intro t i; fin_cases t <;> fin_cases i <;> norm_num [cycleCounterexampleFactors_def]
  obtain ⟨hfull, hA, hhub2, hext2, hdet, hgap0, hgap1, hgap2_pos, hstep1_iff⟩ :=
    threeByThree_base_props hfac_nz (Ω := cycleCounterexampleObs) (by decide)
      (Finset.Subset.refl _)
  rw [← cycleCounterexampleTensor_def] at hA hext2 hdet hgap0 hgap1 hgap2_pos hstep1_iff
  set A := cycleCounterexampleTensor; set Ω := cycleCounterexampleObs
  have hsep : ∃ μ₀ > 0, ∀ i : Fin 3, i ≠ 2 →
      singularValueGap (flatSysMatrix A Ω i) + μ₀ ≤ singularValueGap (flatSysMatrix A Ω 2) :=
    ⟨singularValueGap (flatSysMatrix A Ω 2), hgap2_pos, fun i hi ↦ by
      rcases fin3_cases i with rfl | rfl | rfl
      · rw [hgap0, zero_add]
      · rw [hgap1, zero_add]
      · exact (hi rfl).elim⟩
  refine ⟨hfull, hA, isTensorRankOneCompletion_iff.mpr fun _ _ ↦ rfl, hdet, hext2, hstep1_iff,
    hsep, fun ε hε ↦ ?_⟩
  set δ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := by positivity
  let p₀ : Fin 3 → Fin 3 := ![0, 0, 2]
  let δA : (Fin 3 → Fin 3) → ℝ := fun idx ↦ if idx = p₀ then δ else 0
  have hnorm_δA : tensorObsNorm δA Ω = δ := by
    rw [tensorObsNorm_def, Finset.sum_eq_single p₀ (fun idx _ hne ↦ by simp [δA, hne])
      (fun h ↦ absurd (by decide : p₀ ∈ Ω) h)]
    simp [δA, Real.sqrt_sq hδ_pos.le]
  have hA'_nz : ∀ p ∈ flatObs Ω 2, flatMatrix (A + δA) 2 p.1 p.2 ≠ 0 := fun p hp ↦ by
    rw [flatMatrix_apply, Pi.add_apply]
    by_cases h : (modeSplitEquiv (fun _ : Fin 3 ↦ 3) 2).symm (ofLex p.1, p.2) = p₀
    · rw [h]; simp only [δA, ↓reduceIte]
      have : A p₀ = 1 := by norm_num [A, p₀, cycleCounterexampleFactors_def]
      linarith
    · simp only [δA, h, ↓reduceIte, add_zero]; exact hA _ (mem_flatObs.mp hp)
  have h_mem (a b c : Fin 3) (h : ![a, b, c] ∈ Ω) :
      (toLex (![a, b] : Fin 2 → Fin 3), c) ∈ flatObs Ω 2 := by
    rw [mem_flatObs, ofLex_toLex, modeSplitEquiv_symm_three_two]; simpa using h
  have hmin2_pos : 0 < (flatSysMatrix (A + δA) Ω 2).minSingularValue := by
    rw [flatSysMatrix_def]
    refine minSingularValue_pos_of_hub_row_of_four_cycle_mismatch
      (flatObs_nonempty_iff.mpr ⟨![0, 0, 0], by decide⟩) hhub2 hA'_nz
      (i₁ := toLex (![0, 0] : Fin 2 → Fin 3)) (i₂ := toLex (![2, 0] : Fin 2 → Fin 3))
      (j₁ := 0) (j₂ := 2)
      (h_mem 0 0 0 (by decide)) (h_mem 2 0 0 (by decide))
      (h_mem 0 0 2 (by decide)) (h_mem 2 0 2 (by decide)) ?_
    simp only [flatMatrix_apply, ofLex_toLex, modeSplitEquiv_symm_three_two, Pi.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have d1 : δA ![0, 0, 0] = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
    have d2 : δA ![2, 0, 0] = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
    have d3 : δA ![0, 0, 2] = δ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have d4 : δA ![2, 0, 2] = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
    rw [d1, d2, d3, d4]
    norm_num [A, cycleCounterexampleFactors_def]; linarith
  obtain ⟨hi0_1, hi0_2, hcol0, hrow0⟩ :=
    isolated_pair_mode0 (Ω := Ω) (by decide) (Finset.Subset.refl _)
  have hmin0_zero : (flatSysMatrix (A + δA) Ω 0).minSingularValue = 0 := by
    rw [flatSysMatrix_def]
    exact minSingularValue_extractableSysMatrix_eq_zero_of_isolated_col_pair _
      hi0_1 hi0_2 (by decide) hcol0 hrow0
  have hnot_step1 : ¬ IsStep1Mode (A + δA) Ω 2 := fun h2 ↦ by
    rw [isStep1Mode_iff] at h2; linarith [h2.1 0, hmin2_pos, hmin0_zero]
  refine ⟨δA, hnorm_δA ▸ hδ_pos, hnorm_δA ▸ (min_le_left _ _).trans_lt (by linarith), hnot_step1,
    fun c' hc' ↦ ?_⟩
  obtain ⟨_, hk₀', _, _, _, _, _, rfl⟩ := c'.exists_eq_step
  rw [AlgChain.origMode_step_zero] at hc'; exact hnot_step1 (hc' ▸ hk₀')

private lemma treeStageOne_gap_lt :
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.vecMulVec ![1, 1, 2] ![1, 1, 2]
    let Ω₂ : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 0), (0, 2), (1, 2)}
    singularValueGap (extractableSysMatrix M Ω₂) <
      singularValueGap (extractableSysMatrix Mᵀ (transposeObs Ω₂)) := by
  intro M Ω₂
  have hconn := five_edge_tree_connected (Ω₂ := Ω₂) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hM_nz : ∀ p ∈ Ω₂, M p.1 p.2 ≠ 0 := fun p hp ↦ by
    fin_cases hp <;> norm_num [M, Matrix.vecMulVec_apply]
  have hMT_nz : ∀ p ∈ transposeObs Ω₂, Mᵀ p.1 p.2 ≠ 0 := fun p hp ↦
    hM_nz p.swap (mem_transposeObs.mp hp)
  have hM_comp : IsMatrixRankOneCompletion M Ω₂ ![1, 1, 2] ![1, 1, 2] :=
    isMatrixRankOneCompletion_iff.mpr fun _ _ ↦ rfl
  have hMT_comp : IsMatrixRankOneCompletion Mᵀ (transposeObs Ω₂) ![1, 1, 2] ![1, 1, 2] :=
    isMatrixRankOneCompletion_transpose_iff.mpr hM_comp
  have hext1 := isRankOneExtractable_of_connected_of_completable hM_nz hconn
    (isMatrixRankOneCompletable_iff.mpr ⟨_, _, hM_comp⟩)
  have hext0 := isRankOneExtractable_of_connected_of_completable hMT_nz
    ((obsBipartiteGraph_transposeObs_connected_iff Ω₂).mpr hconn)
    (isMatrixRankOneCompletable_iff.mpr ⟨_, _, hMT_comp⟩)
  set B₁ : Matrix (ExtractableRowIdx Ω₂) (obsRows Ω₂) ℝ := extractableSysMatrix M Ω₂
  set B₀ : Matrix (ExtractableRowIdx (transposeObs Ω₂)) (obsRows (transposeObs Ω₂)) ℝ :=
    extractableSysMatrix Mᵀ (transposeObs Ω₂)
  have hcard1 : Fintype.card (obsRows Ω₂) = 3 := by rw [Fintype.card_coe, obsRows_def]; decide
  have hcard0 : Fintype.card (obsRows (transposeObs Ω₂)) = 3 := by
    rw [Fintype.card_coe, obsRows_transposeObs, obsCols_def]; decide
  have hrk1 : B₁.rank + 1 = Fintype.card (obsRows Ω₂) := by
    rw [Fintype.card_coe]; exact (isRankOneExtractable_iff_rank_add_one M Ω₂).mp hext1
  have hrk0 : B₀.rank + 1 = Fintype.card (obsRows (transposeObs Ω₂)) := by
    rw [Fintype.card_coe]; exact (isRankOneExtractable_iff_rank_add_one Mᵀ _).mp hext0
  rw [singularValueGap_eq_minPosSingularValue_of_rank_add_one_eq hrk1,
    singularValueGap_eq_minPosSingularValue_of_rank_add_one_eq hrk0]
  let w₁ : EuclideanSpace ℝ (obsRows Ω₂) := WithLp.toLp 2 fun r ↦ (![1, 1, 2] : Fin 3 → ℝ) r.1
  let z₁ : EuclideanSpace ℝ (obsRows Ω₂) := WithLp.toLp 2 fun r ↦ (![1, 1, -1] : Fin 3 → ℝ) r.1
  let t₀ : obsRows Ω₂ := ⟨0, mem_obsRows.mpr ⟨0, by decide⟩⟩
  let t₁ : obsRows Ω₂ := ⟨1, mem_obsRows.mpr ⟨1, by decide⟩⟩
  let t₂ : obsRows Ω₂ := ⟨2, mem_obsRows.mpr ⟨0, by decide⟩⟩
  have hobs1_univ : ({t₀, t₁, t₂} : Finset (obsRows Ω₂)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hcard1]; decide)
  have hz₁_orth : z₁ ∈ (LinearMap.ker B₁.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    obtain ⟨c, hc⟩ := hext1.exists_smul_eq
      (obsRow_factor_mem_extractableSolSubspace_and_entirelyNonzero hM_comp hM_nz).1
      (fun h0 ↦ by simpa [t₀] using congrFun h0 t₀)
      (toEuclideanLin_extractableSysMatrix_eq_zero_iff.mp hu)
    have hu_eq : u = c • w₁ := (WithLp.ofLp_injective 2) hc
    have hinner0 : ⟪w₁, z₁⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, ← hobs1_univ, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num [w₁, z₁, t₀, t₁, t₂]
    rw [hu_eq, inner_smul_left, RCLike.conj_to_real, hinner0, mul_zero]
  have hz₁_sq : ‖z₁‖ ^ 2 = 3 := by
    rw [PiLp.norm_sq_eq_of_L2, ← hobs1_univ, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [z₁, t₀, t₁, t₂]
  let q₀ : ExtractableRowIdx Ω₂ := ⟨(0, 0, 2), by decide⟩
  let q₁ : ExtractableRowIdx Ω₂ := ⟨(2, 0, 1), by decide⟩
  have hcard_eq1 : Fintype.card (ExtractableRowIdx Ω₂) = 2 := by
    rw [card_extractableRowIdx, obsCols_def]
    simp only [obsColSlice_def]
    decide
  have hpair1 : ({q₀, q₁} : Finset (ExtractableRowIdx Ω₂)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_pair (by decide : q₀ ≠ q₁), hcard_eq1])
  have hB₁z_sq : ‖B₁.toEuclideanLin z₁‖ ^ 2 = 9 := by
    rw [PiLp.norm_sq_eq_of_L2, ← hpair1, Finset.sum_pair (by decide : q₀ ≠ q₁)]
    have hq₀ : (B₁.toEuclideanLin z₁) q₀ = -3 := by
      change (B₁ *ᵥ z₁.ofLp) q₀ = -3
      rw [extractableSysMatrix_mulVec_apply]; norm_num [M, z₁, q₀, Matrix.vecMulVec_apply]
    have hq₁ : (B₁.toEuclideanLin z₁) q₁ = 0 := by
      change (B₁ *ᵥ z₁.ofLp) q₁ = 0
      rw [extractableSysMatrix_mulVec_apply]; norm_num [M, z₁, q₁, Matrix.vecMulVec_apply]
    rw [hq₀, hq₁]; norm_num
  have hB₁_le : B₁.minPosSingularValue ^ 2 ≤ 3 := by
    have h := B₁.sq_minPosSingularValue_mul_norm_sq_le_of_mem_orthogonal_ker hz₁_orth
    rw [hz₁_sq, hB₁z_sq] at h; linarith
  have hB₀_rk : B₀.rank = 2 := by omega
  have hB₀_ne : B₀ ≠ 0 := fun h0 ↦ by rw [h0, Matrix.rank_zero] at hB₀_rk; omega
  have hσ₀_pos : 0 < B₀.minPosSingularValue := B₀.minPosSingularValue_pos_iff.mpr hB₀_ne
  let idx₁ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (obsRows (transposeObs Ω₂)))) :=
    ⟨1, by rw [finrank_euclideanSpace, hcard0]; decide⟩
  set b := B₀.toEuclideanLin.rightSingularBasis idx₁
  have hb_norm : ‖b‖ ^ 2 = 1 := by rw [B₀.toEuclideanLin.rightSingularBasis.norm_eq_one, one_pow]
  have hgram_b : (LinearMap.adjoint B₀.toEuclideanLin ∘ₗ B₀.toEuclideanLin) b =
      (B₀.minPosSingularValue ^ 2) • b := by
    simpa [idx₁, B₀.minPosSingularValue_def, hB₀_rk] using
      B₀.toEuclideanLin.adjoint_comp_self_rightSingularBasis idx₁
  have hB₀b_sq : ‖B₀.toEuclideanLin b‖ ^ 2 = B₀.minPosSingularValue ^ 2 := calc
    ‖B₀.toEuclideanLin b‖ ^ 2 = ⟪B₀.toEuclideanLin b, B₀.toEuclideanLin b⟫_ℝ :=
      (real_inner_self_eq_norm_sq _).symm
    _ = ⟪b, (LinearMap.adjoint B₀.toEuclideanLin ∘ₗ B₀.toEuclideanLin) b⟫_ℝ := by
        rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    _ = B₀.minPosSingularValue ^ 2 := by
        rw [hgram_b, inner_smul_right, real_inner_self_eq_norm_sq, hb_norm, mul_one]
  let w₀ : EuclideanSpace ℝ (obsRows (transposeObs Ω₂)) :=
    WithLp.toLp 2 fun r ↦ (![1, 1, 2] : Fin 3 → ℝ) r.1
  have hw₀_ker : B₀.toEuclideanLin w₀ = 0 :=
    toEuclideanLin_extractableSysMatrix_eq_zero_iff.mpr
      (obsRow_factor_mem_extractableSolSubspace_and_entirelyNonzero hMT_comp hMT_nz).1
  have hwb0 : ⟪w₀, b⟫_ℝ = 0 := by
    have h0 : (B₀.minPosSingularValue ^ 2) * ⟪w₀, b⟫_ℝ = 0 := calc
      (B₀.minPosSingularValue ^ 2) * ⟪w₀, b⟫_ℝ = ⟪w₀, (B₀.minPosSingularValue ^ 2) • b⟫_ℝ :=
        (inner_smul_right _ _ _).symm
      _ = ⟪B₀.toEuclideanLin w₀, B₀.toEuclideanLin b⟫_ℝ := by
          rw [← hgram_b, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      _ = 0 := by rw [hw₀_ker, inner_zero_left]
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hσ₀_pos.ne')
  let s₀ : obsRows (transposeObs Ω₂) := ⟨0, mem_obsRows.mpr ⟨0, by rw [mem_transposeObs]; decide⟩⟩
  let s₁ : obsRows (transposeObs Ω₂) := ⟨1, mem_obsRows.mpr ⟨1, by rw [mem_transposeObs]; decide⟩⟩
  let s₂ : obsRows (transposeObs Ω₂) := ⟨2, mem_obsRows.mpr ⟨0, by rw [mem_transposeObs]; decide⟩⟩
  have hobs0_pair : ({s₀, s₁, s₂} : Finset (obsRows (transposeObs Ω₂))) = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [hcard0]; decide)
  have hb_orth_sum : b.ofLp s₀ + b.ofLp s₁ + 2 * b.ofLp s₂ = 0 := by
    rw [PiLp.inner_apply, ← hobs0_pair, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hwb0
    have v0 : w₀.ofLp s₀ = 1 := rfl
    have v1 : w₀.ofLp s₁ = 1 := rfl
    have v2 : w₀.ofLp s₂ = 2 := rfl
    simp only [RCLike.inner_apply, RCLike.conj_to_real, v0, v1, v2] at hwb0; linarith
  have hb_sum_sq : b.ofLp s₀ ^ 2 + b.ofLp s₁ ^ 2 + b.ofLp s₂ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, ← hobs0_pair, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton] at hb_norm
    simp only [Real.norm_eq_abs, sq_abs] at hb_norm; linarith
  let p₀ : ExtractableRowIdx (transposeObs Ω₂) :=
    ⟨(0, 0, 2), by rw [mem_transposeObs, mem_transposeObs]; decide⟩
  let p₁ : ExtractableRowIdx (transposeObs Ω₂) :=
    ⟨(1, 1, 2), by rw [mem_transposeObs, mem_transposeObs]; decide⟩
  have hp_le : ((B₀.toEuclideanLin b).ofLp p₀) ^ 2 + ((B₀.toEuclideanLin b).ofLp p₁) ^ 2 ≤
      ‖B₀.toEuclideanLin b‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({p₀, p₁} : Finset _))
      (f := fun r ↦ ‖(B₀.toEuclideanLin b).ofLp r‖ ^ 2) (fun _ _ _ ↦ sq_nonneg _)
    rwa [Finset.sum_pair (by decide : p₀ ≠ p₁), Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs]
      at this
  have hp₀_val : (B₀.toEuclideanLin b).ofLp p₀ = b.ofLp s₂ - 2 * b.ofLp s₀ := by
    change (B₀ *ᵥ b.ofLp) p₀ = b.ofLp s₂ - 2 * b.ofLp s₀; rw [extractableSysMatrix_mulVec_apply]
    change Mᵀ 0 0 * b.ofLp s₂ - Mᵀ 2 0 * b.ofLp s₀ = _; norm_num [M, Matrix.vecMulVec_apply]
  have hp₁_val : (B₀.toEuclideanLin b).ofLp p₁ = b.ofLp s₂ - 2 * b.ofLp s₁ := by
    change (B₀ *ᵥ b.ofLp) p₁ = b.ofLp s₂ - 2 * b.ofLp s₁; rw [extractableSysMatrix_mulVec_apply]
    change Mᵀ 1 1 * b.ofLp s₂ - Mᵀ 2 1 * b.ofLp s₁ = _; norm_num [M, Matrix.vecMulVec_apply]
  have h4_le : 4 ≤ B₀.minPosSingularValue ^ 2 := by
    rw [← hB₀b_sq]; rw [hp₀_val, hp₁_val] at hp_le
    have hid : (b.ofLp s₂ - 2 * b.ofLp s₀) ^ 2 + (b.ofLp s₂ - 2 * b.ofLp s₁) ^ 2 =
        4 * (b.ofLp s₀ ^ 2 + b.ofLp s₁ ^ 2 + b.ofLp s₂ ^ 2) -
          4 * b.ofLp s₂ * (b.ofLp s₀ + b.ofLp s₁ + 2 * b.ofLp s₂) + 6 * b.ofLp s₂ ^ 2 := by ring
    rw [hid, hb_sum_sq, hb_orth_sum] at hp_le; linarith [sq_nonneg (b.ofLp s₂)]
  nlinarith [B₁.minPosSingularValue_nonneg, B₀.minPosSingularValue_nonneg]

/-- **Intended-domain joint non-vacuity witness for `thm_tensor_perturb_tree`**: the incomplete
`7`-entry `3 × 3 × 3` tensor `(treePerturbTensor, treePerturbObs)` (`7 < 27`) simultaneously
satisfies all hypotheses of `thm_tensor_perturb_tree` on `algRecursiveChain` and admits a strictly
nonzero perturbation `δA` inside the stability ball satisfying all conclusions. -/
theorem treePerturbWitness_nonvacuous :
    treePerturbObs.card = 7 ∧
      (∀ t : Fin 3, IsModeFull treePerturbObs t) ∧
      (∀ idx ∈ treePerturbObs, treePerturbTensor idx ≠ 0) ∧
      IsRankOneDeterminable treePerturbTensor treePerturbObs ∧
      ∃ c : RecursiveChain treePerturbTensor treePerturbObs,
        IsTensorRankOneCompletion treePerturbTensor treePerturbObs c.output ∧
        c.AllStepsExtractable ∧ c.AllStepsSparse ∧ c.AllStepsGapSeparated ∧
        ∃ ε > 0, ∃ C₁ > 0, ∃ C₂ > 0, ∃ δA : (Fin 3 → Fin 3) → ℝ,
          0 < tensorObsNorm δA treePerturbObs ∧ tensorObsNorm δA treePerturbObs < ε ∧
          ∃ c' : RecursiveChain (treePerturbTensor + δA) treePerturbObs,
            c'.origMode = c.origMode ∧ c'.SignAligned c ∧
            (∀ t : Fin 3,
              ‖WithLp.toLp 2 (c'.output t - c.output t)‖ ≤ C₁ * tensorObsNorm δA treePerturbObs) ∧
            frobeniusNorm (outerProd c'.output - outerProd c.output) ≤
              C₂ * tensorObsNorm δA treePerturbObs := by
  have hfac_nz : ∀ t i : Fin 3, treePerturbFactors t i ≠ 0 := by
    intro t i; fin_cases t <;> fin_cases i <;> norm_num [treePerturbFactors_def]
  obtain ⟨hfull, hA, _, hext2, hdet, hgap0, hgap1, hgap2_pos, hstep1_iff⟩ :=
    threeByThree_base_props hfac_nz (Ω := treePerturbObs) (Finset.Subset.refl _) (by decide)
  rw [← treePerturbTensor_def] at hA hext2 hdet hgap0 hgap1 hgap2_pos hstep1_iff
  set A := treePerturbTensor; set Ω := treePerturbObs
  have hcard7 : Ω.card = 7 := by decide
  have hcomp_f : IsTensorRankOneCompletion A Ω treePerturbFactors :=
    isTensorRankOneCompletion_iff.mpr fun _ _ ↦ rfl
  have hcomp_ex : IsTensorRankOneCompletable A Ω := isTensorRankOneCompletable_iff.mpr ⟨_, hcomp_f⟩
  have hΩ_ne : Ω.Nonempty := ⟨![0, 0, 0], by decide⟩
  let c := algRecursiveChain (by decide : 2 ≤ 3) A Ω hΩ_ne
  obtain ⟨k₀, hk₀, xStar, hxStar, tail, u_k, hu_k, hc_eq⟩ := c.exists_eq_step
  have hk₀_eq : k₀ = 2 := (hstep1_iff k₀).mp hk₀; subst hk₀_eq
  obtain ⟨k₁, hk₁, x₁, hx₁, ur₁, hur₁, uk₁, huk₁, htail_eq⟩ := tail.exists_eq_base
  let u_rem : (s : Fin 2) → Fin 3 → ℝ := fun s ↦ treePerturbFactors (succAbovePred 2 s)
  let U : obsRows (flatObs Ω 2) → ℝ := fun r ↦ outerProd u_rem (ofLex r.1)
  obtain ⟨hU_mem, hU_nz⟩ := obsRow_factor_mem_extractableSolSubspace_and_entirelyNonzero
    (isMatrixRankOneCompletion_flatMatrix_iff.mpr
      ((insertModeTuple_drop_self 2 treePerturbFactors).symm ▸ hcomp_f))
    (fun p hp ↦ by rw [flatMatrix_apply]; exact hA _ (mem_flatObs.mp hp))
  obtain ⟨r₀, hr₀⟩ := hext2.obsRows_nonempty
  have hmin2 := minSingularValue_flatSysMatrix_eq_zero_of_isRankOneExtractable hext2
  obtain ⟨β, hβ_eq⟩ := hext2.exists_smul_eq hU_mem
    (fun h0 ↦ isEntirelyNonzero_iff.mp hU_nz ⟨r₀, hr₀⟩ (congrFun h0 _))
    ((isStep2Vec_iff_mem_extractableSolSubspace_of_minSingularValue_eq_zero hmin2 xStar).mp
      hxStar).1
  have hβ_ne : β ≠ 0 := fun h0 ↦ hxStar.ne_zero (by simp [hβ_eq, h0])
  have hx_nz : ∀ slice ∈ reshapeObsSet Ω 2, reshapeObsTensor xStar slice ≠ 0 := fun slice hs ↦ by
    rw [reshapeObsTensor_of_mem xStar hs, congrFun hβ_eq]
    exact mul_ne_zero hβ_ne (isEntirelyNonzero_iff.mp hU_nz _)
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.vecMulVec ![1, 1, 2] ![1, 1, 2]
  let Ω₂ : Finset (Fin 3 × Fin 3) := {(0, 0), (1, 1), (2, 0), (0, 2), (1, 2)}
  have hΩ₂_eq : orderTwoObs (reshapeObsSet Ω 2) = Ω₂ := by
    ext ⟨a, b⟩
    rw [mem_orderTwoObs, mem_reshapeObsSet, mem_obsRows]
    simp only [mem_flatObs, ofLex_toLex, orderTwoIdx_three_eq, modeSplitEquiv_symm_three_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    fin_cases a <;> fin_cases b <;> decide
  have hM_eqOn : ∀ p ∈ Ω₂, orderTwoMatrix (reshapeObsTensor xStar) p.1 p.2 = (β • M) p.1 p.2 := by
    rintro ⟨a, b⟩ hp
    have hs : orderTwoIdx a b ∈ reshapeObsSet Ω 2 := mem_orderTwoObs.mp (hΩ₂_eq.symm ▸ hp)
    rw [orderTwoMatrix_apply, reshapeObsTensor_of_mem xStar hs, congrFun hβ_eq,
      Pi.smul_apply, smul_eq_mul, ofLex_toLex, outerProd_apply, Fin.prod_univ_two,
      orderTwoIdx_zero, orderTwoIdx_one]
    have h0 : succAbovePred (2 : Fin 3) 0 = 0 := by decide
    have h1 : succAbovePred (2 : Fin 3) 1 = 1 := by decide
    rw [h0, h1, Matrix.smul_apply, smul_eq_mul]
    simp only [M, Matrix.vecMulVec_apply]
    fin_cases a <;> fin_cases b <;> norm_num [treePerturbFactors_def]
  have hMT_eqOn : ∀ p ∈ transposeObs Ω₂,
      (orderTwoMatrix (reshapeObsTensor xStar))ᵀ p.1 p.2 = (β • Mᵀ) p.1 p.2 :=
    fun p hp ↦ hM_eqOn p.swap (mem_transposeObs.mp hp)
  have hgap_1_lt_0 :
      singularValueGap (flatSysMatrix (reshapeObsTensor xStar) (reshapeObsSet Ω 2) 1) <
        singularValueGap (flatSysMatrix (reshapeObsTensor xStar) (reshapeObsSet Ω 2) 0) := by
    rw [(flat_two_one_invariance _ _).2.2.2.2, (flat_two_zero_invariance _ _).2.2.2.2, hΩ₂_eq,
      extractableSysMatrix_eq_of_eqOn hM_eqOn, extractableSysMatrix_smul,
      extractableSysMatrix_eq_of_eqOn hMT_eqOn, extractableSysMatrix_smul,
      singularValueGap_smul, singularValueGap_smul]
    exact mul_lt_mul_of_pos_left treeStageOne_gap_lt (abs_pos.mpr hβ_ne)
  have hcomp_sub : IsTensorRankOneCompletable (reshapeObsTensor xStar) (reshapeObsSet Ω 2) := by
    refine isTensorRankOneCompletable_iff.mpr
      ⟨Function.update u_rem 0 (β • u_rem 0), isTensorRankOneCompletion_iff.mpr fun s hs ↦ ?_⟩
    have hout := congrFun (Matrix.outerProd_update_smul u_rem 0 β (u_rem 0)) s
    rw [Function.update_eq_self] at hout; rw [reshapeObsTensor_of_mem xStar hs, hout]
    exact congrFun hβ_eq ⟨toLex s, mem_reshapeObsSet.mp hs⟩
  have hmin_sub := minSingularValue_flatSysMatrix_eq_zero_of_completable hcomp_sub hx_nz
    (reshapeObsSet_nonempty_iff.mpr hΩ_ne)
  have hk₁_eq : k₁ = 0 := by
    have hk₁' := isStep1Mode_iff.mp hk₁
    rcases fin2_cases k₁ with rfl | rfl
    · rfl
    · linarith [hk₁'.2 0 (by simp [hmin_sub]), hgap_1_lt_0]
  subst hk₁_eq
  have hconn2 := five_edge_tree_connected (Ω₂ := Ω₂) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hext_tail : IsRankOneExtractable
      (flatMatrix (reshapeObsTensor xStar) 0) (flatObs (reshapeObsSet Ω 2) 0) := by
    rw [isRankOneExtractable_flatMatrix_two_zero_iff, hΩ₂_eq]
    refine isRankOneExtractable_of_connected_of_completable ?_
      ((obsBipartiteGraph_transposeObs_connected_iff Ω₂).mpr hconn2)
      ((isMatrixRankOneCompletable_transpose _ _).mpr
        (hΩ₂_eq ▸ isTensorRankOneCompletable_two_iff.mp hcomp_sub))
    rintro ⟨a, b⟩ hp; rw [hMT_eqOn (a, b) hp]
    refine mul_ne_zero hβ_ne ?_
    fin_cases a <;> fin_cases b <;> norm_num [M, Matrix.vecMulVec_apply]
  have hext_c : c.AllStepsExtractable := by
    rw [hc_eq, AlgChain.allStepsExtractable_step, htail_eq, AlgChain.allStepsExtractable_base]
    exact ⟨hext2, hext_tail⟩
  have hcomp_c := isTensorRankOneCompletion_of_algChain hfull hA hcomp_ex c hext_c
  have hcols_card {r : ℕ} {d : Fin r → ℕ} {S : Finset ((t : Fin r) → Fin (d t))} {k : Fin r}
      (hf : IsModeFull S k) : (obsCols (flatObs S k)).card = d k := by
    have hcu : obsCols (flatObs S k) = Finset.univ := Finset.eq_univ_iff_forall.mpr fun j ↦
      mem_obsCols.mpr (isColFull_iff.mp (isColFull_flatObs_iff.mpr hf) j)
    rw [hcu, Finset.card_univ, Fintype.card_fin]
  have hsparse_c : c.AllStepsSparse := by
    rw [hc_eq, AlgChain.allStepsSparse_step, htail_eq, AlgChain.allStepsSparse_base]
    refine ⟨?_, ?_⟩
    · have hc1 : (flatObs Ω 2).card = 7 := (card_flatObs Ω 2).trans hcard7
      have hc2 : (obsRows (flatObs Ω 2)).card = 5 := by
        rw [← Finset.card_map ofLex.toEmbedding, ← reshapeObsSet_def,
          ← Finset.card_map (orderTwoEquiv _).toEmbedding, ← orderTwoObs_def, hΩ₂_eq]; decide
      have hc3 : (obsCols (flatObs Ω 2)).card = 3 := hcols_card (hfull 2)
      omega
    · have hc1 : (flatObs (reshapeObsSet Ω 2) 0).card = 5 := by
        rw [card_flatObs, ← Finset.card_map (orderTwoEquiv _).toEmbedding, ← orderTwoObs_def,
          hΩ₂_eq]; decide
      have hc2 : (obsRows (flatObs (reshapeObsSet Ω 2) 0)).card = 3 := by
        have hfull1 := (isModeFull_reshapeObsSet_iff Ω 2 1).mpr (hfull (succAbovePred 2 1))
        have hrf : obsRows (flatObs (reshapeObsSet Ω 2) 0) = Finset.univ := by
          ext r; simp only [Finset.mem_univ, iff_true, mem_obsRows]
          obtain ⟨s, hs, hr0⟩ := isModeFull_iff.mp hfull1 (ofLex r 0)
          refine ⟨s 0, mem_flatObs.mpr ?_⟩
          have heq : (modeSplitEquiv (dropModeDim (fun _ ↦ 3) 2) 0).symm (ofLex r, s 0) = s := by
            funext t
            rcases fin2_cases t with rfl | rfl
            · exact modeSplitEquiv_symm_self (m := 2) _ 0 (ofLex r) (s 0)
            · have hsap : succAbovePred (0 : Fin 2) 0 = 1 := by decide
              rw [← hsap]
              exact (modeSplitEquiv_symm_succAbovePred (m := 2) _ 0 (ofLex r) (s 0) 0).trans
                hr0.symm
          rwa [heq]
        rw [hrf]; decide
      have hc3 : (obsCols (flatObs (reshapeObsSet Ω 2) 0)).card = 3 :=
        hcols_card ((isModeFull_reshapeObsSet_iff Ω 2 0).mpr (hfull (succAbovePred 2 0)))
      omega
  have hgap_c : c.AllStepsGapSeparated := by
    rw [hc_eq, AlgChain.allStepsGapSeparated_step, htail_eq, AlgChain.allStepsGapSeparated_base]
    refine ⟨⟨singularValueGap (flatSysMatrix A Ω 2), hgap2_pos, fun i hi ↦ ?_⟩,
      ⟨_, sub_pos.mpr hgap_1_lt_0, fun i hi ↦ ?_⟩⟩
    · rcases fin3_cases i with rfl | rfl | rfl
      · rw [hgap0, zero_add]
      · rw [hgap1, zero_add]
      · exact (hi rfl).elim
    · rcases fin2_cases i with rfl | rfl
      · exact (hi rfl).elim
      · linarith
  obtain ⟨ε, hε, _, _, C₁, hC₁, C₂, hC₂, hthm⟩ :=
    thm_tensor_perturb_tree hfull hA hdet c hcomp_c hext_c hsparse_c hgap_c
  let q₀ : Fin 3 → Fin 3 := ![0, 0, 0]
  let δA : (Fin 3 → Fin 3) → ℝ := fun idx ↦ if idx = q₀ then ε / 2 else 0
  have hnorm_δA : tensorObsNorm δA Ω = ε / 2 := by
    rw [tensorObsNorm_def, Finset.sum_eq_single q₀ (fun idx _ hne ↦ by simp [δA, hne])
      (fun h ↦ absurd (by decide : q₀ ∈ Ω) h)]
    simp [δA, Real.sqrt_sq (half_pos hε).le]
  obtain ⟨hm_all, _, ⟨c', hc'_al⟩, hbd⟩ := hthm δA (by linarith)
  obtain ⟨_, hfac, hout⟩ := hbd c' hc'_al
  exact ⟨hcard7, hfull, hA, hdet, c, hcomp_c, hext_c, hsparse_c, hgap_c,
    ε, hε, C₁, hC₁, C₂, hC₂, δA, by linarith, by linarith,
    c', (hm_all c').1, hc'_al, hfac, hout⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2604_23104
