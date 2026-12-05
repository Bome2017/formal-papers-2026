module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Overman, "Planning Against Learning
   in Rank-1 Games", arXiv:2608.18067, https://arxiv.org/abs/2608.18067. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18067.ControlDiscrete
public import Papers.arxiv_2608_18067.HardnessComplexity
public import Papers.arxiv_2608_18067.PathIndependence
public import Papers.arxiv_2608_18067.TrainHarvest
public import Papers.arxiv_2608_18067.TwoActionOrdering

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Non-Degenerate Witnesses

Non-degenerate intended-domain witnesses certifying joint satisfiability of the main predicates,
constructions, and theorem hypotheses across all sections of William Overman,
*"Planning Against Learning in Rank-1 Games"* (`arXiv:2608.18067`):

- Train-then-harvest strict dynamic separation (`L = 3, T = 1, η = 3`).
- Rational `[0, 1]` rank-one `BimatrixCode` witnessing `IsRankOneBimatrixCode` and
  `IsBoundedRankOneInstance`.
- Complete triangle `K_3` (YES instance, `k = 3`, `12` learner actions) and path `P_3`
  (NO instance, `k = 3`, `8` learner actions) witnessing the hyperbolic gadget, normalization,
  and strict threshold separation across `1 / 10`.
- Non-trivial `2 × 3` one-dimensional centered-state rank-one game (with non-constant `v`)
  witnessing `cor_onedim` and `pathInd_tfae`.
- Non-trivial `3 × 2` strictly ordered game witnessing `twoAction_global_ordering` and
  `concave_subclass_concaveOn`.
- Non-trivial `2 × 2` mixed-sign-`u` game witnessing `twoByTwo_one_switch`.
- Concrete 2-step discrete-time MWU trajectory with strictly positive KL movement term.
-/

public section

open Finset Matrix Set
open Cslib.GameTheory

namespace Papers.arxiv_2608_18067

section NonDegenerateWitnesses

/-- Concrete witness for **Propositions `prop:lambert` and `prop:linear-gap`**: at `L = 3, T = 1`
(`η = 3`), the optimal constant reward is `1 / 2` while the optimal dynamic reward is strictly
larger (`W(e^2) / 3 > 1 / 2`). -/
theorem witness_trainHarvest_separation :
    optConstValue 3 0 1 trainHarvestA trainHarvestB = 1 / 2 ∧
      optConstValue 3 0 1 trainHarvestA trainHarvestB <
        optContValue 3 0 1 trainHarvestA trainHarvestB := by
  have hconst := trainHarvest_optConstValue_eq (L := 3) (T := 1) (by norm_num) (by norm_num)
    (by norm_num)
  have hsep := trainHarvest_linear_separation (L := 3) (T := 1) (by norm_num) (by norm_num)
    (by norm_num)
  rw [div_one] at hconst hsep
  exact ⟨hconst, by linarith [hsep.1, hsep.2]⟩

/-- Rational `BimatrixCode` encoding the `2 × 2` train-then-harvest game. -/
def trainHarvestCode : BimatrixCode :=
  { matA := [[0, 0], [0, 1]]
    matB := [[0, 1], [0, 0]] }

/-- Concrete non-degenerate witness for `IsRankOneBimatrixCode` and `IsBoundedRankOneInstance`
with `2` optimizer actions, `2` learner actions, entries in `[0, 1]`, and horizon `T = 2`. -/
theorem witness_boundedRankOneInstance :
    IsRankOneBimatrixCode trainHarvestCode ∧
      IsBoundedRankOneInstance (trainHarvestCode, 2) := by
  have hwf : trainHarvestCode.WellFormed :=
    (BimatrixCode.wellFormed_iff_wellFormedB trainHarvestCode).2 (by decide)
  have hA_eq : ∀ i j, trainHarvestCode.toGame.A i j =
      if i.1 = 1 ∧ j.1 = 1 then 1 else 0 := fun i j ↦ by
    change ((trainHarvestCode.matA.getD i.1 []).getD j.1 0 : ℝ) = _
    fin_cases i <;> fin_cases j <;> norm_num [trainHarvestCode]
  have hB_eq : ∀ i j, trainHarvestCode.toGame.B i j =
      if i.1 = 0 ∧ j.1 = 1 then 1 else 0 := fun i j ↦ by
    change ((trainHarvestCode.matB.getD i.1 []).getD j.1 0 : ℝ) = _
    fin_cases i <;> fin_cases j <;> norm_num [trainHarvestCode]
  have hfac : IsRankOneFactorization trainHarvestCode.toGame.A trainHarvestCode.toGame.B
      (fun _ ↦ 1) (fun j ↦ if j.1 = 1 then 1 else 0) := by
    rw [isRankOneFactorization_iff]
    ext i j
    rw [Matrix.add_apply, hA_eq i j, hB_eq i j, Matrix.vecMulVec_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  have hrank : gameRank trainHarvestCode.toGame.A trainHarvestCode.toGame.B = 1 := by
    refine gameRank_eq_one_of_factorization hfac ?_ ?_
    · intro h
      have := congrFun h ⟨0, by decide⟩
      norm_num at this
    · intro h
      have := congrFun h ⟨1, by decide⟩
      norm_num at this
  have hro : IsRankOneBimatrixCode trainHarvestCode := isRankOneBimatrixCode_iff.2 ⟨hwf, hrank⟩
  refine ⟨hro, isBoundedRankOneInstance_iff.2 ⟨hro, by norm_num, ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩⟩
  · norm_num [trainHarvestCode, BimatrixCode.rows, BimatrixCode.cols]
  · rw [hA_eq i j]; split_ifs <;> norm_num
  · rw [hB_eq i j]; split_ifs <;> norm_num

/-- Complete triangle `K_3` on `Fin 3`. -/
def triangleSimpleGraph : SimpleGraph (Fin 3) := ⊤

/-- Three-vertex path `P_3` (`0 - 1 - 2`) on `Fin 3`. -/
def path3SimpleGraph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

/-- Decidability of adjacency for `triangleSimpleGraph`. -/
instance instDecidableRelTriangle : DecidableRel triangleSimpleGraph.Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v) (by rw [triangleSimpleGraph]; rfl)

/-- Decidability of adjacency for `path3SimpleGraph`. -/
instance instDecidableRelPath3 : DecidableRel path3SimpleGraph.Adj :=
  fun u v ↦ decidable_of_iff
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1))
    (by rw [path3SimpleGraph])

/-- Concrete YES (`K_3`, `ω = 3`, `12` learner actions) and NO (`P_3`, `ω = 2`, `8` learner
actions) witnesses for the hyperbolic edge gadget, `[0, 1]` normalization, and strict
threshold separation with margin `> 1 / 10` on both sides of `7 / 4`. -/
theorem witness_gadget_yes_no_separation :
    gameRank (gadgetA triangleSimpleGraph) (gadgetB triangleSimpleGraph) = 1 ∧
      gameRank (gadgetABar triangleSimpleGraph) (gadgetBBar triangleSimpleGraph) = 1 ∧
      (7 / 4 : ℝ) + 1 / 10 <
        optContValue 1 0 1 (gadgetA triangleSimpleGraph) (gadgetB triangleSimpleGraph) ∧
      optContValue 1 0 1 (gadgetA path3SimpleGraph) (gadgetB path3SimpleGraph) <
        (7 / 4 : ℝ) - 1 / 10 := by
  have hM3 : 1 ≤ (orderedEdgeFinset triangleSimpleGraph).card :=
    Finset.one_le_card.2 ⟨(0, 1), (mem_orderedEdgeFinset _).2 ⟨by decide, by
      rw [triangleSimpleGraph]; exact by decide⟩⟩
  have hMp : 1 ≤ (orderedEdgeFinset path3SimpleGraph).card :=
    Finset.one_le_card.2 ⟨(0, 1), (mem_orderedEdgeFinset _).2 ⟨by decide, by
      rw [path3SimpleGraph]; exact Or.inl ⟨rfl, rfl⟩⟩⟩
  have hcl3 : 3 ≤ triangleSimpleGraph.cliqueNum := by
    have hcl : triangleSimpleGraph.IsClique (Finset.univ : Finset (Fin 3)) := by
      intro _ _ _ _ hab
      rw [triangleSimpleGraph]
      exact hab
    exact le_trans (by decide : 3 ≤ (Finset.univ : Finset (Fin 3)).card) hcl.card_le_cliqueNum
  have hclp : path3SimpleGraph.cliqueNum ≤ 2 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨S, hS⟩ := path3SimpleGraph.exists_isNClique_cliqueNum
    have hcard : 3 ≤ S.card := by rw [hS.card_eq]; omega
    have hSub : S = Finset.univ :=
      Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) hcard)
    have hadj : path3SimpleGraph.Adj (0 : Fin 3) 2 := by
      refine hS.isClique ?_ ?_ (by decide) <;> simp [hSub]
    rw [path3SimpleGraph] at hadj
    rcases hadj with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  have hsep3 := clique_threshold_separation (n := 3) (k := 3) (by omega) (by omega)
    triangleSimpleGraph hM3
  have hsepp := clique_threshold_separation (n := 3) (k := 3) (by omega) (by omega)
    path3SimpleGraph hMp
  have hhi := (hsep3.2.1 hcl3).1
  have hlo := (hsepp.2.2 hclp).1
  norm_num at hhi hlo
  exact ⟨gadget_rank_eq_one (by omega) triangleSimpleGraph hM3,
    gadgetBar_rank_eq_one (by omega) triangleSimpleGraph hM3, by linarith, by linarith⟩

/-- Concrete non-trivial `2 × 3` game (`u = ![1, 2]`, `v = ![1, 0, -1]`, `B = u wᵀ` with
centered `w = ![1, 0, -1]`) witnessing **Theorem `thm:pathind`** and **Corollary `cor:onedim`**
with non-constant `v` and non-zero `A, B`. -/
theorem witness_pathInd_oneDim :
    let u : Fin 2 → ℝ := ![1, 2]
    let v : Fin 3 → ℝ := ![1, 0, -1]
    let w : Fin 3 → ℝ := ![1, 0, -1]
    let B : Matrix (Fin 2) (Fin 3) ℝ := Matrix.vecMulVec u w
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.vecMulVec u v - B
    gameRank A B = 1 ∧
      (∀ z ∈ interior (domD (ι := Fin 2) 2), strategicCurvature 1 B 0 u v z = 0) ∧
      optConstValue 1 0 2 A B = optContValue 1 0 2 A B := by
  intro u v w B A
  have hAB : IsRankOneFactorization A B u v := by
    rw [isRankOneFactorization_iff]; simp [A]
  have hu : u ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [u] at this
  have hv : v ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [v] at this
  have hBP : B * centeringProj (Fin 3) = Matrix.vecMulVec u w := by
    ext i j
    simp only [B, Matrix.mul_apply, Matrix.vecMulVec_apply, centeringProj_apply,
      Fin.sum_univ_three, Fintype.card_fin, u, w]
    fin_cases i <;> fin_cases j <;> norm_num
  have hcor := cor_onedim (η := 1) (T := 2) (by norm_num) (by norm_num) hAB 0 hBP
  have htfae := pathInd_tfae (η := 1) (T := 2) (by norm_num) (by norm_num) B 0 hu v
  have h4 : ∃ gBar : ℝ → ℝ, ∀ z ∈ domD (ι := Fin 2) 2,
      rankOneField 1 B 0 v z = gBar (u ⬝ᵥ z) :=
    ⟨fun s ↦ v ⬝ᵥ softmax 1 (centeringProj (Fin 3) *ᵥ 0 + s • w), fun z _ ↦ hcor.1 z⟩
  have hcurv : ∀ z ∈ interior (domD (ι := Fin 2) 2), strategicCurvature 1 B 0 u v z = 0 :=
    (htfae.out 4 2 (by rfl) (by rfl)).1 h4
  exact ⟨gameRank_eq_one_of_factorization hAB hu hv, hcurv, hcor.2.2⟩

/-- Concrete non-trivial `3 × 2` game with `u = ![1, 1, 1]`, `v = ![1, 0]` (`δ = 1 > 0`),
`d = ![3, 2, 1]`, and `ρ = ![3, 2, 1]` strictly decreasing with `ρ_2 = 1 ≥ δ`, witnessing
**Theorem `thm:sorting`** and **Appendix A.6 (`concave_subclass_concaveOn`)**. -/
theorem witness_twoAction_ordering_and_concave :
    let u : Fin 3 → ℝ := ![1, 1, 1]
    let v : Fin 2 → ℝ := ![1, 0]
    let B : Matrix (Fin 3) (Fin 2) ℝ := ![![3, 0], ![2, 0], ![1, 0]]
    let A : Matrix (Fin 3) (Fin 2) ℝ := Matrix.vecMulVec u v - B
    ConcaveOn ℝ (scaledSimplex (ι := Fin 3) 2)
        (contiguousBlockReward 1 A B 0 (List.finRange 3)) ∧
      ∃ (i₀ : Fin 3) (τStar : Fin 3 → ℝ), τStar ∈ scaledSimplex 2 ∧
        contReward 1 0 2 A B
          (blockScheduleStrategy i₀ (contiguousBlockSchedule (List.finRange 3) τStar)) =
          optContValue 1 0 2 A B := by
  intro u v B A
  have hAB : IsRankOneFactorization A B u v := by
    rw [isRankOneFactorization_iff]; simp [A]
  have hδ : 0 < twoActionDelta v := by
    rw [twoActionDelta_eq]; norm_num [v]
  have hu : ∀ i : Fin 3, 0 < u i := fun i ↦ by fin_cases i <;> norm_num [u]
  have hd_val : ∀ i : Fin 3, twoActionD B i = ![3, 2, 1] i := fun i ↦ by
    rw [twoActionD_apply]
    fin_cases i <;> norm_num [B]
  have hd : ∀ i : Fin 3, 0 < twoActionD B i := fun i ↦ by
    rw [hd_val i]; fin_cases i <;> norm_num
  have hanti : Antitone fun i : Fin 3 ↦ twoActionD B i / u i := fun i j hij ↦ by
    dsimp only
    rw [hd_val i, hd_val j]
    fin_cases i <;> fin_cases j <;> simp_all [u] ; norm_num
  have hlast : ∀ i : Fin 3, twoActionDelta v ≤ twoActionD B i / u i := fun i ↦ by
    rw [twoActionDelta_eq, hd_val i]
    fin_cases i <;> norm_num [u, v]
  have hconc := concave_subclass_concaveOn (η := 1) (T := 2) (by norm_num) hAB 0 hδ hu hd hanti
    hlast
  have hnd : (List.finRange 3).Nodup := List.nodup_finRange 3
  have hmem : ∀ i : Fin 3, i ∈ List.finRange 3 := fun i ↦ List.mem_finRange i
  have hsort :
      (0 < twoActionDelta v →
        (List.finRange 3).Pairwise fun i j ↦ twoActionD B j / u j ≤ twoActionD B i / u i) ∧
      (twoActionDelta v < 0 →
        (List.finRange 3).Pairwise fun i j ↦ twoActionD B i / u i ≤ twoActionD B j / u j) := by
    refine ⟨fun _ ↦ ?_, fun hneg ↦ absurd hneg (not_lt_of_gt hδ)⟩
    have hlt : (List.finRange 3).Pairwise (· < ·) := List.pairwise_lt_finRange 3
    exact hlt.imp fun hij ↦ hanti hij.le
  obtain ⟨_, _, i₀, τStar, hτ_mem, _, _, hopt⟩ :=
    twoAction_global_ordering (η := 1) (T := 2) (by norm_num) (by norm_num) hAB 0 hu
      (List.finRange 3) hnd hmem hsort
  exact ⟨hconc, i₀, τStar, hτ_mem, hopt⟩

/-- Concrete non-trivial `2 × 2` game with mixed-sign `u = ![1, -1]` witnessing
**Corollary `cor:one-switch`** (`twoByTwo_one_switch`) for the `1 → 0` order (`χ = -6 < 0`). -/
theorem witness_twoByTwo_mixedSign_oneSwitch :
    let u : Fin 2 → ℝ := ![1, -1]
    let v : Fin 2 → ℝ := ![2, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![2, 0]]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec u v - B
    ∃ τStar ∈ Icc (0 : ℝ) 2,
      IsAdmissibleStrategy 2
          (blockScheduleStrategy (1 : Fin 2) [((1 : Fin 2), τStar), ((0 : Fin 2), 2 - τStar)]) ∧
      contReward 1 0 2 A B
          (blockScheduleStrategy (1 : Fin 2) [((1 : Fin 2), τStar), ((0 : Fin 2), 2 - τStar)]) =
        optContValue 1 0 2 A B := by
  intro u v B A
  have hAB : IsRankOneFactorization A B u v := by
    rw [isRankOneFactorization_iff]; simp [A]
  have hpref : 0 ≤ twoActionDelta v * (u 0 * twoActionD B 1 - u 1 * twoActionD B 0) := by
    rw [twoActionDelta_eq, twoActionD_apply, twoActionD_apply]
    norm_num [u, v, B]
  exact (twoByTwo_one_switch (η := 1) (T := 2) (by norm_num) (by norm_num) hAB 0 (1 : Fin 2)
    (0 : Fin 2) (by decide) hpref).2

/-- Concrete 2-step discrete-time MWU trajectory on the train-then-harvest game witnessing
**Appendix A.8 (`discrete_rankOne_decomposition`)** with strictly positive KL movement. -/
theorem witness_discrete_rankOne_strict_kl :
    let x : ℕ → Fin 2 → ℝ := fun t ↦ if t = 0 then ![1, 0] else ![0, 1]
    let h := discreteState trainHarvestB (0 : Fin 2 → ℝ) x
    let y := discreteStrategy 1 trainHarvestB (0 : Fin 2 → ℝ) x
    (∑ t ∈ Finset.range 2, x t ⬝ᵥ (trainHarvestA *ᵥ y t)) =
        logPartition 1 (0 : Fin 2 → ℝ) - logPartition 1 (h 2) +
          (∑ t ∈ Finset.range 2, ((fun _ ↦ (1 : ℝ)) ⬝ᵥ x t) * ((![0, 1] : Fin 2 → ℝ) ⬝ᵥ y t)) +
          (1 : ℝ)⁻¹ * ∑ t ∈ Finset.range 2, discreteKL (y t) (y (t + 1)) ∧
      0 < discreteKL (y 0) (y 1) := by
  intro x h y
  refine ⟨discrete_rankOne_decomposition (by norm_num) trainHarvest_factorization 0 x 2, ?_⟩
  have hkl : bregmanLogPartition 1 (h 1) (h 0) = (1 : ℝ)⁻¹ * discreteKL (y 0) (y 1) := by
    simp only [y, discreteStrategy_eq]
    exact discrete_bregman_eq_klDiv (η := 1) (by norm_num) (h 1) (h 0)
  rw [inv_one, one_mul] at hkl
  rw [← hkl, bregmanLogPartition_eq]
  have hh0 : h 0 = (0 : Fin 2 → ℝ) := discreteState_zero trainHarvestB 0 x
  have hh1 : h 1 = ![0, 1] := by
    have hs := discreteState_succ trainHarvestB (0 : Fin 2 → ℝ) x 0
    rw [discreteState_zero, zero_add] at hs
    change discreteState trainHarvestB (0 : Fin 2 → ℝ) x 1 = ![0, 1]
    rw [hs]
    ext j
    fin_cases j <;>
      simp [x, Matrix.mulVec, dotProduct, trainHarvestB_apply]
  rw [hh0, hh1, logPartition_eq, logPartition_eq]
  simp only [dotProduct, Fin.sum_univ_two, softmax_eq, one_mul, inv_one, Pi.sub_apply,
    Pi.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero,
    mul_zero, one_add_one_eq_two]
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hgt : Real.exp (1 / 2 : ℝ) < (1 + Real.exp 1) / 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have hne : Real.exp (1 / 2 : ℝ) ≠ 1 := by
      intro heq
      have h12 : (1 / 2 : ℝ) = 0 := Real.exp_injective (heq.trans Real.exp_zero.symm)
      norm_num at h12
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.2 hne)]
  have hlog := Real.log_lt_log (Real.exp_pos (1 / 2)) hgt
  rw [Real.log_exp, Real.log_div (by positivity) (by norm_num)] at hlog
  linarith

end NonDegenerateWitnesses

end Papers.arxiv_2608_18067
