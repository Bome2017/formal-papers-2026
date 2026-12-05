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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2608_18067.BlockApprox

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.List.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Action Global Ordering, One-Switch `2 × 2` Value, and Concave Subclass

Formalizes the second half of Appendix A.3 (`main.tex:897-964`) and Appendix A.6
(`app:concave`, `main.tex:1084-1113`) of William Overman,
*"Planning Against Learning in Rank-1 Games"* (`arXiv:2608.18067`):

- **Theorem `thm:sorting`** (`main.tex:897-911`): global optimal contiguous block ordering
  by `ρ_i = d_i / u_i` with at most `n - 1` switches (`twoAction_global_ordering`,
  `exists_twoAction_global_ordering`).
- **Corollary `cor:one-switch`** (`main.tex:915-964`): one-switch optimality in `2 × 2` games
  governed by `χ = δ (u_1 d_0 - u_0 d_1)` and explicit 1D closed-form `L_η`, `Ψ_η`, `𝒥_i`
  (`eq:Psi`, `eq:block-reward`, `eq:2x2-value`).
- **Appendix A.6** (`app:concave`, `main.tex:1084-1113`): exact objective rewriting
  (`eq:concave-objective`, `concave_subclass_objective_eq`) and concavity proposition for the
  `δ > 0, u_i > 0, d_i > 0, ρ_0 ≥ ... ≥ ρ_{n-1} ≥ δ` subclass (`concave_subclass_concaveOn`).
-/

public section

open Finset Matrix MeasureTheory Set
open Cslib.GameTheory Cslib.GameTheory.PredictionMarket

namespace Papers.arxiv_2608_18067

section GlobalOrdering

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Theorem `thm:sorting` (Global ordering for a two-action learner)** (`main.tex:897-911`):
for `m = 2`, `A + B = u vᵀ`, `η > 0`, `T ≥ 0`, and `u_i > 0` for all `i`, any duplicate-free
action ordering `order` sorted nonincreasingly in `ρ_i = d_i / u_i` when `δ > 0` (nondecreasingly
when `δ < 0`, arbitrary when `δ = 0`) is optimal among all admissible controls with any fixed
occupation vector `τ`, and attains the global optimum `R*_cont` in at most `|ι| - 1` switches. -/
theorem twoAction_global_ordering [Nonempty ι] {η T : ℝ} (hη : 0 < η) (hT : 0 ≤ T)
    {A B : Matrix ι (Fin 2) ℝ} {u : ι → ℝ} {v : Fin 2 → ℝ}
    (hAB : IsRankOneFactorization A B u v) (h₀ : Fin 2 → ℝ) (hu : ∀ i, 0 < u i)
    (order : List ι) (hord_nodup : order.Nodup) (hord_mem : ∀ i : ι, i ∈ order)
    (hord_sort :
      (0 < twoActionDelta v →
        order.Pairwise fun i j ↦ twoActionD B j / u j ≤ twoActionD B i / u i) ∧
      (twoActionDelta v < 0 →
        order.Pairwise fun i j ↦ twoActionD B i / u i ≤ twoActionD B j / u j)) :
    (∀ x : ℝ → ι → ℝ, IsAdmissibleStrategy T x →
      contReward η h₀ T A B x ≤ contiguousBlockReward η A B h₀ order (cumPlay x T)) ∧
    IsGreatest ((contiguousBlockReward η A B h₀ order) '' scaledSimplex T)
      (optContValue η h₀ T A B) ∧
    ∃ (i₀ : ι) (τStar : ι → ℝ), τStar ∈ scaledSimplex T ∧
      IsAdmissibleStrategy T (blockScheduleStrategy i₀ (contiguousBlockSchedule order τStar)) ∧
      (contiguousBlockSchedule order τStar).length = Fintype.card ι ∧
      contReward η h₀ T A B (blockScheduleStrategy i₀ (contiguousBlockSchedule order τStar)) =
        optContValue η h₀ T A B := by
  have hcurv : order.Pairwise fun i j ↦ ∀ z : ι → ℝ, 0 ≤ strategicCurvature η B h₀ u v z i j := by
    rcases lt_trichotomy (twoActionDelta v) 0 with hneg | hzero | hpos
    · refine (hord_sort.2 hneg).imp fun {i j} hij z ↦ ?_
      rw [twoAction_strategicCurvature]
      have hsig0 : 0 < Real.sigmoid (η * twoActionLogOdds B h₀ z) := Real.sigmoid_pos _
      have hsig1 : 0 < 1 - Real.sigmoid (η * twoActionLogOdds B h₀ z) :=
        sub_pos.2 (Real.sigmoid_lt_one _)
      have hcross : u j * twoActionD B i - u i * twoActionD B j ≤ 0 := by
        rw [div_le_div_iff₀ (hu i) (hu j)] at hij
        linarith
      have hfac : η * twoActionDelta v * Real.sigmoid (η * twoActionLogOdds B h₀ z) *
          (1 - Real.sigmoid (η * twoActionLogOdds B h₀ z)) ≤ 0 := by
        have h1 : η * twoActionDelta v < 0 := mul_neg_of_pos_of_neg hη hneg
        nlinarith [mul_pos hsig0 hsig1]
      exact mul_nonneg_of_nonpos_of_nonpos hfac hcross
    · refine List.pairwise_iff_get.2 fun a b _ z ↦ ?_
      rw [twoAction_strategicCurvature, hzero]
      simp
    · refine (hord_sort.1 hpos).imp fun {i j} hij z ↦ ?_
      rw [twoAction_strategicCurvature]
      have hsig0 : 0 < Real.sigmoid (η * twoActionLogOdds B h₀ z) := Real.sigmoid_pos _
      have hsig1 : 0 < 1 - Real.sigmoid (η * twoActionLogOdds B h₀ z) :=
        sub_pos.2 (Real.sigmoid_lt_one _)
      have hcross : 0 ≤ u j * twoActionD B i - u i * twoActionD B j := by
        rw [div_le_div_iff₀ (hu j) (hu i)] at hij
        linarith
      have hfac : 0 ≤ η * twoActionDelta v * Real.sigmoid (η * twoActionLogOdds B h₀ z) *
          (1 - Real.sigmoid (η * twoActionLogOdds B h₀ z)) := by positivity
      exact mul_nonneg hfac hcross
  have hdom : ∀ x : ℝ → ι → ℝ, IsAdmissibleStrategy T x →
      contReward η h₀ T A B x ≤ contiguousBlockReward η A B h₀ order (cumPlay x T) := by
    intro x hx
    obtain ⟨i₀, blocks, hnn, hdur, hocc, _, htend⟩ := pure_block_approximation hT η A B h₀ hx
    have hle_seq : ∀ k : ℕ,
        contReward η h₀ T A B (blockScheduleStrategy i₀ (blocks k)) ≤
          contiguousBlockReward η A B h₀ order (cumPlay x T) := by
      intro k
      have hrew := contReward_blockScheduleStrategy η A B h₀ i₀ (blocks k) (hnn k)
      rw [hdur k] at hrew
      rw [hrew, contiguousBlockReward_eq, ← hocc k]
      exact blockListReward_le_ordered hη hAB h₀ order hord_nodup hcurv (blocks k) (hnn k)
        (fun b _ ↦ hord_mem b.1) 0
    exact le_of_tendsto htend (Filter.Eventually.of_forall hle_seq)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hdur_order : ∀ τ ∈ scaledSimplex T,
      blockListDur (contiguousBlockSchedule order τ) = T := by
    intro τ hτ
    simp only [blockListDur_eq, contiguousBlockSchedule_eq, List.map_map]
    have htoFin : order.toFinset = Finset.univ := by ext i; simp [hord_mem i]
    have hsum : (order.map τ).sum = ∑ i : ι, τ i := by
      rw [← htoFin, List.sum_toFinset _ hord_nodup]
    exact hsum.trans (mem_scaledSimplex_iff.1 hτ).2
  have hach : ∀ τ ∈ scaledSimplex T,
      contReward η h₀ T A B (blockScheduleStrategy i₀ (contiguousBlockSchedule order τ)) =
        contiguousBlockReward η A B h₀ order τ := by
    intro τ hτ
    have hnn : ∀ b ∈ contiguousBlockSchedule order τ, 0 ≤ b.2 := by
      intro b hb
      simp only [contiguousBlockSchedule_eq, List.mem_map] at hb
      obtain ⟨i, _, rfl⟩ := hb
      exact (mem_scaledSimplex_iff.1 hτ).1 i
    rw [← hdur_order τ hτ, contReward_blockScheduleStrategy η A B h₀ i₀ _ hnn,
      contiguousBlockReward_eq]
  obtain ⟨τStar, hτStar_mem, hτStar_max⟩ :=
    exists_isMaxOn_contiguousBlockReward hT η A B h₀ order
  have hopt_eq : optContValue η h₀ T A B = contiguousBlockReward η A B h₀ order τStar := by
    apply le_antisymm
    · refine optContValue_le η h₀ T A B fun x hx ↦ ?_
      exact (hdom x hx).trans (hτStar_max (cumPlay_end_mem_scaledSimplex hT hx))
    · rw [← hach τStar hτStar_mem]
      exact contReward_le_optContValue hT η h₀ A B
        (isAdmissibleStrategy_blockScheduleStrategy T i₀ _)
  have hlen : (contiguousBlockSchedule order τStar).length = Fintype.card ι := by
    rw [contiguousBlockSchedule_eq, List.length_map]
    have htoFin : order.toFinset = Finset.univ := by ext i; simp [hord_mem i]
    rw [← Finset.card_univ, ← htoFin, List.toFinset_card_of_nodup hord_nodup]
  refine ⟨hdom, ⟨⟨τStar, hτStar_mem, hopt_eq.symm⟩, ?_⟩, i₀, τStar, hτStar_mem,
    isAdmissibleStrategy_blockScheduleStrategy T i₀ _, hlen,
    (hach τStar hτStar_mem).trans hopt_eq.symm⟩
  rintro _ ⟨τ, hτ, rfl⟩
  rw [hopt_eq]
  exact hτStar_max hτ

/-- Existence of a canonical sorted ordering witnessing **Theorem `thm:sorting`**
(`main.tex:897-911`) for arbitrary finite action set `ι`. -/
theorem exists_twoAction_global_ordering [Nonempty ι] {η T : ℝ} (hη : 0 < η) (hT : 0 ≤ T)
    {A B : Matrix ι (Fin 2) ℝ} {u : ι → ℝ} {v : Fin 2 → ℝ}
    (hAB : IsRankOneFactorization A B u v) (h₀ : Fin 2 → ℝ) (hu : ∀ i, 0 < u i) :
    ∃ (order : List ι) (i₀ : ι) (τStar : ι → ℝ),
      order.Nodup ∧ (∀ i : ι, i ∈ order) ∧
      (0 < twoActionDelta v →
        order.Pairwise fun i j ↦ twoActionD B j / u j ≤ twoActionD B i / u i) ∧
      (twoActionDelta v < 0 →
        order.Pairwise fun i j ↦ twoActionD B i / u i ≤ twoActionD B j / u j) ∧
      τStar ∈ scaledSimplex T ∧
      (contiguousBlockSchedule order τStar).length = Fintype.card ι ∧
      IsAdmissibleStrategy T (blockScheduleStrategy i₀ (contiguousBlockSchedule order τStar)) ∧
      contReward η h₀ T A B (blockScheduleStrategy i₀ (contiguousBlockSchedule order τStar)) =
        optContValue η h₀ T A B := by
  classical
  let cmp : ι → ι → Bool :=
    if 0 < twoActionDelta v then
      fun i j ↦ decide (twoActionD B j / u j ≤ twoActionD B i / u i)
    else
      fun i j ↦ decide (twoActionD B i / u i ≤ twoActionD B j / u j)
  let order : List ι := Finset.univ.toList.mergeSort cmp
  have hperm : order.Perm Finset.univ.toList := List.mergeSort_perm _ _
  have hnd : order.Nodup := hperm.nodup_iff.2 (Finset.nodup_toList _)
  have hmem : ∀ i : ι, i ∈ order :=
    fun i ↦ hperm.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ i))
  have hpair_cmp : order.Pairwise fun i j ↦ cmp i j = true := by
    refine List.pairwise_mergeSort (le := cmp) ?_ ?_ _
    · intro a b c hab hbc
      dsimp only [cmp] at hab hbc ⊢
      split_ifs at hab hbc ⊢ <;> simp only [decide_eq_true_eq] at hab hbc ⊢ <;> linarith
    · intro a b
      dsimp only [cmp]
      split_ifs <;> simp only [Bool.or_eq_true, decide_eq_true_eq] <;> exact le_total _ _
  have hsort :
      (0 < twoActionDelta v →
        order.Pairwise fun i j ↦ twoActionD B j / u j ≤ twoActionD B i / u i) ∧
      (twoActionDelta v < 0 →
        order.Pairwise fun i j ↦ twoActionD B i / u i ≤ twoActionD B j / u j) := by
    constructor
    · intro hpos
      refine hpair_cmp.imp fun {i j} h ↦ ?_
      simpa [cmp, hpos] using h
    · intro hneg
      have hnot : ¬ 0 < twoActionDelta v := by linarith
      refine hpair_cmp.imp fun {i j} h ↦ ?_
      simpa [cmp, hnot] using h
  obtain ⟨_, _, i₀, τStar, hτ_mem, hadm, hlen, hopt⟩ :=
    twoAction_global_ordering hη hT hAB h₀ hu order hnd hmem hsort
  exact ⟨order, i₀, τStar, hnd, hmem, hsort.1, hsort.2, hτ_mem, hlen, hadm, hopt⟩

end GlobalOrdering

section TwoByTwoExplicit

/-- Softplus antiderivative `L_η(r) = (1 / η) log (1 + exp (η r))` (`main.tex:936`). -/
noncomputable def softplusL (η r : ℝ) : ℝ :=
  η⁻¹ * Real.log (1 + Real.exp (η * r))

/-- Explicit integrated sigmoid `Ψ_η(r, d, s)` (`eq:Psi`, `main.tex:940-945`). -/
noncomputable def blockPsi (η r d s : ℝ) : ℝ :=
  if d ≠ 0 then (softplusL η (r + d * s) - softplusL η r) / d else s * Real.sigmoid (η * r)

/-- Explicit accumulated reward `𝒥_i(r, s)` of pure row `i` for duration `s` from log-odds `r`
(`eq:block-reward`, `main.tex:949-951`). -/
noncomputable def blockRewardJ {ι : Type*} (η : ℝ) (A B : Matrix ι (Fin 2) ℝ) (i : ι)
    (r s : ℝ) : ℝ :=
  A i 1 * s + (A i 0 - A i 1) * blockPsi η r (twoActionD B i) s

/-- Derivative of `softplusL η` is `r ↦ σ(η r)`. -/
theorem hasDerivAt_softplusL {η : ℝ} (hη : 0 < η) (r : ℝ) :
    HasDerivAt (softplusL η) (Real.sigmoid (η * r)) r := by
  have hpos : 0 < 1 + Real.exp (η * r) := by positivity
  have hexp : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (η * x)) (η * Real.exp (η * r)) r := by
    have hmul : HasDerivAt (fun x : ℝ ↦ η * x) η r := by
      simpa only [mul_one] using (hasDerivAt_id' r).const_mul η
    have h := (Real.hasDerivAt_exp (η * r)).comp r hmul
    simpa only [Function.comp_def, mul_comm] using h.const_add (1 : ℝ)
  have hlog := (hexp.log hpos.ne').const_mul η⁻¹
  refine hlog.congr_deriv ?_
  rw [Real.sigmoid_def]
  have hepos : 0 < Real.exp (η * r) := Real.exp_pos _
  have hneg : Real.exp (-(η * r)) = (Real.exp (η * r))⁻¹ := Real.exp_neg _
  rw [hneg]
  field_simp [hη.ne', hpos.ne', hepos.ne']
  ring

/-- Global convexity of `softplusL η` for `η > 0`. -/
theorem convexOn_softplusL {η : ℝ} (hη : 0 < η) :
    ConvexOn ℝ (Set.univ : Set ℝ) (softplusL η) := by
  refine ⟨convex_univ, fun r₁ _ r₂ _ a b ha hb hab ↦ ?_⟩
  have hbridge (r : ℝ) : softplusL η r = logPartition η ![r, 0] := by
    rw [softplusL, logPartition_eq, Fin.sum_univ_two]
    simp [add_comm]
  have haff : ![a * r₁ + b * r₂, (0 : ℝ)] = a • ![r₁, 0] + b • ![r₂, 0] := by
    ext k; fin_cases k <;> simp
  have hconv := (convexOn_logPartition (κ := Fin 2) hη).2 (Set.mem_univ ![r₁, 0])
    (Set.mem_univ ![r₂, 0]) ha hb hab
  simp only [smul_eq_mul] at hconv ⊢
  rw [hbridge (a * r₁ + b * r₂), haff, hbridge r₁, hbridge r₂]
  exact hconv

/-- Exact integral of `t ↦ σ(η (r + d t))` over `[0, s]` equals `blockPsi η r d s`
(`eq:Psi`, `main.tex:939-945`). -/
theorem integral_sigmoid_affine {η : ℝ} (hη : 0 < η) (r d s : ℝ) :
    (∫ t in (0 : ℝ)..s, Real.sigmoid (η * (r + d * t))) = blockPsi η r d s := by
  unfold blockPsi
  split_ifs with hd
  · have hderiv : ∀ t ∈ uIcc (0 : ℝ) s,
        HasDerivAt (fun x : ℝ ↦ softplusL η (r + d * x) / d)
          (Real.sigmoid (η * (r + d * t))) t := fun t _ ↦ by
      have haff : HasDerivAt (fun x : ℝ ↦ r + d * x) d t := by
        simpa only [mul_one] using ((hasDerivAt_id' t).const_mul d).const_add r
      have hcomp := ((hasDerivAt_softplusL hη (r + d * t)).comp t haff).div_const d
      refine hcomp.congr_deriv ?_
      field_simp [hd]
    have hcont : Continuous (fun t : ℝ ↦ Real.sigmoid (η * (r + d * t))) :=
      continuous_sigmoid.comp (continuous_const.mul (continuous_const.add
        (continuous_const.mul continuous_id)))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable (μ := volume) 0 s)
    simp only [mul_zero, add_zero, sub_div] at h ⊢
    exact h
  · push Not at hd
    subst hd
    simp [intervalIntegral.integral_const, smul_eq_mul]

/-- Exact closed form for `pureBlockReward` against a two-action learner (`eq:block-reward`,
`main.tex:947-952`). -/
theorem pureBlockReward_twoAction_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {η : ℝ} (hη : 0 < η)
    (A B : Matrix ι (Fin 2) ℝ) (h₀ : Fin 2 → ℝ) (z : ι → ℝ) (i : ι) (s : ℝ) :
    pureBlockReward η A B h₀ z i s = blockRewardJ η A B i (twoActionLogOdds B h₀ z) s := by
  rw [pureBlockReward_eq, blockRewardJ]
  have hpt (t : ℝ) :
      (A *ᵥ stateStrategy η B h₀ (z + t • Pi.single i 1)) i =
        A i 1 + (A i 0 - A i 1) *
          Real.sigmoid (η * (twoActionLogOdds B h₀ z + twoActionD B i * t)) := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, twoAction_stateStrategy_zero,
      twoAction_stateStrategy_one]
    have hlog : twoActionLogOdds B h₀ (z + t • Pi.single i 1) =
        twoActionLogOdds B h₀ z + twoActionD B i * t := by
      rw [twoActionLogOdds_eq, twoActionLogOdds_eq, dotProduct_add, dotProduct_smul,
        dotProduct_single, mul_one, smul_eq_mul]
      ring
    rw [hlog]
    ring
  simp_rw [hpt]
  have hcont : Continuous (fun t : ℝ ↦
      Real.sigmoid (η * (twoActionLogOdds B h₀ z + twoActionD B i * t))) :=
    continuous_sigmoid.comp (continuous_const.mul (continuous_const.add
      (continuous_const.mul continuous_id)))
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((hcont.const_mul (A i 0 - A i 1)).intervalIntegrable (μ := volume) 0 s),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm s (A i 1),
    intervalIntegral.integral_const_mul, integral_sigmoid_affine hη]

/-- **Corollary `cor:one-switch` (One-switch structure & explicit value in `2 × 2` games)**
(`eq:2x2-value`, `main.tex:915-964`): for `n = m = 2`, let `χ = δ (u_1 d_0 - u_0 d_1)` (with no
sign assumption on `u`). If `0 ≤ χ`, the order `0 → 1` is optimal; if `χ ≤ 0`, the order `1 → 0`
is optimal; if `χ = 0`, both are optimal. In each preferred order `i → j`, the optimal value is
`max_{τ ∈ [0, T]} (𝒥_i(r₀, τ) + 𝒥_j(r₀ + d_i τ, T - τ))`. -/
theorem twoByTwo_one_switch {η T : ℝ} (hη : 0 < η) (hT : 0 ≤ T)
    {A B : Matrix (Fin 2) (Fin 2) ℝ} {u v : Fin 2 → ℝ}
    (hAB : IsRankOneFactorization A B u v) (h₀ : Fin 2 → ℝ) (i j : Fin 2) (hij : i ≠ j)
    (hpref : 0 ≤ twoActionDelta v * (u j * twoActionD B i - u i * twoActionD B j)) :
    let r₀ := h₀ 0 - h₀ 1
    let val (τ : ℝ) : ℝ :=
      blockRewardJ η A B i r₀ τ + blockRewardJ η A B j (r₀ + twoActionD B i * τ) (T - τ)
    IsGreatest (val '' Icc (0 : ℝ) T) (optContValue η h₀ T A B) ∧
    ∃ τStar ∈ Icc (0 : ℝ) T,
      IsAdmissibleStrategy T (blockScheduleStrategy i [(i, τStar), (j, T - τStar)]) ∧
      contReward η h₀ T A B (blockScheduleStrategy i [(i, τStar), (j, T - τStar)]) =
        optContValue η h₀ T A B := by
  intro r₀ val
  let order : List (Fin 2) := [i, j]
  have hnd : order.Nodup := by simp [order, hij]
  have hmem : ∀ k : Fin 2, k ∈ order := fun k ↦ by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [order]
  have hcurv :
      order.Pairwise fun a b ↦ ∀ z : Fin 2 → ℝ, 0 ≤ strategicCurvature η B h₀ u v z a b := by
    simp only [order, List.pairwise_cons, List.mem_singleton, forall_eq, List.Pairwise.nil,
      List.not_mem_nil, false_implies, implies_true, and_true]
    intro z
    rw [twoAction_strategicCurvature]
    have hsig0 : 0 < Real.sigmoid (η * twoActionLogOdds B h₀ z) := Real.sigmoid_pos _
    have hsig1 : 0 < 1 - Real.sigmoid (η * twoActionLogOdds B h₀ z) :=
      sub_pos.2 (Real.sigmoid_lt_one _)
    have hpos : 0 ≤ η * Real.sigmoid (η * twoActionLogOdds B h₀ z) *
        (1 - Real.sigmoid (η * twoActionLogOdds B h₀ z)) := by positivity
    have hmul : η * twoActionDelta v * Real.sigmoid (η * twoActionLogOdds B h₀ z) *
        (1 - Real.sigmoid (η * twoActionLogOdds B h₀ z)) *
        (u j * twoActionD B i - u i * twoActionD B j) =
        (η * Real.sigmoid (η * twoActionLogOdds B h₀ z) *
          (1 - Real.sigmoid (η * twoActionLogOdds B h₀ z))) *
        (twoActionDelta v * (u j * twoActionD B i - u i * twoActionD B j)) := by ring
    rw [hmul]
    exact mul_nonneg hpos hpref
  have hval_eq : ∀ τ ∈ scaledSimplex T,
      contiguousBlockReward η A B h₀ order τ = val (τ i) := by
    intro τ hτ
    have hsum : τ i + τ j = T := by
      have h := (mem_scaledSimplex_iff.1 hτ).2
      fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_two, add_comm]
    have hτj : τ j = T - τ i := by linarith
    simp only [contiguousBlockReward_eq, contiguousBlockSchedule_eq, order, List.map_cons,
      List.map_nil, blockListReward_cons, blockListReward_nil, add_zero, zero_add]
    rw [pureBlockReward_twoAction_eq hη, pureBlockReward_twoAction_eq hη, hτj]
    have hr0 : twoActionLogOdds B h₀ 0 = r₀ := by simp [twoActionLogOdds_eq, r₀]
    have hr1 : twoActionLogOdds B h₀ (τ i • Pi.single i 1) = r₀ + twoActionD B i * τ i := by
      rw [twoActionLogOdds_eq, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, mul_comm]
    rw [hr0, hr1]
  have hdom : ∀ x : ℝ → Fin 2 → ℝ, IsAdmissibleStrategy T x →
      contReward η h₀ T A B x ≤ val (cumPlay x T i) := by
    intro x hx
    obtain ⟨i₀, blocks, hnn, hdur, hocc, _, htend⟩ := pure_block_approximation hT η A B h₀ hx
    have hle_seq : ∀ k : ℕ,
        contReward η h₀ T A B (blockScheduleStrategy i₀ (blocks k)) ≤
          contiguousBlockReward η A B h₀ order (cumPlay x T) := by
      intro k
      have hrew := contReward_blockScheduleStrategy η A B h₀ i₀ (blocks k) (hnn k)
      rw [hdur k] at hrew
      rw [hrew, contiguousBlockReward_eq, ← hocc k]
      exact blockListReward_le_ordered hη hAB h₀ order hnd hcurv (blocks k) (hnn k)
        (fun b _ ↦ hmem b.1) 0
    have hle := le_of_tendsto htend (Filter.Eventually.of_forall hle_seq)
    rwa [hval_eq (cumPlay x T) (cumPlay_end_mem_scaledSimplex hT hx)] at hle
  have hsched_val : ∀ τ ∈ Icc (0 : ℝ) T,
      contReward η h₀ T A B (blockScheduleStrategy i [(i, τ), (j, T - τ)]) = val τ := by
    intro τ hτ
    have hnn : ∀ b ∈ ([(i, τ), (j, T - τ)] : List (Fin 2 × ℝ)), 0 ≤ b.2 := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl <;> linarith [hτ.1, hτ.2]
    have hdur : blockListDur ([(i, τ), (j, T - τ)] : List (Fin 2 × ℝ)) = T := by
      simp [blockListDur_eq]
    have hrew := contReward_blockScheduleStrategy η A B h₀ i [(i, τ), (j, T - τ)] hnn
    rw [hdur] at hrew
    rw [hrew]
    simp only [blockListReward_cons, blockListReward_nil, add_zero, zero_add]
    rw [pureBlockReward_twoAction_eq hη, pureBlockReward_twoAction_eq hη]
    have hr0 : twoActionLogOdds B h₀ 0 = r₀ := by simp [twoActionLogOdds_eq, r₀]
    have hr1 : twoActionLogOdds B h₀ (τ • Pi.single i 1) = r₀ + twoActionD B i * τ := by
      rw [twoActionLogOdds_eq, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, mul_comm]
    rw [hr0, hr1]
  have hcont_val : Continuous val := by
    let emb : ℝ → Fin 2 → ℝ := fun τ ↦ τ • Pi.single i 1 + (T - τ) • Pi.single j 1
    have hemb_cont : Continuous emb :=
      (continuous_id.smul continuous_const).add
        ((continuous_const.sub continuous_id).smul continuous_const)
    have heq : val = fun τ ↦ contiguousBlockReward η A B h₀ order (emb τ) := by
      funext τ
      have h1 : emb τ i = τ := by simp [emb, Pi.single_eq_of_ne hij]
      have h2 : emb τ j = T - τ := by simp [emb, Pi.single_eq_of_ne hij.symm]
      simp only [contiguousBlockReward_eq, contiguousBlockSchedule_eq, order, List.map_cons,
        List.map_nil, blockListReward_cons, blockListReward_nil, add_zero, zero_add, h1, h2]
      rw [pureBlockReward_twoAction_eq hη, pureBlockReward_twoAction_eq hη]
      have hr0 : twoActionLogOdds B h₀ 0 = r₀ := by simp [twoActionLogOdds_eq, r₀]
      have hr1 : twoActionLogOdds B h₀ (τ • Pi.single i 1) = r₀ + twoActionD B i * τ := by
        rw [twoActionLogOdds_eq, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, mul_comm]
      rw [hr0, hr1]
    rw [heq]
    exact (continuous_contiguousBlockReward η A B h₀ order).comp hemb_cont
  obtain ⟨τStar, hτStar_mem, hτStar_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, le_refl 0, hT⟩ hcont_val.continuousOn
  have hopt_eq : optContValue η h₀ T A B = val τStar := by
    apply le_antisymm
    · refine optContValue_le η h₀ T A B fun x hx ↦ ?_
      have hτ_mem : cumPlay x T i ∈ Icc (0 : ℝ) T := by
        have hq := cumPlay_end_mem_scaledSimplex hT hx
        exact ⟨(mem_scaledSimplex_iff.1 hq).1 i,
          (Finset.single_le_sum (fun k _ ↦ (mem_scaledSimplex_iff.1 hq).1 k)
            (Finset.mem_univ i)).trans_eq (mem_scaledSimplex_iff.1 hq).2⟩
      exact (hdom x hx).trans (hτStar_max hτ_mem)
    · rw [← hsched_val τStar hτStar_mem]
      exact contReward_le_optContValue hT η h₀ A B
        (isAdmissibleStrategy_blockScheduleStrategy T i _)
  refine ⟨⟨⟨τStar, hτStar_mem, hopt_eq.symm⟩, ?_⟩, τStar, hτStar_mem,
    isAdmissibleStrategy_blockScheduleStrategy T i _,
    (hsched_val τStar hτStar_mem).trans hopt_eq.symm⟩
  rintro _ ⟨τ, hτ, rfl⟩
  rw [hopt_eq]
  exact hτStar_max hτ

end TwoByTwoExplicit

section ConcaveSubclass

/-- Cumulative log-odds knots `r_k(τ) = r₀ + ∑_{ℓ < k} d_ℓ τ_ℓ` (`app:concave`, `main.tex:1093`). -/
def concaveLogOddsSeq {n : ℕ} (B : Matrix (Fin n) (Fin 2) ℝ) (h₀ : Fin 2 → ℝ)
    (τ : Fin n → ℝ) (k : ℕ) : ℝ :=
  (h₀ 0 - h₀ 1) + ∑ l : Fin n, if l.1 < k then twoActionD B l * τ l else 0

/-- **Appendix A.6 (`eq:concave-objective`, `main.tex:1095-1103`)**:
under `A + B = u vᵀ` and `d_i ≠ 0`, the contiguous block reward in canonical order `0, 1, ..., n-1`
rewrites exactly as
`L_η(r_0) - L_η(r_n) + ∑_i A_{i1} τ_i + δ ∑_i (u_i / d_i) (L_η(r_{i+1}) - L_η(r_i))`. -/
theorem concave_subclass_objective_eq {n : ℕ} {η : ℝ} (hη : 0 < η)
    {A B : Matrix (Fin n) (Fin 2) ℝ} {u : Fin n → ℝ} {v : Fin 2 → ℝ}
    (hAB : IsRankOneFactorization A B u v) (h₀ : Fin 2 → ℝ)
    (hd : ∀ i : Fin n, twoActionD B i ≠ 0) (τ : Fin n → ℝ) :
    contiguousBlockReward η A B h₀ (List.finRange n) τ =
      softplusL η (concaveLogOddsSeq B h₀ τ 0) - softplusL η (concaveLogOddsSeq B h₀ τ n) +
        (∑ i : Fin n, A i 1 * τ i) +
        twoActionDelta v * ∑ i : Fin n, (u i / twoActionD B i) *
          (softplusL η (concaveLogOddsSeq B h₀ τ (i.1 + 1)) -
            softplusL η (concaveLogOddsSeq B h₀ τ i.1)) := by
  have hstep_sum : ∀ m ≤ n,
      blockListReward η A B h₀
          ((List.finRange n).take m |>.map fun i ↦ (i, τ i)) 0 =
        ∑ i : Fin n, if i.1 < m then
          blockRewardJ η A B i (concaveLogOddsSeq B h₀ τ i.1) (τ i) else 0 := by
    intro m hm
    induction m with
    | zero => simp [blockListReward_nil]
    | succ m ih =>
      have hm_lt : m < n := hm
      set idx : Fin n := ⟨m, hm_lt⟩
      have htake : (List.finRange n).take (m + 1) = (List.finRange n).take m ++ [idx] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hm_lt])]
        simp [idx]
      rw [htake, List.map_append, List.map_singleton, blockListReward_append,
        ih (Nat.le_of_succ_le hm)]
      simp only [blockListReward_cons, blockListReward_nil, add_zero, zero_add]
      rw [pureBlockReward_twoAction_eq hη]
      have hocc_take : ∀ r ≤ n, ∀ j : Fin n,
          blockListOcc ((List.finRange n).take r |>.map fun i ↦ (i, τ i)) j =
            if j.1 < r then τ j else 0 := by
        intro r hr j
        induction r with
        | zero => simp [blockListOcc_nil]
        | succ r ihr =>
          have hr_lt : r < n := hr
          have htr : (List.finRange n).take (r + 1) = (List.finRange n).take r ++ [⟨r, hr_lt⟩] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hr_lt])]
            simp
          rw [htr, List.map_append, List.map_singleton, blockListOcc_append, Pi.add_apply,
            ihr (Nat.le_of_succ_le hr), blockListOcc_cons, blockListOcc_nil, add_zero,
            Pi.smul_apply, smul_eq_mul]
          by_cases hjr : j.1 < r
          · have hne : j ≠ ⟨r, hr_lt⟩ := fun h ↦ by simp [h] at hjr
            have hlt1 : j.1 < r + 1 := Nat.lt_succ_of_lt hjr
            simp [hjr, hlt1, Pi.single_eq_of_ne hne]
          · by_cases hjeq : j = ⟨r, hr_lt⟩
            · subst hjeq; simp
            · have hnot : ¬ j.1 < r + 1 := by
                intro h; apply hjeq; apply Fin.ext; dsimp; omega
              simp [hjr, hnot, Pi.single_eq_of_ne hjeq]
      have hlog_eq : twoActionLogOdds B h₀
            (blockListOcc ((List.finRange n).take m |>.map fun i ↦ (i, τ i))) =
          concaveLogOddsSeq B h₀ τ m := by
        rw [twoActionLogOdds_eq, concaveLogOddsSeq]
        congr 1
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hocc_take m (Nat.le_of_succ_le hm) j]
        split_ifs <;> ring
      rw [hlog_eq]
      have hsum_step :
          (∑ i : Fin n, if i.1 < m then
              blockRewardJ η A B i (concaveLogOddsSeq B h₀ τ i.1) (τ i) else 0) +
            blockRewardJ η A B idx (concaveLogOddsSeq B h₀ τ idx.1) (τ idx) =
          ∑ i : Fin n, if i.1 < m + 1 then
              blockRewardJ η A B i (concaveLogOddsSeq B h₀ τ i.1) (τ i) else 0 := by
        have hsing : blockRewardJ η A B idx (concaveLogOddsSeq B h₀ τ idx.1) (τ idx) =
            ∑ i : Fin n, if i = idx then
              blockRewardJ η A B i (concaveLogOddsSeq B h₀ τ i.1) (τ i) else 0 := by
          simp
        rw [hsing, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases him : i.1 < m
        · have hne : i ≠ idx := fun h ↦ by simp [h, idx] at him
          have h1 : i.1 < m + 1 := Nat.lt_succ_of_lt him
          simp [him, hne, h1]
        · by_cases hieq : i = idx
          · subst hieq; simp [idx]
          · have hnot : ¬ i.1 < m + 1 := by
              intro h; apply hieq; apply Fin.ext; dsimp [idx]; omega
            simp [him, hieq, hnot]
      exact hsum_step
  have hfull := hstep_sum n (le_refl n)
  rw [List.take_of_length_le (by simp)] at hfull
  rw [contiguousBlockReward_eq, contiguousBlockSchedule_eq, hfull]
  simp only [Fin.is_lt, ↓reduceIte]
  have hA_diff (i : Fin n) : A i 0 - A i 1 = u i * twoActionDelta v - twoActionD B i := by
    have h0 := congrFun (congrFun (isRankOneFactorization_iff.1 hAB) i) 0
    have h1 := congrFun (congrFun (isRankOneFactorization_iff.1 hAB) i) 1
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply] at h0 h1
    rw [twoActionDelta_eq, twoActionD_apply]
    linarith
  have hr_step (i : Fin n) :
      concaveLogOddsSeq B h₀ τ i.1 + twoActionD B i * τ i =
        concaveLogOddsSeq B h₀ τ (i.1 + 1) := by
    simp only [concaveLogOddsSeq, add_assoc]
    congr 1
    have hsing : twoActionD B i * τ i =
        ∑ l : Fin n, if l = i then twoActionD B l * τ l else 0 := by simp
    rw [hsing, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : l.1 < i.1
    · have hne : l ≠ i := fun h ↦ by simp [h] at hl
      simp [hl, hne, Nat.lt_succ_of_lt hl]
    · by_cases hle : l = i
      · subst hle; simp
      · have hnot : ¬ l.1 < i.1 + 1 := by
          intro h; apply hle; apply Fin.ext; omega
        simp [hl, hle, hnot]
  have hterm (i : Fin n) :
      blockRewardJ η A B i (concaveLogOddsSeq B h₀ τ i.1) (τ i) =
        A i 1 * τ i +
        twoActionDelta v * ((u i / twoActionD B i) *
          (softplusL η (concaveLogOddsSeq B h₀ τ (i.1 + 1)) -
            softplusL η (concaveLogOddsSeq B h₀ τ i.1))) -
        (softplusL η (concaveLogOddsSeq B h₀ τ (i.1 + 1)) -
          softplusL η (concaveLogOddsSeq B h₀ τ i.1)) := by
    simp only [blockRewardJ, blockPsi, hd i, ne_eq, not_false_eq_true, ↓reduceIte, hr_step i,
      hA_diff i]
    have hdi := hd i
    field_simp [hdi]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have htele :
      (∑ i : Fin n, (softplusL η (concaveLogOddsSeq B h₀ τ (i.1 + 1)) -
          softplusL η (concaveLogOddsSeq B h₀ τ i.1))) =
        softplusL η (concaveLogOddsSeq B h₀ τ n) - softplusL η (concaveLogOddsSeq B h₀ τ 0) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦
      softplusL η (concaveLogOddsSeq B h₀ τ (k + 1)) -
        softplusL η (concaveLogOddsSeq B h₀ τ k)) n]
    exact Finset.sum_range_sub (fun k ↦ softplusL η (concaveLogOddsSeq B h₀ τ k)) n
  rw [htele]
  ring

/-- **Proposition (Appendix A.6 concave subclass)** (`main.tex:1110-1112`):
if `m = 2`, `δ > 0`, `u_i > 0`, `d_i > 0`, and `ρ_0 ≥ ρ_1 ≥ ... ≥ ρ_{n-1} ≥ δ`
(where `ρ_i = d_i / u_i`), then the ordered block objective `J(τ)` is concave on `T Δ_n`. -/
theorem concave_subclass_concaveOn {n : ℕ} {η T : ℝ} (hη : 0 < η)
    {A B : Matrix (Fin n) (Fin 2) ℝ} {u : Fin n → ℝ} {v : Fin 2 → ℝ}
    (hAB : IsRankOneFactorization A B u v) (h₀ : Fin 2 → ℝ)
    (hδ : 0 < twoActionDelta v) (hu : ∀ i : Fin n, 0 < u i) (hd : ∀ i : Fin n, 0 < twoActionD B i)
    (hanti : Antitone fun i : Fin n ↦ twoActionD B i / u i)
    (hlast : ∀ i : Fin n, twoActionDelta v ≤ twoActionD B i / u i) :
    ConcaveOn ℝ (scaledSimplex T) (contiguousBlockReward η A B h₀ (List.finRange n)) := by
  have hd_ne : ∀ i : Fin n, twoActionD B i ≠ 0 := fun i ↦ (hd i).ne'
  have hconv_L (k : ℕ) :
      ConvexOn ℝ (Set.univ : Set (Fin n → ℝ))
        (fun τ ↦ softplusL η (concaveLogOddsSeq B h₀ τ k)) := by
    refine ⟨convex_univ, fun τ₁ _ τ₂ _ a b ha hb hab ↦ ?_⟩
    have haff : concaveLogOddsSeq B h₀ (a • τ₁ + b • τ₂) k =
        a * concaveLogOddsSeq B h₀ τ₁ k + b * concaveLogOddsSeq B h₀ τ₂ k := by
      simp only [concaveLogOddsSeq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h0 : h₀ 0 - h₀ 1 = a * (h₀ 0 - h₀ 1) + b * (h₀ 0 - h₀ 1) := by
        rw [← add_mul, hab, one_mul]
      have hs :
          ∑ l : Fin n, (if l.1 < k then twoActionD B l * (a * τ₁ l + b * τ₂ l) else 0) =
          ∑ l : Fin n, (a * (if l.1 < k then twoActionD B l * τ₁ l else 0) +
            b * (if l.1 < k then twoActionD B l * τ₂ l else 0)) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        split_ifs <;> ring
      rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith
    dsimp only
    rw [haff]
    exact (convexOn_softplusL hη).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  refine ⟨convex_scaledSimplex T, fun τ₁ _ τ₂ _ a b ha hb hab ↦ ?_⟩
  cases n with
  | zero =>
    simp [contiguousBlockReward_eq, contiguousBlockSchedule_eq, blockListReward_nil]
  | succ m =>
    set c : Fin (m + 1) → ℝ := fun i ↦ twoActionDelta v * (u i / twoActionD B i)
    have hsum_parts (τ : Fin (m + 1) → ℝ) :
        contiguousBlockReward η A B h₀ (List.finRange (m + 1)) τ =
          (1 - c 0) * softplusL η (concaveLogOddsSeq B h₀ τ 0) +
          (∑ i : Fin (m + 1), A i 1 * τ i) +
          (∑ j : Fin m, (c j.castSucc - c j.succ) *
            softplusL η (concaveLogOddsSeq B h₀ τ (j.1 + 1))) +
          (c (Fin.last m) - 1) * softplusL η (concaveLogOddsSeq B h₀ τ (m + 1)) := by
      rw [concave_subclass_objective_eq hη hAB h₀ hd_ne τ]
      have hsbp : ∀ (k : ℕ) (hk : k ≤ m) (f : ℕ → ℝ) (w : Fin (m + 1) → ℝ),
          (∑ i : Fin (m + 1), if i.1 ≤ k then w i * (f (i.1 + 1) - f i.1) else 0) =
            -w 0 * f 0 +
            (∑ j : Fin m, if j.1 < k then (w j.castSucc - w j.succ) * f (j.1 + 1) else 0) +
            w ⟨k, Nat.lt_succ_of_le hk⟩ * f (k + 1) := by
        intro k hk f w
        induction k with
        | zero =>
          have h1 : (∑ i : Fin (m + 1), if i.1 ≤ 0 then w i * (f (i.1 + 1) - f i.1) else 0) =
              w 0 * (f 1 - f 0) := by
            rw [Finset.sum_eq_single (0 : Fin (m + 1))]
            · simp
            · intro i _ hi
              have : ¬ i.1 ≤ 0 := by intro h; apply hi; exact Fin.ext (Nat.eq_zero_of_le_zero h)
              simp [this]
            · simp
          rw [h1]
          simp
          ring
        | succ k ih =>
          have hk' : k ≤ m := Nat.le_of_succ_le hk
          have hih := ih hk'
          have hstep1 :
              (∑ i : Fin (m + 1), if i.1 ≤ k + 1 then w i * (f (i.1 + 1) - f i.1) else 0) =
                (∑ i : Fin (m + 1), if i.1 ≤ k then w i * (f (i.1 + 1) - f i.1) else 0) +
                  w ⟨k + 1, Nat.lt_succ_of_le hk⟩ * (f (k + 2) - f (k + 1)) := by
            have hsing : w ⟨k + 1, Nat.lt_succ_of_le hk⟩ * (f (k + 2) - f (k + 1)) =
                ∑ i : Fin (m + 1), if i = ⟨k + 1, Nat.lt_succ_of_le hk⟩ then
                  w i * (f (i.1 + 1) - f i.1) else 0 := by simp
            rw [hsing, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            by_cases hi : i.1 ≤ k
            · have hne : i ≠ ⟨k + 1, Nat.lt_succ_of_le hk⟩ := fun h ↦ by simp [h] at hi
              simp [hi, hne, Nat.le_succ_of_le hi]
            · by_cases heq : i = ⟨k + 1, Nat.lt_succ_of_le hk⟩
              · subst heq; simp [hi]
              · have hnot : ¬ i.1 ≤ k + 1 := by
                  intro h; apply heq; apply Fin.ext; dsimp; omega
                simp [hi, heq, hnot]
          have hstep2 :
              (∑ j : Fin m, if j.1 < k + 1 then (w j.castSucc - w j.succ) * f (j.1 + 1) else 0) =
                (∑ j : Fin m, if j.1 < k then (w j.castSucc - w j.succ) * f (j.1 + 1) else 0) +
                  (w ⟨k, Nat.lt_succ_of_le hk'⟩ - w ⟨k + 1, Nat.lt_succ_of_le hk⟩) * f (k + 1) := by
            have hkm : k < m := hk
            have hsing : (w ⟨k, Nat.lt_succ_of_le hk'⟩ - w ⟨k + 1, Nat.lt_succ_of_le hk⟩) *
                f (k + 1) =
                ∑ j : Fin m, if j = ⟨k, hkm⟩ then
                  (w j.castSucc - w j.succ) * f (j.1 + 1) else 0 := by
              simp [Fin.castSucc, Fin.succ]
            rw [hsing, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : j.1 < k
            · have hne : j ≠ ⟨k, hkm⟩ := fun h ↦ by simp [h] at hj
              simp [hj, hne, Nat.lt_succ_of_lt hj]
            · by_cases heq : j = ⟨k, hkm⟩
              · subst heq; simp
              · have hnot : ¬ j.1 < k + 1 := by
                  intro h; apply heq; apply Fin.ext; dsimp; omega
                simp [hj, heq, hnot]
          rw [hstep1, hih, hstep2]
          ring
      have hfull := hsbp m (le_refl m) (fun k ↦ softplusL η (concaveLogOddsSeq B h₀ τ k)) c
      have hcond1 : ∀ i : Fin (m + 1), i.1 ≤ m := fun i ↦ Nat.le_of_lt_succ i.2
      simp only [hcond1, Fin.is_lt, ↓reduceIte] at hfull
      have hmul_sum : twoActionDelta v * ∑ i : Fin (m + 1), (u i / twoActionD B i) *
            (softplusL η (concaveLogOddsSeq B h₀ τ (i.1 + 1)) -
              softplusL η (concaveLogOddsSeq B h₀ τ i.1)) =
          ∑ i : Fin (m + 1), c i *
            (softplusL η (concaveLogOddsSeq B h₀ τ (i.1 + 1)) -
              softplusL η (concaveLogOddsSeq B h₀ τ i.1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by simp only [c]; ring
      rw [hmul_sum, hfull]
      have hlast_eq : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := rfl
      rw [hlast_eq]
      ring
    have hc_le : ∀ j : Fin m, c j.castSucc - c j.succ ≤ 0 := fun j ↦ by
      have hρ : twoActionD B j.succ / u j.succ ≤ twoActionD B j.castSucc / u j.castSucc :=
        hanti (Fin.castSucc_le_succ j)
      have hinv : u j.castSucc / twoActionD B j.castSucc ≤ u j.succ / twoActionD B j.succ := by
        rw [div_le_div_iff₀ (hd j.castSucc) (hd j.succ)]
        rw [div_le_div_iff₀ (hu j.succ) (hu j.castSucc)] at hρ
        linarith
      simp only [c]
      nlinarith
    have hclast_le : c (Fin.last m) - 1 ≤ 0 := by
      have hρ := hlast (Fin.last m)
      have h1 : twoActionDelta v * u (Fin.last m) ≤ twoActionD B (Fin.last m) := by
        rw [le_div_iff₀ (hu (Fin.last m))] at hρ
        exact hρ
      simp only [c]
      rw [sub_nonpos, mul_div_assoc', div_le_one (hd (Fin.last m))]
      exact h1
    rw [hsum_parts (a • τ₁ + b • τ₂), hsum_parts τ₁, hsum_parts τ₂]
    have hr0_const (τ : Fin (m + 1) → ℝ) : concaveLogOddsSeq B h₀ τ 0 = h₀ 0 - h₀ 1 := by
      simp [concaveLogOddsSeq]
    have hlin_A : ∑ i : Fin (m + 1), A i 1 * (a • τ₁ + b • τ₂) i =
        a * (∑ i : Fin (m + 1), A i 1 * τ₁ i) + b * (∑ i : Fin (m + 1), A i 1 * τ₂ i) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hterm_j :
        a * (∑ j : Fin m, (c j.castSucc - c j.succ) *
              softplusL η (concaveLogOddsSeq B h₀ τ₁ (j.1 + 1))) +
          b * (∑ j : Fin m, (c j.castSucc - c j.succ) *
              softplusL η (concaveLogOddsSeq B h₀ τ₂ (j.1 + 1))) ≤
        ∑ j : Fin m, (c j.castSucc - c j.succ) *
          softplusL η (concaveLogOddsSeq B h₀ (a • τ₁ + b • τ₂) (j.1 + 1)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hcv := (hconv_L (j.1 + 1)).2 (Set.mem_univ τ₁) (Set.mem_univ τ₂) ha hb hab
      simp only [smul_eq_mul] at hcv
      nlinarith [hc_le j]
    have hterm_last :
        a * ((c (Fin.last m) - 1) * softplusL η (concaveLogOddsSeq B h₀ τ₁ (m + 1))) +
          b * ((c (Fin.last m) - 1) * softplusL η (concaveLogOddsSeq B h₀ τ₂ (m + 1))) ≤
        (c (Fin.last m) - 1) * softplusL η (concaveLogOddsSeq B h₀ (a • τ₁ + b • τ₂) (m + 1)) := by
      have hcv := (hconv_L (m + 1)).2 (Set.mem_univ τ₁) (Set.mem_univ τ₂) ha hb hab
      simp only [smul_eq_mul] at hcv
      nlinarith [hclast_le]
    have hconst_0 :
        a * ((1 - c 0) * softplusL η (h₀ 0 - h₀ 1)) +
          b * ((1 - c 0) * softplusL η (h₀ 0 - h₀ 1)) =
        (1 - c 0) * softplusL η (h₀ 0 - h₀ 1) := by
      rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul, hr0_const, hlin_A]
    linarith

end ConcaveSubclass

end Papers.arxiv_2608_18067
