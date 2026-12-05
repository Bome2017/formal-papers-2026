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

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Papers.arxiv_2608_18067.Curvature

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Action Learner Identities, Block Schedules, and Pure Block Approximation

Formalizes the first half of Appendix A.3 (`app:two-actions`, `main.tex:842-895`) of
William Overman, *"Planning Against Learning in Rank-1 Games"* (`arXiv:2608.18067`):

- Two-action learner identities `d_i = B_{i0} - B_{i1}`, `δ = v_0 - v_1`, `r(z)`,
  `y_0(z) = σ(η r(z))`, `g(z) = v_1 + δ σ(η r(z))`, and state-independent curvature sign
  `Ω_{ij}(z) = η δ σ(η r)(1 - σ(η r))(u_j d_i - u_i d_j)` (`eq:two-defs`, `eq:two-curvature`).
- Finite pure piecewise-constant block schedules `blockScheduleStrategy`, `blockListReward`,
  and contiguous block schedules `contiguousBlockSchedule` / `contiguousBlockReward`.
- Master adjacent-swap sorting inequality `blockListReward_le_ordered`.
- **Lemma `lem:block-approx`** (`main.tex:874-895`): pure block approximation preserving exact
  occupation times with `O(1 / (k + 1))` uniform `ℓ₁` path and reward convergence, plus
  continuity and attainment of `J_π(τ)` on `T Δ_ι`.
-/

public section

open Finset Matrix MeasureTheory Set
open Cslib.GameTheory Cslib.GameTheory.PredictionMarket

namespace Papers.arxiv_2608_18067

section TwoActionIdentities

variable {ι : Type*}

/-- Payoff difference vector `d_i = B_{i0} - B_{i1}` for a two-action learner (`eq:two-defs`,
`main.tex:847`). -/
def twoActionD (B : Matrix ι (Fin 2) ℝ) (i : ι) : ℝ :=
  B i 0 - B i 1

/-- Rank-one column difference `δ = v_0 - v_1` (`eq:two-defs`, `main.tex:849`). -/
def twoActionDelta (v : Fin 2 → ℝ) : ℝ :=
  v 0 - v 1

/-- Learner log-odds affine state `r(z) = h⁰_0 - h⁰_1 + dᵀ z` (`eq:two-defs`, `main.tex:851`). -/
def twoActionLogOdds [Fintype ι] (B : Matrix ι (Fin 2) ℝ) (h₀ : Fin 2 → ℝ) (z : ι → ℝ) : ℝ :=
  h₀ 0 - h₀ 1 + twoActionD B ⬝ᵥ z

/-- Equation lemma for `twoActionD`. -/
theorem twoActionD_apply (B : Matrix ι (Fin 2) ℝ) (i : ι) :
    twoActionD B i = B i 0 - B i 1 := by
  rw [twoActionD]

/-- Equation lemma for `twoActionDelta`. -/
theorem twoActionDelta_eq (v : Fin 2 → ℝ) : twoActionDelta v = v 0 - v 1 := by
  rw [twoActionDelta]

/-- Equation lemma for `twoActionLogOdds`. -/
theorem twoActionLogOdds_eq [Fintype ι] (B : Matrix ι (Fin 2) ℝ) (h₀ : Fin 2 → ℝ) (z : ι → ℝ) :
    twoActionLogOdds B h₀ z = h₀ 0 - h₀ 1 + twoActionD B ⬝ᵥ z := by
  rw [twoActionLogOdds]

/-- Log-odds formula for the learner's first-action probability `y_0(z) = σ(η r(z))`
(`main.tex:856`). -/
theorem twoAction_stateStrategy_zero [Fintype ι] (η : ℝ) (B : Matrix ι (Fin 2) ℝ)
    (h₀ : Fin 2 → ℝ) (z : ι → ℝ) :
    stateStrategy η B h₀ z 0 = Real.sigmoid (η * twoActionLogOdds B h₀ z) := by
  rw [stateStrategy_eq, softmax_eq, Fin.sum_univ_two, Real.sigmoid_def]
  have hdiff : η * (h₀ + Bᵀ *ᵥ z) 0 - η * (h₀ + Bᵀ *ᵥ z) 1 = η * twoActionLogOdds B h₀ z := by
    simp only [twoActionLogOdds_eq, twoActionD_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, sub_mul, Finset.sum_sub_distrib]
    ring
  have hexp0 : 0 < Real.exp (η * (h₀ + Bᵀ *ᵥ z) 0) := Real.exp_pos _
  have hexp1 : 0 < Real.exp (η * (h₀ + Bᵀ *ᵥ z) 1) := Real.exp_pos _
  have hdiv : Real.exp (-(η * twoActionLogOdds B h₀ z)) =
      Real.exp (η * (h₀ + Bᵀ *ᵥ z) 1) / Real.exp (η * (h₀ + Bᵀ *ᵥ z) 0) := by
    rw [← hdiff, neg_sub, Real.exp_sub]
  rw [hdiv]
  have hden : Real.exp (η * (h₀ + Bᵀ *ᵥ z) 0) + Real.exp (η * (h₀ + Bᵀ *ᵥ z) 1) ≠ 0 := by
    positivity
  field_simp [hexp0.ne', hden]

/-- Complement formula `y_1(z) = 1 - σ(η r(z))` (`main.tex:858`). -/
theorem twoAction_stateStrategy_one [Fintype ι] (η : ℝ) (B : Matrix ι (Fin 2) ℝ)
    (h₀ : Fin 2 → ℝ) (z : ι → ℝ) :
    stateStrategy η B h₀ z 1 = 1 - Real.sigmoid (η * twoActionLogOdds B h₀ z) := by
  have hsum : stateStrategy η B h₀ z 0 + stateStrategy η B h₀ z 1 = 1 := by
    rw [← Fin.sum_univ_two, stateStrategy_eq, sum_softmax]
  rw [twoAction_stateStrategy_zero] at hsum
  linarith

/-- Scalar observable formula `g(z) = v_1 + δ σ(η r(z))` (`main.tex:862`). -/
theorem twoAction_rankOneField [Fintype ι] (η : ℝ) (B : Matrix ι (Fin 2) ℝ) (h₀ : Fin 2 → ℝ)
    (v : Fin 2 → ℝ) (z : ι → ℝ) :
    rankOneField η B h₀ v z =
      v 1 + twoActionDelta v * Real.sigmoid (η * twoActionLogOdds B h₀ z) := by
  rw [rankOneField_eq, dotProduct, Fin.sum_univ_two, twoAction_stateStrategy_zero,
    twoAction_stateStrategy_one, twoActionDelta_eq]
  ring

/-- Gradient formula for a two-action learner: `∂_i g(z) = η δ σ(η r)(1 - σ(η r)) d_i`. -/
theorem twoAction_gradRankOneField [Fintype ι] (η : ℝ) (B : Matrix ι (Fin 2) ℝ) (h₀ : Fin 2 → ℝ)
    (v : Fin 2 → ℝ) (z : ι → ℝ) (i : ι) :
    gradRankOneField η B h₀ v z i =
      η * twoActionDelta v * Real.sigmoid (η * twoActionLogOdds B h₀ z) *
        (1 - Real.sigmoid (η * twoActionLogOdds B h₀ z)) * twoActionD B i := by
  rw [gradRankOneField_apply, Fin.sum_univ_two]
  have hdot : stateStrategy η B h₀ z ⬝ᵥ v =
      v 1 + twoActionDelta v * Real.sigmoid (η * twoActionLogOdds B h₀ z) := by
    rw [dotProduct_comm, ← rankOneField_eq, twoAction_rankOneField]
  rw [hdot, twoAction_stateStrategy_zero, twoAction_stateStrategy_one, twoActionD_apply,
    twoActionDelta_eq]
  ring

/-- **Two-action strategic curvature (`eq:two-curvature`, `main.tex:866-871`)**:
`Ω_{ij}(z) = η δ σ(η r(z)) (1 - σ(η r(z))) (u_j d_i - u_i d_j)`, whose sign is independent of
`z`. -/
theorem twoAction_strategicCurvature [Fintype ι] (η : ℝ) (B : Matrix ι (Fin 2) ℝ) (h₀ : Fin 2 → ℝ)
    (u : ι → ℝ) (v : Fin 2 → ℝ) (z : ι → ℝ) (i j : ι) :
    strategicCurvature η B h₀ u v z i j =
      η * twoActionDelta v * Real.sigmoid (η * twoActionLogOdds B h₀ z) *
        (1 - Real.sigmoid (η * twoActionLogOdds B h₀ z)) *
        (u j * twoActionD B i - u i * twoActionD B j) := by
  rw [strategicCurvature_apply, twoAction_gradRankOneField, twoAction_gradRankOneField]
  ring

end TwoActionIdentities

section BlockSchedules

variable {ι κ : Type*}

/-- Total duration of a finite list of pure `(action, duration)` blocks. -/
def blockListDur (blocks : List (ι × ℝ)) : ℝ :=
  (blocks.map Prod.snd).sum

/-- Total occupation-time vector of a finite block list. -/
def blockListOcc [DecidableEq ι] : List (ι × ℝ) → (ι → ℝ)
  | [] => 0
  | (i, d) :: rest => d • Pi.single i 1 + blockListOcc rest

/-- Piecewise-constant pure strategy induced by a finite list of `(action, duration)` blocks
(playing fallback `i₀` after the final block). -/
noncomputable def blockScheduleStrategy [DecidableEq ι] (i₀ : ι) : List (ι × ℝ) → ℝ → ι → ℝ
  | [], _ => Pi.single i₀ 1
  | (i, d) :: rest, t => if t < d then Pi.single i 1 else blockScheduleStrategy i₀ rest (t - d)

/-- Exact cumulative reward of a finite block list starting from cumulative state `z`. -/
noncomputable def blockListReward [Fintype ι] [Fintype κ] [DecidableEq ι] (η : ℝ)
    (A B : Matrix ι κ ℝ) (h₀ : κ → ℝ) : List (ι × ℝ) → (ι → ℝ) → ℝ
  | [], _ => 0
  | (i, d) :: rest, z =>
      pureBlockReward η A B h₀ z i d + blockListReward η A B h₀ rest (z + d • Pi.single i 1)

/-- Contiguous block schedule following a fixed action ordering `order` with block lengths `τ`. -/
def contiguousBlockSchedule (order : List ι) (τ : ι → ℝ) : List (ι × ℝ) :=
  order.map fun i ↦ (i, τ i)

/-- Reward `J_π(τ)` of the contiguous block schedule in order `order` with block lengths `τ`
(`lem:block-approx`, `main.tex:886`). -/
noncomputable def contiguousBlockReward [Fintype ι] [Fintype κ] [DecidableEq ι] (η : ℝ)
    (A B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (order : List ι) (τ : ι → ℝ) : ℝ :=
  blockListReward η A B h₀ (contiguousBlockSchedule order τ) 0

/-- Equation lemma for `blockListDur`. -/
theorem blockListDur_eq (blocks : List (ι × ℝ)) :
    blockListDur blocks = (blocks.map Prod.snd).sum := by
  rw [blockListDur]

theorem blockListDur_nil : blockListDur ([] : List (ι × ℝ)) = 0 := by
  rw [blockListDur]; rfl

theorem blockListDur_cons (i : ι) (d : ℝ) (rest : List (ι × ℝ)) :
    blockListDur ((i, d) :: rest) = d + blockListDur rest := by
  rw [blockListDur, blockListDur]; rfl

theorem blockListDur_append (l₁ l₂ : List (ι × ℝ)) :
    blockListDur (l₁ ++ l₂) = blockListDur l₁ + blockListDur l₂ := by
  simp [blockListDur, List.map_append, List.sum_append]

theorem blockListDur_nonneg {blocks : List (ι × ℝ)} (h : ∀ b ∈ blocks, 0 ≤ b.2) :
    0 ≤ blockListDur blocks := by
  induction blocks with
  | nil => simp [blockListDur]
  | cons b rest ih =>
    rw [blockListDur_cons]
    exact add_nonneg (h b (List.mem_cons_self ..)) (ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx))

theorem blockListOcc_nil [DecidableEq ι] : blockListOcc ([] : List (ι × ℝ)) = 0 := by
  rw [blockListOcc]

theorem blockListOcc_cons [DecidableEq ι] (i : ι) (d : ℝ) (rest : List (ι × ℝ)) :
    blockListOcc ((i, d) :: rest) = d • Pi.single i 1 + blockListOcc rest := by
  rw [blockListOcc]

theorem blockListOcc_append [DecidableEq ι] (l₁ l₂ : List (ι × ℝ)) :
    blockListOcc (l₁ ++ l₂) = blockListOcc l₁ + blockListOcc l₂ := by
  induction l₁ with
  | nil => simp [blockListOcc]
  | cons b rest ih =>
    rcases b with ⟨i, d⟩
    simp only [List.cons_append, blockListOcc, ih, add_assoc]

theorem blockListReward_nil [Fintype ι] [Fintype κ] [DecidableEq ι] (η : ℝ) (A B : Matrix ι κ ℝ)
    (h₀ : κ → ℝ) (z : ι → ℝ) :
    blockListReward η A B h₀ [] z = 0 := by
  rw [blockListReward]

theorem blockListReward_cons [Fintype ι] [Fintype κ] [DecidableEq ι] (η : ℝ) (A B : Matrix ι κ ℝ)
    (h₀ : κ → ℝ) (i : ι) (d : ℝ) (rest : List (ι × ℝ)) (z : ι → ℝ) :
    blockListReward η A B h₀ ((i, d) :: rest) z =
      pureBlockReward η A B h₀ z i d + blockListReward η A B h₀ rest (z + d • Pi.single i 1) := by
  rw [blockListReward]

theorem blockListReward_append [Fintype ι] [Fintype κ] [DecidableEq ι] (η : ℝ) (A B : Matrix ι κ ℝ)
    (h₀ : κ → ℝ) (l₁ l₂ : List (ι × ℝ)) (z : ι → ℝ) :
    blockListReward η A B h₀ (l₁ ++ l₂) z =
      blockListReward η A B h₀ l₁ z + blockListReward η A B h₀ l₂ (z + blockListOcc l₁) := by
  induction l₁ generalizing z with
  | nil => simp [blockListReward, blockListOcc]
  | cons b rest ih =>
    rcases b with ⟨i, d⟩
    simp only [List.cons_append, blockListReward, blockListOcc, ih, add_assoc]

/-- Equation lemma for `contiguousBlockSchedule`. -/
theorem contiguousBlockSchedule_eq (order : List ι) (τ : ι → ℝ) :
    contiguousBlockSchedule order τ = order.map fun i ↦ (i, τ i) := by
  rw [contiguousBlockSchedule]

/-- Equation lemma for `contiguousBlockReward`. -/
theorem contiguousBlockReward_eq [Fintype ι] [Fintype κ] [DecidableEq ι] (η : ℝ)
    (A B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (order : List ι) (τ : ι → ℝ) :
    contiguousBlockReward η A B h₀ order τ =
      blockListReward η A B h₀ (contiguousBlockSchedule order τ) 0 := by
  rw [contiguousBlockReward]

/-- Every block schedule produces a pure (vertex-valued) strategy at every time `t`. -/
theorem blockScheduleStrategy_pure [DecidableEq ι] (i₀ : ι) (blocks : List (ι × ℝ)) (t : ℝ) :
    ∃ i : ι, blockScheduleStrategy i₀ blocks t = Pi.single i 1 := by
  induction blocks generalizing t with
  | nil => exact ⟨i₀, rfl⟩
  | cons b rest ih =>
    rcases b with ⟨i, d⟩
    unfold blockScheduleStrategy
    split_ifs
    · exact ⟨i, rfl⟩
    · exact ih (t - d)

/-- Every block schedule defines an admissible measurable strategy on `[0, T]`. -/
theorem isAdmissibleStrategy_blockScheduleStrategy [Fintype ι] [DecidableEq ι] (T : ℝ) (i₀ : ι)
    (blocks : List (ι × ℝ)) :
    IsAdmissibleStrategy T (blockScheduleStrategy i₀ blocks) := by
  refine isAdmissibleStrategy_iff.2 ⟨?_, fun t _ ↦ ?_⟩
  · induction blocks with
    | nil => exact measurable_const
    | cons b rest ih =>
      rcases b with ⟨i, d⟩
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        (ih.comp (measurable_id.sub measurable_const))
  · obtain ⟨i, hi⟩ := blockScheduleStrategy_pure i₀ blocks t
    rw [hi]
    exact isMixedStrategy_single i

/-- Coordinate integrability of any block schedule on any interval `[a, b]`. -/
private theorem intervalIntegrable_blockScheduleStrategy_coord [DecidableEq ι] (i₀ : ι)
    (blocks : List (ι × ℝ)) (a b : ℝ) (k : ι) :
    IntervalIntegrable (fun s ↦ blockScheduleStrategy i₀ blocks s k) volume a b := by
  have hmeas : Measurable (fun s ↦ blockScheduleStrategy i₀ blocks s k) := by
    induction blocks with
    | nil => exact measurable_const
    | cons p rest ih =>
      rcases p with ⟨i, d⟩
      have hite : (fun s ↦ blockScheduleStrategy i₀ ((i, d) :: rest) s k) =
          fun s ↦ if s < d then (Pi.single i (1 : ℝ) : ι → ℝ) k
            else blockScheduleStrategy i₀ rest (s - d) k := by
        funext s; rw [blockScheduleStrategy]; split_ifs <;> rfl
      rw [hite]
      exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
        (ih.comp (measurable_id.sub measurable_const))
  refine IntervalIntegrable.mono_fun' (g := fun _ ↦ (1 : ℝ)) intervalIntegrable_const
    hmeas.aestronglyMeasurable ?_
  filter_upwards with s
  obtain ⟨i, hi⟩ := blockScheduleStrategy_pure i₀ blocks s
  rw [hi, Real.norm_eq_abs]
  by_cases hki : k = i <;> simp [hki]

/-- Strategy evaluation on an appended block list `l₁ ++ l₂` before `blockListDur l₁`. -/
private theorem blockScheduleStrategy_append_lt [DecidableEq ι] (i₀ : ι) (l₁ l₂ : List (ι × ℝ))
    (h₁ : ∀ b ∈ l₁, 0 ≤ b.2) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < blockListDur l₁) :
    blockScheduleStrategy i₀ (l₁ ++ l₂) t = blockScheduleStrategy i₀ l₁ t := by
  induction l₁ generalizing t with
  | nil => rw [blockListDur_nil] at ht; linarith
  | cons b rest ih =>
    rcases b with ⟨i, d⟩
    simp only [List.cons_append, blockScheduleStrategy]
    split_ifs with htd
    · rfl
    · rw [blockListDur_cons] at ht
      exact ih (fun x hx ↦ h₁ x (List.mem_cons_of_mem _ hx)) (by linarith) (by linarith)

private theorem blockScheduleStrategy_append_ge [DecidableEq ι] (i₀ : ι) (l₁ l₂ : List (ι × ℝ))
    (h₁ : ∀ b ∈ l₁, 0 ≤ b.2) {t : ℝ} (ht : blockListDur l₁ ≤ t) :
    blockScheduleStrategy i₀ (l₁ ++ l₂) t =
      blockScheduleStrategy i₀ l₂ (t - blockListDur l₁) := by
  induction l₁ generalizing t with
  | nil => simp [blockListDur]
  | cons b rest ih =>
    rcases b with ⟨i, d⟩
    have hd : 0 ≤ d := h₁ (i, d) (List.mem_cons_self ..)
    have hr : 0 ≤ blockListDur rest :=
      blockListDur_nonneg fun x hx ↦ h₁ x (List.mem_cons_of_mem _ hx)
    rw [blockListDur_cons] at ht ⊢
    simp only [List.cons_append, blockScheduleStrategy]
    have hnot : ¬ t < d := by linarith
    rw [ite_eq_right (fun h ↦ absurd h hnot)]
    rw [ih (fun x hx ↦ h₁ x (List.mem_cons_of_mem _ hx)) (by linarith)]
    ring_nf

/-- Cumulative play of `blockScheduleStrategy i₀ blocks` at its total duration equals
`blockListOcc blocks`. -/
theorem cumPlay_blockScheduleStrategy_end [DecidableEq ι] (i₀ : ι) (blocks : List (ι × ℝ))
    (hblocks : ∀ b ∈ blocks, 0 ≤ b.2) :
    cumPlay (blockScheduleStrategy i₀ blocks) (blockListDur blocks) = blockListOcc blocks := by
  induction blocks with
  | nil => simp [blockListDur, blockListOcc]
  | cons b rest ih =>
    rcases b with ⟨i, d⟩
    have hd : 0 ≤ d := hblocks (i, d) (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 0 ≤ x.2 := fun x hx ↦ hblocks x (List.mem_cons_of_mem _ hx)
    have hT' : 0 ≤ blockListDur rest := blockListDur_nonneg hrest
    set x := blockScheduleStrategy i₀ ((i, d) :: rest)
    set x' := blockScheduleStrategy i₀ rest
    funext k
    rw [blockListDur_cons, blockListOcc_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ← ih hrest]
    have h1 := intervalIntegrable_blockScheduleStrategy_coord i₀ ((i, d) :: rest) 0 d k
    have h2 := intervalIntegrable_blockScheduleStrategy_coord i₀ ((i, d) :: rest)
      d (d + blockListDur rest) k
    rw [cumPlay_apply, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    congr 1
    · have hseg :
          ∫ s in (0 : ℝ)..d, x s k = ∫ _ in (0 : ℝ)..d, (Pi.single i (1 : ℝ) : ι → ℝ) k := by
        refine intervalIntegral.integral_congr_ae ?_
        have hae : ∀ᵐ s ∂volume, s ≠ d := ae_iff.2 (by simp [measure_singleton])
        filter_upwards [hae] with s hs hmem
        rw [uIoc_of_le hd] at hmem
        have hlt : s < d := lt_of_le_of_ne hmem.2 hs
        simp [x, blockScheduleStrategy, hlt]
      rw [hseg, intervalIntegral.integral_const]
      simp [smul_eq_mul]
    · have hshift := intervalIntegral.integral_comp_add_left (fun s ↦ x s k) d
        (a := 0) (b := blockListDur rest)
      rw [add_zero] at hshift
      rw [← hshift, cumPlay_apply]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hmem
      rw [uIoc_of_le hT'] at hmem
      have hnot : ¬ d + s < d := by linarith [hmem.1]
      simp [x, x', blockScheduleStrategy, hnot]

/-- Cumulative play of an appended block schedule at intermediate times. -/
private theorem cumPlay_blockScheduleStrategy_append_le [DecidableEq ι] (i₀ : ι)
    (l₁ l₂ : List (ι × ℝ)) (h₁ : ∀ b ∈ l₁, 0 ≤ b.2) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ blockListDur l₁) :
    cumPlay (blockScheduleStrategy i₀ (l₁ ++ l₂)) t =
      cumPlay (blockScheduleStrategy i₀ l₁) t := by
  funext k
  rw [cumPlay_apply, cumPlay_apply]
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ s ∂volume, s ≠ blockListDur l₁ := ae_iff.2 (by simp [measure_singleton])
  filter_upwards [hae] with s hs hmem
  rw [uIoc_of_le ht0] at hmem
  have hlt : s < blockListDur l₁ := lt_of_le_of_ne (hmem.2.trans ht1) hs
  exact congrFun (blockScheduleStrategy_append_lt i₀ l₁ l₂ h₁ hmem.1.le hlt) k

private theorem cumPlay_blockScheduleStrategy_append_ge [DecidableEq ι] (i₀ : ι)
    (l₁ l₂ : List (ι × ℝ)) (h₁ : ∀ b ∈ l₁, 0 ≤ b.2) {s : ℝ} (hs0 : 0 ≤ s) :
    cumPlay (blockScheduleStrategy i₀ (l₁ ++ l₂)) (blockListDur l₁ + s) =
      blockListOcc l₁ + cumPlay (blockScheduleStrategy i₀ l₂) s := by
  have hd1 : 0 ≤ blockListDur l₁ := blockListDur_nonneg h₁
  funext k
  have h1 := intervalIntegrable_blockScheduleStrategy_coord i₀ (l₁ ++ l₂) 0 (blockListDur l₁) k
  have h2 := intervalIntegrable_blockScheduleStrategy_coord i₀ (l₁ ++ l₂)
    (blockListDur l₁) (blockListDur l₁ + s) k
  rw [cumPlay_apply, ← intervalIntegral.integral_add_adjacent_intervals h1 h2, Pi.add_apply]
  congr 1
  · have := cumPlay_blockScheduleStrategy_append_le i₀ l₁ l₂ h₁ hd1 (le_refl _)
    rw [cumPlay_blockScheduleStrategy_end i₀ l₁ h₁] at this
    rw [← cumPlay_apply]
    exact congrFun this k
  · have hshift := intervalIntegral.integral_comp_add_left
      (fun r ↦ blockScheduleStrategy i₀ (l₁ ++ l₂) r k) (blockListDur l₁) (a := 0) (b := s)
    rw [add_zero] at hshift
    rw [← hshift, cumPlay_apply]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with r hmem
    rw [uIoc_of_le hs0] at hmem
    have hge : blockListDur l₁ ≤ blockListDur l₁ + r := by linarith [hmem.1]
    have heq := blockScheduleStrategy_append_ge i₀ l₁ l₂ h₁ hge
    simp only [add_sub_cancel_left] at heq
    exact congrFun heq k

/-- Shifted-state payoff integral of a block schedule equals `blockListReward`. -/
private theorem contReward_blockScheduleStrategy_shift [Fintype ι] [Fintype κ] [DecidableEq ι]
    [Nonempty κ] (η : ℝ) (A B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (i₀ : ι) (blocks : List (ι × ℝ))
    (hblocks : ∀ b ∈ blocks, 0 ≤ b.2) (z : ι → ℝ) :
    (∫ t in (0 : ℝ)..blockListDur blocks,
        (blockScheduleStrategy i₀ blocks t) ⬝ᵥ
          (A *ᵥ stateStrategy η B h₀ (z + cumPlay (blockScheduleStrategy i₀ blocks) t))) =
      blockListReward η A B h₀ blocks z := by
  induction blocks generalizing z with
  | nil => simp [blockListDur, blockListReward]
  | cons b rest ih =>
    rcases b with ⟨i, d⟩
    have hd : 0 ≤ d := hblocks (i, d) (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, 0 ≤ x.2 := fun x hx ↦ hblocks x (List.mem_cons_of_mem _ hx)
    have hT' : 0 ≤ blockListDur rest := blockListDur_nonneg hrest
    set x := blockScheduleStrategy i₀ ((i, d) :: rest)
    set x' := blockScheduleStrategy i₀ rest
    have hx : IsAdmissibleStrategy (d + blockListDur rest) x :=
      isAdmissibleStrategy_blockScheduleStrategy _ i₀ _
    have hstate_shift (w : ι → ℝ) :
        stateStrategy η B h₀ (z + w) = stateStrategy η B (h₀ + Bᵀ *ᵥ z) w := by
      rw [stateStrategy_eq, stateStrategy_eq, Matrix.mulVec_add, add_assoc]
    have hint1 : IntervalIntegrable
        (fun t ↦ x t ⬝ᵥ (A *ᵥ stateStrategy η B h₀ (z + cumPlay x t))) volume 0 d := by
      simp_rw [hstate_shift, ← learnerStrategy_eq_stateStrategy]
      exact intervalIntegrable_payoff_of_subset η A B (h₀ + Bᵀ *ᵥ z) hx
        ⟨le_refl 0, by linarith⟩ ⟨hd, by linarith⟩
    have hint2 : IntervalIntegrable
        (fun t ↦ x t ⬝ᵥ (A *ᵥ stateStrategy η B h₀ (z + cumPlay x t))) volume
          d (d + blockListDur rest) := by
      simp_rw [hstate_shift, ← learnerStrategy_eq_stateStrategy]
      exact intervalIntegrable_payoff_of_subset η A B (h₀ + Bᵀ *ᵥ z) hx
        ⟨hd, by linarith⟩ ⟨by linarith, le_refl _⟩
    rw [blockListDur_cons, blockListReward_cons,
      ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    congr 1
    · rw [pureBlockReward_eq]
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ s ∂volume, s ≠ d := ae_iff.2 (by simp [measure_singleton])
      filter_upwards [hae] with s hs hmem
      rw [uIoc_of_le hd] at hmem
      have hlt : s < d := lt_of_le_of_ne hmem.2 hs
      have hxs : x s = Pi.single i 1 := by simp [x, blockScheduleStrategy, hlt]
      have hcum_s : cumPlay x s = s • Pi.single i 1 := by
        funext k
        rw [cumPlay_apply]
        have hc : ∫ r in (0 : ℝ)..s, x r k =
            ∫ _ in (0 : ℝ)..s, (Pi.single i (1 : ℝ) : ι → ℝ) k := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards with r hr
          rw [uIoc_of_le hmem.1.le] at hr
          have hlt' : r < d := lt_of_le_of_lt hr.2 hlt
          simp [x, blockScheduleStrategy, hlt']
        rw [hc, intervalIntegral.integral_const]
        simp [smul_eq_mul]
      rw [hxs, hcum_s, single_dotProduct, one_mul]
    · have hshift := intervalIntegral.integral_comp_add_left
        (fun t ↦ x t ⬝ᵥ (A *ᵥ stateStrategy η B h₀ (z + cumPlay x t))) d
        (a := 0) (b := blockListDur rest)
      rw [add_zero] at hshift
      rw [← hshift, ← ih hrest (z + d • Pi.single i 1)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with s hmem
      rw [uIoc_of_le hT'] at hmem
      have hnot : ¬ d + s < d := by linarith [hmem.1]
      have hxs : x (d + s) = x' s := by simp [x, x', blockScheduleStrategy, hnot]
      have hcum_ds : cumPlay x (d + s) = d • Pi.single i 1 + cumPlay x' s := by
        have h := cumPlay_blockScheduleStrategy_append_ge i₀ [(i, d)] rest
          (by simp [hd]) hmem.1.le
        simpa [blockListDur, blockListOcc, x, x'] using h
      rw [hxs, hcum_ds, add_assoc]

/-- Exact reward of `blockScheduleStrategy i₀ blocks` on `[0, blockListDur blocks]`. -/
theorem contReward_blockScheduleStrategy [Fintype ι] [Fintype κ] [DecidableEq ι] [Nonempty κ]
    (η : ℝ) (A B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (i₀ : ι) (blocks : List (ι × ℝ))
    (hblocks : ∀ b ∈ blocks, 0 ≤ b.2) :
    contReward η h₀ (blockListDur blocks) A B (blockScheduleStrategy i₀ blocks) =
      blockListReward η A B h₀ blocks 0 := by
  rw [contReward_eq]
  simpa only [learnerStrategy_eq_stateStrategy, zero_add] using
    contReward_blockScheduleStrategy_shift η A B h₀ i₀ blocks hblocks 0

private theorem continuous_mulVec_coord [Fintype κ] (A : Matrix ι κ ℝ) (i : ι) :
    Continuous (fun y : κ → ℝ ↦ (A *ᵥ y) i) := by
  classical
  simp only [Matrix.mulVec, dotProduct]
  have hcs : ∀ (s : Finset κ), Continuous (fun y : κ → ℝ ↦ ∑ k ∈ s, A i k * y k) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using continuous_const
    | insert k s hks ih =>
      have h12 : Continuous (fun y : κ → ℝ ↦ A i k * y k + ∑ j ∈ s, A i j * y j) :=
        (continuous_const.mul (continuous_apply k)).add ih
      simpa [Finset.sum_insert hks] using h12
  exact hcs Finset.univ

/-- Merging two consecutive blocks of the same action preserves `pureBlockReward`. -/
theorem pureBlockReward_add [Fintype ι] [Fintype κ] [DecidableEq ι] [Nonempty κ] (η : ℝ)
    (A B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (z : ι → ℝ) (i : ι) (a b : ℝ) :
    pureBlockReward η A B h₀ z i a + pureBlockReward η A B h₀ (z + a • Pi.single i 1) i b =
      pureBlockReward η A B h₀ z i (a + b) := by
  have hcont :
      Continuous (fun s : ℝ ↦ (A *ᵥ stateStrategy η B h₀ (z + s • Pi.single i 1)) i) :=
    (continuous_mulVec_coord A i).comp ((continuous_stateStrategy η B h₀).comp
      (continuous_const.add (continuous_id.smul continuous_const)))
  rw [pureBlockReward_eq, pureBlockReward_eq, pureBlockReward_eq]
  have hshift := intervalIntegral.integral_comp_add_left
    (fun s ↦ (A *ᵥ stateStrategy η B h₀ (z + s • Pi.single i 1)) i) a (a := 0) (b := b)
  rw [add_zero] at hshift
  have hcongr : (∫ s in (0 : ℝ)..b,
      (A *ᵥ stateStrategy η B h₀ (z + a • Pi.single i 1 + s • Pi.single i 1)) i) =
      ∫ s in (0 : ℝ)..b, (A *ᵥ stateStrategy η B h₀ (z + (a + s) • Pi.single i 1)) i := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [add_smul, add_assoc]
  rw [hcongr, hshift, intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) 0 a) (hcont.intervalIntegrable (μ := volume) a (a + b))]

/-- Extract all blocks of action `i₀`, aggregating their durations to the front. -/
private def extractAction [DecidableEq ι] (i₀ : ι) : List (ι × ℝ) → ℝ × List (ι × ℝ)
  | [] => (0, [])
  | (j, b) :: rest =>
      let res := extractAction i₀ rest
      if j = i₀ then (b + res.1, res.2) else (res.1, (j, b) :: res.2)

private theorem extractAction_props [DecidableEq ι] (i₀ : ι) (blocks : List (ι × ℝ))
    (hnn : ∀ b ∈ blocks, 0 ≤ b.2) :
    let res := extractAction i₀ blocks
    0 ≤ res.1 ∧
    (∀ b ∈ res.2, b ∈ blocks ∧ b.1 ≠ i₀) ∧
    res.1 = blockListOcc blocks i₀ ∧
    blockListOcc ((i₀, res.1) :: res.2) = blockListOcc blocks := by
  induction blocks with
  | nil => simp [extractAction, blockListOcc]
  | cons b rest ih =>
    rcases b with ⟨j, d⟩
    have hd : 0 ≤ d := hnn (j, d) (List.mem_cons_self ..)
    obtain ⟨hr1, hr2, hr3, hr4⟩ := ih fun x hx ↦ hnn x (List.mem_cons_of_mem _ hx)
    dsimp only [extractAction]
    split_ifs with hj
    · subst hj
      refine ⟨add_nonneg hd hr1, fun x hx ↦ ⟨List.mem_cons_of_mem _ (hr2 x hx).1, (hr2 x hx).2⟩,
        ?_, ?_⟩
      · simp [blockListOcc, hr3]
      · simp only [blockListOcc, add_smul, add_assoc] at hr4 ⊢
        rw [hr4]
    · refine ⟨hr1, fun x hx ↦ ?_, ?_, ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hmem
        · exact ⟨List.mem_cons_self .., hj⟩
        · exact ⟨List.mem_cons_of_mem _ (hr2 x hmem).1, (hr2 x hmem).2⟩
      · simp [blockListOcc, Pi.single_eq_of_ne (Ne.symm hj), hr3]
      · simp only [blockListOcc] at hr4 ⊢
        rw [← hr4]
        abel

private theorem blockListReward_le_extractAction [Fintype ι] [Fintype κ] [DecidableEq ι]
    [Nonempty κ] (η : ℝ) (A B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (i₀ : ι) (blocks : List (ι × ℝ))
    (hnn : ∀ b ∈ blocks, 0 ≤ b.2)
    (hswap : ∀ b ∈ blocks, ∀ z : ι → ℝ, ∀ a ≥ 0, ∀ d ≥ 0,
      0 ≤ swapDiff η A B h₀ z i₀ b.1 a d) (z : ι → ℝ) :
    blockListReward η A B h₀ blocks z ≤
      blockListReward η A B h₀
        ((i₀, (extractAction i₀ blocks).1) :: (extractAction i₀ blocks).2) z := by
  induction blocks generalizing z with
  | nil =>
    simp [extractAction, blockListReward, pureBlockReward_eq]
  | cons b rest ih =>
    rcases b with ⟨j, d⟩
    have hd : 0 ≤ d := hnn (j, d) (List.mem_cons_self ..)
    have hrest_nn : ∀ x ∈ rest, 0 ≤ x.2 := fun x hx ↦ hnn x (List.mem_cons_of_mem _ hx)
    have hrest_sw : ∀ x ∈ rest, ∀ z' : ι → ℝ, ∀ a ≥ 0, ∀ c ≥ 0,
        0 ≤ swapDiff η A B h₀ z' i₀ x.1 a c := fun x hx ↦ hswap x (List.mem_cons_of_mem _ hx)
    have hih := ih hrest_nn hrest_sw (z + d • Pi.single j 1)
    have hres_nn : 0 ≤ (extractAction i₀ rest).1 := (extractAction_props i₀ rest hrest_nn).1
    dsimp only [extractAction]
    split_ifs with hj
    · subst hj
      simp only [blockListReward] at hih ⊢
      rw [← pureBlockReward_add, add_smul, ← add_assoc]
      linarith
    · simp only [blockListReward] at hih ⊢
      have hsw := hswap (j, d) (List.mem_cons_self ..) z (extractAction i₀ rest).1 hres_nn d hd
      rw [swapDiff_eq] at hsw
      have hcomm : z + d • Pi.single j (1 : ℝ) + (extractAction i₀ rest).1 • Pi.single i₀ 1 =
          z + (extractAction i₀ rest).1 • Pi.single i₀ 1 + d • Pi.single j 1 := by abel
      rw [hcomm] at hih
      linarith

/-- Master sorting inequality: if `order` is a duplicate-free list covering all actions in `blocks`
with pairwise nonnegative curvature `Ω_{ij} ≥ 0` for `i` preceding `j`, then sorting `blocks` into
the contiguous block schedule in `order` cannot decrease reward. -/
theorem blockListReward_le_ordered [Fintype ι] [Fintype κ] [DecidableEq ι] [Nonempty κ]
    {η : ℝ} (hη : 0 < η) {A B : Matrix ι κ ℝ} {u : ι → ℝ} {v : κ → ℝ}
    (hAB : IsRankOneFactorization A B u v) (h₀ : κ → ℝ) (order : List ι) (hord_nodup : order.Nodup)
    (hord_curv : order.Pairwise fun i j ↦ ∀ z : ι → ℝ, 0 ≤ strategicCurvature η B h₀ u v z i j)
    (blocks : List (ι × ℝ)) (hnn : ∀ b ∈ blocks, 0 ≤ b.2)
    (hcov : ∀ b ∈ blocks, b.1 ∈ order) (z : ι → ℝ) :
    blockListReward η A B h₀ blocks z ≤
      blockListReward η A B h₀ (contiguousBlockSchedule order (blockListOcc blocks)) z := by
  induction order generalizing blocks z with
  | nil =>
    cases blocks with
    | nil => simp [contiguousBlockSchedule, blockListReward]
    | cons b _ => exact absurd (hcov b (List.mem_cons_self ..)) (by simp)
  | cons i₀ tail ih =>
    rw [List.nodup_cons] at hord_nodup
    rw [List.pairwise_cons] at hord_curv
    have hswap : ∀ b ∈ blocks, ∀ z' : ι → ℝ, ∀ a ≥ 0, ∀ d ≥ 0,
        0 ≤ swapDiff η A B h₀ z' i₀ b.1 a d := by
      intro b hb z' a ha d hd
      rw [adjacent_swap_identity hη hAB h₀ z' i₀ b.1 ha hd]
      refine intervalIntegral.integral_nonneg ha fun s _ ↦
        intervalIntegral.integral_nonneg hd fun t _ ↦ ?_
      rcases List.mem_cons.1 (hcov b hb) with heq | hmem
      · rw [heq, strategicCurvature_diag]
      · exact hord_curv.1 b.1 hmem _
    have hstep1 := blockListReward_le_extractAction η A B h₀ i₀ blocks hnn hswap z
    obtain ⟨_, hrest_mem, hdur_eq, hocc_eq⟩ := extractAction_props i₀ blocks hnn
    set rest := (extractAction i₀ blocks).2
    have hrest_nn : ∀ b ∈ rest, 0 ≤ b.2 := fun b hb ↦ hnn b (hrest_mem b hb).1
    have hrest_cov : ∀ b ∈ rest, b.1 ∈ tail := fun b hb ↦ by
      rcases List.mem_cons.1 (hcov b (hrest_mem b hb).1) with heq | hmem
      · exact absurd heq (hrest_mem b hb).2
      · exact hmem
    have hrest_occ_tail : ∀ j ∈ tail, blockListOcc rest j = blockListOcc blocks j := by
      intro j hj
      have hjne : j ≠ i₀ := fun h ↦ hord_nodup.1 (h ▸ hj)
      have := congrFun hocc_eq j
      simp only [blockListOcc, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne hjne, mul_zero, zero_add] at this
      exact this
    have hstep2 := ih hord_nodup.2 hord_curv.2 rest hrest_nn hrest_cov
      (z + blockListOcc blocks i₀ • Pi.single i₀ 1)
    have hmap_eq : contiguousBlockSchedule tail (blockListOcc rest) =
        contiguousBlockSchedule tail (blockListOcc blocks) := by
      simp only [contiguousBlockSchedule]
      refine List.map_congr_left fun j hj ↦ ?_
      rw [hrest_occ_tail j hj]
    rw [hmap_eq] at hstep2
    rw [contiguousBlockSchedule_eq, List.map_cons, blockListReward_cons]
    rw [blockListReward_cons, hdur_eq] at hstep1
    rw [← contiguousBlockSchedule_eq]
    linarith

/-- Joint continuity of `(z, a) ↦ pureBlockReward η A B h₀ z i a`. -/
theorem continuous_pureBlockReward [Fintype ι] [Fintype κ] [DecidableEq ι] [Nonempty κ] (η : ℝ)
    (A B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (i : ι) :
    Continuous (fun p : (ι → ℝ) × ℝ ↦ pureBlockReward η A B h₀ p.1 i p.2) := by
  let F : (ι → ℝ) → ℝ → ℝ := fun z s ↦ (A *ᵥ stateStrategy η B h₀ (z + s • Pi.single i 1)) i
  have hF_cont : Continuous (Function.uncurry F) :=
    (continuous_mulVec_coord A i).comp ((continuous_stateStrategy η B h₀).comp
      (continuous_fst.add (continuous_snd.smul continuous_const)))
  set M : ℝ := ∑ j : ι, ∑ k : κ, |A j k|
  have hM_bound : ∀ z s, |F z s| ≤ M := fun z s ↦ by
    have h := abs_payoff_le_sum_abs A (isMixedStrategy_single i)
      (isMixedStrategy_softmax η (h₀ + Bᵀ *ᵥ (z + s • Pi.single i 1)))
    dsimp only [F]
    rw [stateStrategy_eq]
    simpa only [single_dotProduct, one_mul] using h
  rw [continuous_iff_continuousAt]
  rintro ⟨z₀, a₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hparam : Continuous (fun z : ι → ℝ ↦ ∫ s in (0 : ℝ)..a₀, F z s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF_cont 0 a₀
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.1 hparam.continuousAt (ε / 2) (half_pos hε)
  set δ₂ : ℝ := ε / (2 * (M + 1))
  have hM_nn : 0 ≤ M :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hδ₂_pos : 0 < δ₂ := by positivity
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, ?_⟩
  rintro ⟨z, a⟩ hdist
  have hz_dist : dist z z₀ < δ₁ := (le_max_left _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have ha_dist : dist a a₀ < δ₂ := (le_max_right _ _).trans_lt (hdist.trans_le (min_le_right _ _))
  have hF_z : Continuous (fun s ↦ F z s) :=
    hF_cont.comp (continuous_const.prodMk continuous_id)
  have hsplit : pureBlockReward η A B h₀ z i a - pureBlockReward η A B h₀ z₀ i a₀ =
      ((∫ s in (0 : ℝ)..a₀, F z s) - (∫ s in (0 : ℝ)..a₀, F z₀ s)) +
      (∫ s in a₀..a, F z s) := by
    simp only [pureBlockReward_eq, F]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hF_z.intervalIntegrable (μ := volume) 0 a₀) (hF_z.intervalIntegrable (μ := volume) a₀ a)
    linarith
  have h1 : |(∫ s in (0 : ℝ)..a₀, F z s) - (∫ s in (0 : ℝ)..a₀, F z₀ s)| < ε / 2 := by
    simpa only [Real.dist_eq] using hδ₁ hz_dist
  have h2 : |∫ s in a₀..a, F z s| < ε / 2 := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a₀) (b := a) (C := M)
      fun s _ ↦ by rw [Real.norm_eq_abs]; exact hM_bound z s
    rw [Real.norm_eq_abs] at hnorm
    have hdist_a : |a - a₀| < δ₂ := by simpa only [Real.dist_eq] using ha_dist
    have hlt : M * |a - a₀| < (M + 1) * δ₂ := by nlinarith [abs_nonneg (a - a₀)]
    have heq : (M + 1) * δ₂ = ε / 2 := by
      simp only [δ₂]
      field_simp [show M + 1 ≠ 0 by linarith]
    linarith
  rw [Real.dist_eq, hsplit]
  linarith [abs_add_le ((∫ s in (0 : ℝ)..a₀, F z s) - ∫ s in (0 : ℝ)..a₀, F z₀ s)
    (∫ s in a₀..a, F z s)]

/-- **Lemma `lem:block-approx`, Part 2 (`main.tex:886`)**:
for any fixed action ordering `order`, `τ ↦ J_order(τ)` is continuous on `ι → ℝ`, hence attains
its maximum on the compact simplex `T Δ_ι`. -/
theorem continuous_contiguousBlockReward [Fintype ι] [Fintype κ] [DecidableEq ι] [Nonempty κ]
    (η : ℝ) (A B : Matrix ι κ ℝ) (h₀ : κ → ℝ) (order : List ι) :
    Continuous (contiguousBlockReward η A B h₀ order) := by
  have hgen : ∀ (l : List ι) (zfn : (ι → ℝ) → (ι → ℝ)), Continuous zfn →
      Continuous (fun τ : ι → ℝ ↦ blockListReward η A B h₀ (l.map fun i ↦ (i, τ i)) (zfn τ)) := by
    intro l
    induction l with
    | nil =>
      intro _ _
      simp only [List.map_nil, blockListReward_nil]
      exact continuous_const
    | cons i tail ih =>
      intro zfn hzfn
      simp only [List.map_cons, blockListReward_cons]
      have h1 : Continuous (fun τ : ι → ℝ ↦ pureBlockReward η A B h₀ (zfn τ) i (τ i)) :=
        (continuous_pureBlockReward η A B h₀ i).comp (hzfn.prodMk (continuous_apply i))
      have h2 := ih (fun τ ↦ zfn τ + τ i • Pi.single i 1)
        (hzfn.add ((continuous_apply i).smul continuous_const))
      exact h1.add h2
  exact hgen order (fun _ ↦ 0) continuous_const

/-- Attainment of the maximum of `contiguousBlockReward` on `scaledSimplex T`. -/
theorem exists_isMaxOn_contiguousBlockReward [Fintype ι] [Fintype κ] [DecidableEq ι]
    [Nonempty ι] [Nonempty κ] {T : ℝ} (hT : 0 ≤ T) (η : ℝ) (A B : Matrix ι κ ℝ) (h₀ : κ → ℝ)
    (order : List ι) :
    ∃ τStar ∈ scaledSimplex T,
      IsMaxOn (contiguousBlockReward η A B h₀ order) (scaledSimplex T) τStar :=
  (isCompact_scaledSimplex (ι := ι) T).exists_isMaxOn (nonempty_scaledSimplex hT)
    (continuous_contiguousBlockReward η A B h₀ order).continuousOn

/-- Micro-block list on subinterval `[j * T / N, (j + 1) * T / N]` purifying `x`. -/
private noncomputable def purifyMicroBlock (x : ℝ → ι → ℝ) (T : ℝ) (enum : List ι)
    (N j : ℕ) : List (ι × ℝ) :=
  let t₀ := (j : ℝ) * T / (N : ℝ)
  let t₁ := ((j + 1 : ℕ) : ℝ) * T / (N : ℝ)
  enum.map fun i ↦ (i, ∫ s in t₀..t₁, x s i)

/-- Full purified block list over `N` equal subintervals of `[0, T]`. -/
private noncomputable def purifyBlocks (x : ℝ → ι → ℝ) (T : ℝ) (enum : List ι)
    (N : ℕ) : List (ι × ℝ) :=
  (List.range N).flatMap (purifyMicroBlock x T enum N)

private theorem purifyMicroBlock_nonneg [Fintype ι] {T : ℝ} (hT : 0 ≤ T) {x : ℝ → ι → ℝ}
    (hx : IsAdmissibleStrategy T x) (enum : List ι) {N j : ℕ} (hj : j < N) :
    ∀ b ∈ purifyMicroBlock x T enum N j, 0 ≤ b.2 := by
  intro b hb
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  simp only [purifyMicroBlock, List.mem_map] at hb
  obtain ⟨i, _, rfl⟩ := hb
  have hle : (j : ℝ) * T / (N : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * T / (N : ℝ) :=
    div_le_div_of_nonneg_right (by push_cast; nlinarith) hNpos.le
  have h1 : ((j + 1 : ℕ) : ℝ) * T / (N : ℝ) ≤ T := (div_le_iff₀ hNpos).2 (by
    have : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 (Nat.succ_le_of_lt hj); nlinarith)
  exact intervalIntegral.integral_nonneg hle fun s hs ↦
    (hx.isMixedStrategy ⟨(by positivity : 0 ≤ (j : ℝ) * T / (N : ℝ)).trans hs.1,
      hs.2.trans h1⟩).nonneg i

private theorem purifyMicroBlock_dur [Fintype ι] {T : ℝ} (hT : 0 ≤ T) {x : ℝ → ι → ℝ}
    (hx : IsAdmissibleStrategy T x) {enum : List ι} (hnd : enum.Nodup) (hmem : ∀ i : ι, i ∈ enum)
    {N j : ℕ} (hj : j < N) :
    blockListDur (purifyMicroBlock x T enum N j) = T / (N : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hsum_enum (f : ι → ℝ) : (enum.map f).sum = ∑ i : ι, f i := by
    have htoFin : enum.toFinset = Finset.univ := by ext i; simp [hmem i]
    rw [← htoFin, List.sum_toFinset _ hnd]
  set t₀ : ℝ := (j : ℝ) * T / (N : ℝ)
  set t₁ : ℝ := ((j + 1 : ℕ) : ℝ) * T / (N : ℝ)
  have ht0_mem : t₀ ∈ Icc (0 : ℝ) T :=
    ⟨by positivity, (div_le_iff₀ hNpos).2 (by
      have : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hj.le; nlinarith)⟩
  have ht1_mem : t₁ ∈ Icc (0 : ℝ) T :=
    ⟨by positivity, (div_le_iff₀ hNpos).2 (by
      have : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 (Nat.succ_le_of_lt hj); nlinarith)⟩
  have hle : t₀ ≤ t₁ := div_le_div_of_nonneg_right (by push_cast; nlinarith) hNpos.le
  simp only [blockListDur, purifyMicroBlock, List.map_map]
  have hmap : ((Prod.snd ∘ fun i : ι ↦ (i, ∫ s in t₀..t₁, x s i))) =
      fun i : ι ↦ ∫ s in t₀..t₁, x s i := rfl
  rw [hmap, hsum_enum]
  have hint : ∀ i ∈ (Finset.univ : Finset ι), IntervalIntegrable (fun s ↦ x s i) volume t₀ t₁ :=
    fun i _ ↦ intervalIntegrable_coord_of_subset hx ht0_mem ht1_mem i
  have hsum_int : (∑ i : ι, ∫ s in t₀..t₁, x s i) = ∫ s in t₀..t₁, ∑ i : ι, x s i := by
    clear hmap
    induction (Finset.univ : Finset ι) using Finset.induction with
    | empty => simp
    | insert a s has ih =>
      have h1 := hint a (Finset.mem_univ a)
      have h2 : IntervalIntegrable (fun r ↦ ∑ b ∈ s, x r b) volume t₀ t₁ := by
        simpa only [Finset.sum_fn] using
          IntervalIntegrable.sum s fun b _ ↦ hint b (Finset.mem_univ b)
      simp_rw [Finset.sum_insert has]
      rw [intervalIntegral.integral_add h1 h2, ih]
  rw [hsum_int]
  have hcongr : EqOn (fun s ↦ ∑ i : ι, x s i) (fun _ ↦ (1 : ℝ)) (uIcc t₀ t₁) := by
    intro s hs
    rw [Set.uIcc_of_le hle] at hs
    exact (hx.isMixedStrategy ⟨ht0_mem.1.trans hs.1, hs.2.trans ht1_mem.2⟩).sum_eq_one
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  simp only [t₀, t₁]
  push_cast
  field_simp [hNpos.ne']
  ring

private theorem purifyMicroBlock_occ [DecidableEq ι] (x : ℝ → ι → ℝ) (T : ℝ) {enum : List ι}
    (hnd : enum.Nodup) (hmem : ∀ i : ι, i ∈ enum) (N j : ℕ) (i : ι) :
    blockListOcc (purifyMicroBlock x T enum N j) i =
      ∫ s in ((j : ℝ) * T / (N : ℝ))..(((j + 1 : ℕ) : ℝ) * T / (N : ℝ)), x s i := by
  have hgen : ∀ (l : List ι), l.Nodup → ∀ (f : ι → ℝ),
      blockListOcc (l.map fun a ↦ (a, f a)) i = if i ∈ l then f i else 0 := by
    intro l hnd' f
    induction l with
    | nil => simp [blockListOcc]
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd'
      simp only [List.map_cons, blockListOcc_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        ih hnd'.2, List.mem_cons]
      by_cases hia : i = a
      · subst hia; simp [hnd'.1]
      · simp [hia]
  rw [purifyMicroBlock, hgen enum hnd]
  simp only [hmem i, ↓reduceIte]

private theorem purifyBlocks_prefix_dur [Fintype ι] {T : ℝ} (hT : 0 ≤ T) {x : ℝ → ι → ℝ}
    (hx : IsAdmissibleStrategy T x) {enum : List ι} (hnd : enum.Nodup) (hmem : ∀ i : ι, i ∈ enum)
    {N m : ℕ} (hm : m ≤ N) :
    blockListDur ((List.range m).flatMap (purifyMicroBlock x T enum N)) =
      (m : ℝ) * T / (N : ℝ) := by
  induction m with
  | zero => simp [blockListDur]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, blockListDur_append,
      ih (Nat.le_of_succ_le hm), purifyMicroBlock_dur hT hx hnd hmem hm]
    push_cast
    ring

private theorem purifyBlocks_prefix_occ [Fintype ι] [DecidableEq ι] {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → ι → ℝ} (hx : IsAdmissibleStrategy T x) {enum : List ι} (hnd : enum.Nodup)
    (hmem : ∀ i : ι, i ∈ enum) {N m : ℕ} (hN : 0 < N) (hm : m ≤ N) :
    blockListOcc ((List.range m).flatMap (purifyMicroBlock x T enum N)) =
      cumPlay x ((m : ℝ) * T / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  induction m with
  | zero => simp [blockListOcc]
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, blockListOcc_append,
      ih (Nat.le_of_succ_le hm)]
    funext i
    rw [Pi.add_apply, purifyMicroBlock_occ x T hnd hmem N m i, cumPlay_apply, cumPlay_apply]
    have ht0_m : (m : ℝ) * T / (N : ℝ) ∈ Icc (0 : ℝ) T :=
      ⟨by positivity, (div_le_iff₀ hNpos).2 (by
        have : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 (Nat.le_of_succ_le hm); nlinarith)⟩
    have ht1_m : ((m + 1 : ℕ) : ℝ) * T / (N : ℝ) ∈ Icc (0 : ℝ) T :=
      ⟨by positivity, (div_le_iff₀ hNpos).2 (by
        have : ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hm; nlinarith)⟩
    exact intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_coord_of_subset hx ⟨le_refl 0, hT⟩ ht0_m i)
      (intervalIntegrable_coord_of_subset hx ht0_m ht1_m i)

private theorem purifyBlocks_grid_eq [Fintype ι] [DecidableEq ι] {T : ℝ} (hT : 0 ≤ T)
    {x : ℝ → ι → ℝ} (hx : IsAdmissibleStrategy T x) (i₀ : ι) {enum : List ι} (hnd : enum.Nodup)
    (hmem : ∀ i : ι, i ∈ enum) {N m : ℕ} (hN : 0 < N) (hm : m ≤ N) :
    cumPlay (blockScheduleStrategy i₀ (purifyBlocks x T enum N)) ((m : ℝ) * T / (N : ℝ)) =
      cumPlay x ((m : ℝ) * T / (N : ℝ)) := by
  have hrange : List.range N = List.range m ++ (List.range (N - m)).map (m + ·) := by
    have h := List.range_add (n := m) (m := N - m)
    rwa [Nat.add_sub_of_le hm] at h
  set l₁ := (List.range m).flatMap (purifyMicroBlock x T enum N)
  set l₂ := ((List.range (N - m)).map (m + ·)).flatMap (purifyMicroBlock x T enum N)
  have hsplit : purifyBlocks x T enum N = l₁ ++ l₂ := by
    rw [purifyBlocks, hrange, List.flatMap_append]
  have hl₁_nn : ∀ b ∈ l₁, 0 ≤ b.2 := by
    intro b hb
    simp only [l₁, List.mem_flatMap, List.mem_range] at hb
    obtain ⟨j, hj, hb'⟩ := hb
    exact purifyMicroBlock_nonneg hT hx enum (hj.trans_le hm) b hb'
  have hl₁_dur : blockListDur l₁ = (m : ℝ) * T / (N : ℝ) :=
    purifyBlocks_prefix_dur hT hx hnd hmem hm
  have hocc_l₁ : blockListOcc l₁ = cumPlay x ((m : ℝ) * T / (N : ℝ)) :=
    purifyBlocks_prefix_occ hT hx hnd hmem hN hm
  have hcum_eq : cumPlay (blockScheduleStrategy i₀ (purifyBlocks x T enum N)) (blockListDur l₁) =
      blockListOcc l₁ := by
    rw [hsplit, cumPlay_blockScheduleStrategy_append_le i₀ l₁ l₂ hl₁_nn
        (blockListDur_nonneg hl₁_nn) (le_refl _),
      cumPlay_blockScheduleStrategy_end i₀ l₁ hl₁_nn]
  rw [← hl₁_dur, hcum_eq, hocc_l₁, hl₁_dur]

/-- **Lemma `lem:block-approx`, Part 1 (Pure block approximation)** (`main.tex:874-895`):
for every admissible strategy `x` on `[0, T]` (`T ≥ 0`), there is a sequence of finite pure
block lists `blocks_k` (giving pure, piecewise-constant admissible strategies `x^{(k)}`) with
exact occupation times `z_{x^{(k)}}(T) = z_x(T)` such that
`sup_{t ∈ [0, T]} ‖z_{x^{(k)}}(t) - z_x(t)‖₁ → 0` and `R_cont(x^{(k)}) → R_cont(x)`. -/
theorem pure_block_approximation [Fintype ι] [Fintype κ] [DecidableEq ι] [Nonempty ι] [Nonempty κ]
    {T : ℝ} (hT : 0 ≤ T) (η : ℝ) (A B : Matrix ι κ ℝ) (h₀ : κ → ℝ) {x : ℝ → ι → ℝ}
    (hx : IsAdmissibleStrategy T x) :
    ∃ (i₀ : ι) (blocks : ℕ → List (ι × ℝ)),
      (∀ k, ∀ b ∈ blocks k, 0 ≤ b.2) ∧
      (∀ k, blockListDur (blocks k) = T) ∧
      (∀ k, blockListOcc (blocks k) = cumPlay x T) ∧
      (∀ k, ∀ t ∈ Icc (0 : ℝ) T,
        ∑ i : ι, |cumPlay (blockScheduleStrategy i₀ (blocks k)) t i - cumPlay x t i| ≤
          2 * T / ((k : ℝ) + 1)) ∧
      Filter.Tendsto
        (fun k : ℕ ↦ contReward η h₀ T A B (blockScheduleStrategy i₀ (blocks k)))
        Filter.atTop (nhds (contReward η h₀ T A B x)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨enum, henum_nodup, henum_mem⟩ :
      ∃ enum : List ι, enum.Nodup ∧ ∀ i : ι, i ∈ enum :=
    ⟨Finset.univ.toList, Finset.nodup_toList _, fun i ↦ Finset.mem_toList.2 (Finset.mem_univ i)⟩
  refine ⟨i₀, fun k ↦ purifyBlocks x T enum (k + 1), ?_, ?_, ?_, ?_, ?_⟩
  · -- Nonnegative durations
    intro k b hb
    simp only [purifyBlocks, List.mem_flatMap, List.mem_range] at hb
    obtain ⟨j, hj, hb'⟩ := hb
    exact purifyMicroBlock_nonneg hT hx enum hj b hb'
  · -- Total duration equals `T`
    intro k
    dsimp only
    have hNpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos k)
    rw [purifyBlocks, purifyBlocks_prefix_dur hT hx henum_nodup henum_mem (le_refl (k + 1))]
    field_simp [hNpos.ne']
  · -- Exact occupation time preservation `blockListOcc (purifyBlocks ...) = cumPlay x T`
    intro k
    dsimp only
    have hNpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos k)
    rw [purifyBlocks,
      purifyBlocks_prefix_occ hT hx henum_nodup henum_mem (Nat.succ_pos k) (le_refl (k + 1))]
    have hTN : ((k + 1 : ℕ) : ℝ) * T / ((k + 1 : ℕ) : ℝ) = T := by field_simp [hNpos.ne']
    rw [hTN]
  · -- Uniform `ℓ₁` path bound `≤ 2 * T / (k + 1)`
    intro k t ht
    set N := k + 1
    have hN : 0 < N := Nat.succ_pos k
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hN_cast : (N : ℝ) = (k : ℝ) + 1 := by simp [N]
    set xk := blockScheduleStrategy i₀ (purifyBlocks x T enum N)
    have hxk_adm : IsAdmissibleStrategy T xk := isAdmissibleStrategy_blockScheduleStrategy T i₀ _
    by_cases hT0 : T = 0
    · have ht0 : t = 0 := le_antisymm (hT0 ▸ ht.2) ht.1
      subst ht0; subst hT0; simp
    · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
      set j : ℕ := min k (Nat.floor (t * (N : ℝ) / T))
      have hj_le : j ≤ N := (min_le_left _ _).trans (Nat.le_succ k)
      set tj : ℝ := (j : ℝ) * T / (N : ℝ)
      have htj_le : tj ≤ t := by
        have hfl : (j : ℝ) ≤ t * (N : ℝ) / T :=
          (Nat.cast_le.2 (min_le_right _ _)).trans
            (Nat.floor_le (div_nonneg (mul_nonneg ht.1 hNpos.le) hTpos.le))
        rw [le_div_iff₀ hTpos] at hfl
        exact (div_le_iff₀ hNpos).2 (by linarith)
      have ht_le_tj1 : t - tj ≤ T / (N : ℝ) := by
        by_cases hmin : Nat.floor (t * (N : ℝ) / T) ≤ k
        · have hj_eq : j = Nat.floor (t * (N : ℝ) / T) := min_eq_right hmin
          have hlt : t * (N : ℝ) / T < (j : ℝ) + 1 := by
            rw [hj_eq]; exact Nat.lt_floor_add_one _
          rw [div_lt_iff₀ hTpos] at hlt
          rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNpos]
          linarith
        · have hj_eq : j = k := min_eq_left (by omega)
          have h1 : T - (k : ℝ) * T / (N : ℝ) = T / (N : ℝ) := by
            rw [hN_cast]; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]; ring
          have htj_eq : tj = (k : ℝ) * T / (N : ℝ) := by simp [tj, hj_eq]
          linarith [ht.2]
      have htj0 : 0 ≤ tj := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hT) hNpos.le
      calc ∑ i : ι, |cumPlay xk t i - cumPlay x t i|
          = ∑ i : ι, |(cumPlay xk t i - cumPlay xk tj i) - (cumPlay x t i - cumPlay x tj i)| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hgj : cumPlay xk tj i = cumPlay x tj i :=
              congrFun (purifyBlocks_grid_eq hT hx i₀ henum_nodup henum_mem hN hj_le) i
            rw [hgj]
            ring_nf
        _ ≤ ∑ i : ι, (|cumPlay xk t i - cumPlay xk tj i| + |cumPlay x t i - cumPlay x tj i|) :=
            Finset.sum_le_sum fun i _ ↦ abs_sub _ _
        _ = (∑ i : ι, (cumPlay xk t i - cumPlay xk tj i)) +
            (∑ i : ι, (cumPlay x t i - cumPlay x tj i)) := by
            rw [Finset.sum_add_distrib]
            congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (sub_nonneg.2 ?_)
            · exact cumPlay_mono hxk_adm htj0 htj_le ht.2 i
            · exact cumPlay_mono hx htj0 htj_le ht.2 i
        _ = (t - tj) + (t - tj) := by
            simp only [Finset.sum_sub_distrib, cumPlay_sum hxk_adm ht.1 ht.2,
              cumPlay_sum hxk_adm htj0 (htj_le.trans ht.2),
              cumPlay_sum hx ht.1 ht.2, cumPlay_sum hx htj0 (htj_le.trans ht.2)]
        _ ≤ 2 * T / ((k : ℝ) + 1) := by
            rw [← hN_cast, mul_div_assoc]; linarith
  · -- Reward convergence `O(1 / (k + 1))` via frozen learner strategy on each cell
    obtain ⟨L, hL⟩ := lipschitzWith_stateStrategy (ι := ι) (κ := κ) η B h₀
    set MA : ℝ := ∑ i : ι, ∑ j : κ, |A i j|
    have hMA_nn : 0 ≤ MA :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hreward_bound : ∀ k : ℕ,
        |contReward η h₀ T A B (blockScheduleStrategy i₀ (purifyBlocks x T enum (k + 1))) -
            contReward η h₀ T A B x| ≤
          (2 * MA * (L : ℝ) * T ^ 2) / ((k : ℝ) + 1) := by
      intro k
      set N := k + 1
      have hN : 0 < N := Nat.succ_pos k
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
      have hN_cast : (N : ℝ) = (k : ℝ) + 1 := by simp [N]
      set xk := blockScheduleStrategy i₀ (purifyBlocks x T enum N)
      have hxk_adm : IsAdmissibleStrategy T xk := isAdmissibleStrategy_blockScheduleStrategy T i₀ _
      have hsplit_int (f : ℝ → ℝ)
          (hf : ∀ a b, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T → IntervalIntegrable f volume a b) :
          ∫ t in (0 : ℝ)..T, f t =
            ∑ j ∈ Finset.range N,
              ∫ t in ((j : ℝ) * T / (N : ℝ))..(((j + 1 : ℕ) : ℝ) * T / (N : ℝ)), f t := by
        have hind : ∀ m ≤ N,
            ∫ t in (0 : ℝ)..((m : ℝ) * T / (N : ℝ)), f t =
              ∑ j ∈ Finset.range m,
                ∫ t in ((j : ℝ) * T / (N : ℝ))..(((j + 1 : ℕ) : ℝ) * T / (N : ℝ)), f t := by
          intro m hm
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
            have ht0_m : (m : ℝ) * T / (N : ℝ) ∈ Icc (0 : ℝ) T :=
              ⟨by positivity, (div_le_iff₀ hNpos).2 (by
                have : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 (Nat.le_of_succ_le hm); nlinarith)⟩
            have ht1_m : ((m + 1 : ℕ) : ℝ) * T / (N : ℝ) ∈ Icc (0 : ℝ) T :=
              ⟨by positivity, (div_le_iff₀ hNpos).2 (by
                have : ((m + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hm; nlinarith)⟩
            exact (intervalIntegral.integral_add_adjacent_intervals
              (hf 0 _ ⟨le_refl 0, hT⟩ ht0_m) (hf _ _ ht0_m ht1_m)).symm
        have hN_eq : (N : ℝ) * T / (N : ℝ) = T := by field_simp [hNpos.ne']
        simpa only [hN_eq] using hind N (le_refl N)
      rw [contReward_eq, contReward_eq,
        hsplit_int _ (fun a b ha hb ↦ intervalIntegrable_payoff_of_subset η A B h₀ hxk_adm ha hb),
        hsplit_int _ (fun a b ha hb ↦ intervalIntegrable_payoff_of_subset η A B h₀ hx ha hb),
        ← Finset.sum_sub_distrib]
      let cellDiff (j : ℕ) : ℝ :=
        (∫ t in ((j : ℝ) * T / (N : ℝ))..(((j + 1 : ℕ) : ℝ) * T / (N : ℝ)),
            (xk t) ⬝ᵥ (A *ᵥ learnerStrategy η B h₀ xk t)) -
        (∫ t in ((j : ℝ) * T / (N : ℝ))..(((j + 1 : ℕ) : ℝ) * T / (N : ℝ)),
            (x t) ⬝ᵥ (A *ᵥ learnerStrategy η B h₀ x t))
      have hcell : ∀ j ∈ Finset.range N, |cellDiff j| ≤ 2 * MA * (L : ℝ) * (T / (N : ℝ)) ^ 2 := by
        intro j hj
        dsimp only [cellDiff]
        rw [Finset.mem_range] at hj
        set t₀ : ℝ := (j : ℝ) * T / (N : ℝ)
        set t₁ : ℝ := ((j + 1 : ℕ) : ℝ) * T / (N : ℝ)
        have hlen : t₁ - t₀ = T / (N : ℝ) := by
          simp only [t₀, t₁]; push_cast; field_simp [hNpos.ne']; ring
        have ht0_mem : t₀ ∈ Icc (0 : ℝ) T :=
          ⟨by positivity, (div_le_iff₀ hNpos).2 (by
            have : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 hj.le; nlinarith)⟩
        have ht1_mem : t₁ ∈ Icc (0 : ℝ) T :=
          ⟨by positivity, (div_le_iff₀ hNpos).2 (by
            have : ((j + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 (Nat.succ_le_of_lt hj); nlinarith)⟩
        have hle : t₀ ≤ t₁ := by linarith [show 0 ≤ T / (N : ℝ) by positivity]
        set y₀ : κ → ℝ := stateStrategy η B h₀ (cumPlay x t₀)
        have hfrozen_eval (u : ℝ → ι → ℝ) (hu : IsAdmissibleStrategy T u) :
            (∫ t in t₀..t₁, (u t) ⬝ᵥ (A *ᵥ y₀)) = (cumPlay u t₁ - cumPlay u t₀) ⬝ᵥ (A *ᵥ y₀) := by
          have hsum_int :
              (∫ t in t₀..t₁, ∑ i : ι, u t i * (A *ᵥ y₀) i) =
                ∑ i : ι, ∫ t in t₀..t₁, u t i * (A *ᵥ y₀) i := by
            have hint : ∀ i ∈ (Finset.univ : Finset ι),
                IntervalIntegrable (fun t ↦ u t i * (A *ᵥ y₀) i) volume t₀ t₁ := fun i _ ↦
              (intervalIntegrable_coord_of_subset hu ht0_mem ht1_mem i).mul_const _
            induction (Finset.univ : Finset ι) using Finset.induction with
            | empty => simp
            | insert a s has ih =>
              have h1 := hint a (Finset.mem_univ a)
              have h2 :
                  IntervalIntegrable (fun t ↦ ∑ b ∈ s, u t b * (A *ᵥ y₀) b) volume t₀ t₁ := by
                simpa only [Finset.sum_fn] using IntervalIntegrable.sum s fun b _ ↦
                  hint b (Finset.mem_univ b)
              simp_rw [Finset.sum_insert has]
              rw [intervalIntegral.integral_add h1 h2, ih]
          simp only [dotProduct] at hsum_int ⊢
          rw [hsum_int]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [intervalIntegral.integral_mul_const, Pi.sub_apply]
          congr 1
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (intervalIntegrable_coord_of_subset hu ⟨le_refl 0, hT⟩ ht0_mem i)
            (intervalIntegrable_coord_of_subset hu ht0_mem ht1_mem i)
          simp only [cumPlay_apply]
          linarith
        have hfrozen_eq : (∫ t in t₀..t₁, (xk t) ⬝ᵥ (A *ᵥ y₀)) =
            ∫ t in t₀..t₁, (x t) ⬝ᵥ (A *ᵥ y₀) := by
          rw [hfrozen_eval xk hxk_adm, hfrozen_eval x hx,
            purifyBlocks_grid_eq hT hx i₀ henum_nodup henum_mem hN hj.le,
            purifyBlocks_grid_eq hT hx i₀ henum_nodup henum_mem hN (Nat.succ_le_of_lt hj)]
        have hunfreeze (u : ℝ → ι → ℝ) (hu : IsAdmissibleStrategy T u)
            (hmatch : cumPlay u t₀ = cumPlay x t₀) :
            |(∫ t in t₀..t₁, (u t) ⬝ᵥ (A *ᵥ learnerStrategy η B h₀ u t)) -
              (∫ t in t₀..t₁, (u t) ⬝ᵥ (A *ᵥ y₀))| ≤ MA * (L : ℝ) * (T / (N : ℝ)) ^ 2 := by
          have hint_u := intervalIntegrable_payoff_of_subset η A B h₀ hu ht0_mem ht1_mem
          have hint_f : IntervalIntegrable (fun t ↦ (u t) ⬝ᵥ (A *ᵥ y₀)) volume t₀ t₁ := by
            have h1 : ∀ i ∈ (Finset.univ : Finset ι),
                IntervalIntegrable (fun t ↦ u t i * (A *ᵥ y₀) i) volume t₀ t₁ := fun i _ ↦
              (intervalIntegrable_coord_of_subset hu ht0_mem ht1_mem i).mul_const _
            simpa only [dotProduct, Finset.sum_fn] using IntervalIntegrable.sum Finset.univ h1
          rw [← intervalIntegral.integral_sub hint_u hint_f]
          have hpt : ∀ t ∈ uIoc t₀ t₁,
              ‖(u t) ⬝ᵥ (A *ᵥ learnerStrategy η B h₀ u t) - (u t) ⬝ᵥ (A *ᵥ y₀)‖ ≤
                MA * (L : ℝ) * (T / (N : ℝ)) := by
            intro t ht_mem
            rw [uIoc_of_le hle] at ht_mem
            have ht_Icc : t ∈ Icc (0 : ℝ) T :=
              ⟨ht0_mem.1.trans ht_mem.1.le, ht_mem.2.trans ht1_mem.2⟩
            have hdist_z : dist (cumPlay u t) (cumPlay u t₀) ≤ T / (N : ℝ) := by
              have hl := (lipschitzOnWith_cumPlay hu).dist_le_mul t ht_Icc t₀ ht0_mem
              rw [NNReal.coe_one, one_mul, Real.dist_eq,
                abs_of_nonneg (by linarith [ht_mem.1])] at hl
              linarith [ht_mem.2]
            have hdist_y : dist (learnerStrategy η B h₀ u t) y₀ ≤ (L : ℝ) * (T / (N : ℝ)) := by
              dsimp only [y₀]
              rw [learnerStrategy_eq_stateStrategy, ← hmatch]
              exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hdist_z L.coe_nonneg)
            rw [← dotProduct_sub, ← Matrix.mulVec_sub, Real.norm_eq_abs]
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            calc |∑ i : ι, ∑ k' : κ, u t i * (A i k' * (learnerStrategy η B h₀ u t - y₀) k')|
                ≤ ∑ i : ι, |∑ k' : κ, u t i * (A i k' * (learnerStrategy η B h₀ u t - y₀) k')| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ i : ι, ∑ k' : κ,
                    |u t i * (A i k' * (learnerStrategy η B h₀ u t - y₀) k')| :=
                  Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ i : ι, ∑ k' : κ, |A i k'| * ((L : ℝ) * (T / (N : ℝ))) := by
                  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k' _ ↦ ?_
                  rw [abs_mul, abs_mul, abs_of_nonneg ((hu.isMixedStrategy ht_Icc).nonneg i)]
                  have h1 : u t i ≤ 1 := isMixedStrategy_le_one (hu.isMixedStrategy ht_Icc) i
                  have h2 : |(learnerStrategy η B h₀ u t - y₀) k'| ≤ (L : ℝ) * (T / (N : ℝ)) := by
                    rw [Pi.sub_apply, ← Real.dist_eq]
                    exact (dist_le_pi_dist _ _ k').trans hdist_y
                  calc u t i * (|A i k'| * |(learnerStrategy η B h₀ u t - y₀) k'|)
                      ≤ 1 * (|A i k'| * ((L : ℝ) * (T / (N : ℝ)))) :=
                        mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
                          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one
                    _ = |A i k'| * ((L : ℝ) * (T / (N : ℝ))) := one_mul _
              _ = MA * (L : ℝ) * (T / (N : ℝ)) := by
                  simp only [MA, ← Finset.sum_mul]; ring
          have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
          have hTN_nn : 0 ≤ T / (N : ℝ) := div_nonneg hT hNpos.le
          rw [Real.norm_eq_abs, hlen, abs_of_nonneg hTN_nn] at h
          linarith [show MA * (L : ℝ) * (T / (N : ℝ)) * (T / (N : ℝ)) =
            MA * (L : ℝ) * (T / (N : ℝ)) ^ 2 by ring]
        have hu1 := hunfreeze xk hxk_adm
          (purifyBlocks_grid_eq hT hx i₀ henum_nodup henum_mem hN hj.le)
        have hu2 := hunfreeze x hx rfl
        have htri :
            (∫ t in t₀..t₁, (xk t) ⬝ᵥ (A *ᵥ learnerStrategy η B h₀ xk t)) -
              (∫ t in t₀..t₁, (x t) ⬝ᵥ (A *ᵥ learnerStrategy η B h₀ x t)) =
            ((∫ t in t₀..t₁, (xk t) ⬝ᵥ (A *ᵥ learnerStrategy η B h₀ xk t)) -
              (∫ t in t₀..t₁, (xk t) ⬝ᵥ (A *ᵥ y₀))) -
            ((∫ t in t₀..t₁, (x t) ⬝ᵥ (A *ᵥ learnerStrategy η B h₀ x t)) -
              (∫ t in t₀..t₁, (x t) ⬝ᵥ (A *ᵥ y₀))) := by linarith [hfrozen_eq]
        rw [htri]
        linarith [abs_sub
          ((∫ t in t₀..t₁, (xk t) ⬝ᵥ (A *ᵥ learnerStrategy η B h₀ xk t)) -
            ∫ t in t₀..t₁, (xk t) ⬝ᵥ (A *ᵥ y₀))
          ((∫ t in t₀..t₁, (x t) ⬝ᵥ (A *ᵥ learnerStrategy η B h₀ x t)) -
            ∫ t in t₀..t₁, (x t) ⬝ᵥ (A *ᵥ y₀))]
      calc |∑ j ∈ Finset.range N, cellDiff j|
          ≤ ∑ j ∈ Finset.range N, |cellDiff j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range N, (2 * MA * (L : ℝ) * (T / (N : ℝ)) ^ 2) :=
            Finset.sum_le_sum hcell
        _ = (N : ℝ) * (2 * MA * (L : ℝ) * (T / (N : ℝ)) ^ 2) := by
            simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = (2 * MA * (L : ℝ) * T ^ 2) / ((k : ℝ) + 1) := by
            rw [← hN_cast]; field_simp [hNpos.ne']
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt ((2 * MA * (L : ℝ) * T ^ 2) / ε)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    refine (hreward_bound k).trans_lt ?_
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hk_pos]
    have hK_le : (K : ℝ) < (k : ℝ) + 1 := by
      have : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk; linarith
    have h1 : (2 * MA * (L : ℝ) * T ^ 2) / ε < (k : ℝ) + 1 := hK.trans hK_le
    rw [div_lt_iff₀ hε] at h1
    linarith

end BlockSchedules

end Papers.arxiv_2608_18067
