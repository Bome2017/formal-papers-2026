module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Wang, Nathan Lannan, "All parallel
   chip-firing games with $2|E|-|V|<|\sigma|<2|E|$ have period $2$", arXiv:2608.04153,
   https://arxiv.org/abs/2608.04153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ChipFiring.Parallel.Defs
public import PaperLib.Combinatorics.ChipFiring.Parallel.Nonclumpy
public import Papers.arxiv_2608_04153.Setting
public import Papers.arxiv_2608_04153.WaitingRound
public import Papers.arxiv_2608_04153.DensityBounds

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Main Theorem: Period Two for Middle-Band Parallel Chip-Firing Games

This module proves the main theorem and the Ji–Li–Wang conjecture of Wang and Lannan
(`arXiv:2608.04153`):

1. **Middle-band activity (`\label{thm:main}`, first half)**: combining `lem:low-density`
   (`chipCount_le_of_chipActivity_lt_half`) and `lem:high-density`
   (`two_mul_edges_le_chipCount_of_half_lt_chipActivity`), every configuration `\sigma` on a finite
   connected simple graph `G = (V, E)` with `2 * |E| - |V| < |\sigma| < 2 * |E|` has activity
   `a(\sigma) = 1 / 2` (and hence `2 * q(\sigma) = T(\sigma)`).
2. **Alternating firing and period-two return (`\label{thm:main}`, second half)**: along the
   periodic portion `U^{t₀} \sigma`, non-clumpiness (`thm:nonclumpy`) forces `F_{t+1} = 1 - F_t`,
   so applying `eq:update` twice yields `\sigma_{t+2} = \sigma_t - L 1 = \sigma_t`; hence
   `T(\sigma) \mid 2` and `T(\sigma)` is even, forcing `T(\sigma) = 2`.
3. **Conjecture resolution and non-vacuity**: proves `JiLiWangConjecture` in every universe and
   exhibits an explicit non-vacuity witness on `C_4` satisfying all hypotheses of `main_theorem`.
-/

public section

namespace Papers.arxiv_2608_04153

open SimpleGraph Matrix

/-! ### Activity and Alternation in the Middle Band -/

section MiddleBand

variable {V : Type*} [Fintype V]

/-- If a configuration `σ` on a finite connected simple graph `G` satisfies
`2 * |E| - |V| < |σ| < 2 * |E|`, then its firing activity equals `1 / 2`. -/
theorem chipActivity_eq_half_of_bounds {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {σ : V → ℕ}
    (hlo : 2 * (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) < (chipCount σ : ℤ))
    (hhi : (chipCount σ : ℤ) < 2 * (G.edgeFinset.card : ℤ)) :
    G.chipActivity σ = 1 / 2 := by
  have hnot_lt : ¬ G.chipActivity σ < 1 / 2 := fun hlt ↦
    not_le_of_gt hlo (chipCount_le_of_chipActivity_lt_half hG hlt)
  have hnot_gt : ¬ 1 / 2 < G.chipActivity σ := by
    intro hgt
    have hle := two_mul_edges_le_chipCount_of_half_lt_chipActivity hG hgt
    omega
  exact le_antisymm (not_lt.mp hnot_gt) (not_lt.mp hnot_lt)

/-- On a finite connected simple graph `G`, if a periodic configuration `τ` has activity `1 / 2`,
then at every round `t` the firing indicators satisfy `F_{t+1} = 1 - F_t`. -/
theorem chipFireInd_succ_eq_one_sub_of_chipActivity_eq_half {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {τ : V → ℕ} (hper : G.IsChipPeriodic τ)
    (ha : G.chipActivity τ = 1 / 2) (t : ℕ) (v : V) :
    G.chipFireInd (G.chipStep^[t + 1] τ) v = 1 - G.chipFireInd (G.chipStep^[t] τ) v := by
  have hPpos : 0 < G.chipPeriod τ := G.chipPeriod_pos τ
  have hcf : 2 * G.chipCommonFire τ = G.chipPeriod τ := (G.chipActivity_eq_half_iff τ).mp ha
  have heq : 2 * G.chipCumFire τ (G.chipPeriod τ) v = G.chipPeriod τ := by
    rw [hper.chipCumFire_chipPeriod_eq hG v, hcf]
  exact G.chipFireInd_succ_eq_one_sub_of_two_mul_chipCumFire_eq hPpos
    ((G.isChipPeriodic_iff τ).mp hper) heq t

/-- Applying the Laplacian update twice to an alternating periodic orbit yields `τ_{t+2} = τ_t`
since `F_t + F_{t+1} = 1` and `L 1 = 0`. -/
theorem chipStep_iterate_add_two_eq_of_chipActivity_eq_half {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {τ : V → ℕ} (hper : G.IsChipPeriodic τ)
    (ha : G.chipActivity τ = 1 / 2) (t : ℕ) :
    G.chipStep^[t + 2] τ = G.chipStep^[t] τ := by
  classical
  have hcast :
      (fun v ↦ (G.chipStep^[t + 2] τ v : ℤ)) = fun v ↦ (G.chipStep^[t] τ v : ℤ) := by
    have h1 := chipStep_iterate_succ_eq_sub_lapMatrix_mulVec G τ t
    have h2 := chipStep_iterate_succ_eq_sub_lapMatrix_mulVec G τ (t + 1)
    have halt : ∀ v : V,
        (G.chipFireInd (G.chipStep^[t] τ) v : ℤ) +
          (G.chipFireInd (G.chipStep^[t + 1] τ) v : ℤ) = 1 := by
      intro v
      have hle : G.chipFireInd (G.chipStep^[t] τ) v ≤ 1 := G.chipFireInd_le_one _ v
      rw [chipFireInd_succ_eq_one_sub_of_chipActivity_eq_half hG hper ha t v]
      omega
    have hsum :
        (fun v ↦ (G.chipFireInd (G.chipStep^[t] τ) v : ℤ)) +
          (fun v ↦ (G.chipFireInd (G.chipStep^[t + 1] τ) v : ℤ)) = (1 : V → ℤ) := by
      funext v
      simpa using halt v
    calc
      (fun v ↦ (G.chipStep^[t + 2] τ v : ℤ))
        = (fun v ↦ (G.chipStep^[t] τ v : ℤ)) -
            G.lapMatrix ℤ *ᵥ
              ((fun v ↦ (G.chipFireInd (G.chipStep^[t] τ) v : ℤ)) +
                (fun v ↦ (G.chipFireInd (G.chipStep^[t + 1] τ) v : ℤ))) := by
          rw [h2, h1, Matrix.mulVec_add]
          abel
      _ = (fun v ↦ (G.chipStep^[t] τ v : ℤ)) - G.lapMatrix ℤ *ᵥ (1 : V → ℤ) := by
          rw [hsum]
      _ = fun v ↦ (G.chipStep^[t] τ v : ℤ) := by
          rw [G.lapMatrix_mulVec_one_eq_zero ℤ, sub_zero]
  funext v
  exact Nat.cast_inj.mp (congrFun hcast v)

end MiddleBand

/-! ### Main Theorem and Resolution of the Ji–Li–Wang Conjecture -/

section MainTheorem

variable {V : Type*} [Fintype V]

/-- **Main Theorem**: let `G = (V, E)` be a finite connected simple graph and
let `σ : V → ℕ` be an initial chip configuration satisfying `2 * |E| - |V| < |σ| < 2 * |E|`. Then
the parallel chip-firing game has minimal period `T = 2` and firing activity `a(σ) = 1 / 2`. -/
theorem main_theorem {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {σ : V → ℕ}
    (hlo : 2 * (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) < (chipCount σ : ℤ))
    (hhi : (chipCount σ : ℤ) < 2 * (G.edgeFinset.card : ℤ)) :
    G.chipPeriod σ = 2 ∧ G.chipActivity σ = 1 / 2 := by
  have ha : G.chipActivity σ = 1 / 2 := chipActivity_eq_half_of_bounds hG hlo hhi
  let t₀ := G.chipPreperiod σ
  let τ := G.chipStep^[t₀] σ
  have hperτ : G.IsChipPeriodic τ := G.isChipPeriodic_chipStep_chipPreperiod σ
  have haτ : G.chipActivity τ = 1 / 2 := by
    rw [chipActivity_chipStep_iterate hG σ t₀, ha]
  have h2τ : G.chipStep^[2] τ = τ :=
    chipStep_iterate_add_two_eq_of_chipActivity_eq_half hG hperτ haτ 0
  have hdvd : G.chipPeriod τ ∣ 2 := G.chipPeriod_dvd_of_eq (t := 0) (by simpa using h2τ)
  have hle : G.chipPeriod τ ≤ 2 := Nat.le_of_dvd zero_lt_two hdvd
  have hcf : 2 * G.chipCommonFire τ = G.chipPeriod τ := (G.chipActivity_eq_half_iff τ).mp haτ
  have hpos : 0 < G.chipPeriod τ := G.chipPeriod_pos τ
  have hPτ : G.chipPeriod τ = 2 := by omega
  have hP : G.chipPeriod σ = 2 := by
    rwa [G.chipPeriod_chipStep_iterate σ t₀] at hPτ
  exact ⟨hP, ha⟩

/-- Resolution of `\label{conj:jlw}` (`\cite[Conjecture~2]{JiLiWang2024}`): every parallel
chip-firing game on a finite connected simple graph with `2 * |E| - |V| < |σ| < 2 * |E|` has
minimal period `2`. -/
theorem jiLiWangConjecture_holds.{u} : JiLiWangConjecture.{u} := by
  rw [jiLiWangConjecture_def]
  intro V _ G _ hG σ hlo hhi
  exact (main_theorem hG hlo hhi).1

end MainTheorem

/-! ### Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-vacuity check for `main_theorem`: on the `4`-cycle `C_4`, the configuration
`![3, 1, 1, 1]` satisfies `2 * |E| - |V| = 4 < 6 < 8 = 2 * |E|` and attains period `2` and
activity `1 / 2`. -/
theorem main_theorem_witness_cycleFour :
    let G := cycleGraph 4
    let σ₀ : Fin 4 → ℕ := ![3, 1, 1, 1]
    G.Connected ∧
      2 * (G.edgeFinset.card : ℤ) - (Fintype.card (Fin 4) : ℤ) < (chipCount σ₀ : ℤ) ∧
      (chipCount σ₀ : ℤ) < 2 * (G.edgeFinset.card : ℤ) ∧
      G.chipPeriod σ₀ = 2 ∧
      G.chipActivity σ₀ = 1 / 2 := by
  intro G σ₀
  have hconn : G.Connected := connected_cycleGraph_add_one (n := 3)
  have hedge : G.edgeFinset.card = 4 := by
    have hdeg : ∀ v : Fin 4, G.degree v = 2 :=
      fun v ↦ cycleGraph_degree_three_le (n := 1) (v := v)
    have hsum := G.sum_degrees_eq_twice_card_edges
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega
  have hcount : chipCount σ₀ = 6 := by
    rw [chipCount_def, Fin.sum_univ_four]
    decide
  have hlo : 2 * (G.edgeFinset.card : ℤ) - (Fintype.card (Fin 4) : ℤ) < (chipCount σ₀ : ℤ) := by
    rw [hedge, hcount, Fintype.card_fin]
    decide
  have hhi : (chipCount σ₀ : ℤ) < 2 * (G.edgeFinset.card : ℤ) := by
    rw [hedge, hcount]
    decide
  exact ⟨hconn, hlo, hhi, main_theorem hconn hlo hhi⟩

end NonVacuity

end Papers.arxiv_2608_04153
