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

/-!
# Parallel Chip-Firing Setting and Ji–Li–Wang Conjecture

This module formalizes Section 1 and Section 2 of
Wang and Lannan (`arXiv:2608.04153`):

1. **Ji–Li–Wang conjecture**: `JiLiWangConjecture` asserting that every
   parallel chip-firing game on a finite connected simple graph `G = (V, E)` with
   `2 * |E| - |V| < |\sigma| < 2 * |E|` has minimal period `2`.
2. **Firing indicators, Laplacian update, and chip conservation (`\eqref{eq:indicator}`,
   `\eqref{eq:update}`)**: roundwise indicator `G.chipFireInd (G.chipStep^[t] \sigma) v`,
   single-step Laplacian update `\sigma_{t+1} = \sigma_t - L F_t` (together with `D - A`), and
   conservation `|\sigma_{t+1}| = |\sigma_t|`.
3. **Periodicity, preperiod, and telescoping (`\eqref{eq:firings}`, `\eqref{eq:telescoping}`)**:
   eventual periodicity, transition to the periodic orbit
   `G.chipStep^[G.chipPreperiod \sigma] \sigma`, and Laplacian telescoping
   `\sigma_t = \sigma - L u(t)`.
4. **Common firing count, non-clumpiness, and complementation (`\label{lem:common-count}`,
`\eqref{eq:complement}`)**: Jiang's common firing
   count characterization, Jiang–Scully–Zhang non-clumpiness, Kominers–Kominers non-abundance of
   non-stabilizing games, and Jiang's complementation involution.
-/

public section

namespace Papers.arxiv_2608_04153

open SimpleGraph Matrix

/-! ### Ji–Li–Wang Conjecture -/

/-- Conjecture (`\label{conj:jlw}`, `\cite[Conjecture~2]{JiLiWang2024}`): every parallel chip-firing
game on a finite connected simple graph `G = (V, E)` with `2 * |E| - |V| < |\sigma| < 2 * |E|`
has minimal period `2`. -/
def JiLiWangConjecture.{u} : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected →
    ∀ σ : V → ℕ,
      2 * (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) < (chipCount σ : ℤ) →
      (chipCount σ : ℤ) < 2 * (G.edgeFinset.card : ℤ) →
      G.chipPeriod σ = 2

/-- Unfolding equivalence for `JiLiWangConjecture`. -/
theorem jiLiWangConjecture_def.{u} :
    JiLiWangConjecture.{u} ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected →
        ∀ σ : V → ℕ,
          2 * (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) < (chipCount σ : ℤ) →
          (chipCount σ : ℤ) < 2 * (G.edgeFinset.card : ℤ) →
          G.chipPeriod σ = 2 :=
  Iff.rfl

/-- Characterization of `JiLiWangConjecture`. -/
theorem jiLiWangConjecture_iff.{u} :
    JiLiWangConjecture.{u} ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.Connected →
        ∀ σ : V → ℕ,
          2 * (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) < (chipCount σ : ℤ) →
          (chipCount σ : ℤ) < 2 * (G.edgeFinset.card : ℤ) →
          G.chipPeriod σ = 2 :=
  Iff.rfl

/-! ### Dynamics, Laplacian Update, and Chip Conservation -/

section Dynamics

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Firing indicator at round `t` (`\eqref{eq:indicator}`): `F_t(v) = 1` when
`G.degree v ≤ G.chipStep^[t] σ v` and `0` otherwise. -/
theorem chipFireInd_round_eq_ite (σ : V → ℕ) (t : ℕ) (v : V) :
    G.chipFireInd (G.chipStep^[t] σ) v =
      if G.degree v ≤ G.chipStep^[t] σ v then 1 else 0 :=
  G.chipFireInd_def (G.chipStep^[t] σ) v

/-- Single-step Laplacian update along an orbit (`\eqref{eq:update}`):
`\sigma_{t+1} = \sigma_t - L F_t`. -/
theorem chipStep_iterate_succ_eq_sub_lapMatrix_mulVec [DecidableEq V] (σ : V → ℕ) (t : ℕ) :
    (fun v ↦ (G.chipStep^[t + 1] σ v : ℤ)) =
      (fun v ↦ (G.chipStep^[t] σ v : ℤ)) -
        G.lapMatrix ℤ *ᵥ (fun v ↦ (G.chipFireInd (G.chipStep^[t] σ) v : ℤ)) := by
  rw [Function.iterate_succ_apply']
  exact G.chipStep_eq_sub_lapMatrix_mulVec (G.chipStep^[t] σ)

/-- Single-step update decomposed into degree and adjacency matrices (`\eqref{eq:update}`):
`\sigma_{t+1} = \sigma_t - D F_t + A F_t`. -/
theorem chipStep_iterate_succ_eq_sub_degMatrix_add_adjMatrix [DecidableEq V] (σ : V → ℕ)
    (t : ℕ) :
    (fun v ↦ (G.chipStep^[t + 1] σ v : ℤ)) =
      (fun v ↦ (G.chipStep^[t] σ v : ℤ)) -
        G.degMatrix ℤ *ᵥ (fun v ↦ (G.chipFireInd (G.chipStep^[t] σ) v : ℤ)) +
        G.adjMatrix ℤ *ᵥ (fun v ↦ (G.chipFireInd (G.chipStep^[t] σ) v : ℤ)) := by
  rw [chipStep_iterate_succ_eq_sub_lapMatrix_mulVec]
  simp only [lapMatrix, Matrix.sub_mulVec]
  abel

/-- Total chip conservation from one round to the next (`|\sigma_{t+1}| = |\sigma_t|`). -/
theorem chipCount_chipStep_succ (σ : V → ℕ) (t : ℕ) :
    chipCount (G.chipStep^[t + 1] σ) = chipCount (G.chipStep^[t] σ) := by
  rw [Function.iterate_succ_apply', G.chipCount_chipStep]

/-- Telescoping Laplacian formula (`\eqref{eq:telescoping}`): `\sigma_t = \sigma - L u(t)`. -/
theorem chipStep_iterate_eq_sub_lapMatrix_mulVec_telescoped [DecidableEq V] (σ : V → ℕ) (t : ℕ) :
    (fun v ↦ (G.chipStep^[t] σ v : ℤ)) =
      (fun v ↦ (σ v : ℤ)) - G.lapMatrix ℤ *ᵥ (fun v ↦ (G.chipCumFire σ t v : ℤ)) :=
  G.chipStep_iterate_eq_sub_lapMatrix_mulVec σ t

end Dynamics

/-! ### Periodicity, Common Firing Count, and Non-Clumpiness -/

section PeriodicSetting

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Reduction to the periodic attractor: after `t₀ = G.chipPreperiod σ` steps, the configuration
is periodic with the same minimal period `G.chipPeriod σ` and activity `G.chipActivity σ`. -/
theorem periodic_portion_spec (hG : G.Connected) (σ : V → ℕ) :
    let τ := G.chipStep^[G.chipPreperiod σ] σ
    G.IsChipPeriodic τ ∧ G.chipPeriod τ = G.chipPeriod σ ∧
      G.chipActivity τ = G.chipActivity σ :=
  ⟨G.isChipPeriodic_chipStep_chipPreperiod σ, G.chipPeriod_chipStep_iterate σ _,
    chipActivity_chipStep_iterate hG σ _⟩

/-- Common firing count characterization (`\label{lem:common-count}`,
`\cite[Prop.~2.5]{Jiang2010}`): on a connected graph `G`, `U^T \sigma = \sigma` iff all
vertices fire equally often over `T` rounds. -/
theorem periodic_return_iff_forall_chipCumFire_eq (hG : G.Connected) (σ : V → ℕ) (T : ℕ) :
    G.chipStep^[T] σ = σ ↔ ∀ u v : V, G.chipCumFire σ T u = G.chipCumFire σ T v :=
  G.chipStep_iterate_eq_self_iff_forall_chipCumFire_eq hG σ T

/-- Common firing count `q = G.chipCommonFire σ` lies in `[0, G.chipPeriod σ]`. -/
theorem chipCommonFire_le_period (σ : V → ℕ) :
    G.chipCommonFire σ ≤ G.chipPeriod σ :=
  G.chipCommonFire_le_chipPeriod σ

/-- On a connected graph, along a periodic orbit every vertex `v` fires `G.chipCommonFire σ` times
per period `G.chipPeriod σ`. -/
theorem chipCumFire_period_eq_commonFire (hG : G.Connected) {σ : V → ℕ}
    (hper : G.IsChipPeriodic σ) (v : V) :
    G.chipCumFire σ (G.chipPeriod σ) v = G.chipCommonFire σ :=
  hper.chipCumFire_chipPeriod_eq hG v

/-- Non-clumpiness (`\label{thm:nonclumpy}`, `\cite[Theorem~6.2]{JiangScullyZhang2015}`):
no vertex in a periodic parallel chip-firing game has a firing sequence containing both `00` and
`11` as cyclic substrings. -/
theorem not_isChipClumpy_of_isPeriodic {σ : V → ℕ} (hper : G.IsChipPeriodic σ) (v : V) :
    ¬ G.IsChipClumpy σ (G.chipPeriod σ) v :=
  not_isChipClumpy_of_iterate_eq ((G.isChipPeriodic_iff σ).mp hper) v

/-- Non-clumpiness along the periodic portion `U^{t₀} \sigma`. -/
theorem not_isChipClumpy_periodic_portion (σ : V → ℕ) (v : V) :
    ¬ G.IsChipClumpy (G.chipStep^[G.chipPreperiod σ] σ) (G.chipPeriod σ) v :=
  G.not_isChipClumpy_attractor σ v

end PeriodicSetting

/-! ### Non-Abundance and Complementation Duality -/

section Complementation

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On a connected graph, any periodic configuration of a non-stabilizing game (`1 < T`) has no
abundant vertices (`\cite{KominersKominers2010}`). -/
theorem isChipNonAbundant_of_isPeriodic_of_one_lt_chipPeriod (hG : G.Connected) {σ : V → ℕ}
    (hper : G.IsChipPeriodic σ) (hT : 1 < G.chipPeriod σ) :
    G.IsChipNonAbundant σ := by
  have ha : G.chipActivity σ < 1 := by
    by_contra! hge
    have ha1 : G.chipActivity σ = 1 := le_antisymm (G.chipActivity_le_one σ) hge
    have hp1 : G.chipPeriod σ = 1 := hper.chipPeriod_eq_one_of_chipActivity_eq_one hG ha1
    omega
  exact hper.isChipNonAbundant_of_chipActivity_lt_one hG ha

/-- On a connected graph, the periodic portion of any non-stabilizing game (`1 < G.chipPeriod σ`)
is non-abundant. -/
theorem isChipNonAbundant_periodic_portion_of_one_lt_chipPeriod (hG : G.Connected) {σ : V → ℕ}
    (hT : 1 < G.chipPeriod σ) :
    G.IsChipNonAbundant (G.chipStep^[G.chipPreperiod σ] σ) := by
  have hper := G.isChipPeriodic_chipStep_chipPreperiod σ
  have hT' : 1 < G.chipPeriod (G.chipStep^[G.chipPreperiod σ] σ) := by
    rwa [G.chipPeriod_chipStep_iterate]
  exact isChipNonAbundant_of_isPeriodic_of_one_lt_chipPeriod hG hper hT'

/-- Sum of chip counts of a non-abundant configuration and its complement (`\eqref{eq:complement}`):
`|\sigma^c| + |\sigma| = 4 * |E| - |V|`. -/
theorem chipCount_complement_add {σ : V → ℕ} (hna : G.IsChipNonAbundant σ) :
    (chipCount (G.chipComplement σ) : ℤ) + (chipCount σ : ℤ) =
      4 * (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ) :=
  hna.chipCount_chipComplement_add

/-- Complement equivariance and firing flip (`\label{lem:comp}`, `\cite[Lemma~2.3]{Jiang2010}`):
for any non-abundant configuration `\sigma`, `U(\sigma^c) = (U \sigma)^c` and
`F^c_t(v) = 1 - F_t(v)`. -/
theorem chipStep_and_fire_complement {σ : V → ℕ} (hna : G.IsChipNonAbundant σ) (t : ℕ) (v : V) :
    G.chipStep (G.chipComplement σ) = G.chipComplement (G.chipStep σ) ∧
      G.chipFireInd (G.chipStep^[t] (G.chipComplement σ)) v =
        1 - G.chipFireInd (G.chipStep^[t] σ) v :=
  ⟨hna.chipStep_chipComplement, hna.chipFireInd_chipStep_iterate_chipComplement t v⟩

/-- Complementation preserves minimal period and reflects activity (`a(\sigma) = 1 - a(\sigma^c)`)
on connected graphs. -/
theorem chipPeriod_and_activity_complement (hG : G.Connected) {σ : V → ℕ}
    (hna : G.IsChipNonAbundant σ) :
    G.chipPeriod (G.chipComplement σ) = G.chipPeriod σ ∧
      G.chipActivity σ = 1 - G.chipActivity (G.chipComplement σ) := by
  refine ⟨hna.chipPeriod_chipComplement, ?_⟩
  rw [hna.chipActivity_chipComplement hG]
  ring

end Complementation

end Papers.arxiv_2608_04153
