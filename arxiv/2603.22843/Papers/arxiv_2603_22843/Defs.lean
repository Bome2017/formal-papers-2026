module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takumi Jimbo, Tomomi Matsui, "Approximating
   the Shapley Value of Minimum Cost Spanning Tree Games: An FPRAS for Saving Games",
   arXiv:2603.22843, https://arxiv.org/abs/2603.22843. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Cooperative.Basic
public import CslibFrontier.GameTheory.Cooperative.Nucleolus
public import CslibFrontier.GameTheory.Cooperative.ShapleyValue
public import Papers.arxiv_2603_22843.MST
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# MCST Games, Saving Games, Shapley Value, and Section 2 Results

This module formalizes Section 2 (`main.tex:361-614`) of Jimbo–Matsui (`arXiv:2603.22843`),
building directly on `Cslib.GameTheory.CostSharingGame`, `Cslib.GameTheory.CooperativeGame`,
`Cslib.GameTheory.shapleyValue`, `Cslib.GameTheory.orderPredecessors`, and
`Cslib.GameTheory.CooperativeGame.IsDummyAgent`.

## Main definitions

* `Papers.arxiv_2603_22843.IsNonnegWeight`: nonnegative edge weights on `K[N_r]`.
* `Papers.arxiv_2603_22843.IsZeroOneWeight`: `{0, 1}`-valued edge weights on `K[N_r]`.
* `Papers.arxiv_2603_22843.mcstGame`: the MCST cooperative cost game `(N, c)`.
* `Papers.arxiv_2603_22843.savingGame`: the saving game `(N, v)` associated with a cost game.
* `Papers.arxiv_2603_22843.mcstSavingGame`: the MCST-saving game associated with `mcstGame w`.
* `Papers.arxiv_2603_22843.marginalContribution`: marginal contribution `Merg(π, i)`.
* `Papers.arxiv_2603_22843.coopShapleyValue`: the Shapley value of a cooperative value game.
* `Papers.arxiv_2603_22843.IsNullPlayer`: null player in a cooperative value game (reusing
  `Cslib.GameTheory.CooperativeGame.IsDummyAgent`).
* `Papers.arxiv_2603_22843.IsDummyCostPlayer`: dummy player in a cooperative cost game
  (`c(S ∪ {i}) = c({i}) + c(S)` for all `i ∉ S`).

## Main results

* `Papers.arxiv_2603_22843.mcstSavingGame_val_nonneg`, `mcstSavingGame_superadditive`,
  `mcstSavingGame_monotone`: nonnegativity, superadditivity, and monotonicity of MCST-saving games.
* `Papers.arxiv_2603_22843.lemma_null_iff_shapley_eq_zero`: **Lemma 2.1**
  (`Lemma:Null=Shap0`, `main.tex:504-509`).
* `Papers.arxiv_2603_22843.remark_saving_null_iff_dummy` and
  `Papers.arxiv_2603_22843.remark_saving_shapley_add_cost_shapley`: **Remark 2.2**
  (`main.tex:575-594`).
* `Papers.arxiv_2603_22843.example_sec2_summary`: Section 2 illustrative 2-player example
  (`main.tex:548-570`).
-/

public section

namespace Papers.arxiv_2603_22843

open Cslib.GameTheory

/-! ### Edge-weight predicates on `K[N_r]` -/

/-- Edge weight function `w` on `K[N_r]` assigning nonnegative weights to all edges
`{u, v}` (`u ≠ v`) (`main.tex:373-376`). -/
def IsNonnegWeight {N : Type*} (w : Sym2 (Option N) → ℝ) : Prop :=
  ∀ e : Sym2 (Option N), ¬ e.IsDiag → 0 ≤ w e

/-- Characterization of `IsNonnegWeight`. -/
theorem isNonnegWeight_iff {N : Type*} {w : Sym2 (Option N) → ℝ} :
    IsNonnegWeight w ↔ ∀ e : Sym2 (Option N), ¬ e.IsDiag → 0 ≤ w e :=
  Iff.rfl

/-- Edge weight function `w` on `K[N_r]` with values in `{0, 1}` on all edges `{u, v}` (`u ≠ v`)
(`main.tex:377-381`). -/
def IsZeroOneWeight {N : Type*} (w : Sym2 (Option N) → ℝ) : Prop :=
  ∀ e : Sym2 (Option N), ¬ e.IsDiag → w e = 0 ∨ w e = 1

/-- Characterization of `IsZeroOneWeight`. -/
theorem isZeroOneWeight_iff {N : Type*} {w : Sym2 (Option N) → ℝ} :
    IsZeroOneWeight w ↔ ∀ e : Sym2 (Option N), ¬ e.IsDiag → w e = 0 ∨ w e = 1 :=
  Iff.rfl

/-- Every 0–1 edge weight function is nonnegative. -/
theorem IsZeroOneWeight.isNonnegWeight {N : Type*} {w : Sym2 (Option N) → ℝ}
    (hw : IsZeroOneWeight w) : IsNonnegWeight w := by
  intro e he
  rcases hw e he with h | h <;> linarith

/-- Every edge weight of a 0–1 weighted complete graph is at most `1`. -/
theorem IsZeroOneWeight.le_one {N : Type*} {w : Sym2 (Option N) → ℝ}
    (hw : IsZeroOneWeight w) {e : Sym2 (Option N)} (he : ¬ e.IsDiag) : w e ≤ 1 := by
  rcases hw e he with h | h <;> linarith

/-- Root-to-player edge weight is nonnegative under `IsNonnegWeight`. -/
theorem IsNonnegWeight.root {N : Type*} {w : Sym2 (Option N) → ℝ}
    (hw : IsNonnegWeight w) (i : N) : 0 ≤ w s(none, some i) :=
  hw s(none, some i) (by simp [Sym2.mk_isDiag_iff])

/-- Player-to-player edge weight is nonnegative under `IsNonnegWeight`. -/
theorem IsNonnegWeight.pair {N : Type*} {w : Sym2 (Option N) → ℝ}
    (hw : IsNonnegWeight w) {i j : N} (hij : i ≠ j) : 0 ≤ w s(some i, some j) :=
  hw s(some i, some j) (by simp [Sym2.mk_isDiag_iff, hij])

/-- Root-to-player edge weight lies in `{0, 1}` under `IsZeroOneWeight`. -/
theorem IsZeroOneWeight.root {N : Type*} {w : Sym2 (Option N) → ℝ}
    (hw : IsZeroOneWeight w) (i : N) : w s(none, some i) = 0 ∨ w s(none, some i) = 1 :=
  hw s(none, some i) (by simp [Sym2.mk_isDiag_iff])

/-- Player-to-player edge weight lies in `{0, 1}` under `IsZeroOneWeight`. -/
theorem IsZeroOneWeight.pair {N : Type*} {w : Sym2 (Option N) → ℝ}
    (hw : IsZeroOneWeight w) {i j : N} (hij : i ≠ j) :
    w s(some i, some j) = 0 ∨ w s(some i, some j) = 1 :=
  hw s(some i, some j) (by simp [Sym2.mk_isDiag_iff, hij])

/-! ### MCST games and saving games -/

/-- The **minimum cost spanning tree (MCST) game** `(N, c)` defined by a weighted complete graph
`⟨K[N_r], w⟩` (`main.tex:407-420`), represented as a `Cslib.GameTheory.CostSharingGame N`. -/
noncomputable def mcstGame {N : Type*} (w : Sym2 (Option N) → ℝ) : CostSharingGame N where
  cost S := mcstCost w S
  cost_empty := mcstCost_empty w

@[simp]
theorem mcstGame_cost {N : Type*} (w : Sym2 (Option N) → ℝ) (S : Finset N) :
    (mcstGame w).cost S = mcstCost w S := by
  rfl

/-- An MCST game with nonnegative edge weights has nonnegative coalition costs. -/
theorem mcstGame_isNonneg {N : Type*} {w : Sym2 (Option N) → ℝ}
    (hw : IsNonnegWeight w) : (mcstGame w).IsNonneg :=
  fun S => mcstCost_nonneg hw S

/-- Every MCST game is subadditive on disjoint coalitions (`main.tex:460-461`). -/
theorem mcstGame_isSubadditive {N : Type*} [DecidableEq N] (w : Sym2 (Option N) → ℝ) :
    (mcstGame w).IsSubadditive :=
  fun _ _ hdisj => mcstCost_subadditive w hdisj

/-- The **saving game** `(N, v)` associated with a cooperative cost game `(N, c)`
(`main.tex:422-430`), defined by `v(S) = ∑ i ∈ S, c({i}) - c(S)`. -/
def savingGame {N : Type*} (G : CostSharingGame N) : CooperativeGame N where
  val S := (∑ i ∈ S, G.cost {i}) - G.cost S
  val_empty := by simp

@[simp]
theorem savingGame_val {N : Type*} (G : CostSharingGame N) (S : Finset N) :
    (savingGame G).val S = (∑ i ∈ S, G.cost {i}) - G.cost S := by
  rfl

/-- Every singleton coalition has zero value in any saving game (`main.tex:441-442`). -/
theorem savingGame_val_singleton {N : Type*} (G : CostSharingGame N) (j : N) :
    (savingGame G).val {j} = 0 := by
  simp

/-- The **MCST-saving game** `(N, v)` associated with the MCST game `mcstGame w`
(`main.tex:431-440`). -/
noncomputable def mcstSavingGame {N : Type*} (w : Sym2 (Option N) → ℝ) : CooperativeGame N :=
  savingGame (mcstGame w)

/-- Explicit formula `v(S) = ∑ j ∈ S, w(r, j) - c(S)` for the MCST-saving game
(`main.tex:443-445`). -/
theorem mcstSavingGame_val_eq {N : Type*} (w : Sym2 (Option N) → ℝ) (S : Finset N) :
    (mcstSavingGame w).val S = (∑ j ∈ S, w s(none, some j)) - mcstCost w S := by
  simp [mcstSavingGame, mcstCost_singleton]

/-- Every singleton coalition has zero value in any MCST-saving game (`main.tex:441-442`). -/
@[simp]
theorem mcstSavingGame_val_singleton {N : Type*} (w : Sym2 (Option N) → ℝ) (j : N) :
    (mcstSavingGame w).val {j} = 0 :=
  savingGame_val_singleton (mcstGame w) j

/-- Nonnegativity of MCST-saving games (`main.tex:447-452`): `v(S) ≥ 0` for all `S ⊆ N`. -/
theorem mcstSavingGame_val_nonneg {N : Type*} (w : Sym2 (Option N) → ℝ) (S : Finset N) :
    0 ≤ (mcstSavingGame w).val S := by
  rw [mcstSavingGame_val_eq]
  linarith [mcstCost_le_sum_root w S]

/-- Superadditivity of MCST-saving games (`main.tex:453-461`): for disjoint coalitions `S, T`,
`v(S ∪ T) ≥ v(S) + v(T)`. -/
theorem mcstSavingGame_superadditive {N : Type*} [DecidableEq N] (w : Sym2 (Option N) → ℝ)
    {S T : Finset N} (hdisj : Disjoint S T) :
    (mcstSavingGame w).val S + (mcstSavingGame w).val T ≤ (mcstSavingGame w).val (S ∪ T) := by
  rw [mcstSavingGame_val_eq, mcstSavingGame_val_eq, mcstSavingGame_val_eq,
    Finset.sum_union hdisj]
  linarith [mcstCost_subadditive w hdisj]

/-- Monotonicity of MCST-saving games (`main.tex:462-467`): if `S ⊆ T`, then `v(S) ≤ v(T)`. -/
theorem mcstSavingGame_monotone {N : Type*} (w : Sym2 (Option N) → ℝ)
    {S T : Finset N} (hST : S ⊆ T) :
    (mcstSavingGame w).val S ≤ (mcstSavingGame w).val T := by
  classical
  have hdisj : Disjoint (T \ S) S := Finset.sdiff_disjoint
  have hunion : T \ S ∪ S = T := Finset.sdiff_union_of_subset hST
  have hsup := mcstSavingGame_superadditive w hdisj
  rw [hunion] at hsup
  linarith [mcstSavingGame_val_nonneg w (T \ S)]

/-- Every marginal contribution in an MCST-saving game is nonnegative. -/
theorem mcstSavingGame_marginal_nonneg {N : Type*} [DecidableEq N] (w : Sym2 (Option N) → ℝ)
    (S : Finset N) (i : N) :
    0 ≤ (mcstSavingGame w).val (insert i S) - (mcstSavingGame w).val S := by
  linarith [mcstSavingGame_monotone w (Finset.subset_insert i S)]

/-! ### Shapley value for cooperative value games and linearity -/

/-- Marginal contribution `Merg(π, i) = v(Prc(π, i) ∪ {i}) - v(Prc(π, i))` of player `i`
under player ordering `π : Fin (card N) ≃ N` (`main.tex:489-493`), reusing
`Cslib.GameTheory.orderPredecessors`. -/
def marginalContribution {N : Type*} [Fintype N] [DecidableEq N]
    (G : CooperativeGame N) (π : Fin (Fintype.card N) ≃ N) (i : N) : ℝ :=
  G.val (insert i (orderPredecessors π i)) - G.val (orderPredecessors π i)

/-- Explicit formula for `marginalContribution`. -/
theorem marginalContribution_eq {N : Type*} [Fintype N] [DecidableEq N]
    (G : CooperativeGame N) (π : Fin (Fintype.card N) ≃ N) (i : N) :
    marginalContribution G π i =
      G.val (insert i (orderPredecessors π i)) - G.val (orderPredecessors π i) := by
  rfl

/-- The **Shapley value** `ϕ_i` of a cooperative value game `(N, v)` (`main.tex:482-493`),
defined via `Cslib.GameTheory.shapleyValue` on the underlying characteristic function. -/
noncomputable def coopShapleyValue {N : Type*} [Fintype N] [DecidableEq N]
    (G : CooperativeGame N) (i : N) : ℝ :=
  shapleyValue ⟨G.val, G.val_empty⟩ i

/-- Subset-weight formula for `coopShapleyValue`. -/
theorem coopShapleyValue_eq_sum_powerset {N : Type*} [Fintype N] [DecidableEq N]
    (G : CooperativeGame N) (i : N) :
    coopShapleyValue G i =
      ∑ S ∈ (Finset.univ.erase i).powerset,
        shapleyWeight (Fintype.card N) S.card * (G.val (insert i S) - G.val S) :=
  shapleyValue_eq ⟨G.val, G.val_empty⟩ i

/-- Permutation-average formula `ϕ_i = (1 / n!) ∑_{π ∈ Π_N} Merg(π, i)` (`main.tex:486-493`),
obtained directly from `Cslib.GameTheory.shapleyValue_eq_permShapleyValue`. -/
theorem coopShapleyValue_eq_perm_avg {N : Type*} [Fintype N] [DecidableEq N]
    (G : CooperativeGame N) (i : N) :
    coopShapleyValue G i =
      ((Fintype.card N).factorial : ℝ)⁻¹ *
        ∑ π : Fin (Fintype.card N) ≃ N, marginalContribution G π i := by
  rw [coopShapleyValue, shapleyValue_eq_permShapleyValue, permShapleyValue_eq]
  rfl

/-- Scalar homogeneity of `Cslib.GameTheory.shapleyValue`. -/
theorem shapleyValue_smul {N : Type*} [Fintype N] [DecidableEq N]
    (c : ℝ) (G : CostSharingGame N) (i : N) :
    shapleyValue (c • G) i = c * shapleyValue G i := by
  simp only [shapleyValue_eq, CostSharingGame.smul_cost, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  ring

/-- Finite-sum linearity of `Cslib.GameTheory.shapleyValue`. -/
theorem shapleyValue_sum {N ι : Type*} [Fintype N] [DecidableEq N]
    (s : Finset ι) (f : ι → CostSharingGame N) (i : N) :
    shapleyValue (∑ k ∈ s, f k) i = ∑ k ∈ s, shapleyValue (f k) i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [shapleyValue_eq]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih]
    have hadd := shapleyValue_isAdditive (f k) (∑ j ∈ s, f j)
    exact congrFun hadd i

/-- Finite-linear-combination formula for `coopShapleyValue`. -/
theorem coopShapleyValue_eq_sum_smul {N ι : Type*} [Fintype N] [DecidableEq N]
    (G : CooperativeGame N) (s : Finset ι) (c : ι → ℝ) (f : ι → CooperativeGame N)
    (hval : ∀ S : Finset N, G.val S = ∑ k ∈ s, c k * (f k).val S) (i : N) :
    coopShapleyValue G i = ∑ k ∈ s, c k * coopShapleyValue (f k) i := by
  let G' : CostSharingGame N := ⟨G.val, G.val_empty⟩
  have hEq : G' = ∑ k ∈ s, c k • (⟨(f k).val, (f k).val_empty⟩ : CostSharingGame N) := by
    ext S
    simp [G', hval S]
  change shapleyValue G' i = _
  rw [hEq, shapleyValue_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact shapleyValue_smul (c k) ⟨(f k).val, (f k).val_empty⟩ i

/-- Every monotone cooperative game has nonnegative Shapley value. -/
theorem coopShapleyValue_nonneg_of_monotone {N : Type*} [Fintype N] [DecidableEq N]
    {G : CooperativeGame N} (hmono : ∀ ⦃S T : Finset N⦄, S ⊆ T → G.val S ≤ G.val T) (i : N) :
    0 ≤ coopShapleyValue G i := by
  rw [coopShapleyValue_eq_sum_powerset]
  refine Finset.sum_nonneg fun S _ => mul_nonneg (shapleyWeight_nonneg _ _) ?_
  linarith [hmono (Finset.subset_insert i S)]

/-- The Shapley value of any MCST-saving game is nonnegative (`main.tex:495-496`). -/
theorem mcstSavingGame_shapleyValue_nonneg {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) (i : N) :
    0 ≤ coopShapleyValue (mcstSavingGame w) i :=
  coopShapleyValue_nonneg_of_monotone (fun _ _ hST => mcstSavingGame_monotone w hST) i

/-! ### Null players, dummy players, Lemma 2.1, and Remark 2.2 -/

/-- A player `i ∈ N` is a **null player** in a cooperative value game `(N, v)` if
`v(S ∪ {i}) = v(S)` for all `S ⊆ N \ {i}` (`main.tex:499-502`), reusing
`Cslib.GameTheory.CooperativeGame.IsDummyAgent`. -/
abbrev IsNullPlayer {N : Type*} [DecidableEq N] (G : CooperativeGame N) (i : N) : Prop :=
  G.IsDummyAgent i

/-- Characterization of `IsNullPlayer`. -/
theorem isNullPlayer_iff {N : Type*} [DecidableEq N] {G : CooperativeGame N} {i : N} :
    IsNullPlayer G i ↔ ∀ S : Finset N, i ∉ S → G.val (insert i S) = G.val S :=
  Iff.rfl

/-- A player `i ∈ N` is a **dummy player** in a cooperative cost game `(N, c)` if
`c(S ∪ {i}) = c({i}) + c(S)` for all `S ⊆ N \ {i}` (`main.tex:581-587`, `main.tex:1868-1869`). -/
def IsDummyCostPlayer {N : Type*} [DecidableEq N] (G : CostSharingGame N) (i : N) : Prop :=
  ∀ S : Finset N, i ∉ S → G.cost (insert i S) = G.cost {i} + G.cost S

/-- Characterization of `IsDummyCostPlayer`. -/
theorem isDummyCostPlayer_iff {N : Type*} [DecidableEq N] {G : CostSharingGame N} {i : N} :
    IsDummyCostPlayer G i ↔ ∀ S : Finset N, i ∉ S → G.cost (insert i S) = G.cost {i} + G.cost S :=
  Iff.rfl

/-- In any monotone cooperative game, a player is a null player iff their Shapley value is `0`. -/
theorem isNullPlayer_iff_coopShapleyValue_eq_zero_of_monotone
    {N : Type*} [Fintype N] [DecidableEq N] {G : CooperativeGame N}
    (hmono : ∀ ⦃S T : Finset N⦄, S ⊆ T → G.val S ≤ G.val T) (i : N) :
    IsNullPlayer G i ↔ coopShapleyValue G i = 0 := by
  constructor
  · intro hnull
    exact shapleyValue_satisfiesDummy ⟨G.val, G.val_empty⟩ i hnull
  · intro hzero S hiS
    rw [coopShapleyValue_eq_sum_powerset] at hzero
    have hnonneg : ∀ T ∈ (Finset.univ.erase i).powerset,
        0 ≤ shapleyWeight (Fintype.card N) T.card * (G.val (insert i T) - G.val T) :=
      fun T _ => mul_nonneg (shapleyWeight_nonneg _ _)
        (by linarith [hmono (Finset.subset_insert i T)])
    have hSmem : S ∈ (Finset.univ.erase i).powerset := by
      rw [Finset.mem_powerset]
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun h => hiS (h ▸ hx), Finset.mem_univ x⟩
    have hterm : shapleyWeight (Fintype.card N) S.card * (G.val (insert i S) - G.val S) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero S hSmem
    have hwpos : 0 < shapleyWeight (Fintype.card N) S.card := by
      rw [shapleyWeight_eq]
      positivity
    rcases mul_eq_zero.mp hterm with hw0 | hdiff0
    · exact absurd hw0 hwpos.ne'
    · linarith

/-- **Lemma 2.1** (`Lemma:Null=Shap0`, `main.tex:504-509`): in an MCST-saving game, a player
`i ∈ N` is a null player if and only if their Shapley value is equal to zero (`ϕ_i = 0`). -/
theorem lemma_null_iff_shapley_eq_zero {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) (i : N) :
    IsNullPlayer (mcstSavingGame w) i ↔ coopShapleyValue (mcstSavingGame w) i = 0 :=
  isNullPlayer_iff_coopShapleyValue_eq_zero_of_monotone
    (fun _ _ hST => mcstSavingGame_monotone w hST) i

/-- **Remark 2.2 (1)** (`main.tex:581-587`): player `i` is a null player in the saving game
`savingGame G` if and only if `i` is a dummy player in the cost game `G`. -/
theorem remark_saving_null_iff_dummy {N : Type*} [DecidableEq N]
    (G : CostSharingGame N) (i : N) :
    IsNullPlayer (savingGame G) i ↔ IsDummyCostPlayer G i := by
  constructor <;> intro h S hiS
  · have hS := h S hiS
    simp only [savingGame_val, Finset.sum_insert hiS] at hS
    linarith
  · have hS := h S hiS
    simp only [savingGame_val, Finset.sum_insert hiS]
    linarith

/-- **Remark 2.2 (2)** (`main.tex:589-593`): the Shapley value `ϕ` of the saving game and the
Shapley value `φ` of the cost game satisfy `ϕ_i + φ_i = c({i})` for all `i ∈ N`. -/
theorem remark_saving_shapley_add_cost_shapley {N : Type*} [Fintype N] [DecidableEq N]
    (G : CostSharingGame N) (i : N) :
    coopShapleyValue (savingGame G) i + shapleyValue G i = G.cost {i} := by
  let SGame : CostSharingGame N := ⟨(savingGame G).val, (savingGame G).val_empty⟩
  let AddGame : CostSharingGame N :=
    ⟨fun S => ∑ j ∈ S, G.cost {j}, by simp⟩
  have hsum : SGame + G = AddGame := by
    ext S
    simp [SGame, AddGame, savingGame_val]
  have hadd : shapleyValue (SGame + G) i = shapleyValue SGame i + shapleyValue G i :=
    congrFun (shapleyValue_isAdditive SGame G) i
  have hAddVal : shapleyValue AddGame i = G.cost {i} := by
    rw [shapleyValue_eq_permShapleyValue, permShapleyValue_eq]
    have hmarg : ∀ π : Fin (Fintype.card N) ≃ N,
        AddGame.cost (insert i (orderPredecessors π i)) -
          AddGame.cost (orderPredecessors π i) = G.cost {i} := by
      intro π
      simp [AddGame, Finset.sum_insert (not_mem_orderPredecessors π i)]
    simp_rw [hmarg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : Fintype.card (Fin (Fintype.card N) ≃ N) = (Fintype.card N).factorial := by
      rw [Fintype.card_equiv (Fintype.equivFin N).symm, Fintype.card_fin]
    rw [hcard]
    have hpos : (0 : ℝ) < ((Fintype.card N).factorial : ℝ) := by positivity
    field_simp [hpos.ne']
  change shapleyValue SGame i + shapleyValue G i = G.cost {i}
  rw [← hadd, hsum, hAddVal]

/-- Explicit equivalence between null players in an MCST-saving game and dummy players in the
underlying MCST game (specialization of Remark 2.2 (1)). -/
theorem mcstSavingGame_null_iff_dummy {N : Type*} [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) (i : N) :
    IsNullPlayer (mcstSavingGame w) i ↔ IsDummyCostPlayer (mcstGame w) i :=
  remark_saving_null_iff_dummy (mcstGame w) i

/-- Explicit identity `ϕ_i + φ_i = w(r, i)` for MCST games and their MCST-saving games. -/
theorem mcstSavingGame_shapley_add_mcstGame_shapley {N : Type*} [Fintype N] [DecidableEq N]
    (w : Sym2 (Option N) → ℝ) (i : N) :
    coopShapleyValue (mcstSavingGame w) i + shapleyValue (mcstGame w) i = w s(none, some i) := by
  simpa [mcstSavingGame, mcstGame_cost, mcstCost_singleton] using
    remark_saving_shapley_add_cost_shapley (mcstGame w) i

/-! ### Section 2 illustrative 2-player example (`main.tex:548-570`) -/

/-- Edge weight function of the 2-player example (`main.tex:552-553`):
`w(r, 0) = 1`, `w(0, 1) = 2`, `w(r, 1) = 4`. -/
def exampleSec2Weight : Sym2 (Option (Fin 2)) → ℝ :=
  Sym2.lift ⟨fun u v =>
    match u, v with
    | none, some 0 => 1
    | some 0, none => 1
    | none, some 1 => 4
    | some 1, none => 4
    | some 0, some 1 => 2
    | some 1, some 0 => 2
    | _, _ => 0,
    by intro u v; cases u with
      | none => cases v with
        | none => rfl
        | some j => fin_cases j <;> rfl
      | some i => cases v with
        | none => fin_cases i <;> rfl
        | some j => fin_cases i <;> fin_cases j <;> rfl⟩

/-- Verification of the Section 2 2-player example (`main.tex:548-570`):
`c({0}) = 1`, `c({1}) = 4`, `c({0, 1}) = 3`, MCST Shapley value `(0, 3)` with player `0` not
null in `(N, c)`, saving values `v({0}) = v({1}) = 0`, `v({0, 1}) = 2`, and saving Shapley value
`(1, 1)`. -/
theorem example_sec2_summary :
    IsNonnegWeight exampleSec2Weight ∧
    mcstCost exampleSec2Weight {0} = 1 ∧
    mcstCost exampleSec2Weight {1} = 4 ∧
    mcstCost exampleSec2Weight {0, 1} = 3 ∧
    shapleyValue (mcstGame exampleSec2Weight) 0 = 0 ∧
    shapleyValue (mcstGame exampleSec2Weight) 1 = 3 ∧
    ¬ (mcstGame exampleSec2Weight).IsDummyAgent 0 ∧
    (mcstSavingGame exampleSec2Weight).val {0, 1} = 2 ∧
    coopShapleyValue (mcstSavingGame exampleSec2Weight) 0 = 1 ∧
    coopShapleyValue (mcstSavingGame exampleSec2Weight) 1 = 1 := by
  have hw_nonneg : IsNonnegWeight exampleSec2Weight := by
    intro e _
    induction e using Sym2.ind with
    | _ u v =>
      cases u with
      | none => cases v with
        | none => norm_num [exampleSec2Weight]
        | some j => fin_cases j <;> norm_num [exampleSec2Weight]
      | some i => cases v with
        | none => fin_cases i <;> norm_num [exampleSec2Weight]
        | some j => fin_cases i <;> fin_cases j <;> norm_num [exampleSec2Weight]
  have hw0 : exampleSec2Weight s(none, some 0) = 1 := rfl
  have hw1 : exampleSec2Weight s(none, some 1) = 4 := rfl
  have hc0 : mcstCost exampleSec2Weight {0} = 1 := by
    rw [mcstCost_singleton]; exact hw0
  have hc1 : mcstCost exampleSec2Weight {1} = 4 := by
    rw [mcstCost_singleton]; exact hw1
  have hc01 : mcstCost exampleSec2Weight {0, 1} = 3 := by
    rw [mcstCost_pair exampleSec2Weight (by decide : (0 : Fin 2) ≠ 1)]
    change min (1 + 4 : ℝ) (min (1 + 2) (4 + 2)) = 3
    norm_num
  have h10 : ({1, 0} : Finset (Fin 2)) = {0, 1} := by decide
  have her0 : (Finset.univ.erase (0 : Fin 2)).powerset = {∅, {1}} := by decide
  have her1 : (Finset.univ.erase (1 : Fin 2)).powerset = {∅, {0}} := by decide
  have hφ0 : shapleyValue (mcstGame exampleSec2Weight) 0 = 0 := by
    rw [shapleyValue_eq, her0, Finset.sum_pair (by decide : (∅ : Finset (Fin 2)) ≠ {1})]
    have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
    simp only [hcard, Finset.card_empty, Finset.card_singleton, shapleyWeight_eq,
      Finset.insert_empty, mcstGame_cost, mcstCost_empty, mcstCost_singleton, hw0, hc1, hc01]
    norm_num [Nat.factorial]
  have hφ1 : shapleyValue (mcstGame exampleSec2Weight) 1 = 3 := by
    rw [shapleyValue_eq, her1, Finset.sum_pair (by decide : (∅ : Finset (Fin 2)) ≠ {0})]
    have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
    simp only [hcard, Finset.card_empty, Finset.card_singleton, shapleyWeight_eq,
      Finset.insert_empty, h10, mcstGame_cost, mcstCost_empty, mcstCost_singleton, hw1, hc0, hc01]
    norm_num [Nat.factorial]
  have hnot_null : ¬ (mcstGame exampleSec2Weight).IsDummyAgent 0 := by
    intro h
    have h0 := h ∅ (Finset.notMem_empty 0)
    simp only [Finset.insert_empty, mcstGame_cost, mcstCost_empty, mcstCost_singleton, hw0] at h0
    norm_num at h0
  have hv01 : (mcstSavingGame exampleSec2Weight).val {0, 1} = 2 := by
    rw [mcstSavingGame_val_eq, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), hc01]
    change (1 + 4 : ℝ) - 3 = 2
    norm_num
  have hϕ0 : coopShapleyValue (mcstSavingGame exampleSec2Weight) 0 = 1 := by
    have := mcstSavingGame_shapley_add_mcstGame_shapley exampleSec2Weight 0
    rw [hφ0] at this
    change coopShapleyValue (mcstSavingGame exampleSec2Weight) 0 + 0 = 1 at this
    linarith
  have hϕ1 : coopShapleyValue (mcstSavingGame exampleSec2Weight) 1 = 1 := by
    have := mcstSavingGame_shapley_add_mcstGame_shapley exampleSec2Weight 1
    rw [hφ1] at this
    change coopShapleyValue (mcstSavingGame exampleSec2Weight) 1 + 3 = 4 at this
    linarith
  exact ⟨hw_nonneg, hc0, hc1, hc01, hφ0, hφ1, hnot_null, hv01, hϕ0, hϕ1⟩

end Papers.arxiv_2603_22843
