module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pahan Dewasurendra, Subhashini
   Jayawardhana, "Self-Bounding Regret Matching+ in Potential Games and Product-Simplex
   Optimization", arXiv:2608.17417, https://arxiv.org/abs/2608.17417. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Strategic.Nash
public import CslibFrontier.GameTheory.Strategic.Payoff
public import CslibFrontier.GameTheory.Strategic.Potential
public import Papers.arxiv_2608_17417.ProductSimplex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Basic

/-!
# Exact Potential Games, Constant Regret, and Summable Activation Gaps

This module formalizes the game-theoretic setup and the first two main results of Section 4
(`sec:potential`) of `arXiv:2608.17417`, building directly on `Cslib.GameTheory.PayoffGame`,
`Cslib.GameTheory.CostGame.IsExactPotential`, `Cslib.GameTheory.productWeight`, and
`Cslib.GameTheory.CostGame.IsMixedNash` from `CslibFrontier`:

* `IsExactPotentialGame`, `expectedPayoff`, `utilityVec`, `multilinearPotential`,
  `potentialRange`, `bestResponseGap`, `nashGap`, `IsEpsNash`.
* `multilinearPotential_update_sub` (`eq:potentialidentity`): exact unilateral mixed deviation
  identity `Φ(x_i', x_{-i}) - Φ(x_i, x_{-i}) = ⟨x_i' - x_i, u_i(x_{-i})⟩`.
* `potential_game_constant_regret` (**Theorem 6**, `thm:potentialregret`, Equations
  `eq:potentialregret` and `eq:potentiall1`): horizon-independent regret and `ℓ₂`/`ℓ₁` state
  bounds under alternating RM+ in finite exact potential games.
* `potential_game_summable_activation_gaps` (**Corollary 7**, `cor:activation`, Equation
  `eq:activation`): weighted and unweighted summability of squared activation best-response gaps,
  `O(T^{-1/2})` best-activation rate, and `γ_t → 0`.
-/

public section

namespace Papers.arxiv_2608_17417

open Finset Filter Cslib.GameTheory
open scoped Topology

section PotentialGameDef

variable {n : ℕ} {S : Fin n → Type*}

/-- `Φ` is an exact potential for a payoff game `G` iff `-Φ` is an exact potential for
`G.toCostGame` (`Cslib.GameTheory.CostGame.IsExactPotential`). -/
def IsExactPotentialGame (G : PayoffGame (Fin n) S) (Φ : (∀ i, S i) → ℝ) : Prop :=
  G.toCostGame.IsExactPotential (fun s ↦ -Φ s)

/-- Payoff-form characterization of an exact potential game:
`G.payoff i (update s i a) - G.payoff i s = Φ (update s i a) - Φ s`. -/
theorem isExactPotentialGame_iff {G : PayoffGame (Fin n) S} {Φ : (∀ i, S i) → ℝ} :
    IsExactPotentialGame G Φ ↔
      ∀ s i (a : S i), G.payoff i (Function.update s i a) - G.payoff i s =
        Φ (Function.update s i a) - Φ s := by
  unfold IsExactPotentialGame CostGame.IsExactPotential
  constructor <;> intro h s i a <;> have h' := h s i a <;>
    simp only [PayoffGame.toCostGame_cost] at h' ⊢ <;> linarith

end PotentialGameDef

section PotentialGameSetup

variable {n : ℕ} {S : Fin n → Type*} [∀ i, Fintype (S i)]

/-- Expected payoff `U_i(x) = E_{s ∼ x}[payoff_i(s)]`, defined as `-G.toCostGame.expectedCost x i`.
-/
def expectedPayoff (G : PayoffGame (Fin n) S) (x : ∀ i, S i → ℝ) (i : Fin n) : ℝ :=
  -G.toCostGame.expectedCost x i

/-- Sum formula for `expectedPayoff`. -/
theorem expectedPayoff_eq_sum (G : PayoffGame (Fin n) S) (x : ∀ i, S i → ℝ) (i : Fin n) :
    expectedPayoff G x i = ∑ s, productWeight x s * G.payoff i s := by
  unfold expectedPayoff
  rw [CostGame.expectedCost_def, ← sum_neg_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [PayoffGame.toCostGame_cost]
  ring

/-- Player `i`'s utility vector `u_i(x_{-i})`, defined as `-G.toCostGame.deviationCost x i`. -/
def utilityVec (G : PayoffGame (Fin n) S) (x : ∀ i, S i → ℝ) (i : Fin n) (a : S i) : ℝ :=
  -G.toCostGame.deviationCost x i a

/-- Sum formula for `utilityVec`. -/
theorem utilityVec_eq_sum (G : PayoffGame (Fin n) S) (x : ∀ i, S i → ℝ) (i : Fin n) (a : S i) :
    utilityVec G x i a = ∑ s, productWeight x s * G.payoff i (Function.update s i a) := by
  unfold utilityVec
  rw [CostGame.deviationCost_def, ← sum_neg_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [PayoffGame.toCostGame_cost]
  ring

/-- Averaging `utilityVec G x i` against `x i` yields `expectedPayoff G x i`. -/
theorem sum_mul_utilityVec_eq_expectedPayoff (G : PayoffGame (Fin n) S) (x : ∀ i, S i → ℝ)
    {i : Fin n} (hxi : ∑ a, x i a = 1) :
    ∑ a, x i a * utilityVec G x i a = expectedPayoff G x i := by
  unfold expectedPayoff utilityVec
  rw [← G.toCostGame.sum_mul_deviationCost_eq_expectedCost x hxi, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ ↦ by ring

/-- `utilityVec G x i` depends on `x i` only through its total mass. -/
theorem utilityVec_update_self (G : PayoffGame (Fin n) S) (x : ∀ i, S i → ℝ) {i : Fin n}
    {q : S i → ℝ} (hq : ∑ a, q a = ∑ a, x i a) (a : S i) :
    utilityVec G (Function.update x i q) i a = utilityVec G x i a := by
  unfold utilityVec
  rw [CostGame.deviationCost_update_self G.toCostGame x hq a]

/-- Multilinear extension `Φ(x) = E_{s ∼ x}[Φ(s)]` of a potential `Φ`. -/
def multilinearPotential (Φ : (∀ i, S i) → ℝ) (x : ∀ i, S i → ℝ) : ℝ :=
  ∑ s, productWeight x s * Φ s

/-- Sum formula for `multilinearPotential`. -/
theorem multilinearPotential_eq_sum (Φ : (∀ i, S i) → ℝ) (x : ∀ i, S i → ℝ) :
    multilinearPotential Φ x = ∑ s, productWeight x s * Φ s := by
  rfl

/-- Potential range `Δ_Φ = max_s Φ(s) - min_s Φ(s)` over all pure strategy profiles. -/
noncomputable def potentialRange [∀ i, Nonempty (S i)] (Φ : (∀ i, S i) → ℝ) : ℝ :=
  univ.sup' univ_nonempty Φ - univ.inf' univ_nonempty Φ

/-- `potentialRange Φ ≥ 0`. -/
theorem potentialRange_nonneg [∀ i, Nonempty (S i)] (Φ : (∀ i, S i) → ℝ) :
    0 ≤ potentialRange Φ := by
  obtain ⟨s⟩ := (inferInstance : Nonempty (∀ i, S i))
  have h1 : univ.inf' univ_nonempty Φ ≤ Φ s := inf'_le Φ (mem_univ s)
  have h2 : Φ s ≤ univ.sup' univ_nonempty Φ := le_sup' Φ (mem_univ s)
  unfold potentialRange
  linarith

/-- Formula for `potentialRange Φ` as `sup' Φ - inf' Φ` over pure profiles. -/
theorem potentialRange_eq_sup'_sub_inf' [∀ i, Nonempty (S i)] (Φ : (∀ i, S i) → ℝ) :
    potentialRange Φ =
      univ.sup' (univ_nonempty (α := ∀ i, S i)) Φ -
        univ.inf' (univ_nonempty (α := ∀ i, S i)) Φ := by
  rfl

/-- Any mixed profile satisfies `min_s Φ(s) ≤ multilinearPotential Φ x ≤ max_s Φ(s)`. -/
theorem multilinearPotential_bounds [∀ i, Nonempty (S i)] (Φ : (∀ i, S i) → ℝ)
    {x : ∀ i, S i → ℝ} (hx : ∀ i, IsMixedStrategy (x i)) :
    univ.inf' univ_nonempty Φ ≤ multilinearPotential Φ x ∧
      multilinearPotential Φ x ≤ univ.sup' univ_nonempty Φ := by
  have hsum1 : ∑ s, productWeight x s = 1 := sum_productWeight fun i ↦ (hx i).sum_eq_one
  have hnn : ∀ s, 0 ≤ productWeight x s := productWeight_nonneg fun i a ↦ (hx i).nonneg a
  constructor
  · calc univ.inf' univ_nonempty Φ
        = ∑ s, productWeight x s * univ.inf' univ_nonempty Φ := by rw [← sum_mul, hsum1, one_mul]
      _ ≤ ∑ s, productWeight x s * Φ s :=
          sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (inf'_le Φ (mem_univ s)) (hnn s)
  · calc ∑ s, productWeight x s * Φ s
        ≤ ∑ s, productWeight x s * univ.sup' univ_nonempty Φ :=
          sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (le_sup' Φ (mem_univ s)) (hnn s)
      _ = univ.sup' univ_nonempty Φ := by rw [← sum_mul, hsum1, one_mul]

/-- For any two mixed profiles `x, y`, `multilinearPotential Φ y - multilinearPotential Φ x ≤ Δ_Φ`.
-/
theorem multilinearPotential_sub_le_potentialRange [∀ i, Nonempty (S i)] (Φ : (∀ i, S i) → ℝ)
    {x y : ∀ i, S i → ℝ} (hx : ∀ i, IsMixedStrategy (x i)) (hy : ∀ i, IsMixedStrategy (y i)) :
    multilinearPotential Φ y - multilinearPotential Φ x ≤ potentialRange Φ := by
  have h1 := multilinearPotential_bounds Φ hx
  have h2 := multilinearPotential_bounds Φ hy
  unfold potentialRange
  linarith

/-- `potentialRange Φ` coincides with `sup_x Φ(x) - inf_x Φ(x)` over all mixed strategy profiles. -/
theorem potentialRange_eq_sSup_sub_sInf [∀ i, Nonempty (S i)] (Φ : (∀ i, S i) → ℝ) :
    potentialRange Φ =
      sSup (multilinearPotential Φ '' { x : ∀ i, S i → ℝ | ∀ i, IsMixedStrategy (x i) }) -
        sInf (multilinearPotential Φ '' { x : ∀ i, S i → ℝ | ∀ i, IsMixedStrategy (x i) }) := by
  classical
  obtain ⟨sMax, -, hsMax⟩ := exists_max_image univ Φ (univ_nonempty (α := ∀ i, S i))
  obtain ⟨sMin, -, hsMin⟩ := exists_min_image univ Φ (univ_nonempty (α := ∀ i, S i))
  have hsup_val : univ.sup' univ_nonempty Φ = Φ sMax :=
    le_antisymm (sup'_le _ _ fun s hs ↦ hsMax s hs) (le_sup' _ (mem_univ sMax))
  have hinf_val : univ.inf' univ_nonempty Φ = Φ sMin :=
    le_antisymm (inf'_le _ (mem_univ sMin)) (le_inf' _ _ fun s hs ↦ hsMin s hs)
  have heval_single : ∀ s : ∀ i, S i,
      multilinearPotential Φ (fun i ↦ Pi.single (s i) 1) = Φ s := by
    intro s
    rw [multilinearPotential_eq_sum]
    simp only [productWeight_single, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  have hsup : sSup (multilinearPotential Φ ''
      { x : ∀ i, S i → ℝ | ∀ i, IsMixedStrategy (x i) }) = univ.sup' univ_nonempty Φ := by
    refine IsGreatest.csSup_eq ⟨?_, ?_⟩
    · exact ⟨fun i ↦ Pi.single (sMax i) 1, fun i ↦ isMixedStrategy_single (sMax i),
        (heval_single sMax).trans hsup_val.symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (multilinearPotential_bounds Φ hx).2
  have hinf : sInf (multilinearPotential Φ ''
      { x : ∀ i, S i → ℝ | ∀ i, IsMixedStrategy (x i) }) = univ.inf' univ_nonempty Φ := by
    refine IsLeast.csInf_eq ⟨?_, ?_⟩
    · exact ⟨fun i ↦ Pi.single (sMin i) 1, fun i ↦ isMixedStrategy_single (sMin i),
        (heval_single sMin).trans hinf_val.symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (multilinearPotential_bounds Φ hx).1
  rw [potentialRange, hsup, hinf]

/-- **Equation `eq:potentialidentity`**: in an exact potential game `(G, Φ)`, every unilateral
mixed deviation changes the multilinear potential by `⟨x_i' - x_i, u_i(x_{-i})⟩`. -/
theorem multilinearPotential_update_sub {G : PayoffGame (Fin n) S} {Φ : (∀ i, S i) → ℝ}
    (hΦ : IsExactPotentialGame G Φ) {x : ∀ i, S i → ℝ} (hx : ∀ j, IsMixedStrategy (x j))
    (i : Fin n) {q : S i → ℝ} (hq : IsMixedStrategy q) :
    multilinearPotential Φ (Function.update x i q) - multilinearPotential Φ x =
      ∑ a, (q a - x i a) * utilityVec G x i a := by
  let ΦGame : CostGame (Fin n) S := ⟨fun _ s ↦ Φ s⟩
  have hmass : ∑ b, q b = ∑ b, x i b := by rw [hq.sum_eq_one, (hx i).sum_eq_one]
  have hupd_eq : ∀ a : S i,
      ∑ s, productWeight (Function.update x i q) s * Φ (Function.update s i a) =
        ∑ s, productWeight x s * Φ (Function.update s i a) := fun a ↦ by
    have hdev := CostGame.deviationCost_update_self ΦGame x hmass a
    simpa only [CostGame.deviationCost_def, ΦGame] using hdev
  have hΦ_new : multilinearPotential Φ (Function.update x i q) =
      ∑ a, q a * ∑ s, productWeight x s * Φ (Function.update s i a) := by
    rw [multilinearPotential_eq_sum]
    have hres := sum_mul_sum_productWeight_update (Function.update x i q)
      (i := i) (by rw [Function.update_self]; exact hq.sum_eq_one) Φ
    rw [← hres]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [Function.update_self, hupd_eq a]
  have hΦ_old : multilinearPotential Φ x =
      ∑ a, x i a * ∑ s, productWeight x s * Φ (Function.update s i a) := by
    rw [multilinearPotential_eq_sum]
    exact (sum_mul_sum_productWeight_update x (hx i).sum_eq_one Φ).symm
  have hshift : ∀ a : S i,
      ∑ s, productWeight x s * Φ (Function.update s i a) =
        utilityVec G x i a + (multilinearPotential Φ x - expectedPayoff G x i) := by
    intro a
    rw [utilityVec_eq_sum, multilinearPotential_eq_sum, expectedPayoff_eq_sum]
    have hdiff : ∑ s, productWeight x s * (Φ (Function.update s i a) - Φ s) =
        ∑ s, productWeight x s * (G.payoff i (Function.update s i a) - G.payoff i s) :=
      sum_congr rfl fun s _ ↦ by rw [(isExactPotentialGame_iff.1 hΦ) s i a]
    simp only [mul_sub, sum_sub_distrib] at hdiff
    linarith
  have hsum_zero : ∑ a, (q a - x i a) = 0 := by
    rw [sum_sub_distrib, hq.sum_eq_one, (hx i).sum_eq_one, sub_self]
  rw [hΦ_new, hΦ_old, ← sum_sub_distrib]
  calc ∑ a, (q a * ∑ s, productWeight x s * Φ (Function.update s i a) -
          x i a * ∑ s, productWeight x s * Φ (Function.update s i a))
      = ∑ a, (q a - x i a) *
          (utilityVec G x i a + (multilinearPotential Φ x - expectedPayoff G x i)) :=
        sum_congr rfl fun a _ ↦ by rw [← sub_mul, hshift a]
    _ = (∑ a, (q a - x i a) * utilityVec G x i a) +
          (∑ a, (q a - x i a)) * (multilinearPotential Φ x - expectedPayoff G x i) := by
        simp only [mul_add, sum_add_distrib, ← sum_mul]
    _ = ∑ a, (q a - x i a) * utilityVec G x i a := by rw [hsum_zero, zero_mul, add_zero]

/-- Player `i`'s best-response gap `BRGap_i(x) = max_a u_i(x_{-i})[a] - U_i(x)`. -/
noncomputable def bestResponseGap (G : PayoffGame (Fin n) S) (i : Fin n)
    (x : ∀ j, S j → ℝ) : ℝ :=
  simplexGapOfUtility (x i) (utilityVec G x i)

/-- Formula for `bestResponseGap` via `simplexGapOfUtility`. -/
theorem bestResponseGap_eq (G : PayoffGame (Fin n) S) (i : Fin n) (x : ∀ j, S j → ℝ) :
    bestResponseGap G i x = simplexGapOfUtility (x i) (utilityVec G x i) := by
  rfl

/-- `bestResponseGap G i x ≥ 0` whenever `x i` is a mixed strategy. -/
theorem bestResponseGap_nonneg (G : PayoffGame (Fin n) S) (i : Fin n) {x : ∀ j, S j → ℝ}
    (hxi : IsMixedStrategy (x i)) : 0 ≤ bestResponseGap G i x :=
  simplexGapOfUtility_nonneg hxi (utilityVec G x i)

/-- Best-response gap characterization `BRGap_i(x) = sup_{y_i ∈ Δ} U_i(y_i, x_{-i}) - U_i(x)`. -/
theorem bestResponseGap_eq_sSup [∀ i, Nonempty (S i)] (G : PayoffGame (Fin n) S) (i : Fin n)
    {x : ∀ j, S j → ℝ} (hx : ∀ j, IsMixedStrategy (x j)) :
    bestResponseGap G i x =
      sSup ((fun y : S i → ℝ ↦ expectedPayoff G (Function.update x i y) i -
        expectedPayoff G x i) '' { y : S i → ℝ | IsMixedStrategy y }) := by
  classical
  obtain ⟨a₀, -, ha₀⟩ := exists_max_image univ (utilityVec G x i) univ_nonempty
  have hsup : univ.sup' univ_nonempty (utilityVec G x i) = utilityVec G x i a₀ :=
    le_antisymm (sup'_le _ _ fun a ha ↦ ha₀ a ha) (le_sup' _ (mem_univ a₀))
  have hbr : bestResponseGap G i x = utilityVec G x i a₀ - expectedPayoff G x i := by
    rw [bestResponseGap_eq, simplexGapOfUtility_eq_sup'_sub, hsup,
      sum_mul_utilityVec_eq_expectedPayoff G x (hx i).sum_eq_one]
  have heval : ∀ y : S i → ℝ, IsMixedStrategy y →
      expectedPayoff G (Function.update x i y) i = ∑ a, y a * utilityVec G x i a := by
    intro y hy
    rw [← sum_mul_utilityVec_eq_expectedPayoff G (Function.update x i y)
      (by rw [Function.update_self]; exact hy.sum_eq_one)]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [Function.update_self,
      utilityVec_update_self G x (by rw [hy.sum_eq_one, (hx i).sum_eq_one]) a]
  symm
  refine IsGreatest.csSup_eq ⟨?_, ?_⟩
  · refine ⟨Pi.single a₀ 1, isMixedStrategy_single a₀, ?_⟩
    dsimp only
    rw [heval _ (isMixedStrategy_single a₀), hbr]
    have hsingle : ∑ a, (Pi.single a₀ (1 : ℝ) : S i → ℝ) a * utilityVec G x i a =
        utilityVec G x i a₀ := by
      rw [sum_eq_single a₀]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro h; exact absurd (mem_univ a₀) h
    rw [hsingle]
  · rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [heval y hy, hbr]
    have hle : ∑ a, y a * utilityVec G x i a ≤ utilityVec G x i a₀ :=
      hy.dotProduct_le_of_forall_le fun a ↦ ha₀ a (mem_univ a)
    linarith

/-- The Nash gap `max_i BRGap_i(x)` of a mixed strategy profile `x`. -/
noncomputable def nashGap [NeZero n] (G : PayoffGame (Fin n) S) (x : ∀ j, S j → ℝ) : ℝ :=
  univ.sup' (univ_nonempty (α := Fin n)) fun i ↦ bestResponseGap G i x

/-- `nashGap G x ≥ 0` for any mixed profile `x`. -/
theorem nashGap_nonneg [NeZero n] (G : PayoffGame (Fin n) S) {x : ∀ j, S j → ℝ}
    (hx : ∀ i, IsMixedStrategy (x i)) : 0 ≤ nashGap G x := by
  let i0 : Fin n := ⟨0, NeZero.pos n⟩
  exact (bestResponseGap_nonneg G i0 (hx i0)).trans
    (le_sup' (fun i : Fin n ↦ bestResponseGap G i x) (mem_univ i0))

/-- `nashGap G x ≤ B` iff `bestResponseGap G i x ≤ B` for every player `i`. -/
theorem nashGap_le_iff [NeZero n] {G : PayoffGame (Fin n) S} {x : ∀ j, S j → ℝ} {B : ℝ} :
    nashGap G x ≤ B ↔ ∀ i, bestResponseGap G i x ≤ B := by
  unfold nashGap
  exact ⟨fun h i ↦ (le_sup' (fun j : Fin n ↦ bestResponseGap G j x) (mem_univ i)).trans h,
    fun h ↦ sup'_le _ _ fun i _ ↦ h i⟩

/-- A profile `x` is an `ε`-Nash equilibrium if every player uses a mixed strategy and has
best-response gap at most `ε`. -/
def IsEpsNash (G : PayoffGame (Fin n) S) (ε : ℝ) (x : ∀ j, S j → ℝ) : Prop :=
  (∀ i, IsMixedStrategy (x i)) ∧ ∀ i, bestResponseGap G i x ≤ ε

/-- Characterization of `IsEpsNash`. -/
theorem isEpsNash_iff {G : PayoffGame (Fin n) S} {ε : ℝ} {x : ∀ j, S j → ℝ} :
    IsEpsNash G ε x ↔ (∀ i, IsMixedStrategy (x i)) ∧ ∀ i, bestResponseGap G i x ≤ ε :=
  Iff.rfl

/-- Bridge to `CslibFrontier`: `0`-Nash equilibria of `G` are precisely mixed Nash equilibria of
`G.toCostGame` (`Cslib.GameTheory.CostGame.IsMixedNash`). -/
theorem isEpsNash_zero_iff [∀ i, Nonempty (S i)] {G : PayoffGame (Fin n) S}
    {x : ∀ j, S j → ℝ} :
    IsEpsNash G 0 x ↔ G.toCostGame.IsMixedNash x := by
  constructor
  · rintro ⟨hx, hgap⟩
    refine ⟨hx, fun i a ↦ ?_⟩
    have hi := hgap i
    rw [bestResponseGap_eq, simplexGapOfUtility_eq_sup'_sub,
      sum_mul_utilityVec_eq_expectedPayoff G x (hx i).sum_eq_one] at hi
    have ha : utilityVec G x i a ≤ univ.sup' univ_nonempty (utilityVec G x i) :=
      le_sup' (utilityVec G x i) (mem_univ a)
    have hle : utilityVec G x i a ≤ expectedPayoff G x i := by linarith
    unfold utilityVec expectedPayoff at hle
    linarith
  · rintro ⟨hx, hne⟩
    refine ⟨hx, fun i ↦ ?_⟩
    rw [bestResponseGap_eq, simplexGapOfUtility_eq_sup'_sub,
      sum_mul_utilityVec_eq_expectedPayoff G x (hx i).sum_eq_one]
    have hsup : univ.sup' univ_nonempty (utilityVec G x i) ≤ expectedPayoff G x i := by
      refine sup'_le _ _ fun a _ ↦ ?_
      have ha := hne i a
      unfold utilityVec expectedPayoff
      linarith
    linarith

end PotentialGameSetup

section AlternatingRMPlus

variable {n : ℕ} [NeZero n] {S : Fin n → Type*} [∀ i, Fintype (S i)]

/-- Activation-indexed alternating cyclic RM+ in a payoff game `G`:
at activation `t`, player `i = activeBlock n t` observes `utilityVec G x i` and executes one RM+
update while other players remain fixed. End of cycle `k` is activation `k * n`. -/
noncomputable def altRMPlusIter (G : PayoffGame (Fin n) S) (r₀ x₀ : ∀ i, S i → ℝ) :
    ℕ → (∀ i, S i → ℝ) × (∀ i, S i → ℝ)
  | 0 => (r₀, x₀)
  | t + 1 =>
    let p := altRMPlusIter G r₀ x₀ t
    let i := activeBlock n t
    let u := utilityVec G p.2 i
    (Function.update p.1 i (rmPlusNextState (p.1 i) (p.2 i) u),
      Function.update p.2 i (rmPlusNextStrategy (p.1 i) (p.2 i) u))

/-- Regret states at activation `t` of alternating RM+. -/
noncomputable def altRMPlusState (G : PayoffGame (Fin n) S) (r₀ x₀ : ∀ i, S i → ℝ)
    (t : ℕ) : ∀ i, S i → ℝ :=
  (altRMPlusIter G r₀ x₀ t).1

/-- Mixed strategy profile at activation `t` of alternating RM+. -/
noncomputable def altRMPlusProfile (G : PayoffGame (Fin n) S) (r₀ x₀ : ∀ i, S i → ℝ)
    (t : ℕ) : ∀ i, S i → ℝ :=
  (altRMPlusIter G r₀ x₀ t).2

/-- Utility vector observed by player `i` at its `k`-th activation (cycle `k`, activation
`k * n + i`). -/
noncomputable def altRMPlusPlayerUtility (G : PayoffGame (Fin n) S) (r₀ x₀ : ∀ i, S i → ℝ)
    (i : Fin n) (k : ℕ) : S i → ℝ :=
  utilityVec G (altRMPlusProfile G r₀ x₀ (k * n + i.val)) i

/-- Formula for `altRMPlusPlayerUtility`. -/
theorem altRMPlusPlayerUtility_eq (G : PayoffGame (Fin n) S) (r₀ x₀ : ∀ i, S i → ℝ)
    (i : Fin n) (k : ℕ) :
    altRMPlusPlayerUtility G r₀ x₀ i k =
      utilityVec G (altRMPlusProfile G r₀ x₀ (k * n + i.val)) i := by
  rfl

/-- Activation-time best-response gap `γ_t = BRGap_{i_t}(x^t)` (Corollary 7). -/
noncomputable def altRMPlusActivationGap (G : PayoffGame (Fin n) S) (r₀ x₀ : ∀ i, S i → ℝ)
    (t : ℕ) : ℝ :=
  bestResponseGap G (activeBlock n t) (altRMPlusProfile G r₀ x₀ t)

/-- Initial state of `altRMPlusState`. -/
@[simp]
theorem altRMPlusState_zero (G : PayoffGame (Fin n) S) (r₀ x₀ : ∀ i, S i → ℝ) :
    altRMPlusState G r₀ x₀ 0 = r₀ := by rfl

/-- Initial profile of `altRMPlusProfile`. -/
@[simp]
theorem altRMPlusProfile_zero (G : PayoffGame (Fin n) S) (r₀ x₀ : ∀ i, S i → ℝ) :
    altRMPlusProfile G r₀ x₀ 0 = x₀ := by rfl

/-- Non-active players do not move at activation `t`. -/
theorem altRMPlus_unchanged_of_ne (G : PayoffGame (Fin n) S) (r₀ x₀ : ∀ i, S i → ℝ)
    (t : ℕ) {j : Fin n} (hj : j ≠ activeBlock n t) :
    altRMPlusState G r₀ x₀ (t + 1) j = altRMPlusState G r₀ x₀ t j ∧
      altRMPlusProfile G r₀ x₀ (t + 1) j = altRMPlusProfile G r₀ x₀ t j :=
  ⟨Function.update_of_ne hj _ _, Function.update_of_ne hj _ _⟩

/-- Active player `i = activeBlock n t` executes one RM+ step at activation `t`. -/
theorem altRMPlus_active_step (G : PayoffGame (Fin n) S) (r₀ x₀ : ∀ i, S i → ℝ) (t : ℕ) :
    let i := activeBlock n t
    let u := utilityVec G (altRMPlusProfile G r₀ x₀ t) i
    altRMPlusState G r₀ x₀ (t + 1) i =
        rmPlusNextState (altRMPlusState G r₀ x₀ t i) (altRMPlusProfile G r₀ x₀ t i) u ∧
      altRMPlusProfile G r₀ x₀ (t + 1) i =
        rmPlusNextStrategy (altRMPlusState G r₀ x₀ t i) (altRMPlusProfile G r₀ x₀ t i) u :=
  ⟨Function.update_self _ _ _, Function.update_self _ _ _⟩

/-- Every player maintains a consistent RM+ state at every activation `t`. -/
theorem isConsistentRegretState_altRMPlus (G : PayoffGame (Fin n) S) {r₀ x₀ : ∀ i, S i → ℝ}
    (h₀ : ∀ i, IsConsistentRegretState (r₀ i) (x₀ i)) (t : ℕ) (i : Fin n) :
    IsConsistentRegretState (altRMPlusState G r₀ x₀ t i) (altRMPlusProfile G r₀ x₀ t i) := by
  induction t generalizing i with
  | zero => exact h₀ i
  | succ t ih =>
    by_cases hact : i = activeBlock n t
    · subst hact
      have hstep := altRMPlus_active_step G r₀ x₀ t
      rw [hstep.1, hstep.2]
      exact isConsistentRegretState_next (ih _) _
    · have hunc := altRMPlus_unchanged_of_ne G r₀ x₀ t hact
      rw [hunc.1, hunc.2]
      exact ih i

/-- Before player `i` activates in cycle `k` (`j ≤ i`), player `i` has not moved since `k * n`. -/
theorem altRMPlus_eq_start_of_le (G : PayoffGame (Fin n) S) (r₀ x₀ : ∀ i, S i → ℝ)
    (k : ℕ) (i : Fin n) {j : ℕ} (hj : j ≤ i.val) :
    altRMPlusState G r₀ x₀ (k * n + j) i = altRMPlusState G r₀ x₀ (k * n) i ∧
      altRMPlusProfile G r₀ x₀ (k * n + j) i = altRMPlusProfile G r₀ x₀ (k * n) i := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hlt : j < n := lt_of_lt_of_le (by omega) i.isLt.le
    have hne : i ≠ activeBlock n (k * n + j) := by
      intro heq
      have hab : activeBlock n (k * n + j) = ⟨j, hlt⟩ := activeBlock_mul_add k ⟨j, hlt⟩
      rw [hab] at heq
      have hval := congrArg Fin.val heq
      simp only at hval
      omega
    have hunc := altRMPlus_unchanged_of_ne G r₀ x₀ (k * n + j) hne
    have hprev := ih (by omega)
    exact ⟨by rw [← Nat.add_assoc, hunc.1, hprev.1], by rw [← Nat.add_assoc, hunc.2, hprev.2]⟩

/-- After player `i` activates in cycle `k` (`i < j ≤ n`), player `i` stays at its post-update
state `k * n + i + 1` through the end of cycle `k`. -/
theorem altRMPlus_eq_post_of_gt (G : PayoffGame (Fin n) S) (r₀ x₀ : ∀ i, S i → ℝ)
    (k : ℕ) (i : Fin n) {j : ℕ} (hgt : i.val < j) (hle : j ≤ n) :
    altRMPlusState G r₀ x₀ (k * n + j) i = altRMPlusState G r₀ x₀ (k * n + i.val + 1) i ∧
      altRMPlusProfile G r₀ x₀ (k * n + j) i =
        altRMPlusProfile G r₀ x₀ (k * n + i.val + 1) i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hgt
  clear hgt
  induction d with
  | zero => simp [Nat.add_assoc]
  | succ d ih =>
    have hlt : d + i.val + 1 < n := by omega
    have hne : i ≠ activeBlock n (k * n + (d + i.val + 1)) := by
      intro heq
      have hab : activeBlock n (k * n + (d + i.val + 1)) = ⟨d + i.val + 1, hlt⟩ :=
        activeBlock_mul_add k ⟨d + i.val + 1, hlt⟩
      rw [hab] at heq
      have hval := congrArg Fin.val heq
      simp only at hval
      omega
    have hunc := altRMPlus_unchanged_of_ne G r₀ x₀ (k * n + (d + i.val + 1)) hne
    have hprev := ih (by omega)
    have hassoc : k * n + (d + 1 + (i.val + 1)) = k * n + (d + i.val + 1) + 1 := by omega
    rw [hassoc]
    have hprev_eq : d + (i.val + 1) = d + i.val + 1 := by omega
    rw [hprev_eq] at hprev
    exact ⟨hunc.1.trans hprev.1, hunc.2.trans hprev.2⟩

/-- Cycle-to-cycle transition of player `i` in alternating RM+. -/
theorem altRMPlus_cycle_transition (G : PayoffGame (Fin n) S) (r₀ x₀ : ∀ i, S i → ℝ)
    (k : ℕ) (i : Fin n) :
    altRMPlusState G r₀ x₀ ((k + 1) * n) i =
        rmPlusNextState (altRMPlusState G r₀ x₀ (k * n) i)
          (altRMPlusProfile G r₀ x₀ (k * n) i) (altRMPlusPlayerUtility G r₀ x₀ i k) ∧
      altRMPlusProfile G r₀ x₀ ((k + 1) * n) i =
        rmPlusNextStrategy (altRMPlusState G r₀ x₀ (k * n) i)
          (altRMPlusProfile G r₀ x₀ (k * n) i) (altRMPlusPlayerUtility G r₀ x₀ i k) := by
  have hpre := altRMPlus_eq_start_of_le G r₀ x₀ k i le_rfl
  have hpost := altRMPlus_eq_post_of_gt G r₀ x₀ k i i.isLt le_rfl
  have hact := altRMPlus_active_step G r₀ x₀ (k * n + i.val)
  have hab : activeBlock n (k * n + i.val) = i := activeBlock_mul_add k i
  rw [hab] at hact
  rw [Nat.succ_mul, hpost.1, hpost.2, hact.1, hact.2, hpre.1, hpre.2]
  exact ⟨rfl, rfl⟩

/-- Player `i`'s cycle-end trajectory matches `rmPlusState`/`rmPlusStrategy` driven by
`altRMPlusPlayerUtility G r₀ x₀ i`. -/
theorem altRMPlus_eq_rmPlus (G : PayoffGame (Fin n) S) (r₀ x₀ : ∀ i, S i → ℝ)
    (i : Fin n) (k : ℕ) :
    altRMPlusState G r₀ x₀ (k * n) i =
        rmPlusState (altRMPlusPlayerUtility G r₀ x₀ i) (r₀ i) (x₀ i) k ∧
      altRMPlusProfile G r₀ x₀ (k * n) i =
        rmPlusStrategy (altRMPlusPlayerUtility G r₀ x₀ i) (r₀ i) (x₀ i) k := by
  induction k with
  | zero =>
    simp [rmPlusState_zero, rmPlusStrategy_zero]
  | succ k ih =>
    have htrans := altRMPlus_cycle_transition G r₀ x₀ k i
    rw [htrans.1, htrans.2, ih.1, ih.2, rmPlusState_succ, rmPlusStrategy_succ]
    exact ⟨rfl, rfl⟩

/-- Monotonicity of player `i`'s Euclidean state norm across cycles. -/
theorem altRMPlus_l2Norm_mono (G : PayoffGame (Fin n) S) {r₀ x₀ : ∀ i, S i → ℝ}
    (h₀ : ∀ i, IsConsistentRegretState (r₀ i) (x₀ i)) (i : Fin n) :
    Monotone (fun k ↦ l2Norm (altRMPlusState G r₀ x₀ (k * n) i)) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [(altRMPlus_cycle_transition G r₀ x₀ k i).1]
  exact rmPlus_l2Norm_le_next (isConsistentRegretState_altRMPlus G h₀ (k * n) i) _

/-- At every activation `t`, the potential increase equals the active player's forward gain `D_t`
(and is therefore nonnegative). -/
theorem altRMPlus_potential_step {G : PayoffGame (Fin n) S} {Φ : (∀ i, S i) → ℝ}
    (hΦ : IsExactPotentialGame G Φ) {r₀ x₀ : ∀ i, S i → ℝ}
    (h₀ : ∀ i, IsConsistentRegretState (r₀ i) (x₀ i)) (t : ℕ) :
    let i := activeBlock n t
    let u := utilityVec G (altRMPlusProfile G r₀ x₀ t) i
    multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (t + 1)) -
        multilinearPotential Φ (altRMPlusProfile G r₀ x₀ t) =
      rmPlusForwardGain (altRMPlusState G r₀ x₀ t i) (altRMPlusProfile G r₀ x₀ t i) u ∧
    0 ≤ multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (t + 1)) -
        multilinearPotential Φ (altRMPlusProfile G r₀ x₀ t) := by
  intro i u
  have hx : ∀ j, IsMixedStrategy (altRMPlusProfile G r₀ x₀ t j) :=
    fun j ↦ (isConsistentRegretState_altRMPlus G h₀ t j).isMixedStrategy
  have hcons := isConsistentRegretState_altRMPlus G h₀ t i
  have hnext_mix := isMixedStrategy_rmPlusNextStrategy (altRMPlusState G r₀ x₀ t i)
    hcons.isMixedStrategy u
  have hprof : altRMPlusProfile G r₀ x₀ (t + 1) =
      Function.update (altRMPlusProfile G r₀ x₀ t) i
        (rmPlusNextStrategy (altRMPlusState G r₀ x₀ t i) (altRMPlusProfile G r₀ x₀ t i) u) := by
    funext j
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact (altRMPlus_active_step G r₀ x₀ t).2
    · rw [Function.update_of_ne hj]
      exact (altRMPlus_unchanged_of_ne G r₀ x₀ t hj).2
  have hid : multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (t + 1)) -
      multilinearPotential Φ (altRMPlusProfile G r₀ x₀ t) =
      rmPlusForwardGain (altRMPlusState G r₀ x₀ t i) (altRMPlusProfile G r₀ x₀ t i) u := by
    rw [hprof, multilinearPotential_update_sub hΦ hx i hnext_mix, rmPlusForwardGain_eq_sum]
  exact ⟨hid, hid ▸ rmPlus_forwardGain_nonneg hcons u⟩

end AlternatingRMPlus

section PotentialBounds

variable {n : ℕ} {S : Fin n → Type*} [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]

/-- Player `i`'s constant `ℓ₁` state bound `B_i = √(m_i) ‖r_{i,0}‖₂ + √(m_i (m_i - 1)) Δ_Φ`
(Equation `eq:potentiall1`). -/
noncomputable def potentialL1Bound (Φ : (∀ i, S i) → ℝ) (r₀ : ∀ i, S i → ℝ) (i : Fin n) : ℝ :=
  Real.sqrt (Fintype.card (S i) : ℝ) * l2Norm (r₀ i) +
    Real.sqrt ((Fintype.card (S i) * (Fintype.card (S i) - 1) : ℕ) : ℝ) * potentialRange Φ

/-- Formula for `potentialL1Bound`. -/
theorem potentialL1Bound_eq (Φ : (∀ i, S i) → ℝ) (r₀ : ∀ i, S i → ℝ) (i : Fin n) :
    potentialL1Bound Φ r₀ i =
      Real.sqrt (Fintype.card (S i) : ℝ) * l2Norm (r₀ i) +
        Real.sqrt ((Fintype.card (S i) * (Fintype.card (S i) - 1) : ℕ) : ℝ) *
          potentialRange Φ := by
  rfl

/-- `potentialL1Bound Φ r₀ i ≥ 0`. -/
theorem potentialL1Bound_nonneg (Φ : (∀ i, S i) → ℝ) (r₀ : ∀ i, S i → ℝ) (i : Fin n) :
    0 ≤ potentialL1Bound Φ r₀ i := by
  rw [potentialL1Bound_eq]
  have h1 : 0 ≤ l2Norm (r₀ i) := l2Norm_nonneg _
  have h2 : 0 ≤ potentialRange Φ := potentialRange_nonneg Φ
  positivity

/-- Maximum `ℓ₁` state bound `B = max_i B_i` across players. -/
noncomputable def potentialMaxL1Bound [NeZero n] (Φ : (∀ i, S i) → ℝ) (r₀ : ∀ i, S i → ℝ) : ℝ :=
  univ.sup' (univ_nonempty (α := Fin n)) fun i ↦ potentialL1Bound Φ r₀ i

/-- `B_i ≤ potentialMaxL1Bound Φ r₀` for every player `i`. -/
theorem potentialL1Bound_le_max [NeZero n] (Φ : (∀ i, S i) → ℝ) (r₀ : ∀ i, S i → ℝ) (i : Fin n) :
    potentialL1Bound Φ r₀ i ≤ potentialMaxL1Bound Φ r₀ :=
  le_sup' (fun j : Fin n ↦ potentialL1Bound Φ r₀ j) (mem_univ i)

/-- Upper-bound characterization of `potentialMaxL1Bound Φ r₀`. -/
theorem potentialMaxL1Bound_le_iff [NeZero n] {Φ : (∀ i, S i) → ℝ} {r₀ : ∀ i, S i → ℝ} {c : ℝ} :
    potentialMaxL1Bound Φ r₀ ≤ c ↔ ∀ i : Fin n, potentialL1Bound Φ r₀ i ≤ c := by
  unfold potentialMaxL1Bound
  simp only [sup'_le_iff, mem_univ, forall_true_left]

/-- `0 ≤ potentialMaxL1Bound Φ r₀`. -/
theorem potentialMaxL1Bound_nonneg [NeZero n] (Φ : (∀ i, S i) → ℝ) (r₀ : ∀ i, S i → ℝ) :
    0 ≤ potentialMaxL1Bound Φ r₀ :=
  (potentialL1Bound_nonneg Φ r₀ ⟨0, NeZero.pos n⟩).trans (potentialL1Bound_le_max Φ r₀ _)

variable [NeZero n]

/-- **Theorem 6 (Constant regret in exact potential games, `thm:potentialregret`, Equations
`eq:potentialregret` and `eq:potentiall1`)**:
for any consistent nonnegative initial states and every horizon `T` (cycles), alternating RM+
satisfies for every player `i`:
1. `Reg_{i,T} ≤ ‖r_{i,T}‖₂ ≤ ‖r_{i,0}‖₂ + √(m_i - 1) Δ_Φ`,
2. `‖r_{i,T}‖₁ ≤ √(m_i) ‖r_{i,0}‖₂ + √(m_i (m_i - 1)) Δ_Φ = B_i`. -/
theorem potential_game_constant_regret {G : PayoffGame (Fin n) S} {Φ : (∀ i, S i) → ℝ}
    (hΦ : IsExactPotentialGame G Φ) {r₀ x₀ : ∀ i, S i → ℝ}
    (h₀ : ∀ i, IsConsistentRegretState (r₀ i) (x₀ i)) (i : Fin n) (T : ℕ) :
    rmPlusRegret (altRMPlusPlayerUtility G r₀ x₀ i) (r₀ i) (x₀ i) T ≤
        l2Norm (altRMPlusState G r₀ x₀ (T * n) i) ∧
      l2Norm (altRMPlusState G r₀ x₀ (T * n) i) ≤
        l2Norm (r₀ i) + Real.sqrt (Fintype.card (S i) - 1 : ℕ) * potentialRange Φ ∧
      l1Norm (altRMPlusState G r₀ x₀ (T * n) i) ≤ potentialL1Bound Φ r₀ i := by
  have hpath := rmPlus_path_regret_bound (altRMPlusPlayerUtility G r₀ x₀ i) (h₀ i) T
  have heqT := (altRMPlus_eq_rmPlus G r₀ x₀ i T).1
  have hreg : rmPlusRegret (altRMPlusPlayerUtility G r₀ x₀ i) (r₀ i) (x₀ i) T ≤
      l2Norm (altRMPlusState G r₀ x₀ (T * n) i) := by
    rw [heqT]
    exact hpath.1.trans hpath.2.1
  -- Sum of player `i`'s forward gains is bounded by total potential increase `≤ Δ_Φ`.
  have hD_sum : ∑ k ∈ range T,
      rmPlusForwardGainAt (altRMPlusPlayerUtility G r₀ x₀ i) (r₀ i) (x₀ i) k ≤
      potentialRange Φ := by
    have hstep_le : ∀ k, rmPlusForwardGainAt (altRMPlusPlayerUtility G r₀ x₀ i) (r₀ i) (x₀ i) k ≤
        ∑ j : Fin n,
          (multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (k * n + j.val + 1)) -
            multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (k * n + j.val))) := by
      intro k
      have hterm : rmPlusForwardGainAt (altRMPlusPlayerUtility G r₀ x₀ i) (r₀ i) (x₀ i) k =
          multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (k * n + i.val + 1)) -
            multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (k * n + i.val)) := by
        have hstep := (altRMPlus_potential_step hΦ h₀ (k * n + i.val)).1
        have hab : activeBlock n (k * n + i.val) = i := activeBlock_mul_add k i
        have hpre := altRMPlus_eq_start_of_le G r₀ x₀ k i le_rfl
        have heqk := altRMPlus_eq_rmPlus G r₀ x₀ i k
        rw [rmPlusForwardGainAt_eq, ← heqk.1, ← heqk.2, ← hpre.1, ← hpre.2,
          altRMPlusPlayerUtility_eq]
        rw [hab] at hstep
        exact hstep.symm
      rw [hterm]
      exact single_le_sum
        (fun j _ ↦ (altRMPlus_potential_step hΦ h₀ (k * n + j.val)).2) (mem_univ i)
    calc ∑ k ∈ range T,
          rmPlusForwardGainAt (altRMPlusPlayerUtility G r₀ x₀ i) (r₀ i) (x₀ i) k
        ≤ ∑ k ∈ range T, ∑ j : Fin n,
            (multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (k * n + j.val + 1)) -
              multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (k * n + j.val))) :=
          sum_le_sum fun k _ ↦ hstep_le k
      _ = ∑ t ∈ range (T * n),
            (multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (t + 1)) -
              multilinearPotential Φ (altRMPlusProfile G r₀ x₀ t)) :=
          (sum_range_mul_eq_sum_cycles (fun t ↦
            multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (t + 1)) -
              multilinearPotential Φ (altRMPlusProfile G r₀ x₀ t)) T).symm
      _ = multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (T * n)) -
            multilinearPotential Φ (altRMPlusProfile G r₀ x₀ 0) :=
          sum_range_sub (fun t ↦ multilinearPotential Φ (altRMPlusProfile G r₀ x₀ t)) (T * n)
      _ ≤ potentialRange Φ :=
          multilinearPotential_sub_le_potentialRange Φ
            (fun j ↦ (h₀ j).isMixedStrategy)
            (fun j ↦ (isConsistentRegretState_altRMPlus G h₀ (T * n) j).isMixedStrategy)
  have hR_le : l2Norm (altRMPlusState G r₀ x₀ (T * n) i) ≤
      l2Norm (r₀ i) + Real.sqrt (Fintype.card (S i) - 1 : ℕ) * potentialRange Φ := by
    rw [heqT]
    exact hpath.2.2.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hD_sum (Real.sqrt_nonneg _)))
  have hL1_le : l1Norm (altRMPlusState G r₀ x₀ (T * n) i) ≤ potentialL1Bound Φ r₀ i := by
    have hsqrt_prod : Real.sqrt (Fintype.card (S i) : ℝ) *
        Real.sqrt (Fintype.card (S i) - 1 : ℕ) =
        Real.sqrt ((Fintype.card (S i) * (Fintype.card (S i) - 1) : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_mul]
    calc l1Norm (altRMPlusState G r₀ x₀ (T * n) i)
        ≤ Real.sqrt (Fintype.card (S i) : ℝ) * l2Norm (altRMPlusState G r₀ x₀ (T * n) i) :=
          l1Norm_le_sqrt_card_mul_l2Norm _
      _ ≤ Real.sqrt (Fintype.card (S i) : ℝ) *
            (l2Norm (r₀ i) + Real.sqrt (Fintype.card (S i) - 1 : ℕ) * potentialRange Φ) :=
          mul_le_mul_of_nonneg_left hR_le (Real.sqrt_nonneg _)
      _ = potentialL1Bound Φ r₀ i := by
          rw [potentialL1Bound_eq, mul_add, ← mul_assoc, hsqrt_prod]
  exact ⟨hreg, hR_le, hL1_le⟩

/-- Zero-initialization corollary of Theorem 6: `Reg_{i,T} ≤ √(m_i - 1) Δ_Φ`. -/
theorem potential_game_zero_init_regret {G : PayoffGame (Fin n) S} {Φ : (∀ i, S i) → ℝ}
    (hΦ : IsExactPotentialGame G Φ) {x₀ : ∀ i, S i → ℝ} (hx₀ : ∀ i, IsMixedStrategy (x₀ i))
    (i : Fin n) (T : ℕ) :
    rmPlusRegret (altRMPlusPlayerUtility G (fun _ ↦ 0) x₀ i) 0 (x₀ i) T ≤
      Real.sqrt (Fintype.card (S i) - 1 : ℕ) * potentialRange Φ := by
  have h := potential_game_constant_regret hΦ (fun j ↦ isConsistentRegretState_zero (hx₀ j)) i T
  have h0 : l2Norm (0 : S i → ℝ) = 0 := l2Norm_zero
  linarith [h.1, h.2.1]

/-- At any activation `t` (not only cycle boundaries), every player satisfies `‖r_{i,t}‖₁ ≤ B_i`. -/
theorem altRMPlus_l1Norm_le_at_activation {G : PayoffGame (Fin n) S} {Φ : (∀ i, S i) → ℝ}
    (hΦ : IsExactPotentialGame G Φ) {r₀ x₀ : ∀ i, S i → ℝ}
    (h₀ : ∀ i, IsConsistentRegretState (r₀ i) (x₀ i)) (t : ℕ) (i : Fin n) :
    l1Norm (altRMPlusState G r₀ x₀ t i) ≤ potentialL1Bound Φ r₀ i := by
  let k := t / n
  let j := t % n
  have ht : t = k * n + j := by
    dsimp only [k, j]
    rw [mul_comm, Nat.div_add_mod]
  have hj_lt : j < n := Nat.mod_lt t (NeZero.pos n)
  rw [ht]
  by_cases hle : j ≤ i.val
  · rw [(altRMPlus_eq_start_of_le G r₀ x₀ k i hle).1]
    exact (potential_game_constant_regret hΦ h₀ i k).2.2
  · have h1 := (altRMPlus_eq_post_of_gt G r₀ x₀ k i (by omega) hj_lt.le).1
    have h2 := (altRMPlus_eq_post_of_gt G r₀ x₀ k i i.isLt le_rfl).1
    rw [h1, ← h2, ← Nat.succ_mul]
    exact (potential_game_constant_regret hΦ h₀ i (k + 1)).2.2

omit [NeZero n] in
/-- If `potentialL1Bound Φ r₀ i = 0`, then `BRGap_i(x) = 0` for every mixed profile `x`. -/
theorem bestResponseGap_eq_zero_of_potentialL1Bound_eq_zero {G : PayoffGame (Fin n) S}
    {Φ : (∀ i, S i) → ℝ} (hΦ : IsExactPotentialGame G Φ) {r₀ : ∀ i, S i → ℝ} {i : Fin n}
    (hBi : potentialL1Bound Φ r₀ i = 0) {x : ∀ j, S j → ℝ}
    (hx : ∀ j, IsMixedStrategy (x j)) :
    bestResponseGap G i x = 0 := by
  by_cases hm1 : Fintype.card (S i) ≤ 1
  · have : Subsingleton (S i) := Fintype.card_le_one_iff_subsingleton.1 hm1
    obtain ⟨a₀⟩ := ‹∀ j, Nonempty (S j)› i
    have hxi1 : x i a₀ = 1 := by
      have := (hx i).sum_eq_one
      rwa [Fintype.sum_subsingleton _ a₀] at this
    rw [bestResponseGap_eq, simplexGapOfUtility_eq_sup'_sub]
    have hsup : univ.sup' univ_nonempty (utilityVec G x i) = utilityVec G x i a₀ :=
      le_antisymm (sup'_le _ _ fun a _ ↦ by rw [Subsingleton.elim a a₀]) (le_sup' _ (mem_univ a₀))
    rw [hsup, Fintype.sum_subsingleton _ a₀, hxi1, one_mul, sub_self]
  · -- When `2 ≤ card (S i)`, `B_i = 0` forces `Δ_Φ = 0`, so `Φ` is constant and `u_i` is constant.
    have hprod_pos : (0 : ℝ) <
        Real.sqrt ((Fintype.card (S i) * (Fintype.card (S i) - 1) : ℕ) : ℝ) := by
      rw [Real.sqrt_pos]
      have : 0 < Fintype.card (S i) * (Fintype.card (S i) - 1) := by
        have h1 : 0 < Fintype.card (S i) := by omega
        have h2 : 0 < Fintype.card (S i) - 1 := by omega
        exact Nat.mul_pos h1 h2
      exact_mod_cast this
    rw [potentialL1Bound_eq] at hBi
    have hterm1 : 0 ≤ Real.sqrt (Fintype.card (S i) : ℝ) * l2Norm (r₀ i) :=
      mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg _)
    have hΔ0 : potentialRange Φ = 0 := by
      have hterm2 : Real.sqrt ((Fintype.card (S i) * (Fintype.card (S i) - 1) : ℕ) : ℝ) *
          potentialRange Φ = 0 := by
        have hnn : 0 ≤ Real.sqrt ((Fintype.card (S i) * (Fintype.card (S i) - 1) : ℕ) : ℝ) *
            potentialRange Φ := mul_nonneg hprod_pos.le (potentialRange_nonneg Φ)
        linarith
      exact (mul_eq_zero.1 hterm2).resolve_left hprod_pos.ne'
    have hΦ_const : ∀ s t : ∀ j, S j, Φ s = Φ t := by
      intro s t
      have h1 : univ.inf' univ_nonempty Φ ≤ Φ s := inf'_le Φ (mem_univ s)
      have h2 : Φ s ≤ univ.sup' univ_nonempty Φ := le_sup' Φ (mem_univ s)
      have h3 : univ.inf' univ_nonempty Φ ≤ Φ t := inf'_le Φ (mem_univ t)
      have h4 : Φ t ≤ univ.sup' univ_nonempty Φ := le_sup' Φ (mem_univ t)
      unfold potentialRange at hΔ0
      linarith
    have hu_const : ∀ a b : S i, utilityVec G x i a = utilityVec G x i b := by
      intro a b
      rw [utilityVec_eq_sum, utilityVec_eq_sum]
      refine sum_congr rfl fun s _ ↦ congrArg (productWeight x s * ·) ?_
      have ha := (isExactPotentialGame_iff.1 hΦ) s i a
      have hb := (isExactPotentialGame_iff.1 hΦ) s i b
      linarith [hΦ_const (Function.update s i a) s, hΦ_const (Function.update s i b) s]
    obtain ⟨a₀⟩ := ‹∀ j, Nonempty (S j)› i
    rw [bestResponseGap_eq, simplexGapOfUtility_eq_sup'_sub]
    have hsup : univ.sup' univ_nonempty (utilityVec G x i) = utilityVec G x i a₀ :=
      le_antisymm (sup'_le _ _ fun a _ ↦ (hu_const a a₀).le) (le_sup' _ (mem_univ a₀))
    have hsum : ∑ a, x i a * utilityVec G x i a = utilityVec G x i a₀ := by
      calc ∑ a, x i a * utilityVec G x i a
          = ∑ a, x i a * utilityVec G x i a₀ := sum_congr rfl fun a _ ↦ by rw [hu_const a a₀]
        _ = utilityVec G x i a₀ := by rw [← sum_mul, (hx i).sum_eq_one, one_mul]
    rw [hsup, hsum, sub_self]

/-- **Corollary 7 (Summable activation gaps, `cor:activation`, Equation `eq:activation`)**:
at activation `t`, with active player `i_t`, profile `x^t`, and activation gap
`γ_t = BRGap_{i_t}(x^t)`:
1. `∑_{t < T, B_{i_t} > 0} γ_t^2 / B_{i_t} ≤ Δ_Φ`,
2. players with `B_i = 0` have `γ_t = 0`,
3. `Summable (fun t ↦ γ_t^2)` and `∑' t, γ_t^2 ≤ B Δ_Φ`,
4. for `T ≥ 1`, `∃ t < T, γ_t ≤ √(B Δ_Φ / T)`,
5. `γ_t → 0` as `t → ∞`. -/
theorem potential_game_summable_activation_gaps {G : PayoffGame (Fin n) S} {Φ : (∀ i, S i) → ℝ}
    (hΦ : IsExactPotentialGame G Φ) {r₀ x₀ : ∀ i, S i → ℝ}
    (h₀ : ∀ i, IsConsistentRegretState (r₀ i) (x₀ i)) :
    let B := potentialL1Bound Φ r₀
    let Bmax := potentialMaxL1Bound Φ r₀
    let γ := altRMPlusActivationGap G r₀ x₀
    (∀ T, ∑ t ∈ (range T).filter (fun t ↦ 0 < B (activeBlock n t)),
        γ t ^ 2 / B (activeBlock n t) ≤ potentialRange Φ) ∧
    (∀ i, B i = 0 → ∀ t, activeBlock n t = i → γ t = 0) ∧
    (Summable (fun t ↦ γ t ^ 2) ∧ ∑' t, γ t ^ 2 ≤ Bmax * potentialRange Φ) ∧
    (∀ T ≥ 1, ∃ t < T, γ t ≤ Real.sqrt (Bmax * potentialRange Φ / (T : ℝ))) ∧
    Tendsto γ atTop (𝓝 0) := by
  classical
  intro B Bmax γ
  -- Step 1: Per-activation inequality `0 < B_{i_t} → γ_t^2 / B_{i_t} ≤ Φ(x^{t+1}) - Φ(x^t)`.
  have hstep : ∀ t, 0 < B (activeBlock n t) →
      γ t ^ 2 / B (activeBlock n t) ≤
        multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (t + 1)) -
          multilinearPotential Φ (altRMPlusProfile G r₀ x₀ t) := by
    intro t hBpos
    let i := activeBlock n t
    let u := utilityVec G (altRMPlusProfile G r₀ x₀ t) i
    have hcons := isConsistentRegretState_altRMPlus G h₀ t i
    have hpot := (altRMPlus_potential_step hΦ h₀ t).1
    have hgap_q := simplexGapOfUtility_le_l2Norm_stepIncrement hcons.nonneg
      hcons.isMixedStrategy u
    have hgap0 : 0 ≤ γ t := bestResponseGap_nonneg G i hcons.isMixedStrategy
    have hq_mul := rmPlus_sq_stepIncrement_le_l1Norm_mul_forwardGain hcons u
    have hs'_le : l1Norm (rmPlusNextState (altRMPlusState G r₀ x₀ t i)
        (altRMPlusProfile G r₀ x₀ t i) u) ≤ B i := by
      rw [← (altRMPlus_active_step G r₀ x₀ t).1]
      exact altRMPlus_l1Norm_le_at_activation hΦ h₀ (t + 1) i
    have hD0 := rmPlus_forwardGain_nonneg hcons u
    rw [div_le_iff₀ hBpos, hpot]
    calc γ t ^ 2
        ≤ l2Norm (rmPlusStepIncrement (altRMPlusState G r₀ x₀ t i)
            (altRMPlusProfile G r₀ x₀ t i) u) ^ 2 :=
          pow_le_pow_left₀ hgap0 hgap_q 2
      _ ≤ l1Norm (rmPlusNextState (altRMPlusState G r₀ x₀ t i)
            (altRMPlusProfile G r₀ x₀ t i) u) *
          rmPlusForwardGain (altRMPlusState G r₀ x₀ t i)
            (altRMPlusProfile G r₀ x₀ t i) u := hq_mul
      _ ≤ B i * rmPlusForwardGain (altRMPlusState G r₀ x₀ t i)
            (altRMPlusProfile G r₀ x₀ t i) u :=
          mul_le_mul_of_nonneg_right hs'_le hD0
      _ = rmPlusForwardGain (altRMPlusState G r₀ x₀ t i)
            (altRMPlusProfile G r₀ x₀ t i) u * B i := mul_comm _ _
  -- Part 1: Weighted sum `≤ Δ_Φ`.
  have hweighted : ∀ T, ∑ t ∈ (range T).filter (fun t ↦ 0 < B (activeBlock n t)),
      γ t ^ 2 / B (activeBlock n t) ≤ potentialRange Φ := by
    intro T
    calc ∑ t ∈ (range T).filter (fun t ↦ 0 < B (activeBlock n t)),
          γ t ^ 2 / B (activeBlock n t)
        ≤ ∑ t ∈ (range T).filter (fun t ↦ 0 < B (activeBlock n t)),
            (multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (t + 1)) -
              multilinearPotential Φ (altRMPlusProfile G r₀ x₀ t)) :=
          sum_le_sum fun t ht ↦ hstep t (mem_filter.1 ht).2
      _ ≤ ∑ t ∈ range T,
            (multilinearPotential Φ (altRMPlusProfile G r₀ x₀ (t + 1)) -
              multilinearPotential Φ (altRMPlusProfile G r₀ x₀ t)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun t _ _ ↦
            (altRMPlus_potential_step hΦ h₀ t).2
      _ = multilinearPotential Φ (altRMPlusProfile G r₀ x₀ T) -
            multilinearPotential Φ (altRMPlusProfile G r₀ x₀ 0) :=
          sum_range_sub (fun t ↦ multilinearPotential Φ (altRMPlusProfile G r₀ x₀ t)) T
      _ ≤ potentialRange Φ :=
          multilinearPotential_sub_le_potentialRange Φ
            (fun j ↦ (h₀ j).isMixedStrategy)
            (fun j ↦ (isConsistentRegretState_altRMPlus G h₀ T j).isMixedStrategy)
  -- Part 2: `B i = 0 → γ t = 0`.
  have hzero : ∀ i, B i = 0 → ∀ t, activeBlock n t = i → γ t = 0 := by
    intro i hBi t ht
    dsimp only [γ, altRMPlusActivationGap]
    rw [ht]
    exact bestResponseGap_eq_zero_of_potentialL1Bound_eq_zero hΦ hBi
      (fun j ↦ (isConsistentRegretState_altRMPlus G h₀ t j).isMixedStrategy)
  -- Part 3: Unweighted sum `∑_{t < T} γ_t^2 ≤ Bmax * Δ_Φ`, summability, and `tsum`.
  have hsum_sq : ∀ T, ∑ t ∈ range T, γ t ^ 2 ≤ Bmax * potentialRange Φ := by
    intro T
    have hsplit := (sum_filter_add_sum_filter_not (range T)
      (fun t ↦ 0 < B (activeBlock n t)) (fun t ↦ γ t ^ 2)).symm
    have hzero_sum : ∑ t ∈ (range T).filter (fun t ↦ ¬ 0 < B (activeBlock n t)), γ t ^ 2 = 0 := by
      refine sum_eq_zero fun t ht ↦ ?_
      have hle0 : B (activeBlock n t) ≤ 0 := not_lt.1 (mem_filter.1 ht).2
      have heq0 : B (activeBlock n t) = 0 :=
        le_antisymm hle0 (potentialL1Bound_nonneg Φ r₀ (activeBlock n t))
      rw [hzero (activeBlock n t) heq0 t rfl, zero_pow two_ne_zero]
    rw [hsplit, hzero_sum, add_zero]
    calc ∑ t ∈ (range T).filter (fun t ↦ 0 < B (activeBlock n t)), γ t ^ 2
        ≤ ∑ t ∈ (range T).filter (fun t ↦ 0 < B (activeBlock n t)),
            Bmax * (γ t ^ 2 / B (activeBlock n t)) := by
          refine sum_le_sum fun t ht ↦ ?_
          have hpos : 0 < B (activeBlock n t) := (mem_filter.1 ht).2
          have hle : B (activeBlock n t) ≤ Bmax := potentialL1Bound_le_max Φ r₀ _
          calc γ t ^ 2
              = B (activeBlock n t) * (γ t ^ 2 / B (activeBlock n t)) := by
                field_simp [hpos.ne']
            _ ≤ Bmax * (γ t ^ 2 / B (activeBlock n t)) :=
                mul_le_mul_of_nonneg_right hle (div_nonneg (sq_nonneg _) hpos.le)
      _ = Bmax * ∑ t ∈ (range T).filter (fun t ↦ 0 < B (activeBlock n t)),
            γ t ^ 2 / B (activeBlock n t) := (mul_sum _ _ _).symm
      _ ≤ Bmax * potentialRange Φ :=
          mul_le_mul_of_nonneg_left (hweighted T) (potentialMaxL1Bound_nonneg Φ r₀)
  have hSummable : Summable (fun t ↦ γ t ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_sq
  have hTsum : ∑' t, γ t ^ 2 ≤ Bmax * potentialRange Φ :=
    Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_sq
  -- Part 4: Minimum of first `T` activation gaps `≤ √(Bmax * Δ_Φ / T)`.
  have hmin : ∀ T ≥ 1, ∃ t < T, γ t ≤ Real.sqrt (Bmax * potentialRange Φ / (T : ℝ)) := by
    intro T hT
    have hTne : (range T).Nonempty := ⟨0, mem_range.2 (by omega)⟩
    obtain ⟨tMin, htMin_mem, htMin⟩ := exists_min_image (range T) γ hTne
    have hmin0 : 0 ≤ γ tMin :=
      bestResponseGap_nonneg G _ (isConsistentRegretState_altRMPlus G h₀ tMin _).isMixedStrategy
    have hTpos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
    have hsq : γ tMin ^ 2 ≤ Bmax * potentialRange Φ / (T : ℝ) := by
      rw [le_div_iff₀ hTpos]
      calc γ tMin ^ 2 * (T : ℝ)
          = ∑ _t ∈ range T, γ tMin ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ t ∈ range T, γ t ^ 2 :=
            sum_le_sum fun t ht ↦ pow_le_pow_left₀ hmin0 (htMin t ht) 2
        _ ≤ Bmax * potentialRange Φ := hsum_sq T
    refine ⟨tMin, mem_range.1 htMin_mem, ?_⟩
    rw [← Real.sqrt_sq hmin0]
    exact Real.sqrt_le_sqrt hsq
  -- Part 5: `γ t → 0`.
  have htendsto : Tendsto γ atTop (𝓝 0) := by
    have hsq_zero : Tendsto (fun t ↦ γ t ^ 2) atTop (𝓝 0) :=
      Nat.cofinite_eq_atTop ▸ hSummable.tendsto_cofinite_zero
    have hsqrt_zero : Tendsto (fun t ↦ Real.sqrt (γ t ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    refine hsqrt_zero.congr fun t ↦ ?_
    exact Real.sqrt_sq
      (bestResponseGap_nonneg G _ (isConsistentRegretState_altRMPlus G h₀ t _).isMixedStrategy)
  exact ⟨hweighted, hzero, ⟨hSummable, hTsum⟩, hmin, htendsto⟩

end PotentialBounds

end Papers.arxiv_2608_17417
