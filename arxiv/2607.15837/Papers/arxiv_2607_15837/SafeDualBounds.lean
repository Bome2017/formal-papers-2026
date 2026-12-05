module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Ghannam, Ambros Gleixner, Gioni
   Mexi, Edward Lam, "A Numerically-safe Branch-Price-and-Cut Algorithm for the
   Length-Constrained Cycle Partition Problem", arXiv:2607.15837 (v1),
   https://arxiv.org/abs/2607.15837v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15837.CuttingPlanes
public import Papers.arxiv_2607_15837.TriangleInequality

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerically-Safe Dual Bounds, Dual Repair (`alg:dual-repair`), and Cut-Dual Sign Discrepancy

Formalizes Section 5 (`\label{sec:numerical}`,
`main.tex:678–755`) of Mohammed Ghannam, Ambros Gleixner, Gioni Mexi, and Edward Lam, *"A
Numerically-safe Branch-Price-and-Cut Algorithm for the Length-Constrained Cycle Partition
Problem"*, `arXiv:2607.15837v1`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Approximate `(DRMP)` Feasibility & Unsafe Bound Failure**: `IsApproxDualFeasible`,
  `isApproxDualFeasible_zero_iff_isDualFeasible`, `exists_unsafe_approx_dual_exceeds_opt`.
- **Dual Scaling, Exact Integer Feasibility & Algorithm 1 (`dualRepair`)**: `scaledIntDual`,
  `repairedDual`, `IsIntDualFeasible`, `IsIntMPDualFeasible`, `repairedDual_le`,
  `sum_repairedDual_le`, `isIntDualFeasible_iff_repairedDual`, `intPricing_nonneg_iff`,
  `dualRepairLoop`, `dualRepair`, `dualRepair_sound`, `dualRepairLoop_some_of_exists`,
  `safe_dual_bound_of_intPricing`, `safe_bound_same_ceil_unless_crosses`.
- **Covering Dual Clamping**: `clampCoveringDual`, `scaledIntDual_clampCoveringDual_nonneg`,
  `repairedDual_clampCoveringDual_mixedFeasible_and_bound`.
- **Discrepancy 3 (Cut-Dual Zeroing Sign Error) & Sharp Scaled-Integer Cut-Dual Repair**:
  `exists_counterexample_cut_dual_zeroing`, `scaledIntCutPenalty`, `repairedCutPenalty`,
  `le_repairedCutPenalty`, `isIntCutMPDualFeasible_scaled_of_exact`,
  `safe_cut_dual_bound_of_intPricing`.

## Formalization notes

In `arXiv:2607.15837v1` (`main.tex:746–748`), the authors assert that for cuts $B\lambda \le d$
added to `(RMP)`, setting cut duals to zero preserves `(DRMP)` feasibility. Because `≤` cuts carry
nonpositive duals $\sigma \le 0$ (equivalently nonnegative penalties $\mu = -\sigma \ge 0$
subtracted on the left-hand side of $\sum_{i \in C} \pi_i - \sum_r b_{r,C} \mu_r \le 1$), zeroing
$\mu$ relaxes the penalty and can break dual feasibility (`exists_counterexample_cut_dual_zeroing`).
The sharp repair scales node duals down (`⌊M * π i⌋`) and cut penalties up (`⌈M * μ r⌉`)
(`isIntCutMPDualFeasible_scaled_of_exact`, `safe_cut_dual_bound_of_intPricing`).
-/

public section

namespace Papers.arxiv_2607_15837

open scoped Matrix

/-! ### 1. Approximate `(DRMP)` Feasibility and Unsafe Bound Failure -/

section ApproxDualAndFailure
variable {V : Type*}

/-- Approximate dual feasibility of `π` for `(DRMP)` on `Ω'` within tolerance `Δ`:
$\sum_{i \in C} \pi_i \le 1 + \Delta$ for all $C \in \Omega'$. -/
def IsApproxDualFeasible [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    (Ω' : Finset (FeasibleCycle G t q)) (Δ : ℝ) (π : V → ℝ) : Prop :=
  ∀ C ∈ Ω', ∑ i ∈ C.1.nodes, π i ≤ 1 + Δ

lemma isApproxDualFeasible_def [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    (Ω' : Finset (FeasibleCycle G t q)) (Δ : ℝ) (π : V → ℝ) :
    IsApproxDualFeasible Ω' Δ π = (∀ C ∈ Ω', ∑ i ∈ C.1.nodes, π i ≤ 1 + Δ) := by rfl

@[simp, grind =] lemma isApproxDualFeasible_iff [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {Ω' : Finset (FeasibleCycle G t q)} {Δ : ℝ} {π : V → ℝ} :
    IsApproxDualFeasible Ω' Δ π ↔ ∀ C ∈ Ω', ∑ i ∈ C.1.nodes, π i ≤ 1 + Δ := by rfl

/-- Zero-tolerance approximate dual feasibility coincides with exact `(DRMP)` feasibility. -/
theorem isApproxDualFeasible_zero_iff_isDualFeasible [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ} {Ω' : Finset (FeasibleCycle G t q)}
    {π : V → ℝ} :
    IsApproxDualFeasible Ω' 0 π ↔
      LinearProgramming.IsDualFeasible (rmpMatrix Ω') (fun _ ↦ 1) π := by
  rw [isApproxDualFeasible_iff, isDualFeasible_rmpMatrix_iff]; simp

/-- **Unsafe approximate dual bound failure (`main.tex:699–701, 753`)**: for any tolerance `Δ > 0`,
there is an LCCP instance with integer optimum `z* = 1` (achieved by a valid cycle partition `P*`)
and a globally `Δ`-approximately dual-feasible vector `π` whose dual objective strictly exceeds
`z*` and whose ceiling `⌈∑ i, π i⌉` strictly exceeds `z*`. -/
theorem exists_unsafe_approx_dual_exceeds_opt {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ (G : SimpleGraph (Fin 2)) (t : Fin 2 → Fin 2 → ℝ) (q π : Fin 2 → ℝ)
      (Pstar : Finset (FeasibleCycle G t q)),
      (∀ u v, t u v = t v u) ∧ (∀ u v, G.Adj u v → 0 ≤ t u v) ∧ (∀ i, 0 < q i) ∧
      IsCyclePartition Pstar ∧
      (∀ P : Finset (FeasibleCycle G t q), IsCyclePartition P → Pstar.card ≤ P.card) ∧
      IsApproxDualFeasible (Finset.univ : Finset (FeasibleCycle G t q)) Δ π ∧
      (Pstar.card : ℝ) < ∑ i : Fin 2, π i ∧
      (Pstar.card : ℤ) < ⌈∑ i : Fin 2, π i⌉ := by
  let G : SimpleGraph (Fin 2) := ⊤
  let t : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let q : Fin 2 → ℝ := fun _ ↦ 2
  let c01 : FeasibleCycle G t q :=
    ⟨ElementaryCycle.twoCycle (show G.Adj 0 1 by decide), by
      rw [ElementaryCycle.isLengthFeasible_iff, ElementaryCycle.travelTime_twoCycle,
        ElementaryCycle.critTime_twoCycle]; norm_num [t, q]⟩
  let Pstar : Finset (FeasibleCycle G t q) := {c01}
  let π : Fin 2 → ℝ := fun _ ↦ (1 + Δ) / 2
  have hpart : IsCyclePartition Pstar := by
    rw [isCyclePartition_iff]
    refine ⟨by simp [Pstar], ?_⟩
    ext x; fin_cases x <;> simp [Pstar, c01]
  have hopt : ∀ P : Finset (FeasibleCycle G t q), IsCyclePartition P → Pstar.card ≤ P.card := by
    intro P hP
    obtain ⟨C, ⟨hCP, _⟩, _⟩ := isCyclePartition_iff_existsUnique.mp hP 0
    have hpos : 0 < P.card := Finset.card_pos.mpr ⟨C, hCP⟩
    simp only [Pstar, Finset.card_singleton]; omega
  have hsum_pi : ∑ i : Fin 2, π i = 1 + Δ := by
    rw [Fin.sum_univ_two]; dsimp only [π]; ring
  have happrox : IsApproxDualFeasible (Finset.univ : Finset (FeasibleCycle G t q)) Δ π := by
    intro C _
    have hnonneg : ∀ i : Fin 2, 0 ≤ π i := fun _ ↦ by dsimp only [π]; linarith
    exact (Finset.sum_le_univ_sum_of_nonneg hnonneg).trans_eq hsum_pi
  refine ⟨G, t, q, π, Pstar, fun _ _ ↦ rfl, fun _ _ _ ↦ zero_le_one, fun _ ↦ by norm_num,
    hpart, hopt, happrox, ?_, ?_⟩
  · simp only [Pstar, Finset.card_singleton, Nat.cast_one, hsum_pi]; linarith
  · simp only [Pstar, Finset.card_singleton, Nat.cast_one, hsum_pi]
    exact Int.lt_ceil.mpr (by push_cast; linarith)

end ApproxDualAndFailure

/-! ### 2. Dual Scaling, Exact Integer Feasibility, and Algorithm 1 (`dualRepair`) -/

section DualScalingAndRepair
variable {V : Type*}

/-- Scaled integer dual vector $\pi^{\mathrm{int}}_i = \lfloor M \cdot \pi_i \rfloor$
(`equ:piint`, `main.tex:708`). -/
noncomputable def scaledIntDual (M : ℕ) (π : V → ℝ) : V → ℤ :=
  fun i ↦ ⌊(M : ℝ) * π i⌋

lemma scaledIntDual_def (M : ℕ) (π : V → ℝ) :
    scaledIntDual M π = fun i ↦ ⌊(M : ℝ) * π i⌋ := by rfl

@[simp, grind =] lemma scaledIntDual_apply (M : ℕ) (π : V → ℝ) (i : V) :
    scaledIntDual M π i = ⌊(M : ℝ) * π i⌋ := by rfl

/-- Repaired real dual vector $\pi^{\mathrm{int}}_i / M = \lfloor M \cdot \pi_i \rfloor / M$. -/
noncomputable def repairedDual (M : ℕ) (π : V → ℝ) : V → ℝ :=
  fun i ↦ (scaledIntDual M π i : ℝ) / (M : ℝ)

lemma repairedDual_def (M : ℕ) (π : V → ℝ) :
    repairedDual M π = fun i ↦ (scaledIntDual M π i : ℝ) / (M : ℝ) := by rfl

@[simp, grind =] lemma repairedDual_apply (M : ℕ) (π : V → ℝ) (i : V) :
    repairedDual M π i = (scaledIntDual M π i : ℝ) / (M : ℝ) := by rfl

/-- Exact integer `(DRMP)` feasibility on `Ω'`: $\sum_{i \in C} \pi^{\mathrm{int}}_i \le M$. -/
def IsIntDualFeasible [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    (Ω' : Finset (FeasibleCycle G t q)) (M : ℕ) (π_int : V → ℤ) : Prop :=
  ∀ C ∈ Ω', ∑ i ∈ C.1.nodes, π_int i ≤ (M : ℤ)

lemma isIntDualFeasible_def [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    (Ω' : Finset (FeasibleCycle G t q)) (M : ℕ) (π_int : V → ℤ) :
    IsIntDualFeasible Ω' M π_int = (∀ C ∈ Ω', ∑ i ∈ C.1.nodes, π_int i ≤ (M : ℤ)) := by rfl

@[simp, grind =] lemma isIntDualFeasible_iff [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q : V → ℝ} {Ω' : Finset (FeasibleCycle G t q)} {M : ℕ} {π_int : V → ℤ} :
    IsIntDualFeasible Ω' M π_int ↔ ∀ C ∈ Ω', ∑ i ∈ C.1.nodes, π_int i ≤ (M : ℤ) := by rfl

/-- Exact integer `(MP)` dual feasibility over all feasible cycles `Ω`. -/
def IsIntMPDualFeasible [DecidableEq V] (G : SimpleGraph V) (t : V → V → ℝ) (q : V → ℝ)
    (M : ℕ) (π_int : V → ℤ) : Prop :=
  ∀ C : FeasibleCycle G t q, ∑ i ∈ C.1.nodes, π_int i ≤ (M : ℤ)

lemma isIntMPDualFeasible_def [DecidableEq V] (G : SimpleGraph V) (t : V → V → ℝ) (q : V → ℝ)
    (M : ℕ) (π_int : V → ℤ) :
    IsIntMPDualFeasible G t q M π_int =
      (∀ C : FeasibleCycle G t q, ∑ i ∈ C.1.nodes, π_int i ≤ (M : ℤ)) := by rfl

@[simp, grind =] lemma isIntMPDualFeasible_iff [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q : V → ℝ} {M : ℕ} {π_int : V → ℤ} :
    IsIntMPDualFeasible G t q M π_int ↔
      ∀ C : FeasibleCycle G t q, ∑ i ∈ C.1.nodes, π_int i ≤ (M : ℤ) := by rfl

/-- Componentwise monotonicity: rounding down after scaling never increases any dual coordinate. -/
theorem repairedDual_le {M : ℕ} (hM : 0 < M) (π : V → ℝ) (i : V) :
    repairedDual M π i ≤ π i := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [repairedDual_apply, scaledIntDual_apply, div_le_iff₀ hMpos, mul_comm (π i) (M : ℝ)]
  exact Int.floor_le ((M : ℝ) * π i)

/-- Aggregate monotonicity (`main.tex:740–741`): the repaired dual bound is at most the unsafe
dual objective `∑ i, π i`. -/
theorem sum_repairedDual_le [Fintype V] {M : ℕ} (hM : 0 < M) (π : V → ℝ) :
    ∑ i : V, repairedDual M π i ≤ ∑ i : V, π i :=
  Finset.sum_le_sum fun i _ ↦ repairedDual_le hM π i

private lemma sum_int_le_iff_sum_div_le_one {S : Finset V} {M : ℕ} (hM : 0 < M)
    (π_int : V → ℤ) :
    ∑ i ∈ S, π_int i ≤ (M : ℤ) ↔ ∑ i ∈ S, (π_int i : ℝ) / (M : ℝ) ≤ 1 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [← Finset.sum_div, div_le_one hMpos, ← Int.cast_sum]
  exact_mod_cast Iff.rfl

/-- Exact integer `(DRMP)` feasibility of `π_int` is equivalent to real `(DRMP)` feasibility of
the scaled vector `fun i ↦ (π_int i : ℝ) / M`. -/
theorem isIntDualFeasible_iff_scaled [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {Ω' : Finset (FeasibleCycle G t q)} {M : ℕ} (hM : 0 < M)
    (π_int : V → ℤ) :
    IsIntDualFeasible Ω' M π_int ↔
      LinearProgramming.IsDualFeasible (rmpMatrix Ω') (fun _ ↦ 1)
        (fun i ↦ (π_int i : ℝ) / (M : ℝ)) := by
  rw [isIntDualFeasible_iff, isDualFeasible_rmpMatrix_iff]
  exact forall₂_congr fun C _ ↦ sum_int_le_iff_sum_div_le_one hM π_int

/-- Exact integer `(DRMP)` feasibility of `scaledIntDual M π` is equivalent to `(DRMP)`
feasibility of `repairedDual M π`. -/
theorem isIntDualFeasible_iff_repairedDual [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {Ω' : Finset (FeasibleCycle G t q)} {M : ℕ} (hM : 0 < M)
    (π : V → ℝ) :
    IsIntDualFeasible Ω' M (scaledIntDual M π) ↔
      LinearProgramming.IsDualFeasible (rmpMatrix Ω') (fun _ ↦ 1) (repairedDual M π) :=
  isIntDualFeasible_iff_scaled hM (scaledIntDual M π)

/-- Exact integer `(MP)` dual feasibility is equivalent to real `(MP)` dual feasibility of
`fun i ↦ (π_int i : ℝ) / M`. -/
theorem isIntMPDualFeasible_iff_mpMatrix [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {M : ℕ} (hM : 0 < M) (π_int : V → ℤ) :
    IsIntMPDualFeasible G t q M π_int ↔
      LinearProgramming.IsDualFeasible (mpMatrix G t q) (fun _ ↦ 1)
        (fun i ↦ (π_int i : ℝ) / (M : ℝ)) := by
  rw [isIntMPDualFeasible_iff, isDualFeasible_mpMatrix_iff]
  exact forall_congr' fun C ↦ sum_int_le_iff_sum_div_le_one hM π_int

/-- Exact integer pricing reduced-cost test (`main.tex:715–716`):
$M - \sum_{i \in C} \pi^{\mathrm{int}}_i \ge 0 \iff \overline{c}(\pi^{\mathrm{int}} / M, C) \ge 0$.
-/
theorem intPricing_nonneg_iff [DecidableEq V] {G : SimpleGraph V} {M : ℕ} (hM : 0 < M)
    (π_int : V → ℤ) (C : ElementaryCycle G) :
    0 ≤ (M : ℤ) - ∑ i ∈ C.nodes, π_int i ↔
      0 ≤ reducedCost (fun i ↦ (π_int i : ℝ) / (M : ℝ)) C := by
  rw [sub_nonneg, reducedCost_apply, sub_nonneg]
  exact sum_int_le_iff_sum_div_le_one hM π_int

/-- Recursive scaling loop for Algorithm 1 (`alg:dual-repair`), testing `M = 10^k, ..., 10^0`. -/
noncomputable def dualRepairLoop [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    (Ω' : Finset (FeasibleCycle G t q)) (π : V → ℝ) : ℕ → Option ((V → ℤ) × ℕ)
  | 0 =>
    let π_int := scaledIntDual 1 π
    if ∀ C ∈ Ω', ∑ i ∈ C.1.nodes, π_int i ≤ 1 then some (π_int, 1) else none
  | k + 1 =>
    let M := 10 ^ (k + 1)
    let π_int := scaledIntDual M π
    if ∀ C ∈ Ω', ∑ i ∈ C.1.nodes, π_int i ≤ (M : ℤ) then some (π_int, M)
    else dualRepairLoop Ω' π k

/-- **Algorithm 1 (`alg:dual-repair`, `main.tex:719–739`)**: 16-step dual repair loop testing
`M = 10^15, 10^14, ..., 10^0`. -/
noncomputable def dualRepair [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    (Ω' : Finset (FeasibleCycle G t q)) (π : V → ℝ) : Option ((V → ℤ) × ℕ) :=
  dualRepairLoop Ω' π 15

lemma dualRepair_def [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    (Ω' : Finset (FeasibleCycle G t q)) (π : V → ℝ) :
    dualRepair Ω' π = dualRepairLoop Ω' π 15 := by rfl

/-- Soundness of `dualRepairLoop`: any returned `(π_int, M)` has `1 ≤ M`,
`π_int = scaledIntDual M π`, and exact integer `(DRMP)` feasibility on `Ω'`. -/
theorem dualRepairLoop_sound [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    {Ω' : Finset (FeasibleCycle G t q)} {π : V → ℝ} :
    ∀ {k : ℕ} {π_int : V → ℤ} {M : ℕ},
      dualRepairLoop Ω' π k = some (π_int, M) →
      1 ≤ M ∧ π_int = scaledIntDual M π ∧ IsIntDualFeasible Ω' M π_int
  | 0, π_int, M, h => by
    dsimp only [dualRepairLoop] at h
    split_ifs at h with hfeas
    injection h with hpair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact ⟨le_rfl, rfl, by simpa [isIntDualFeasible_iff] using hfeas⟩
  | k + 1, π_int, M, h => by
    dsimp only [dualRepairLoop] at h
    split_ifs at h with hfeas
    · injection h with hpair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact ⟨Nat.one_le_pow (k + 1) 10 (by decide), rfl, hfeas⟩
    · exact dualRepairLoop_sound h

/-- **Soundness of Algorithm 1 (`alg:dual-repair`)**: whenever `dualRepair Ω' π` returns
`some (π_int, M)`, `M ≥ 1`, `π_int = scaledIntDual M π`, and `IsIntDualFeasible Ω' M π_int`. -/
theorem dualRepair_sound [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ}
    {Ω' : Finset (FeasibleCycle G t q)} {π : V → ℝ} {π_int : V → ℤ} {M : ℕ}
    (h : dualRepair Ω' π = some (π_int, M)) :
    1 ≤ M ∧ π_int = scaledIntDual M π ∧ IsIntDualFeasible Ω' M π_int :=
  dualRepairLoop_sound h

/-- Completeness of `dualRepairLoop`: if some scaling `10^j` (`j ≤ k`) makes `scaledIntDual`
integer dual-feasible on `Ω'`, then `dualRepairLoop Ω' π k` succeeds. -/
theorem dualRepairLoop_some_of_exists [DecidableEq V] {G : SimpleGraph V} {t : V → V → ℝ}
    {q : V → ℝ} {Ω' : Finset (FeasibleCycle G t q)} {π : V → ℝ} :
    ∀ {k : ℕ}, (∃ j ≤ k, IsIntDualFeasible Ω' (10 ^ j) (scaledIntDual (10 ^ j) π)) →
      (dualRepairLoop Ω' π k).isSome
  | 0, ⟨j, hj, hfeas⟩ => by
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    dsimp only [dualRepairLoop]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by simpa [isIntDualFeasible_iff] using hfeas) h]
    rfl
  | k + 1, ⟨j, hj, hfeas⟩ => by
    dsimp only [dualRepairLoop]
    split_ifs with htop
    · rfl
    · rcases eq_or_lt_of_le hj with rfl | hlt
      · exact absurd hfeas htop
      · exact dualRepairLoop_some_of_exists ⟨j, Nat.lt_succ_iff.mp hlt, hfeas⟩

/-- **Safe dual bound from exact integer pricing (`main.tex:715–716`)**: if `0 < M` and exact
integer pricing confirms `IsIntMPDualFeasible G t q M π_int`, then
`(∑ i, π_int i) / M` is a certified lower bound on `(MP)` and its ceiling is `≤ P.card` for
every valid cycle partition `P`. -/
theorem safe_dual_bound_of_intPricing [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {M : ℕ} (hM : 0 < M) {π_int : V → ℤ}
    (hfeas : IsIntMPDualFeasible G t q M π_int) :
    (∀ x : FeasibleCycle G t q → ℝ,
      LinearProgramming.IsPrimalFeasible (mpMatrix G t q) (fun _ ↦ 1) x →
      ((∑ i : V, π_int i : ℤ) : ℝ) / (M : ℝ) ≤ (fun _ ↦ (1 : ℝ)) ⬝ᵥ x) ∧
    (∀ P : Finset (FeasibleCycle G t q), IsCyclePartition P →
      ⌈((∑ i : V, π_int i : ℤ) : ℝ) / (M : ℝ)⌉ ≤ (P.card : ℤ)) := by
  have hdual := (isIntMPDualFeasible_iff_mpMatrix hM π_int).mp hfeas
  have hsum : ∑ i : V, (π_int i : ℝ) / (M : ℝ) = ((∑ i : V, π_int i : ℤ) : ℝ) / (M : ℝ) := by
    rw [← Finset.sum_div, Int.cast_sum]
  refine ⟨fun x hx ↦ ?_, fun P hP ↦ ?_⟩
  · have hwd := LinearProgramming.weak_duality hx hdual
    simpa [dotProduct, hsum] using hwd
  · have hle := dualObj_le_card_of_isCyclePartition hdual hP
    rw [hsum] at hle
    exact Int.ceil_le.mpr (by exact_mod_cast hle)

/-- **Integer-boundary comparison (`main.tex:740–741`)**: the rounded safe bound never exceeds
`⌈∑ i, π i⌉`, and whenever both share the same ceiling, the certified integer lower bound equals
`⌈∑ i, π i⌉`. -/
theorem safe_bound_same_ceil_unless_crosses [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {M : ℕ} (hM : 0 < M) (π : V → ℝ) :
    ⌈∑ i : V, repairedDual M π i⌉ ≤ ⌈∑ i : V, π i⌉ ∧
      (⌈∑ i : V, repairedDual M π i⌉ = ⌈∑ i : V, π i⌉ →
        IsIntMPDualFeasible G t q M (scaledIntDual M π) →
        ∀ P : Finset (FeasibleCycle G t q), IsCyclePartition P →
          ⌈∑ i : V, π i⌉ ≤ (P.card : ℤ)) := by
  refine ⟨Int.ceil_mono (sum_repairedDual_le hM π), fun heq hfeas P hP ↦ ?_⟩
  rw [← heq]
  have hsum : ∑ i : V, repairedDual M π i =
      ((∑ i : V, scaledIntDual M π i : ℤ) : ℝ) / (M : ℝ) := by
    simp only [repairedDual_apply, ← Finset.sum_div, Int.cast_sum]
  rw [hsum]
  exact (safe_dual_bound_of_intPricing hM hfeas).2 P hP

/-! ### 3. Covering Dual Clamping for Triangle-Inequality Nodes (`main.tex:713`) -/

/-- Clamps negative dual values to zero on covering nodes `i ∈ S_cov` before scaling
(`main.tex:713`). -/
def clampCoveringDual [DecidableEq V] (S_cov : Finset V) (π : V → ℝ) : V → ℝ :=
  fun i ↦ if i ∈ S_cov then max 0 (π i) else π i

lemma clampCoveringDual_def [DecidableEq V] (S_cov : Finset V) (π : V → ℝ) :
    clampCoveringDual S_cov π = fun i ↦ if i ∈ S_cov then max 0 (π i) else π i := by rfl

@[simp, grind =] lemma clampCoveringDual_apply [DecidableEq V] (S_cov : Finset V) (π : V → ℝ)
    (i : V) : clampCoveringDual S_cov π i = if i ∈ S_cov then max 0 (π i) else π i := by rfl

/-- Scaling and rounding down a clamped covering dual preserves nonnegativity on `S_cov`. -/
theorem scaledIntDual_clampCoveringDual_nonneg [DecidableEq V] (S_cov : Finset V) (M : ℕ)
    (π : V → ℝ) {i : V} (hi : i ∈ S_cov) :
    0 ≤ scaledIntDual M (clampCoveringDual S_cov π) i := by
  rw [scaledIntDual_apply, clampCoveringDual_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
  exact Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg M) (le_max_left 0 (π i)))

/-- If the clamped scaled dual passes exact integer pricing over `Ω`, then `repairedDual` is dual
feasible for the mixed set-covering/set-partitioning LP and certifies a valid lower bound on it. -/
theorem repairedDual_clampCoveringDual_mixedFeasible_and_bound [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {t : V → V → ℝ} {q : V → ℝ} (S_cov : Finset V) {M : ℕ} (hM : 0 < M)
    (π : V → ℝ)
    (hfeas : IsIntMPDualFeasible G t q M (scaledIntDual M (clampCoveringDual S_cov π))) :
    IsMixedCoverPartDualFeasible G t q S_cov (repairedDual M (clampCoveringDual S_cov π)) ∧
      ∀ x : FeasibleCycle G t q → ℝ, IsMixedCoverPartPrimalFeasible G t q S_cov x →
        ∑ i : V, repairedDual M (clampCoveringDual S_cov π) i ≤
          (fun _ : FeasibleCycle G t q ↦ (1 : ℝ)) ⬝ᵥ x := by
  have hmix : IsMixedCoverPartDualFeasible G t q S_cov
      (repairedDual M (clampCoveringDual S_cov π)) := by
    rw [isMixedCoverPartDualFeasible_iff]
    refine ⟨fun i hi ↦ ?_, fun C ↦ ?_⟩
    · rw [repairedDual_apply]
      exact div_nonneg (by exact_mod_cast scaledIntDual_clampCoveringDual_nonneg S_cov M π hi)
        (Nat.cast_nonneg M)
    · exact isDualFeasible_mpMatrix_iff_reducedCost_nonneg.mp
        ((isIntMPDualFeasible_iff_mpMatrix hM _).mp hfeas) C
  exact ⟨hmix, fun _ hx ↦ mixedCoverPart_weak_duality hx hmix⟩

end DualScalingAndRepair

/-! ### 4. Discrepancy 3 (Cut-Dual Zeroing Sign Error) & Scaled-Integer Cut-Dual Repair -/

section CutDualRepair
variable {V : Type*}

/-- **Discrepancy 3 (`main.tex:746–748`, cut-dual zeroing counterexample)**:
on `K₃` with `t ≡ 1`, `q ≡ 2` and the `(R = Finset.univ, k = 2)` SRC, the pair
`(π ≡ 3/4, μ = 1/2 > 0)` is dual-feasible for the cut-strengthened `(MP)` with dual bound `7/4`,
yet setting `μ ↦ 0` produces a vector `π` that violates `(MP)` dual feasibility on every 2-cycle
(`∑ i ∈ C.nodes, π i = 3/2 > 1`). -/
theorem exists_counterexample_cut_dual_zeroing :
    ∃ (G : SimpleGraph (Fin 3)) (t : Fin 3 → Fin 3 → ℝ) (q π : Fin 3 → ℝ)
      (cuts : ValidCutFamily G t q Unit) (μ : Unit → ℝ) (C2 : FeasibleCycle G t q),
      (∀ u v, t u v = t v u) ∧ (∀ u v, G.Adj u v → 0 ≤ t u v) ∧ (∀ i, 0 < q i) ∧
      0 < μ () ∧
      IsCutMPDualFeasible cuts π μ ∧
      ∑ i : Fin 3, π i - ∑ r : Unit, cuts.cutRhs r * μ r = (7 / 4 : ℝ) ∧
      (1 : ℝ) < ∑ i ∈ C2.1.nodes, π i ∧
      ¬ LinearProgramming.IsDualFeasible (mpMatrix G t q) (fun _ ↦ 1) π ∧
      ¬ IsCutMPDualFeasible cuts π 0 := by
  let G : SimpleGraph (Fin 3) := ⊤
  let t : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1
  let q : Fin 3 → ℝ := fun _ ↦ 2
  let π : Fin 3 → ℝ := fun _ ↦ (3 / 4 : ℝ)
  let cuts : ValidCutFamily G t q Unit :=
    srcValidCutFamily G t q (fun _ ↦ Finset.univ) (fun _ ↦ 2) (fun _ ↦ by decide)
  let μ : Unit → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let C2 : FeasibleCycle G t q :=
    ⟨ElementaryCycle.twoCycle (show G.Adj 0 1 by decide), by
      rw [ElementaryCycle.isLengthFeasible_iff, ElementaryCycle.travelTime_twoCycle,
        ElementaryCycle.critTime_twoCycle]; norm_num [t, q]⟩
  have hcard_le_two : ∀ C : FeasibleCycle G t q, C.1.nodes.card ≤ 2 := fun C ↦ by
    by_contra hgt
    have h3 : 3 ≤ C.1.nodes.card := by omega
    have htime := ElementaryCycle.travelTime_const_one_eq_card_of_two_le C.1 (by omega)
    have hcrit : C.1.critTime q = 2 := by
      rw [ElementaryCycle.critTime_def, Finset.inf'_const]
    have hfeas : C.1.travelTime t ≤ C.1.critTime q :=
      ElementaryCycle.isLengthFeasible_iff.mp C.2
    rw [htime, hcrit] at hfeas
    have h3r : (3 : ℝ) ≤ (C.1.nodes.card : ℝ) := by exact_mod_cast h3
    linarith
  have hdual : IsCutMPDualFeasible cuts π μ := by
    rw [isCutMPDualFeasible_iff]
    refine ⟨fun _ ↦ by norm_num [μ], fun C ↦ ?_⟩
    simp only [cuts, srcValidCutFamily_cutRow, srcCoeff_apply,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, π, μ]
    have h1 := C.1.one_le_card_nodes
    have h2 := hcard_le_two C
    have hcases : C.1.nodes.card = 1 ∨ C.1.nodes.card = 2 := by omega
    rcases hcases with hc | hc <;> rw [hc] <;> norm_num
  have hC2_gt : (1 : ℝ) < ∑ i ∈ C2.1.nodes, π i := by
    have hn : C2.1.nodes = {0, 1} := by simp [C2]
    rw [hn]; norm_num [π]
  refine ⟨G, t, q, π, cuts, μ, C2, fun _ _ ↦ rfl, fun _ _ _ ↦ zero_le_one, fun _ ↦ by norm_num,
    by norm_num [μ], hdual, ?_, hC2_gt, ?_, ?_⟩
  · simp only [Fintype.sum_unique, cuts, srcValidCutFamily_cutRhs, srcRhs_apply, Finset.card_univ,
      Fintype.card_fin, Fin.sum_univ_three, π, μ]
    norm_num
  · rw [isDualFeasible_mpMatrix_iff]; intro hall; linarith [hall C2]
  · rw [isCutMPDualFeasible_iff]; rintro ⟨_, hall⟩
    have h0 := hall C2
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero] at h0
    linarith

/-- Scaled integer cut penalty $\mu^{\mathrm{int}}_r = \lceil M \cdot \mu_r \rceil$ rounded UP
(equivalently $\sigma^{\mathrm{int}}_r = \lfloor M \cdot (-\mu_r) \rfloor \le 0$ rounded down). -/
noncomputable def scaledIntCutPenalty {ι : Type*} (M : ℕ) (μ : ι → ℝ) : ι → ℤ :=
  fun r ↦ ⌈(M : ℝ) * μ r⌉

lemma scaledIntCutPenalty_def {ι : Type*} (M : ℕ) (μ : ι → ℝ) :
    scaledIntCutPenalty M μ = fun r ↦ ⌈(M : ℝ) * μ r⌉ := by rfl

@[simp, grind =] lemma scaledIntCutPenalty_apply {ι : Type*} (M : ℕ) (μ : ι → ℝ) (r : ι) :
    scaledIntCutPenalty M μ r = ⌈(M : ℝ) * μ r⌉ := by rfl

/-- Repaired real cut penalty $\mu^{\mathrm{int}}_r / M = \lceil M \cdot \mu_r \rceil / M$. -/
noncomputable def repairedCutPenalty {ι : Type*} (M : ℕ) (μ : ι → ℝ) : ι → ℝ :=
  fun r ↦ (scaledIntCutPenalty M μ r : ℝ) / (M : ℝ)

lemma repairedCutPenalty_def {ι : Type*} (M : ℕ) (μ : ι → ℝ) :
    repairedCutPenalty M μ = fun r ↦ (scaledIntCutPenalty M μ r : ℝ) / (M : ℝ) := by rfl

@[simp, grind =] lemma repairedCutPenalty_apply {ι : Type*} (M : ℕ) (μ : ι → ℝ) (r : ι) :
    repairedCutPenalty M μ r = (scaledIntCutPenalty M μ r : ℝ) / (M : ℝ) := by rfl

/-- Rounding cut penalties UP guarantees `μ r ≤ repairedCutPenalty M μ r`. -/
theorem le_repairedCutPenalty {ι : Type*} {M : ℕ} (hM : 0 < M) (μ : ι → ℝ) (r : ι) :
    μ r ≤ repairedCutPenalty M μ r := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [repairedCutPenalty_apply, scaledIntCutPenalty_apply, le_div_iff₀ hMpos, mul_comm]
  exact Int.le_ceil ((M : ℝ) * μ r)

/-- Nonnegative cut penalties remain nonnegative after scaling and rounding up. -/
theorem scaledIntCutPenalty_nonneg {ι : Type*} (M : ℕ) {μ : ι → ℝ} (hμ : ∀ r, 0 ≤ μ r) (r : ι) :
    0 ≤ scaledIntCutPenalty M μ r :=
  Int.ceil_nonneg (mul_nonneg (Nat.cast_nonneg M) (hμ r))

/-- Rounding node duals DOWN (`scaledIntDual M π`) and cut penalties UP (`scaledIntCutPenalty M μ`)
preserves exact integer cut-dual feasibility for every scaling factor `M > 0`. -/
theorem isIntCutMPDualFeasible_scaled_of_exact [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {ι : Type*} [Fintype ι] {cuts : ValidCutFamily G t q ι}
    {cutRowInt : ι → FeasibleCycle G t q → ℤ}
    (hrow_eq : ∀ r C, cuts.cutRow r C = (cutRowInt r C : ℝ))
    {M : ℕ} (hM : 0 < M) {π : V → ℝ} {μ : ι → ℝ} (hdual : IsCutMPDualFeasible cuts π μ) :
    ∀ C : FeasibleCycle G t q,
      ∑ i ∈ C.1.nodes, scaledIntDual M π i -
        ∑ r : ι, cutRowInt r C * scaledIntCutPenalty M μ r ≤ (M : ℤ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  intro C
  have hrepaired :
      ∑ i ∈ C.1.nodes, repairedDual M π i -
        ∑ r : ι, cuts.cutRow r C * repairedCutPenalty M μ r ≤ 1 := by
    have h1 : ∑ i ∈ C.1.nodes, repairedDual M π i ≤ ∑ i ∈ C.1.nodes, π i :=
      Finset.sum_le_sum fun i _ ↦ repairedDual_le hM π i
    have h2 : ∑ r : ι, cuts.cutRow r C * μ r ≤
        ∑ r : ι, cuts.cutRow r C * repairedCutPenalty M μ r :=
      Finset.sum_le_sum fun r _ ↦
        mul_le_mul_of_nonneg_left (le_repairedCutPenalty hM μ r) (cuts.cutRow_nonneg r C)
    linarith [(isCutMPDualFeasible_iff.mp hdual).2 C]
  have hdiv :
      (((∑ i ∈ C.1.nodes, scaledIntDual M π i -
          ∑ r : ι, cutRowInt r C * scaledIntCutPenalty M μ r : ℤ) : ℝ) / (M : ℝ)) ≤ 1 := by
    have heq :
        (((∑ i ∈ C.1.nodes, scaledIntDual M π i -
            ∑ r : ι, cutRowInt r C * scaledIntCutPenalty M μ r : ℤ) : ℝ) / (M : ℝ)) =
        ∑ i ∈ C.1.nodes, repairedDual M π i -
          ∑ r : ι, cuts.cutRow r C * repairedCutPenalty M μ r := by
      rw [Int.cast_sub, sub_div, Int.cast_sum, Int.cast_sum, Finset.sum_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Int.cast_mul, hrow_eq r C, repairedCutPenalty_apply, mul_div_assoc]
    rwa [heq]
  rw [div_le_one hMpos] at hdiv
  exact_mod_cast hdiv

/-- **Sharp Repair for Numerically-Safe Cut-Augmented Dual Bounds**:
if `0 < M`, nonnegative integer cut penalties `0 ≤ μ_int r`, and exact integer cut-augmented
pricing verifies
`∑ i ∈ C.1.nodes, π_int i - ∑ r, cutRowInt r C * μ_int r ≤ M` for every `C ∈ Ω`, then
`((∑ i, π_int i) - ∑ r, cutRhsInt r * μ_int r) / M` is a certified lower bound on the
cut-strengthened `(MP)` and its ceiling is `≤ P.card` for every `IsCyclePartition P`. -/
theorem safe_cut_dual_bound_of_intPricing [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {t : V → V → ℝ} {q : V → ℝ} {ι : Type*} [Fintype ι] {cuts : ValidCutFamily G t q ι}
    {cutRowInt : ι → FeasibleCycle G t q → ℤ} {cutRhsInt : ι → ℤ}
    (hrow_eq : ∀ r C, cuts.cutRow r C = (cutRowInt r C : ℝ))
    (hrhs_eq : ∀ r, cuts.cutRhs r = (cutRhsInt r : ℝ))
    {M : ℕ} (hM : 0 < M) {π_int : V → ℤ} {μ_int : ι → ℤ}
    (hμ_nonneg : ∀ r : ι, 0 ≤ μ_int r)
    (hfeas : ∀ C : FeasibleCycle G t q,
      ∑ i ∈ C.1.nodes, π_int i - ∑ r : ι, cutRowInt r C * μ_int r ≤ (M : ℤ)) :
    (∀ x : FeasibleCycle G t q → ℝ, IsCutMPFeasible cuts x →
      (((∑ i : V, π_int i : ℤ) - ∑ r : ι, cutRhsInt r * μ_int r : ℤ) : ℝ) / (M : ℝ) ≤
        (fun _ : FeasibleCycle G t q ↦ (1 : ℝ)) ⬝ᵥ x) ∧
    (∀ P : Finset (FeasibleCycle G t q), IsCyclePartition P →
      ⌈(((∑ i : V, π_int i : ℤ) - ∑ r : ι, cutRhsInt r * μ_int r : ℤ) : ℝ) / (M : ℝ)⌉ ≤
        (P.card : ℤ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let π_r : V → ℝ := fun i ↦ (π_int i : ℝ) / (M : ℝ)
  let μ_r : ι → ℝ := fun r ↦ (μ_int r : ℝ) / (M : ℝ)
  have hdual : IsCutMPDualFeasible cuts π_r μ_r := by
    rw [isCutMPDualFeasible_iff]
    refine ⟨fun r ↦ div_nonneg (by exact_mod_cast hμ_nonneg r) (Nat.cast_nonneg M),
      fun C ↦ ?_⟩
    have hC_real : (((∑ i ∈ C.1.nodes, π_int i -
        ∑ r : ι, cutRowInt r C * μ_int r : ℤ) : ℝ)) ≤ (M : ℝ) := by
      exact_mod_cast hfeas C
    have hC_div : (((∑ i ∈ C.1.nodes, π_int i -
        ∑ r : ι, cutRowInt r C * μ_int r : ℤ) : ℝ)) / (M : ℝ) ≤ 1 :=
      (div_le_one hMpos).mpr hC_real
    have heq :
        (((∑ i ∈ C.1.nodes, π_int i - ∑ r : ι, cutRowInt r C * μ_int r : ℤ) : ℝ)) / (M : ℝ) =
        ∑ i ∈ C.1.nodes, π_r i - ∑ r : ι, cuts.cutRow r C * μ_r r := by
      rw [Int.cast_sub, sub_div, Int.cast_sum, Int.cast_sum, Finset.sum_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Int.cast_mul, hrow_eq r C, mul_div_assoc]
    rwa [← heq]
  have hobj_eq :
      ∑ i : V, π_r i - ∑ r : ι, cuts.cutRhs r * μ_r r =
      (((∑ i : V, π_int i : ℤ) - ∑ r : ι, cutRhsInt r * μ_int r : ℤ) : ℝ) / (M : ℝ) := by
    rw [Int.cast_sub, sub_div, Int.cast_sum, Int.cast_sum, Finset.sum_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Int.cast_mul, hrhs_eq r, mul_div_assoc]
  refine ⟨fun x hx ↦ ?_, fun P hP ↦ ?_⟩
  · have hwd := cutMP_weak_duality hdual hx
    rwa [hobj_eq] at hwd
  · have hle := cutMP_dual_le_card_of_isCyclePartition hdual hP
    rw [hobj_eq] at hle
    exact Int.ceil_le.mpr (by exact_mod_cast hle)

end CutDualRepair

end Papers.arxiv_2607_15837
