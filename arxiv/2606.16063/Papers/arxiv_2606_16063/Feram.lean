module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sheshadri, "Contested Cluster
   Selectors: Local Ambiguity, Normal Forms, and Backtracking Cost in Random Constraint
   Satisfaction", arXiv:2606.16063, https://arxiv.org/abs/2606.16063. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.Conditioning
public import CslibFrontier.Probability.MinEntropy
public import Mathlib.Data.Finset.Card
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Free-Order Eraser RAMs and the Ordered FERAM Lower Bound

Formalization of Section 9 (`main.tex:413-460`) of Karthik Sheshadri, *Contested Cluster
Selectors: Local Ambiguity, Normal Forms, and Backtracking Cost in Random Constraint Satisfaction*
(`arXiv:2606.16063`).

## Main definitions

* `Papers.arxiv_2606_16063.FreeOrderERAM`: adaptive read-once eraser RAM model with `S` bits of
  workspace (Definition 9.1, `main.tex:417-419`).
* `Papers.arxiv_2606_16063.OrderedFERAM`: two-block ordered FERAM reading block `X` into an
  `S`-bit transcript before reading block `Y` (`main.tex:418-419,428-431`).
* `Papers.arxiv_2606_16063.condMinEntropy`, `avgCondMinEntropy`: worst-case and average
  conditional min-entropy `H_∞(B | Y)` built on `Cslib.Probability.PMF.minEntropy` and
  `Cslib.Probability.PMF.conditionalSnd`.

## Main results

* `Papers.arxiv_2606_16063.FreeOrderERAM.runFrom_congr_on_rem`: erasure property—items outside
  the unread set cannot affect subsequent computation.
* `Papers.arxiv_2606_16063.FreeOrderERAM.run_eq_toOrderedFERAM`: every two-block ordered
  `FreeOrderERAM` factors identically through an `OrderedFERAM`.
* `Papers.arxiv_2606_16063.orderedFERAM_success_le`: Theorem 9.2 (`main.tex:423-433`),
  deterministic ordered FERAM success probability bound `2 ^ (S + η - k)`.
* `Papers.arxiv_2606_16063.orderedFERAM_success_le_of_avgCondMinEntropy`: generalization of
  Theorem 9.2 to Dodis–Ostrovsky–Reyzin–Smith average conditional min-entropy.
* `Papers.arxiv_2606_16063.randomizedOrderedFERAM_success_le`: Theorem 9.2 for randomized
  ordered FERAMs (`main.tex:432,450`).
* `Papers.arxiv_2606_16063.orderedFERAM_success_lt_half` and
  `Papers.arxiv_2606_16063.randomizedOrderedFERAM_success_lt_half`: Corollary 9.3
  (`main.tex:453-455`), success probability strictly below `1/2` when `S < k - η - 1`.
* `Papers.arxiv_2606_16063.orderedFERAM_tightness_witness`: exact attainment of the bound
  `2 ^ (S - k)` on uniform `k`-bit labels (`η = 0`, `S ≤ k`).
-/

public section

namespace Papers.arxiv_2606_16063

open Cslib.Probability.PMF
open scoped ENNReal

section EraserModel

/-- **Definition 9.1 (`main.tex:417-419`)**: A free-order eraser RAM (`FERAM`) over `m` input
items of type `Atom` with `S` bits of workspace and output type `Out`. At each step it adaptively
chooses an unread index `i ∈ rem`, reads `input i`, updates its `S`-bit state, and erases `i`. -/
structure FreeOrderERAM (Atom : Type*) (m S : ℕ) (Out : Type*) where
  /-- Initial `S`-bit workspace state. -/
  initState : Fin S → Bool
  /-- Adaptive rule choosing the next unread input index from the current state and unread set. -/
  nextIndex : (Fin S → Bool) → (rem : Finset (Fin m)) → rem.Nonempty → {i : Fin m // i ∈ rem}
  /-- Workspace state update after reading index `i` with value `a`. -/
  step : (Fin S → Bool) → Fin m → Atom → (Fin S → Bool)
  /-- Final output extraction from the `S`-bit workspace state after all items are erased. -/
  finish : (Fin S → Bool) → Out

/-- Execute a `FreeOrderERAM` from workspace state `st` on the remaining unread indices `rem`. -/
def FreeOrderERAM.runFrom {Atom Out : Type*} {m S : ℕ}
    (M : FreeOrderERAM Atom m S Out) (input : Fin m → Atom)
    (st : Fin S → Bool) (rem : Finset (Fin m)) : Fin S → Bool :=
  if hrem : rem.Nonempty then
    let idx := M.nextIndex st rem hrem
    let st' := M.step st idx.1 (input idx.1)
    M.runFrom input st' (rem.erase idx.1)
  else
    st
termination_by rem.card
decreasing_by
  exact Finset.card_erase_lt_of_mem idx.2

/-- Run a `FreeOrderERAM` on an entire input `Fin m → Atom`. -/
def FreeOrderERAM.run {Atom Out : Type*} {m S : ℕ}
    (M : FreeOrderERAM Atom m S Out) (input : Fin m → Atom) : Out :=
  M.finish (M.runFrom input M.initState Finset.univ)

/-- **Erasure invariant**: once an index is outside `rem`, its input value can never be read
again; two inputs agreeing on `rem` yield identical final states from any `(st, rem)`. -/
theorem FreeOrderERAM.runFrom_congr_on_rem {Atom Out : Type*} {m S : ℕ}
    (M : FreeOrderERAM Atom m S Out) {input₁ input₂ : Fin m → Atom}
    (st : Fin S → Bool) (rem : Finset (Fin m))
    (hagree : ∀ i ∈ rem, input₁ i = input₂ i) :
    M.runFrom input₁ st rem = M.runFrom input₂ st rem := by
  induction hn : rem.card using Nat.strong_induction_on generalizing st rem with
  | _ n ih =>
    rw [FreeOrderERAM.runFrom, FreeOrderERAM.runFrom]
    split_ifs with hrem
    · dsimp only
      set idx := M.nextIndex st rem hrem
      have hcard : (rem.erase idx.1).card < n := hn ▸ Finset.card_erase_lt_of_mem idx.2
      rw [hagree idx.1 idx.2]
      exact ih _ hcard (M.step st idx.1 (input₂ idx.1)) (rem.erase idx.1)
        (fun i hi ↦ hagree i (Finset.mem_of_mem_erase hi)) rfl
    · rfl

/-- **Two-block ordered FERAM (`main.tex:418-419,428-431`)**: reads block `X` into an `S`-bit
transcript state `T(X) ∈ {0, 1}^S`, then reads block `Y` together with `T(X)` to produce
`decode (transcript x) y`. -/
@[ext]
structure OrderedFERAM (X Y : Type*) (S : ℕ) (Out : Type*) where
  /-- `S`-bit workspace transcript retained after reading block `X`. -/
  transcript : X → (Fin S → Bool)
  /-- Final output computed from the `S`-bit transcript and block `Y`. -/
  decode : (Fin S → Bool) → Y → Out

/-- Output of a deterministic ordered FERAM on input blocks `(x, y)`. -/
def OrderedFERAM.run {X Y Out : Type*} {S : ℕ}
    (M : OrderedFERAM X Y S Out) (x : X) (y : Y) : Out :=
  M.decode (M.transcript x) y

/-- The set `R_y = {g(t, y) : t ∈ {0, 1}^S}` of possible outputs for a fixed second block `y`
(`main.tex:438`). -/
def OrderedFERAM.possibleOutputs {X Y Out : Type*} [DecidableEq Out] {S : ℕ}
    (M : OrderedFERAM X Y S Out) (y : Y) : Finset Out :=
  Finset.univ.image fun t : Fin S → Bool ↦ M.decode t y

/-- Every fixed `y` has at most `2 ^ S` possible outputs (`main.tex:438`). -/
theorem OrderedFERAM.card_possibleOutputs_le {X Y Out : Type*} [DecidableEq Out] {S : ℕ}
    (M : OrderedFERAM X Y S Out) (y : Y) :
    (M.possibleOutputs y).card ≤ 2 ^ S := by
  calc
    (M.possibleOutputs y).card ≤ (Finset.univ : Finset (Fin S → Bool)).card :=
      Finset.card_image_le
    _ = 2 ^ S := by simp

/-- The output `M.run x y` always lies in `M.possibleOutputs y`. -/
theorem OrderedFERAM.run_mem_possibleOutputs {X Y Out : Type*} [DecidableEq Out] {S : ℕ}
    (M : OrderedFERAM X Y S Out) (x : X) (y : Y) :
    M.run x y ∈ M.possibleOutputs y :=
  Finset.mem_image.mpr ⟨M.transcript x, Finset.mem_univ _, rfl⟩

/-- A `FreeOrderERAM` is ordered with respect to block `blockX` if it reads all remaining items of
`blockX` before reading any item outside `blockX` (`main.tex:418-419`). -/
def FreeOrderERAM.IsOrderedFor {Atom Out : Type*} {m S : ℕ}
    (M : FreeOrderERAM Atom m S Out) (blockX : Finset (Fin m)) : Prop :=
  ∀ st rem (hrem : rem.Nonempty), (rem ∩ blockX).Nonempty → (M.nextIndex st rem hrem).1 ∈ blockX

/-- Phase-1 execution of an ordered `FreeOrderERAM` on block `X`, reading only `x : blockX → Atom`
until every index in `blockX` has been erased. -/
private def FreeOrderERAM.runPhaseX {Atom Out : Type*} {m S : ℕ}
    (M : FreeOrderERAM Atom m S Out) (blockX : Finset (Fin m))
    (hord : M.IsOrderedFor blockX) (x : {i : Fin m // i ∈ blockX} → Atom)
    (st : Fin S → Bool) (rem : Finset (Fin m)) : Fin S → Bool :=
  if hX : (rem ∩ blockX).Nonempty then
    have hrem : rem.Nonempty := hX.mono Finset.inter_subset_left
    let idx := M.nextIndex st rem hrem
    have hidxX : idx.1 ∈ blockX := hord st rem hrem hX
    let st' := M.step st idx.1 (x ⟨idx.1, hidxX⟩)
    M.runPhaseX blockX hord x st' (rem.erase idx.1)
  else
    st
termination_by rem.card
decreasing_by
  exact Finset.card_erase_lt_of_mem idx.2

private theorem FreeOrderERAM.runFrom_eq_runPhaseX_then_Y {Atom Out : Type*} {m S : ℕ}
    (M : FreeOrderERAM Atom m S Out) (blockX : Finset (Fin m))
    (hord : M.IsOrderedFor blockX) (input : Fin m → Atom)
    (st : Fin S → Bool) (rem : Finset (Fin m)) (hY : blockXᶜ ⊆ rem) :
    M.runFrom input st rem =
      M.runFrom input (M.runPhaseX blockX hord (fun i ↦ input i.1) st rem) blockXᶜ := by
  induction hn : rem.card using Nat.strong_induction_on generalizing st rem with
  | _ n ih =>
    rw [FreeOrderERAM.runPhaseX]
    split_ifs with hX
    · have hrem : rem.Nonempty := hX.mono Finset.inter_subset_left
      rw [FreeOrderERAM.runFrom, dite_eq_left hrem]
      dsimp only
      set idx := M.nextIndex st rem hrem
      have hidxX : idx.1 ∈ blockX := hord st rem hrem hX
      have hY' : blockXᶜ ⊆ rem.erase idx.1 := by
        intro j hj
        refine Finset.mem_erase.mpr ⟨?_, hY hj⟩
        rintro rfl
        exact (Finset.mem_compl.mp hj) hidxX
      have hcard : (rem.erase idx.1).card < n := hn ▸ Finset.card_erase_lt_of_mem idx.2
      exact ih _ hcard (M.step st idx.1 (input idx.1)) (rem.erase idx.1) hY' rfl
    · have hrem_eq : rem = blockXᶜ := by
        ext i
        constructor
        · intro hi
          rw [Finset.mem_compl]
          intro hiX
          exact hX ⟨i, Finset.mem_inter.mpr ⟨hi, hiX⟩⟩
        · exact fun hi ↦ hY hi
      rw [hrem_eq]

/-- Convert any two-block ordered `FreeOrderERAM` (with nonempty `Atom`) into an `OrderedFERAM`
operating on the split inputs `(blockX → Atom)` and `(blockXᶜ → Atom)`. -/
noncomputable def FreeOrderERAM.toOrderedFERAM {Atom Out : Type*} [Nonempty Atom] {m S : ℕ}
    (M : FreeOrderERAM Atom m S Out) (blockX : Finset (Fin m))
    (hord : M.IsOrderedFor blockX) :
    OrderedFERAM ({i : Fin m // i ∈ blockX} → Atom) ({i : Fin m // i ∈ blockXᶜ} → Atom) S Out where
  transcript x := M.runPhaseX blockX hord x M.initState Finset.univ
  decode t y :=
    M.finish (M.runFrom (fun i ↦ if h : i ∈ blockXᶜ then y ⟨i, h⟩ else Classical.arbitrary Atom)
      t blockXᶜ)

/-- **Two-block factorization**: An ordered `FreeOrderERAM` produces the exact same output as its
induced `OrderedFERAM`. -/
theorem FreeOrderERAM.run_eq_toOrderedFERAM {Atom Out : Type*} [Nonempty Atom] {m S : ℕ}
    (M : FreeOrderERAM Atom m S Out) (blockX : Finset (Fin m))
    (hord : M.IsOrderedFor blockX) (input : Fin m → Atom) :
    M.run input =
      (M.toOrderedFERAM blockX hord).run (fun i ↦ input i.1) (fun j ↦ input j.1) := by
  rw [FreeOrderERAM.run, OrderedFERAM.run, FreeOrderERAM.toOrderedFERAM]
  dsimp only
  rw [M.runFrom_eq_runPhaseX_then_Y blockX hord input M.initState Finset.univ
    (Finset.subset_univ _)]
  congr 1
  refine M.runFrom_congr_on_rem _ blockXᶜ fun i hi ↦ ?_
  simp [hi]

end EraserModel

section ConditionalMinEntropy

variable {Y B : Type*}

/-- Worst-case conditional min-entropy `H_∞(B | Y) = inf_{y ∈ supp(Y)} H_∞(B | Y = y)` in bits,
built on `Cslib.Probability.PMF.minEntropy` and `Cslib.Probability.PMF.conditionalSnd`. -/
noncomputable def condMinEntropy (μ : PMF (Y × B)) : ℝ :=
  ⨅ y : (μ.map Prod.fst).support, minEntropy (conditionalSnd μ y)

private theorem bddBelow_condMinEntropy (μ : PMF (Y × B)) :
    BddBelow (Set.range fun y : (μ.map Prod.fst).support ↦ minEntropy (conditionalSnd μ y)) :=
  ⟨0, by rintro _ ⟨y, rfl⟩; exact minEntropy_nonneg _⟩

/-- Lower bounds on worst-case conditional min-entropy `H_∞(B | Y) ≥ r` hold iff every conditional
probability `P(B = b | Y = y)` for `y ∈ supp(Y)` is at most `2 ^ (-r)` (`main.tex:440-444`). -/
theorem le_condMinEntropy_iff (μ : PMF (Y × B)) {r : ℝ} :
    r ≤ condMinEntropy μ ↔
      ∀ y ∈ (μ.map Prod.fst).support, ∀ b, (conditionalSnd μ y b).toReal ≤ 2 ^ (-r) := by
  have : Nonempty (μ.map Prod.fst).support := (μ.map Prod.fst).support_nonempty.to_subtype
  rw [condMinEntropy, le_ciInf_iff (bddBelow_condMinEntropy μ)]
  constructor
  · intro h y hy b
    exact (le_minEntropy_iff (conditionalSnd μ y)).mp (h ⟨y, hy⟩) b
  · rintro h ⟨y, hy⟩
    exact (le_minEntropy_iff (conditionalSnd μ y)).mpr (h y hy)

/-- Joint probability upper bound from conditional min-entropy: if `r ≤ condMinEntropy μ`, then
`μ (y, b) ≤ (μ.map Prod.fst) y * ENNReal.ofReal (2 ^ (-r))` for all `(y, b)`. -/
theorem joint_apply_le_of_le_condMinEntropy {μ : PMF (Y × B)} {r : ℝ}
    (hr : r ≤ condMinEntropy μ) (y : Y) (b : B) :
    μ (y, b) ≤ (μ.map Prod.fst) y * ENNReal.ofReal (2 ^ (-r)) := by
  by_cases hy : y ∈ (μ.map Prod.fst).support
  · rw [← marginal_mul_conditionalSnd μ y b]
    gcongr
    have hle := (le_condMinEntropy_iff μ).mp hr y hy b
    exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by positivity)).mpr hle
  · have hy0 : (μ.map Prod.fst) y = 0 := (PMF.apply_eq_zero_iff _ _).mpr hy
    have hjb : μ (y, b) = 0 := le_antisymm ((apply_le_map_fst μ y b).trans hy0.le) bot_le
    simp [hjb, hy0]

/-- Dodis–Ostrovsky–Reyzin–Smith average conditional min-entropy
`H̃_∞(B | Y) = -log₂ (∑_y P(Y = y) · 2^(-H_∞(B | Y = y)))` in bits. -/
noncomputable def avgCondMinEntropy [Fintype Y] (μ : PMF (Y × B)) : ℝ :=
  -Real.logb 2
    (∑ y : Y, ((μ.map Prod.fst) y).toReal * (2 : ℝ) ^ (-minEntropy (conditionalSnd μ y)))

private theorem sum_guessProb_pos [Fintype Y] (μ : PMF (Y × B)) :
    0 < ∑ y : Y, ((μ.map Prod.fst) y).toReal * (2 : ℝ) ^ (-minEntropy (conditionalSnd μ y)) := by
  obtain ⟨y₀, hy₀⟩ := (μ.map Prod.fst).support_nonempty
  have hterm : 0 < ((μ.map Prod.fst) y₀).toReal *
      (2 : ℝ) ^ (-minEntropy (conditionalSnd μ y₀)) :=
    mul_pos (ENNReal.toReal_pos hy₀ (PMF.apply_ne_top _ _)) (by positivity)
  exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun y ↦
    ((μ.map Prod.fst) y).toReal * (2 : ℝ) ^ (-minEntropy (conditionalSnd μ y)))
    (fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (by positivity)) (Finset.mem_univ y₀))

/-- Characterization of lower bounds on average conditional min-entropy. -/
theorem le_avgCondMinEntropy_iff [Fintype Y] (μ : PMF (Y × B)) {r : ℝ} :
    r ≤ avgCondMinEntropy μ ↔
      (∑ y : Y, ((μ.map Prod.fst) y).toReal * (2 : ℝ) ^ (-minEntropy (conditionalSnd μ y))) ≤
        (2 : ℝ) ^ (-r) := by
  rw [avgCondMinEntropy, le_neg,
    Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (sum_guessProb_pos μ)]

/-- Worst-case conditional min-entropy never exceeds average conditional min-entropy. -/
theorem condMinEntropy_le_avgCondMinEntropy [Fintype Y] (μ : PMF (Y × B)) :
    condMinEntropy μ ≤ avgCondMinEntropy μ := by
  rw [le_avgCondMinEntropy_iff]
  have hle : ∀ y : Y, ((μ.map Prod.fst) y).toReal *
      (2 : ℝ) ^ (-minEntropy (conditionalSnd μ y)) ≤
      ((μ.map Prod.fst) y).toReal * (2 : ℝ) ^ (-condMinEntropy μ) := by
    intro y
    by_cases hy : y ∈ (μ.map Prod.fst).support
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
      exact neg_le_neg (ciInf_le (bddBelow_condMinEntropy μ) ⟨y, hy⟩)
    · have hy0 : (μ.map Prod.fst) y = 0 := (PMF.apply_eq_zero_iff _ _).mpr hy
      simp [hy0]
  calc
    ∑ y : Y, ((μ.map Prod.fst) y).toReal * (2 : ℝ) ^ (-minEntropy (conditionalSnd μ y))
        ≤ ∑ y : Y, ((μ.map Prod.fst) y).toReal * (2 : ℝ) ^ (-condMinEntropy μ) :=
          Finset.sum_le_sum fun y _ ↦ hle y
    _ = (2 : ℝ) ^ (-condMinEntropy μ) := by
          rw [← Finset.sum_mul, sum_toReal, one_mul]

end ConditionalMinEntropy

section OrderedFERAMLowerBound

variable {X Y Seed : Type*}

private theorem two_rpow_nat_mul_sub (S k : ℕ) (η : ℝ) :
    (2 : ℝ) ^ S * (2 : ℝ) ^ (-((k : ℝ) - η)) = (2 : ℝ) ^ ((S : ℝ) + η - (k : ℝ)) := by
  rw [← Real.rpow_natCast (2 : ℝ) S, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- Conditional-on-`Y` bound from the proof of Theorem 9.2 (`main.tex:445-449`): for each fixed
`y ∈ supp(Y)`, the conditional success probability satisfies
`P(M.run X Y = B | Y = y) ≤ 2 ^ (S + η - k)`. -/
theorem orderedFERAM_cond_success_le {k S : ℕ} {η : ℝ}
    (μ : PMF (X × Y × (Fin k → Bool)))
    (M : OrderedFERAM X Y S (Fin k → Bool))
    (hmin : (k : ℝ) - η ≤ condMinEntropy (μ.map fun t ↦ (t.2.1, t.2.2)))
    {y : Y} (hy : y ∈ (μ.map fun t ↦ t.2.1).support) :
    ((conditionalSnd (μ.map fun t ↦ (t.2.1, (t.1, t.2.2))) y).toOuterMeasure
      {xb | M.run xb.1 y = xb.2}).toReal ≤ (2 : ℝ) ^ ((S : ℝ) + η - (k : ℝ)) := by
  classical
  let μYB : PMF (Y × (Fin k → Bool)) := μ.map fun t ↦ (t.2.1, t.2.2)
  let μY_XB : PMF (Y × (X × (Fin k → Bool))) := μ.map fun t ↦ (t.2.1, (t.1, t.2.2))
  have hYeq₁ : μYB.map Prod.fst = μ.map fun t ↦ t.2.1 := by
    dsimp only [μYB]; rw [PMF.map_comp]; rfl
  have hYeq₂ : μY_XB.map Prod.fst = μ.map fun t ↦ t.2.1 := by
    dsimp only [μY_XB]; rw [PMF.map_comp]; rfl
  have hy₁ : y ∈ (μYB.map Prod.fst).support := by rwa [hYeq₁]
  have hy₂ : y ∈ (μY_XB.map Prod.fst).support := by rwa [hYeq₂]
  have hcondB : (conditionalSnd μY_XB y).map Prod.snd = conditionalSnd μYB y := by
    ext b
    rw [PMF.map_apply, conditionalSnd_apply μYB y hy₁ b, hYeq₁]
    simp_rw [conditionalSnd_apply μY_XB y hy₂, hYeq₂, ENNReal.div_eq_inv_mul]
    have hpull : ∀ xb : X × (Fin k → Bool),
        (if b = xb.2 then ((μ.map fun t ↦ t.2.1) y)⁻¹ * μY_XB (y, xb) else 0) =
          ((μ.map fun t ↦ t.2.1) y)⁻¹ * (if b = xb.2 then μY_XB (y, xb) else 0) :=
      fun xb ↦ by split_ifs <;> simp
    simp_rw [hpull, ENNReal.tsum_mul_left]
    congr 1
    have hproj : μYB = μY_XB.map fun p ↦ (p.1, p.2.2) := by
      dsimp only [μYB, μY_XB]; rw [PMF.map_comp]; rfl
    rw [hproj, PMF.map_apply]
    have hsum : ∑' p : Y × X × (Fin k → Bool), (if (y, b) = (p.1, p.2.2) then μY_XB p else 0) =
        ∑' xb : X × (Fin k → Bool), if b = xb.2 then μY_XB (y, xb) else 0 := by
      rw [tsum_prod']
      rw [tsum_eq_single y]
      · refine tsum_congr fun xb ↦ ?_
        by_cases hb : b = xb.2 <;> simp [hb]
      · intro y' hy'
        have hne : ∀ xb : X × (Fin k → Bool), (y, b) ≠ (y', xb.2) :=
          fun xb h ↦ hy' (congrArg Prod.fst h).symm
        simp [hne]
    convert hsum.symm using 2
    funext p
    split_ifs <;> rfl
  have hsub : {xb : X × (Fin k → Bool) | M.run xb.1 y = xb.2} ⊆
      {xb : X × (Fin k → Bool) | xb.2 ∈ M.possibleOutputs y} := by
    intro xb hxb
    rw [Set.mem_ofPred_eq] at hxb ⊢
    rw [← hxb]
    exact M.run_mem_possibleOutputs xb.1 y
  have hle_enn : (conditionalSnd μY_XB y).toOuterMeasure {xb | M.run xb.1 y = xb.2} ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((S : ℝ) + η - (k : ℝ))) := by
    calc
      (conditionalSnd μY_XB y).toOuterMeasure {xb | M.run xb.1 y = xb.2}
          ≤ (conditionalSnd μY_XB y).toOuterMeasure {xb | xb.2 ∈ M.possibleOutputs y} :=
            (conditionalSnd μY_XB y).toOuterMeasure.mono hsub
      _ = ∑' xb : X × (Fin k → Bool),
            conditionalSnd μY_XB y xb *
              ({b : Fin k → Bool | b ∈ M.possibleOutputs y}).indicator 1 xb.2 := by
            rw [toOuterMeasure_eq_tsum_mul_indicator]
            rfl
      _ = ∑' b : Fin k → Bool,
            conditionalSnd μYB y b *
              ({b : Fin k → Bool | b ∈ M.possibleOutputs y}).indicator 1 b := by
            rw [← hcondB, tsum_map_mul]
      _ = ∑ b ∈ M.possibleOutputs y, conditionalSnd μYB y b := by
            rw [tsum_fintype]
            simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_mem, Finset.univ_inter]
      _ ≤ ∑ _b ∈ M.possibleOutputs y, ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) - η))) := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            have hb := (le_condMinEntropy_iff μYB).mp hmin y hy₁ b
            exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by positivity)).mpr hb
      _ = ((M.possibleOutputs y).card : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) - η))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ S : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) - η))) := by
            gcongr
            exact_mod_cast M.card_possibleOutputs_le y
      _ = ENNReal.ofReal ((2 : ℝ) ^ S * (2 : ℝ) ^ (-((k : ℝ) - η))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
            norm_cast
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((S : ℝ) + η - (k : ℝ))) := by
            rw [two_rpow_nat_mul_sub]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle_enn

/-- **Theorem 9.2 (`main.tex:423-433`, deterministic case)**: Let `(X, Y, B)` be distributed with
`B ∈ {0, 1}^k` and `H_∞(B | Y) ≥ k - η`. Then any deterministic ordered FERAM `M` reading `X` then
`Y` with at most `S` bits of workspace succeeds with probability at most `2 ^ (S + η - k)`. -/
theorem orderedFERAM_success_le {k S : ℕ} {η : ℝ}
    (μ : PMF (X × Y × (Fin k → Bool)))
    (M : OrderedFERAM X Y S (Fin k → Bool))
    (hmin : (k : ℝ) - η ≤ condMinEntropy (μ.map fun t ↦ (t.2.1, t.2.2))) :
    (μ.toOuterMeasure {t | M.run t.1 t.2.1 = t.2.2}).toReal ≤
      (2 : ℝ) ^ ((S : ℝ) + η - (k : ℝ)) := by
  classical
  let μYB : PMF (Y × (Fin k → Bool)) := μ.map fun t ↦ (t.2.1, t.2.2)
  have hsub : {t : X × Y × (Fin k → Bool) | M.run t.1 t.2.1 = t.2.2} ⊆
      {t : X × Y × (Fin k → Bool) | t.2.2 ∈ M.possibleOutputs t.2.1} := by
    intro t ht
    rw [Set.mem_ofPred_eq] at ht ⊢
    rw [← ht]
    exact M.run_mem_possibleOutputs t.1 t.2.1
  have hle_enn : μ.toOuterMeasure {t | M.run t.1 t.2.1 = t.2.2} ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((S : ℝ) + η - (k : ℝ))) := by
    calc
      μ.toOuterMeasure {t | M.run t.1 t.2.1 = t.2.2}
          ≤ μ.toOuterMeasure {t | t.2.2 ∈ M.possibleOutputs t.2.1} :=
            μ.toOuterMeasure.mono hsub
      _ = ∑' t : X × Y × (Fin k → Bool),
            μ t * ({p : Y × (Fin k → Bool) | p.2 ∈ M.possibleOutputs p.1}).indicator 1
              (t.2.1, t.2.2) := by
            rw [toOuterMeasure_eq_tsum_mul_indicator]
            rfl
      _ = ∑' p : Y × (Fin k → Bool),
            μYB p * ({p : Y × (Fin k → Bool) | p.2 ∈ M.possibleOutputs p.1}).indicator 1 p := by
            exact (tsum_map_mul μ (fun t ↦ (t.2.1, t.2.2)) _).symm
      _ = ∑' y : Y, ∑' b : Fin k → Bool,
            μYB (y, b) *
              ({p : Y × (Fin k → Bool) | p.2 ∈ M.possibleOutputs p.1}).indicator 1 (y, b) :=
            tsum_prod'
      _ = ∑' y : Y, ∑ b ∈ M.possibleOutputs y, μYB (y, b) := by
            refine tsum_congr fun y ↦ ?_
            rw [tsum_fintype]
            simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_mem, Finset.univ_inter]
      _ ≤ ∑' y : Y, ∑ _b ∈ M.possibleOutputs y,
            (μYB.map Prod.fst) y * ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) - η))) := by
            refine tsum_le_tsum fun y ↦ Finset.sum_le_sum fun b _ ↦ ?_
            exact joint_apply_le_of_le_condMinEntropy hmin y b
      _ = ∑' y : Y, ((M.possibleOutputs y).card : ℝ≥0∞) *
            ((μYB.map Prod.fst) y * ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) - η)))) := by
            refine tsum_congr fun y ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑' y : Y, ((2 ^ S : ℕ) : ℝ≥0∞) *
            ((μYB.map Prod.fst) y * ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) - η)))) := by
            refine tsum_le_tsum fun y ↦ ?_
            gcongr
            exact_mod_cast M.card_possibleOutputs_le y
      _ = ((2 ^ S : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) - η))) := by
            have hre : ∀ y : Y,
                ((2 ^ S : ℕ) : ℝ≥0∞) *
                  ((μYB.map Prod.fst) y * ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) - η)))) =
                (μYB.map Prod.fst) y *
                  (((2 ^ S : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((2 : ℝ) ^ (-((k : ℝ) - η)))) :=
              fun y ↦ by ring
            simp_rw [hre, ENNReal.tsum_mul_right, (μYB.map Prod.fst).tsum_coe, one_mul]
      _ = ENNReal.ofReal ((2 : ℝ) ^ S * (2 : ℝ) ^ (-((k : ℝ) - η))) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
            norm_cast
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((S : ℝ) + η - (k : ℝ))) := by
            rw [two_rpow_nat_mul_sub]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle_enn

/-- **Generalized Theorem 9.2 (average conditional min-entropy)**: the same upper bound
`2 ^ (S + η - k)` holds under the weaker average conditional min-entropy hypothesis
`H̃_∞(B | Y) ≥ k - η`. -/
theorem orderedFERAM_success_le_of_avgCondMinEntropy [Fintype Y] {k S : ℕ} {η : ℝ}
    (μ : PMF (X × Y × (Fin k → Bool)))
    (M : OrderedFERAM X Y S (Fin k → Bool))
    (hmin : (k : ℝ) - η ≤ avgCondMinEntropy (μ.map fun t ↦ (t.2.1, t.2.2))) :
    (μ.toOuterMeasure {t | M.run t.1 t.2.1 = t.2.2}).toReal ≤
      (2 : ℝ) ^ ((S : ℝ) + η - (k : ℝ)) := by
  classical
  let μYB : PMF (Y × (Fin k → Bool)) := μ.map fun t ↦ (t.2.1, t.2.2)
  have hsub : {t : X × Y × (Fin k → Bool) | M.run t.1 t.2.1 = t.2.2} ⊆
      {t : X × Y × (Fin k → Bool) | t.2.2 ∈ M.possibleOutputs t.2.1} := by
    intro t ht
    rw [Set.mem_ofPred_eq] at ht ⊢
    rw [← ht]
    exact M.run_mem_possibleOutputs t.1 t.2.1
  have hreal : (μ.toOuterMeasure {t | t.2.2 ∈ M.possibleOutputs t.2.1}).toReal =
      ∑ y : Y, ∑ b ∈ M.possibleOutputs y, (μYB (y, b)).toReal := by
    have heq : μ.toOuterMeasure {t | t.2.2 ∈ M.possibleOutputs t.2.1} =
        ∑ y : Y, ∑ b ∈ M.possibleOutputs y, μYB (y, b) := by
      calc
        μ.toOuterMeasure {t | t.2.2 ∈ M.possibleOutputs t.2.1}
            = ∑' t : X × Y × (Fin k → Bool),
                μ t * ({p : Y × (Fin k → Bool) | p.2 ∈ M.possibleOutputs p.1}).indicator 1
                  (t.2.1, t.2.2) := by
              rw [toOuterMeasure_eq_tsum_mul_indicator]; rfl
        _ = ∑' p : Y × (Fin k → Bool),
              μYB p * ({p : Y × (Fin k → Bool) | p.2 ∈ M.possibleOutputs p.1}).indicator 1 p :=
              (tsum_map_mul μ (fun t ↦ (t.2.1, t.2.2)) _).symm
        _ = ∑' y : Y, ∑' b : Fin k → Bool,
              μYB (y, b) *
                ({p : Y × (Fin k → Bool) | p.2 ∈ M.possibleOutputs p.1}).indicator 1 (y, b) :=
              tsum_prod'
        _ = ∑ y : Y, ∑ b ∈ M.possibleOutputs y, μYB (y, b) := by
              rw [tsum_fintype]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [tsum_fintype]
              simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, mul_ite, mul_one, mul_zero,
                Finset.sum_ite_mem, Finset.univ_inter]
    rw [heq, ENNReal.toReal_sum (fun y _ ↦ ENNReal.sum_ne_top.mpr fun b _ ↦ PMF.apply_ne_top _ _)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    exact ENNReal.toReal_sum fun b _ ↦ PMF.apply_ne_top _ _
  have hmono : (μ.toOuterMeasure {t | M.run t.1 t.2.1 = t.2.2}).toReal ≤
      (μ.toOuterMeasure {t | t.2.2 ∈ M.possibleOutputs t.2.1}).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top μ _) (μ.toOuterMeasure.mono hsub)
  have havg := (le_avgCondMinEntropy_iff μYB).mp hmin
  calc
    (μ.toOuterMeasure {t | M.run t.1 t.2.1 = t.2.2}).toReal
        ≤ ∑ y : Y, ∑ b ∈ M.possibleOutputs y, (μYB (y, b)).toReal := hmono.trans_eq hreal
    _ ≤ ∑ y : Y, ∑ _b ∈ M.possibleOutputs y,
          ((μYB.map Prod.fst) y).toReal *
            (2 : ℝ) ^ (-minEntropy (conditionalSnd μYB y)) := by
          refine Finset.sum_le_sum fun y _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          rw [← marginal_mul_conditionalSnd μYB y b, ENNReal.toReal_mul]
          exact mul_le_mul_of_nonneg_left
            (toReal_apply_le_rpow_neg_minEntropy (conditionalSnd μYB y) b)
            ENNReal.toReal_nonneg
    _ = ∑ y : Y, ((M.possibleOutputs y).card : ℝ) *
          (((μYB.map Prod.fst) y).toReal *
            (2 : ℝ) ^ (-minEntropy (conditionalSnd μYB y))) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y : Y, (2 : ℝ) ^ S *
          (((μYB.map Prod.fst) y).toReal *
            (2 : ℝ) ^ (-minEntropy (conditionalSnd μYB y))) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg ENNReal.toReal_nonneg (by positivity))
          exact_mod_cast M.card_possibleOutputs_le y
    _ = (2 : ℝ) ^ S * ∑ y : Y, ((μYB.map Prod.fst) y).toReal *
          (2 : ℝ) ^ (-minEntropy (conditionalSnd μYB y)) := by
          rw [← Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ S * (2 : ℝ) ^ (-((k : ℝ) - η)) :=
          mul_le_mul_of_nonneg_left havg (by positivity)
    _ = (2 : ℝ) ^ ((S : ℝ) + η - (k : ℝ)) := two_rpow_nat_mul_sub S k η

/-- **Theorem 9.2 (`main.tex:432,450`, randomized case)**: For any randomized ordered FERAM drawing
an independent seed `r ~ seedDist`, the success probability is at most `2 ^ (S + η - k)`. -/
theorem randomizedOrderedFERAM_success_le {k S : ℕ} {η : ℝ}
    (μ : PMF (X × Y × (Fin k → Bool)))
    (seedDist : PMF Seed)
    (M : Seed → OrderedFERAM X Y S (Fin k → Bool))
    (hmin : (k : ℝ) - η ≤ condMinEntropy (μ.map fun t ↦ (t.2.1, t.2.2))) :
    ((seedDist.bind fun r ↦ μ.map fun t ↦ (r, t)).toOuterMeasure
      {rt | (M rt.1).run rt.2.1 rt.2.2.1 = rt.2.2.2}).toReal ≤
      (2 : ℝ) ^ ((S : ℝ) + η - (k : ℝ)) := by
  classical
  let E : Set (Seed × X × Y × (Fin k → Bool)) :=
    {rt | (M rt.1).run rt.2.1 rt.2.2.1 = rt.2.2.2}
  have hle_enn : (seedDist.bind fun r ↦ μ.map fun t ↦ (r, t)).toOuterMeasure E ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((S : ℝ) + η - (k : ℝ))) := by
    calc
      (seedDist.bind fun r ↦ μ.map fun t ↦ (r, t)).toOuterMeasure E
          = ∑' rt, (seedDist.bind fun r ↦ μ.map fun t ↦ (r, t)) rt * E.indicator 1 rt :=
            toOuterMeasure_eq_tsum_mul_indicator _ _
      _ = ∑' r : Seed, seedDist r *
            ∑' rt, (μ.map fun t ↦ (r, t)) rt * E.indicator 1 rt :=
            tsum_bind_mul seedDist _ _
      _ = ∑' r : Seed, seedDist r *
            μ.toOuterMeasure {t | (M r).run t.1 t.2.1 = t.2.2} := by
            refine tsum_congr fun r ↦ ?_
            congr 1
            rw [tsum_map_mul, toOuterMeasure_eq_tsum_mul_indicator]
            rfl
      _ ≤ ∑' r : Seed, seedDist r * ENNReal.ofReal ((2 : ℝ) ^ ((S : ℝ) + η - (k : ℝ))) := by
            refine tsum_le_tsum fun r ↦ ?_
            gcongr
            exact (ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top μ _)
              (by positivity)).mpr (orderedFERAM_success_le μ (M r) hmin)
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((S : ℝ) + η - (k : ℝ))) := by
            rw [ENNReal.tsum_mul_right, seedDist.tsum_coe, one_mul]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle_enn

/-- **Corollary 9.3 (`main.tex:453-455`, deterministic case)**: If `S < k - η - 1`, then any
deterministic ordered FERAM succeeds with probability strictly below `1 / 2`. -/
theorem orderedFERAM_success_lt_half {k S : ℕ} {η : ℝ}
    (μ : PMF (X × Y × (Fin k → Bool)))
    (M : OrderedFERAM X Y S (Fin k → Bool))
    (hmin : (k : ℝ) - η ≤ condMinEntropy (μ.map fun t ↦ (t.2.1, t.2.2)))
    (hS : (S : ℝ) < (k : ℝ) - η - 1) :
    (μ.toOuterMeasure {t | M.run t.1 t.2.1 = t.2.2}).toReal < 1 / 2 := by
  have hexp : (S : ℝ) + η - (k : ℝ) < -1 := by linarith
  calc
    (μ.toOuterMeasure {t | M.run t.1 t.2.1 = t.2.2}).toReal
        ≤ (2 : ℝ) ^ ((S : ℝ) + η - (k : ℝ)) := orderedFERAM_success_le μ M hmin
    _ < (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
    _ = 1 / 2 := by norm_num

/-- **Corollary 9.3 (`main.tex:453-455`, randomized case)**: If `S < k - η - 1`, then any
randomized ordered FERAM succeeds with probability strictly below `1 / 2`. -/
theorem randomizedOrderedFERAM_success_lt_half {k S : ℕ} {η : ℝ}
    (μ : PMF (X × Y × (Fin k → Bool)))
    (seedDist : PMF Seed)
    (M : Seed → OrderedFERAM X Y S (Fin k → Bool))
    (hmin : (k : ℝ) - η ≤ condMinEntropy (μ.map fun t ↦ (t.2.1, t.2.2)))
    (hS : (S : ℝ) < (k : ℝ) - η - 1) :
    ((seedDist.bind fun r ↦ μ.map fun t ↦ (r, t)).toOuterMeasure
      {rt | (M rt.1).run rt.2.1 rt.2.2.1 = rt.2.2.2}).toReal < 1 / 2 := by
  have hexp : (S : ℝ) + η - (k : ℝ) < -1 := by linarith
  calc
    ((seedDist.bind fun r ↦ μ.map fun t ↦ (r, t)).toOuterMeasure
        {rt | (M rt.1).run rt.2.1 rt.2.2.1 = rt.2.2.2}).toReal
        ≤ (2 : ℝ) ^ ((S : ℝ) + η - (k : ℝ)) :=
          randomizedOrderedFERAM_success_le μ seedDist M hmin
    _ < (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp
    _ = 1 / 2 := by norm_num

/-- **Joint non-vacuity and tightness witness for Theorem 9.2 and Corollary 9.3**:
For any `S ≤ k`, when `B` is uniform on `{0, 1}^k`, `X = B`, and `Y = ()`, we have
`H_∞(B | Y) = k` (`η = 0`), and the ordered FERAM storing the first `S` bits of `X` achieves
success probability **equal** to `2 ^ (S - k)`. -/
theorem orderedFERAM_tightness_witness (k S : ℕ) (hSk : S ≤ k) :
    let μ : PMF ((Fin k → Bool) × Unit × (Fin k → Bool)) :=
      (uniformOfFintype (Fin k → Bool)).map fun b ↦ (b, (), b)
    let M : OrderedFERAM (Fin k → Bool) Unit S (Fin k → Bool) :=
      { transcript := fun x i ↦ x ⟨i.1, lt_of_lt_of_le i.2 hSk⟩
        decode := fun t _ j ↦ if hj : j.1 < S then t ⟨j.1, hj⟩ else false }
    (k : ℝ) - 0 ≤ condMinEntropy (μ.map fun t ↦ (t.2.1, t.2.2)) ∧
    (μ.toOuterMeasure {t | M.run t.1 t.2.1 = t.2.2}).toReal =
      (2 : ℝ) ^ ((S : ℝ) + 0 - (k : ℝ)) := by
  intro μ M
  have hYB : (μ.map fun t ↦ (t.2.1, t.2.2)) =
      (uniformOfFintype (Fin k → Bool)).map fun b ↦ ((), b) := by
    dsimp only [μ]
    rw [PMF.map_comp]
    rfl
  constructor
  · rw [sub_zero, hYB, le_condMinEntropy_iff]
    intro y hy b
    cases y
    have hfst : (((uniformOfFintype (Fin k → Bool)).map fun b ↦ ((), b)).map Prod.fst) () =
        1 := by
      rw [PMF.map_comp]
      change ((uniformOfFintype (Fin k → Bool)).map fun _ ↦ ()) () = 1
      rw [PMF.map_const, PMF.pure_apply_self]
    rw [conditionalSnd_apply _ () hy b, hfst, div_one]
    have hmap : ((uniformOfFintype (Fin k → Bool)).map fun b ↦ ((), b)) ((), b) =
        uniformOfFintype (Fin k → Bool) b := by
      rw [PMF.map_apply]
      rw [tsum_eq_single b]
      · simp
      · intro b' hb'
        simp [Ne.symm hb']
    rw [hmap, uniformOfFintype_apply]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ENNReal.toReal_inv,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofNat, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_natCast]
  · have hprob : μ.toOuterMeasure {t | M.run t.1 t.2.1 = t.2.2} =
        (uniformOfFintype (Fin k → Bool)).toOuterMeasure
          {b | ∀ j : Fin k, S ≤ j.1 → b j = false} := by
      rw [toOuterMeasure_eq_tsum_mul_indicator, toOuterMeasure_eq_tsum_mul_indicator]
      dsimp only [μ]
      rw [tsum_map_mul]
      refine tsum_congr fun b ↦ ?_
      congr 1
      have hiff : M.run b () = b ↔ ∀ j : Fin k, S ≤ j.1 → b j = false := by
        simp only [OrderedFERAM.run, M, funext_iff]
        constructor
        · intro h j hj
          have hj' := h j
          have hnot : ¬ j.1 < S := not_lt.mpr hj
          simp only [hnot, ↓reduceDIte] at hj'
          exact hj'.symm
        · intro h j
          by_cases hj : j.1 < S
          · simp [hj]
          · simp [hj, (h j (not_lt.mp hj)).symm]
      simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, hiff]
    rw [hprob, toOuterMeasure_apply_toReal]
    have hcard_eq : (Finset.univ.filter fun b : Fin k → Bool ↦
        ∀ j : Fin k, S ≤ j.1 → b j = false).card = 2 ^ S := by
      let f : (Fin S → Bool) → (Fin k → Bool) :=
        fun t j ↦ if hj : j.1 < S then t ⟨j.1, hj⟩ else false
      have hinj : Function.Injective f := by
        intro t₁ t₂ h
        funext i
        have hi := congr_fun h ⟨i.1, lt_of_lt_of_le i.2 hSk⟩
        simpa [f, i.2] using hi
      have hset : (Finset.univ.filter fun b : Fin k → Bool ↦
          ∀ j : Fin k, S ≤ j.1 → b j = false) = Finset.univ.image f := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hb
          refine ⟨fun i ↦ b ⟨i.1, lt_of_lt_of_le i.2 hSk⟩, ?_⟩
          funext j
          by_cases hj : j.1 < S
          · simp [f, hj]
          · simp [f, hj, (hb j (not_lt.mp hj)).symm]
        · rintro ⟨t, rfl⟩ j hj
          have hnot : ¬ j.1 < S := not_lt.mpr hj
          simp [f, hnot]
      rw [hset, Finset.card_image_of_injective _ hinj]
      simp
    simp only [uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ENNReal.toReal_inv, Nat.cast_pow, Nat.cast_ofNat, Set.mem_ofPred_eq]
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofNat, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, hcard_eq]
    rw [add_zero, Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv]
    norm_cast

end OrderedFERAMLowerBound

end Papers.arxiv_2606_16063
