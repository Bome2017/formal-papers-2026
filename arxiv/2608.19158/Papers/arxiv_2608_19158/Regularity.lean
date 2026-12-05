module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Jordan Docter, Carmen Strassle,
   Li-Yang Tan, "Quantum Speedups Require Structure or Depth", arXiv:2608.19158,
   https://arxiv.org/abs/2608.19158. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Probability.Azuma
public import Papers.arxiv_2608_19158.Cleanup

import Cslib.Probability.PMF
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Regularity Lemma and Main Parallel Quantum Simulation Theorem

This module formalizes Azuma–Hoeffding (`thm:azuma`, `preliminaries.tex:52-58`), the greedy
decision-tree regularity lemma and its robust variant (`lem:regularity lemma`,
`prop:regularity-progress`, `remark:robust-regularity` in `regularity.tex`), and **Theorem 1**
(`thm:d squared intro`, `intro.tex:170-175`, `query-weight-conj.tex:38`) of `arXiv:2608.19158`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

## Main definitions

* `Papers.arxiv_2608_19158.restrictExpect`, `restrictWeight`, `restrictTotalWeight`: restricted
  averages and total query-weight progress measure `P(π) = ∑_i W_i(π)`.
* `Papers.arxiv_2608_19158.greedyRegularityTree`, `greedyLeafRestrict`, `pathRestrict`,
  `exactRegularSelector`: the greedy decision tree `Simulate` (`fig:regularity-alg`).

## Main results

* `Papers.arxiv_2608_19158.azuma_hoeffding_upper`: Azuma–Hoeffding inequality (`thm:azuma`).
* `Papers.arxiv_2608_19158.regularity_progress`: expected progress at each greedy step
  (`prop:regularity-progress`).
* `Papers.arxiv_2608_19158.robust_regularity_lemma` and `regularity_lemma`: the regularity lemma
  (`lem:regularity lemma`) and its robust variant (`remark:robust-regularity`).
* `Papers.arxiv_2608_19158.regularityTree_approx`: reduction from `η`-regularity concentration to
  classical decision-tree approximation.
* `Papers.arxiv_2608_19158.parallel_quantum_simulation`: **Theorem 1** (`thm:d squared intro`):
  every `d`-round `t`-parallel quantum algorithm can be approximated within `ε` on a `1 - δ`
  fraction of inputs by a classical decision tree of depth `2^{O(d^2)} · (t log(1/δ) / ε)^{O(d)}`.
-/

public section

open scoped BigOperators
open Finset Cslib

namespace Papers.arxiv_2608_19158

/-! ### Azuma–Hoeffding Inequality (`thm:azuma`, `preliminaries.tex:52-58`) -/

/-- **Azuma–Hoeffding inequality** (`thm:azuma`, `preliminaries.tex:52-58`), derived directly from
`Cslib.Probability.PMF.seqProcess_ge_le` for a martingale with step increments `|Z_i - Z_{i-1}| ≤ c`
(hence conditional support interval width at most `2 c`). -/
theorem azuma_hoeffding_upper {α : Type*} (step : ∀ k : ℕ, (Fin k → α) → PMF α)
    (Z : ∀ k : ℕ, (Fin k → α) → ℝ) {c : ℝ} (hc : 0 < c) (D : ℕ) (hD : 0 < D)
    (hmart : ∀ k, k < D → ∀ h ∈ (Cslib.Probability.PMF.seqProcess step k).support,
      ∑' x : α, ((step k h) x).toReal * Z (k + 1) (Fin.snoc h x) = Z k h)
    (hstep : ∀ k, k < D → ∀ h ∈ (Cslib.Probability.PMF.seqProcess step k).support,
      ∀ x ∈ (step k h).support, |Z (k + 1) (Fin.snoc h x) - Z k h| ≤ c)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ((Cslib.Probability.PMF.seqProcess step D).toOuterMeasure
      {h | Z 0 Fin.elim0 + ε ≤ Z D h}).toReal ≤
      Real.exp (-ε ^ 2 / (2 * (D : ℝ) * c ^ 2)) := by
  have h := Cslib.Probability.PMF.seqProcess_ge_le step Z (fun _ ↦ 2 * c) D
    (fun k hk h hh ↦ (hmart k hk h hh).le)
    (fun k hk h hh ↦ ⟨Z k h - c, Z k h + c, by linarith, fun x hx ↦ by
      have habs := abs_le.mp (hstep k hk h hh x hx)
      exact ⟨by linarith, by linarith⟩⟩)
    hε
  refine h.trans_eq (congrArg Real.exp ?_)
  have hsum : ∑ _k ∈ Finset.range D, (2 * c) ^ 2 = 4 * (D : ℝ) * c ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hsum]
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hD)
  field_simp [hD0, hc.ne']
  ring

/-! ### Restriction Expectations & Progress Lemma (`prop:regularity-progress`) -/

/-- Average value of a function `F : (Fin N → Bool) → ℝ` under a restriction `π`
(`𝔼_x[F (restrictInput π x)]`). -/
noncomputable def restrictExpect {N : ℕ} (π : Restriction N) (F : (Fin N → Bool) → ℝ) : ℝ :=
  𝔼 x : Fin N → Bool, F (restrictInput π x)

/-- Expected total query weight `W_i(π) = 𝔼_x[(A|_π).totalIndexWeight x i]` of coordinate `i`
under restriction `π` (`regularity.tex:10,51-55`). -/
noncomputable def ParallelQuantumAlg.restrictWeight {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (π : Restriction N) (i : Fin N) : ℝ :=
  𝔼 x : Fin N → Bool, (A.restrictAlg π).totalIndexWeight x i

/-- Total expected query weight progress measure `P(π) = ∑_i W_i(π)` (`regularity.tex:48`). -/
noncomputable def ParallelQuantumAlg.restrictTotalWeight {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (π : Restriction N) : ℝ :=
  ∑ i : Fin N, A.restrictWeight π i

lemma ParallelQuantumAlg.restrictWeight_nonneg {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (π : Restriction N) (i : Fin N) :
    0 ≤ A.restrictWeight π i :=
  Finset.expect_nonneg fun x _ ↦ (A.restrictAlg π).totalIndexWeight_nonneg x i

lemma ParallelQuantumAlg.restrictTotalWeight_nonneg {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (π : Restriction N) :
    0 ≤ A.restrictTotalWeight π :=
  Finset.sum_nonneg fun i _ ↦ A.restrictWeight_nonneg π i

lemma ParallelQuantumAlg.restrictTotalWeight_le {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (π : Restriction N) :
    A.restrictTotalWeight π ≤ (d : ℝ) * (t : ℝ) := by
  unfold restrictTotalWeight restrictWeight
  rw [← Finset.expect_sum_comm]
  calc 𝔼 x : Fin N → Bool, ∑ i : Fin N, (A.restrictAlg π).totalIndexWeight x i
      ≤ 𝔼 _x : Fin N → Bool, ((d : ℝ) * (t : ℝ)) :=
        Finset.expect_le_expect fun x _ ↦ (A.restrictAlg π).sum_totalIndexWeight_le x
    _ = (d : ℝ) * (t : ℝ) := by simp

lemma ParallelQuantumAlg.restrictWeight_eq_zero_of_isSome {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) {π : Restriction N} {i : Fin N} (h : (π i).isSome) :
    A.restrictWeight π i = 0 := by
  unfold restrictWeight
  have hz : ∀ x : Fin N → Bool, (A.restrictAlg π).totalIndexWeight x i = 0 := fun x ↦ by
    rw [A.restrictAlg_totalIndexWeight, ite_eq_left h]
  simp_rw [hz]; simp

/-- Conditioning a uniform average on coordinate `j` (`π j = none`):
`𝔼_x[F (restrictInput π x)] = (1/2) 𝔼_x[F (restrictInput (π[j:=false]) x)] +
(1/2) 𝔼_x[F (restrictInput (π[j:=true]) x)]`. -/
lemma restrictExpect_split {N : ℕ} (π : Restriction N) {j : Fin N} (hj : π j = none)
    (F : (Fin N → Bool) → ℝ) :
    (restrictExpect (Function.update π j (some false)) F +
      restrictExpect (Function.update π j (some true)) F) / 2 =
      restrictExpect π F := by
  unfold restrictExpect
  have hupd : ∀ (b : Bool) (x : Fin N → Bool),
      restrictInput (Function.update π j (some b)) x =
        restrictInput π (Function.update x j b) := fun b x ↦ by
    funext k
    by_cases hk : k = j
    · subst hk
      rw [restrictInput_eq_of_some (by simp : Function.update π k (some b) k = some b),
        restrictInput_eq_of_none hj]
      simp
    · cases hπk : π k with
      | none =>
        rw [restrictInput_eq_of_none (by simp [Function.update, hk, hπk]),
          restrictInput_eq_of_none hπk]
        simp [Function.update, hk]
      | some c =>
        rw [restrictInput_eq_of_some (b := c) (by simp [Function.update, hk, hπk]),
          restrictInput_eq_of_some hπk]
  simp_rw [hupd]
  have hbij : ∀ b : Bool,
      𝔼 x : Fin N → Bool, F (restrictInput π (Function.update x j b)) =
        2 * 𝔼 x : Fin N → Bool,
          if x j = b then F (restrictInput π x) else 0 := fun b ↦ by
    rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, Finset.card_univ]
    have hcard_pos : (0 : ℝ) < (Fintype.card (Fin N → Bool) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ ↦ false⟩)
    have hsum : ∑ x : Fin N → Bool, F (restrictInput π (Function.update x j b)) =
        2 * ∑ x : Fin N → Bool, if x j = b then F (restrictInput π x) else 0 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin N → Bool ↦ x j = b)]
      have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin N → Bool ↦ x j = b),
          F (restrictInput π (Function.update x j b)) =
          ∑ x : Fin N → Bool, if x j = b then F (restrictInput π x) else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x j = b
        · simp only [hx, ↓reduceIte]
          rw [← hx, Function.update_eq_self]
        · simp [hx]
      have h2 : ∑ x ∈ Finset.univ.filter (fun x : Fin N → Bool ↦ ¬ x j = b),
          F (restrictInput π (Function.update x j b)) =
          ∑ x ∈ Finset.univ.filter (fun x : Fin N → Bool ↦ x j = b),
            F (restrictInput π x) := by
        refine Finset.sum_bij (fun x _ ↦ Function.update x j b) ?_ ?_ ?_ ?_
        · intro x _; simp
        · intro x₁ hx₁ x₂ hx₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
          funext k
          by_cases hk : k = j
          · subst hk
            cases hb : b <;> cases h1 : x₁ k <;> cases h2 : x₂ k <;> simp_all
          · have := congrFun heq k
            simpa [Function.update, hk] using this
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          refine ⟨Function.update y j (!b), by simp, ?_⟩
          funext k
          by_cases hk : k = j
          · subst hk; simp [hy]
          · simp [Function.update, hk]
        · intro _ _; rfl
      rw [h1, h2, Finset.sum_filter]; ring
    rw [hsum]
    field_simp [hcard_pos.ne']
  rw [hbij false, hbij true]
  have hadd : (𝔼 x : Fin N → Bool, if x j = false then F (restrictInput π x) else 0) +
      (𝔼 x : Fin N → Bool, if x j = true then F (restrictInput π x) else 0) =
      𝔼 x : Fin N → Bool, F (restrictInput π x) := by
    rw [← Finset.expect_add_distrib]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    cases x j <;> simp
  linarith

/-- Exact weight splitting under fixing an unfixed coordinate `j` (`regularity.tex:58-63`). -/
lemma ParallelQuantumAlg.restrictWeight_split {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (π : Restriction N) {j : Fin N} (hj : π j = none)
    (i : Fin N) :
    (A.restrictWeight (Function.update π j (some false)) i +
      A.restrictWeight (Function.update π j (some true)) i) / 2 =
      if i = j then 0 else A.restrictWeight π i := by
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [A.restrictWeight_eq_zero_of_isSome (by simp : (Function.update π i (some false) i).isSome),
      A.restrictWeight_eq_zero_of_isSome (by simp : (Function.update π i (some true) i).isSome)]
    ring
  · simp only [hij, ↓reduceIte]
    by_cases hπi : (π i).isSome
    · rw [A.restrictWeight_eq_zero_of_isSome (by simp [hij, hπi]),
        A.restrictWeight_eq_zero_of_isSome (by simp [hij, hπi]),
        A.restrictWeight_eq_zero_of_isSome hπi]
      ring
    · have hrew : ∀ (π' : Restriction N), ¬ (π' i).isSome →
          A.restrictWeight π' i = restrictExpect π' (fun x ↦ A.totalIndexWeight x i) := by
        intro π' hni
        unfold restrictWeight restrictExpect
        refine Finset.expect_congr rfl fun x _ ↦ ?_
        rw [A.restrictAlg_totalIndexWeight, ite_eq_right hni]
      rw [hrew _ (by simp [hij, hπi]), hrew _ (by simp [hij, hπi]), hrew _ hπi]
      exact restrictExpect_split π hj _

/-- **Proposition (`prop:regularity-progress`, `regularity.tex:85-87`)**:
querying an unfixed coordinate `j` reduces the total expected query weight `P(π) = ∑_i W_i(π)` in
expectation by exactly `W_j(π)`. -/
theorem ParallelQuantumAlg.regularity_progress {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (π : Restriction N) {j : Fin N} (hj : π j = none) :
    (A.restrictTotalWeight (Function.update π j (some false)) +
      A.restrictTotalWeight (Function.update π j (some true))) / 2 =
      A.restrictTotalWeight π - A.restrictWeight π j := by
  unfold restrictTotalWeight
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  simp_rw [A.restrictWeight_split π hj]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [↓reduceIte, zero_add]
  have herase : ∑ i ∈ Finset.univ.erase j, (if i = j then (0 : ℝ) else A.restrictWeight π i) =
      ∑ i ∈ Finset.univ.erase j, A.restrictWeight π i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
  rw [herase]
  have hsum := Finset.add_sum_erase Finset.univ (fun i ↦ A.restrictWeight π i) (Finset.mem_univ j)
  linarith

/-! ### Greedy Decision Tree `Simulate` & Regularity Lemma (`lem:regularity lemma`,
  `remark:robust-regularity`) -/

/-- Build the greedy regularity decision tree (`fig:regularity-alg`) of depth at most `rem`
starting from restriction `π`, using a selector `choose : Restriction N → Option (Fin N)` and
labelling each leaf by `𝔼_y[f(restrictInput π y)]`. -/
noncomputable def greedyRegularityTree {N : ℕ} (f : (Fin N → Bool) → ℝ)
    (choose : Restriction N → Option (Fin N)) (π : Restriction N) : ℕ → DecisionTree (Fin N) ℝ
  | 0 => .leaf (restrictExpect π f)
  | rem + 1 =>
    match choose π with
    | none => .leaf (restrictExpect π f)
    | some i =>
        .node i
          (greedyRegularityTree f choose (Function.update π i (some false)) rem)
          (greedyRegularityTree f choose (Function.update π i (some true)) rem)

/-- Leaf restriction reached by input `x` in `greedyRegularityTree` starting from `π` with budget
`rem`. -/
def greedyLeafRestrict {N : ℕ} (choose : Restriction N → Option (Fin N))
    (π : Restriction N) : ℕ → (Fin N → Bool) → Restriction N
  | 0, _ => π
  | rem + 1, x =>
    match choose π with
    | none => π
    | some i => greedyLeafRestrict choose (Function.update π i (some (x i))) rem x

lemma greedyRegularityTree_depth_le {N : ℕ} (f : (Fin N → Bool) → ℝ)
    (choose : Restriction N → Option (Fin N)) (π : Restriction N) (rem : ℕ) :
    (greedyRegularityTree f choose π rem).depth ≤ rem := by
  induction rem generalizing π with
  | zero => simp [greedyRegularityTree]
  | succ rem ih =>
    simp only [greedyRegularityTree]
    cases choose π with
    | none => simp
    | some i =>
      simp only [DecisionTree.depth_node]
      have h1 := ih (Function.update π i (some false))
      have h2 := ih (Function.update π i (some true))
      omega

lemma greedyRegularityTree_eval {N : ℕ} (f : (Fin N → Bool) → ℝ)
    (choose : Restriction N → Option (Fin N)) (π : Restriction N) (rem : ℕ) (x : Fin N → Bool) :
    (greedyRegularityTree f choose π rem).eval x =
      restrictExpect (greedyLeafRestrict choose π rem x) f := by
  induction rem generalizing π with
  | zero => rfl
  | succ rem ih =>
    simp only [greedyRegularityTree, greedyLeafRestrict]
    cases choose π with
    | none => rfl
    | some i =>
      cases hxi : x i <;> simp [DecisionTree.eval_node, hxi, ih]

/-- Path restriction determined by a sequence of `k` bit outcomes `h : Fin k → Bool`. -/
def pathRestrict {N : ℕ} (choose : Restriction N → Option (Fin N)) (π₀ : Restriction N) :
    (k : ℕ) → (Fin k → Bool) → Restriction N
  | 0, _ => π₀
  | k + 1, h =>
    let π := pathRestrict choose π₀ k (Fin.init h)
    match choose π with
    | none => π
    | some i => Function.update π i (some (h (Fin.last k)))

/-- For any selector `choose` that only ever queries unfixed coordinates (`π i = none`), the
uniform average over `x : Fin N → Bool` of any function of the leaf restriction
`greedyLeafRestrict choose π₀ D (restrictInput π₀ x)` equals the uniform average over coin flips
`h : Fin D → Bool` of `pathRestrict choose π₀ D h`! -/
private lemma expect_greedyLeafRestrict_eq_expect_pathRestrict {N : ℕ}
    (choose : Restriction N → Option (Fin N))
    (hvalid : ∀ π i, choose π = some i → π i = none)
    (G : Restriction N → ℝ) (D : ℕ) (π₀ : Restriction N) :
    𝔼 x : Fin N → Bool, G (greedyLeafRestrict choose π₀ D (restrictInput π₀ x)) =
      𝔼 h : Fin D → Bool, G (pathRestrict choose π₀ D h) := by
  induction D generalizing π₀ with
  | zero =>
    simp [greedyLeafRestrict, pathRestrict]
  | succ D ih =>
    cases hch : choose π₀ with
    | none =>
      have hL : ∀ x : Fin N → Bool,
          greedyLeafRestrict choose π₀ (D + 1) (restrictInput π₀ x) = π₀ := fun x ↦ by
        simp [greedyLeafRestrict, hch]
      have hR : ∀ h : Fin (D + 1) → Bool, pathRestrict choose π₀ (D + 1) h = π₀ := by
        intro h
        have hconst : ∀ (m : ℕ) (u : Fin m → Bool), pathRestrict choose π₀ m u = π₀ := by
          intro m u
          induction m with
          | zero => rfl
          | succ m ihm =>
            simp only [pathRestrict, ihm, hch]
        exact hconst (D + 1) h
      simp_rw [hL, hR]
      simp
    | some i =>
      have hi_none : π₀ i = none := hvalid π₀ i hch
      -- Split LHS by `x i = false / true` using `restrictExpect_split`.
      have hL_split :
          𝔼 x : Fin N → Bool, G (greedyLeafRestrict choose π₀ (D + 1) (restrictInput π₀ x)) =
          (𝔼 x : Fin N → Bool,
              G (greedyLeafRestrict choose (Function.update π₀ i (some false)) D
                (restrictInput (Function.update π₀ i (some false)) x)) +
            𝔼 x : Fin N → Bool,
              G (greedyLeafRestrict choose (Function.update π₀ i (some true)) D
                (restrictInput (Function.update π₀ i (some true)) x))) / 2 := by
        symm
        have hstep : ∀ (b : Bool) (x : Fin N → Bool),
            greedyLeafRestrict choose π₀ (D + 1)
              (restrictInput (Function.update π₀ i (some b)) x) =
            greedyLeafRestrict choose (Function.update π₀ i (some b)) D
              (restrictInput (Function.update π₀ i (some b)) x) := fun b x ↦ by
          simp only [greedyLeafRestrict, hch]
          have hbit : restrictInput (Function.update π₀ i (some b)) x i = b :=
            restrictInput_eq_of_some (by simp)
          rw [hbit]
        have h := restrictExpect_split π₀ hi_none (fun z ↦ G (greedyLeafRestrict choose π₀ (D +
          1) z))
        unfold restrictExpect at h
        simp_rw [hstep] at h
        exact h
      -- Split RHS by the FIRST coin `h 0 = false / true` using `Fin.consEquiv`.
      have hpath_cons : ∀ (k : ℕ) (b : Bool) (u : Fin k → Bool),
          pathRestrict choose π₀ (k + 1) (Fin.cons b u) =
            pathRestrict choose (Function.update π₀ i (some b)) k u := by
        intro k
        induction k with
        | zero =>
          intro b u
          simp only [pathRestrict, hch]
          rfl
        | succ m ihm =>
          intro b u
          have hinit : Fin.init (Fin.cons (α := fun _ ↦ Bool) b u) =
              Fin.cons (α := fun _ ↦ Bool) b (Fin.init u) := by
            ext k; cases k using Fin.cases <;> rfl
          have hlast : (Fin.cons (α := fun _ ↦ Bool) b u) (Fin.last (m + 1)) = u (Fin.last m) := by
            rw [← Fin.succ_last, Fin.cons_succ]
          conv_lhs => rw [pathRestrict]
          conv_rhs => rw [pathRestrict]
          rw [hinit, hlast, ihm b (Fin.init u)]
      have hR_split :
          𝔼 h : Fin (D + 1) → Bool, G (pathRestrict choose π₀ (D + 1) h) =
          (𝔼 u : Fin D → Bool, G (pathRestrict choose (Function.update π₀ i (some false)) D u) +
            𝔼 u : Fin D → Bool, G (pathRestrict choose (Function.update π₀ i (some true)) D u)) /
            2 := by
        rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
          Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.card_univ]
        have hsum : ∑ h : Fin (D + 1) → Bool, G (pathRestrict choose π₀ (D + 1) h) =
            (∑ u : Fin D → Bool,
              G (pathRestrict choose (Function.update π₀ i (some false)) D u)) +
            (∑ u : Fin D → Bool,
              G (pathRestrict choose (Function.update π₀ i (some true)) D u)) := by
          have heq := Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (D + 1) ↦ Bool))
            (fun h ↦ G (pathRestrict choose π₀ (D + 1) h))
          rw [← heq, Fintype.sum_prod_type, Fintype.sum_bool]
          simp only [Fin.consEquiv_apply, hpath_cons]
          ring
        have hcard : (Fintype.card (Fin (D + 1) → Bool) : ℝ) =
            2 * (Fintype.card (Fin D → Bool) : ℝ) := by
          simp [Fintype.card_pi, pow_succ']
        have hcpos : (0 : ℝ) < (Fintype.card (Fin D → Bool) : ℝ) :=
          Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ ↦ false⟩)
        rw [hsum, hcard]
        field_simp [hcpos.ne']
      rw [hL_split, hR_split, ih (Function.update π₀ i (some false)),
        ih (Function.update π₀ i (some true))]

/-- Also relate conditional expectation of any function `H x` along leaves of `greedyRegularityTree`
to the uniform average over `x`: `𝔼_x[H (restrictInput (leaf x) x)]` — specifically, for any
predicate `P : Restriction N → (Fin N → Bool) → Prop`, the uniform probability that
`P (leaf x) x` holds equals `𝔼_x[unifProbPred (fun y ↦ P (leaf x) (restrictInput (leaf x) y))]`! -/
lemma expect_leaf_cond {N : ℕ} (choose : Restriction N → Option (Fin N))
    (hvalid : ∀ π i, choose π = some i → π i = none)
    (G : Restriction N → (Fin N → Bool) → ℝ) (D : ℕ) (π₀ : Restriction N) :
    𝔼 x : Fin N → Bool,
      G (greedyLeafRestrict choose π₀ D (restrictInput π₀ x)) (restrictInput π₀ x) =
    𝔼 x : Fin N → Bool,
      restrictExpect (greedyLeafRestrict choose π₀ D (restrictInput π₀ x))
        (G (greedyLeafRestrict choose π₀ D (restrictInput π₀ x))) := by
  induction D generalizing π₀ with
  | zero =>
    simp [greedyLeafRestrict, restrictExpect]
  | succ D ih =>
    cases hch : choose π₀ with
    | none =>
      have hleaf : ∀ z : Fin N → Bool, greedyLeafRestrict choose π₀ (D + 1) z = π₀ := fun _ ↦ by
        simp [greedyLeafRestrict, hch]
      simp_rw [hleaf, restrictExpect]
      simp
    | some i =>
      have hi_none : π₀ i = none := hvalid π₀ i hch
      have hL := restrictExpect_split π₀ hi_none
        (fun z ↦ G (greedyLeafRestrict choose π₀ (D + 1) z) z)
      have hR := restrictExpect_split π₀ hi_none
        (fun z ↦ restrictExpect (greedyLeafRestrict choose π₀ (D + 1) z)
          (G (greedyLeafRestrict choose π₀ (D + 1) z)))
      have hstep : ∀ (b : Bool) (x : Fin N → Bool),
          greedyLeafRestrict choose π₀ (D + 1)
            (restrictInput (Function.update π₀ i (some b)) x) =
          greedyLeafRestrict choose (Function.update π₀ i (some b)) D
            (restrictInput (Function.update π₀ i (some b)) x) := fun b x ↦ by
        simp only [greedyLeafRestrict, hch]
        have hbit : restrictInput (Function.update π₀ i (some b)) x i = b :=
          restrictInput_eq_of_some (by simp)
        rw [hbit]
      change restrictExpect π₀ (fun z ↦ G (greedyLeafRestrict choose π₀ (D + 1) z) z) =
        restrictExpect π₀ (fun z ↦ restrictExpect (greedyLeafRestrict choose π₀ (D + 1) z)
          (G (greedyLeafRestrict choose π₀ (D + 1) z)))
      rw [← hL, ← hR]
      have hrewL : ∀ b : Bool,
          restrictExpect (Function.update π₀ i (some b))
            (fun z ↦ G (greedyLeafRestrict choose π₀ (D + 1) z) z) =
          𝔼 x : Fin N → Bool,
            G (greedyLeafRestrict choose (Function.update π₀ i (some b)) D
              (restrictInput (Function.update π₀ i (some b)) x))
              (restrictInput (Function.update π₀ i (some b)) x) := fun b ↦ by
        unfold restrictExpect; simp_rw [hstep]
      have hrewR : ∀ b : Bool,
          restrictExpect (Function.update π₀ i (some b))
            (fun z ↦ restrictExpect (greedyLeafRestrict choose π₀ (D + 1) z)
              (G (greedyLeafRestrict choose π₀ (D + 1) z))) =
          𝔼 x : Fin N → Bool,
            restrictExpect (greedyLeafRestrict choose (Function.update π₀ i (some b)) D
              (restrictInput (Function.update π₀ i (some b)) x))
              (G (greedyLeafRestrict choose (Function.update π₀ i (some b)) D
                (restrictInput (Function.update π₀ i (some b)) x))) := fun b ↦ by
        change 𝔼 x : Fin N → Bool, _ = _
        simp_rw [hstep]
      rw [hrewL false, hrewL true, hrewR false, hrewR true,
        ih (Function.update π₀ i (some false)), ih (Function.update π₀ i (some true))]

/-- **Robust Regularity Lemma** (`lem:regularity lemma` + `remark:robust-regularity`,
`regularity.tex:8-123`):
for any `d`-round `t`-parallel quantum query algorithm `A` (`d, t ≥ 1`), parameters `η > 0`,
`δ > 0`, slack factor `c ∈ (0, 1]`, and ANY selector `choose : Restriction N → Option (Fin N)`
that picks an unfixed coordinate of weight `> c * η` whenever `¬ (A|_π).IsRegular η` (and returns
`none` when `(A|_π).IsRegular η`), the greedy decision tree of depth
`D = ⌈2 (d t)^2 max(1, ln(1/δ)) / (c η)^2⌉ + ⌈2 d t / (c η)⌉ + 1`
satisfies `Pr_x[(A|_{leaf(x)}).IsRegular η] ≥ 1 - δ`. -/
theorem robust_regularity_lemma {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (hd : 1 ≤ d) (ht : 1 ≤ t)
    {η δ c : ℝ} (hη : 0 < η) (hδ : 0 < δ) (hc : 0 < c)
    (choose : Restriction N → Option (Fin N))
    (hnone : ∀ π, choose π = none → (A.restrictAlg π).IsRegular η)
    (hsome : ∀ π i, choose π = some i → π i = none ∧ c * η ≤ A.restrictWeight π i) :
    let D := Nat.ceil (2 * ((d : ℝ) * (t : ℝ)) ^ 2 * max 1 (Real.log (1 / δ)) / (c * η) ^ 2) +
      Nat.ceil (2 * ((d : ℝ) * (t : ℝ)) / (c * η)) + 1
    unifProbPred (fun x : Fin N → Bool ↦
      ¬ (A.restrictAlg (greedyLeafRestrict choose (fun _ ↦ none) D x)).IsRegular η) ≤ δ := by
  intro D
  have hdt_pos : (0 : ℝ) < (d : ℝ) * (t : ℝ) := by positivity
  have hcη_pos : (0 : ℝ) < c * η := by positivity
  have hD_pos : 0 < D := Nat.succ_pos _
  have hD_ge1 : 2 * ((d : ℝ) * (t : ℝ)) / (c * η) ≤ (D : ℝ) := by
    have h1 : 2 * ((d : ℝ) * (t : ℝ)) / (c * η) ≤
        (Nat.ceil (2 * ((d : ℝ) * (t : ℝ)) / (c * η)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * ((d : ℝ) * (t : ℝ)) / (c * η)) : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (2 * ((d : ℝ) * (t : ℝ)) / (c * η)) ≤ D)
    exact h1.trans h2
  have hD_ge2 : 2 * ((d : ℝ) * (t : ℝ)) ^ 2 * max 1 (Real.log (1 / δ)) / (c * η) ^ 2 ≤ (D : ℝ) := by
    have h1 : 2 * ((d : ℝ) * (t : ℝ)) ^ 2 * max 1 (Real.log (1 / δ)) / (c * η) ^ 2 ≤
        (Nat.ceil (2 * ((d : ℝ) * (t : ℝ)) ^ 2 * max 1 (Real.log (1 / δ)) / (c * η) ^ 2) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (2 * ((d : ℝ) * (t : ℝ)) ^ 2 * max 1 (Real.log (1 / δ)) /
        (c * η) ^ 2) : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast (by omega :
        Nat.ceil (2 * ((d : ℝ) * (t : ℝ)) ^ 2 * max 1 (Real.log (1 / δ)) / (c * η) ^ 2) ≤ D)
    exact h1.trans h2
  -- Define the martingale `Z k h = P(π_k(h)) + ∑_{j < k} η_j(h)` along uniform coin flips.
  let step : ∀ k : ℕ, (Fin k → Bool) → PMF Bool := fun _ _ ↦
    Cslib.Probability.PMF.uniformOfFintype Bool
  let stepDrop : (k : ℕ) → (Fin k → Bool) → ℝ := fun k h ↦
    match choose (pathRestrict choose (fun _ ↦ none) k h) with
    | none => 0
    | some i => A.restrictWeight (pathRestrict choose (fun _ ↦ none) k h) i
  let pref : ∀ (k : ℕ) (h : Fin k → Bool) (j : Fin k), Fin j.val → Bool :=
    fun _ h j m ↦ h ⟨m.val, lt_trans m.isLt j.isLt⟩
  let Z : (k : ℕ) → (Fin k → Bool) → ℝ := fun k h ↦
    A.restrictTotalWeight (pathRestrict choose (fun _ ↦ none) k h) +
      ∑ j : Fin k, stepDrop j.val (pref k h j)
  have hZ_step : ∀ (k : ℕ) (h : Fin k → Bool) (b : Bool),
      Z (k + 1) (Fin.snoc h b) - Z k h =
        A.restrictTotalWeight (pathRestrict choose (fun _ ↦ none) (k + 1) (Fin.snoc h b)) -
          A.restrictTotalWeight (pathRestrict choose (fun _ ↦ none) k h) + stepDrop k h := by
    intro k h b
    simp only [Z, Fin.sum_univ_castSucc, Fin.val_castSucc]
    have hsum_eq : ∑ j : Fin k, stepDrop j.val (pref (k + 1) (Fin.snoc h b) j.castSucc) =
        ∑ j : Fin k, stepDrop j.val (pref k h j) := by
      refine Finset.sum_congr rfl fun j _ ↦ congrArg (stepDrop j.val) (funext fun m ↦ ?_)
      simp [pref, Fin.snoc, lt_trans m.isLt j.isLt]
    have hlast_eq : pref (k + 1) (Fin.snoc h b) (Fin.last k) = h := by
      funext m
      simp [pref, Fin.snoc]
    have hlast_drop : stepDrop (Fin.last k).val (pref (k + 1) (Fin.snoc h b) (Fin.last k)) =
        stepDrop k h := congrArg (stepDrop k) hlast_eq
    rw [hsum_eq, hlast_drop]
    ring
  have hmart : ∀ k, k < D → ∀ h ∈ (Cslib.Probability.PMF.seqProcess step k).support,
      ∑' b : Bool, ((step k h) b).toReal * Z (k + 1) (Fin.snoc h b) ≤ Z k h := by
    intro k _ h _
    rw [tsum_fintype, Fintype.sum_bool]
    have hprob : ∀ b : Bool, ((step k h) b).toReal = 1 / 2 := fun b ↦ by
      simp [step, Cslib.Probability.PMF.uniformOfFintype_apply]
    simp_rw [hprob]
    have hZ_eq : (1 / 2 : ℝ) * Z (k + 1) (Fin.snoc h true) +
        (1 / 2 : ℝ) * Z (k + 1) (Fin.snoc h false) = Z k h := by
      have hf := hZ_step k h false
      have ht' := hZ_step k h true
      set π := pathRestrict choose (fun _ ↦ none) k h
      have hpath_b : ∀ b : Bool, pathRestrict choose (fun _ ↦ none) (k + 1) (Fin.snoc h b) =
          match choose π with
          | none => π
          | some i => Function.update π i (some b) := fun b ↦ by
        simp [pathRestrict, π, Fin.init_snoc, Fin.snoc_last]
      cases hch : choose π with
      | none =>
        have hdrop : stepDrop k h = 0 := by simp [stepDrop, π, hch]
        rw [hpath_b false, hch, hdrop] at hf
        rw [hpath_b true, hch, hdrop] at ht'
        linarith
      | some i =>
        have hi_none : π i = none := (hsome π i hch).1
        have hdrop : stepDrop k h = A.restrictWeight π i := by simp [stepDrop, π, hch]
        rw [hpath_b false, hch, hdrop] at hf
        rw [hpath_b true, hch, hdrop] at ht'
        have hprog := A.regularity_progress π hi_none
        linarith
    exact hZ_eq.le
  have hrange : ∀ k, k < D → ∀ h ∈ (Cslib.Probability.PMF.seqProcess step k).support,
      ∃ a b : ℝ, b - a ≤ (d : ℝ) * (t : ℝ) ∧
        ∀ x ∈ (step k h).support, Z (k + 1) (Fin.snoc h x) ∈ Set.Icc a b := by
    intro k _ h _
    set S := ∑ j : Fin k, stepDrop j.val (pref k h j) + stepDrop k h
    refine ⟨S, S + (d : ℝ) * (t : ℝ), by ring_nf; exact le_rfl, fun b _ ↦ ?_⟩
    have hstep := hZ_step k h b
    have hZ_eq : Z (k + 1) (Fin.snoc h b) =
        A.restrictTotalWeight (pathRestrict choose (fun _ ↦ none) (k + 1) (Fin.snoc h b)) + S := by
      simp only [Z, S] at hstep ⊢
      linarith
    rw [hZ_eq]
    have h0 := A.restrictTotalWeight_nonneg (pathRestrict choose (fun _ ↦ none) (k + 1)
      (Fin.snoc h b))
    have h1 := A.restrictTotalWeight_le (pathRestrict choose (fun _ ↦ none) (k + 1) (Fin.snoc h b))
    exact ⟨by linarith, by linarith⟩
  -- Apply `seqProcess_ge_le` with `ε_az = (D : ℝ) * (c * η) - (d : ℝ) * (t : ℝ) ≥ 0`.
  set ε_az : ℝ := (D : ℝ) * (c * η) - (d : ℝ) * (t : ℝ)
  have hε_az_ge : (D : ℝ) * (c * η) / 2 ≤ ε_az := by
    have h1 : 2 * ((d : ℝ) * (t : ℝ)) ≤ (D : ℝ) * (c * η) := (div_le_iff₀ hcη_pos).mp hD_ge1
    linarith
  have hε_az_nn : 0 ≤ ε_az := (by positivity : (0 : ℝ) ≤ (D : ℝ) * (c * η) / 2).trans hε_az_ge
  have haz := Cslib.Probability.PMF.seqProcess_ge_le step Z (fun _ ↦ (d : ℝ) * (t : ℝ)) D
    hmart hrange hε_az_nn
  -- Show `seqProcess step D` is uniform on `Fin D → Bool`.
  have hseq_unif : ∀ (h : Fin D → Bool),
      Cslib.Probability.PMF.seqProcess step D h = ((2 : ENNReal) ^ D)⁻¹ := fun h ↦ by
    rw [Cslib.Probability.PMF.seqProcess_apply]
    simp [step, Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.inv_pow]
  -- If `choose` returns `none` at step `m`, `pathRestrict` stays frozen thereafter.
  have hpath_freeze : ∀ (m : ℕ) (u : Fin m → Bool),
      choose (pathRestrict choose (fun _ ↦ none) m u) = none →
      ∀ (n : ℕ) (h : Fin n → Bool) (hmn : m ≤ n),
        (∀ j : Fin m, h ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩ = u j) →
        pathRestrict choose (fun _ ↦ none) n h = pathRestrict choose (fun _ ↦ none) m u := by
    intro m u hu n
    induction n with
    | zero =>
      intro h hmn heq
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst hm0
      have hhu : h = u := Subsingleton.elim h u
      subst hhu; rfl
    | succ n ihn =>
      intro h hmn heq
      by_cases heqm : m = n + 1
      · subst heqm
        have hhu : h = u := funext fun j ↦ heq j
        subst hhu; rfl
      · have hmn' : m ≤ n := by omega
        have hprev := ihn (Fin.init h) hmn' (fun j ↦ by
          simpa [Fin.init] using heq j)
        simp only [pathRestrict, hprev, hu]
  -- If the leaf restriction at `h` is NOT `η`-regular, every step `j < D` dropped by `≥ c * η`.
  have hbad_to_Z : ∀ h : Fin D → Bool,
      ¬ (A.restrictAlg (pathRestrict choose (fun _ ↦ none) D h)).IsRegular η →
      Z 0 Fin.elim0 + ε_az ≤ Z D h := by
    intro h hnotreg
    have hstep_ge : ∀ j : Fin D, c * η ≤ stepDrop j.val (pref D h j) := fun j ↦ by
      simp only [stepDrop]
      cases hch : choose (pathRestrict choose (fun _ ↦ none) j.val (pref D h j)) with
      | none =>
        have hfr := hpath_freeze j.val (pref D h j) hch D h j.isLt.le (fun m ↦ rfl)
        exact absurd (hnone _ (by rwa [hfr])) hnotreg
      | some i => exact (hsome _ i hch).2
    have hsum_ge : (D : ℝ) * (c * η) ≤ ∑ j : Fin D, stepDrop j.val (pref D h j) := by
      calc (D : ℝ) * (c * η) = ∑ _j : Fin D, (c * η) := by simp
        _ ≤ ∑ j : Fin D, stepDrop j.val (pref D h j) :=
          Finset.sum_le_sum fun j _ ↦ hstep_ge j
    have hZ0 : Z 0 Fin.elim0 ≤ (d : ℝ) * (t : ℝ) := by
      simp only [Z, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact A.restrictTotalWeight_le _
    have hP_nn : 0 ≤ A.restrictTotalWeight (pathRestrict choose (fun _ ↦ none) D h) :=
      A.restrictTotalWeight_nonneg _
    change Z 0 Fin.elim0 + ((D : ℝ) * (c * η) - (d : ℝ) * (t : ℝ)) ≤
      A.restrictTotalWeight (pathRestrict choose (fun _ ↦ none) D h) +
        ∑ j : Fin D, stepDrop j.val (pref D h j)
    linarith
  -- Relate `unifProbPred` on inputs to `(seqProcess step D).toOuterMeasure` on paths.
  classical
  have hunif_eq : unifProbPred (fun x : Fin N → Bool ↦
      ¬ (A.restrictAlg (greedyLeafRestrict choose (fun _ ↦ none) D x)).IsRegular η) =
      𝔼 h : Fin D → Bool,
        if ¬ (A.restrictAlg (pathRestrict choose (fun _ ↦ none) D h)).IsRegular η then
          (1 : ℝ) else 0 := by
    rw [unifProbPred_eq_expect]
    have hvalid : ∀ π i, choose π = some i → π i = none := fun π i hi ↦ (hsome π i hi).1
    have h := expect_greedyLeafRestrict_eq_expect_pathRestrict choose hvalid
      (fun π ↦ if ¬ (A.restrictAlg π).IsRegular η then (1 : ℝ) else 0) D (fun _ ↦ none)
    have hri : ∀ x : Fin N → Bool, restrictInput (fun _ ↦ none) x = x := fun x ↦ by
      funext i; exact restrictInput_eq_of_none rfl
    simpa only [hri] using h
  have houter_eq : ∀ S : Set (Fin D → Bool),
      ((Cslib.Probability.PMF.seqProcess step D).toOuterMeasure S).toReal =
        𝔼 h : Fin D → Bool, if h ∈ S then (1 : ℝ) else 0 := fun S ↦ by
    classical
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    have hne : ∀ h : Fin D → Bool,
        S.indicator (Cslib.Probability.PMF.seqProcess step D) h ≠ ⊤ := fun h ↦ by
      by_cases hh : h ∈ S
      · rw [Set.indicator_of_mem hh, hseq_unif]
        exact ENNReal.inv_ne_top.mpr (by positivity)
      · rw [Set.indicator_of_notMem hh]; exact ENNReal.zero_ne_top
    rw [ENNReal.toReal_sum fun h _ ↦ hne h, Finset.expect_eq_sum_div_card, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    by_cases hh : h ∈ S
    · rw [Set.indicator_of_mem hh, hseq_unif, ENNReal.toReal_inv, ENNReal.toReal_pow]
      simp [hh]
    · rw [Set.indicator_of_notMem hh]
      simp [hh]
  -- Bound the Azuma exponential by `δ`.
  have hexp_le : Real.exp (-2 * ε_az ^ 2 / ∑ _k ∈ Finset.range D, ((d : ℝ) * (t : ℝ)) ^ 2) ≤ δ := by
    have hsum_sq : ∑ _k ∈ Finset.range D, ((d : ℝ) * (t : ℝ)) ^ 2 =
        (D : ℝ) * ((d : ℝ) * (t : ℝ)) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_sq]
    have hD_pos_r : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
    have hdt2_pos : (0 : ℝ) < ((d : ℝ) * (t : ℝ)) ^ 2 := sq_pos_of_pos hdt_pos
    have hfrac : Real.log (1 / δ) ≤ 2 * ε_az ^ 2 / ((D : ℝ) * ((d : ℝ) * (t : ℝ)) ^ 2) := by
      have h1 : ((D : ℝ) * (c * η) / 2) ^ 2 ≤ ε_az ^ 2 :=
        pow_le_pow_left₀ (by positivity) hε_az_ge 2
      have h2 : 2 * ((d : ℝ) * (t : ℝ)) ^ 2 * max 1 (Real.log (1 / δ)) ≤
          (D : ℝ) * (c * η) ^ 2 := (div_le_iff₀ (sq_pos_of_pos hcη_pos)).mp hD_ge2
      have h3 : max 1 (Real.log (1 / δ)) ≤ (D : ℝ) * (c * η) ^ 2 / (2 * ((d : ℝ) * (t : ℝ)) ^ 2) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      have h4 : (D : ℝ) * (c * η) ^ 2 / (2 * ((d : ℝ) * (t : ℝ)) ^ 2) =
          2 * ((D : ℝ) * (c * η) / 2) ^ 2 / ((D : ℝ) * ((d : ℝ) * (t : ℝ)) ^ 2) := by
        field_simp [hD_pos_r.ne', hdt_pos.ne']
      have h5 : 2 * ((D : ℝ) * (c * η) / 2) ^ 2 / ((D : ℝ) * ((d : ℝ) * (t : ℝ)) ^ 2) ≤
          2 * ε_az ^ 2 / ((D : ℝ) * ((d : ℝ) * (t : ℝ)) ^ 2) := by gcongr
      exact (le_max_right 1 (Real.log (1 / δ))).trans (h3.trans (h4.le.trans h5))
    have hlog_neg : -2 * ε_az ^ 2 / ((D : ℝ) * ((d : ℝ) * (t : ℝ)) ^ 2) ≤ Real.log δ := by
      have hlog_inv : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
      have hneg : -2 * ε_az ^ 2 / ((D : ℝ) * ((d : ℝ) * (t : ℝ)) ^ 2) =
          -(2 * ε_az ^ 2 / ((D : ℝ) * ((d : ℝ) * (t : ℝ)) ^ 2)) := by ring
      linarith
    calc Real.exp (-2 * ε_az ^ 2 / ((D : ℝ) * ((d : ℝ) * (t : ℝ)) ^ 2))
        ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hlog_neg
      _ = δ := Real.exp_log hδ
  calc unifProbPred (fun x : Fin N → Bool ↦
          ¬ (A.restrictAlg (greedyLeafRestrict choose (fun _ ↦ none) D x)).IsRegular η)
      = 𝔼 h : Fin D → Bool,
          if ¬ (A.restrictAlg (pathRestrict choose (fun _ ↦ none) D h)).IsRegular η then
            (1 : ℝ) else 0 := hunif_eq
    _ ≤ 𝔼 h : Fin D → Bool,
          if h ∈ {h | Z 0 Fin.elim0 + ε_az ≤ Z D h} then (1 : ℝ) else 0 := by
        refine Finset.expect_le_expect fun h _ ↦ ?_
        by_cases h1 : ¬ (A.restrictAlg (pathRestrict choose (fun _ ↦ none) D h)).IsRegular η
        · have h2 : h ∈ {h | Z 0 Fin.elim0 + ε_az ≤ Z D h} := hbad_to_Z h h1
          simp [h1, h2]
        · simp only [h1, ↓reduceIte]
          split_ifs <;> norm_num
    _ = ((Cslib.Probability.PMF.seqProcess step D).toOuterMeasure
          {h | Z 0 Fin.elim0 + ε_az ≤ Z D h}).toReal := (houter_eq _).symm
    _ ≤ Real.exp (-2 * ε_az ^ 2 / ∑ _k ∈ Finset.range D, ((d : ℝ) * (t : ℝ)) ^ 2) := haz
    _ ≤ δ := hexp_le

/-- Noncomputable exact selector for `lem:regularity lemma`: picks any unfixed coordinate with
expected query weight strictly exceeding `η`, or `none` when `A|_π` is `η`-regular. -/
noncomputable def exactRegularSelector {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (η : ℝ) (π : Restriction N) : Option (Fin N) :=
  let := Classical.propDecidable
  if h : ∃ i : Fin N, π i = none ∧ η < A.restrictWeight π i then some h.choose else none

lemma exactRegularSelector_none {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) {η : ℝ} (hη : 0 ≤ η) (π : Restriction N)
    (h : exactRegularSelector A η π = none) :
    (A.restrictAlg π).IsRegular η := by
  rw [ParallelQuantumAlg.isRegular_iff]
  intro i
  change A.restrictWeight π i ≤ η
  by_cases hπ : (π i).isSome
  · rw [A.restrictWeight_eq_zero_of_isSome hπ]; exact hη
  · have hnone : π i = none := Option.not_isSome_iff_eq_none.mp hπ
    by_contra hgt
    push Not at hgt
    have hex : ∃ j : Fin N, π j = none ∧ η < A.restrictWeight π j := ⟨i, hnone, hgt⟩
    unfold exactRegularSelector at h
    rw [dite_eq_left hex] at h
    exact Option.some_ne_none _ h

lemma exactRegularSelector_some {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (η : ℝ) (π : Restriction N) (i : Fin N)
    (h : exactRegularSelector A η π = some i) :
    π i = none ∧ η < A.restrictWeight π i := by
  unfold exactRegularSelector at h
  by_cases hex : ∃ j : Fin N, π j = none ∧ η < A.restrictWeight π j
  · rw [dite_eq_left hex] at h
    have hi : hex.choose = i := Option.some.inj h
    rw [← hi]
    exact hex.choose_spec
  · rw [dite_eq_right hex] at h
    exact (Option.some_ne_none _ h.symm).elim

/-- **Regularity Lemma** (`lem:regularity lemma`, `regularity.tex:42-46`):
for any `d`-round `t`-parallel quantum algorithm `A` (`d, t ≥ 1`) and `η, δ > 0`, the greedy
decision tree of depth `D = ⌈2 (d t)^2 max(1, ln(1/δ)) / η^2⌉ + ⌈2 d t / η⌉ + 1` leaves at least
a `1 - δ` fraction of inputs at `η`-regular restrictions `A|_π`. -/
theorem regularity_lemma {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (hd : 1 ≤ d) (ht : 1 ≤ t)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    let D := Nat.ceil (2 * ((d : ℝ) * (t : ℝ)) ^ 2 * max 1 (Real.log (1 / δ)) / η ^ 2) +
      Nat.ceil (2 * ((d : ℝ) * (t : ℝ)) / η) + 1
    unifProbPred (fun x : Fin N → Bool ↦
      ¬ (A.restrictAlg (greedyLeafRestrict (exactRegularSelector A η)
        (fun _ ↦ none) D x)).IsRegular η) ≤ δ := by
  have h := robust_regularity_lemma A hd ht hη hδ zero_lt_one (exactRegularSelector A η)
    (fun π hnone ↦ exactRegularSelector_none A hη.le π hnone)
    (fun π i hsome ↦ by
      obtain ⟨h1, h2⟩ := exactRegularSelector_some A η π i hsome
      exact ⟨h1, by linarith⟩)
  simpa only [one_mul] using h

/-- General reduction from `η`-regularity concentration to classical decision-tree approximation
(`regularity.tex:13-40`, `query-weight-conj.tex:20-23`). -/
theorem regularityTree_approx {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (choose : Restriction N → Option (Fin N))
    (hvalid : ∀ π i, choose π = some i → π i = none)
    (D : ℕ) {η ε δ₁ δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (hreg_prob : unifProbPred (fun x : Fin N → Bool ↦
      ¬ (A.restrictAlg (greedyLeafRestrict choose (fun _ ↦ none) D x)).IsRegular η) ≤ δ₁)
    (hconc : ∀ π : Restriction N, (A.restrictAlg π).IsRegular η →
      unifProbPred (fun y : Fin N → Bool ↦
        ε ≤ |(A.restrictAlg π).acceptProb y - 𝔼 z : Fin N → Bool, (A.restrictAlg π).acceptProb z|) ≤
        δ₂) :
    unifProbPred (fun x : Fin N → Bool ↦
      ε ≤ |(greedyRegularityTree A.acceptProb choose (fun _ ↦ none) D).eval x - A.acceptProb x|) ≤
      δ₁ + δ₂ := by
  classical
  let G : Restriction N → (Fin N → Bool) → ℝ := fun π z ↦
    if ε ≤ |restrictExpect π A.acceptProb - A.acceptProb z| then 1 else 0
  have hcond := expect_leaf_cond choose hvalid G D (fun _ ↦ none)
  have hri : ∀ x : Fin N → Bool, restrictInput (fun _ ↦ none) x = x := fun x ↦ by
    funext i; exact restrictInput_eq_of_none rfl
  simp_rw [hri] at hcond
  have hlhs : unifProbPred (fun x : Fin N → Bool ↦
        ε ≤ |(greedyRegularityTree A.acceptProb choose (fun _ ↦ none) D).eval x - A.acceptProb x|) =
      𝔼 x : Fin N → Bool, G (greedyLeafRestrict choose (fun _ ↦ none) D x) x := by
    rw [unifProbPred_eq_expect]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    simp only [G, greedyRegularityTree_eval]
  have hpt : ∀ x : Fin N → Bool,
      restrictExpect (greedyLeafRestrict choose (fun _ ↦ none) D x)
        (G (greedyLeafRestrict choose (fun _ ↦ none) D x)) ≤
      (if ¬ (A.restrictAlg (greedyLeafRestrict choose (fun _ ↦ none) D x)).IsRegular η then
        (1 : ℝ) else 0) + δ₂ := fun x ↦ by
    set π := greedyLeafRestrict choose (fun _ ↦ none) D x
    by_cases hreg : (A.restrictAlg π).IsRegular η
    · simp only [hreg, not_true_eq_false, ↓reduceIte, zero_add]
      have heq : restrictExpect π (G π) =
          unifProbPred (fun y : Fin N → Bool ↦
            ε ≤ |(A.restrictAlg π).acceptProb y -
              𝔼 z : Fin N → Bool, (A.restrictAlg π).acceptProb z|) := by
        rw [unifProbPred_eq_expect]
        unfold restrictExpect
        refine Finset.expect_congr rfl fun y _ ↦ ?_
        simp only [G, restrictExpect, ParallelQuantumAlg.restrictAlg_acceptProb, abs_sub_comm]
      rw [heq]
      exact hconc π hreg
    · simp only [hreg, not_false_eq_true, ↓reduceIte]
      have hle1 : restrictExpect π (G π) ≤ 1 := by
        unfold restrictExpect
        calc 𝔼 y : Fin N → Bool, G π (restrictInput π y)
            ≤ 𝔼 _y : Fin N → Bool, (1 : ℝ) :=
              Finset.expect_le_expect fun y _ ↦ by simp only [G]; split_ifs <;> norm_num
          _ = 1 := by simp
      linarith
  have hbad_eq : unifProbPred (fun x : Fin N → Bool ↦
      ¬ (A.restrictAlg (greedyLeafRestrict choose (fun _ ↦ none) D x)).IsRegular η) =
      𝔼 x : Fin N → Bool,
        if ¬ (A.restrictAlg (greedyLeafRestrict choose (fun _ ↦ none) D x)).IsRegular η then
          (1 : ℝ) else 0 := by
    rw [unifProbPred_eq_expect]
  calc unifProbPred (fun x : Fin N → Bool ↦
          ε ≤ |(greedyRegularityTree A.acceptProb choose (fun _ ↦ none) D).eval x -
            A.acceptProb x|)
      = 𝔼 x : Fin N → Bool, G (greedyLeafRestrict choose (fun _ ↦ none) D x) x := hlhs
    _ = 𝔼 x : Fin N → Bool,
          restrictExpect (greedyLeafRestrict choose (fun _ ↦ none) D x)
            (G (greedyLeafRestrict choose (fun _ ↦ none) D x)) := hcond
    _ ≤ 𝔼 x : Fin N → Bool,
          ((if ¬ (A.restrictAlg (greedyLeafRestrict choose (fun _ ↦ none) D x)).IsRegular η then
            (1 : ℝ) else 0) + δ₂) := Finset.expect_le_expect fun x _ ↦ hpt x
    _ = (𝔼 x : Fin N → Bool,
          if ¬ (A.restrictAlg (greedyLeafRestrict choose (fun _ ↦ none) D x)).IsRegular η then
            (1 : ℝ) else 0) + δ₂ := by
        rw [Finset.expect_add_distrib, Finset.expect_const (by simp)]
    _ = unifProbPred (fun x : Fin N → Bool ↦
          ¬ (A.restrictAlg (greedyLeafRestrict choose (fun _ ↦ none) D x)).IsRegular η) + δ₂ := by
        rw [hbad_eq]
    _ ≤ δ₁ + δ₂ := add_le_add hreg_prob le_rfl

/-! ### Theorem 1: Classical Simulation of Parallel Quantum Algorithms (`thm:d squared intro`) -/

private lemma log_div_two_le_two_mul {δ : ℝ} (hδ : 0 < δ) :
    max 1 (Real.log (1 / (δ / 2))) ≤ 2 * max 1 (Real.log (1 / δ)) := by
  have heq : 1 / (δ / 2) = 2 * (1 / δ) := by field_simp [hδ.ne']
  rw [heq, Real.log_mul (by norm_num) (by positivity)]
  have h1 : 1 ≤ max 1 (Real.log (1 / δ)) := le_max_left _ _
  have h2 : Real.log (1 / δ) ≤ max 1 (Real.log (1 / δ)) := le_max_right _ _
  have h3 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  exact max_le (by linarith) (by linarith)

/-- **Theorem 1 (`thm:d squared intro`, `intro.tex:170-175`, `query-weight-conj.tex:38`)**:
every `d`-round `t`-parallel quantum query algorithm `A` (`d, t ≥ 1`) can be approximated to within
additive error `ε > 0` on at least a `1 - δ` fraction of inputs by a classical decision tree `T`
of depth at most `2^{215 d^2} · (t · max(1, ln(1/δ)) / min(1, ε))^{25 d}`. -/
theorem parallel_quantum_simulation {N t d : ℕ} {W : Type*} [Fintype W]
    (A : ParallelQuantumAlg N t d W) (hd : 1 ≤ d) (ht : 1 ≤ t)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ T : DecisionTree (Fin N) ℝ,
      (T.depth : ℝ) ≤ (2 : ℝ) ^ (215 * d ^ 2) *
        ((t : ℝ) * max 1 (Real.log (1 / δ)) / min 1 ε) ^ (25 * d) ∧
      unifProbPred (fun x : Fin N → Bool ↦ ε ≤ |T.eval x - A.acceptProb x|) ≤ δ := by
  set L_δ := max 1 (Real.log (1 / δ))
  set L_δ2 := max 1 (Real.log (1 / (δ / 2)))
  set ε₀ := min 1 ε
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one hε
  have hε₀_le1 : ε₀ ≤ 1 := min_le_left 1 ε
  have hLδ1 : 1 ≤ L_δ := le_max_left _ _
  have hLδ2_1 : 1 ≤ L_δ2 := le_max_left _ _
  have hLδ2_le : L_δ2 ≤ 2 * L_δ := log_div_two_le_two_mul hδ
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  set B : ℝ := (t : ℝ) * L_δ / ε₀
  have hB1 : 1 ≤ B := by
    rw [le_div_iff₀ hε₀_pos]
    have h1 : (1 : ℝ) ≤ (t : ℝ) * L_δ := by nlinarith
    linarith
  set η : ℝ := (2 : ℝ) ^ (-(93 * (d : ℤ) ^ 2)) *
    ((t : ℝ) * L_δ2 / ε₀) ^ (-(11 * (d : ℤ)))
  have hη_pos : 0 < η := by positivity
  set D : ℕ := Nat.ceil (2 * ((d : ℝ) * (t : ℝ)) ^ 2 * L_δ2 / η ^ 2) +
    Nat.ceil (2 * ((d : ℝ) * (t : ℝ)) / η) + 1
  let choose := exactRegularSelector A η
  let T := greedyRegularityTree A.acceptProb choose (fun _ ↦ none) D
  refine ⟨T, ?_, ?_⟩
  · -- Bound `T.depth ≤ D ≤ 2^{214 d^2} · B^{25 d}`.
    have hdepth_le : (T.depth : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast greedyRegularityTree_depth_le A.acceptProb choose (fun _ ↦ none) D
    have hη_inv : η⁻¹ ≤ (2 : ℝ) ^ (104 * d ^ 2) * B ^ (11 * d) := by
      have harg_le : (t : ℝ) * L_δ2 / ε₀ ≤ 2 * B := by
        have h1 : (t : ℝ) * L_δ2 / ε₀ ≤ (t : ℝ) * (2 * L_δ) / ε₀ := by gcongr
        have heq : (t : ℝ) * (2 * L_δ) / ε₀ = 2 * B := by simp only [B]; ring
        linarith
      have hη_eq : η⁻¹ = (2 : ℝ) ^ (93 * d ^ 2) * ((t : ℝ) * L_δ2 / ε₀) ^ (11 * d) := by
        simp only [η, mul_inv, zpow_neg, inv_inv]; norm_cast
      rw [hη_eq]
      calc (2 : ℝ) ^ (93 * d ^ 2) * ((t : ℝ) * L_δ2 / ε₀) ^ (11 * d)
          ≤ (2 : ℝ) ^ (93 * d ^ 2) * (2 * B) ^ (11 * d) := by gcongr
        _ = ((2 : ℝ) ^ (93 * d ^ 2) * (2 : ℝ) ^ (11 * d)) * B ^ (11 * d) := by
            rw [mul_pow]; ring
        _ ≤ ((2 : ℝ) ^ (93 * d ^ 2) * (2 : ℝ) ^ (11 * d ^ 2)) * B ^ (11 * d) := by
            have : 11 * d ≤ 11 * d ^ 2 := by nlinarith
            gcongr; norm_num
        _ = (2 : ℝ) ^ (104 * d ^ 2) * B ^ (11 * d) := by
            rw [← pow_add, show 93 * d ^ 2 + 11 * d ^ 2 = 104 * d ^ 2 by ring]
    have hd_pow : (d : ℝ) ≤ (2 : ℝ) ^ d := by
      exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
    have ht_le_B : (t : ℝ) ≤ B := by
      rw [le_div_iff₀ hε₀_pos]
      calc (t : ℝ) * ε₀ ≤ (t : ℝ) * 1 := mul_le_mul_of_nonneg_left hε₀_le1 (by positivity)
        _ = (t : ℝ) * 1 := rfl
        _ ≤ (t : ℝ) * L_δ := mul_le_mul_of_nonneg_left hLδ1 (by positivity)
    have hLδ_le_B : L_δ ≤ B := by
      rw [le_div_iff₀ hε₀_pos]
      calc L_δ * ε₀ ≤ L_δ * 1 := mul_le_mul_of_nonneg_left hε₀_le1 (by positivity)
        _ = 1 * L_δ := by ring
        _ ≤ (t : ℝ) * L_δ := mul_le_mul_of_nonneg_right ht1 (by positivity)
    have hterm1 : 2 * ((d : ℝ) * (t : ℝ)) ^ 2 * L_δ2 / η ^ 2 ≤
        (2 : ℝ) ^ (212 * d ^ 2) * B ^ (25 * d) := by
      have heq : 2 * ((d : ℝ) * (t : ℝ)) ^ 2 * L_δ2 / η ^ 2 =
          2 * (d : ℝ) ^ 2 * (t : ℝ) ^ 2 * L_δ2 * (η⁻¹) ^ 2 := by ring
      rw [heq]
      have hB3 : B ^ 3 ≤ B ^ (3 * d) := pow_le_pow_right₀ hB1 (by omega)
      calc 2 * (d : ℝ) ^ 2 * (t : ℝ) ^ 2 * L_δ2 * (η⁻¹) ^ 2
          ≤ 2 * ((2 : ℝ) ^ d) ^ 2 * B ^ 2 * (2 * B) *
              ((2 : ℝ) ^ (104 * d ^ 2) * B ^ (11 * d)) ^ 2 := by
            have hL2B : L_δ2 ≤ 2 * B := hLδ2_le.trans (by linarith)
            gcongr
        _ = (2 * 2 * (2 : ℝ) ^ (2 * d) * (2 : ℝ) ^ (208 * d ^ 2)) * (B ^ 3 * B ^ (22 * d)) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
            ring
        _ ≤ ((2 : ℝ) ^ (4 * d ^ 2) * (2 : ℝ) ^ (208 * d ^ 2)) * (B ^ (3 * d) * B ^ (22 * d)) := by
            have h2exp : 2 * 2 * (2 : ℝ) ^ (2 * d) ≤ (2 : ℝ) ^ (4 * d ^ 2) := by
              have : 2 * 2 * (2 : ℝ) ^ (2 * d) = (2 : ℝ) ^ (2 + 2 * d) := by
                rw [pow_add]; norm_num
              rw [this]
              exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
            gcongr
        _ = (2 : ℝ) ^ (212 * d ^ 2) * B ^ (25 * d) := by
            rw [← pow_add, ← pow_add, show 4 * d ^ 2 + 208 * d ^ 2 = 212 * d ^ 2 by ring,
              show 3 * d + 22 * d = 25 * d by ring]
    have hterm2 : 2 * ((d : ℝ) * (t : ℝ)) / η ≤ (2 : ℝ) ^ (212 * d ^ 2) * B ^ (25 * d) := by
      have heq : 2 * ((d : ℝ) * (t : ℝ)) / η = 2 * (d : ℝ) * (t : ℝ) * η⁻¹ := by ring
      rw [heq]
      calc 2 * (d : ℝ) * (t : ℝ) * η⁻¹
          ≤ 2 * (2 : ℝ) ^ d * B * ((2 : ℝ) ^ (104 * d ^ 2) * B ^ (11 * d)) := by gcongr
        _ = ((2 : ℝ) ^ (1 + d) * (2 : ℝ) ^ (104 * d ^ 2)) * (B ^ 1 * B ^ (11 * d)) := by
            rw [pow_add, pow_one, pow_one]; ring
        _ = (2 : ℝ) ^ (1 + d + 104 * d ^ 2) * B ^ (1 + 11 * d) := by rw [← pow_add, ← pow_add]
        _ ≤ (2 : ℝ) ^ (212 * d ^ 2) * B ^ (25 * d) := by
            have h1 : 1 + d + 104 * d ^ 2 ≤ 212 * d ^ 2 := by nlinarith
            have h2 : 1 + 11 * d ≤ 25 * d := by omega
            gcongr; norm_num
    have hbig : (1 : ℝ) ≤ (2 : ℝ) ^ (212 * d ^ 2) * B ^ (25 * d) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (212 * d ^ 2) := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ B ^ (25 * d) := one_le_pow₀ hB1
      nlinarith
    have hD_le : (D : ℝ) ≤ 8 * ((2 : ℝ) ^ (212 * d ^ 2) * B ^ (25 * d)) := by
      have hc1 : (Nat.ceil (2 * ((d : ℝ) * (t : ℝ)) ^ 2 * L_δ2 / η ^ 2) : ℝ) <
          2 * ((d : ℝ) * (t : ℝ)) ^ 2 * L_δ2 / η ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      have hc2 : (Nat.ceil (2 * ((d : ℝ) * (t : ℝ)) / η) : ℝ) <
          2 * ((d : ℝ) * (t : ℝ)) / η + 1 := Nat.ceil_lt_add_one (by positivity)
      have hDcast : (D : ℝ) =
          (Nat.ceil (2 * ((d : ℝ) * (t : ℝ)) ^ 2 * L_δ2 / η ^ 2) : ℝ) +
          (Nat.ceil (2 * ((d : ℝ) * (t : ℝ)) / η) : ℝ) + 1 := by
        simp only [D, Nat.cast_add, Nat.cast_one]
      linarith
    have h8 : 8 * ((2 : ℝ) ^ (212 * d ^ 2) * B ^ (25 * d)) ≤
        (2 : ℝ) ^ (215 * d ^ 2) * B ^ (25 * d) := by
      have h8_le : (8 : ℝ) * (2 : ℝ) ^ (212 * d ^ 2) ≤ (2 : ℝ) ^ (215 * d ^ 2) := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
      have hBpos : 0 ≤ B ^ (25 * d) := by positivity
      calc 8 * ((2 : ℝ) ^ (212 * d ^ 2) * B ^ (25 * d))
          = (8 * (2 : ℝ) ^ (212 * d ^ 2)) * B ^ (25 * d) := by ring
        _ ≤ (2 : ℝ) ^ (215 * d ^ 2) * B ^ (25 * d) := mul_le_mul_of_nonneg_right h8_le hBpos
    exact hdepth_le.trans (hD_le.trans h8)
  · -- Approximation guarantee via `regularityTree_approx`, `regularity_lemma`, `rsquared_with_eps`.
    have hreg_prob := regularity_lemma A hd ht hη_pos (by linarith : 0 < δ / 2)
    have happrox := regularityTree_approx A choose
      (fun π i hi ↦ (exactRegularSelector_some A η π i hi).1) D (by linarith : 0 ≤ δ / 2)
      hreg_prob (fun π hπreg ↦
        rsquared_with_eps (A.restrictAlg π) hd ht hε (by linarith : 0 < δ / 2) le_rfl hπreg)
    linarith

end Papers.arxiv_2608_19158
