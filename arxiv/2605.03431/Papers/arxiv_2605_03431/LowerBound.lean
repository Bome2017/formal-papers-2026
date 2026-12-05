module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Xu, Mingdong Yang, "An Optimal
   Algorithm for Cardinality-Constrained Diameter Partitioning", arXiv:2605.03431,
   https://arxiv.org/abs/2605.03431. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Computability.QueryComplexity.Randomized
public import Papers.arxiv_2605_03431.Defs
import CslibFrontier.Computability.DecisionTree.Cost
import CslibFrontier.Computability.QueryComplexity.Randomized.Nisan
import CslibFrontier.Computability.QueryComplexity.Threshold
import CslibFrontier.Foundations.Data.BitString.Threshold
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Defs

/-!
# Section 4: `Ω(n²)` Randomized Query Lower Bound (`thm:lower-bound`)

Formalizes **Theorem 4.1** (`thm:lower-bound`) of `arXiv:2605.03431` (*An Optimal Algorithm for
Cardinality-Constrained Diameter Partitioning* by Chao Xu and Mingdong Yang) unconditionally under
standard Lean axioms:

For every even `n = 2m ≥ 4` (hence infinitely many `n`), any randomized edge-weight query
algorithm (`StdSimplex ℝ (Cslib.FreeM (EdgeWeightQuery (2 * m)) _)`) that outputs the exact
optimum of diameter partitioning (or of 2-MDCC) at `c = n / 2` with success probability at least
`2 / 3` (error probability `≤ 1 / 3`) on all `{1, 2}`-valued metrics makes at least
`Nat.choose m 2 / 3 = n (n - 2) / 24 = Ω(n²)` edge-weight queries in the worst case.

The proof follows Section 4 verbatim:
1. Partition `Fin (2 * m)` into `A = {i | i < m}` and `B = {i | m ≤ i}` of equal size `m`.
2. Embed every bitstring `x : Cslib.BitString (Nat.choose m 2)` as a `{1, 2}`-metric weight
   function (`advDiamWeight m x` for diameter partitioning, `advDispWeight m x` for 2-MDCC),
   verifying that both induce genuine Mathlib `MetricSpace (Fin (2 * m))` instances.
3. Prove `optDiam (advDiamWeight m x) m = 2 ↔ Cslib.threshold (Nat.choose m 2) 1 x = true`
   (and `optDisp (advDispWeight m x) m = 1 ↔ Cslib.threshold (Nat.choose m 2) 1 x = true`).
4. Compile any adaptive edge-weight query program `Cslib.FreeM (EdgeWeightQuery (2 * m)) α` into a
   Boolean `Cslib.DecisionTree (Fin (Nat.choose m 2)) Bool` without increasing query cost, push
   forward `μ` into `Cslib.RandomizedDecisionTree`, and invoke
   `Cslib.RandomizedDecisionTree.Computes.exists_one_sub_two_mul_mul_blockSensitivity_le_cost`
   together with `Cslib.QueryComplexity.blockSensitivity_threshold_one_right` from `CslibFrontier`.

## Main definitions

* `EdgeWeightQuery`, `weightOracle`: adaptive real edge-weight query model in `Cslib.FreeM`.
* `IsOneTwoMetric`: predicate asserting that `w` induces a genuine `MetricSpace` taking values in
  `{1, 2}` on all distinct pairs.
* `advDiamWeight`, `advDispWeight`: the adversarial `{1, 2}`-metric families indexed by
  `Cslib.BitString (Nat.choose m 2)`.

## Main results

* `advDiamWeight_isOneTwoMetric`, `advDispWeight_isOneTwoMetric`: both adversarial families are
  genuine `{1, 2}`-metrics.
* `optDiam_advDiamWeight`, `optDisp_advDispWeight`: exact reduction from the `OR` function
  `Cslib.threshold (Nat.choose m 2) 1`.
* `diameterPartition_randomized_query_lower_bound`, `mdcc_randomized_query_lower_bound`:
  **Theorem 4.1 (`thm:lower-bound`)** for diameter partitioning and 2-MDCC (`≥ n(n-2)/24 = Ω(n²)`
  edge-weight queries for all even `n = 2m ≥ 4`).
-/

public section

namespace Papers.arxiv_2605_03431

open Convexity Cslib

/-! ### Part 1: Edge-Weight Query Model and `{1, 2}`-Metrics -/

section QueryModel

/-- Adaptive edge-weight query signature on `n` vertices: querying an unordered pair
`e : Sym2 (Fin n)` returns its real edge weight `w(e) : ℝ`. -/
inductive EdgeWeightQuery (n : ℕ) : Type → Type where
  /-- Query the weight of unordered pair `e`. -/
  | weight (e : Sym2 (Fin n)) : EdgeWeightQuery n ℝ

/-- Honest oracle answering `EdgeWeightQuery` according to edge weight function `w`. -/
@[expose] def weightOracle {n : ℕ} (w : Sym2 (Fin n) → ℝ) :
    {ι : Type} → EdgeWeightQuery n ι → ι
  | _, .weight e => w e

/-- A randomized edge-weight query algorithm on `n` vertices outputting `α`: a finitely supported
distribution (`StdSimplex ℝ`) over adaptive deterministic query programs
`FreeM (EdgeWeightQuery n) α`. -/
abbrev RandomizedEdgeQueryAlg (n : ℕ) (α : Type) : Type 1 :=
  StdSimplex ℝ (FreeM (EdgeWeightQuery n) α)

/-- A weight function `w : Sym2 V → ℝ` is a `{1, 2}`-metric if `w(u, u) = 0`, every distinct pair
has weight in `{1, 2}`, and `w` is realized by a genuine Mathlib `MetricSpace V`. -/
@[expose] def IsOneTwoMetric {V : Type*} (w : Sym2 V → ℝ) : Prop :=
  (∀ u : V, w s(u, u) = 0) ∧
  (∀ u v : V, u ≠ v → w s(u, v) = 1 ∨ w s(u, v) = 2) ∧
  ∃ M : MetricSpace V, ∀ u v : V, M.dist u v = w s(u, v)

/-- Any weight function vanishing on the diagonal and taking values in `{1, 2}` on distinct pairs
defines a genuine `MetricSpace` (triangle inequality `w(xz) ≤ 2 ≤ 1 + 1 ≤ w(xy) + w(yz)`). -/
theorem isOneTwoMetric_of_values {V : Type*} {w : Sym2 V → ℝ}
    (hdiag : ∀ u : V, w s(u, u) = 0)
    (hoff : ∀ u v : V, u ≠ v → w s(u, v) = 1 ∨ w s(u, v) = 2) :
    IsOneTwoMetric w := by
  refine ⟨hdiag, hoff, ?_⟩
  let M : MetricSpace V := {
    dist := fun u v => w s(u, v)
    dist_self := hdiag
    dist_comm := fun u v => by rw [Sym2.eq_swap]
    dist_triangle := fun u v z => by
      by_cases huz : u = z
      · subst huz
        rw [hdiag u]
        have h1 : 0 ≤ w s(u, v) := by
          by_cases huv : u = v
          · rw [huv, hdiag]
          · rcases hoff u v huv with h | h <;> linarith
        have h2 : 0 ≤ w s(v, u) := by
          by_cases hvu : v = u
          · rw [hvu, hdiag]
          · rcases hoff v u hvu with h | h <;> linarith
        linarith
      · by_cases huv : u = v
        · subst huv; rw [hdiag u, zero_add]
        · by_cases hvz : v = z
          · subst hvz; rw [hdiag v, add_zero]
          · rcases hoff u z huz with h1 | h1 <;>
              rcases hoff u v huv with h2 | h2 <;>
              rcases hoff v z hvz with h3 | h3 <;> linarith
    eq_of_dist_eq_zero := fun {u v} h => by
      by_contra hne
      rcases hoff u v hne with h1 | h1 <;> linarith
  }
  exact ⟨M, fun _ _ => rfl⟩

end QueryModel

/-! ### Part 2: Adversarial `{1, 2}`-Metric Families and Exact Reduction from `OR` -/

section AdversarialFamily

/-- Canonical bijection between unordered distinct pairs in `Fin m` and `Fin (Nat.choose m 2)`. -/
private noncomputable def pairEquiv (m : ℕ) :
    { e : Sym2 (Fin m) // ¬ e.IsDiag } ≃ Fin (Nat.choose m 2) :=
  Fintype.equivFinOfCardEq (by
    simpa [Fintype.card_fin] using Sym2.card_subtype_not_diag (α := Fin m))

/-- Map an unordered pair `e : Sym2 (Fin (2 * m))` to `some idx` iff `e` consists of two distinct
vertices in `A = {i | i < m}`, and `none` otherwise. -/
private noncomputable def pairInA (m : ℕ) (e : Sym2 (Fin (2 * m))) :
    Option (Fin (Nat.choose m 2)) := by
  classical
  exact Sym2.lift ⟨fun u v =>
    if h : u ≠ v ∧ u.val < m ∧ v.val < m then
      some (pairEquiv m ⟨s(⟨u.val, h.2.1⟩, ⟨v.val, h.2.2⟩), by
        rw [Sym2.mk_isDiag_iff]
        intro heq
        exact h.1 (Fin.ext (Fin.mk.inj heq))⟩)
    else
      none,
    fun u v => by
      dsimp only
      split_ifs with h1 h2 h3
      · exact congrArg (some ∘ pairEquiv m) (Subtype.ext Sym2.eq_swap)
      · exact False.elim (h2 ⟨h1.1.symm, h1.2.2, h1.2.1⟩)
      · exact False.elim (h1 ⟨h3.1.symm, h3.2.2, h3.2.1⟩)
      · rfl⟩ e

private theorem pairInA_mk_of_memA {m : ℕ} {u v : Fin (2 * m)} (huv : u ≠ v)
    (hu : u.val < m) (hv : v.val < m) :
    pairInA m s(u, v) = some (pairEquiv m ⟨s(⟨u.val, hu⟩, ⟨v.val, hv⟩), by
      rw [Sym2.mk_isDiag_iff]
      intro heq
      exact huv (Fin.ext (Fin.mk.inj heq))⟩) := by
  classical
  simp [pairInA, huv, hu, hv]

private theorem pairInA_mk_none {m : ℕ} {u v : Fin (2 * m)}
    (h : ¬ (u ≠ v ∧ u.val < m ∧ v.val < m)) :
    pairInA m s(u, v) = none := by
  classical
  simp [pairInA, h]

/-- Base constant weight on edges NOT strictly inside `A` (given `bVal` on `B × B` and `crossVal`
on `A × B`). -/
private def baseWeight (m : ℕ) (bVal crossVal : ℝ) (e : Sym2 (Fin (2 * m))) : ℝ :=
  Sym2.lift ⟨fun u v =>
    if u = v then 0
    else if m ≤ u.val ∧ m ≤ v.val then bVal
    else crossVal,
    fun u v => by
      by_cases h : u = v
      · subst h; simp
      · have h' : v ≠ u := Ne.symm h
        simp only [h, h', ↓reduceIte, and_comm]⟩ e

/-- Generic adversarial weight function parameterized by `(aFalseVal, aTrueVal, bVal, crossVal)`. -/
private noncomputable def advWeight (m : ℕ) (aFalseVal aTrueVal bVal crossVal : ℝ)
    (x : BitString (Nat.choose m 2)) (e : Sym2 (Fin (2 * m))) : ℝ :=
  match pairInA m e with
  | some i => if x i then aTrueVal else aFalseVal
  | none => baseWeight m bVal crossVal e

/-- Adversarial `{1, 2}`-metric family for **diameter partitioning** (`arXiv:2605.03431`,
Section 4): weight `2` on `A × B`, weight `1` on `B × B`, and `1`/`2` on `A × A` controlled by
`x : BitString (Nat.choose m 2)`. -/
noncomputable def advDiamWeight (m : ℕ) (x : BitString (Nat.choose m 2)) :
    Sym2 (Fin (2 * m)) → ℝ :=
  advWeight m 1 2 1 2 x

/-- Adversarial `{1, 2}`-metric family for **2-MDCC** (`arXiv:2605.03431`, Section 4): weight `1`
on `A × B`, weight `2` on `B × B`, and `2`/`1` on `A × A` controlled by
`x : BitString (Nat.choose m 2)`. -/
noncomputable def advDispWeight (m : ℕ) (x : BitString (Nat.choose m 2)) :
    Sym2 (Fin (2 * m)) → ℝ :=
  advWeight m 2 1 2 1 x

private theorem advWeight_diag (m : ℕ) (aF aT bV cV : ℝ) (x : BitString (Nat.choose m 2))
    (u : Fin (2 * m)) : advWeight m aF aT bV cV x s(u, u) = 0 := by
  have hnone : pairInA m s(u, u) = none := pairInA_mk_none (by simp)
  simp [advWeight, hnone, baseWeight]

private theorem advWeight_offDiag_mem (m : ℕ) (aF aT bV cV : ℝ)
    (haF : aF = 1 ∨ aF = 2) (haT : aT = 1 ∨ aT = 2)
    (hbV : bV = 1 ∨ bV = 2) (hcV : cV = 1 ∨ cV = 2)
    (x : BitString (Nat.choose m 2)) {u v : Fin (2 * m)} (huv : u ≠ v) :
    advWeight m aF aT bV cV x s(u, v) = 1 ∨ advWeight m aF aT bV cV x s(u, v) = 2 := by
  unfold advWeight
  cases h : pairInA m s(u, v) with
  | some i =>
    dsimp only
    cases x i
    · exact haF
    · exact haT
  | none =>
    simp only [baseWeight, Sym2.lift_mk, huv, ↓reduceIte]
    split_ifs <;> assumption

/-- Every instance `advDiamWeight m x` is a genuine `{1, 2}`-metric. -/
theorem advDiamWeight_isOneTwoMetric (m : ℕ) (x : BitString (Nat.choose m 2)) :
    IsOneTwoMetric (advDiamWeight m x) :=
  isOneTwoMetric_of_values
    (advWeight_diag m 1 2 1 2 x)
    (fun _ _ huv => advWeight_offDiag_mem m 1 2 1 2 (.inl rfl) (.inr rfl) (.inl rfl) (.inr rfl)
      x huv)

/-- Every instance `advDispWeight m x` is a genuine `{1, 2}`-metric. -/
theorem advDispWeight_isOneTwoMetric (m : ℕ) (x : BitString (Nat.choose m 2)) :
    IsOneTwoMetric (advDispWeight m x) :=
  isOneTwoMetric_of_values
    (advWeight_diag m 2 1 2 1 x)
    (fun _ _ huv => advWeight_offDiag_mem m 2 1 2 1 (.inr rfl) (.inl rfl) (.inr rfl) (.inl rfl)
      x huv)

/-- The canonical `(A, B)` partition coloring sending `A = {i | i < m}` to `false` and `B` to
`true`. -/
private def abColoring (m : ℕ) (v : Fin (2 * m)) : Bool :=
  decide (m ≤ v.val)

private theorem hasZeroCard_abColoring (m : ℕ) : HasZeroCard (abColoring m) m := by
  have hcard : (colorClass (abColoring m) false).card = m := by
    have hbij : (colorClass (abColoring m) false) =
        (Finset.univ : Finset (Fin m)).map ⟨fun i => ⟨i.val, by omega⟩, fun a b h =>
          Fin.ext (Fin.mk.inj h)⟩ := by
      ext v
      simp only [mem_colorClass, abColoring, decide_eq_false_iff_not, Finset.mem_map,
        Finset.mem_univ, true_and]
      constructor
      · intro hv
        exact ⟨⟨v.val, by omega⟩, Fin.ext rfl⟩
      · rintro ⟨i, rfl⟩
        exact Nat.not_le.mpr i.isLt
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  exact hcard

/-- Every balanced coloring `φ` of `Fin (2 * m)` either makes `A` monochromatic or puts an element
of `A` and an element of `B` into the same color class. -/
private theorem balanced_dichotomy {m : ℕ} {φ : Fin (2 * m) → Bool} (hφ : HasZeroCard φ m) :
    (∀ a₁ a₂ : Fin (2 * m), a₁.val < m → a₂.val < m → φ a₁ = φ a₂) ∨
      ∃ a b : Fin (2 * m), a.val < m ∧ m ≤ b.val ∧ φ a = φ b := by
  by_cases hmono : ∀ a₁ a₂ : Fin (2 * m), a₁.val < m → a₂.val < m → φ a₁ = φ a₂
  · exact Or.inl hmono
  · right
    push Not at hmono
    obtain ⟨a₁, a₂, ha₁, ha₂, hne⟩ := hmono
    have hsplit : ∃ aF aT : Fin (2 * m), aF.val < m ∧ aT.val < m ∧
        φ aF = false ∧ φ aT = true := by
      cases h1 : φ a₁ <;> cases h2 : φ a₂
      · exact False.elim (hne (h1.trans h2.symm))
      · exact ⟨a₁, a₂, ha₁, ha₂, h1, h2⟩
      · exact ⟨a₂, a₁, ha₂, ha₁, h2, h1⟩
      · exact False.elim (hne (h1.trans h2.symm))
    obtain ⟨aF, aT, haF, haT, hφF, hφT⟩ := hsplit
    -- Since `|colorClass φ false| = m = |A|` and `aT ∈ A \ colorClass φ false`,
    -- `colorClass φ false` cannot be a subset of `A`, so it contains some `b ∈ B`.
    have hnot_sub : ¬ colorClass φ false ⊆ colorClass (abColoring m) false := by
      intro hsub
      have hcard_eq : (colorClass φ false).card = (colorClass (abColoring m) false).card := by
        rw [hφ, hasZeroCard_abColoring m]
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      have haT_mem : aT ∈ colorClass (abColoring m) false := by
        simp [mem_colorClass, abColoring, haT]
      rw [← heq, mem_colorClass] at haT_mem
      exact Bool.false_ne_true (haT_mem.symm.trans hφT)
    obtain ⟨b, hb_mem, hb_notA⟩ := Finset.not_subset.mp hnot_sub
    have hbB : m ≤ b.val := by
      simp only [mem_colorClass, abColoring, decide_eq_false_iff_not] at hb_notA
      omega
    exact ⟨aF, b, haF, hbB, hφF.trans (mem_colorClass.mp hb_mem).symm⟩

/-- Exact optimum of diameter partitioning on `advDiamWeight m x` for `m ≥ 2`:
equals `2` iff `OR(x) = true` (`Cslib.threshold (Nat.choose m 2) 1 x = true`), else `1`. -/
theorem optDiam_advDiamWeight {m : ℕ} (hm : 2 ≤ m) (x : BitString (Nat.choose m 2)) :
    optDiam (advDiamWeight m x) m =
      (((if threshold (Nat.choose m 2) 1 x then (2 : ℝ) else 1 : ℝ) : WithBot ℝ) :
        WithTop (WithBot ℝ)) := by
  have hOR_iff : threshold (Nat.choose m 2) 1 x = true ↔ ∃ i, x i = true := by
    rw [threshold_one_right, decide_eq_true_eq]
  have hle2 : ∀ φ : Fin (2 * m) → Bool, partDiam (advDiamWeight m x) φ ≤ (2 : ℝ) := by
    intro φ
    rw [partDiam_le_iff]
    intro u v huv _
    rw [WithBot.coe_le_coe]
    rcases (advDiamWeight_isOneTwoMetric m x).2.1 u v huv with h | h <;> linarith
  have hge1 : ∀ φ : Fin (2 * m) → Bool, HasZeroCard φ m →
      ((1 : ℝ) : WithBot ℝ) ≤ partDiam (advDiamWeight m x) φ := by
    intro φ hφ
    have hgt1 : 1 < (colorClass φ false).card := by rw [hφ]; omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt1
    have hcol : φ u = φ v := (mem_colorClass.mp hu).trans (mem_colorClass.mp hv).symm
    have h1 : (1 : ℝ) ≤ advDiamWeight m x s(u, v) := by
      rcases (advDiamWeight_isOneTwoMetric m x).2.1 u v huv with h | h <;> linarith
    exact (WithBot.coe_le_coe.mpr h1).trans (le_partDiam huv hcol)
  by_cases hor : threshold (Nat.choose m 2) 1 x = true
  · simp only [hor, ↓reduceIte]
    obtain ⟨i, hxi⟩ := hOR_iff.mp hor
    let eA := (pairEquiv m).symm i
    obtain ⟨⟨a, a'⟩, heq⟩ := Quot.exists_rep eA.1
    have haa'_ne : a ≠ a' := by
      intro h; apply eA.2; rw [← heq, h]; simp
    let uA : Fin (2 * m) := ⟨a.val, by omega⟩
    let vA : Fin (2 * m) := ⟨a'.val, by omega⟩
    have huv_ne : uA ≠ vA := fun h => haa'_ne (Fin.ext (Fin.mk.inj h))
    have hw_uv : advDiamWeight m x s(uA, vA) = 2 := by
      unfold advDiamWeight advWeight
      rw [pairInA_mk_of_memA huv_ne a.isLt a'.isLt]
      have he_eq : (⟨s(⟨uA.val, a.isLt⟩, ⟨vA.val, a'.isLt⟩), by
          rw [Sym2.mk_isDiag_iff]; intro h; exact huv_ne (Fin.ext (Fin.mk.inj h))⟩ :
          { e : Sym2 (Fin m) // ¬ e.IsDiag }) = eA := by
        apply Subtype.ext
        exact heq
      rw [he_eq, Equiv.apply_symm_apply]
      simp [hxi]
    apply le_antisymm
    · exact (optDiam_le_of_hasZeroCard (hasZeroCard_abColoring m)).trans
        (WithTop.coe_le_coe.mpr (hle2 _))
    · rw [le_optDiam_iff]
      intro φ hφ
      rw [WithTop.coe_le_coe]
      rcases balanced_dichotomy hφ with hmono | ⟨u, v, hu, hv, hcol⟩
      · have hcol' : φ uA = φ vA := hmono uA vA a.isLt a'.isLt
        rw [← hw_uv]
        exact le_partDiam huv_ne hcol'
      · have huv_ne' : u ≠ v := fun h => by rw [h] at hu; omega
        have hw_cross : advDiamWeight m x s(u, v) = 2 := by
          have hnone : pairInA m s(u, v) = none := pairInA_mk_none (by omega)
          have hnotB : ¬ (m ≤ u.val ∧ m ≤ v.val) := by omega
          simp [advDiamWeight, advWeight, hnone, baseWeight, huv_ne', hnotB]
        rw [← hw_cross]
        exact le_partDiam huv_ne' hcol
  · have hfalse : threshold (Nat.choose m 2) 1 x = false := Bool.eq_false_iff.mpr hor
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    have hall_false : ∀ i, x i = false := fun i => by
      cases hx : x i
      · rfl
      · exact False.elim (hor (hOR_iff.mpr ⟨i, hx⟩))
    apply le_antisymm
    · refine (optDiam_le_of_hasZeroCard (hasZeroCard_abColoring m)).trans
        (WithTop.coe_le_coe.mpr ?_)
      rw [partDiam_le_iff]
      intro u v huv hcol
      rw [WithBot.coe_le_coe]
      by_cases hu : u.val < m
      · have hv : v.val < m := by
          simp only [abColoring] at hcol
          have h1 : decide (m ≤ u.val) = false := decide_eq_false (by omega)
          rw [h1] at hcol
          have h2 : ¬ (m ≤ v.val) := of_decide_eq_false hcol.symm
          omega
        unfold advDiamWeight advWeight
        rw [pairInA_mk_of_memA huv hu hv]
        simp [hall_false]
      · have hv : m ≤ v.val := by
          simp only [abColoring] at hcol
          have h1 : decide (m ≤ u.val) = true := decide_eq_true (by omega)
          rw [h1] at hcol
          exact of_decide_eq_true hcol.symm
        have hnone : pairInA m s(u, v) = none := pairInA_mk_none (by omega)
        have hB : m ≤ u.val ∧ m ≤ v.val := ⟨by omega, hv⟩
        simp [advDiamWeight, advWeight, hnone, baseWeight, huv, hB]
    · rw [le_optDiam_iff]
      intro φ hφ
      exact WithTop.coe_le_coe.mpr (hge1 φ hφ)

/-- Exact optimum of 2-MDCC on `advDispWeight m x` for `m ≥ 2`:
equals `1` iff `OR(x) = true` (`Cslib.threshold (Nat.choose m 2) 1 x = true`), else `2`. -/
theorem optDisp_advDispWeight {m : ℕ} (hm : 2 ≤ m) (x : BitString (Nat.choose m 2)) :
    optDisp (advDispWeight m x) m =
      (((if threshold (Nat.choose m 2) 1 x then (1 : ℝ) else 2 : ℝ) : WithTop ℝ) :
        WithBot (WithTop ℝ)) := by
  -- Use `advDispWeight m x e = 3 - advDiamWeight m x e` on distinct pairs (or direct negation!).
  have hOR_iff : threshold (Nat.choose m 2) 1 x = true ↔ ∃ i, x i = true := by
    rw [threshold_one_right, decide_eq_true_eq]
  have hge1 : ∀ φ : Fin (2 * m) → Bool, ((1 : ℝ) : WithTop ℝ) ≤ partDisp (advDispWeight m x) φ := by
    intro φ
    rw [le_partDisp_iff]
    intro u v huv _
    rw [WithTop.coe_le_coe]
    rcases (advDispWeight_isOneTwoMetric m x).2.1 u v huv with h | h <;> linarith
  have hle2 : ∀ φ : Fin (2 * m) → Bool, HasZeroCard φ m →
      partDisp (advDispWeight m x) φ ≤ ((2 : ℝ) : WithTop ℝ) := by
    intro φ hφ
    have hgt1 : 1 < (colorClass φ false).card := by rw [hφ]; omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt1
    have hcol : φ u = φ v := (mem_colorClass.mp hu).trans (mem_colorClass.mp hv).symm
    have h2 : advDispWeight m x s(u, v) ≤ 2 := by
      rcases (advDispWeight_isOneTwoMetric m x).2.1 u v huv with h | h <;> linarith
    exact (le_partDisp_iff.mp le_rfl u v huv hcol).trans (WithTop.coe_le_coe.mpr h2)
  by_cases hor : threshold (Nat.choose m 2) 1 x = true
  · simp only [hor, ↓reduceIte]
    obtain ⟨i, hxi⟩ := hOR_iff.mp hor
    let eA := (pairEquiv m).symm i
    obtain ⟨⟨a, a'⟩, heq⟩ := Quot.exists_rep eA.1
    have haa'_ne : a ≠ a' := by
      intro h; apply eA.2; rw [← heq, h]; simp
    let uA : Fin (2 * m) := ⟨a.val, by omega⟩
    let vA : Fin (2 * m) := ⟨a'.val, by omega⟩
    have huv_ne : uA ≠ vA := fun h => haa'_ne (Fin.ext (Fin.mk.inj h))
    have hw_uv : advDispWeight m x s(uA, vA) = 1 := by
      unfold advDispWeight advWeight
      rw [pairInA_mk_of_memA huv_ne a.isLt a'.isLt]
      have he_eq : (⟨s(⟨uA.val, a.isLt⟩, ⟨vA.val, a'.isLt⟩), by
          rw [Sym2.mk_isDiag_iff]; intro h; exact huv_ne (Fin.ext (Fin.mk.inj h))⟩ :
          { e : Sym2 (Fin m) // ¬ e.IsDiag }) = eA := by
        apply Subtype.ext
        exact heq
      rw [he_eq, Equiv.apply_symm_apply]
      simp [hxi]
    apply le_antisymm
    · rw [optDisp_le_iff]
      intro φ hφ
      rw [WithBot.coe_le_coe]
      rcases balanced_dichotomy hφ with hmono | ⟨u, v, hu, hv, hcol⟩
      · have hcol' : φ uA = φ vA := hmono uA vA a.isLt a'.isLt
        rw [← hw_uv]
        exact le_partDisp_iff.mp le_rfl uA vA huv_ne hcol'
      · have huv_ne' : u ≠ v := fun h => by rw [h] at hu; omega
        have hw_cross : advDispWeight m x s(u, v) = 1 := by
          have hnone : pairInA m s(u, v) = none := pairInA_mk_none (by omega)
          have hnotB : ¬ (m ≤ u.val ∧ m ≤ v.val) := by omega
          simp [advDispWeight, advWeight, hnone, baseWeight, huv_ne', hnotB]
        rw [← hw_cross]
        exact le_partDisp_iff.mp le_rfl u v huv_ne' hcol
    · exact (WithBot.coe_le_coe.mpr (hge1 _)).trans
        (le_optDisp_of_hasZeroCard (hasZeroCard_abColoring m))
  · have hfalse : threshold (Nat.choose m 2) 1 x = false := Bool.eq_false_iff.mpr hor
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    have hall_false : ∀ i, x i = false := fun i => by
      cases hx : x i
      · rfl
      · exact False.elim (hor (hOR_iff.mpr ⟨i, hx⟩))
    apply le_antisymm
    · rw [optDisp_le_iff]
      intro φ hφ
      exact WithBot.coe_le_coe.mpr (hle2 φ hφ)
    · refine (WithBot.coe_le_coe.mpr ?_).trans
        (le_optDisp_of_hasZeroCard (hasZeroCard_abColoring m))
      rw [le_partDisp_iff]
      intro u v huv hcol
      rw [WithTop.coe_le_coe]
      by_cases hu : u.val < m
      · have hv : v.val < m := by
          simp only [abColoring] at hcol
          have h1 : decide (m ≤ u.val) = false := decide_eq_false (by omega)
          rw [h1] at hcol
          have h2 : ¬ (m ≤ v.val) := of_decide_eq_false hcol.symm
          omega
        unfold advDispWeight advWeight
        rw [pairInA_mk_of_memA huv hu hv]
        simp [hall_false]
      · have hv : m ≤ v.val := by
          simp only [abColoring] at hcol
          have h1 : decide (m ≤ u.val) = true := decide_eq_true (by omega)
          rw [h1] at hcol
          exact of_decide_eq_true hcol.symm
        have hnone : pairInA m s(u, v) = none := pairInA_mk_none (by omega)
        have hB : m ≤ u.val ∧ m ≤ v.val := ⟨by omega, hv⟩
        simp [advDispWeight, advWeight, hnone, baseWeight, huv, hB]

end AdversarialFamily

/-! ### Part 3: Compilation to Boolean Decision Trees & Theorem 4.1 (`thm:lower-bound`) -/

section LowerBoundProof

/-- Compile an adaptive edge-weight query program `FreeM (EdgeWeightQuery (2 * m)) α` specialized
to the adversarial family `advWeight m aF aT bV cV` into a Boolean `DecisionTree` on
`Fin (Nat.choose m 2)` without increasing query cost. -/
private noncomputable def compileEdgeProgram {m : ℕ} {α : Type} (pred : α → Bool)
    (aF aT bV cV : ℝ) :
    FreeM (EdgeWeightQuery (2 * m)) α → DecisionTree (Fin (Nat.choose m 2)) Bool
  | .pure a => .leaf (pred a)
  | .liftBind (.weight e) cont =>
    match pairInA m e with
    | some i =>
      .node i
        (compileEdgeProgram pred aF aT bV cV (cont aF))
        (compileEdgeProgram pred aF aT bV cV (cont aT))
    | none =>
      compileEdgeProgram pred aF aT bV cV (cont (baseWeight m bV cV e))

private theorem compileEdgeProgram_eval {m : ℕ} {α : Type} (pred : α → Bool)
    (aF aT bV cV : ℝ) (x : BitString (Nat.choose m 2)) :
    ∀ p : FreeM (EdgeWeightQuery (2 * m)) α,
      (compileEdgeProgram pred aF aT bV cV p).eval x =
        pred (p.eval (weightOracle (advWeight m aF aT bV cV x)))
  | .pure _ => rfl
  | .liftBind (.weight e) cont => by
    simp only [compileEdgeProgram]
    have heval : (FreeM.liftBind (EdgeWeightQuery.weight e) cont).eval
        (weightOracle (advWeight m aF aT bV cV x)) =
        (cont (advWeight m aF aT bV cV x e)).eval
          (weightOracle (advWeight m aF aT bV cV x)) := rfl
    rw [heval]
    cases h : pairInA m e with
    | some i =>
      simp only [DecisionTree.eval_node, advWeight, h]
      cases hxi : x i
      · simpa [hxi] using compileEdgeProgram_eval pred aF aT bV cV x (cont aF)
      · simpa [hxi] using compileEdgeProgram_eval pred aF aT bV cV x (cont aT)
    | none =>
      simp only [advWeight, h]
      exact compileEdgeProgram_eval pred aF aT bV cV x (cont (baseWeight m bV cV e))

private theorem compileEdgeProgram_cost_le {m : ℕ} {α : Type} (pred : α → Bool)
    (aF aT bV cV : ℝ) (x : BitString (Nat.choose m 2)) :
    ∀ p : FreeM (EdgeWeightQuery (2 * m)) α,
      (compileEdgeProgram pred aF aT bV cV p).cost x ≤
        p.countQueries (weightOracle (advWeight m aF aT bV cV x))
  | .pure _ => Nat.zero_le _
  | .liftBind (.weight e) cont => by
    simp only [compileEdgeProgram]
    have hcnt : (FreeM.liftBind (EdgeWeightQuery.weight e) cont).countQueries
        (weightOracle (advWeight m aF aT bV cV x)) =
        1 + (cont (advWeight m aF aT bV cV x e)).countQueries
          (weightOracle (advWeight m aF aT bV cV x)) := rfl
    rw [hcnt]
    cases h : pairInA m e with
    | some i =>
      simp only [DecisionTree.cost_node, advWeight, h]
      cases hxi : x i
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
        have := compileEdgeProgram_cost_le pred aF aT bV cV x (cont aF); omega
      · simp only [↓reduceIte, Bool.cond_true]
        have := compileEdgeProgram_cost_le pred aF aT bV cV x (cont aT); omega
    | none =>
      simp only [advWeight, h]
      have := compileEdgeProgram_cost_le pred aF aT bV cV x (cont (baseWeight m bV cV e))
      omega

/-- **Theorem 4.1 (`thm:lower-bound`, diameter partitioning)**: for every even `n = 2 * m ≥ 4`
(hence
infinitely many `n`), any randomized edge-weight query algorithm outputting the exact optimum of
diameter partitioning at `c = m = n / 2` with error probability `≤ 1 / 3` (success probability
`≥ 2 / 3`) on all `{1, 2}`-metrics makes at least `Nat.choose m 2 / 3`
(i.e. `n (n - 2) / 24 ≥ n² / 48`) edge-weight queries on some `{1, 2}`-metric instance and coin
outcome. -/
theorem diameterPartition_randomized_query_lower_bound {m : ℕ} (hm : 2 ≤ m)
    (μ : RandomizedEdgeQueryAlg (2 * m) (WithTop (WithBot ℝ)))
    (hacc : ∀ w : Sym2 (Fin (2 * m)) → ℝ, IsOneTwoMetric w →
      μ.errorProb (fun p => p.eval (weightOracle w) = optDiam w m) ≤ (1 : ℝ) / 3) :
    ∃ (w : Sym2 (Fin (2 * m)) → ℝ), IsOneTwoMetric w ∧
      ∃ p ∈ μ.weights.support,
        Nat.choose m 2 ≤ 3 * p.countQueries (weightOracle w) := by
  classical
  let pred : WithTop (WithBot ℝ) → Bool := fun v => decide (v = (((2 : ℝ) : WithBot ℝ) :
    WithTop (WithBot ℝ)))
  let compile := compileEdgeProgram (m := m) pred 1 2 1 2
  let μDT : RandomizedDecisionTree (Fin (Nat.choose m 2)) Bool := StdSimplex.map compile μ
  have hcomp : μDT.Computes ((1 : ℝ) / 3) (threshold (Nat.choose m 2) 1) := by
    intro x
    have hmap := StdSimplex.errorProb_map_le
      (fun p : FreeM (EdgeWeightQuery (2 * m)) (WithTop (WithBot ℝ)) =>
        p.eval (weightOracle (advDiamWeight m x)) = optDiam (advDiamWeight m x) m)
      (fun t : DecisionTree (Fin (Nat.choose m 2)) Bool =>
        t.eval x = threshold (Nat.choose m 2) 1 x)
      compile μ fun p hp => by
        rw [compileEdgeProgram_eval]
        change pred (p.eval (weightOracle (advDiamWeight m x))) = _
        rw [hp, optDiam_advDiamWeight hm x]
        cases threshold (Nat.choose m 2) 1 x <;> simp [pred]
    exact hmap.trans (hacc (advDiamWeight m x) (advDiamWeight_isOneTwoMetric m x))
  obtain ⟨x, t, ht_mem, hcost⟩ :=
    RandomizedDecisionTree.Computes.exists_one_sub_two_mul_mul_blockSensitivity_le_cost hcomp
  rw [QueryComplexity.blockSensitivity_threshold_one_right] at hcost
  obtain ⟨p, hp_mem, rfl⟩ := StdSimplex.exists_of_mem_support_map ht_mem
  have hle : (compile p).cost x ≤ p.countQueries (weightOracle (advDiamWeight m x)) :=
    compileEdgeProgram_cost_le pred 1 2 1 2 x p
  have hreal : (Nat.choose m 2 : ℝ) ≤
      3 * (p.countQueries (weightOracle (advDiamWeight m x)) : ℝ) := by
    have hle_r : ((compile p).cost x : ℝ) ≤
        (p.countQueries (weightOracle (advDiamWeight m x)) : ℝ) := by exact_mod_cast hle
    linarith
  exact ⟨advDiamWeight m x, advDiamWeight_isOneTwoMetric m x, p, hp_mem, by exact_mod_cast hreal⟩

/-- **Theorem 4.1 (`thm:lower-bound`, 2-MDCC)**: for every even `n = 2 * m ≥ 4` (hence infinitely
many `n`), any randomized edge-weight query algorithm outputting the exact optimum of 2-MDCC at
`c = m = n / 2` with error probability `≤ 1 / 3` (success probability `≥ 2 / 3`) on all
`{1, 2}`-metrics makes at least `Nat.choose m 2 / 3` (`= n (n - 2) / 24 ≥ n² / 48`) edge-weight
queries on some `{1, 2}`-metric instance and coin outcome. -/
theorem mdcc_randomized_query_lower_bound {m : ℕ} (hm : 2 ≤ m)
    (μ : RandomizedEdgeQueryAlg (2 * m) (WithBot (WithTop ℝ)))
    (hacc : ∀ w : Sym2 (Fin (2 * m)) → ℝ, IsOneTwoMetric w →
      μ.errorProb (fun p => p.eval (weightOracle w) = optDisp w m) ≤ (1 : ℝ) / 3) :
    ∃ (w : Sym2 (Fin (2 * m)) → ℝ), IsOneTwoMetric w ∧
      ∃ p ∈ μ.weights.support,
        Nat.choose m 2 ≤ 3 * p.countQueries (weightOracle w) := by
  classical
  let pred : WithBot (WithTop ℝ) → Bool := fun v => decide (v = (((1 : ℝ) : WithTop ℝ) :
    WithBot (WithTop ℝ)))
  let compile := compileEdgeProgram (m := m) pred 2 1 2 1
  let μDT : RandomizedDecisionTree (Fin (Nat.choose m 2)) Bool := StdSimplex.map compile μ
  have hcomp : μDT.Computes ((1 : ℝ) / 3) (threshold (Nat.choose m 2) 1) := by
    intro x
    have hmap := StdSimplex.errorProb_map_le
      (fun p : FreeM (EdgeWeightQuery (2 * m)) (WithBot (WithTop ℝ)) =>
        p.eval (weightOracle (advDispWeight m x)) = optDisp (advDispWeight m x) m)
      (fun t : DecisionTree (Fin (Nat.choose m 2)) Bool =>
        t.eval x = threshold (Nat.choose m 2) 1 x)
      compile μ fun p hp => by
        rw [compileEdgeProgram_eval]
        change pred (p.eval (weightOracle (advDispWeight m x))) = _
        rw [hp, optDisp_advDispWeight hm x]
        cases threshold (Nat.choose m 2) 1 x <;> simp [pred]
    exact hmap.trans (hacc (advDispWeight m x) (advDispWeight_isOneTwoMetric m x))
  obtain ⟨x, t, ht_mem, hcost⟩ :=
    RandomizedDecisionTree.Computes.exists_one_sub_two_mul_mul_blockSensitivity_le_cost hcomp
  rw [QueryComplexity.blockSensitivity_threshold_one_right] at hcost
  obtain ⟨p, hp_mem, rfl⟩ := StdSimplex.exists_of_mem_support_map ht_mem
  have hle : (compile p).cost x ≤ p.countQueries (weightOracle (advDispWeight m x)) :=
    compileEdgeProgram_cost_le pred 2 1 2 1 x p
  have hreal : (Nat.choose m 2 : ℝ) ≤
      3 * (p.countQueries (weightOracle (advDispWeight m x)) : ℝ) := by
    have hle_r : ((compile p).cost x : ℝ) ≤
        (p.countQueries (weightOracle (advDispWeight m x)) : ℝ) := by exact_mod_cast hle
    linarith
  exact ⟨advDispWeight m x, advDispWeight_isOneTwoMetric m x, p, hp_mem, by exact_mod_cast hreal⟩

/-- Explicit quadratic scaling: for `n = 2 * m` with `m ≥ 2`, `n ^ 2 ≤ 48 * q` whenever
`Nat.choose m 2 ≤ 3 * q` (confirming `q = Ω(n²)`). -/
theorem quadratic_lower_bound_of_choose_le {m q : ℕ} (hm : 2 ≤ m)
    (h : Nat.choose m 2 ≤ 3 * q) :
    (2 * m) ^ 2 ≤ 48 * q := by
  rw [Nat.choose_two_right] at h
  have h2 : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
  obtain ⟨k, hk⟩ := h2
  have hmul : m * m ≤ 2 * (m * (m - 1)) := by
    cases m with
    | zero => omega
    | succ m' =>
      cases m' with
      | zero => omega
      | succ m'' =>
        simp only [Nat.add_sub_cancel]
        nlinarith
  have hsq : (2 * m) ^ 2 = 4 * (m * m) := by ring
  omega

end LowerBoundProof

end Papers.arxiv_2605_03431
