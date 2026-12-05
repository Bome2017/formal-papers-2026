module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna F. de Rezende, David Engström,
   Yassine Ghannane, Duri Andrea Janett, Artur Riazanov, "Average-Case Hardness of
   Binary-Encoded Clique in Proof and Communication Complexity", arXiv:2605.10941,
   https://arxiv.org/abs/2605.10941. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10941.CuttingPlanesKraft
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cutting Planes Lower Bounds on Random Graphs (Section 4 & Theorem 1.1)

This module completes Section 4 (`sec-binCliqueDagCP.tex`) and Theorem 1.1 (`thm:CP-informal`,
`sec-introduction.tex`) of de Rezende, Engström, Ghannane, Janett, and Riazanov,
*Average-Case Hardness of Binary-Encoded Clique in Proof and Communication Complexity*
(`arXiv:2605.10941`).

## Main definitions

* `Papers.arxiv_2605_10941.badOneSidedGraph`: counterexample graph family that satisfies literal
  one-sided `1`-almost-completeness (`def:neighbor-dense`) yet admits a small `TriangleDAG`.

## Main results

* `Papers.arxiv_2605_10941.not_dense_dag_bound_one_sided`: compiling counterexample refuting
  literal one-sided `theorem:dense-dag-bound` at `h = 16`, `k = 2^16 + 1`, `s = 1`.
* `Papers.arxiv_2605_10941.theorem_cutting_planes_bound` (`theorem:cutting-planes-bound`):
  average-case exponential lower bound for semantic cutting planes on `BClique_block(G, k)`.
* `Papers.arxiv_2605_10941.thm_CP_informal` (`thm:CP-informal`): Theorem 1.1 for `BClique(G, k)`
  on `G(N, p)` with `k = n = 2^(2h)`, `N = n^2`, `p = 1 - n^(-1/3)`, including a.a.s.
  unsatisfiability and `exp(Ω(N^(1/12)))` refutation length.
-/

public section

namespace Papers.arxiv_2605_10941

open Finset Filter Topology Cslib.Logic.PL Cslib.Probability

/-! ### Counterexample to Literal One-Sided Theorem 4.2 -/

section OneSidedCounterexample

/-- Counterexample graph family `G₁(h)` over `k = 2^h + 1` blocks of size `n = 2^(2h)` where
`(i, (x_i, y_i)) ~ (j, (x_j, y_j))` iff `i ≠ j ∧ y_i ≠ y_j`. It has no transversal `k`-clique
(by pigeonhole on `y`) and satisfies literal one-sided `1`-almost-completeness
(`def:neighbor-dense`), yet admits a small `TriangleDAG` (refuting literal Theorem 4.2) and an
`O(log n)` communication protocol (refuting literal Theorem 6.2). -/
@[expose]
def badOneSidedGraph (h : ℕ) :
    SimpleGraph (Fin (2 ^ h + 1) × (Fin (2 * h) → Bool)) where
  Adj u v := u.1 ≠ v.1 ∧ (splitHalfEquiv h u.2).2 ≠ (splitHalfEquiv h v.2).2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨h1, _⟩ ↦ h1 rfl⟩

/-- Adjacency characterization for `badOneSidedGraph h`. -/
theorem badOneSidedGraph_adj (h : ℕ) (u v : Fin (2 ^ h + 1) × (Fin (2 * h) → Bool)) :
    (badOneSidedGraph h).Adj u v ↔
      u.1 ≠ v.1 ∧ (splitHalfEquiv h u.2).2 ≠ (splitHalfEquiv h v.2).2 := Iff.rfl

/-- `badOneSidedGraph h` satisfies literal one-sided `1`-almost-completeness
(`def:neighbor-dense`). -/
theorem badOneSidedGraph_isAlmostComplete (h : ℕ) :
    IsAlmostComplete (badOneSidedGraph h) 1 := by
  classical
  refine isAlmostComplete_of_card_le fun i j hij x_i y_i x_j _ ↦ ?_
  have hsub : (Finset.univ.filter fun y_j : Fin h → Bool ↦
      ¬ (badOneSidedGraph h).Adj (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j)) ⊆ {y_i} := by
    intro y_j hy
    have hnot := (Finset.mem_filter.1 hy).2
    rw [badOneSidedGraph_adj] at hnot
    simp only [mkHalfVertex_fst, splitHalfEquiv_mkHalfVertex, not_and, not_not] at hnot
    exact Finset.mem_singleton.2 (hnot hij).symm
  have hle : (Finset.univ.filter fun y_j : Fin h → Bool ↦
      ¬ (badOneSidedGraph h).Adj (mkHalfVertex i x_i y_i) (mkHalfVertex j x_j y_j)).card ≤ 1 :=
    (Finset.card_le_card hsub).trans (by simp)
  exact_mod_cast hle

/-- `bCliqueBlockCNF (badOneSidedGraph h)` is unsatisfiable by pigeonhole on the `Y`-halves. -/
theorem badOneSidedGraph_unsat (h : ℕ) :
    ¬ (bCliqueBlockCNF (badOneSidedGraph h)).Satisfiable := by
  intro ⟨σ, hσ⟩
  have hcl := (bCliqueBlockCNF_eval_true_iff (badOneSidedGraph h) σ).1 hσ
  let f : Fin (2 ^ h + 1) → (Fin h → Bool) := fun i ↦
    (splitHalfEquiv h (fun a ↦ σ (i, a))).2
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact (hcl i j hne).2 hij
  have hle := Fintype.card_le_of_injective f hinj
  simp at hle

private theorem mul_add_div_eq {q r d : ℕ} (hr : r < d) : (q * d + r) / d = q := by
  rw [mul_comm q d, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]

private theorem mul_add_mod_eq {q r d : ℕ} (hr : r < d) : (q * d + r) % d = r := by
  rw [mul_comm q d, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private theorem mul_add_lt_mul {a r A d : ℕ} (ha : a < A) (hr : r < d) :
    a * d + r < A * d := by
  have h1 : (a + 1) * d ≤ A * d := Nat.mul_le_mul_right d ha
  have h2 : (a + 1) * d = a * d + d := by ring
  omega

/-- Build a 2-level rectangular `TriangleDAG` of size `A * (2 * B) + A` from a `Y`-cover
`Ypart : Fin A → Set Y` (`⋃ α, Ypart α = Set.univ`) and per-piece `X`-covers
`Xpart : Fin A → Fin B → Set X` (`⋃ β, Xpart α β = Set.univ`), where each leaf
`Xpart α β ×ˢ Ypart α` lies in `S.preimage (out α β)`. -/
private noncomputable def twoLevelRectTriangleDAG {X Y O : Type*}
    (S : TotalSearchProblem (X × Y) O) {A B : ℕ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (Ypart : Fin A → Set Y) (hYcov : ∀ y, ∃ α, y ∈ Ypart α)
    (Xpart : Fin A → Fin B → Set X) (hXcov : ∀ α x, ∃ β, x ∈ Xpart α β)
    (out : Fin A → Fin B → O)
    (hleaf : ∀ α β, Xpart α β ×ˢ Ypart α ⊆ S.preimage (out α β)) :
    TriangleDAG S :=
  let d : ℕ := 2 * B
  let total : ℕ := A * d + A
  let shapeFn : Fin total → Set (X × Y) := fun v ↦
    if hv : v.1 < A * d then
      let α : Fin A := ⟨v.1 / d, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
      let off : ℕ := v.1 % d
      if hoff : off < B then
        Xpart α ⟨off, hoff⟩ ×ˢ Ypart α
      else
        (⋃ β : Fin B, if β.1 ≤ off - B then Xpart α β else ∅) ×ˢ Ypart α
    else
      let s : ℕ := v.1 - A * d
      Set.univ ×ˢ (⋃ α : Fin A, if α.1 ≤ s then Ypart α else ∅)
  let mkInner (a r : ℕ) (ha : a < A) (hr : r < d) : Fin total :=
    ⟨a * d + r, (mul_add_lt_mul ha hr).trans_le (Nat.le_add_right _ _)⟩
  have hshape_leaf : ∀ (a r : ℕ) (ha : a < A) (hr : r < B),
      shapeFn (mkInner a r ha (by omega)) = Xpart ⟨a, ha⟩ ⟨r, hr⟩ ×ˢ Ypart ⟨a, ha⟩ := by
    intro a r ha hr
    have hlt : a * d + r < A * d := mul_add_lt_mul ha (by omega)
    have hdiv : (a * d + r) / d = a := mul_add_div_eq (by omega)
    have hmod : (a * d + r) % d = r := mul_add_mod_eq (by omega)
    have hoff : (a * d + r) % d < B := by omega
    dsimp only [shapeFn, mkInner]
    rw [dite_eq_left hlt, dite_eq_left hoff]
    have hα : (⟨(a * d + r) / d, Nat.div_lt_of_lt_mul (mul_comm d A ▸ hlt)⟩ : Fin A) = ⟨a, ha⟩ :=
      Fin.ext hdiv
    have hβ : (⟨(a * d + r) % d, hoff⟩ : Fin B) = ⟨r, hr⟩ := Fin.ext hmod
    rw [hα, hβ]
  have hshape_comb : ∀ (a t : ℕ) (ha : a < A) (ht : t < B),
      shapeFn (mkInner a (B + t) ha (by omega)) =
        (⋃ β : Fin B, if β.1 ≤ t then Xpart ⟨a, ha⟩ β else ∅) ×ˢ Ypart ⟨a, ha⟩ := by
    intro a t ha ht
    have hlt : a * d + (B + t) < A * d := mul_add_lt_mul ha (by omega)
    have hdiv : (a * d + (B + t)) / d = a := mul_add_div_eq (by omega)
    have hmod : (a * d + (B + t)) % d = B + t := mul_add_mod_eq (by omega)
    have hnot : ¬ (a * d + (B + t)) % d < B := by omega
    dsimp only [shapeFn, mkInner]
    rw [dite_eq_left hlt, dite_eq_right hnot]
    have hα : (⟨(a * d + (B + t)) / d, Nat.div_lt_of_lt_mul (mul_comm d A ▸ hlt)⟩ : Fin A) =
        ⟨a, ha⟩ := Fin.ext hdiv
    have hsub : (a * d + (B + t)) % d - B = t := by omega
    rw [hα, hsub]
  have hshape_top : ∀ (a : ℕ) (ha : a < A),
      shapeFn (mkInner a (B + (B - 1)) ha (by omega)) = Set.univ ×ˢ Ypart ⟨a, ha⟩ := by
    intro a ha
    rw [hshape_comb a (B - 1) ha (by omega)]
    congr 1
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨β, hβ⟩ := hXcov ⟨a, ha⟩ x
    refine ⟨β, ?_⟩
    have hle : β.1 ≤ B - 1 := by omega
    simpa [hle] using hβ
  have hshape_outer : ∀ (s : ℕ) (hs : s < A),
      shapeFn ⟨A * d + s, by omega⟩ =
        Set.univ ×ˢ (⋃ α : Fin A, if α.1 ≤ s then Ypart α else ∅) := by
    intro s hs
    have hnot : ¬ A * d + s < A * d := by omega
    dsimp only [shapeFn]
    rw [dite_eq_right hnot]
    have hsub : A * d + s - A * d = s := by omega
    rw [hsub]
  { size := total
    root := ⟨A * d + (A - 1), by omega⟩
    shape := shapeFn
    shape_mem := fun v ↦ by
      dsimp only [Set.mem_ofPred_eq, shapeFn]
      split_ifs <;> exact isTriangle_prod _ _
    children := fun v ↦
      if hv : v.1 < A * d then
        let α := v.1 / d
        let off := v.1 % d
        if hoff : off < B then none
        else
          have hα : α < A := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hoff_lt : off < d := Nat.mod_lt _ (by omega)
          let t := off - B
          if ht : t = 0 then
            some (mkInner α 0 hα (by omega), mkInner α 0 hα (by omega))
          else
            some (mkInner α (B + (t - 1)) hα (by omega), mkInner α t hα (by omega))
      else
        let s := v.1 - A * d
        if hs : s = 0 then
          some (mkInner 0 (B + (B - 1)) (by omega) (by omega),
            mkInner 0 (B + (B - 1)) (by omega) (by omega))
        else
          some (⟨A * d + (s - 1), by omega⟩,
            mkInner s (B + (B - 1)) (by omega) (by omega))
    acyclic := fun v u w hch ↦ by
      dsimp only at hch
      by_cases hv : v.1 < A * d
      · rw [dite_eq_left hv] at hch
        by_cases hoff : v.1 % d < B
        · rw [dite_eq_left hoff] at hch; cases hch
        · rw [dite_eq_right hoff] at hch
          have hdm : v.1 / d * d + v.1 % d = v.1 := by rw [mul_comm]; exact Nat.div_add_mod v.1 d
          have hmod_lt : v.1 % d < d := Nat.mod_lt _ (by omega)
          by_cases ht : v.1 % d - B = 0
          · rw [dite_eq_left ht] at hch
            simp only [Option.some.injEq, Prod.mk.injEq] at hch
            rcases hch with ⟨rfl, rfl⟩
            exact ⟨by dsimp only [mkInner]; omega, by dsimp only [mkInner]; omega⟩
          · rw [dite_eq_right ht] at hch
            simp only [Option.some.injEq, Prod.mk.injEq] at hch
            rcases hch with ⟨rfl, rfl⟩
            exact ⟨by dsimp only [mkInner]; omega, by dsimp only [mkInner]; omega⟩
      · rw [dite_eq_right hv] at hch
        by_cases hs : v.1 - A * d = 0
        · rw [dite_eq_left hs] at hch
          simp only [Option.some.injEq, Prod.mk.injEq] at hch
          rcases hch with ⟨rfl, rfl⟩
          have htop : 0 * d + (B + (B - 1)) < A * d := mul_add_lt_mul (by omega) (by omega)
          exact ⟨by dsimp only [mkInner]; omega, by dsimp only [mkInner]; omega⟩
        · rw [dite_eq_right hs] at hch
          simp only [Option.some.injEq, Prod.mk.injEq] at hch
          rcases hch with ⟨rfl, rfl⟩
          have htop : (v.1 - A * d) * d + (B + (B - 1)) < A * d :=
            mul_add_lt_mul (by omega) (by omega)
          exact ⟨by dsimp only; omega, by dsimp only [mkInner]; omega⟩
    root_shape := by
      rw [hshape_outer (A - 1) (by omega)]
      ext ⟨x, y⟩
      simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_iUnion, iff_true]
      obtain ⟨α, hα⟩ := hYcov y
      refine ⟨α, ?_⟩
      have hle : α.1 ≤ A - 1 := by omega
      simpa [hle] using hα
    internal_cover := fun v u w hch ↦ by
      intro ⟨x, y⟩ hxy
      dsimp only at hch
      by_cases hv : v.1 < A * d
      · rw [dite_eq_left hv] at hch
        by_cases hoff : v.1 % d < B
        · rw [dite_eq_left hoff] at hch; cases hch
        · rw [dite_eq_right hoff] at hch
          have hdiv_lt : v.1 / d < A := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hmod_lt : v.1 % d < d := Nat.mod_lt _ (by omega)
          have hv_eq : v = mkInner (v.1 / d) (B + (v.1 % d - B)) hdiv_lt (by omega) := by
            apply Fin.ext
            have hdm : v.1 / d * d + v.1 % d = v.1 := by
              rw [mul_comm]; exact Nat.div_add_mod v.1 d
            dsimp only [mkInner]
            omega
          rw [hv_eq, hshape_comb (v.1 / d) (v.1 % d - B) hdiv_lt (by omega)] at hxy
          simp only [Set.mem_prod, Set.mem_iUnion] at hxy
          rcases hxy with ⟨⟨β, hβ⟩, hy⟩
          by_cases ht : v.1 % d - B = 0
          · rw [dite_eq_left ht] at hch
            simp only [Option.some.injEq, Prod.mk.injEq] at hch
            rcases hch with ⟨rfl, rfl⟩
            left
            rw [hshape_leaf (v.1 / d) 0 hdiv_lt (by omega)]
            by_cases hle : β.1 ≤ v.1 % d - B
            · simp only [hle, ↓reduceIte] at hβ
              have hβ0 : β = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
              exact ⟨hβ0 ▸ hβ, hy⟩
            · simp [hle] at hβ
          · rw [dite_eq_right ht] at hch
            simp only [Option.some.injEq, Prod.mk.injEq] at hch
            rcases hch with ⟨rfl, rfl⟩
            by_cases hle : β.1 ≤ v.1 % d - B
            · simp only [hle, ↓reduceIte] at hβ
              by_cases hlast : β.1 = v.1 % d - B
              · right
                rw [hshape_leaf (v.1 / d) (v.1 % d - B) hdiv_lt (by omega)]
                have hβeq : β = ⟨v.1 % d - B, by omega⟩ := Fin.ext hlast
                exact ⟨hβeq ▸ hβ, hy⟩
              · left
                rw [hshape_comb (v.1 / d) (v.1 % d - B - 1) hdiv_lt (by omega)]
                refine ⟨Set.mem_iUnion.2 ⟨β, ?_⟩, hy⟩
                have hle' : β.1 ≤ v.1 % d - B - 1 := by omega
                simpa [hle'] using hβ
            · simp [hle] at hβ
      · rw [dite_eq_right hv] at hch
        have hv_eq : v = ⟨A * d + (v.1 - A * d), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hv_eq, hshape_outer (v.1 - A * d) (by omega)] at hxy
        simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_iUnion] at hxy
        obtain ⟨α, hα⟩ := hxy
        by_cases hs : v.1 - A * d = 0
        · rw [dite_eq_left hs] at hch
          simp only [Option.some.injEq, Prod.mk.injEq] at hch
          rcases hch with ⟨rfl, rfl⟩
          left
          rw [hshape_top 0 (by omega)]
          by_cases hle : α.1 ≤ v.1 - A * d
          · simp only [hle, ↓reduceIte] at hα
            have hα0 : α = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega)
            exact ⟨Set.mem_univ _, hα0 ▸ hα⟩
          · simp [hle] at hα
        · rw [dite_eq_right hs] at hch
          simp only [Option.some.injEq, Prod.mk.injEq] at hch
          rcases hch with ⟨rfl, rfl⟩
          by_cases hle : α.1 ≤ v.1 - A * d
          · simp only [hle, ↓reduceIte] at hα
            by_cases hlast : α.1 = v.1 - A * d
            · right
              rw [hshape_top (v.1 - A * d) (by omega)]
              have hαeq : α = ⟨v.1 - A * d, by omega⟩ := Fin.ext hlast
              exact ⟨Set.mem_univ _, hαeq ▸ hα⟩
            · left
              rw [hshape_outer (v.1 - A * d - 1) (by omega)]
              refine ⟨Set.mem_univ _, Set.mem_iUnion.2 ⟨α, ?_⟩⟩
              have hle' : α.1 ≤ v.1 - A * d - 1 := by omega
              simpa [hle'] using hα
          · simp [hle] at hα
    leaf_sound := fun v hch ↦ by
      dsimp only at hch
      by_cases hv : v.1 < A * d
      · rw [dite_eq_left hv] at hch
        by_cases hoff : v.1 % d < B
        · refine ⟨out ⟨v.1 / d, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩ ⟨v.1 % d, hoff⟩, ?_⟩
          dsimp only [shapeFn]
          rw [dite_eq_left hv, dite_eq_left hoff]
          exact hleaf _ _
        · rw [dite_eq_right hoff] at hch
          split_ifs at hch
      · rw [dite_eq_right hv] at hch
        split_ifs at hch }

private theorem ninety_lt_q16 :
    (90 : ℝ) < (2 ^ (2 * 16) : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (8 * 1) := by
  have hn14 : (2 ^ (2 * 16) : ℝ) ^ (1 / 4 : ℝ) = (256 : ℝ) := by
    have hn_eq : (2 ^ (2 * 16) : ℝ) = (256 : ℝ) ^ (4 : ℕ) := by
      have h2 : (2 : ℝ) ^ 8 = 256 := by norm_num
      rw [show 2 * 16 = 8 * 4 by norm_num, pow_mul, h2]
    rw [hn_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hn14, mul_one, lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  have hsq : (90 * Real.sqrt 8) ^ 2 < (256 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 8]

/-- **Counterexample refuting literal one-sided Theorem 4.2 (`theorem:dense-dag-bound`,
`sec-binCliqueDagCP.tex:33-36`)**: for `h = 16` (`n = 2^32`, `k = 2^16 + 1`, `s = 1`),
`badOneSidedGraph 16` is literally `1`-almost-complete (`IsAlmostComplete`) and unsatisfiable, yet
admits a `TriangleDAG` of size strictly smaller than `2^(n^(1/4)/√8 - 2)`. -/
theorem not_dense_dag_bound_one_sided :
    let h := 16
    let G := badOneSidedGraph h
    let hunsat := badOneSidedGraph_unsat h
    let n : ℝ := (2 ^ (2 * h) : ℝ)
    let q : ℝ := n ^ (1 / 4 : ℝ) / Real.sqrt (8 * 1)
    IsAlmostComplete G 1 ∧
    ∃ D : TriangleDAG (clauseSearchBipartite (bCliqueBlockCNF G) hunsat
      (blockVarHalfEquiv (2 ^ h + 1) h)),
      (D.size : ℝ) < (2 : ℝ) ^ (q - 2) := by
  classical
  intro h G hunsat n q
  refine ⟨badOneSidedGraph_isAlmostComplete h, ?_⟩
  let k := 2 ^ h + 1
  let Sprob := clauseSearchBipartite (bCliqueBlockCNF G) hunsat (blockVarHalfEquiv k h)
  let AlphaTy := Fin k × Fin k × (Fin h → Bool)
  let BetaTy := (Fin h → Bool) × (Fin h → Bool)
  let eA : Fin (Fintype.card AlphaTy) ≃ AlphaTy := (Fintype.equivFin AlphaTy).symm
  let eB : Fin (Fintype.card BetaTy) ≃ BetaTy := (Fintype.equivFin BetaTy).symm
  let A := Fintype.card AlphaTy
  let B := Fintype.card BetaTy
  have hA : 1 ≤ A := Fintype.card_pos
  have hB : 1 ≤ B := Fintype.card_pos
  have hcoll : ∀ y : HalfAssign k h, ∃ i j : Fin k, i ≠ j ∧ blockPart y i = blockPart y j := by
    intro y
    by_contra hno
    push Not at hno
    have hinj : Function.Injective (blockPart y) := fun i j hij ↦ by
      by_contra hne; exact hno i j hne hij
    have hle := Fintype.card_le_of_injective (blockPart y) hinj
    simp [k] at hle
  let o₀ : Fin (bCliqueBlockCNF G).length := (Sprob.total (fun _ ↦ false, fun _ ↦ false)).choose
  let Ypart : Fin A → Set (HalfAssign k h) := fun α ↦
    let ⟨i, j, y₀⟩ := eA α
    {y | i ≠ j ∧ blockPart y i = y₀ ∧ blockPart y j = y₀}
  let Xpart : Fin A → Fin B → Set (HalfAssign k h) := fun α β ↦
    let ⟨i, j, _⟩ := eA α
    let ⟨u, v⟩ := eB β
    {x | blockPart x i = u ∧ blockPart x j = v}
  have hYcov : ∀ y : HalfAssign k h, ∃ α, y ∈ Ypart α := by
    intro y
    obtain ⟨i, j, hij, heq⟩ := hcoll y
    refine ⟨eA.symm (i, j, blockPart y i), ?_⟩
    simp [Ypart, hij, heq]
  have hXcov : ∀ α (x : HalfAssign k h), ∃ β, x ∈ Xpart α β := by
    intro α x
    rcases heA : eA α with ⟨i, j, y₀⟩
    refine ⟨eB.symm (blockPart x i, blockPart x j), ?_⟩
    simp [Xpart, heA]
  have hout_ex : ∀ α β, ∃ o : Fin (bCliqueBlockCNF G).length,
      Xpart α β ×ˢ Ypart α ⊆ Sprob.preimage o := by
    intro α β
    rcases heA : eA α with ⟨i, j, y₀⟩
    rcases heB : eB β with ⟨u, v⟩
    by_cases hij : i ≠ j
    · have hnonAdj : ¬ G.Adj (mkHalfVertex i u y₀) (mkHalfVertex j v y₀) := by
        rw [show G = badOneSidedGraph h from rfl, badOneSidedGraph_adj]
        simp only [mkHalfVertex_fst, splitHalfEquiv_mkHalfVertex, not_and, not_not]
        exact fun _ ↦ trivial
      have hmem : blockEdgeClause i j ((splitHalfEquiv h).symm (u, y₀))
          ((splitHalfEquiv h).symm (v, y₀)) ∈ bCliqueBlockCNF G :=
        (mem_bCliqueBlockCNF_iff G _).2 ⟨i, j, _, _, hij, hnonAdj, rfl⟩
      obtain ⟨o, ho⟩ := List.mem_iff_get.1 hmem
      refine ⟨o, fun ⟨x, y⟩ hxy ↦ ?_⟩
      simp only [Xpart, Ypart, heA, heB, Set.mem_prod, Set.mem_ofPred_eq] at hxy
      obtain ⟨⟨hxi, hxj⟩, _, hyi, hyj⟩ := hxy
      rw [mem_clauseSearchBipartite_preimage_iff, ho, blockEdgeClause_eval_false_iff]
      have h1 := congrArg Prod.snd (mergeHalfAssign_eq_mkHalfVertex x y i)
      have h2 := congrArg Prod.snd (mergeHalfAssign_eq_mkHalfVertex x y j)
      rw [mkHalfVertex_snd] at h1 h2
      exact ⟨fun a ↦ by simpa [hxi, hyi] using congr_fun h1 a,
             fun a ↦ by simpa [hxj, hyj] using congr_fun h2 a⟩
    · refine ⟨o₀, fun ⟨x, y⟩ hxy ↦ ?_⟩
      simp only [Ypart, heA, Set.mem_prod, Set.mem_ofPred_eq] at hxy
      exact absurd hxy.2.1 hij
  let D := twoLevelRectTriangleDAG Sprob hA hB Ypart hYcov Xpart hXcov
    (fun α β ↦ (hout_ex α β).choose) (fun α β ↦ (hout_ex α β).choose_spec)
  refine ⟨D, ?_⟩
  have hD_le : D.size ≤ 3 * A * B := by
    change A * (2 * B) + A ≤ 3 * A * B
    have hAB : A ≤ A * B := Nat.le_mul_of_pos_right A (by omega)
    linarith
  have hAB_le : 3 * A * B ≤ 2 ^ 84 := by
    have hA_val : A = (2 ^ 16 + 1) * ((2 ^ 16 + 1) * 2 ^ 16) := by
      dsimp only [A, AlphaTy, k, h]
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    have hB_val : B = 2 ^ 16 * 2 ^ 16 := by
      dsimp only [B, BetaTy, h]
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have h1 : 2 ^ 16 + 1 ≤ 2 ^ 17 := by omega
    have h3 : 3 ≤ 2 ^ 2 := by norm_num
    calc 3 * A * B
        = 3 * ((2 ^ 16 + 1) * ((2 ^ 16 + 1) * 2 ^ 16)) * (2 ^ 16 * 2 ^ 16) := by
          rw [hA_val, hB_val]
      _ ≤ 2 ^ 2 * (2 ^ 17 * (2 ^ 17 * 2 ^ 16)) * (2 ^ 16 * 2 ^ 16) := by gcongr
      _ = 2 ^ 84 := by ring
  have hD_r : (D.size : ℝ) ≤ (2 : ℝ) ^ (84 : ℝ) := by
    have hnat : D.size ≤ 2 ^ 84 := hD_le.trans hAB_le
    have hcast : (D.size : ℝ) ≤ ((2 ^ 84 : ℕ) : ℝ) := by exact_mod_cast hnat
    have hpow : ((2 ^ 84 : ℕ) : ℝ) = (2 : ℝ) ^ (84 : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      norm_num
    exact hcast.trans_eq hpow
  have hq_gt : (90 : ℝ) < q := ninety_lt_q16
  have hpow_lt : (2 : ℝ) ^ (84 : ℝ) < (2 : ℝ) ^ (q - 2) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  exact lt_of_le_of_lt hD_r hpow_lt

end OneSidedCounterexample

/-! ### Theorem 4.1 (`theorem:cutting-planes-bound`) and Theorem 1.1 (`thm:CP-informal`) -/

section RandomGraphCuttingPlanes

/-- **Theorem 4.1 (`theorem:cutting-planes-bound`, `sec-binCliqueDagCP.tex:8-20`)**:
There exists a universal constant `c > 0` such that for any sequences `k : ℕ → ℕ` (with `k h ≥ 1`)
and `p : ℕ → unitInterval`, if `G ~ G(2^(2h), p h, k h)`, then asymptotically almost surely (as
`h → ∞`) every semantic cutting planes refutation of `BClique_block(G, k h)` has length at least
`exp(c * min(1 / √(1 - p h), n^(1/4) / log(k h * n)))` (with the `p = 1` branch totalized to
`n^(1/4)` so `1 / 0` never truncates the bound). -/
theorem theorem_cutting_planes_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ → ℕ), (∀ h, 1 ≤ k h) → ∀ (p : ℕ → unitInterval),
      Tendsto (fun h : ℕ ↦
        let n : ℝ := (2 ^ (2 * h) : ℝ)
        let term1 : ℝ := if (p h : ℝ) < 1 then 1 / Real.sqrt (1 - (p h : ℝ)) else n ^ (1 / 4 : ℝ)
        let term2 : ℝ := n ^ (1 / 4 : ℝ) / Real.log ((k h : ℝ) * n)
        let L : ℝ := Real.exp (c * min term1 term2)
        ((kPartiteErdosRenyiPMF (k h) (2 * h) (p h)).toOuterMeasure
          {G | ∀ π : SemanticCPRefutation (bCliqueBlockCNF G), L ≤ (π.length : ℝ)}).toReal)
        atTop (nhds 1) := by
  refine ⟨Real.log 2 / (48 * Real.exp 1), by positivity, fun k hk p ↦ ?_⟩
  let c : ℝ := Real.log 2 / (48 * Real.exp 1)
  have hconc := lemma_probability_concentrates k p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hconc tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with h hh
    dsimp only
    set n : ℝ := (2 ^ (2 * h) : ℝ)
    set m : ℝ := (2 ^ h : ℝ)
    set s : ℝ := max (2 * m * (1 - (p h : ℝ))) (9 * Real.exp 2 * Real.log ((k h : ℝ) * n))
    set term1 : ℝ := if (p h : ℝ) < 1 then 1 / Real.sqrt (1 - (p h : ℝ)) else n ^ (1 / 4 : ℝ)
    set term2 : ℝ := n ^ (1 / 4 : ℝ) / Real.log ((k h : ℝ) * n)
    set L : ℝ := Real.exp (c * min term1 term2)
    have hsub : {G : SimpleGraph (Fin (k h) × (Fin (2 * h) → Bool)) | IsSymAlmostComplete G s} ⊆
        {G | ∀ π : SemanticCPRefutation (bCliqueBlockCNF G), L ≤ (π.length : ℝ)} := by
      intro G hG π
      have hunsat := π.unsat
      have hlen2 : (2 : ℝ) ≤ (π.length : ℝ) := by
        exact_mod_cast π.two_le_length (fun cl hcl ↦ bCliqueBlockCNF_clause_ne_nil (by omega) G hcl)
      have hn_ge : (16 : ℝ) ≤ n := by
        dsimp only [n]
        have hnat : 16 ≤ 2 ^ (2 * h) := by
          calc 16 = 2 ^ 4 := by norm_num
            _ ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast hnat
      have hkn_ge : (16 : ℝ) ≤ (k h : ℝ) * n := by
        have hk1 : (1 : ℝ) ≤ (k h : ℝ) := by exact_mod_cast hk h
        nlinarith
      have hlog_ge : (1 : ℝ) ≤ Real.log ((k h : ℝ) * n) := by
        have : Real.exp 1 ≤ (k h : ℝ) * n := by linarith [Real.exp_one_lt_d9]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log ((k h : ℝ) * n) := Real.log_le_log (Real.exp_pos 1) this
      have hs_pos : 0 < s := by
        have : 0 < 9 * Real.exp 2 * Real.log ((k h : ℝ) * n) := by positivity
        exact lt_of_lt_of_le this (le_max_right _ _)
      set q : ℝ := n ^ (1 / 4 : ℝ) / Real.sqrt (8 * s)
      have hq_ge : min term1 term2 / (12 * Real.exp 1) ≤ q := by
        have h8s_pos : 0 < 8 * s := by positivity
        have hn_pos : 0 < n := by positivity
        have hsqrt_n : n ^ (1 / 2 : ℝ) = m := by
          have hn_eq : n = m ^ (2 : ℕ) := by dsimp only [n, m]; rw [← pow_mul, mul_comm 2 h]
          rw [hn_eq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        have hsq_n14 : (n ^ (1 / 4 : ℝ)) ^ 2 = m := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          norm_num [hsqrt_n]
        by_cases hbranch : 2 * m * (1 - (p h : ℝ)) ≥ 9 * Real.exp 2 * Real.log ((k h : ℝ) * n)
        · have hs_eq : s = 2 * m * (1 - (p h : ℝ)) := max_eq_left hbranch
          have hp_lt : (p h : ℝ) < 1 := by
            by_contra hge
            push Not at hge
            have : 1 - (p h : ℝ) ≤ 0 := by linarith
            have : s ≤ 0 := by rw [hs_eq]; nlinarith [show (0 : ℝ) ≤ 2 * m by positivity]
            linarith
          have h1mp_pos : 0 < 1 - (p h : ℝ) := by linarith
          have h8s_eq : Real.sqrt (8 * s) = 4 * n ^ (1 / 4 : ℝ) * Real.sqrt (1 - (p h : ℝ)) := by
            rw [hs_eq, show 8 * (2 * m * (1 - (p h : ℝ))) =
              (4 * n ^ (1 / 4 : ℝ)) ^ 2 * (1 - (p h : ℝ)) by
                rw [mul_pow, hsq_n14]; ring,
              Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
          have hq_eq : q = 1 / (4 * Real.sqrt (1 - (p h : ℝ))) := by
            dsimp only [q]
            rw [h8s_eq]
            have hne : n ^ (1 / 4 : ℝ) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos _)
            field_simp [hne, ne_of_gt (Real.sqrt_pos.2 h1mp_pos)]
          have hterm1 : term1 = 1 / Real.sqrt (1 - (p h : ℝ)) := by simp [term1, hp_lt]
          have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
          calc min term1 term2 / (12 * Real.exp 1)
              ≤ term1 / (12 * Real.exp 1) := by gcongr; exact min_le_left _ _
            _ ≤ term1 / 4 := div_le_div_of_nonneg_left (by rw [hterm1]; positivity)
                (by norm_num) (by linarith)
            _ = q := by rw [hterm1, hq_eq]; ring
        · push Not at hbranch
          have hs_eq : s = 9 * Real.exp 2 * Real.log ((k h : ℝ) * n) := max_eq_right hbranch.le
          have h8s_le : Real.sqrt (8 * s) ≤ 12 * Real.exp 1 * Real.log ((k h : ℝ) * n) := by
            have hlog_sq : Real.log ((k h : ℝ) * n) ≤ (Real.log ((k h : ℝ) * n)) ^ 2 := by
              nlinarith
            have h1 : 8 * s ≤ (12 * Real.exp 1 * Real.log ((k h : ℝ) * n)) ^ 2 := by
              rw [hs_eq, mul_pow, mul_pow, ← Real.exp_nat_mul]
              have he2 : (0 : ℝ) ≤ Real.exp 2 := by positivity
              have h2e : (2 : ℕ) * (1 : ℝ) = 2 := by norm_num
              rw [h2e]
              nlinarith
            calc Real.sqrt (8 * s)
                ≤ Real.sqrt ((12 * Real.exp 1 * Real.log ((k h : ℝ) * n)) ^ 2) :=
                  Real.sqrt_le_sqrt h1
              _ = 12 * Real.exp 1 * Real.log ((k h : ℝ) * n) := Real.sqrt_sq (by positivity)
          calc min term1 term2 / (12 * Real.exp 1)
              ≤ term2 / (12 * Real.exp 1) := by gcongr; exact min_le_right _ _
            _ = n ^ (1 / 4 : ℝ) / (12 * Real.exp 1 * Real.log ((k h : ℝ) * n)) := by
                dsimp only [term2]; ring
            _ ≤ n ^ (1 / 4 : ℝ) / Real.sqrt (8 * s) :=
                div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 h8s_pos) h8s_le
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      by_cases hq4 : q ≤ 4
      · have hmin_le : min term1 term2 ≤ 48 * Real.exp 1 := by
          have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 12 * Real.exp 1)).1 (hq_ge.trans hq4)
          linarith
        have hL_le2 : L ≤ 2 := by
          dsimp only [L, c]
          have hexp : Real.log 2 / (48 * Real.exp 1) * min term1 term2 ≤ Real.log 2 := by
            calc Real.log 2 / (48 * Real.exp 1) * min term1 term2
                ≤ Real.log 2 / (48 * Real.exp 1) * (48 * Real.exp 1) := by gcongr
              _ = Real.log 2 := by field_simp [ne_of_gt he_pos]
          calc Real.exp (Real.log 2 / (48 * Real.exp 1) * min term1 term2)
              ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 hexp
            _ = 2 := Real.exp_log (by norm_num)
        linarith
      · push Not at hq4
        obtain ⟨D, hD_eq⟩ := π.exists_triangleDAG (blockVarHalfEquiv (k h) h)
        have hD_ge := theorem_dense_dag_bound G hunsat hs_pos hG D
        have hmin_le : min term1 term2 ≤ 12 * Real.exp 1 * q := by
          have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 12 * Real.exp 1)).1 hq_ge
          linarith
        have hL_le_pow : L ≤ (2 : ℝ) ^ (q - 2) := by
          dsimp only [L, c]
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
          apply Real.exp_le_exp.2
          have h1 : Real.log 2 / (48 * Real.exp 1) * min term1 term2 ≤
              Real.log 2 / (48 * Real.exp 1) * (12 * Real.exp 1 * q) := by gcongr
          have h2 : Real.log 2 / (48 * Real.exp 1) * (12 * Real.exp 1 * q) =
              Real.log 2 * (q / 4) := by field_simp [ne_of_gt he_pos]; ring
          have h3 : q / 4 ≤ q - 2 := by linarith
          nlinarith
        have hD_r : (D.size : ℝ) ≤ (π.length : ℝ) := by exact_mod_cast le_of_eq hD_eq
        exact hL_le_pow.trans (hD_ge.trans hD_r)
    exact ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
      ((kPartiteErdosRenyiPMF (k h) (2 * h) (p h)).toOuterMeasure.mono hsub)
  · exact Filter.Eventually.of_forall fun _ ↦
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _)

/-- **Theorem 1.1 (`thm:CP-informal`, `sec-introduction.tex:59-61`, `sec-binCliqueDagCP.tex:21`)**:
With `n = 2^(2h)`, `k = n`, `N = k * n = n^2 = 2^(4h)` vertices, and edge density
`p = 1 - n^(-1/3)`, for a random graph `G ~ G(N, p)`:
1. `BClique(G, k)` is asymptotically almost surely unsatisfiable;
2. there exists a constant `c > 0` such that asymptotically almost surely every semantic cutting
   planes refutation of `BClique(G, k)` has length at least `exp(c * N^(1/12))`. -/
theorem thm_CP_informal :
    let k : ℕ → ℕ := fun h ↦ 2 ^ (2 * h)
    let p : ℕ → unitInterval := fun h ↦
      ⟨1 - ((2 ^ (2 * h) : ℝ) ^ (-(1 / 3 : ℝ))), by
        have h1 : (1 : ℝ) ≤ (2 ^ (2 * h) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
        have hle : ((2 ^ (2 * h) : ℝ) ^ (-(1 / 3 : ℝ))) ≤ 1 := by
          calc ((2 ^ (2 * h) : ℝ) ^ (-(1 / 3 : ℝ)))
              ≤ ((2 ^ (2 * h) : ℝ) ^ (0 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
            _ = 1 := Real.rpow_zero _
        linarith, by
        have hpos : (0 : ℝ) ≤ ((2 ^ (2 * h) : ℝ) ^ (-(1 / 3 : ℝ))) := by positivity
        linarith⟩
    (Tendsto (fun h : ℕ ↦
      ((erdosRenyiPMF (Fin (k h) × (Fin (2 * h) → Bool)) (p h)).toOuterMeasure
        {G | ¬ (bCliqueCNF G).Satisfiable}).toReal) atTop (nhds 1)) ∧
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun h : ℕ ↦
        let N : ℝ := ((k h * 2 ^ (2 * h) : ℕ) : ℝ)
        ((erdosRenyiPMF (Fin (k h) × (Fin (2 * h) → Bool)) (p h)).toOuterMeasure
          {G | ∀ π : SemanticCPRefutation (bCliqueCNF G),
            Real.exp (c * N ^ (1 / 12 : ℝ)) ≤ (π.length : ℝ)}).toReal)
        atTop (nhds 1) := by
  intro k p
  constructor
  · have hsat_zero : Tendsto (fun h : ℕ ↦
        ((erdosRenyiPMF (Fin (k h) × (Fin (2 * h) → Bool)) (p h)).toOuterMeasure
          {G | (bCliqueCNF G).Satisfiable}).toReal) atTop (nhds 0) := by
      have hbound : ∀ᶠ h : ℕ in atTop,
          ((erdosRenyiPMF (Fin (k h) × (Fin (2 * h) → Bool)) (p h)).toOuterMeasure
            {G | (bCliqueCNF G).Satisfiable}).toReal ≤ Real.exp (-(2 ^ (2 * h) : ℝ)) := by
        have ht_n : Tendsto (fun h : ℕ ↦ (2 ^ (2 * h) : ℝ)) atTop atTop := by
          have : (fun h : ℕ ↦ (2 ^ (2 * h) : ℝ)) = fun h ↦ (4 : ℝ) ^ h := by
            funext h; rw [pow_mul]; norm_num
          rw [this]
          exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
        have hlog_o : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (2 / 3 : ℝ)) atTop (nhds 0) :=
          isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3) |>.tendsto_div_nhds_zero
        have hev1 : ∀ᶠ h : ℕ in atTop,
            Real.log (2 ^ (2 * h) : ℝ) / (2 ^ (2 * h) : ℝ) ^ (2 / 3 : ℝ) ≤ 1 / 8 :=
          (hlog_o.comp ht_n).eventually (Iic_mem_nhds (by norm_num))
        have hev2 : ∀ᶠ h : ℕ in atTop, (64 : ℝ) ≤ (2 ^ (2 * h) : ℝ) ^ (2 / 3 : ℝ) :=
          ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp ht_n).eventually_ge_atTop 64
        filter_upwards [hev1, hev2, Filter.eventually_ge_atTop 3] with h h1 h2 hh
        set n : ℕ := 2 ^ (2 * h)
        have hn_r : (n : ℝ) = (2 ^ (2 * h) : ℝ) := by simp [n]
        have hn_ge : 64 ≤ n := by
          dsimp only [n]
          calc 64 = 2 ^ 6 := by norm_num
            _ ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hnr_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hsat := erdosRenyi_prob_bCliqueCNF_sat_le (k h) (2 * h) (p h)
        refine hsat.trans ?_
        have hch : (((k h * 2 ^ (2 * h)).choose (k h) : ℕ) : ℝ) ≤ (Real.exp 1 * (n : ℝ)) ^ n := by
          have hk_eq : k h = n := rfl
          have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
          have h1' : (((n * n).choose n : ℕ) : ℝ) * (n.factorial : ℝ) ≤ ((n * n : ℕ) : ℝ) ^ n := by
            have hnat : (n * n).choose n * n.factorial ≤ (n * n) ^ n := by
              rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
              exact Nat.descFactorial_le_pow (n * n) n
            exact_mod_cast hnat
          have h2' : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ (Real.exp 1) ^ n := by
            have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) by positivity) (n + 1)
            have hterm := Finset.single_le_sum (f := fun j ↦ (n : ℝ) ^ j / (j.factorial : ℝ))
              (fun j _ ↦ by positivity) (Finset.mem_range.2 (Nat.lt_succ_self n))
            have hexp : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
              rw [← Real.exp_nat_mul, mul_one]
            exact hexp ▸ hterm.trans hsum
          rw [hk_eq]
          have h3' : (((n * n).choose n : ℕ) : ℝ) ≤
              ((n : ℝ) * (n : ℝ)) ^ n / (n.factorial : ℝ) := by
            have := (le_div_iff₀ hfac_pos).2 h1'
            simpa [Nat.cast_mul] using this
          calc (((n * n).choose n : ℕ) : ℝ)
              ≤ ((n : ℝ) * (n : ℝ)) ^ n / (n.factorial : ℝ) := h3'
            _ = (n : ℝ) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring
            _ ≤ (n : ℝ) ^ n * (Real.exp 1) ^ n := by gcongr
            _ = (Real.exp 1 * (n : ℝ)) ^ n := by rw [← mul_pow, mul_comm]
        have hp_pow : ((p h : ℝ)) ^ ((k h).choose 2) ≤
            Real.exp (-((n : ℝ) ^ (-(1 / 3 : ℝ)) * (((n.choose 2 : ℕ) : ℝ)))) := by
          have hbase : (p h : ℝ) ≤ Real.exp (-((n : ℝ) ^ (-(1 / 3 : ℝ)))) := by
            dsimp only [p]; rw [← hn_r]
            linarith [Real.add_one_le_exp (-((n : ℝ) ^ (-(1 / 3 : ℝ))))]
          have hpow := pow_le_pow_left₀ (p h).2.1 hbase (n.choose 2)
          rw [← Real.exp_nat_mul] at hpow
          simpa [k, n, mul_neg, mul_comm] using hpow
        have hch_exp : (Real.exp 1 * (n : ℝ)) ^ n =
            Real.exp ((n : ℝ) * (1 + Real.log (n : ℝ))) := by
          have hbase : Real.exp 1 * (n : ℝ) = Real.exp (1 + Real.log (n : ℝ)) := by
            rw [Real.exp_add, Real.exp_log hnr_pos]
          rw [hbase, ← Real.exp_nat_mul]
        have hchoose2 : ((n : ℝ) * ((n : ℝ) - 1)) / 2 = ((n.choose 2 : ℕ) : ℝ) := by
          rw [Nat.choose_two_right]
          have hdvd : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
          have hcast : ((n * (n - 1) / 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) / 2 :=
            Nat.cast_div hdvd (by norm_num)
          rw [hcast, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        have hpow_combine : (n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) := by
          conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hnr_pos]
          norm_num
        have hexp_le : (n : ℝ) * (1 + Real.log (n : ℝ)) -
            (n : ℝ) ^ (-(1 / 3 : ℝ)) * ((n.choose 2 : ℕ) : ℝ) ≤ -(n : ℝ) := by
          rw [← hchoose2]
          have hlog_le : Real.log (n : ℝ) ≤ (1 / 8 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
            rw [hn_r]
            have hpos :=
              Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (2 ^ (2 * h) : ℝ)) (2 / 3 : ℝ)
            have := (div_le_iff₀ hpos).1 h1
            linarith
          have hnd_ge : (64 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by rwa [hn_r]
          have hn1 : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by
            have : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge
            linarith
          have hterm : (n : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ) / 4) ≤
              (n : ℝ) ^ (-(1 / 3 : ℝ)) * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
            have heq : (n : ℝ) ^ (-(1 / 3 : ℝ)) * ((n : ℝ) * ((n : ℝ) - 1) / 2) =
                (n : ℝ) ^ (2 / 3 : ℝ) * (((n : ℝ) - 1) / 2) := by
              calc (n : ℝ) ^ (-(1 / 3 : ℝ)) * ((n : ℝ) * ((n : ℝ) - 1) / 2)
                  = ((n : ℝ) ^ (-(1 / 3 : ℝ)) * (n : ℝ)) * (((n : ℝ) - 1) / 2) := by ring
                _ = (n : ℝ) ^ (2 / 3 : ℝ) * (((n : ℝ) - 1) / 2) := by rw [hpow_combine]
            rw [heq]
            have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos hnr_pos _
            have : (n : ℝ) / 4 ≤ ((n : ℝ) - 1) / 2 := by linarith
            nlinarith
          nlinarith
        calc (((k h * 2 ^ (2 * h)).choose (k h) : ℕ) : ℝ) * (p h : ℝ) ^ ((k h).choose 2)
            ≤ (Real.exp 1 * (n : ℝ)) ^ n *
                Real.exp (-((n : ℝ) ^ (-(1 / 3 : ℝ)) * ((n.choose 2 : ℕ) : ℝ))) :=
              mul_le_mul hch hp_pow (pow_nonneg (unitInterval.nonneg (p h)) _) (by positivity)
          _ = Real.exp ((n : ℝ) * (1 + Real.log (n : ℝ)) -
                (n : ℝ) ^ (-(1 / 3 : ℝ)) * ((n.choose 2 : ℕ) : ℝ)) := by
              rw [hch_exp, ← Real.exp_add, sub_eq_add_neg]
          _ ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.2 hexp_le
          _ = Real.exp (-(2 ^ (2 * h) : ℝ)) := by rw [hn_r]
      have hexp_zero : Tendsto (fun h : ℕ ↦ Real.exp (-(2 ^ (2 * h) : ℝ))) atTop (nhds 0) := by
        have ht_n : Tendsto (fun h : ℕ ↦ (2 ^ (2 * h) : ℝ)) atTop atTop := by
          have : (fun h : ℕ ↦ (2 ^ (2 * h) : ℝ)) = fun h ↦ (4 : ℝ) ^ h := by
            funext h; rw [pow_mul]; norm_num
          rw [this]
          exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
        exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht_n)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hbound
    have h1sub : Tendsto (fun h : ℕ ↦ 1 -
        ((erdosRenyiPMF (Fin (k h) × (Fin (2 * h) → Bool)) (p h)).toOuterMeasure
          {G | (bCliqueCNF G).Satisfiable}).toReal) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hsat_zero
    refine h1sub.congr fun h ↦ ?_
    have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
      (erdosRenyiPMF (Fin (k h) × (Fin (2 * h) → Bool)) (p h)) {G | (bCliqueCNF G).Satisfiable}
    change ((erdosRenyiPMF _ _).toOuterMeasure {G | (bCliqueCNF G).Satisfiable}).toReal +
      ((erdosRenyiPMF _ _).toOuterMeasure {G | ¬ (bCliqueCNF G).Satisfiable}).toReal = 1 at hcompl
    linarith
  · obtain ⟨c, hc_pos, hthm41⟩ := theorem_cutting_planes_bound
    refine ⟨c, hc_pos, ?_⟩
    have hk_pos : ∀ h, 1 ≤ k h := fun _ ↦ Nat.one_le_two_pow
    have h41 := hthm41 k hk_pos p
    have hev_min : ∀ᶠ h : ℕ in atTop,
        2 ≤ h ∧
        let n : ℝ := (2 ^ (2 * h) : ℝ)
        let N : ℝ := ((k h * 2 ^ (2 * h) : ℕ) : ℝ)
        N ^ (1 / 12 : ℝ) ≤
          min (if (p h : ℝ) < 1 then 1 / Real.sqrt (1 - (p h : ℝ)) else n ^ (1 / 4 : ℝ))
              (n ^ (1 / 4 : ℝ) / Real.log ((k h : ℝ) * n)) := by
      have ht_n : Tendsto (fun h : ℕ ↦ (2 ^ (2 * h) : ℝ)) atTop atTop := by
        have : (fun h : ℕ ↦ (2 ^ (2 * h) : ℝ)) = fun h ↦ (4 : ℝ) ^ h := by
          funext h; rw [pow_mul]; norm_num
        rw [this]
        exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
      have hlog_o : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 12 : ℝ)) atTop (nhds 0) :=
        isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12) |>.tendsto_div_nhds_zero
      have hev1 : ∀ᶠ h : ℕ in atTop,
          Real.log (2 ^ (2 * h) : ℝ) / (2 ^ (2 * h) : ℝ) ^ (1 / 12 : ℝ) ≤ 1 / 2 :=
        (hlog_o.comp ht_n).eventually (Iic_mem_nhds (by norm_num))
      filter_upwards [hev1, Filter.eventually_ge_atTop 2] with h h1 hh
      refine ⟨hh, ?_⟩
      dsimp only
      set n : ℝ := (2 ^ (2 * h) : ℝ)
      set N : ℝ := ((k h * 2 ^ (2 * h) : ℕ) : ℝ)
      have hn_pos : 0 < n := by positivity
      have hN_eq : N = n ^ (2 : ℕ) := by dsimp only [N, k, n]; push_cast; ring
      have hN12 : N ^ (1 / 12 : ℝ) = n ^ (1 / 6 : ℝ) := by
        rw [hN_eq, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        norm_num
      have hp_lt : (p h : ℝ) < 1 := by
        dsimp only [p]
        have : 0 < n ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
        linarith
      have h1mp : 1 - (p h : ℝ) = n ^ (-(1 / 3 : ℝ)) := by dsimp only [p, n]; ring
      have hterm1 : 1 / Real.sqrt (1 - (p h : ℝ)) = n ^ (1 / 6 : ℝ) := by
        rw [h1mp, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le, one_div, ← Real.rpow_neg hn_pos.le]
        norm_num
      have hlog_pos : 0 < Real.log ((k h : ℝ) * n) := by
        apply Real.log_pos
        have hn2 : (2 : ℝ) ≤ n := by
          dsimp only [n]
          have : 2 ≤ 2 ^ (2 * h) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast this
        have hk2 : (2 : ℝ) ≤ (k h : ℝ) := by simpa [k, n] using hn2
        nlinarith
      have hlog_le : Real.log ((k h : ℝ) * n) ≤ n ^ (1 / 12 : ℝ) := by
        have hkn : (k h : ℝ) * n = n ^ (2 : ℕ) := by dsimp only [k, n]; push_cast; ring
        rw [hkn, Real.log_pow]
        have hpos := Real.rpow_pos_of_pos hn_pos (1 / 12 : ℝ)
        have hle := (div_le_iff₀ hpos).1 h1
        norm_num at hle ⊢
        linarith
      have hterm2 : n ^ (1 / 6 : ℝ) ≤ n ^ (1 / 4 : ℝ) / Real.log ((k h : ℝ) * n) := by
        rw [le_div_iff₀ hlog_pos]
        calc n ^ (1 / 6 : ℝ) * Real.log ((k h : ℝ) * n)
            ≤ n ^ (1 / 6 : ℝ) * n ^ (1 / 12 : ℝ) := by gcongr
          _ = n ^ (1 / 4 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      rw [hN12, le_min_iff]
      exact ⟨by simp [hp_lt, hterm1], hterm2⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h41 tendsto_const_nhds ?_ ?_
    · filter_upwards [hev_min] with h ⟨hh, hmin⟩
      dsimp only at hmin ⊢
      set n : ℝ := (2 ^ (2 * h) : ℝ)
      set N : ℝ := ((k h * 2 ^ (2 * h) : ℕ) : ℝ)
      set term1 : ℝ := if (p h : ℝ) < 1 then 1 / Real.sqrt (1 - (p h : ℝ)) else n ^ (1 / 4 : ℝ)
      set term2 : ℝ := n ^ (1 / 4 : ℝ) / Real.log ((k h : ℝ) * n)
      set L41 : ℝ := Real.exp (c * min term1 term2)
      have hmap : kPartiteErdosRenyiPMF (k h) (2 * h) (p h) =
          (erdosRenyiPMF (Fin (k h) × (Fin (2 * h) → Bool)) (p h)).map
            (fun G ↦ G ⊓ completeKPartite (k h) (2 * h)) := by
        rw [kPartiteErdosRenyiPMF_eq_map, erdosRenyiPMF_eq_map, PMF.map_comp]
        rfl
      rw [hmap, PMF.toOuterMeasure_map_apply]
      have hsub : (fun G ↦ G ⊓ completeKPartite (k h) (2 * h)) ⁻¹'
          {G | ∀ π : SemanticCPRefutation (bCliqueBlockCNF G), L41 ≤ (π.length : ℝ)} ⊆
          {G | ∀ π : SemanticCPRefutation (bCliqueCNF G),
            Real.exp (c * N ^ (1 / 12 : ℝ)) ≤ (π.length : ℝ)} := by
        intro G hG π
        obtain ⟨πb, hπb_eq⟩ := π.exists_bClique_to_block (hk_pos h) (by omega)
        have h41_G := hG πb
        have hL_le : Real.exp (c * N ^ (1 / 12 : ℝ)) ≤ L41 :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hmin hc_pos.le)
        have hlen_r : (πb.length : ℝ) ≤ (π.length : ℝ) := by exact_mod_cast le_of_eq hπb_eq
        exact hL_le.trans (h41_G.trans hlen_r)
      exact ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        ((erdosRenyiPMF (Fin (k h) × (Fin (2 * h) → Bool)) (p h)).toOuterMeasure.mono hsub)
    · exact Filter.Eventually.of_forall fun _ ↦
        ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by rw [ENNReal.ofReal_one]; exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _)

end RandomGraphCuttingPlanes

end Papers.arxiv_2605_10941
