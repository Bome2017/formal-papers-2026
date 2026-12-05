module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Gutierrez, Grover Ugarte, "Dynamic
   Coloring and Graph Squares of Regular Graphs", arXiv:2610.09565,
   https://arxiv.org/abs/2610.09565. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_09565.DiamondStructure
public import Papers.arxiv_2610_09565.ExceptionalGraphs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Base Colorings for Hamiltonian Claw-Free Cubic Graphs

Constructs the base graphs $F$ on `Fin r × Fin 3` associated to a Hamiltonian cycle
$D = a_0 b_0 \dots a_{r-1} b_{r-1} a_0$ and perfect matching $M$ on $\{c_0, \dots, c_{r-1}\}$, and
proves $\chi_3^d(F) \le 5$ except when $F \cong C_3 \square K_2$ or $F \cong X_{12}$.

## Source correspondence

`sections/cubic.tex` (lines 338–620) and Figures
`fig-cubic-{standard,consecutive-1,consecutive-2,P0mod3,P2mod3}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09565

open SimpleGraph

/-! ### 1. Base Graph Carrier and Regularity -/

section HamBaseGraph

/-- The base claw-free cubic graph $F$ on `Fin r × Fin 3`: triangles `{i} × Fin 3`
(`(i, 0)` = $a_i$, `(i, 1)` = $b_i$, `(i, 2)` = $c_i$), cycle $D$ joining `(i, 1)` to
`(i + 1 mod r, 0)`, and perfect matching `mate` joining `(i, 2)` to `(mate i, 2)`. -/
def hamBaseGraph (r : ℕ) (mate : Fin r → Fin r)
    (hmate_invol : ∀ i, mate (mate i) = i) (hmate_ne : ∀ i, mate i ≠ i) :
    SimpleGraph (Fin r × Fin 3) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.2 = 1 ∧ v.2 = 0 ∧ v.1.1 = (u.1.1 + 1) % r) ∨
      (u.2 = 0 ∧ v.2 = 1 ∧ u.1.1 = (v.1.1 + 1) % r) ∨ (u.2 = 2 ∧ v.2 = 2 ∧ v.1 = mate u.1)
  symm := ⟨fun u _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))
    · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨h2, h1, h3 ▸ (hmate_invol u.1).symm⟩))⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, _, h3⟩
    · exact h2 rfl
    · exact absurd (h1.symm.trans h2) (by decide)
    · exact absurd (h1.symm.trans h2) (by decide)
    · exact hmate_ne u.1 h3.symm⟩

/-- Definitional expansion of `hamBaseGraph`. -/
theorem hamBaseGraph_def (r : ℕ) (mate : Fin r → Fin r)
    (hmate_invol : ∀ i, mate (mate i) = i) (hmate_ne : ∀ i, mate i ≠ i) :
    hamBaseGraph r mate hmate_invol hmate_ne =
      { Adj := fun u v ↦ (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.2 = 1 ∧ v.2 = 0 ∧ v.1.1 = (u.1.1 + 1) % r) ∨
            (u.2 = 0 ∧ v.2 = 1 ∧ u.1.1 = (v.1.1 + 1) % r) ∨ (u.2 = 2 ∧ v.2 = 2 ∧ v.1 = mate u.1)
        symm := (hamBaseGraph r mate hmate_invol hmate_ne).symm
        loopless := (hamBaseGraph r mate hmate_invol hmate_ne).loopless } := rfl

/-- Adjacency characterization for `hamBaseGraph`. -/
@[simp, grind =]
lemma hamBaseGraph_adj {r : ℕ} {mate : Fin r → Fin r}
    {hmate_invol : ∀ i, mate (mate i) = i} {hmate_ne : ∀ i, mate i ≠ i} {u v : Fin r × Fin 3} :
    (hamBaseGraph r mate hmate_invol hmate_ne).Adj u v ↔
      (u.1 = v.1 ∧ u.2 ≠ v.2) ∨ (u.2 = 1 ∧ v.2 = 0 ∧ v.1.1 = (u.1.1 + 1) % r) ∨
        (u.2 = 0 ∧ v.2 = 1 ∧ u.1.1 = (v.1.1 + 1) % r) ∨ (u.2 = 2 ∧ v.2 = 2 ∧ v.1 = mate u.1) :=
  Iff.rfl

/-- Decidable adjacency for `hamBaseGraph`. -/
instance instDecidableRelHamBaseGraph (r : ℕ) (mate : Fin r → Fin r)
    (hmate_invol : ∀ i, mate (mate i) = i) (hmate_ne : ∀ i, mate i ≠ i) :
    DecidableRel (hamBaseGraph r mate hmate_invol hmate_ne).Adj := fun _ _ ↦
  inferInstanceAs (Decidable (_ ∨ _))

private lemma two_le_of_mate_ne {r : ℕ} {mate : Fin r → Fin r}
    (hmate_ne : ∀ i, mate i ≠ i) (i : Fin r) : 2 ≤ r := by
  have := i.pos; by_contra hlt; have hr1 : r = 1 := by omega
  subst hr1; exact hmate_ne i (Subsingleton.elim _ _)

private lemma val_add_one_iff {m : ℕ} [NeZero m] (_hm : 2 ≤ m) {a b : Fin m} :
    b.1 = (a.1 + 1) % m ↔ b = a + 1 := by
  simp [Fin.ext_iff, Fin.val_add]

/-- Every `hamBaseGraph` is `3`-regular. -/
theorem hamBaseGraph_isRegularOfDegree_three {r : ℕ} {mate : Fin r → Fin r}
    {hmate_invol : ∀ i, mate (mate i) = i} {hmate_ne : ∀ i, mate i ≠ i} :
    (hamBaseGraph r mate hmate_invol hmate_ne).IsRegularOfDegree 3 := by
  intro ⟨i, j⟩; have hr : 2 ≤ r := two_le_of_mate_ne hmate_ne i; have : NeZero r := ⟨by omega⟩
  have h1ne : (1 : Fin r) ≠ 0 := Fin.ne_of_val_ne (by
    rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)]; exact one_ne_zero)
  have hisub : i ≠ i - 1 := fun h ↦ h1ne (sub_eq_self.mp h.symm)
  have hiadd : i ≠ i + 1 := fun h ↦ h1ne (add_eq_left.mp h.symm)
  let G := hamBaseGraph r mate hmate_invol hmate_ne
  rw [← G.card_neighborFinset_eq_degree]
  have deg3 : ∀ {a b c : Fin r × Fin 3}, a ≠ b → a ≠ c → b ≠ c →
      (∀ w, G.Adj (i, j) w ↔ w = a ∨ w = b ∨ w = c) → (G.neighborFinset (i, j)).card = 3 := by
    intro a b c hab hac hbc hmem
    have hs : G.neighborFinset (i, j) = {a, b, c} := by
      ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]; exact hmem w
    rw [hs, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  fin_cases j
  · refine deg3 (a := (i, 1)) (b := (i, 2)) (c := (i - 1, 1)) (by simp)
      (ne_of_apply_ne Prod.fst hisub) (ne_of_apply_ne Prod.fst hisub) fun w ↦ ⟨?_, ?_⟩
    · rcases w with ⟨k, l⟩; simp only [G, hamBaseGraph_adj]
      rintro (⟨rfl, hne⟩ | ⟨h, _⟩ | ⟨_, rfl, hik⟩ | ⟨h, _⟩)
      · fin_cases l <;> simp_all
      · exact absurd h (by decide)
      · exact Or.inr (Or.inr (Prod.ext
          (eq_sub_of_add_eq ((val_add_one_iff hr).mp hik).symm) rfl))
      · exact absurd h (by decide)
    · rintro (rfl | rfl | rfl)
      · simp [G]
      · simp [G]
      · simp [G, val_add_one_iff hr]
  · refine deg3 (a := (i, 0)) (b := (i, 2)) (c := (i + 1, 0)) (by simp)
      (ne_of_apply_ne Prod.fst hiadd) (ne_of_apply_ne Prod.fst hiadd) fun w ↦ ⟨?_, ?_⟩
    · rcases w with ⟨k, l⟩; simp only [G, hamBaseGraph_adj]
      rintro (⟨rfl, hne⟩ | ⟨_, rfl, hik⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · fin_cases l <;> simp_all
      · exact Or.inr (Or.inr (Prod.ext ((val_add_one_iff hr).mp hik) rfl))
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · rintro (rfl | rfl | rfl)
      · simp [G]
      · simp [G]
      · simp [G, val_add_one_iff hr]
  · refine deg3 (a := (i, 0)) (b := (i, 1)) (c := (mate i, 2)) (by simp)
      (by simp [(hmate_ne i).symm]) (by simp [(hmate_ne i).symm]) fun w ↦ ⟨?_, ?_⟩
    · rcases w with ⟨k, l⟩; simp only [G, hamBaseGraph_adj]
      rintro (⟨rfl, hne⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl, hmk⟩)
      · fin_cases l <;> simp_all
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact Or.inr (Or.inr (Prod.ext hmk rfl))
    · rintro (rfl | rfl | rfl) <;> simp [G]

end HamBaseGraph

/-! ### 2. Symmetries and Exceptional Identifications -/

section SymmetriesAndExceptional

/-- Rotating the cyclic index `i ↦ i + k` gives a graph isomorphism between `hamBaseGraph`s. -/
def hamBaseGraphRotIso {r : ℕ} (mate : Fin r → Fin r)
    (hmate_invol : ∀ i, mate (mate i) = i) (hmate_ne : ∀ i, mate i ≠ i) (k : Fin r) :
    hamBaseGraph r mate hmate_invol hmate_ne ≃g
      hamBaseGraph r (fun i ↦ mate (i - k) + k)
        (fun i ↦ by have : NeZero r := ⟨i.pos.ne'⟩; simp [hmate_invol])
        (fun i h ↦ hmate_ne (i - k)
          (by have : NeZero r := ⟨i.pos.ne'⟩; exact eq_sub_of_add_eq h)) where
  toEquiv :=
    { toFun := fun p ↦ (p.1 + k, p.2), invFun := fun p ↦ (p.1 - k, p.2)
      left_inv := fun ⟨i, _⟩ ↦ by
        have : NeZero r := ⟨i.pos.ne'⟩; exact Prod.ext (add_sub_cancel_right i k) rfl
      right_inv := fun ⟨i, _⟩ ↦ by
        have : NeZero r := ⟨i.pos.ne'⟩; exact Prod.ext (sub_add_cancel i k) rfl }
  map_rel_iff' := by
    intro ⟨i, _⟩ ⟨_, _⟩; have hr := two_le_of_mate_ne hmate_ne i; have : NeZero r := ⟨by omega⟩
    simp only [Equiv.coe_fn_mk, hamBaseGraph_adj, val_add_one_iff hr, add_right_comm _ k 1,
      add_right_cancel_iff, add_sub_cancel_right]

/-- Reflecting the cyclic order `i ↦ -i` while swapping `a_i ↔ b_{-i}` (`(i, 0) ↔ (-i, 1)`)
gives a graph isomorphism between `hamBaseGraph`s. -/
def hamBaseGraphReflectIso {r : ℕ} (mate : Fin r → Fin r)
    (hmate_invol : ∀ i, mate (mate i) = i) (hmate_ne : ∀ i, mate i ≠ i) :
    hamBaseGraph r mate hmate_invol hmate_ne ≃g
      hamBaseGraph r (fun i ↦ -mate (-i))
        (fun i ↦ by have : NeZero r := ⟨i.pos.ne'⟩; simp [hmate_invol])
        (fun i h ↦ hmate_ne (-i)
          (by have : NeZero r := ⟨i.pos.ne'⟩; exact neg_eq_iff_eq_neg.mp h)) where
  toEquiv :=
    { toFun := fun p ↦ (-p.1, match p.2 with | 0 => 1 | 1 => 0 | 2 => 2)
      invFun := fun p ↦ (-p.1, match p.2 with | 0 => 1 | 1 => 0 | 2 => 2)
      left_inv := fun ⟨i, j⟩ ↦ by
        have : NeZero r := ⟨i.pos.ne'⟩; exact Prod.ext (neg_neg i) (by fin_cases j <;> rfl)
      right_inv := fun ⟨i, j⟩ ↦ by
        have : NeZero r := ⟨i.pos.ne'⟩; exact Prod.ext (neg_neg i) (by fin_cases j <;> rfl) }
  map_rel_iff' := by
    intro ⟨i, j⟩ ⟨_, j'⟩; have hr := two_le_of_mate_ne hmate_ne i; have : NeZero r := ⟨by omega⟩
    have hneg : ∀ a b : Fin r, -b = -a + 1 ↔ a = b + 1 := fun a b ↦
      ⟨fun h ↦ by
        calc a = a + (-a + 1 + b) := by rw [← h, neg_add_cancel, add_zero]
          _ = b + 1 := by abel,
       fun h ↦ by rw [h]; abel⟩
    fin_cases j <;> fin_cases j' <;> simp [val_add_one_iff hr, neg_neg, hneg]

/-- For `r = 2`, `hamBaseGraph 2 mate h1 h2` is isomorphic to `triangularPrism`. -/
theorem hamBaseGraph_iso_triangularPrism {mate : Fin 2 → Fin 2}
    {hmate_invol : ∀ i, mate (mate i) = i} {hmate_ne : ∀ i, mate i ≠ i} :
    Nonempty (hamBaseGraph 2 mate hmate_invol hmate_ne ≃g triangularPrism) := by
  have hm0 : mate 0 = 1 := match h0 : mate 0 with | 0 => absurd h0 (hmate_ne 0) | 1 => rfl
  have hm : ∀ i : Fin 2, mate i = ![1, 0] i := fun i ↦ by
    fin_cases i
    · exact hm0
    · dsimp; rw [← hm0, hmate_invol]
  refine ⟨
    { toEquiv :=
        { toFun := fun | (0, 0) => (0, 0) | (0, 1) => (1, 0) | (0, 2) => (2, 0)
                       | (1, 0) => (1, 1) | (1, 1) => (0, 1) | (1, 2) => (2, 1)
          invFun := fun | (0, 0) => (0, 0) | (1, 0) => (0, 1) | (2, 0) => (0, 2)
                        | (1, 1) => (1, 0) | (0, 1) => (1, 1) | (2, 1) => (1, 2)
          left_inv := fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl
          right_inv := fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl }
      map_rel_iff' := fun {u v} ↦ by
        rcases u with ⟨i, j⟩; rcases v with ⟨i', j'⟩
        simp only [Equiv.coe_fn_mk, hamBaseGraph_adj, hm]
        fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> decide }⟩

/-- For `r = 4`, if every matching edge connects consecutive indices (`mate i = i ± 1`), then
`hamBaseGraph 4 mate h1 h2` is isomorphic to `graphX12`. -/
theorem hamBaseGraph_iso_graphX12 {mate : Fin 4 → Fin 4}
    {hmate_invol : ∀ i, mate (mate i) = i} {hmate_ne : ∀ i, mate i ≠ i}
    (hconsec : ∀ i : Fin 4, mate i = i + 1 ∨ mate i = i - 1) :
    Nonempty (hamBaseGraph 4 mate hmate_invol hmate_ne ≃g graphX12) := by
  have hstd : ∀ {m : Fin 4 → Fin 4} {h1 : ∀ i, m (m i) = i} {h2 : ∀ i, m i ≠ i},
      (∀ i, m i = ![1, 0, 3, 2] i) → Nonempty (hamBaseGraph 4 m h1 h2 ≃g graphX12) := fun hm ↦
    ⟨{ toEquiv := Equiv.refl _
       map_rel_iff' := fun {u v} ↦ by
         rcases u with ⟨i, j⟩; rcases v with ⟨i', j'⟩
         simp only [Equiv.refl_apply, hamBaseGraph_adj, hm]
         fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> decide }⟩
  rcases hconsec 0 with hm0 | hm0
  · have hm1 : mate 1 = 0 := by rw [← show mate 0 = 1 from hm0, hmate_invol]
    have hm2 : mate 2 = 3 := (hconsec 2).resolve_right fun h ↦ by
      have := hmate_invol 2; rw [h, show (2 : Fin 4) - 1 = 1 by decide, hm1] at this
      exact absurd this (by decide)
    exact hstd fun i ↦ by
      fin_cases i
      · exact hm0
      · exact hm1
      · exact hm2
      · dsimp; rw [← hm2, hmate_invol]
  · have hm0' : mate 0 = 3 := by rw [hm0]; decide
    have hm1 : mate 1 = 2 := (hconsec 1).resolve_right fun h ↦ by
      have := hmate_invol 1; rw [h, show (1 : Fin 4) - 1 = 0 by decide, hm0'] at this
      exact absurd this (by decide)
    have hm2 : mate 2 = 1 := by rw [← hm1, hmate_invol]
    have hm3 : mate 3 = 0 := by rw [← hm0', hmate_invol]
    obtain ⟨f⟩ := hstd (m := fun i ↦ mate (i - 1) + 1) (h1 := fun i ↦ by simp [hmate_invol])
      (h2 := fun i h ↦ hmate_ne (i - 1) (eq_sub_of_add_eq h))
      fun i ↦ by
        fin_cases i
        · change mate (0 - 1) + 1 = 1; rw [show (0 : Fin 4) - 1 = 3 by decide, hm3]; decide
        · change mate (1 - 1) + 1 = 0; rw [show (1 : Fin 4) - 1 = 0 by decide, hm0']; decide
        · change mate (2 - 1) + 1 = 3; rw [show (2 : Fin 4) - 1 = 1 by decide, hm1]; decide
        · change mate (3 - 1) + 1 = 2; rw [show (3 : Fin 4) - 1 = 2 by decide, hm2]; decide
    exact ⟨(hamBaseGraphRotIso mate hmate_invol hmate_ne 1).trans f⟩

end SymmetriesAndExceptional

/-! ### 3. Coloring Verification and Matching-Color Extension Helpers -/

section Helpers

/-- Verification helper for `3`-dynamic colorings of `hamBaseGraph r mate`: properness on
triangles, cycle $D$, and matching $M$, together with pairwise distinct colors on each vertex's
three neighbors. -/
theorem isDynamicColoring_hamBaseGraph_three {r : ℕ} {mate : Fin r → Fin r}
    {hmate_invol : ∀ i, mate (mate i) = i} {hmate_ne : ∀ i, mate i ≠ i}
    {α : Type*} {c : Fin r × Fin 3 → α}
    (htri : ∀ i : Fin r, c (i, 0) ≠ c (i, 1) ∧ c (i, 0) ≠ c (i, 2) ∧ c (i, 1) ≠ c (i, 2))
    (hcycle : ∀ i j : Fin r, j.1 = (i.1 + 1) % r → c (i, 1) ≠ c (j, 0))
    (hmatch : ∀ i : Fin r, c (i, 2) ≠ c (mate i, 2))
    (hdyn0 : ∀ i j : Fin r, i.1 = (j.1 + 1) % r → c (i, 1) ≠ c (j, 1) ∧ c (i, 2) ≠ c (j, 1))
    (hdyn1 : ∀ i j : Fin r, j.1 = (i.1 + 1) % r → c (i, 0) ≠ c (j, 0) ∧ c (i, 2) ≠ c (j, 0))
    (hdyn2 : ∀ i : Fin r, c (i, 0) ≠ c (mate i, 2) ∧ c (i, 1) ≠ c (mate i, 2)) :
    IsDynamicColoring (hamBaseGraph r mate hmate_invol hmate_ne) 3 c := by
  let G := hamBaseGraph r mate hmate_invol hmate_ne
  have dyn3 : ∀ {v u₁ u₂ u₃}, G.Adj v u₁ → G.Adj v u₂ → G.Adj v u₃ →
      c u₁ ≠ c u₂ → c u₁ ≠ c u₃ → c u₂ ≠ c u₃ →
      min (3 : ℕ∞) (G.neighborSet v).encard ≤ (c '' G.neighborSet v).encard :=
    fun {v u₁ u₂ u₃} h1 h2 h3 h12 h13 h23 ↦ le_trans (min_le_left _ _) <| by
      have hsub : ({c u₁, c u₂, c u₃} : Set α) ⊆ c '' G.neighborSet v := by
        rintro x (rfl | rfl | rfl) <;>
          [exact ⟨u₁, h1, rfl⟩; exact ⟨u₂, h2, rfl⟩; exact ⟨u₃, h3, rfl⟩]
      have hcard : ({c u₁, c u₂, c u₃} : Set α).encard = 3 := by
        rw [Set.encard_insert_of_notMem (by simp [h12, h13]), Set.encard_pair h23]; norm_num
      exact hcard ▸ Set.encard_le_encard hsub
  refine ⟨fun ⟨i, j⟩ ⟨i', j'⟩ hadj ↦ ?_, fun ⟨i, j⟩ ↦ ?_⟩
  · rcases hadj with ⟨rfl, hne⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, rfl⟩
    · fin_cases j <;> fin_cases j' <;> dsimp <;>
        first
        | exact absurd rfl hne | exact (htri i).1 | exact (htri i).1.symm
        | exact (htri i).2.1 | exact (htri i).2.1.symm
        | exact (htri i).2.2 | exact (htri i).2.2.symm
    · exact hcycle i i' h1
    · exact (hcycle i' i h1).symm
    · exact hmatch i
  · have hr := two_le_of_mate_ne hmate_ne i; have : NeZero r := ⟨by omega⟩
    have hip : i.1 = ((i - 1).1 + 1) % r := (val_add_one_iff hr).mpr (sub_add_cancel i 1).symm
    have hni : (i + 1).1 = (i.1 + 1) % r := (val_add_one_iff hr).mpr rfl
    fin_cases j <;> dsimp only
    · exact dyn3 (u₁ := (i, 1)) (u₂ := (i, 2)) (u₃ := (i - 1, 1)) (by simp [G]) (by simp [G])
        (by simp [G, hip]) (htri i).2.2 (hdyn0 i (i - 1) hip).1 (hdyn0 i (i - 1) hip).2
    · exact dyn3 (u₁ := (i, 0)) (u₂ := (i, 2)) (u₃ := (i + 1, 0)) (by simp [G]) (by simp [G])
        (by simp [G, hni]) (htri i).2.1 (hdyn1 i (i + 1) hni).1 (hdyn1 i (i + 1) hni).2
    · exact dyn3 (u₁ := (i, 0)) (u₂ := (i, 1)) (u₃ := (mate i, 2)) (by simp [G]) (by simp [G])
        (by simp [G]) (htri i).1 (hdyn2 i).1 (hdyn2 i).2

/-- Extends a partial color assignment `p : Fin r → Option (Fin 5)` to a total coloring on
`Fin r` using colors `{3, 4}` at uncolored vertices while keeping matched endpoints distinct. -/
def extendMatchingColors {r : ℕ} (mate : Fin r → Fin r)
    (p : Fin r → Option (Fin 5)) (i : Fin r) : Fin 5 :=
  match p i with
  | some c => c
  | none =>
    match p (mate i) with
    | some c => if c = 3 then 4 else 3
    | none => if i.1 < (mate i).1 then 3 else 4

/-- `extendMatchingColors` preserves preassigned colors. -/
@[simp]
lemma extendMatchingColors_eq_of_some {r : ℕ} (mate : Fin r → Fin r)
    {p : Fin r → Option (Fin 5)} {i : Fin r} {x : Fin 5} (hx : p i = some x) :
    extendMatchingColors mate p i = x := by simp [extendMatchingColors, hx]

/-- Unassigned vertices under `extendMatchingColors` receive color `3` or `4`. -/
lemma extendMatchingColors_mem_of_none {r : ℕ} (mate : Fin r → Fin r)
    {p : Fin r → Option (Fin 5)} {i : Fin r} (hi : p i = none) :
    extendMatchingColors mate p i = 3 ∨ extendMatchingColors mate p i = 4 := by
  simp only [extendMatchingColors, hi]
  cases p (mate i) with
  | some c => by_cases hc : c = 3 <;> simp [hc]
  | none => by_cases hlt : i.1 < (mate i).1 <;> simp [hlt]

/-- If `p` has no monochromatic preassigned matching edge, then `extendMatchingColors` gives
distinct colors to `mate i` and `i`. -/
theorem extendMatchingColors_ne {r : ℕ} {mate : Fin r → Fin r}
    (hmate_invol : ∀ i, mate (mate i) = i) (hmate_ne : ∀ i, mate i ≠ i)
    {p : Fin r → Option (Fin 5)}
    (hcompat : ∀ i c₁ c₂, p i = some c₁ → p (mate i) = some c₂ → c₁ ≠ c₂) (i : Fin r) :
    extendMatchingColors mate p (mate i) ≠ extendMatchingColors mate p i := by
  have hne : i.1 ≠ (mate i).1 := fun h ↦ hmate_ne i (Fin.ext h).symm
  cases hpi : p i <;> cases hpm : p (mate i) <;>
    simp only [extendMatchingColors, hpi, hpm, hmate_invol]
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hlt, show ¬ (mate i).1 < i.1 by omega]
    · simp [hgt, show ¬ i.1 < (mate i).1 by omega]
  · split_ifs with hc <;> [simp [hc]; exact hc]
  · split_ifs with hc <;> [simp [hc]; exact fun h ↦ hc h.symm]
  · exact (hcompat i _ _ hpi hpm).symm

end Helpers

/-! ### 4. Base $3$-Dynamic $5$-Colorings -/

section BaseColorings

private lemma ne_of_lt3 {x y : Fin 5} (hx : x.1 < 3) (hy : y = 3 ∨ y = 4) : x ≠ y := by
  rcases hy with rfl | rfl <;> exact Fin.ne_of_val_ne (by dsimp; omega)

private lemma xor_one_eq (n : ℕ) : n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_xor]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simp only [show (2 * m) % 2 = 0 by omega, ↓reduceIte]
    cases k <;> simp [Nat.testBit_zero, Nat.testBit_succ, Nat.mul_add_div (by omega : 0 < 2)]
  · simp only [show ¬ (2 * m + 1) % 2 = 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
    cases k <;> simp [Nat.testBit_zero, Nat.testBit_succ, Nat.mul_add_div (by omega : 0 < 2)]

private lemma mod_succ_val {r : ℕ} {i j : Fin r} (hj : j.1 = (i.1 + 1) % r) :
    (i.1 + 1 < r ∧ j.1 = i.1 + 1) ∨ (i.1 + 1 = r ∧ j.1 = 0) := by
  have hi := i.isLt
  by_cases h : i.1 + 1 < r
  · exact Or.inl ⟨h, by rw [hj, Nat.mod_eq_of_lt h]⟩
  · exact Or.inr ⟨by omega, by rw [hj, show i.1 + 1 = r by omega, Nat.mod_self]⟩

private lemma dynamic_five_of_ab {r : ℕ} {mate : Fin r → Fin r}
    {hmate_invol : ∀ i, mate (mate i) = i} {hmate_ne : ∀ i, mate i ≠ i}
    (colA colB cC : Fin r → Fin 5) (hcC_ne : ∀ i, cC (mate i) ≠ cC i)
    (htri : ∀ i, colA i ≠ colB i ∧ colA i ≠ cC i ∧ colB i ≠ cC i)
    (hstep : ∀ i j : Fin r, j.1 = (i.1 + 1) % r → colB i ≠ colA j ∧
      colB j ≠ colB i ∧ cC j ≠ colB i ∧ colA i ≠ colA j ∧ cC i ≠ colA j)
    (hdyn2 : ∀ i, colA i ≠ cC (mate i) ∧ colB i ≠ cC (mate i)) :
    dynamicChromaticNumber (hamBaseGraph r mate hmate_invol hmate_ne) 3 ≤ 5 :=
  (dynamicChromaticNumber_le_iff_dynamicColorable _ 3 5).mpr
    ⟨fun | (i, 0) => colA i | (i, 1) => colB i | (i, 2) => cC i,
      isDynamicColoring_hamBaseGraph_three htri (fun i j h ↦ (hstep i j h).1)
        (fun i ↦ (hcC_ne i).symm) (fun i j h ↦ ⟨(hstep j i h).2.1, (hstep j i h).2.2.1⟩)
        (fun i j h ↦ ⟨(hstep i j h).2.2.2.1, (hstep i j h).2.2.2.2⟩) hdyn2⟩

/-- When `3 ∣ r` (`2 ≤ r`), coloring $D$ periodically mod `3` and $C$ with `{3, 4}` gives a
`3`-dynamic `5`-coloring of `hamBaseGraph r mate`. -/
theorem dynamicChromaticNumber_hamBaseGraph_le_five_of_dvd_three {r : ℕ}
    {mate : Fin r → Fin r} {hmate_invol : ∀ i, mate (mate i) = i}
    {hmate_ne : ∀ i, mate i ≠ i} (hr : 2 ≤ r) (hdvd : 3 ∣ r) :
    dynamicChromaticNumber (hamBaseGraph r mate hmate_invol hmate_ne) 3 ≤ 5 := by
  have hmod : r % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  let cC := extendMatchingColors mate (fun _ ↦ none)
  have hcC : ∀ i, cC i = 3 ∨ cC i = 4 := fun _ ↦ extendMatchingColors_mem_of_none mate rfl
  refine dynamic_five_of_ab (fun i ↦ ⟨(2 * i.1) % 3, by omega⟩)
    (fun i ↦ ⟨(2 * i.1 + 1) % 3, by omega⟩) cC
    (extendMatchingColors_ne hmate_invol hmate_ne (fun _ _ _ h ↦ by cases h))
    (fun i ↦ ⟨Fin.ne_of_val_ne (by dsimp; omega), ne_of_lt3 (by dsimp; omega) (hcC i),
      ne_of_lt3 (by dsimp; omega) (hcC i)⟩)
    (fun i j hj ↦ by
      rcases mod_succ_val hj with ⟨_, _⟩ | ⟨_, _⟩ <;>
        exact ⟨Fin.ne_of_val_ne (by dsimp; omega), Fin.ne_of_val_ne (by dsimp; omega),
          (ne_of_lt3 (by dsimp; omega) (hcC j)).symm, Fin.ne_of_val_ne (by dsimp; omega),
          (ne_of_lt3 (by dsimp; omega) (hcC i)).symm⟩)
    (fun i ↦ by have _ := hr; exact ⟨ne_of_lt3 (by dsimp; omega) (hcC (mate i)),
      ne_of_lt3 (by dsimp; omega) (hcC (mate i))⟩)

private lemma dynamicChromaticNumber_consec_tail {r k : ℕ} {mate : Fin r → Fin r}
    {hmate_invol : ∀ i, mate (mate i) = i} {hmate_ne : ∀ i, mate i ≠ i}
    (hkpos : 0 < k) (hkeven : 2 ∣ k) (hr : k + 6 ≤ r) (heven : 2 ∣ r)
    (hmod : (2 * (r - k - 1)) % 3 = 1) (hconsec : ∀ i : Fin r, (mate i).1 = i.1 ^^^ 1)
    (cPrev : Fin 5) (hcPrev : cPrev = 3 ∨ cPrev = 4) (aT bT cT : Fin k → Fin 5)
    (htri : ∀ t : Fin k, aT t ≠ bT t ∧ aT t ≠ cT t ∧ bT t ≠ cT t)
    (hstep : ∀ t : Fin k, (h : t.1 + 1 < k) → bT t ≠ aT ⟨t.1 + 1, h⟩ ∧
      bT ⟨t.1 + 1, h⟩ ≠ bT t ∧ cT ⟨t.1 + 1, h⟩ ≠ bT t ∧
      aT t ≠ aT ⟨t.1 + 1, h⟩ ∧ cT t ≠ aT ⟨t.1 + 1, h⟩)
    (hmat : ∀ t : Fin k, (h : t.1 ^^^ 1 < k) → cT t ≠ cT ⟨t.1 ^^^ 1, h⟩ ∧
      aT t ≠ cT ⟨t.1 ^^^ 1, h⟩ ∧ bT t ≠ cT ⟨t.1 ^^^ 1, h⟩)
    (hleft : 2 ≠ aT ⟨0, hkpos⟩ ∧ bT ⟨0, hkpos⟩ ≠ 2 ∧ cT ⟨0, hkpos⟩ ≠ 2 ∧
      1 ≠ aT ⟨0, hkpos⟩ ∧ cPrev ≠ aT ⟨0, hkpos⟩)
    (hright : ∀ t : Fin k, t.1 = k - 1 →
      bT t ≠ 0 ∧ 1 ≠ bT t ∧ 3 ≠ bT t ∧ aT t ≠ 0 ∧ cT t ≠ 0) :
    dynamicChromaticNumber (hamBaseGraph r mate hmate_invol hmate_ne) 3 ≤ 5 := by
  have hr2 : r % 2 = 0 := Nat.mod_eq_zero_of_dvd heven
  have hk2 : k % 2 = 0 := Nat.mod_eq_zero_of_dvd hkeven
  let m := r - k; have hm6 : 6 ≤ m := by omega
  have hm_mate : ∀ i : Fin r, (i.1 < m → (mate i).1 < m) ∧
      (m ≤ i.1 → (mate i).1 = m + ((i.1 - m) ^^^ 1)) := fun i ↦ by
    have hm := hconsec i; rw [xor_one_eq] at hm; have hi := i.isLt
    exact ⟨fun _ ↦ by split_ifs at hm <;> omega,
      fun _ ↦ by rw [xor_one_eq]; split_ifs at hm ⊢ <;> omega⟩
  let p : Fin r → Option (Fin 5) := fun i ↦
    if h : m ≤ i.1 then some (cT ⟨i.1 - m, by omega⟩)
    else if i.1 = 0 then some 3 else if i.1 = m - 1 then some cPrev else none
  have hcompat : ∀ i c₁ c₂, p i = some c₁ → p (mate i) = some c₂ → c₁ ≠ c₂ :=
    fun i c₁ c₂ h1 h2 ↦ by
      have hm := hconsec i; rw [xor_one_eq] at hm; have hi := i.isLt
      dsimp [p] at h1 h2; split_ifs at h1 with hge h0 hm1
      · have hmg : m ≤ (mate i).1 := by rw [(hm_mate i).2 hge]; omega
        have htx : (i.1 - m) ^^^ 1 < k := by rw [xor_one_eq]; split_ifs <;> omega
        have hmeq : (⟨(mate i).1 - m, by omega⟩ : Fin k) = ⟨(i.1 - m) ^^^ 1, htx⟩ :=
          Fin.ext (by dsimp; rw [(hm_mate i).2 hge]; omega)
        simp only [hmg, ↓reduceDIte, Option.some.injEq, hmeq] at h1 h2
        rw [← h1, ← h2]; exact (hmat ⟨i.1 - m, by omega⟩ htx).1
      · have hmlt := (hm_mate i).1 (by omega); split_ifs at hm h2 <;> omega
      · have hmlt := (hm_mate i).1 (by omega); split_ifs at hm h2 <;> omega
  let cC := extendMatchingColors mate p
  have hcC_lt : ∀ i : Fin r, i.1 < m → cC i = 3 ∨ cC i = 4 := fun i hi ↦ by
    cases hp : p i with
    | none => exact extendMatchingColors_mem_of_none mate hp
    | some c =>
      dsimp only [cC]; rw [extendMatchingColors_eq_of_some mate hp]; dsimp [p] at hp
      split_ifs at hp <;> try omega
      all_goals cases hp; simp [hcPrev]
  have hcC_ge : ∀ i : Fin r, (h : m ≤ i.1) → cC i = cT ⟨i.1 - m, by omega⟩ := fun i h ↦
    extendMatchingColors_eq_of_some mate (by simp [p, h])
  let colA : Fin r → Fin 5 := fun i ↦
    if h : m ≤ i.1 then aT ⟨i.1 - m, by omega⟩ else ⟨(2 * i.1) % 3, by omega⟩
  let colB : Fin r → Fin 5 := fun i ↦
    if h : m ≤ i.1 then bT ⟨i.1 - m, by omega⟩ else ⟨(2 * i.1 + 1) % 3, by omega⟩
  have hAB : ∀ i : Fin r, i.1 < m →
      (colA i).1 = (2 * i.1) % 3 ∧ (colB i).1 = (2 * i.1 + 1) % 3 := fun i hi ↦
    ⟨by simp [colA, show ¬ m ≤ i.1 by omega], by simp [colB, show ¬ m ≤ i.1 by omega]⟩
  refine dynamic_five_of_ab colA colB cC (extendMatchingColors_ne hmate_invol hmate_ne hcompat)
    (fun i ↦ by
      by_cases h : m ≤ i.1
      · simp only [colA, colB, h, ↓reduceDIte, hcC_ge i h]; exact htri ⟨i.1 - m, by omega⟩
      · obtain ⟨hA, hB⟩ := hAB i (by omega)
        exact ⟨Fin.ne_of_val_ne (by omega), ne_of_lt3 (by omega) (hcC_lt i (by omega)),
          ne_of_lt3 (by omega) (hcC_lt i (by omega))⟩)
    (fun i j hj ↦ by
      rcases mod_succ_val hj with ⟨hlt, hj'⟩ | ⟨heq, hj0⟩
      · by_cases hi : i.1 < m - 1
        · obtain ⟨hAi, hBi⟩ := hAB i (by omega); obtain ⟨hAj, hBj⟩ := hAB j (by omega)
          exact ⟨Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega),
            (ne_of_lt3 (by omega) (hcC_lt j (by omega))).symm, Fin.ne_of_val_ne (by omega),
            (ne_of_lt3 (by omega) (hcC_lt i (by omega))).symm⟩
        · by_cases him : i.1 = m - 1
          · have hjge : m ≤ j.1 := by omega
            have h0 : (⟨j.1 - m, by omega⟩ : Fin k) = ⟨0, hkpos⟩ := Fin.ext (by dsimp; omega)
            have hAi : colA i = 1 := Fin.ext (by rw [(hAB i (by omega)).1]; dsimp; omega)
            have hBi : colB i = 2 := Fin.ext (by rw [(hAB i (by omega)).2]; dsimp; omega)
            have hCi : cC i = cPrev := extendMatchingColors_eq_of_some mate
              (by dsimp [p]; split_ifs <;> first | rfl | omega)
            simp only [colA, colB, hjge, ↓reduceDIte, hcC_ge j hjge, h0, hAi, hBi, hCi]
            exact hleft
          · have hige : m ≤ i.1 := by omega
            have hjge : m ≤ j.1 := by omega
            have hst : (i.1 - m) + 1 < k := by omega
            have hjeq : (⟨j.1 - m, by omega⟩ : Fin k) = ⟨i.1 - m + 1, hst⟩ :=
              Fin.ext (by dsimp; omega)
            simp only [colA, colB, hige, hjge, ↓reduceDIte, hcC_ge i hige, hcC_ge j hjge, hjeq]
            exact hstep ⟨i.1 - m, by omega⟩ hst
      · have hige : m ≤ i.1 := by omega
        have hAj : colA j = 0 := Fin.ext (by rw [(hAB j (by omega)).1]; dsimp; omega)
        have hBj : colB j = 1 := Fin.ext (by rw [(hAB j (by omega)).2]; dsimp; omega)
        have hCj : cC j = 3 :=
          extendMatchingColors_eq_of_some mate (by simp [p, hj0, show ¬ m ≤ 0 by omega])
        simp only [colA, colB, hige, ↓reduceDIte, hcC_ge i hige, hAj, hBj, hCj]
        exact hright ⟨i.1 - m, by omega⟩ (by dsimp; omega))
    (fun i ↦ by
      by_cases hge : m ≤ i.1
      · have hmg : m ≤ (mate i).1 := by rw [(hm_mate i).2 hge]; omega
        have htx : (i.1 - m) ^^^ 1 < k := by rw [xor_one_eq]; split_ifs <;> omega
        have hmeq : (⟨(mate i).1 - m, by omega⟩ : Fin k) = ⟨(i.1 - m) ^^^ 1, htx⟩ :=
          Fin.ext (by dsimp; rw [(hm_mate i).2 hge]; omega)
        simp only [colA, colB, hge, ↓reduceDIte, hcC_ge (mate i) hmg, hmeq]
        exact ⟨(hmat ⟨i.1 - m, by omega⟩ htx).2.1, (hmat ⟨i.1 - m, by omega⟩ htx).2.2⟩
      · have hmlt : (mate i).1 < m := (hm_mate i).1 (by omega)
        exact ⟨ne_of_lt3 (by rw [(hAB i (by omega)).1]; omega) (hcC_lt (mate i) hmlt),
          ne_of_lt3 (by rw [(hAB i (by omega)).2]; omega) (hcC_lt (mate i) hmlt)⟩)

/-- Consecutive matching case with `2 * r ≡ 1 (mod 3)` (`8 ≤ r`, `2 ∣ r`, `mate i = i ^^^ 1`). -/
theorem dynamicChromaticNumber_hamBaseGraph_le_five_of_consec_mod_one {r : ℕ}
    {mate : Fin r → Fin r} {hmate_invol : ∀ i, mate (mate i) = i}
    {hmate_ne : ∀ i, mate i ≠ i} (hr : 8 ≤ r) (heven : 2 ∣ r) (hmod : (2 * r) % 3 = 1)
    (hconsec : ∀ i : Fin r, (mate i).1 = i.1 ^^^ 1) :
    dynamicChromaticNumber (hamBaseGraph r mate hmate_invol hmate_ne) 3 ≤ 5 :=
  dynamicChromaticNumber_consec_tail (k := 2) (by decide) (by decide) hr heven (by omega) hconsec
    3 (Or.inl rfl) ![4, 2] ![1, 4] ![0, 3] (by decide) (by decide) (by decide) (by decide)
    (by decide)

/-- Consecutive matching case with `2 * r ≡ 2 (mod 3)` (`10 ≤ r`, `2 ∣ r`, `mate i = i ^^^ 1`). -/
theorem dynamicChromaticNumber_hamBaseGraph_le_five_of_consec_mod_two {r : ℕ}
    {mate : Fin r → Fin r} {hmate_invol : ∀ i, mate (mate i) = i}
    {hmate_ne : ∀ i, mate i ≠ i} (hr : 10 ≤ r) (heven : 2 ∣ r) (hmod : (2 * r) % 3 = 2)
    (hconsec : ∀ i : Fin r, (mate i).1 = i.1 ^^^ 1) :
    dynamicChromaticNumber (hamBaseGraph r mate hmate_invol hmate_ne) 3 ≤ 5 :=
  dynamicChromaticNumber_consec_tail (k := 4) (by decide) (by decide) hr heven (by omega) hconsec
    4 (Or.inr rfl) ![3, 2, 4, 1] ![1, 3, 2, 4] ![4, 0, 0, 3] (by decide) (by decide) (by decide)
    (by decide) (by decide)

private def cycDist {r : ℕ} (i k : Fin r) : ℕ := min (k - i).1 (i - k).1

private lemma cycDist_val {r : ℕ} (i k : Fin r) :
    cycDist i k = min ((k.1 + r - i.1) % r) ((i.1 + r - k.1) % r) := by
  have h1 : (k - i).1 = (k.1 + r - i.1) % r := by rw [Fin.val_sub]; congr 1; have := i.isLt; omega
  have h2 : (i - k).1 = (i.1 + r - k.1) % r := by rw [Fin.val_sub]; congr 1; have := k.isLt; omega
  simp only [cycDist, h1, h2]

private lemma two_dvd_of_mate {r : ℕ} {mate : Fin r → Fin r}
    (hmate_invol : ∀ i, mate (mate i) = i) (hmate_ne : ∀ i, mate i ≠ i) : 2 ∣ r := by
  let s₁ := Finset.univ.filter fun i : Fin r ↦ i.1 < (mate i).1
  let s₂ := Finset.univ.filter fun i : Fin r ↦ (mate i).1 < i.1
  have hcard : s₁.card = s₂.card := Finset.card_bij (fun i _ ↦ mate i)
    (fun i hi ↦ by simpa [s₁, s₂, hmate_invol] using hi)
    (fun _ _ _ _ h ↦ by simpa [hmate_invol] using congrArg mate h)
    (fun b hb ↦ ⟨mate b, by simpa [s₁, s₂, hmate_invol] using hb, hmate_invol b⟩)
  have hunion : s₁ ∪ s₂ = Finset.univ := by
    ext i; simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (lt_or_gt_of_ne fun h ↦ hmate_ne i (Fin.ext h).symm)
  have h := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega),
    Finset.card_univ, Fintype.card_fin, hcard] at h
  exact ⟨s₂.card, by dsimp only [s₂] at h ⊢; omega⟩

private def nonconsecPrecolor {r : ℕ} (j : Fin r) (c0 cj dL dR : Fin 5) (i : Fin r) :
    Option (Fin 5) :=
  if i.1 = 0 then some c0 else if i.1 = j.1 then some cj
  else if i.1 = 1 then some 3 else if i.1 = r - 1 then some 4
  else if i.1 = j.1 - 1 then some dL else if i.1 = j.1 + 1 then some dR else none

private lemma nonconsecPrecolor_cases {r : ℕ} {j : Fin r} {c0 cj dL dR : Fin 5}
    {u : Fin r} {c : Fin 5} (hu : nonconsecPrecolor j c0 cj dL dR u = some c) :
    (u.1 = 0 ∧ c = c0) ∨ (u.1 = j.1 ∧ c = cj) ∨
    (u.1 = 1 ∧ c = 3) ∨ (u.1 = r - 1 ∧ c = 4) ∨
    (u.1 = j.1 - 1 ∧ c = dL) ∨ (u.1 = j.1 + 1 ∧ c = dR) := by
  unfold nonconsecPrecolor at hu
  split_ifs at hu with u0 uj u1 ur uL uR
  · cases hu; exact Or.inl ⟨u0, rfl⟩
  · cases hu; exact Or.inr (Or.inl ⟨uj, rfl⟩)
  · cases hu; exact Or.inr (Or.inr (Or.inl ⟨u1, rfl⟩))
  · cases hu; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ur, rfl⟩)))
  · cases hu; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨uL, rfl⟩))))
  · cases hu; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨uR, rfl⟩))))

private lemma nonconsecPrecolor_compat {r : ℕ} {mate : Fin r → Fin r}
    (hmate_invol : ∀ i, mate (mate i) = i) (hmate_ne : ∀ i, mate i ≠ i)
    (hr : 4 ≤ r) (j : Fin r) (hj_eq : mate ⟨0, by omega⟩ = j)
    (hj_lo : 2 ≤ j.1) (hj_hi : j.1 ≤ r - 2) (c0 cj dL dR : Fin 5)
    (hc0j : c0 ≠ cj) (hdne : dL ≠ dR)
    (h1L : (mate ⟨1, by omega⟩).1 = j.1 - 1 → dL ≠ 3)
    (h1R : (mate ⟨1, by omega⟩).1 = j.1 + 1 → dR ≠ 3)
    (hrL : (mate ⟨r - 1, by omega⟩).1 = j.1 - 1 → dL ≠ 4)
    (hrR : (mate ⟨r - 1, by omega⟩).1 = j.1 + 1 → dR ≠ 4) :
    ∀ i c₁ c₂, nonconsecPrecolor j c0 cj dL dR i = some c₁ →
      nonconsecPrecolor j c0 cj dL dR (mate i) = some c₂ → c₁ ≠ c₂ := by
  intro i c₁ c₂ h1 h2
  have hmj : mate j = ⟨0, by omega⟩ := by rw [← hj_eq, hmate_invol]
  have h34 : (3 : Fin 5) ≠ 4 := by decide
  have h1_lt : 1 < r := by omega
  have hr1_lt : r - 1 < r := by omega
  have hne : (mate i).1 ≠ i.1 := fun h ↦ hmate_ne i (Fin.ext h)
  have h0m : ∀ u : Fin r, u.1 = 0 → (mate u).1 = j.1 := fun u h ↦ by
    rw [show u = ⟨0, by omega⟩ from Fin.ext h, hj_eq]
  have hjm : ∀ u : Fin r, u.1 = j.1 → (mate u).1 = 0 := fun u h ↦ by
    rw [show u = j from Fin.ext h, hmj]
  have hnot0j : i.1 ≠ 0 → i.1 ≠ j.1 → (mate i).1 ≠ 0 ∧ (mate i).1 ≠ j.1 := fun h0 hj ↦
    ⟨fun h ↦ hj (by have := h0m (mate i) h; rw [hmate_invol] at this; omega),
     fun h ↦ h0 (by have := hjm (mate i) h; rw [hmate_invol] at this; omega)⟩
  have hmi : ∀ {n} (hn : n < r), i.1 = n → (mate ⟨n, hn⟩).1 = (mate i).1 := fun _ h ↦ by
    rw [show (⟨_, _⟩ : Fin r) = i from Fin.ext h.symm]
  have hmm : ∀ {n} (hn : n < r), (mate i).1 = n → (mate ⟨n, hn⟩).1 = i.1 := fun _ h ↦ by
    rw [show (⟨_, _⟩ : Fin r) = mate i from Fin.ext h.symm, hmate_invol]
  rcases nonconsecPrecolor_cases h1 with
      ⟨a1, rfl⟩ | ⟨a2, rfl⟩ | ⟨a3, rfl⟩ | ⟨a4, rfl⟩ | ⟨a5, rfl⟩ | ⟨a6, rfl⟩
  · have hm_eq := h0m i a1
    have hj_ne : j.1 ≠ 0 ∧ j.1 ≠ 1 ∧ j.1 ≠ r - 1 ∧ j.1 ≠ j.1 - 1 ∧ j.1 ≠ j.1 + 1 := by omega
    rcases nonconsecPrecolor_cases h2 with
        ⟨b, rfl⟩ | ⟨_, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact absurd (hm_eq.symm.trans b) hj_ne.1
    · exact hc0j
    · exact absurd (hm_eq.symm.trans b) hj_ne.2.1
    · exact absurd (hm_eq.symm.trans b) hj_ne.2.2.1
    · exact absurd (hm_eq.symm.trans b) hj_ne.2.2.2.1
    · exact absurd (hm_eq.symm.trans b) hj_ne.2.2.2.2
  · have hm_eq := hjm i a2
    have h0_ne : 0 ≠ j.1 ∧ (0 : ℕ) ≠ 1 ∧ 0 ≠ r - 1 ∧ 0 ≠ j.1 - 1 ∧ 0 ≠ j.1 + 1 := by omega
    rcases nonconsecPrecolor_cases h2 with
        ⟨_, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact hc0j.symm
    · exact absurd (hm_eq.symm.trans b) h0_ne.1
    · exact absurd (hm_eq.symm.trans b) h0_ne.2.1
    · exact absurd (hm_eq.symm.trans b) h0_ne.2.2.1
    · exact absurd (hm_eq.symm.trans b) h0_ne.2.2.2.1
    · exact absurd (hm_eq.symm.trans b) h0_ne.2.2.2.2
  · have hi0j : i.1 ≠ 0 ∧ i.1 ≠ j.1 := by omega
    obtain ⟨hm0', hmj'⟩ := hnot0j hi0j.1 hi0j.2
    rcases nonconsecPrecolor_cases h2 with
        ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨_, rfl⟩ | ⟨b5, rfl⟩ | ⟨b6, rfl⟩
    · exact absurd b hm0'
    · exact absurd b hmj'
    · exact absurd (b.trans a3.symm) hne
    · exact h34
    · exact (h1L ((hmi h1_lt a3).trans b5)).symm
    · exact (h1R ((hmi h1_lt a3).trans b6)).symm
  · have hi0j : i.1 ≠ 0 ∧ i.1 ≠ j.1 := by omega
    obtain ⟨hm0', hmj'⟩ := hnot0j hi0j.1 hi0j.2
    rcases nonconsecPrecolor_cases h2 with
        ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨_, rfl⟩ | ⟨b, rfl⟩ | ⟨b5, rfl⟩ | ⟨b6, rfl⟩
    · exact absurd b hm0'
    · exact absurd b hmj'
    · exact h34.symm
    · exact absurd (b.trans a4.symm) hne
    · exact (hrL ((hmi hr1_lt a4).trans b5)).symm
    · exact (hrR ((hmi hr1_lt a4).trans b6)).symm
  · have hi0j : i.1 ≠ 0 ∧ i.1 ≠ j.1 := by omega
    obtain ⟨hm0', hmj'⟩ := hnot0j hi0j.1 hi0j.2
    rcases nonconsecPrecolor_cases h2 with
        ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b3, rfl⟩ | ⟨b4, rfl⟩ | ⟨b, rfl⟩ | ⟨_, rfl⟩
    · exact absurd b hm0'
    · exact absurd b hmj'
    · exact h1L ((hmm h1_lt b3).trans a5)
    · exact hrL ((hmm hr1_lt b4).trans a5)
    · exact absurd (b.trans a5.symm) hne
    · exact hdne
  · have hi0j : i.1 ≠ 0 ∧ i.1 ≠ j.1 := by omega
    obtain ⟨hm0', hmj'⟩ := hnot0j hi0j.1 hi0j.2
    rcases nonconsecPrecolor_cases h2 with
        ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b3, rfl⟩ | ⟨b4, rfl⟩ | ⟨_, rfl⟩ | ⟨b, rfl⟩
    · exact absurd b hm0'
    · exact absurd b hmj'
    · exact h1R ((hmm h1_lt b3).trans a6)
    · exact hrR ((hmm hr1_lt b4).trans a6)
    · exact hdne.symm
    · exact absurd (b.trans a6.symm) hne

private lemma nonconsec_not_jp1 {r : ℕ} {mate : Fin r → Fin r} (hmate_ne : ∀ i, mate i ≠ i)
    (hr : 4 ≤ r) (heven : 2 ∣ r) (hmod : (2 * r) % 3 ≠ 0) (j : Fin r)
    (hj_hi : j.1 ≤ r - 2) (hmax : ∀ i : Fin r, cycDist i (mate i) ≤ cycDist ⟨0, by omega⟩ j) :
    j.1 = 2 → (mate ⟨r - 1, by omega⟩).1 ≠ j.1 + 1 := fun hj2 hm ↦ by
  have hr2 : r % 2 = 0 := Nat.mod_eq_zero_of_dvd heven
  have h0j_dist : cycDist (⟨0, by omega⟩ : Fin r) j = min j.1 (r - j.1) := by
    rw [cycDist_val]; dsimp
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt, zero_add, Nat.mod_eq_of_lt (by omega)]
  by_cases hr4 : r = 4
  · exact hmate_ne ⟨r - 1, by omega⟩ (Fin.ext (by dsimp; omega))
  · have hr6 : r ≠ 6 := fun h ↦ by subst h; exact hmod (by decide)
    have hr8 : 8 ≤ r := by omega
    have h4 : cycDist (⟨r - 1, by omega⟩ : Fin r) (mate ⟨r - 1, by omega⟩) = 4 := by
      rw [cycDist_val]; dsimp; rw [hm, show j.1 + 1 + r - (r - 1) = 4 by omega,
        Nat.mod_eq_of_lt (by omega), show r - 1 + r - (j.1 + 1) = (r - 4) + r by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hle := hmax ⟨r - 1, by omega⟩; rw [h4, h0j_dist] at hle; omega

private lemma nonconsec_not_jm1 {r : ℕ} {mate : Fin r → Fin r} (hmate_ne : ∀ i, mate i ≠ i)
    (hr : 4 ≤ r) (heven : 2 ∣ r) (hmod : (2 * r) % 3 ≠ 0) (j : Fin r)
    (hj_lo : 2 ≤ j.1) (hmax : ∀ i : Fin r, cycDist i (mate i) ≤ cycDist ⟨0, by omega⟩ j) :
    j.1 = r - 2 → (mate ⟨1, by omega⟩).1 ≠ j.1 - 1 := fun hjr hm ↦ by
  have hr2 : r % 2 = 0 := Nat.mod_eq_zero_of_dvd heven
  have h0j_dist : cycDist (⟨0, by omega⟩ : Fin r) j = min j.1 (r - j.1) := by
    rw [cycDist_val]; dsimp
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt, zero_add, Nat.mod_eq_of_lt (by omega)]
  by_cases hr4 : r = 4
  · exact hmate_ne ⟨1, by omega⟩ (Fin.ext (by dsimp; omega))
  · have hr6 : r ≠ 6 := fun h ↦ by subst h; exact hmod (by decide)
    have hr8 : 8 ≤ r := by omega
    have h4 : cycDist (⟨1, by omega⟩ : Fin r) (mate ⟨1, by omega⟩) = 4 := by
      rw [cycDist_val]; dsimp; rw [hm, show j.1 - 1 + r - 1 = (r - 4) + r by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), show 1 + r - (j.1 - 1) = 4 by omega,
        Nat.mod_eq_of_lt (by omega)]; omega
    have hle := hmax ⟨1, by omega⟩; rw [h4, h0j_dist] at hle; omega

private lemma nonconsecPrecolor_at_0 {r : ℕ} (j : Fin r) (c0 cj dL dR : Fin 5) {i : Fin r}
    (h : i.1 = 0) : nonconsecPrecolor j c0 cj dL dR i = some c0 := by
  unfold nonconsecPrecolor; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma nonconsecPrecolor_at_j {r : ℕ} {j : Fin r} (hj_lo : 2 ≤ j.1)
    (c0 cj dL dR : Fin 5) {i : Fin r} (h : i.1 = j.1) :
    nonconsecPrecolor j c0 cj dL dR i = some cj := by
  have h0 : i.1 ≠ 0 := by omega
  unfold nonconsecPrecolor
  rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h0, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

private lemma nonconsecPrecolor_at_1 {r : ℕ} {j : Fin r} (hj_lo : 2 ≤ j.1)
    (c0 cj dL dR : Fin 5) {i : Fin r} (h : i.1 = 1) :
    nonconsecPrecolor j c0 cj dL dR i = some 3 := by
  have h0 : i.1 ≠ 0 := by omega
  have hj : i.1 ≠ j.1 := by omega
  unfold nonconsecPrecolor
  rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h0, ite_eq_right_iff.mpr fun hp ↦ absurd hp hj,
    ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

private lemma nonconsecPrecolor_at_r1 {r : ℕ} (hr : 4 ≤ r) {j : Fin r} (hj_hi : j.1 ≤ r - 2)
    (c0 cj dL dR : Fin 5) {i : Fin r} (h : i.1 = r - 1) :
    nonconsecPrecolor j c0 cj dL dR i = some 4 := by
  have h0 : i.1 ≠ 0 := by omega
  have hj : i.1 ≠ j.1 := by omega
  have h1 : i.1 ≠ 1 := by omega
  unfold nonconsecPrecolor
  rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h0, ite_eq_right_iff.mpr fun hp ↦ absurd hp hj,
    ite_eq_right_iff.mpr fun hp ↦ absurd hp h1, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

private lemma nonconsecPrecolor_at_jm1 {r : ℕ} {j : Fin r} (hj_lo : 2 < j.1)
    (c0 cj dL dR : Fin 5) {i : Fin r} (h : i.1 = j.1 - 1) :
    nonconsecPrecolor j c0 cj dL dR i = some dL := by
  have h0 : i.1 ≠ 0 := by omega
  have hj : i.1 ≠ j.1 := by omega
  have h1 : i.1 ≠ 1 := by omega
  have hr1 : i.1 ≠ r - 1 := by omega
  unfold nonconsecPrecolor
  rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h0, ite_eq_right_iff.mpr fun hp ↦ absurd hp hj,
    ite_eq_right_iff.mpr fun hp ↦ absurd hp h1, ite_eq_right_iff.mpr fun hp ↦ absurd hp hr1,
    ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

private lemma nonconsecPrecolor_at_jp1 {r : ℕ} {j : Fin r} (hj_lo : 2 ≤ j.1)
    (hj_hi : j.1 < r - 2) (c0 cj dL dR : Fin 5) {i : Fin r} (h : i.1 = j.1 + 1) :
    nonconsecPrecolor j c0 cj dL dR i = some dR := by
  have h0 : i.1 ≠ 0 := by omega
  have hj : i.1 ≠ j.1 := by omega
  have h1 : i.1 ≠ 1 := by omega
  have hr1 : i.1 ≠ r - 1 := by omega
  have hL : i.1 ≠ j.1 - 1 := by omega
  unfold nonconsecPrecolor
  rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h0, ite_eq_right_iff.mpr fun hp ↦ absurd hp hj,
    ite_eq_right_iff.mpr fun hp ↦ absurd hp h1, ite_eq_right_iff.mpr fun hp ↦ absurd hp hr1,
    ite_eq_right_iff.mpr fun hp ↦ absurd hp hL, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

private lemma nonconsec_precolor_exists {r : ℕ} {mate : Fin r → Fin r}
    (hmate_invol : ∀ i, mate (mate i) = i) (hmate_ne : ∀ i, mate i ≠ i)
    (hr : 4 ≤ r) (heven : 2 ∣ r) (hmod : (2 * r) % 3 ≠ 0) (j : Fin r)
    (hj_eq : mate ⟨0, by omega⟩ = j) (hj_lo : 2 ≤ j.1) (hj_hi : j.1 ≤ r - 2)
    (hmax : ∀ i : Fin r, cycDist i (mate i) ≤ cycDist ⟨0, by omega⟩ j) (c0 cj : Fin 5)
    (hc0j : c0 ≠ cj) :
    ∃ (dL dR : Fin 5) (cC : Fin r → Fin 5),
      ((dL = 3 ∧ dR = 4) ∨ (dL = 4 ∧ dR = 3)) ∧ (∀ i, cC (mate i) ≠ cC i) ∧
      (∀ i : Fin r, i.1 = 0 → cC i = c0) ∧ (∀ i : Fin r, i.1 = j.1 → cC i = cj) ∧
      (∀ i : Fin r, i.1 = 1 → cC i = 3) ∧ (∀ i : Fin r, i.1 = r - 1 → cC i = 4) ∧
      (∀ i : Fin r, i.1 = j.1 - 1 → cC i = dL) ∧ (∀ i : Fin r, i.1 = j.1 + 1 → cC i = dR) ∧
      (∀ i : Fin r, i.1 ≠ 0 → i.1 ≠ j.1 → cC i = 3 ∨ cC i = 4) := by
  have hnot_jp1 := nonconsec_not_jp1 hmate_ne hr heven hmod j hj_hi hmax
  have hnot_jm1 := nonconsec_not_jm1 hmate_ne hr heven hmod j hj_lo hmax
  let b := (mate ⟨1, by omega⟩).1 = j.1 - 1 ∨ (mate ⟨r - 1, by omega⟩).1 = j.1 + 1
  have : Decidable b := inferInstance
  let dL : Fin 5 := if b then 4 else 3
  let dR : Fin 5 := if b then 3 else 4
  have hdLR : (dL = 3 ∧ dR = 4) ∨ (dL = 4 ∧ dR = 3) := by by_cases hb : b <;> simp [dL, dR, hb]
  have hdne : dL ≠ dR := by rcases hdLR with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
  have hj2 : j.1 = 2 → dL = 3 := fun h ↦ by
    have hnb : ¬ b := not_or.mpr ⟨fun h1 ↦ hmate_ne ⟨1, by omega⟩ (Fin.ext (by dsimp; omega)),
      hnot_jp1 h⟩
    simp [dL, hnb]
  have hjr : j.1 = r - 2 → dR = 4 := fun h ↦ by
    have hnb : ¬ b := not_or.mpr ⟨hnot_jm1 h,
      fun h1 ↦ hmate_ne ⟨r - 1, by omega⟩ (Fin.ext (by dsimp; omega))⟩
    simp [dR, hnb]
  have hm_inj : (mate ⟨1, by omega⟩).1 ≠ (mate ⟨r - 1, by omega⟩).1 := fun h ↦ by
    have hinv := congrArg (fun x ↦ (mate x).1) (Fin.ext h : mate ⟨1, by omega⟩ = mate ⟨r - 1, _⟩)
    rw [hmate_invol, hmate_invol] at hinv; dsimp at hinv; omega
  have h1L : (mate ⟨1, by omega⟩).1 = j.1 - 1 → dL ≠ 3 := fun h ↦ by
    have hb : b := Or.inl h; simp [dL, hb]
  have h1R : (mate ⟨1, by omega⟩).1 = j.1 + 1 → dR ≠ 3 := fun h ↦ by
    have hnb : ¬ b := by
      rintro (h' | h')
      · omega
      · exact absurd (h.trans h'.symm) hm_inj
    simp [dR, hnb]
  have hrL : (mate ⟨r - 1, by omega⟩).1 = j.1 - 1 → dL ≠ 4 := fun h ↦ by
    have hnb : ¬ b := by
      rintro (h' | h')
      · exact absurd (h'.trans h.symm) hm_inj
      · omega
    simp [dL, hnb]
  have hrR : (mate ⟨r - 1, by omega⟩).1 = j.1 + 1 → dR ≠ 4 := fun h ↦ by
    have hb : b := Or.inr h; simp [dR, hb]
  have hcompat := nonconsecPrecolor_compat hmate_invol hmate_ne hr j hj_eq hj_lo hj_hi c0 cj dL dR
    hc0j hdne h1L h1R hrL hrR
  refine ⟨dL, dR, extendMatchingColors mate (nonconsecPrecolor j c0 cj dL dR), hdLR,
    extendMatchingColors_ne hmate_invol hmate_ne hcompat,
    fun i h ↦ extendMatchingColors_eq_of_some mate (nonconsecPrecolor_at_0 j c0 cj dL dR h),
    fun i h ↦ extendMatchingColors_eq_of_some mate (nonconsecPrecolor_at_j hj_lo c0 cj dL dR h),
    fun i h ↦ extendMatchingColors_eq_of_some mate (nonconsecPrecolor_at_1 hj_lo c0 cj dL dR h),
    fun i h ↦ extendMatchingColors_eq_of_some mate
      (nonconsecPrecolor_at_r1 hr hj_hi c0 cj dL dR h),
    fun i h ↦ by
      by_cases hj2' : j.1 = 2
      · rw [hj2 hj2']
        exact extendMatchingColors_eq_of_some mate
          (nonconsecPrecolor_at_1 hj_lo c0 cj 3 dR (by omega))
      · exact extendMatchingColors_eq_of_some mate
          (nonconsecPrecolor_at_jm1 (by omega) c0 cj dL dR h),
    fun i h ↦ by
      by_cases hjr' : j.1 = r - 2
      · rw [hjr hjr']
        exact extendMatchingColors_eq_of_some mate
          (nonconsecPrecolor_at_r1 hr hj_hi c0 cj dL 4 (by omega))
      · exact extendMatchingColors_eq_of_some mate
          (nonconsecPrecolor_at_jp1 hj_lo (by omega) c0 cj dL dR h),
    fun i h0 hj ↦ ?_⟩
  cases hp : nonconsecPrecolor j c0 cj dL dR i with
  | none => exact extendMatchingColors_mem_of_none mate hp
  | some c =>
    rw [extendMatchingColors_eq_of_some mate hp]
    rcases nonconsecPrecolor_cases hp with
        ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact absurd h h0
    · exact absurd h hj
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact hdLR.elim (fun ⟨h1, _⟩ ↦ Or.inl h1) (fun ⟨h1, _⟩ ↦ Or.inr h1)
    · exact hdLR.elim (fun ⟨_, h2⟩ ↦ Or.inr h2) (fun ⟨_, h2⟩ ↦ Or.inl h2)

private lemma nonconsec_normalized {r : ℕ} {mate : Fin r → Fin r}
    {hmate_invol : ∀ i, mate (mate i) = i} {hmate_ne : ∀ i, mate i ≠ i}
    (hr : 4 ≤ r) (heven : 2 ∣ r) (hmod : (2 * r) % 3 ≠ 0) (j : Fin r)
    (hj_eq : mate ⟨0, by omega⟩ = j) (hj_lo : 2 ≤ j.1) (hj_hi : j.1 ≤ r - 2)
    (hP : (2 * (j.1 - 1)) % 3 ≠ 1)
    (hmax : ∀ i : Fin r, cycDist i (mate i) ≤ cycDist ⟨0, by omega⟩ j) :
    dynamicChromaticNumber (hamBaseGraph r mate hmate_invol hmate_ne) 3 ≤ 5 := by
  let i0 : Fin r := ⟨0, by omega⟩
  have hmj : mate j = i0 := by rw [← hj_eq, hmate_invol]
  let c0 : Fin 5 := if (2 * (j.1 - 1)) % 3 = 0 then 2 else 1
  let cj : Fin 5 := if (2 * (j.1 - 1)) % 3 = 0 then 1 else 2
  have hc0j : (c0 = 2 ∧ cj = 1) ∨ (c0 = 1 ∧ cj = 2) := by
    by_cases h : (2 * (j.1 - 1)) % 3 = 0 <;> simp [c0, cj, h]
  have hc0j_ne : c0 ≠ cj := by rcases hc0j with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
  obtain ⟨dL, dR, cC, hdLR, hcC_ne, hcC_0, hcC_j, hcC_1, hcC_r1, hcC_jm1, hcC_jp1, hcC_mid⟩ :=
    nonconsec_precolor_exists hmate_invol hmate_ne hr heven hmod j hj_eq hj_lo hj_hi hmax c0 cj
      hc0j_ne
  let colA : Fin r → Fin 5 := fun i ↦
    if i.1 = 0 then 3 else if i.1 < j.1 then ⟨(2 * (i.1 - 1)) % 3, by omega⟩
    else if i.1 = j.1 then dR else ⟨(2 * (r - 1 - i.1) + 1) % 3, by omega⟩
  let colB : Fin r → Fin 5 := fun i ↦
    if i.1 = 0 then 4 else if i.1 < j.1 then ⟨(2 * (i.1 - 1) + 1) % 3, by omega⟩
    else if i.1 = j.1 then dL else ⟨(2 * (r - 1 - i.1)) % 3, by omega⟩
  have hP_val : ∀ i : Fin r, 0 < i.1 → i.1 < j.1 →
      (colA i).1 = (2 * (i.1 - 1)) % 3 ∧ (colB i).1 = (2 * (i.1 - 1) + 1) % 3 := fun i h0 hlt ↦
    ⟨by dsimp [colA]; split_ifs <;> first | rfl | omega,
      by dsimp [colB]; split_ifs <;> first | rfl | omega⟩
  have hQ_val : ∀ i : Fin r, j.1 < i.1 →
      (colA i).1 = (2 * (r - 1 - i.1) + 1) % 3 ∧ (colB i).1 = (2 * (r - 1 - i.1)) % 3 :=
    fun i hgt ↦ ⟨by dsimp [colA]; split_ifs <;> first | rfl | omega,
      by dsimp [colB]; split_ifs <;> first | rfl | omega⟩
  have h0_val : ∀ i : Fin r, i.1 = 0 → colA i = 3 ∧ colB i = 4 ∧ cC i = c0 := fun i h ↦
    ⟨by simp [colA, h], by simp [colB, h], hcC_0 i h⟩
  have hj_val : ∀ i : Fin r, i.1 = j.1 → colA i = dR ∧ colB i = dL ∧ cC i = cj := fun i h ↦
    ⟨by dsimp [colA]; split_ifs <;> first | rfl | omega,
      by dsimp [colB]; split_ifs <;> first | rfl | omega, hcC_j i h⟩
  have hdL_mem : dL = 3 ∨ dL = 4 := by rcases hdLR with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hdR_mem : dR = 3 ∨ dR = 4 := by rcases hdLR with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  refine dynamic_five_of_ab colA colB cC hcC_ne (fun i ↦ by
      by_cases h0 : i.1 = 0
      · obtain ⟨hA, hB, hC⟩ := h0_val i h0; rw [hA, hB, hC]
        rcases hc0j with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h'] <;> decide
      · by_cases hj : i.1 = j.1
        · obtain ⟨hA, hB, hC⟩ := hj_val i hj; rw [hA, hB, hC]
          rcases hdLR with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hc0j with ⟨_, h3⟩ | ⟨_, h3⟩ <;>
            rw [h1, h2, h3] <;> decide
        · have hmid := hcC_mid i h0 hj
          by_cases hlt : i.1 < j.1
          · obtain ⟨hA, hB⟩ := hP_val i (by omega) hlt
            exact ⟨Fin.ne_of_val_ne (by omega), ne_of_lt3 (by omega) hmid,
              ne_of_lt3 (by omega) hmid⟩
          · obtain ⟨hA, hB⟩ := hQ_val i (by omega)
            exact ⟨Fin.ne_of_val_ne (by omega), ne_of_lt3 (by omega) hmid,
              ne_of_lt3 (by omega) hmid⟩)
    (fun i k hk ↦ by
      rcases mod_succ_val hk with ⟨hlt, hk'⟩ | ⟨heq, hk0⟩
      · by_cases h0 : i.1 = 0
        · obtain ⟨hAi, hBi, hCi⟩ := h0_val i h0
          obtain ⟨hAk, hBk⟩ := hP_val k (by omega) (by omega)
          have hAk0 : colA k = 0 := Fin.ext (by rw [hAk]; dsimp; omega)
          rw [hAi, hBi, hCi, hAk0, hcC_1 k (by omega)]
          refine ⟨by decide, Fin.ne_of_val_ne (by dsimp; omega), by decide, by decide, ?_⟩
          rcases hc0j with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h'] <;> decide
        · by_cases hlt1 : i.1 < j.1 - 1
          · obtain ⟨hAi, hBi⟩ := hP_val i (by omega) (by omega)
            obtain ⟨hAk, hBk⟩ := hP_val k (by omega) (by omega)
            exact ⟨Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega),
              (ne_of_lt3 (by omega) (hcC_mid k (by omega) (by omega))).symm,
              Fin.ne_of_val_ne (by omega), (ne_of_lt3 (by omega) (hcC_mid i h0 (by omega))).symm⟩
          · by_cases hjm : i.1 = j.1 - 1
            · obtain ⟨hAi, hBi⟩ := hP_val i (by omega) (by omega)
              obtain ⟨hAk, hBk, hCk⟩ := hj_val k (by omega); rw [hAk, hBk, hCk, hcC_jm1 i hjm]
              refine ⟨ne_of_lt3 (by omega) hdR_mem, (ne_of_lt3 (by omega) hdL_mem).symm,
                Fin.ne_of_val_ne (by dsimp [cj]; split_ifs <;> dsimp <;> omega),
                ne_of_lt3 (by omega) hdR_mem, ?_⟩
              rcases hdLR with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
            · by_cases hj : i.1 = j.1
              · obtain ⟨hAi, hBi, hCi⟩ := hj_val i hj; obtain ⟨hAk, hBk⟩ := hQ_val k (by omega)
                rw [hAi, hBi, hCi, hcC_jp1 k (by omega)]
                refine ⟨(ne_of_lt3 (by omega) hdL_mem).symm, ne_of_lt3 (by omega) hdL_mem, ?_,
                  (ne_of_lt3 (by omega) hdR_mem).symm,
                  Fin.ne_of_val_ne (by dsimp [cj]; split_ifs <;> dsimp <;> omega)⟩
                rcases hdLR with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
              · obtain ⟨hAi, hBi⟩ := hQ_val i (by omega); obtain ⟨hAk, hBk⟩ := hQ_val k (by omega)
                exact ⟨Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega),
                  (ne_of_lt3 (by omega) (hcC_mid k (by omega) (by omega))).symm,
                  Fin.ne_of_val_ne (by omega), (ne_of_lt3 (by omega) (hcC_mid i h0 hj)).symm⟩
      · obtain ⟨hAi, hBi⟩ := hQ_val i (by omega); obtain ⟨hAk, hBk, hCk⟩ := h0_val k hk0
        have hBi0 : colB i = 0 := Fin.ext (by rw [hBi]; dsimp; omega)
        rw [hAk, hBk, hCk, hBi0, hcC_r1 i (by omega)]
        refine ⟨by decide, by decide, ?_, Fin.ne_of_val_ne (by dsimp; omega), by decide⟩
        rcases hc0j with ⟨h', _⟩ | ⟨h', _⟩ <;> rw [h'] <;> decide)
    (fun i ↦ by
      by_cases h0 : i.1 = 0
      · obtain ⟨hA, hB, _⟩ := h0_val i h0
        rw [hA, hB, show mate i = j by rw [show i = i0 from Fin.ext h0]; exact hj_eq, hcC_j j rfl]
        rcases hc0j with ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [h'] <;> decide
      · by_cases hj : i.1 = j.1
        · obtain ⟨hA, hB, _⟩ := hj_val i hj
          rw [hA, hB, show mate i = i0 by rw [show i = j from Fin.ext hj]; exact hmj,
            hcC_0 i0 rfl]
          rcases hdLR with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hc0j with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
            rw [h1, h2, h3] <;> decide
        · have hm0 : (mate i).1 ≠ 0 := fun h ↦ hj (by
            have h1 : mate i = i0 := Fin.ext h
            have h2 : i = j := by simpa [hmate_invol, hj_eq, i0] using congrArg mate h1
            exact congrArg Fin.val h2)
          have hmj' : (mate i).1 ≠ j.1 := fun h ↦ h0 (by
            have h1 : mate i = j := Fin.ext h
            have h2 : i = i0 := by simpa [hmate_invol, hmj] using congrArg mate h1
            exact congrArg Fin.val h2)
          have hc := hcC_mid (mate i) hm0 hmj'
          by_cases hlt : i.1 < j.1
          · exact ⟨ne_of_lt3 (by rw [(hP_val i (by omega) hlt).1]; omega) hc,
              ne_of_lt3 (by rw [(hP_val i (by omega) hlt).2]; omega) hc⟩
          · exact ⟨ne_of_lt3 (by rw [(hQ_val i (by omega)).1]; omega) hc,
              ne_of_lt3 (by rw [(hQ_val i (by omega)).2]; omega) hc⟩)

/-- Nonconsecutive matching case (`4 ≤ r`, `2 * r ≢ 0 (mod 3)`): if `M` has an edge joining two
nonconsecutive vertices of `C`, then `dynamicChromaticNumber (hamBaseGraph r mate ...) 3 ≤ 5`. -/
theorem dynamicChromaticNumber_hamBaseGraph_le_five_of_nonconsec {r : ℕ}
    {mate : Fin r → Fin r} {hmate_invol : ∀ i, mate (mate i) = i}
    {hmate_ne : ∀ i, mate i ≠ i} (hr : 4 ≤ r) (hmod : (2 * r) % 3 ≠ 0)
    (hnonconsec : ∃ i k : Fin r, mate i = k ∧ k.1 ≠ (i.1 + 1) % r ∧ i.1 ≠ (k.1 + 1) % r) :
    dynamicChromaticNumber (hamBaseGraph r mate hmate_invol hmate_ne) 3 ≤ 5 := by
  have heven : 2 ∣ r := two_dvd_of_mate hmate_invol hmate_ne; have : NeZero r := ⟨by omega⟩
  obtain ⟨i₁, k₁, hmk₁, hnc₁, hnc₂⟩ := hnonconsec
  have hd_ge : 2 ≤ cycDist i₁ (mate i₁) := by
    rw [hmk₁, cycDist_val]
    have hsub : ∀ a b : Fin r, a ≠ b → b.1 ≠ (a.1 + 1) % r → 2 ≤ (b.1 + r - a.1) % r := by
      intro a b hab hs
      have h1 : (b - a).1 = (b.1 + r - a.1) % r := by
        rw [Fin.val_sub]; congr 1; have := a.isLt; omega
      rw [← h1]; by_contra hlt
      have h01 : (b - a).1 = 0 ∨ (b - a).1 = 1 := by omega
      rcases h01 with h | h
      · exact hab (sub_eq_zero.mp (Fin.ext h)).symm
      · exact hs ((val_add_one_iff (by omega)).mpr (eq_add_of_sub_eq' (Fin.ext (by
          rw [h, Fin.val_one', Nat.mod_eq_of_lt (by omega)]))))
    have hne : i₁ ≠ k₁ := fun h ↦ hmate_ne i₁ (hmk₁.trans h.symm)
    exact le_min (hsub i₁ k₁ hne hnc₁) (hsub k₁ i₁ hne.symm hnc₂)
  obtain ⟨i₀, _, hi₀_max⟩ :=
    Finset.exists_max_image Finset.univ
      (fun i : Fin r ↦ cycDist i (mate i)) ⟨0, Finset.mem_univ _⟩
  rw [dynamicChromaticNumber_congr (hamBaseGraphRotIso mate hmate_invol hmate_ne (-i₀)) 3]
  let mate₁ : Fin r → Fin r := fun i ↦ mate (i - (-i₀)) + (-i₀)
  have hdist₁ : ∀ i, cycDist i (mate₁ i) = cycDist (i + i₀) (mate (i + i₀)) := fun i ↦ by
    simp only [cycDist, mate₁, sub_neg_eq_add,
      show i - (mate (i + i₀) + -i₀) = (i + i₀) - mate (i + i₀) by abel,
      show mate (i + i₀) + -i₀ - i = mate (i + i₀) - (i + i₀) by abel]
  have hmax₁ : ∀ i, cycDist i (mate₁ i) ≤ cycDist 0 (mate₁ 0) := fun i ↦ by
    rw [hdist₁, hdist₁, zero_add]; exact hi₀_max (i + i₀) (Finset.mem_univ _)
  have hge₁ : 2 ≤ cycDist 0 (mate₁ 0) := by
    rw [hdist₁, zero_add]; exact le_trans hd_ge (hi₀_max i₁ (Finset.mem_univ _))
  let j₁ := mate₁ 0
  have hj₁_b : 2 ≤ j₁.1 ∧ j₁.1 ≤ r - 2 := by
    have h := hge₁; rw [cycDist_val] at h; have hlt := j₁.isLt; have h0 : (0 : Fin r).1 = 0 := rfl
    rw [h0, show j₁.1 + r - 0 = j₁.1 + r by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt,
      zero_add, Nat.mod_eq_of_lt (by omega)] at h; omega
  by_cases hP₁ : (2 * (j₁.1 - 1)) % 3 ≠ 1
  · exact nonconsec_normalized hr heven hmod j₁ rfl hj₁_b.1 hj₁_b.2 hP₁ hmax₁
  · let e₂ := hamBaseGraphRotIso mate₁ (fun i ↦ by simp [mate₁, hmate_invol])
      (fun i h ↦ hmate_ne (i - -i₀) (eq_sub_of_add_eq h)) (-j₁)
    rw [dynamicChromaticNumber_congr e₂ 3]
    let mate₂ : Fin r → Fin r := fun i ↦ mate₁ (i - (-j₁)) + (-j₁)
    have hdist₂ : ∀ i, cycDist i (mate₂ i) = cycDist (i + j₁) (mate₁ (i + j₁)) := fun i ↦ by
      simp only [cycDist, mate₂, sub_neg_eq_add,
        show i - (mate₁ (i + j₁) + -j₁) = (i + j₁) - mate₁ (i + j₁) by abel,
        show mate₁ (i + j₁) + -j₁ - i = mate₁ (i + j₁) - (i + j₁) by abel]
    have hinv : mate₁ j₁ = 0 := by simp [mate₁, j₁, hmate_invol]
    have hm20 : mate₂ 0 = -j₁ := by simp [mate₂, hinv]
    have hmax₂ : ∀ i, cycDist i (mate₂ i) ≤ cycDist ⟨0, by omega⟩ (-j₁) := fun i ↦ by
      change cycDist i (mate₂ i) ≤ cycDist 0 (-j₁)
      have hc : cycDist j₁ 0 = cycDist 0 j₁ := min_comm _ _
      rw [← hm20, hdist₂, hdist₂, zero_add, hinv, hc]; exact hmax₁ (i + j₁)
    have hj₂_val : (-j₁).1 = r - j₁.1 := by
      rw [Fin.val_neg]; simp [show j₁ ≠ 0 from Fin.ne_of_val_ne (by dsimp; omega)]
    exact nonconsec_normalized hr heven hmod (-j₁) hm20 (by omega) (by omega) (by omega) hmax₂

private lemma consec_xor_of_mate_zero {r : ℕ} {mate : Fin r → Fin r}
    (hmate_invol : ∀ i, mate (mate i) = i) (hr : 2 ≤ r) (heven : 2 ∣ r)
    (hall : ∀ i : Fin r, (mate i).1 = (i.1 + 1) % r ∨ i.1 = ((mate i).1 + 1) % r)
    (hm0 : (mate ⟨0, by omega⟩).1 = 1) : ∀ i : Fin r, (mate i).1 = i.1 ^^^ 1 := by
  have hr2 : r % 2 = 0 := Nat.mod_eq_zero_of_dvd heven
  have hpair : ∀ m, (hm : 2 * m + 1 < r) →
      (mate ⟨2 * m, by omega⟩).1 = 2 * m + 1 ∧ (mate ⟨2 * m + 1, hm⟩).1 = 2 * m := by
    intro m; induction m with
    | zero =>
      intro hm; refine ⟨hm0, ?_⟩
      have h : mate ⟨1, hm⟩ = ⟨0, by omega⟩ := by
        have h0 := hmate_invol ⟨0, by omega⟩
        rw [show mate ⟨0, by omega⟩ = ⟨1, hm⟩ from Fin.ext hm0] at h0
        exact h0
      exact congrArg Fin.val h
    | succ m ih =>
      intro hm; have ⟨_, hprev⟩ := ih (by omega)
      have hstep : (mate ⟨2 * m + 2, by omega⟩).1 = 2 * m + 3 := by
        rcases hall ⟨2 * m + 2, by omega⟩ with h | h
        · dsimp at h; rwa [Nat.mod_eq_of_lt (by omega)] at h
        · exfalso; dsimp at h; have hlt := (mate ⟨2 * m + 2, by omega⟩).isLt
          have hmv : (mate ⟨2 * m + 2, by omega⟩).1 = 2 * m + 1 := by
            by_cases h1 : (mate ⟨2 * m + 2, by omega⟩).1 + 1 = r
            · rw [h1, Nat.mod_self] at h; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
          have hinv : (mate ⟨2 * m + 1, by omega⟩).1 = 2 * m + 2 := by
            have heq : mate ⟨2 * m + 2, by omega⟩ = ⟨2 * m + 1, by omega⟩ := Fin.ext hmv
            have h0 := hmate_invol ⟨2 * m + 2, by omega⟩
            rw [heq] at h0
            exact congrArg Fin.val h0
          omega
      refine ⟨hstep, ?_⟩
      have h : mate ⟨2 * m + 3, hm⟩ = ⟨2 * m + 2, by omega⟩ := by
        have h0 := hmate_invol ⟨2 * m + 2, by omega⟩
        rw [show mate ⟨2 * m + 2, by omega⟩ = ⟨2 * m + 3, hm⟩ from Fin.ext hstep] at h0
        exact h0
      exact congrArg Fin.val h
  intro i; rw [xor_one_eq]; have hi := i.isLt; have ⟨h1, h2⟩ := hpair (i.1 / 2) (by omega)
  split_ifs with he
  · rw [show i = ⟨2 * (i.1 / 2), by omega⟩ from Fin.ext (by dsimp; omega), h1]
  · conv_lhs => rw [show i = ⟨2 * (i.1 / 2) + 1, by omega⟩ from Fin.ext (by dsimp; omega), h2]
    omega

/-- Master base-coloring theorem: every `hamBaseGraph r mate` (`2 ≤ r`, `2 ∣ r`) not isomorphic
to `triangularPrism` or `graphX12` satisfies `dynamicChromaticNumber ... 3 ≤ 5`. -/
theorem dynamicChromaticNumber_hamBaseGraph_le_five {r : ℕ} {mate : Fin r → Fin r}
    {hmate_invol : ∀ i, mate (mate i) = i} {hmate_ne : ∀ i, mate i ≠ i}
    (hr : 2 ≤ r) (heven : 2 ∣ r)
    (hnotPrism : ¬ Nonempty (hamBaseGraph r mate hmate_invol hmate_ne ≃g triangularPrism))
    (hnotX12 : ¬ Nonempty (hamBaseGraph r mate hmate_invol hmate_ne ≃g graphX12)) :
    dynamicChromaticNumber (hamBaseGraph r mate hmate_invol hmate_ne) 3 ≤ 5 := by
  by_cases hdvd : 3 ∣ r
  · exact dynamicChromaticNumber_hamBaseGraph_le_five_of_dvd_three hr hdvd
  have hmod : (2 * r) % 3 ≠ 0 := by omega
  have hr2 : r % 2 = 0 := Nat.mod_eq_zero_of_dvd heven
  by_cases hnc : ∃ i k : Fin r, mate i = k ∧ k.1 ≠ (i.1 + 1) % r ∧ i.1 ≠ (k.1 + 1) % r
  · have hr4 : 4 ≤ r := by
      by_contra hlt; have hr_eq : r = 2 := by omega
      subst hr_eq; exact hnotPrism hamBaseGraph_iso_triangularPrism
    exact dynamicChromaticNumber_hamBaseGraph_le_five_of_nonconsec hr4 hmod hnc
  have hall : ∀ i : Fin r, (mate i).1 = (i.1 + 1) % r ∨ i.1 = ((mate i).1 + 1) % r := fun i ↦ by
    by_contra h; push Not at h; exact hnc ⟨i, mate i, rfl, h.1, h.2⟩
  have hfinish : ∀ {m : Fin r → Fin r} {h1 : ∀ i, m (m i) = i} {h2 : ∀ i, m i ≠ i},
      (∀ i : Fin r, (m i).1 = i.1 ^^^ 1) →
      ¬ Nonempty (hamBaseGraph r m h1 h2 ≃g triangularPrism) →
      ¬ Nonempty (hamBaseGraph r m h1 h2 ≃g graphX12) →
      dynamicChromaticNumber (hamBaseGraph r m h1 h2) 3 ≤ 5 := by
    intro m h1 h2 hxor hnp hnx
    by_cases hm1 : (2 * r) % 3 = 1
    · by_cases hr2' : r = 2
      · subst hr2'; exact absurd hamBaseGraph_iso_triangularPrism hnp
      · exact dynamicChromaticNumber_hamBaseGraph_le_five_of_consec_mod_one
          (by omega) heven hm1 hxor
    · by_cases hr4' : r = 4
      · subst hr4'
        refine absurd (hamBaseGraph_iso_graphX12 (mate := m) (hmate_invol := h1) (hmate_ne := h2)
          fun i ↦ ?_) hnx
        fin_cases i <;> [left; right; left; right] <;> exact Fin.ext (hxor _)
      · exact dynamicChromaticNumber_hamBaseGraph_le_five_of_consec_mod_two
          (by omega) heven (by omega) hxor
  rcases hall ⟨0, by omega⟩ with hm0 | hm0
  · rw [zero_add, Nat.mod_eq_of_lt (by omega)] at hm0
    exact hfinish (consec_xor_of_mate_zero hmate_invol hr heven hall hm0) hnotPrism hnotX12
  · have : NeZero r := ⟨by omega⟩
    let e := hamBaseGraphRotIso mate hmate_invol hmate_ne (1 : Fin r)
    rw [dynamicChromaticNumber_congr e 3]
    let mate' : Fin r → Fin r := fun i ↦ mate (i - 1) + 1
    have hall' : ∀ i : Fin r,
        (mate' i).1 = (i.1 + 1) % r ∨ i.1 = ((mate' i).1 + 1) % r := fun i ↦ by
      rcases hall (i - 1) with h | h <;> simp only [val_add_one_iff hr] at h ⊢
      · left; simp [mate', h]
      · right; simp [mate', ← h]
    have hm0' : (mate' ⟨0, by omega⟩).1 = 1 := by
      have hm0e : mate (0 : Fin r) + 1 = 0 := ((val_add_one_iff hr).mp hm0).symm
      have hsub : (0 : Fin r) - 1 = mate 0 := (eq_sub_of_add_eq hm0e).symm
      have hmeq : mate' 0 = 1 := by simp [mate', hsub, hmate_invol]
      change (mate' 0).1 = 1; rw [hmeq, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    exact hfinish (consec_xor_of_mate_zero (fun i ↦ by simp [hmate_invol]) hr heven hall' hm0')
      (fun ⟨f⟩ ↦ hnotPrism ⟨e.trans f⟩) (fun ⟨f⟩ ↦ hnotX12 ⟨e.trans f⟩)

end BaseColorings

end Papers.arxiv_2610_09565
