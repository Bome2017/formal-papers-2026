module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Iľkovič, "$L_2$ Turán Problems for
   Small Tournaments and Stability", arXiv:2609.05042, https://arxiv.org/abs/2609.05042.
   Original paper copyright (c) 2026 Daniel Iľkovič, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.Copy

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Palettes, Auxiliary Digraphs, Edit Distance, and the Ordered Digon-Chain

This module formalizes the foundational extremal constructions, edit-distance metrics, and palette
machinery under standard Lean axioms for `arXiv:2609.05042`:

1. **Ordered digon-chain $\vec{F}_{n,2}$** (`orderedDigonChain`):
   partitioning `Fin n` into $\lfloor n / 2 \rfloor$ bidirected pairs (digons) and a final block of
   size $n \bmod 2$ with all inter-block arcs directed forward, together with looplessness,
   $\vec{C}_3$-freeness, exact vertex out-degrees `n - 1 - 2 * (u.val / 2)`, exact arc count
   `n ^ 2 / 2`, and exact $L_2$ out-degree sum `(n ^ 3 - n) / 3`.
2. **Labeled and isomorphism digraph edit distance** (`comapEquiv`, `labeledEditDist`,
   `editDistIso`):
   metric properties (reflexivity, symmetry, triangle inequality, converse invariance, isomorphism
   invariance, zero characterization), equivalence with the minimum number of arc additions and
   deletions producing an isomorphic digraph, and comparison between `(orderedDigonChain m).reverse`
   and `orderedDigonChain m` (`= 0` for even `m`, `≤ m - 1 ≤ m` for all `m`, and `= 2` at `m = 3`).
3. **Palettes, homomorphisms, avoidance, and auxiliary digraphs** (`Palette`, `Palette.Hom`,
   `Palette.Avoids`, `Palette.tripleCount`, `Palette.density`, `leftPalette`, `rightPalette`,
   `leftTrianglePalette`, `rightTrianglePalette`, `Palette.leftAuxDigraph`,
   `Palette.rightAuxDigraph`):
   adjunctions characterizing homomorphisms out of `leftPalette D` and `rightPalette D` via digraph
   homomorphisms into `G_L(P)` and `G_R(P)`, characterization of `leftTrianglePalette`- and
   `rightTrianglePalette`-avoidance as loopless $\vec{C}_3$-freeness of `G_L(P)` and `G_R(P)`, the
   auxiliary-digraph degree-product bound $|A| \le \sum_{y \in C} d^-_{G_L}(y) d^+_{G_R}(y)$, and
   the extremal witness `digonChainPalette` achieving density $\frac{1}{3} - \frac{1}{3m^2}$.

## Main declarations

* `Papers.arxiv_2609_05042.orderedDigonChain`, `isLoopless_orderedDigonChain`,
  `isFree_directedCycle_three_orderedDigonChain`, `outDegree_orderedDigonChain`,
  `arcCount_orderedDigonChain`, `sum_sq_outDegree_orderedDigonChain`
* `Papers.arxiv_2609_05042.comapEquiv`, `labeledEditDist`, `editDistIso`,
  `exists_equiv_labeledEditDist_eq_editDistIso`, `editDistIso_eq_zero_iff_nonempty_iso`,
  `editDistIso_symm`, `editDistIso_triangle`, `editDistIso_reverse`,
  `editDistIso_eq_sInf_arc_edits`, `editDistIso_reverse_orderedDigonChain_le`,
  `editDistIso_reverse_orderedDigonChain_three`
* `Papers.arxiv_2609_05042.Palette`, `Palette.Hom`, `Palette.Avoids`, `Palette.tripleCount`,
  `Palette.density`, `Palette.leftAuxDigraph`, `Palette.rightAuxDigraph`, `leftPalette`,
  `rightPalette`, `leftTrianglePalette`, `rightTrianglePalette`
* `Papers.arxiv_2609_05042.nonempty_hom_leftPalette_iff`, `nonempty_hom_rightPalette_iff`,
  `avoids_leftTrianglePalette_iff`, `avoids_rightTrianglePalette_iff`,
  `Palette.tripleCount_le_sum_inDegree_mul_outDegree`,
  `Palette.density_le_sum_inDegree_mul_outDegree`, `digonChainPalette`

## Source correspondence

`main__5_.tex`:
* Section 2, lines 142–149: `Palette`, `Palette.Hom`, `Palette.Avoids`, `Palette.tripleCount`,
  `Palette.density`.
* Section 2, lines 150–154: `leftPalette`, `rightPalette`, `leftTrianglePalette`,
  `rightTrianglePalette`, `nonempty_hom_leftPalette_iff`, `nonempty_hom_rightPalette_iff`,
  `avoids_leftTrianglePalette_iff`, `avoids_rightTrianglePalette_iff`.
* Section 2, lines 155–164: `Palette.leftAuxDigraph`, `Palette.rightAuxDigraph`,
  `Palette.tripleCount_le_sum_inDegree_mul_outDegree`,
  `Palette.density_le_sum_inDegree_mul_outDegree`.
* Section 2, lines 166–170 (and Section 3.2 / Section 6, lines 216–227, 598–614):
  `orderedDigonChain`, `outDegree_orderedDigonChain`, `arcCount_orderedDigonChain`,
  `sum_sq_outDegree_orderedDigonChain`, `labeledEditDist`, `editDistIso`,
  `editDistIso_eq_sInf_arc_edits`, `editDistIso_reverse_orderedDigonChain_le`, `digonChainPalette`.

## Formalization Notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2609_05042

/-! ### Ordered digon-chain $\vec{F}_{n,2}$ -/

section OrderedDigonChain

private lemma card_filter_le_val {n k : ℕ} (hkn : k ≤ n) :
    #(univ.filter fun v : Fin n ↦ k ≤ v.val) = n - k := by
  have hbij : #(univ.filter fun v : Fin n ↦ k ≤ v.val) = #(univ : Finset (Fin (n - k))) :=
    Finset.card_bij
      (fun v hv ↦ ⟨v.val - k, by have := v.isLt; have := (mem_filter.mp hv).2; omega⟩)
      (fun _ _ ↦ mem_univ _)
      (fun v₁ hv₁ v₂ hv₂ h ↦ by
        have h₁ : k ≤ v₁.val := (mem_filter.mp hv₁).2
        have h₂ : k ≤ v₂.val := (mem_filter.mp hv₂).2
        have hv : v₁.val - k = v₂.val - k := Fin.mk.inj h
        exact Fin.ext (by omega))
      (fun i _ ↦ ⟨⟨i.val + k, by have := i.isLt; omega⟩,
        mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
  rw [hbij, card_univ, Fintype.card_fin]

private lemma card_filter_val_lt' {n k : ℕ} (hkn : k ≤ n) :
    #(univ.filter fun v : Fin n ↦ v.val < k) = k := by
  have hbij : #(univ.filter fun v : Fin n ↦ v.val < k) = #(univ : Finset (Fin k)) :=
    Finset.card_bij
      (fun v hv ↦ ⟨v.val, (mem_filter.mp hv).2⟩)
      (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i _ ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt hkn⟩,
        mem_filter.mpr ⟨mem_univ _, i.isLt⟩, rfl⟩)
  rw [hbij, card_univ, Fintype.card_fin]

/-- The ordered digon-chain $\vec{F}_{n,2}$ on `Fin n`, partitioning vertices by `u.val / 2` into
complete bidirected pairs of size `2` (plus a trailing singleton when `n` is odd) with all
inter-block arcs oriented from smaller to larger block index. -/
def orderedDigonChain (n : ℕ) : Digraph (Fin n) where
  Adj u v := u ≠ v ∧ u.val / 2 ≤ v.val / 2

/-- Definitional unfolding of `orderedDigonChain`. -/
lemma orderedDigonChain_def (n : ℕ) :
    orderedDigonChain n = ⟨fun u v ↦ u ≠ v ∧ u.val / 2 ≤ v.val / 2⟩ := by rfl

/-- Adjacency characterization in `orderedDigonChain n`. -/
@[simp, grind =] theorem orderedDigonChain_adj {n : ℕ} (u v : Fin n) :
    (orderedDigonChain n).Adj u v ↔ u ≠ v ∧ u.val / 2 ≤ v.val / 2 := .rfl

/-- Decidable adjacency instance for `orderedDigonChain n`. -/
instance instDecidableRelOrderedDigonChainAdj (n : ℕ) :
    DecidableRel (orderedDigonChain n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ u.val / 2 ≤ v.val / 2))

/-- The ordered digon-chain `orderedDigonChain n` is loopless for every `n`. -/
theorem isLoopless_orderedDigonChain (n : ℕ) : (orderedDigonChain n).IsLoopless :=
  Digraph.isLoopless_iff.mpr fun _ h ↦ h.1 rfl

/-- Explicit self-converse isomorphism `(Digraph.directedCycle 3).reverse ≃ Digraph.directedCycle 3`
swapping vertices `1` and `2`. -/
def isoDirectedCycleThreeReverse :
    (Digraph.directedCycle 3).reverse.Iso (Digraph.directedCycle 3) where
  toEquiv := Equiv.swap (1 : Fin 3) 2
  map_rel_iff' := by
    intro u v
    rw [Digraph.directedCycle_adj, Digraph.reverse_adj, Digraph.directedCycle_adj]
    fin_cases u <;> fin_cases v <;> decide

/-- A digraph `D` avoids copies of `Digraph.directedCycle 3` if and only if its converse `D.reverse`
does. -/
@[simp] theorem isFree_directedCycle_three_reverse_iff {V : Type*} {D : Digraph V} :
    (Digraph.directedCycle 3).IsFree D.reverse ↔ (Digraph.directedCycle 3).IsFree D := by
  rw [Digraph.isFree_iff, Digraph.isFree_iff,
    ← isoDirectedCycleThreeReverse.containsCopy_iff_left, Digraph.containsCopy_reverse_iff]

/-- The ordered digon-chain `orderedDigonChain n` is $\vec{C}_3$-free for every `n`. -/
theorem isFree_directedCycle_three_orderedDigonChain (n : ℕ) :
    (Digraph.directedCycle 3).IsFree (orderedDigonChain n) := by
  rw [Digraph.isFree_iff, Digraph.containsCopy_iff]
  rintro ⟨f⟩
  have h01 : (orderedDigonChain n).Adj (f 0) (f 1) :=
    f.map_adj ((Digraph.directedCycle_adj 0 1).mpr (by decide))
  have h12 : (orderedDigonChain n).Adj (f 1) (f 2) :=
    f.map_adj ((Digraph.directedCycle_adj 1 2).mpr (by decide))
  have h20 : (orderedDigonChain n).Adj (f 2) (f 0) :=
    f.map_adj ((Digraph.directedCycle_adj 2 0).mpr (by decide))
  rw [orderedDigonChain_adj] at h01 h12 h20
  have hne01 : (f 0).val ≠ (f 1).val := fun h ↦ h01.1 (Fin.ext h)
  have hne12 : (f 1).val ≠ (f 2).val := fun h ↦ h12.1 (Fin.ext h)
  have hne20 : (f 2).val ≠ (f 0).val := fun h ↦ h20.1 (Fin.ext h)
  omega

/-- The converse `(orderedDigonChain n).reverse` is $\vec{C}_3$-free for every `n`. -/
theorem isFree_directedCycle_three_reverse_orderedDigonChain (n : ℕ) :
    (Digraph.directedCycle 3).IsFree (orderedDigonChain n).reverse :=
  isFree_directedCycle_three_reverse_iff.mpr (isFree_directedCycle_three_orderedDigonChain n)

/-- Every vertex `u` in `orderedDigonChain n` has out-degree `n - 1 - 2 * (u.val / 2)`. -/
theorem outDegree_orderedDigonChain (n : ℕ) (u : Fin n) :
    (orderedDigonChain n).outDegree u = n - 1 - 2 * (u.val / 2) := by
  rw [Digraph.outDegree_eq_card_filter]
  have hfilt : (univ.filter fun v : Fin n ↦ (orderedDigonChain n).Adj u v) =
      (univ.filter fun v : Fin n ↦ 2 * (u.val / 2) ≤ v.val).erase u := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_erase, orderedDigonChain_adj, ne_comm]
    exact and_congr_right fun _ ↦ by omega
  have hu_mem : u ∈ univ.filter (fun v : Fin n ↦ 2 * (u.val / 2) ≤ v.val) :=
    mem_filter.mpr ⟨mem_univ u, by omega⟩
  have hle : 2 * (u.val / 2) ≤ n := by have := u.isLt; omega
  rw [hfilt, card_erase_of_mem hu_mem, card_filter_le_val hle]
  omega

/-- Every vertex `v` in `orderedDigonChain n` has in-degree `min n (2 * (v.val / 2) + 2) - 1`. -/
theorem inDegree_orderedDigonChain (n : ℕ) (v : Fin n) :
    (orderedDigonChain n).inDegree v = min n (2 * (v.val / 2) + 2) - 1 := by
  rw [Digraph.inDegree_eq_card_filter]
  let k : ℕ := min n (2 * (v.val / 2) + 2)
  have hfilt : (univ.filter fun u : Fin n ↦ (orderedDigonChain n).Adj u v) =
      (univ.filter fun u : Fin n ↦ u.val < k).erase v := by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_erase, orderedDigonChain_adj, k]
    have hu := u.isLt
    exact ⟨fun ⟨hne, hdiv⟩ ↦ ⟨hne, by omega⟩, fun ⟨hne, hlt⟩ ↦ ⟨hne, by omega⟩⟩
  have hv_mem : v ∈ univ.filter (fun u : Fin n ↦ u.val < k) :=
    mem_filter.mpr ⟨mem_univ v, by have := v.isLt; omega⟩
  rw [hfilt, card_erase_of_mem hv_mem, card_filter_val_lt' (Nat.min_le_left _ _)]

/-- Total arc count of `orderedDigonChain n`: `e(\vec{F}_{n,2}) = n ^ 2 / 2`. -/
theorem arcCount_orderedDigonChain (n : ℕ) :
    (orderedDigonChain n).arcCount = n ^ 2 / 2 := by
  induction n using Nat.twoStepInduction with
  | zero => rw [← Digraph.sum_outDegree_eq_arcCount]; simp
  | one =>
    rw [← Digraph.sum_outDegree_eq_arcCount, Fin.sum_univ_one, outDegree_orderedDigonChain]
    decide
  | more m ih0 _ =>
    rw [← Digraph.sum_outDegree_eq_arcCount] at ih0 ⊢
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0 : (orderedDigonChain (m + 2)).outDegree 0 = m + 1 := by
      rw [outDegree_orderedDigonChain]; simp
    have h1 : (orderedDigonChain (m + 2)).outDegree (Fin.succ 0) = m + 1 := by
      rw [outDegree_orderedDigonChain]; simp
    have htail : ∀ u : Fin m,
        (orderedDigonChain (m + 2)).outDegree u.succ.succ = (orderedDigonChain m).outDegree u := by
      intro u
      rw [outDegree_orderedDigonChain, outDegree_orderedDigonChain]
      simp only [Fin.val_succ]
      omega
    simp_rw [h0, h1, htail, ih0]
    have hsq : (m + 2) ^ 2 = m ^ 2 + 2 * (2 * m + 2) := by ring
    omega

/-- Exact squared out-degree sum of `orderedDigonChain n`:
`3 * ∑ u, d^+(u) ^ 2 = n ^ 3 - n`. -/
theorem sum_sq_outDegree_orderedDigonChain (n : ℕ) :
    3 * (∑ u : Fin n, (orderedDigonChain n).outDegree u ^ 2) = n ^ 3 - n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [Fin.sum_univ_one, outDegree_orderedDigonChain]; decide
  | more m ih0 _ =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0 : (orderedDigonChain (m + 2)).outDegree 0 = m + 1 := by
      rw [outDegree_orderedDigonChain]; simp
    have h1 : (orderedDigonChain (m + 2)).outDegree (Fin.succ 0) = m + 1 := by
      rw [outDegree_orderedDigonChain]; simp
    have htail : ∀ u : Fin m,
        (orderedDigonChain (m + 2)).outDegree u.succ.succ = (orderedDigonChain m).outDegree u := by
      intro u
      rw [outDegree_orderedDigonChain, outDegree_orderedDigonChain]
      simp only [Fin.val_succ]
      omega
    simp_rw [h0, h1, htail]
    have hm_le : m ≤ m ^ 3 := Nat.le_self_pow (by decide) m
    have hcub : (m + 2) ^ 3 = m ^ 3 + 6 * (m + 1) ^ 2 + 2 := by ring
    have hmul : 3 * ((m + 1) ^ 2 + ((m + 1) ^ 2 + ∑ x : Fin m,
        (orderedDigonChain m).outDegree x ^ 2)) =
        6 * (m + 1) ^ 2 + 3 * ∑ x : Fin m, (orderedDigonChain m).outDegree x ^ 2 := by ring
    rw [hmul, ih0]
    omega

/-- Real-valued exact squared out-degree sum of `orderedDigonChain n`:
`∑ u, (d^+(u) : ℝ) ^ 2 = (n ^ 3 - n) / 3`. -/
theorem sum_sq_outDegree_orderedDigonChain_real (n : ℕ) :
    (∑ u : Fin n, ((orderedDigonChain n).outDegree u : ℝ) ^ 2) = ((n : ℝ) ^ 3 - (n : ℝ)) / 3 := by
  have hm_le : n ≤ n ^ 3 := Nat.le_self_pow (by decide) n
  have hnat : (3 * ∑ u : Fin n, (orderedDigonChain n).outDegree u ^ 2 : ℝ) =
      ((n ^ 3 - n : ℕ) : ℝ) := by exact_mod_cast sum_sq_outDegree_orderedDigonChain n
  rw [Nat.cast_sub hm_le] at hnat
  push_cast at hnat
  linarith

end OrderedDigonChain

/-! ### Digraph edit distance (labeled and up to isomorphism) -/

section EditDistance

/-- Pull back a digraph `H` on `W` along a bijection `e : V ≃ W`, so `u` is adjacent to `v` if and
only if `e u` is adjacent to `e v` in `H`. -/
def comapEquiv {V W : Type*} (e : V ≃ W) (H : Digraph W) : Digraph V where
  Adj u v := H.Adj (e u) (e v)

/-- Definitional unfolding of `comapEquiv`. -/
lemma comapEquiv_def {V W : Type*} (e : V ≃ W) (H : Digraph W) :
    comapEquiv e H = ⟨fun u v ↦ H.Adj (e u) (e v)⟩ := by rfl

/-- Adjacency characterization for `comapEquiv`. -/
@[simp, grind =] theorem comapEquiv_adj {V W : Type*} (e : V ≃ W) (H : Digraph W) (u v : V) :
    (comapEquiv e H).Adj u v ↔ H.Adj (e u) (e v) := .rfl

/-- Decidable adjacency instance for `comapEquiv`. -/
instance instDecidableRelComapEquivAdj {V W : Type*} (e : V ≃ W) (H : Digraph W)
    [DecidableRel H.Adj] : DecidableRel (comapEquiv e H).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (H.Adj (e u) (e v)))

/-- Pulling back along the identity equivalence leaves a digraph unchanged. -/
@[simp] theorem comapEquiv_refl {V : Type*} (H : Digraph V) :
    comapEquiv (Equiv.refl V) H = H := by rfl

/-- Pulling back along a composite bijection agrees with successive pullbacks. -/
theorem comapEquiv_trans {U V W : Type*} (e₁ : U ≃ V) (e₂ : V ≃ W) (H : Digraph W) :
    comapEquiv (e₁.trans e₂) H = comapEquiv e₁ (comapEquiv e₂ H) := by rfl

/-- Pulling back along `e` and then `e.symm` recovers the original digraph. -/
@[simp] theorem comapEquiv_symm_apply {V W : Type*} (e : V ≃ W) (H : Digraph W) :
    comapEquiv e.symm (comapEquiv e H) = H := by
  ext u v; simp

/-- Pulling back along `e.symm` and then `e` recovers the original digraph. -/
@[simp] theorem apply_comapEquiv_symm {V W : Type*} (e : V ≃ W) (D : Digraph V) :
    comapEquiv e (comapEquiv e.symm D) = D := by
  ext u v; simp

/-- `comapEquiv e H` agrees with pushing `H` forward along `e.symm` via `Digraph.mapEquiv`. -/
theorem comapEquiv_eq_mapEquiv_symm {V W : Type*} (e : V ≃ W) (H : Digraph W) :
    comapEquiv e H = H.mapEquiv e.symm := by
  ext u v; simp

/-- Pulling back commutes with reversing all arcs. -/
theorem comapEquiv_reverse {V W : Type*} (e : V ≃ W) (H : Digraph W) :
    (comapEquiv e H).reverse = comapEquiv e H.reverse := by rfl

/-- The canonical digraph isomorphism `(comapEquiv e H).Iso H` induced by `e : V ≃ W`. -/
def isoComapEquiv {V W : Type*} (e : V ≃ W) (H : Digraph W) : (comapEquiv e H).Iso H where
  toEquiv := e
  map_rel_iff' := by intro _ _; rfl

/-- Evaluation of `isoComapEquiv` on a vertex `u`. -/
@[simp] theorem isoComapEquiv_apply {V W : Type*} (e : V ≃ W) (H : Digraph W) (u : V) :
    isoComapEquiv e H u = e u := by rfl

/-- Pulling back along a bijection preserves and reflects looplessness. -/
@[simp] theorem isLoopless_comapEquiv_iff {V W : Type*} (e : V ≃ W) (H : Digraph W) :
    (comapEquiv e H).IsLoopless ↔ H.IsLoopless :=
  (isoComapEquiv e H).isLoopless_iff

/-- The labeled arc edit distance between two digraphs `D₁` and `D₂` on the same finite vertex type
`V`, counting ordered vertex pairs `(u, v)` where `D₁` and `D₂` disagree on adjacency. -/
noncomputable def labeledEditDist {V : Type*} [Fintype V] (D₁ D₂ : Digraph V) : ℕ := by
  classical exact #{p : V × V | ¬ (D₁.Adj p.1 p.2 ↔ D₂.Adj p.1 p.2)}

/-- `Set.ncard` characterization of `labeledEditDist`. -/
lemma labeledEditDist_def {V : Type*} [Fintype V] (D₁ D₂ : Digraph V) :
    labeledEditDist D₁ D₂ = {p : V × V | ¬ (D₁.Adj p.1 p.2 ↔ D₂.Adj p.1 p.2)}.ncard := by
  classical rw [labeledEditDist, ← Set.ncard_coe_finset]; congr 1; ext; simp

/-- On decidable adjacency relations, `labeledEditDist D₁ D₂` is the cardinality of the filter of
disagreeing ordered pairs. -/
theorem labeledEditDist_eq_card_filter {V : Type*} [Fintype V] (D₁ D₂ : Digraph V)
    [DecidableRel D₁.Adj] [DecidableRel D₂.Adj] :
    labeledEditDist D₁ D₂ = #{p : V × V | ¬ (D₁.Adj p.1 p.2 ↔ D₂.Adj p.1 p.2)} := by
  rw [labeledEditDist_def, ← Set.ncard_coe_finset]
  congr 1; ext p; simp

/-- `labeledEditDist D₁ D₂` equals the number of arcs in `D₁ \ D₂` (deletions) plus the number of
arcs in `D₂ \ D₁` (additions). -/
theorem labeledEditDist_eq_arcCount_sdiff_add {V : Type*} [Fintype V] (D₁ D₂ : Digraph V) :
    labeledEditDist D₁ D₂ = (D₁ \ D₂).arcCount + (D₂ \ D₁).arcCount := by
  have hset : {p : V × V | ¬ (D₁.Adj p.1 p.2 ↔ D₂.Adj p.1 p.2)} =
      ((D₁ \ D₂) ⊔ (D₂ \ D₁)).arcSet := by
    ext ⟨u, v⟩
    rw [Set.mem_ofPred_eq, Digraph.mem_arcSet_iff]
    simp only [Digraph.sup_adj, Digraph.sdiff_adj]
    tauto
  have hinf : (D₁ \ D₂) ⊓ (D₂ \ D₁) = ⊥ := by
    ext u v; simp only [Digraph.inf_adj, Digraph.sdiff_adj, Digraph.bot_adj]; tauto
  rw [labeledEditDist_def, hset, ← Digraph.arcCount_def]
  have hmod := Digraph.arcCount_sup_add_arcCount_inf (D₁ \ D₂) (D₂ \ D₁)
  rw [hinf, Digraph.arcCount_bot, add_zero] at hmod
  exact hmod

/-- The labeled arc edit distance from any digraph to itself is `0`. -/
@[simp] theorem labeledEditDist_self {V : Type*} [Fintype V] (D : Digraph V) :
    labeledEditDist D D = 0 := by
  simp [labeledEditDist_def]

/-- Labeled arc edit distance is symmetric. -/
theorem labeledEditDist_comm {V : Type*} [Fintype V] (D₁ D₂ : Digraph V) :
    labeledEditDist D₁ D₂ = labeledEditDist D₂ D₁ := by
  rw [labeledEditDist_eq_arcCount_sdiff_add, labeledEditDist_eq_arcCount_sdiff_add, add_comm]

/-- Triangle inequality for labeled arc edit distance. -/
theorem labeledEditDist_triangle {V : Type*} [Fintype V] (D₁ D₂ D₃ : Digraph V) :
    labeledEditDist D₁ D₃ ≤ labeledEditDist D₁ D₂ + labeledEditDist D₂ D₃ := by
  rw [labeledEditDist_def, labeledEditDist_def, labeledEditDist_def]
  refine (Set.ncard_le_ncard ?_ ((Set.toFinite _).union (Set.toFinite _))).trans
    (Set.ncard_union_le _ _)
  intro p hp
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hp ⊢
  tauto

/-- Reversing both digraphs preserves labeled arc edit distance. -/
@[simp] theorem labeledEditDist_reverse {V : Type*} [Fintype V] (D₁ D₂ : Digraph V) :
    labeledEditDist D₁.reverse D₂.reverse = labeledEditDist D₁ D₂ := by
  rw [labeledEditDist_def, labeledEditDist_def,
    ← Set.ncard_image_of_injective _ Prod.swap_injective]
  congr 1
  ext ⟨u, v⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq, Digraph.reverse_adj, Prod.exists, Prod.swap_prod_mk,
    Prod.mk.injEq]
  exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ha ▸ hb ▸ hab, fun h ↦ ⟨v, u, h, rfl, rfl⟩⟩

/-- Pulling back both digraphs along `e : V ≃ W` preserves labeled arc edit distance. -/
@[simp] theorem labeledEditDist_comapEquiv {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (H₁ H₂ : Digraph W) :
    labeledEditDist (comapEquiv e H₁) (comapEquiv e H₂) = labeledEditDist H₁ H₂ := by
  rw [labeledEditDist_def, labeledEditDist_def,
    ← Set.ncard_image_of_injective _ (e.injective.prodMap e.injective)]
  congr 1
  ext ⟨w₁, w₂⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq, comapEquiv_adj, Prod.exists, Prod.map_apply,
    Prod.mk.injEq]
  exact ⟨fun ⟨u, v, huv, hu, hv⟩ ↦ hu ▸ hv ▸ huv,
    fun h ↦ ⟨e.symm w₁, e.symm w₂, by simpa using h, by simp, by simp⟩⟩

/-- Labeled arc edit distance is zero if and only if the two digraphs are equal. -/
@[simp] theorem labeledEditDist_eq_zero_iff {V : Type*} [Fintype V] {D₁ D₂ : Digraph V} :
    labeledEditDist D₁ D₂ = 0 ↔ D₁ = D₂ := by
  rw [labeledEditDist_def, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ Digraph.ext (funext fun u ↦ funext fun v ↦ propext ?_),
    by rintro rfl ⟨u, v⟩; simp⟩
  exact not_not.mp (h (u, v))

/-- Labeled arc edit distance on `V` never exceeds `|V| ^ 2`. -/
theorem labeledEditDist_le_card_sq {V : Type*} [Fintype V] (D₁ D₂ : Digraph V) :
    labeledEditDist D₁ D₂ ≤ Fintype.card V ^ 2 := by
  rw [labeledEditDist_def]
  calc
    {p : V × V | ¬ (D₁.Adj p.1 p.2 ↔ D₂.Adj p.1 p.2)}.ncard
        ≤ (Set.univ : Set (V × V)).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Fintype.card V ^ 2 := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, sq]

/-- Labeled arc edit distance between two loopless digraphs on `V` is at most `|V| * (|V| - 1)`. -/
theorem labeledEditDist_le_card_mul_pred_of_isLoopless {V : Type*} [Fintype V] {D₁ D₂ : Digraph V}
    (h₁ : D₁.IsLoopless) (h₂ : D₂.IsLoopless) :
    labeledEditDist D₁ D₂ ≤ Fintype.card V * (Fintype.card V - 1) := by
  classical
  rw [labeledEditDist_eq_card_filter]
  have hsub : (univ.filter fun p : V × V ↦ ¬ (D₁.Adj p.1 p.2 ↔ D₂.Adj p.1 p.2)) ⊆
      univ.filter (fun p : V × V ↦ ¬ p.1 = p.2) := by
    intro ⟨u, v⟩ hp
    have hiff : ¬ (D₁.Adj u v ↔ D₂.Adj u v) := (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨mem_univ _, fun huv ↦ ?_⟩
    dsimp only at huv
    rw [huv] at hiff
    exact hiff (iff_of_false (h₁.not_adj_self v) (h₂.not_adj_self v))
  have hdiag : #(univ.filter fun p : V × V ↦ p.1 = p.2) = Fintype.card V := by
    refine (Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h
        ((mem_filter.mp hp₁).2.symm.trans (h.trans (mem_filter.mp hp₂).2)))
      (fun v _ ↦ ⟨(v, v), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩)).trans card_univ
  have hdisj : Disjoint (univ.filter fun p : V × V ↦ p.1 = p.2)
      (univ.filter fun p : V × V ↦ ¬ p.1 = p.2) :=
    Finset.disjoint_filter.mpr fun _ _ h hn ↦ hn h
  have hunion : (univ.filter fun p : V × V ↦ p.1 = p.2) ∪
      (univ.filter fun p : V × V ↦ ¬ p.1 = p.2) = univ := by
    ext p; by_cases hp : p.1 = p.2 <;> simp [hp]
  have hsum : #(univ.filter fun p : V × V ↦ p.1 = p.2) +
      #(univ.filter fun p : V × V ↦ ¬ p.1 = p.2) = Fintype.card V * Fintype.card V := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_prod]
  rw [hdiag] at hsum
  have hmul : Fintype.card V * (Fintype.card V - 1) =
      Fintype.card V * Fintype.card V - Fintype.card V := Nat.mul_sub_one _ _
  have hle := card_le_card hsub
  omega

/-- When two finite digraphs have equal arc counts, their labeled edit distance is twice the number
of deleted arcs `(D₁ \ D₂).arcCount` (and hence even). -/
theorem labeledEditDist_eq_two_mul_of_arcCount_eq {V : Type*} [Fintype V] {D₁ D₂ : Digraph V}
    (harc : D₁.arcCount = D₂.arcCount) :
    labeledEditDist D₁ D₂ = 2 * (D₁ \ D₂).arcCount := by
  have hdecomp : ∀ X Y : Digraph V, X.arcCount = (X \ Y).arcCount + (X ⊓ Y).arcCount := by
    intro X Y
    have hsup : (X \ Y) ⊔ (X ⊓ Y) = X := by
      ext u v; simp only [Digraph.sup_adj, Digraph.sdiff_adj, Digraph.inf_adj]; tauto
    have hinf : (X \ Y) ⊓ (X ⊓ Y) = ⊥ := by
      ext u v
      simp only [Digraph.inf_adj, Digraph.sdiff_adj, Digraph.bot_adj]
      tauto
    have hmod := Digraph.arcCount_sup_add_arcCount_inf (X \ Y) (X ⊓ Y)
    rw [hsup, hinf, Digraph.arcCount_bot, add_zero] at hmod
    exact hmod
  have h1 := hdecomp D₁ D₂
  have h2 := hdecomp D₂ D₁
  have hcomm : D₂ ⊓ D₁ = D₁ ⊓ D₂ := inf_comm D₂ D₁
  rw [hcomm] at h2
  rw [labeledEditDist_eq_arcCount_sdiff_add]
  omega

/-- Editing `D₁` by deleting an arc subset `B ⊆ D₁.arcSet` and adding a non-arc subset
`A ⊆ D₁.arcSetᶜ` produces a digraph at labeled edit distance `A.ncard + B.ncard` from `D₁`. -/
theorem labeledEditDist_sdiff_sup_ofArcSet {V : Type*} [Fintype V] (D₁ : Digraph V)
    {A B : Set (V × V)} (hA : A ⊆ D₁.arcSetᶜ) (hB : B ⊆ D₁.arcSet) :
    labeledEditDist D₁ ((D₁ \ Digraph.ofArcSet B) ⊔ Digraph.ofArcSet A) = A.ncard + B.ncard := by
  rw [labeledEditDist_def]
  have hdisj : Disjoint A B := Set.disjoint_left.mpr fun p hpA hpB ↦ hA hpA (hB hpB)
  have hset : {p : V × V |
      ¬ (D₁.Adj p.1 p.2 ↔ ((D₁ \ Digraph.ofArcSet B) ⊔ Digraph.ofArcSet A).Adj p.1 p.2)} =
      A ∪ B := by
    ext p
    have hpA : p ∈ A → ¬ D₁.Adj p.1 p.2 := fun hp ↦ by
      have hc := hA hp; rwa [Set.mem_compl_iff, Digraph.mem_arcSet_iff] at hc
    have hpB : p ∈ B → D₁.Adj p.1 p.2 := fun hp ↦ Digraph.mem_arcSet_iff.mp (hB hp)
    simp only [Set.mem_ofPred_eq, Digraph.sup_adj, Digraph.sdiff_adj, Digraph.ofArcSet_adj,
      Set.mem_union]
    by_cases h1 : p ∈ A <;> by_cases h2 : p ∈ B
    · exact False.elim (hpA h1 (hpB h2))
    · simp [h1, h2, hpA h1]
    · simp [h1, h2, hpB h2]
    · simp [h1, h2]
  rw [hset, Set.ncard_union_eq hdisj (Set.toFinite A) (Set.toFinite B)]

/-- The isomorphism edit distance between two finite digraphs `D₁` on `V` and `D₂` on `W`, defined
as the minimum labeled arc edit distance between `D₁` and a relabeling `comapEquiv e D₂` over all
bijections `e : V ≃ W`. -/
noncomputable def editDistIso {V W : Type*} [Fintype V] [Fintype W]
    (D₁ : Digraph V) (D₂ : Digraph W) : ℕ := by
  classical exact sInf ↑((univ : Finset (V ≃ W)).image fun e ↦ labeledEditDist D₁ (comapEquiv e D₂))

/-- Set-infimum characterization of `editDistIso`. -/
lemma editDistIso_def {V W : Type*} [Fintype V] [Fintype W] (D₁ : Digraph V) (D₂ : Digraph W) :
    editDistIso D₁ D₂ = sInf {d : ℕ | ∃ e : V ≃ W, labeledEditDist D₁ (comapEquiv e D₂) = d} := by
  classical
  rw [editDistIso, coe_image, coe_univ, Set.image_univ]
  rfl

/-- For any bijection `e : V ≃ W`, `editDistIso D₁ D₂` is at most the labeled edit distance from
`D₁` to `comapEquiv e D₂`. -/
theorem editDistIso_le_of_equiv {V W : Type*} [Fintype V] [Fintype W]
    (D₁ : Digraph V) (D₂ : Digraph W) (e : V ≃ W) :
    editDistIso D₁ D₂ ≤ labeledEditDist D₁ (comapEquiv e D₂) := by
  rw [editDistIso_def]
  exact Nat.sInf_le ⟨e, rfl⟩

/-- On a common finite vertex type `V`, `editDistIso D₁ D₂` is bounded above by `labeledEditDist`.
-/
theorem editDistIso_le_labeledEditDist {V : Type*} [Fintype V] (D₁ D₂ : Digraph V) :
    editDistIso D₁ D₂ ≤ labeledEditDist D₁ D₂ :=
  editDistIso_le_of_equiv D₁ D₂ (Equiv.refl V)

/-- Whenever `Fintype.card V = Fintype.card W`, some bijection `e : V ≃ W` attains
`editDistIso D₁ D₂`. -/
theorem exists_equiv_labeledEditDist_eq_editDistIso {V W : Type*} [Fintype V] [Fintype W]
    (D₁ : Digraph V) (D₂ : Digraph W) (hcard : Fintype.card V = Fintype.card W) :
    ∃ e : V ≃ W, labeledEditDist D₁ (comapEquiv e D₂) = editDistIso D₁ D₂ := by
  let e₀ : V ≃ W := Fintype.equivOfCardEq hcard
  have hne : {d : ℕ | ∃ e : V ≃ W, labeledEditDist D₁ (comapEquiv e D₂) = d}.Nonempty :=
    ⟨labeledEditDist D₁ (comapEquiv e₀ D₂), e₀, rfl⟩
  rw [editDistIso_def]
  exact Nat.sInf_mem hne

/-- The isomorphism edit distance from any finite digraph to itself is `0`. -/
@[simp] theorem editDistIso_self {V : Type*} [Fintype V] (D : Digraph V) :
    editDistIso D D = 0 :=
  Nat.eq_zero_of_le_zero ((editDistIso_le_labeledEditDist D D).trans (labeledEditDist_self D).le)

/-- For finite digraphs on vertex types of equal cardinality, `editDistIso D₁ D₂ = 0` holds if and
only if `D₁` and `D₂` are isomorphic. -/
theorem editDistIso_eq_zero_iff_nonempty_iso {V W : Type*} [Fintype V] [Fintype W]
    {D₁ : Digraph V} {D₂ : Digraph W} (hcard : Fintype.card V = Fintype.card W) :
    editDistIso D₁ D₂ = 0 ↔ Nonempty (D₁.Iso D₂) := by
  constructor
  · intro h0
    obtain ⟨e, he⟩ := exists_equiv_labeledEditDist_eq_editDistIso D₁ D₂ hcard
    rw [h0, labeledEditDist_eq_zero_iff] at he
    exact ⟨he ▸ isoComapEquiv e D₂⟩
  · rintro ⟨φ⟩
    have hEq : D₁ = comapEquiv φ.toEquiv D₂ := by
      ext u v; exact φ.map_rel_iff.symm
    have hle := editDistIso_le_of_equiv D₁ D₂ φ.toEquiv
    rw [← hEq, labeledEditDist_self] at hle
    exact Nat.eq_zero_of_le_zero hle

/-- Isomorphism edit distance is symmetric. -/
theorem editDistIso_symm {V W : Type*} [Fintype V] [Fintype W]
    (D₁ : Digraph V) (D₂ : Digraph W) :
    editDistIso D₁ D₂ = editDistIso D₂ D₁ := by
  rw [editDistIso_def, editDistIso_def]
  congr 1
  ext d
  refine ⟨fun ⟨e, he⟩ ↦ ⟨e.symm, ?_⟩, fun ⟨e, he⟩ ↦ ⟨e.symm, ?_⟩⟩
  · rw [← he, ← labeledEditDist_comapEquiv e.symm, comapEquiv_symm_apply, labeledEditDist_comm]
  · rw [← he, ← labeledEditDist_comapEquiv e.symm, comapEquiv_symm_apply, labeledEditDist_comm]

/-- Triangle inequality for isomorphism edit distance across finite vertex types of equal
cardinality. -/
theorem editDistIso_triangle {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]
    (D₁ : Digraph U) (D₂ : Digraph V) (D₃ : Digraph W)
    (hUV : Fintype.card U = Fintype.card V) (hVW : Fintype.card V = Fintype.card W) :
    editDistIso D₁ D₃ ≤ editDistIso D₁ D₂ + editDistIso D₂ D₃ := by
  obtain ⟨e₁, he₁⟩ := exists_equiv_labeledEditDist_eq_editDistIso D₁ D₂ hUV
  obtain ⟨e₂, he₂⟩ := exists_equiv_labeledEditDist_eq_editDistIso D₂ D₃ hVW
  calc
    editDistIso D₁ D₃
        ≤ labeledEditDist D₁ (comapEquiv (e₁.trans e₂) D₃) :=
        editDistIso_le_of_equiv D₁ D₃ (e₁.trans e₂)
    _ = labeledEditDist D₁ (comapEquiv e₁ (comapEquiv e₂ D₃)) := rfl
    _ ≤ labeledEditDist D₁ (comapEquiv e₁ D₂) +
          labeledEditDist (comapEquiv e₁ D₂) (comapEquiv e₁ (comapEquiv e₂ D₃)) :=
        labeledEditDist_triangle _ _ _
    _ = editDistIso D₁ D₂ + editDistIso D₂ D₃ := by
        rw [labeledEditDist_comapEquiv, he₁, he₂]

/-- Reversing both digraphs preserves isomorphism edit distance. -/
@[simp] theorem editDistIso_reverse {V W : Type*} [Fintype V] [Fintype W]
    (D₁ : Digraph V) (D₂ : Digraph W) :
    editDistIso D₁.reverse D₂.reverse = editDistIso D₁ D₂ := by
  rw [editDistIso_def, editDistIso_def]
  congr 1
  ext d
  simp_rw [← comapEquiv_reverse, labeledEditDist_reverse]

/-- Isomorphism edit distance is invariant under digraph isomorphisms in both arguments. -/
theorem editDistIso_congr {U₁ U₂ W₁ W₂ : Type*} [Fintype U₁] [Fintype U₂] [Fintype W₁] [Fintype W₂]
    {D₁ : Digraph U₁} {D₁' : Digraph U₂} {D₂ : Digraph W₁} {D₂' : Digraph W₂}
    (φ₁ : D₁.Iso D₁') (φ₂ : D₂.Iso D₂') :
    editDistIso D₁ D₂ = editDistIso D₁' D₂' := by
  rw [editDistIso_def, editDistIso_def]
  let e₁ : U₁ ≃ U₂ := φ₁.toEquiv
  let e₂ : W₁ ≃ W₂ := φ₂.toEquiv
  have hD₁ : D₁ = comapEquiv e₁ D₁' := by ext u v; exact φ₁.map_rel_iff.symm
  have hD₂ : D₂ = comapEquiv e₂ D₂' := by ext u v; exact φ₂.map_rel_iff.symm
  congr 1
  ext d
  constructor
  · rintro ⟨e, rfl⟩
    refine ⟨e₁.symm.trans (e.trans e₂), ?_⟩
    rw [hD₁, hD₂, ← labeledEditDist_comapEquiv e₁]
    congr 2
    ext u v
    simp
  · rintro ⟨e', rfl⟩
    refine ⟨e₁.trans (e'.trans e₂.symm), ?_⟩
    rw [hD₁, hD₂, ← labeledEditDist_comapEquiv e₁]
    congr 2
    ext u v
    simp

/-- Isomorphism edit distance never exceeds `|V| ^ 2` when `|V| = |W|` (and vanishes otherwise, so
holds unconditionally). -/
theorem editDistIso_le_card_sq {V W : Type*} [Fintype V] [Fintype W]
    (D₁ : Digraph V) (D₂ : Digraph W) :
    editDistIso D₁ D₂ ≤ Fintype.card V ^ 2 := by
  by_cases hcard : Fintype.card V = Fintype.card W
  · obtain ⟨e, he⟩ := exists_equiv_labeledEditDist_eq_editDistIso D₁ D₂ hcard
    rw [← he]
    exact labeledEditDist_le_card_sq D₁ (comapEquiv e D₂)
  · have hemp : {d : ℕ | ∃ e : V ≃ W, labeledEditDist D₁ (comapEquiv e D₂) = d} = ∅ := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro e _
      exact hcard (Fintype.card_congr e)
    rw [editDistIso_def, hemp, Nat.sInf_empty]
    exact Nat.zero_le _

/-- Isomorphism edit distance equals the minimum labeled edit distance to a digraph `D'` on `V`
isomorphic to `D₂`. -/
theorem editDistIso_eq_sInf_iso {V W : Type*} [Fintype V] [Fintype W]
    (D₁ : Digraph V) (D₂ : Digraph W) :
    editDistIso D₁ D₂ =
      sInf {d : ℕ | ∃ D' : Digraph V, Nonempty (D'.Iso D₂) ∧ labeledEditDist D₁ D' = d} := by
  rw [editDistIso_def]
  congr 1
  ext d
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨comapEquiv e D₂, ⟨isoComapEquiv e D₂⟩, rfl⟩
  · rintro ⟨D', ⟨φ⟩, rfl⟩
    have hEq : D' = comapEquiv φ.toEquiv D₂ := by ext u v; exact φ.map_rel_iff.symm
    exact ⟨φ.toEquiv, congrArg (labeledEditDist D₁) hEq.symm⟩

/-- When `D₂` is loopless, `editDistIso D₁ D₂` equals the minimum labeled edit distance to a
loopless digraph `D'` on `V` isomorphic to `D₂`. -/
theorem editDistIso_eq_sInf_isLoopless_iso {V W : Type*} [Fintype V] [Fintype W]
    (D₁ : Digraph V) {D₂ : Digraph W} (h₂ : D₂.IsLoopless) :
    editDistIso D₁ D₂ = sInf {d : ℕ |
      ∃ D' : Digraph V, D'.IsLoopless ∧ Nonempty (D'.Iso D₂) ∧ labeledEditDist D₁ D' = d} := by
  rw [editDistIso_eq_sInf_iso]
  congr 1
  ext d
  exact ⟨fun ⟨D', ⟨φ⟩, hd⟩ ↦ ⟨D', φ.isLoopless_iff.mpr h₂, ⟨φ⟩, hd⟩,
    fun ⟨D', _, hφ, hd⟩ ↦ ⟨D', hφ, hd⟩⟩

/-- **Arc addition/deletion characterization of `editDistIso`**: the isomorphism edit distance
between `D₁` and `D₂` equals the minimum total number `A.ncard + B.ncard` of non-arc additions
`A ⊆ D₁.arcSetᶜ` and arc deletions `B ⊆ D₁.arcSet` transforming `D₁` into a digraph isomorphic to
`D₂`. -/
theorem editDistIso_eq_sInf_arc_edits {V W : Type*} [Fintype V] [Fintype W]
    (D₁ : Digraph V) (D₂ : Digraph W) :
    editDistIso D₁ D₂ = sInf {d : ℕ | ∃ A B : Set (V × V),
      A ⊆ D₁.arcSetᶜ ∧ B ⊆ D₁.arcSet ∧
      Nonempty (((D₁ \ Digraph.ofArcSet B) ⊔ Digraph.ofArcSet A).Iso D₂) ∧
      A.ncard + B.ncard = d} := by
  rw [editDistIso_eq_sInf_iso]
  congr 1
  ext d
  constructor
  · rintro ⟨D', hφ, rfl⟩
    let A : Set (V × V) := D'.arcSet \ D₁.arcSet
    let B : Set (V × V) := D₁.arcSet \ D'.arcSet
    have hA : A ⊆ D₁.arcSetᶜ := fun _ hp ↦ hp.2
    have hB : B ⊆ D₁.arcSet := fun _ hp ↦ hp.1
    have hEq : (D₁ \ Digraph.ofArcSet B) ⊔ Digraph.ofArcSet A = D' := by
      ext u v
      simp only [Digraph.sup_adj, Digraph.sdiff_adj, Digraph.ofArcSet_adj, A, B, Set.mem_sdiff,
        Digraph.mem_arcSet_iff]
      tauto
    refine ⟨A, B, hA, hB, hEq.symm ▸ hφ, ?_⟩
    rw [← labeledEditDist_sdiff_sup_ofArcSet D₁ hA hB, hEq]
  · rintro ⟨A, B, hA, hB, hφ, rfl⟩
    exact ⟨(D₁ \ Digraph.ofArcSet B) ⊔ Digraph.ofArcSet A, hφ,
      labeledEditDist_sdiff_sup_ofArcSet D₁ hA hB⟩

/-- Order-reversing involution `Fin.rev` packaged as a self-equivalence of `Fin m`. -/
def finRevEquiv (m : ℕ) : Fin m ≃ Fin m where
  toFun := Fin.rev
  invFun := Fin.rev
  left_inv := Fin.rev_rev
  right_inv := Fin.rev_rev

@[simp] theorem finRevEquiv_apply {m : ℕ} (u : Fin m) : finRevEquiv m u = u.rev := by rfl

/-- When `m` is even, `(orderedDigonChain m).reverse` is isomorphic to `orderedDigonChain m` via
order reversal `finRevEquiv m`. -/
def isoReverseOrderedDigonChainOfEven {m : ℕ} (hm : Even m) :
    (orderedDigonChain m).reverse.Iso (orderedDigonChain m) where
  toEquiv := finRevEquiv m
  map_rel_iff' := by
    obtain ⟨q, rfl⟩ := hm
    intro u v
    rw [orderedDigonChain_adj, Digraph.reverse_adj, orderedDigonChain_adj]
    change (u.rev ≠ v.rev ∧ u.rev.val / 2 ≤ v.rev.val / 2) ↔ (v ≠ u ∧ v.val / 2 ≤ u.val / 2)
    rw [Fin.rev_injective.ne_iff, ne_comm, Fin.val_rev, Fin.val_rev]
    have hu := u.isLt
    have hv := v.isLt
    exact and_congr_right fun _ ↦ by omega

/-- When `m` is even, `editDistIso (orderedDigonChain m).reverse (orderedDigonChain m) = 0`. -/
theorem editDistIso_reverse_orderedDigonChain_eq_zero_of_even {m : ℕ} (hm : Even m) :
    editDistIso (orderedDigonChain m).reverse (orderedDigonChain m) = 0 :=
  (editDistIso_eq_zero_iff_nonempty_iso rfl).mpr ⟨isoReverseOrderedDigonChainOfEven hm⟩

/-- For every `m : ℕ`, the isomorphism edit distance between `(orderedDigonChain m).reverse` and
`orderedDigonChain m` is at most `m - 1`. -/
theorem editDistIso_reverse_orderedDigonChain_le_pred (m : ℕ) :
    editDistIso (orderedDigonChain m).reverse (orderedDigonChain m) ≤ m - 1 := by
  classical
  refine (editDistIso_le_of_equiv _ _ (finRevEquiv m)).trans ?_
  rw [labeledEditDist_eq_card_filter]
  let F : Finset (Fin m × Fin m) := univ.filter fun p ↦
    ¬ ((orderedDigonChain m).reverse.Adj p.1 p.2 ↔
      (comapEquiv (finRevEquiv m) (orderedDigonChain m)).Adj p.1 p.2)
  change #F ≤ m - 1
  have hstep : ∀ p ∈ F, p.2.val = p.1.val + 1 := by
    intro ⟨u, v⟩ hp
    change v.val = u.val + 1
    have hp' := (mem_filter.mp hp).2
    simp only [Digraph.reverse_adj, comapEquiv_adj, finRevEquiv_apply, orderedDigonChain_adj] at hp'
    rw [Fin.rev_injective.ne_iff, Fin.val_rev, Fin.val_rev] at hp'
    have hu := u.isLt
    have hv := v.isLt
    have hne1 : (v ≠ u) ↔ (u.val ≠ v.val) :=
      ⟨fun h heq ↦ h (Fin.ext heq.symm), fun h heq ↦ h (congrArg Fin.val heq.symm)⟩
    have hne2 : (u ≠ v) ↔ (u.val ≠ v.val) :=
      ⟨fun h heq ↦ h (Fin.ext heq), fun h heq ↦ h (congrArg Fin.val heq)⟩
    rw [hne1, hne2] at hp'
    omega
  have hinj : Set.InjOn Prod.fst (F : Set (Fin m × Fin m)) := by
    intro p₁ hp₁ p₂ hp₂ hfst
    have hv₁ := hstep p₁ (mem_coe.mp hp₁)
    have hv₂ := hstep p₂ (mem_coe.mp hp₂)
    exact Prod.ext hfst (Fin.ext (by rw [hv₁, hv₂, hfst]))
  have hsub : F.image Prod.fst ⊆ univ.filter (fun u : Fin m ↦ u.val < m - 1) := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
    have hv := p.2.isLt
    have h1 := hstep p hp
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
  calc
    #F = #(F.image Prod.fst) := (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(univ.filter fun u : Fin m ↦ u.val < m - 1) := card_le_card hsub
    _ = m - 1 := card_filter_val_lt' (Nat.sub_le m 1)

/-- For every `m : ℕ`, the isomorphism edit distance between `(orderedDigonChain m).reverse` and
`orderedDigonChain m` is at most `m`. -/
theorem editDistIso_reverse_orderedDigonChain_le (m : ℕ) :
    editDistIso (orderedDigonChain m).reverse (orderedDigonChain m) ≤ m :=
  (editDistIso_reverse_orderedDigonChain_le_pred m).trans (Nat.sub_le m 1)

/-- At `m = 3`, `(orderedDigonChain 3).reverse` is non-isomorphic to `orderedDigonChain 3` and has
exact isomorphism edit distance `2`. -/
theorem editDistIso_reverse_orderedDigonChain_three :
    editDistIso (orderedDigonChain 3).reverse (orderedDigonChain 3) = 2 := by
  have hle : editDistIso (orderedDigonChain 3).reverse (orderedDigonChain 3) ≤ 2 :=
    editDistIso_reverse_orderedDigonChain_le_pred 3
  obtain ⟨e, he⟩ := exists_equiv_labeledEditDist_eq_editDistIso
    (orderedDigonChain 3).reverse (orderedDigonChain 3) rfl
  have harc : (orderedDigonChain 3).reverse.arcCount =
      (comapEquiv e (orderedDigonChain 3)).arcCount := by
    rw [Digraph.arcCount_reverse, (isoComapEquiv e (orderedDigonChain 3)).arcCount_eq]
  have heven := labeledEditDist_eq_two_mul_of_arcCount_eq harc
  have hne0 : editDistIso (orderedDigonChain 3).reverse (orderedDigonChain 3) ≠ 0 := by
    intro h0
    obtain ⟨φ⟩ := (editDistIso_eq_zero_iff_nonempty_iso rfl).mp h0
    let u : Fin 3 := φ.symm 2
    have hdeg := φ.outDegree_eq u
    have hφu : φ u = 2 := φ.apply_symm_apply 2
    rw [hφu, outDegree_orderedDigonChain, Digraph.outDegree_reverse,
      inDegree_orderedDigonChain] at hdeg
    have hu := u.isLt
    omega
  omega

end EditDistance

/-! ### Palettes, homomorphisms, avoidance, $P_L^D$ / $P_R^D$, and auxiliary digraphs -/

section Palettes

/-- A palette on a color type `C`, given by its set of admissible ordered color triples
`(a, b, c) : C × C × C`. -/
@[ext]
structure Palette (C : Type*) where
  /-- The set of admissible ordered color triples `(a, b, c)`. -/
  admissible : Set (C × C × C)

namespace Palette

/-- A palette homomorphism from `P` to `P'` is a color map `C → C'` preserving admissible ordered
triples. -/
structure Hom {C C' : Type*} (P : Palette C) (P' : Palette C') where
  /-- The underlying map on colors. -/
  toFun : C → C'
  /-- Preservation of admissible ordered triples. -/
  map_admissible' : ∀ {t : C × C × C}, t ∈ P.admissible →
    (toFun t.1, toFun t.2.1, toFun t.2.2) ∈ P'.admissible

/-- `FunLike` coercion of a palette homomorphism to its underlying color map. -/
instance instFunLikeHom {C C' : Type*} (P : Palette C) (P' : Palette C') :
    FunLike (P.Hom P') C C' where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Two palette homomorphisms are equal if and only if they agree on every color. -/
@[ext]
theorem Hom.ext {C C' : Type*} {P : Palette C} {P' : Palette C'} {f g : P.Hom P'}
    (h : ∀ c, f c = g c) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem Hom.coe_mk {C C' : Type*} {P : Palette C} {P' : Palette C'} (f : C → C')
    (hf : ∀ {t : C × C × C}, t ∈ P.admissible → (f t.1, f t.2.1, f t.2.2) ∈ P'.admissible) :
    ⇑(Hom.mk (P := P) (P' := P') f hf) = f := by rfl

/-- A palette homomorphism maps every admissible triple `(a, b, c)` of `P` to an admissible triple
`(f a, f b, f c)` of `P'`. -/
theorem Hom.map_admissible {C C' : Type*} {P : Palette C} {P' : Palette C'} (f : P.Hom P')
    {a b c : C} (h : (a, b, c) ∈ P.admissible) :
    (f a, f b, f c) ∈ P'.admissible :=
  f.map_admissible' h

/-- The identity palette homomorphism on `P`. -/
def Hom.id {C : Type*} (P : Palette C) : P.Hom P where
  toFun := _root_.id
  map_admissible' h := by exact h

@[simp]
theorem Hom.id_apply {C : Type*} (P : Palette C) (c : C) : Hom.id P c = c := by rfl

/-- Composition of palette homomorphisms. -/
def Hom.comp {C C' C'' : Type*} {P : Palette C} {P' : Palette C'} {P'' : Palette C''}
    (g : P'.Hom P'') (f : P.Hom P') : P.Hom P'' where
  toFun c := g (f c)
  map_admissible' h := by exact g.map_admissible' (f.map_admissible' h)

@[simp]
theorem Hom.comp_apply {C C' C'' : Type*} {P : Palette C} {P' : Palette C'} {P'' : Palette C''}
    (g : P'.Hom P'') (f : P.Hom P') (c : C) :
    g.comp f c = g (f c) := by rfl

/-- A palette `P` avoids a palette `P'` if there is no palette homomorphism from `P'` to `P`. -/
def Avoids {C C' : Type*} (P : Palette C) (P' : Palette C') : Prop :=
  IsEmpty (P'.Hom P)

/-- Definitional unfolding of `Palette.Avoids`. -/
lemma avoids_def {C C' : Type*} (P : Palette C) (P' : Palette C') :
    P.Avoids P' = IsEmpty (P'.Hom P) := by rfl

/-- Characterization of `Palette.Avoids`. -/
@[simp, grind =] theorem avoids_iff {C C' : Type*} {P : Palette C} {P' : Palette C'} :
    P.Avoids P' ↔ IsEmpty (P'.Hom P) := .rfl

/-- `P` avoids `P'` if and only if `P'.Hom P` is not nonempty. -/
theorem avoids_iff_not_nonempty {C C' : Type*} {P : Palette C} {P' : Palette C'} :
    P.Avoids P' ↔ ¬ Nonempty (P'.Hom P) :=
  not_nonempty_iff.symm

/-- Number of admissible ordered triples `|A|` in a finite-color palette `P`. -/
noncomputable def tripleCount {C : Type*} [Fintype C] (P : Palette C) : ℕ := by
  classical exact #{t : C × C × C | t ∈ P.admissible}

/-- `Set.ncard` characterization of `Palette.tripleCount`. -/
lemma tripleCount_def {C : Type*} [Fintype C] (P : Palette C) :
    P.tripleCount = P.admissible.ncard := by
  classical rw [tripleCount, ← Set.ncard_coe_finset]; congr 1; ext; simp

/-- In a finite-color palette `P` on `C`, `P.tripleCount ≤ |C| ^ 3`. -/
theorem tripleCount_le_card_cubed {C : Type*} [Fintype C] (P : Palette C) :
    P.tripleCount ≤ Fintype.card C ^ 3 := by
  rw [tripleCount_def]
  calc
    P.admissible.ncard
        ≤ (Set.univ : Set (C × C × C)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Fintype.card C ^ 3 := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod]
        ring

/-- The density `|A| / |C| ^ 3` of a finite-color palette `P`. -/
noncomputable def density {C : Type*} [Fintype C] (P : Palette C) : ℝ :=
  (P.tripleCount : ℝ) / (Fintype.card C : ℝ) ^ 3

/-- Definitional unfolding of `Palette.density`. -/
lemma density_def {C : Type*} [Fintype C] (P : Palette C) :
    P.density = (P.tripleCount : ℝ) / (Fintype.card C : ℝ) ^ 3 := by rfl

/-- The density of any finite-color palette is nonnegative. -/
theorem density_nonneg {C : Type*} [Fintype C] (P : Palette C) : 0 ≤ P.density := by
  rw [density_def]
  positivity

/-- The density of any finite-color palette is at most `1`. -/
theorem density_le_one {C : Type*} [Fintype C] (P : Palette C) : P.density ≤ 1 := by
  rw [density_def]
  by_cases hC : Fintype.card C = 0
  · simp [hC]
  · have hpos : (0 : ℝ) < (Fintype.card C : ℝ) ^ 3 := by positivity
    rw [div_le_one hpos]
    exact_mod_cast P.tripleCount_le_card_cubed

/-- The left auxiliary digraph $G_L(P)$ on `C`, having a directed arc `x → y` whenever `(x, y, z)`
is admissible in `P` for some color `z : C`. -/
def leftAuxDigraph {C : Type*} (P : Palette C) : Digraph C where
  Adj x y := ∃ z : C, (x, y, z) ∈ P.admissible

/-- Definitional unfolding of `Palette.leftAuxDigraph`. -/
lemma leftAuxDigraph_def {C : Type*} (P : Palette C) :
    P.leftAuxDigraph = ⟨fun x y ↦ ∃ z : C, (x, y, z) ∈ P.admissible⟩ := by rfl

/-- Adjacency characterization in `Palette.leftAuxDigraph`. -/
@[simp, grind =] theorem leftAuxDigraph_adj {C : Type*} (P : Palette C) (x y : C) :
    P.leftAuxDigraph.Adj x y ↔ ∃ z : C, (x, y, z) ∈ P.admissible := .rfl

/-- The right auxiliary digraph $G_R(P)$ on `C`, having a directed arc `y → z` whenever `(x, y, z)`
is admissible in `P` for some color `x : C`. -/
def rightAuxDigraph {C : Type*} (P : Palette C) : Digraph C where
  Adj y z := ∃ x : C, (x, y, z) ∈ P.admissible

/-- Definitional unfolding of `Palette.rightAuxDigraph`. -/
lemma rightAuxDigraph_def {C : Type*} (P : Palette C) :
    P.rightAuxDigraph = ⟨fun y z ↦ ∃ x : C, (x, y, z) ∈ P.admissible⟩ := by rfl

/-- Adjacency characterization in `Palette.rightAuxDigraph`. -/
@[simp, grind =] theorem rightAuxDigraph_adj {C : Type*} (P : Palette C) (y z : C) :
    P.rightAuxDigraph.Adj y z ↔ ∃ x : C, (x, y, z) ∈ P.admissible := .rfl

/-- Every palette homomorphism `f : P.Hom P'` induces a digraph homomorphism between left auxiliary
digraphs. -/
def Hom.toLeftAuxDigraphHom {C C' : Type*} {P : Palette C} {P' : Palette C'} (f : P.Hom P') :
    P.leftAuxDigraph.Hom P'.leftAuxDigraph where
  toFun := f
  map_rel' := by rintro x y ⟨z, hz⟩; exact ⟨f z, f.map_admissible hz⟩

/-- Every palette homomorphism `f : P.Hom P'` induces a digraph homomorphism between right auxiliary
digraphs. -/
def Hom.toRightAuxDigraphHom {C C' : Type*} {P : Palette C} {P' : Palette C'} (f : P.Hom P') :
    P.rightAuxDigraph.Hom P'.rightAuxDigraph where
  toFun := f
  map_rel' := by rintro y z ⟨x, hx⟩; exact ⟨f x, f.map_admissible hx⟩

/-- **Auxiliary-digraph degree-product bound (triple count form)**: the number of admissible triples
in a finite-color palette `P` is at most `∑ y, d^-_{G_L(P)}(y) * d^+_{G_R(P)}(y)`. -/
theorem tripleCount_le_sum_inDegree_mul_outDegree {C : Type*} [Fintype C] (P : Palette C) :
    P.tripleCount ≤ ∑ y : C, P.leftAuxDigraph.inDegree y * P.rightAuxDigraph.outDegree y := by
  classical
  have hcard : P.tripleCount = #(univ.filter fun t : C × C × C ↦ t ∈ P.admissible) := by
    rw [tripleCount_def, ← Set.ncard_coe_finset]
    congr 1; ext t; simp
  rw [hcard]
  let B : C → Finset (C × C × C) := fun y ↦
    ((univ.filter fun x : C ↦ P.leftAuxDigraph.Adj x y) ×ˢ
      (univ.filter fun z : C ↦ P.rightAuxDigraph.Adj y z)).map
      ⟨fun p : C × C ↦ (p.1, y, p.2), fun p₁ p₂ h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 h.2.2⟩
  have hsub : (univ.filter fun t : C × C × C ↦ t ∈ P.admissible) ⊆ univ.biUnion B := by
    intro ⟨x, y, z⟩ ht
    have hadm : (x, y, z) ∈ P.admissible := (mem_filter.mp ht).2
    refine mem_biUnion.mpr ⟨y, mem_univ y, mem_map.mpr ⟨(x, z), mem_product.mpr ⟨?_, ?_⟩, rfl⟩⟩
    · exact mem_filter.mpr ⟨mem_univ x, ⟨z, hadm⟩⟩
    · exact mem_filter.mpr ⟨mem_univ z, ⟨x, hadm⟩⟩
  calc
    #(univ.filter fun t : C × C × C ↦ t ∈ P.admissible)
        ≤ #(univ.biUnion B) := card_le_card hsub
    _ ≤ ∑ y : C, #(B y) := card_biUnion_le
    _ = ∑ y : C, P.leftAuxDigraph.inDegree y * P.rightAuxDigraph.outDegree y := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [card_map, card_product, ← P.leftAuxDigraph.inDegree_eq_card_filter,
        ← P.rightAuxDigraph.outDegree_eq_card_filter]

/-- **Auxiliary-digraph degree-product bound (density form)**: the density of a finite-color palette
`P` is bounded above by `(∑ y, d^-_{G_L(P)}(y) * d^+_{G_R(P)}(y)) / |C| ^ 3`. -/
theorem density_le_sum_inDegree_mul_outDegree {C : Type*} [Fintype C] (P : Palette C) :
    P.density ≤
      (∑ y : C, (P.leftAuxDigraph.inDegree y : ℝ) * (P.rightAuxDigraph.outDegree y : ℝ)) /
        (Fintype.card C : ℝ) ^ 3 := by
  rw [density_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact_mod_cast P.tripleCount_le_sum_inDegree_mul_outDegree

end Palette

/-- The left palette $P_L^D$ generated by a digraph `D` on `V`, with color type `V ⊕ D.arcSet` and
admissible triples `(.inl u, .inl v, .inr e)` for each directed arc `e = (u, v) ∈ D.arcSet`. -/
def leftPalette {V : Type*} (D : Digraph V) : Palette (V ⊕ D.arcSet) where
  admissible := {t | ∃ e : D.arcSet, t = (.inl e.1.1, .inl e.1.2, .inr e)}

/-- Definitional unfolding of `leftPalette`. -/
lemma leftPalette_def {V : Type*} (D : Digraph V) :
    leftPalette D = ⟨{t | ∃ e : D.arcSet, t = (.inl e.1.1, .inl e.1.2, .inr e)}⟩ := by rfl

/-- Membership characterization for `(leftPalette D).admissible`. -/
@[simp, grind =] theorem mem_leftPalette_admissible_iff {V : Type*} (D : Digraph V)
    {t : (V ⊕ D.arcSet) × (V ⊕ D.arcSet) × (V ⊕ D.arcSet)} :
    t ∈ (leftPalette D).admissible ↔ ∃ e : D.arcSet, t = (.inl e.1.1, .inl e.1.2, .inr e) := .rfl

/-- The right palette $P_R^D$ generated by a digraph `D` on `V`, with color type `V ⊕ D.arcSet` and
admissible triples `(.inr e, .inl u, .inl v)` for each directed arc `e = (u, v) ∈ D.arcSet`. -/
def rightPalette {V : Type*} (D : Digraph V) : Palette (V ⊕ D.arcSet) where
  admissible := {t | ∃ e : D.arcSet, t = (.inr e, .inl e.1.1, .inl e.1.2)}

/-- Definitional unfolding of `rightPalette`. -/
lemma rightPalette_def {V : Type*} (D : Digraph V) :
    rightPalette D = ⟨{t | ∃ e : D.arcSet, t = (.inr e, .inl e.1.1, .inl e.1.2)}⟩ := by rfl

/-- Membership characterization for `(rightPalette D).admissible`. -/
@[simp, grind =] theorem mem_rightPalette_admissible_iff {V : Type*} (D : Digraph V)
    {t : (V ⊕ D.arcSet) × (V ⊕ D.arcSet) × (V ⊕ D.arcSet)} :
    t ∈ (rightPalette D).admissible ↔ ∃ e : D.arcSet, t = (.inr e, .inl e.1.1, .inl e.1.2) := .rfl

/-- The left directed-triangle palette $P_L = P_L^{\vec{C}_3}$. -/
abbrev leftTrianglePalette : Palette (Fin 3 ⊕ (Digraph.directedCycle 3).arcSet) :=
  leftPalette (Digraph.directedCycle 3)

/-- The right directed-triangle palette $P_R = P_R^{\vec{C}_3}$. -/
abbrev rightTrianglePalette : Palette (Fin 3 ⊕ (Digraph.directedCycle 3).arcSet) :=
  rightPalette (Digraph.directedCycle 3)

/-- **Left palette homomorphism adjunction**: a palette `P` admits a palette homomorphism from
`leftPalette D` if and only if `P.leftAuxDigraph` admits a digraph homomorphism from `D`. -/
theorem nonempty_hom_leftPalette_iff {V C : Type*} (D : Digraph V) (P : Palette C) :
    Nonempty ((leftPalette D).Hom P) ↔ Nonempty (D.Hom P.leftAuxDigraph) := by
  constructor
  · rintro ⟨f⟩
    refine ⟨⟨fun u ↦ f (.inl u), fun {u v} huv ↦ ?_⟩⟩
    let e : D.arcSet := ⟨(u, v), Digraph.mem_arcSet_iff.mpr huv⟩
    exact ⟨f (.inr e), f.map_admissible ⟨e, rfl⟩⟩
  · rintro ⟨φ⟩
    classical
    refine ⟨⟨Sum.elim φ (fun e ↦ (φ.map_rel (Digraph.mem_arcSet_iff.mp e.2)).choose), ?_⟩⟩
    rintro _ ⟨e, rfl⟩
    exact (φ.map_rel (Digraph.mem_arcSet_iff.mp e.2)).choose_spec

/-- **Right palette homomorphism adjunction**: a palette `P` admits a palette homomorphism from
`rightPalette D` if and only if `P.rightAuxDigraph` admits a digraph homomorphism from `D`. -/
theorem nonempty_hom_rightPalette_iff {V C : Type*} (D : Digraph V) (P : Palette C) :
    Nonempty ((rightPalette D).Hom P) ↔ Nonempty (D.Hom P.rightAuxDigraph) := by
  constructor
  · rintro ⟨f⟩
    refine ⟨⟨fun u ↦ f (.inl u), fun {u v} huv ↦ ?_⟩⟩
    let e : D.arcSet := ⟨(u, v), Digraph.mem_arcSet_iff.mpr huv⟩
    exact ⟨f (.inr e), f.map_admissible ⟨e, rfl⟩⟩
  · rintro ⟨φ⟩
    classical
    refine ⟨⟨Sum.elim φ (fun e ↦ (φ.map_rel (Digraph.mem_arcSet_iff.mp e.2)).choose), ?_⟩⟩
    rintro _ ⟨e, rfl⟩
    exact (φ.map_rel (Digraph.mem_arcSet_iff.mp e.2)).choose_spec

/-- A palette `P` avoids `leftPalette D` if and only if there is no digraph homomorphism from `D`
to `P.leftAuxDigraph`. -/
theorem avoids_leftPalette_iff {V C : Type*} (D : Digraph V) (P : Palette C) :
    P.Avoids (leftPalette D) ↔ IsEmpty (D.Hom P.leftAuxDigraph) := by
  rw [Palette.avoids_iff_not_nonempty, nonempty_hom_leftPalette_iff, not_nonempty_iff]

/-- A palette `P` avoids `rightPalette D` if and only if there is no digraph homomorphism from `D`
to `P.rightAuxDigraph`. -/
theorem avoids_rightPalette_iff {V C : Type*} (D : Digraph V) (P : Palette C) :
    P.Avoids (rightPalette D) ↔ IsEmpty (D.Hom P.rightAuxDigraph) := by
  rw [Palette.avoids_iff_not_nonempty, nonempty_hom_rightPalette_iff, not_nonempty_iff]

/-- A digraph `G` admits no homomorphism from `Digraph.directedCycle 3` if and only if `G` is
loopless and $\vec{C}_3$-free. -/
theorem isEmpty_hom_directedCycle_three_iff {C : Type*} (G : Digraph C) :
    IsEmpty ((Digraph.directedCycle 3).Hom G) ↔
      G.IsLoopless ∧ (Digraph.directedCycle 3).IsFree G := by
  constructor
  · intro hEmpty
    refine ⟨Digraph.isLoopless_iff.mpr fun c hcc ↦ hEmpty.false ⟨fun _ ↦ c, fun _ ↦ hcc⟩, ?_⟩
    rw [Digraph.isFree_iff, Digraph.containsCopy_iff]
    rintro ⟨f⟩
    exact hEmpty.false f.toHom
  · rintro ⟨hloop, hfree⟩
    refine ⟨fun φ ↦ ?_⟩
    have h01 : G.Adj (φ 0) (φ 1) := φ.map_rel ((Digraph.directedCycle_adj 0 1).mpr (by decide))
    have h12 : G.Adj (φ 1) (φ 2) := φ.map_rel ((Digraph.directedCycle_adj 1 2).mpr (by decide))
    have h20 : G.Adj (φ 2) (φ 0) := φ.map_rel ((Digraph.directedCycle_adj 2 0).mpr (by decide))
    have hne01 : φ 0 ≠ φ 1 := hloop.ne_of_adj h01
    have hne12 : φ 1 ≠ φ 2 := hloop.ne_of_adj h12
    have hne20 : φ 2 ≠ φ 0 := hloop.ne_of_adj h20
    have hinj : Injective φ := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact False.elim (hne01 hij)
      · exact False.elim (hne20 hij.symm)
      · exact False.elim (hne01 hij.symm)
      · rfl
      · exact False.elim (hne12 hij)
      · exact False.elim (hne20 hij)
      · exact False.elim (hne12 hij.symm)
      · rfl
    rw [Digraph.isFree_iff, Digraph.containsCopy_iff] at hfree
    exact hfree ⟨⟨φ, hinj⟩⟩

/-- **Characterization of avoiding $P_L$**: a palette `P` avoids `leftTrianglePalette` if and only
if its left auxiliary digraph `P.leftAuxDigraph` is loopless and $\vec{C}_3$-free. -/
theorem avoids_leftTrianglePalette_iff {C : Type*} (P : Palette C) :
    P.Avoids leftTrianglePalette ↔
      P.leftAuxDigraph.IsLoopless ∧ (Digraph.directedCycle 3).IsFree P.leftAuxDigraph :=
  (avoids_leftPalette_iff (Digraph.directedCycle 3) P).trans
    (isEmpty_hom_directedCycle_three_iff P.leftAuxDigraph)

/-- **Characterization of avoiding $P_R$**: a palette `P` avoids `rightTrianglePalette` if and only
if its right auxiliary digraph `P.rightAuxDigraph` is loopless and $\vec{C}_3$-free. -/
theorem avoids_rightTrianglePalette_iff {C : Type*} (P : Palette C) :
    P.Avoids rightTrianglePalette ↔
      P.rightAuxDigraph.IsLoopless ∧ (Digraph.directedCycle 3).IsFree P.rightAuxDigraph :=
  (avoids_rightPalette_iff (Digraph.directedCycle 3) P).trans
    (isEmpty_hom_directedCycle_three_iff P.rightAuxDigraph)

end Palettes

/-! ### Extremal ordered digon-chain palette witness -/

section ExtremalPalette

/-- The extremal `m`-color palette generated by `orderedDigonChain m`, whose admissible triples are
`(x, y, z)` such that `y → x` and `y → z` in `orderedDigonChain m`. -/
def digonChainPalette (m : ℕ) : Palette (Fin m) where
  admissible := {t | (orderedDigonChain m).Adj t.2.1 t.1 ∧ (orderedDigonChain m).Adj t.2.1 t.2.2}

/-- Definitional unfolding of `digonChainPalette`. -/
lemma digonChainPalette_def (m : ℕ) :
    digonChainPalette m =
      ⟨{t | (orderedDigonChain m).Adj t.2.1 t.1 ∧ (orderedDigonChain m).Adj t.2.1 t.2.2}⟩ := by rfl

/-- Membership characterization for `(digonChainPalette m).admissible`. -/
@[simp, grind =] theorem mem_digonChainPalette_admissible_iff {m : ℕ}
    {t : Fin m × Fin m × Fin m} :
    t ∈ (digonChainPalette m).admissible ↔
      (orderedDigonChain m).Adj t.2.1 t.1 ∧ (orderedDigonChain m).Adj t.2.1 t.2.2 := .rfl

/-- `digonChainPalette m` avoids `leftTrianglePalette` for every `m`. -/
theorem avoids_leftTrianglePalette_digonChainPalette (m : ℕ) :
    (digonChainPalette m).Avoids leftTrianglePalette := by
  have hle : (digonChainPalette m).leftAuxDigraph ≤ (orderedDigonChain m).reverse := by
    rintro x y ⟨z, hyx, _⟩
    exact (Digraph.reverse_adj _ _ _).mpr hyx
  rw [avoids_leftTrianglePalette_iff]
  exact ⟨(Digraph.isLoopless_reverse_iff.mpr (isLoopless_orderedDigonChain m)).anti hle,
    (isFree_directedCycle_three_reverse_orderedDigonChain m).anti
      (Digraph.ContainsCopy.of_le hle)⟩

/-- `digonChainPalette m` avoids `rightTrianglePalette` for every `m`. -/
theorem avoids_rightTrianglePalette_digonChainPalette (m : ℕ) :
    (digonChainPalette m).Avoids rightTrianglePalette := by
  have hle : (digonChainPalette m).rightAuxDigraph ≤ orderedDigonChain m := by
    rintro y z ⟨x, _, hyz⟩
    exact hyz
  rw [avoids_rightTrianglePalette_iff]
  exact ⟨(isLoopless_orderedDigonChain m).anti hle,
    (isFree_directedCycle_three_orderedDigonChain m).anti (Digraph.ContainsCopy.of_le hle)⟩

/-- The number of admissible triples in `digonChainPalette m` equals the sum of squared out-degrees
of `orderedDigonChain m`. -/
theorem tripleCount_digonChainPalette (m : ℕ) :
    (digonChainPalette m).tripleCount = ∑ y : Fin m, (orderedDigonChain m).outDegree y ^ 2 := by
  have hcard : (digonChainPalette m).tripleCount =
      #(univ.filter fun t : Fin m × Fin m × Fin m ↦
        (orderedDigonChain m).Adj t.2.1 t.1 ∧ (orderedDigonChain m).Adj t.2.1 t.2.2) := by
    rw [Palette.tripleCount_def, ← Set.ncard_coe_finset]
    congr 1; ext t; simp
  rw [hcard]
  let B : Fin m → Finset (Fin m × Fin m × Fin m) := fun y ↦
    ((univ.filter fun x : Fin m ↦ (orderedDigonChain m).Adj y x) ×ˢ
      (univ.filter fun z : Fin m ↦ (orderedDigonChain m).Adj y z)).map
      ⟨fun p : Fin m × Fin m ↦ (p.1, y, p.2), fun p₁ p₂ h ↦ by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 h.2.2⟩
  have hdisj : Set.PairwiseDisjoint ↑(univ : Finset (Fin m)) B := by
    intro y₁ _ y₂ _ hne
    refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ hne ?_
    obtain ⟨_, _, rfl⟩ := mem_map.mp ht₁
    obtain ⟨_, _, heq⟩ := mem_map.mp ht₂
    exact (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
  have hEq : (univ.filter fun t : Fin m × Fin m × Fin m ↦
      (orderedDigonChain m).Adj t.2.1 t.1 ∧ (orderedDigonChain m).Adj t.2.1 t.2.2) =
      univ.biUnion B := by
    ext ⟨x, y, z⟩
    constructor
    · intro ht
      obtain ⟨hyx, hyz⟩ := (mem_filter.mp ht).2
      exact mem_biUnion.mpr ⟨y, mem_univ y, mem_map.mpr ⟨(x, z),
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ x, hyx⟩,
          mem_filter.mpr ⟨mem_univ z, hyz⟩⟩, rfl⟩⟩
    · intro ht
      obtain ⟨y', _, hy'⟩ := mem_biUnion.mp ht
      obtain ⟨⟨x', z'⟩, hprod, heq⟩ := mem_map.mp hy'
      obtain ⟨hx', hz'⟩ := mem_product.mp hprod
      change (x', y', z') = (x, y, z) at heq
      rcases Prod.mk.inj heq with ⟨rfl, hyz_eq⟩
      rcases Prod.mk.inj hyz_eq with ⟨rfl, rfl⟩
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx').2, (mem_filter.mp hz').2⟩
  rw [hEq, card_biUnion hdisj]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [card_map, card_product, ← (orderedDigonChain m).outDegree_eq_card_filter, sq]

/-- Exact triple count formula `3 * (digonChainPalette m).tripleCount = m ^ 3 - m`. -/
theorem three_mul_tripleCount_digonChainPalette (m : ℕ) :
    3 * (digonChainPalette m).tripleCount = m ^ 3 - m := by
  rw [tripleCount_digonChainPalette, sum_sq_outDegree_orderedDigonChain]

/-- For every `1 ≤ m`, `digonChainPalette m` achieves the extremal palette density
`1 / 3 - 1 / (3 * m ^ 2)`. -/
theorem density_digonChainPalette {m : ℕ} (hm : 1 ≤ m) :
    (digonChainPalette m).density = 1 / 3 - 1 / (3 * (m : ℝ) ^ 2) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Palette.density_def, Fintype.card_fin, tripleCount_digonChainPalette]
  have hsum := sum_sq_outDegree_orderedDigonChain_real m
  have hcast : ((∑ y : Fin m, (orderedDigonChain m).outDegree y ^ 2 : ℕ) : ℝ) =
      ((m : ℝ) ^ 3 - (m : ℝ)) / 3 := by
    push_cast
    exact hsum
  rw [hcast]
  field_simp [hm0]

end ExtremalPalette

end Papers.arxiv_2609_05042
