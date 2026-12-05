module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoqing Wang, "The universal zero-sum
   invariant and weighted zero-sum for infinite abelian groups II", arXiv:2607.02132 (v1),
   https://arxiv.org/abs/2607.02132v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02132.MinimalSets

import PaperLib.GroupTheory.FiniteAbelian.Olson
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.FinCases

/-!
# Positive Minimality Cases for $\mathcal{A}(G)$

Proves the boundary isolation lemmas (`|W| = 1` and `|W| = D(G)`) together with the minimality
of $\mathcal{A}(G)$ with respect to Davenport's constant $\mathrm{D}(G)$ for
$\mathbb{Z}/4\mathbb{Z}$, $\mathbb{Z}/5\mathbb{Z}$, and elementary abelian $2$-groups
$(\mathbb{Z}/2\mathbb{Z})^r$ ($r \ge 1$), supporting Theorem A and Theorem 3.6 of Guoqing Wang,
*The universal zero-sum invariant and weighted zero-sum for infinite abelian groups II*
(`arXiv:2607.02132v1`). All declarations live strictly inside `namespace Papers.arxiv_2607_02132`
under standard Lean axioms.

## Main declarations

* `exists_isolating_of_card_eq_one`: isolating sequence for any length-$1$ atom $\{0\}$.
* `exists_isolating_of_card_eq_davenport`: isolating sequence for any atom of length
  $\mathrm{D}(G)$.
* `isMinimalDavenportSet_zmod_four`: $\mathcal{A}(\mathbb{Z}/4\mathbb{Z})$ is minimal.
* `isMinimalDavenportSet_zmod_five`: $\mathcal{A}(\mathbb{Z}/5\mathbb{Z})$ is minimal.
* `isMinimalDavenportSet_pi_zmod_two`: $\mathcal{A}((\mathbb{Z}/2\mathbb{Z})^r)$ is minimal
  for all $r \ge 1$.

## Source correspondence

`UniversalZeroSumInvariantII.tex` (`arXiv:2607.02132v1`, Section 1):
* Sufficiency direction of Theorem A — `isMinimalDavenportSet_zmod_four`,
  `isMinimalDavenportSet_zmod_five`, `isMinimalDavenportSet_pi_zmod_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02132

open AddCommGroup

section BoundaryIsolation

/-- Every minimal zero-sum sequence of cardinality $1$ (namely $\{0\}$) admits an isolating
sequence of cardinality $\mathrm{D}(G)$. -/
theorem exists_isolating_of_card_eq_one {G : Type*} [AddCommGroup G] [Finite G]
    {W : Multiset G} (hW : W ∈ minimalZeroSumSequences G) (hcard : W.card = 1) :
    ∃ T : Multiset G, T.card = davenportConstant G ∧ W ≤ T ∧
      ∀ U ≤ T, U ∈ minimalZeroSumSequences G → U = W := by
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hcard
  obtain rfl : a = 0 := isMinimalZeroSum_singleton_iff.mp (mem_minimalZeroSumSequences.mp hW)
  obtain ⟨g, hg⟩ := exists_isZeroSumFree_davenportConstant_sub_one G
  refine ⟨(0 : G) ::ₘ ofFn g, ?_, Multiset.singleton_le.mpr (Multiset.mem_cons_self 0 _),
    fun U hUT hUmin ↦ ?_⟩
  · have hpos := davenportConstant_pos G
    simp only [Multiset.card_cons, card_ofFn]; omega
  · by_cases h0 : (0 : G) ∈ U
    · exact ((mem_minimalZeroSumSequences.mp hUmin).eq_of_le (Multiset.singleton_le.mpr h0)
        (Multiset.singleton_ne_zero 0) (by simp)).symm
    · exact absurd (mem_minimalZeroSumSequences.mp hUmin)
        (fun h ↦ not_isZeroSumFreeSeq_iff_exists_minimalZeroSum.mpr
          ⟨U, (Multiset.le_cons_of_notMem h0).mp hUT, h⟩ (isZeroSumFreeSeq_ofFn_iff.mpr hg))

/-- Every minimal zero-sum sequence of cardinality $\mathrm{D}(G)$ is isolated by itself. -/
theorem exists_isolating_of_card_eq_davenport {G : Type*} [AddCommGroup G]
    {W : Multiset G} (hW : W ∈ minimalZeroSumSequences G)
    (hcard : W.card = davenportConstant G) :
    ∃ T : Multiset G, T.card = davenportConstant G ∧ W ≤ T ∧
      ∀ U ≤ T, U ∈ minimalZeroSumSequences G → U = W :=
  ⟨W, hcard, le_rfl, fun _ hUW hUmin ↦
    (mem_minimalZeroSumSequences.mp hW).eq_of_le hUW
      (mem_minimalZeroSumSequences.mp hUmin).ne_zero
      (mem_minimalZeroSumSequences.mp hUmin).sum_eq_zero⟩

end BoundaryIsolation

section PositiveGroups

private lemma exists_isolating_cons_replicate {G : Type*} [AddCommGroup G] {x y : G} {k M : ℕ}
    (hkM : k ≤ M) (hfree : ∀ m : ℕ, 1 ≤ m → m ≤ M → m • y ≠ 0)
    (huniq : ∀ m : ℕ, m ≤ M → x + m • y = 0 → m = k) :
    ∃ T : Multiset G, T.card = M + 1 ∧ (x ::ₘ Multiset.replicate k y) ≤ T ∧
      ∀ U ≤ T, U ∈ minimalZeroSumSequences G → U = x ::ₘ Multiset.replicate k y := by
  refine ⟨x ::ₘ Multiset.replicate M y, by simp,
    Multiset.cons_le_cons x ((Multiset.replicate_le_replicate y).mpr hkM), fun U hUT hUmin ↦ ?_⟩
  have hU := mem_minimalZeroSumSequences.mp hUmin
  by_cases hxU : x ∈ U
  · obtain ⟨U', rfl⟩ := Multiset.exists_cons_of_mem hxU
    have hU'le : U' ≤ Multiset.replicate M y := (Multiset.cons_le_cons_iff x).mp hUT
    have hU'rep : U' = Multiset.replicate U'.card y :=
      Multiset.eq_replicate.mpr ⟨rfl, fun z hz ↦ Multiset.eq_of_mem_replicate
        (Multiset.mem_of_le hU'le hz)⟩
    have hmM : U'.card ≤ M := by simpa using Multiset.card_le_card hU'le
    have hsum : x + U'.card • y = 0 := by
      have h0 := hU.sum_eq_zero; rw [hU'rep] at h0; simpa using h0
    rw [hU'rep, huniq U'.card hmM hsum]
  · have hUle : U ≤ Multiset.replicate M y := (Multiset.le_cons_of_notMem hxU).mp hUT
    have hUrep : U = Multiset.replicate U.card y :=
      Multiset.eq_replicate.mpr ⟨rfl, fun z hz ↦ Multiset.eq_of_mem_replicate
        (Multiset.mem_of_le hUle hz)⟩
    have hsum : U.card • y = 0 := by
      have h0 := hU.sum_eq_zero; rw [hUrep] at h0; simpa using h0
    exact (hfree U.card hU.card_pos (by simpa using Multiset.card_le_card hUle) hsum).elim

private lemma zmod_four_two_elem_classify :
    ∀ a b : ZMod 4, a ≠ 0 → b ≠ 0 → a + b = 0 →
      (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2) := by
  decide

private lemma zmod_four_three_elem_classify :
    ∀ a b c : ZMod 4, a ≠ 0 → b ≠ 0 → c ≠ 0 → a + b + c = 0 →
      (a = 2 ∧ b = 1 ∧ c = 1) ∨ (a = 1 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 2) ∨
      (a = 2 ∧ b = 3 ∧ c = 3) ∨ (a = 3 ∧ b = 2 ∧ c = 3) ∨ (a = 3 ∧ b = 3 ∧ c = 2) := by
  have hc4 : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  intro a b c h1 h2 h3 h4
  rcases hc4 a with rfl | rfl | rfl | rfl <;>
    rcases hc4 b with rfl | rfl | rfl | rfl <;>
    rcases hc4 c with rfl | rfl | rfl | rfl <;>
    first | decide | exact absurd h1 (by decide) | exact absurd h2 (by decide) |
      exact absurd h3 (by decide) | exact absurd h4 (by decide)

private lemma zmod_four_replicate_unit_ne_zero {y : ZMod 4} (hy : y = 1 ∨ y = 3)
    {m : ℕ} (hm1 : 1 ≤ m) (hm3 : m ≤ 3) : m • y ≠ 0 := by
  rcases hy with rfl | rfl <;>
    (rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl <;> decide)

private lemma ofFn_two_eq {α : Type*} (w : Fin 2 → α) : ofFn w = w 0 ::ₘ {w 1} := by
  rw [ofFn_succ, ofFn_one]; rfl

private lemma ofFn_three_eq {α : Type*} (w : Fin 3 → α) : ofFn w = w 0 ::ₘ w 1 ::ₘ {w 2} := by
  rw [ofFn_succ, ofFn_succ, ofFn_one]; rfl

private lemma pair_le_ofFn_three {α : Type*} (w : Fin 3 → α) {i j : Fin 3} (hij : i ≠ j) :
    ({w i, w j} : Multiset α) ≤ ofFn w := by
  rw [le_ofFn_iff]
  refine ⟨{i, j}, ?_⟩
  have hval : ({i, j} : Finset (Fin 3)).val = i ::ₘ {j} :=
    Finset.insert_val_of_notMem (by simpa using hij)
  rw [hval, Multiset.map_cons, Multiset.map_singleton]; rfl

/-- Minimality of $\mathcal{A}(\mathbb{Z}/4\mathbb{Z})$ with respect to
$\mathrm{D}(\mathbb{Z}/4\mathbb{Z}) = 4$. -/
theorem isMinimalDavenportSet_zmod_four :
    IsMinimalDavenportSet (ZMod 4) (minimalZeroSumSequences (ZMod 4)) := by
  rw [isMinimalDavenportSet_minimalZeroSumSequences_iff_exists_isolating]
  intro W hW
  have hWmin := mem_minimalZeroSumSequences.mp hW
  have hWpos : 1 ≤ W.card := hWmin.card_pos
  have hWle : W.card ≤ 4 := by
    simpa [davenportConstant_zmod] using hWmin.card_le_davenportConstant
  rcases (by omega : W.card = 1 ∨ W.card = 2 ∨ W.card = 3 ∨ W.card = 4) with
    hc1 | hc2 | hc3 | hc4
  · exact exists_isolating_of_card_eq_one hW hc1
  · rw [davenportConstant_zmod]
    have h0W : (0 : ZMod 4) ∉ W := hWmin.zero_not_mem_of_one_lt_card (by omega)
    obtain ⟨w, rfl⟩ := exists_ofFn_eq_of_card_eq hc2
    have hcls := zmod_four_two_elem_classify (w 0) (w 1) (fun h ↦ h0W (mem_ofFn.mpr ⟨0, h⟩))
      (fun h ↦ h0W (mem_ofFn.mpr ⟨1, h⟩)) (by simpa [Fin.sum_univ_two] using hWmin.sum_eq_zero)
    rcases hcls with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hW_eq : ofFn w = (3 : ZMod 4) ::ₘ Multiset.replicate 1 1 := by
        rw [ofFn_two_eq, ha, hb]; exact Multiset.cons_swap 1 3 0
      rw [hW_eq]
      exact exists_isolating_cons_replicate (M := 3) (k := 1) (by omega)
        (fun m hm1 hm3 ↦ zmod_four_replicate_unit_ne_zero (Or.inl rfl) hm1 hm3)
        fun m hm3 hsum ↦ by
          rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
            first | rfl | exact absurd hsum (by decide)
    · have hW_eq : ofFn w = (3 : ZMod 4) ::ₘ Multiset.replicate 1 1 := by
        rw [ofFn_two_eq, ha, hb]; rfl
      rw [hW_eq]
      exact exists_isolating_cons_replicate (M := 3) (k := 1) (by omega)
        (fun m hm1 hm3 ↦ zmod_four_replicate_unit_ne_zero (Or.inl rfl) hm1 hm3)
        fun m hm3 hsum ↦ by
          rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
            first | rfl | exact absurd hsum (by decide)
    · have hW_eq : ofFn w = Multiset.replicate 2 (2 : ZMod 4) := by
        rw [ofFn_two_eq, ha, hb]; rfl
      rw [hW_eq]
      refine ⟨(1 : ZMod 4) ::ₘ Multiset.replicate 3 2, by simp,
        ((Multiset.replicate_le_replicate (2 : ZMod 4)).mpr (by omega)).trans
          (Multiset.le_cons_self _ 1), fun U hUT hUmin ↦ ?_⟩
      have hU := mem_minimalZeroSumSequences.mp hUmin
      by_cases h1 : (1 : ZMod 4) ∈ U
      · obtain ⟨U', rfl⟩ := Multiset.exists_cons_of_mem h1
        have hU'le : U' ≤ Multiset.replicate 3 (2 : ZMod 4) :=
          (Multiset.cons_le_cons_iff 1).mp hUT
        have hU'rep : U' = Multiset.replicate U'.card (2 : ZMod 4) :=
          Multiset.eq_replicate.mpr ⟨rfl, fun z hz ↦ Multiset.eq_of_mem_replicate
            (Multiset.mem_of_le hU'le hz)⟩
        have hm3 : U'.card ≤ 3 := by simpa using Multiset.card_le_card hU'le
        have hsum' : (1 : ZMod 4) + U'.card • (2 : ZMod 4) = 0 := by
          have h0 := hU.sum_eq_zero; rw [hU'rep] at h0; simpa using h0
        exfalso
        rcases (by omega : U'.card = 0 ∨ U'.card = 1 ∨ U'.card = 2 ∨ U'.card = 3) with
          hc | hc | hc | hc <;> rw [hc] at hsum' <;> exact absurd hsum' (by decide)
      · have hUle : U ≤ Multiset.replicate 3 (2 : ZMod 4) :=
          (Multiset.le_cons_of_notMem h1).mp hUT
        have hUrep : U = Multiset.replicate U.card (2 : ZMod 4) :=
          Multiset.eq_replicate.mpr ⟨rfl, fun z hz ↦ Multiset.eq_of_mem_replicate
            (Multiset.mem_of_le hUle hz)⟩
        have hm1 : 1 ≤ U.card := hU.card_pos
        have hm3 : U.card ≤ 3 := by simpa using Multiset.card_le_card hUle
        have hsum' : U.card • (2 : ZMod 4) = 0 := by
          have h0 := hU.sum_eq_zero; rw [hUrep] at h0; simpa using h0
        have hm2 : U.card = 2 := by
          rcases (by omega : U.card = 1 ∨ U.card = 2 ∨ U.card = 3) with hc | hc | hc
          · rw [hc] at hsum'; exact absurd hsum' (by decide)
          · exact hc
          · rw [hc] at hsum'; exact absurd hsum' (by decide)
        rw [hUrep, hm2]
  · rw [davenportConstant_zmod]
    have h0W : (0 : ZMod 4) ∉ W := hWmin.zero_not_mem_of_one_lt_card (by omega)
    obtain ⟨w, rfl⟩ := exists_ofFn_eq_of_card_eq hc3
    have hcls := zmod_four_three_elem_classify (w 0) (w 1) (w 2)
      (fun h ↦ h0W (mem_ofFn.mpr ⟨0, h⟩)) (fun h ↦ h0W (mem_ofFn.mpr ⟨1, h⟩))
      (fun h ↦ h0W (mem_ofFn.mpr ⟨2, h⟩))
      (by simpa [Fin.sum_univ_three, add_assoc] using hWmin.sum_eq_zero)
    have hW_eq : ofFn w = (2 : ZMod 4) ::ₘ Multiset.replicate 2 1 ∨
        ofFn w = (2 : ZMod 4) ::ₘ Multiset.replicate 2 3 := by
      rcases hcls with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
        ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
      · exact Or.inl (by rw [ofFn_three_eq, h0, h1, h2]; rfl)
      · exact Or.inl (by rw [ofFn_three_eq, h0, h1, h2, Multiset.cons_swap]; rfl)
      · exact Or.inl (by
          rw [ofFn_three_eq, h0, h1, h2]
          exact Multiset.ext.mpr fun z ↦ by
            simp only [Multiset.count_cons, Multiset.count_singleton, Multiset.count_replicate]
            fin_cases z <;> decide)
      · exact Or.inr (by rw [ofFn_three_eq, h0, h1, h2]; rfl)
      · exact Or.inr (by rw [ofFn_three_eq, h0, h1, h2, Multiset.cons_swap]; rfl)
      · exact Or.inr (by
          rw [ofFn_three_eq, h0, h1, h2]
          exact Multiset.ext.mpr fun z ↦ by
            simp only [Multiset.count_cons, Multiset.count_singleton, Multiset.count_replicate]
            fin_cases z <;> decide)
    rcases hW_eq with hW1 | hW3
    · rw [hW1]
      exact exists_isolating_cons_replicate (M := 3) (k := 2) (by omega)
        (fun m hm1 hm3 ↦ zmod_four_replicate_unit_ne_zero (Or.inl rfl) hm1 hm3)
        fun m hm3 hsum ↦ by
          rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
            first | rfl | exact absurd hsum (by decide)
    · rw [hW3]
      exact exists_isolating_cons_replicate (M := 3) (k := 2) (by omega)
        (fun m hm1 hm3 ↦ zmod_four_replicate_unit_ne_zero (Or.inr rfl) hm1 hm3)
        fun m hm3 hsum ↦ by
          rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
            first | rfl | exact absurd hsum (by decide)
  · exact exists_isolating_of_card_eq_davenport hW (by simpa [davenportConstant_zmod] using hc4)

private lemma zmod_five_cube_mul : ∀ a : ZMod 5, a ≠ 0 → a ^ 3 * a = 1 := by decide

private lemma zmod_five_mul_cube : ∀ a : ZMod 5, a ≠ 0 → a * a ^ 3 = 1 := by decide

private def zmodFiveMulEquiv (a : ZMod 5) (ha : a ≠ 0) : ZMod 5 ≃+ ZMod 5 where
  toFun x := a * x
  invFun x := a ^ 3 * x
  left_inv x := by dsimp only; rw [← mul_assoc, zmod_five_cube_mul a ha, one_mul]
  right_inv x := by dsimp only; rw [← mul_assoc, zmod_five_mul_cube a ha, one_mul]
  map_add' x y := mul_add a x y

private lemma zmod_five_two_elem_classify :
    ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 → a ≠ 4 → b ≠ 4 → a + b = 4 →
      (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨ (a = 2 ∧ b = 2) := by
  decide

private lemma zmod_five_three_elem_classify :
    ∀ a b c : ZMod 5, a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ 4 → b ≠ 4 → c ≠ 4 → a + b + c = 4 →
      a + b ≠ 4 → a + c ≠ 4 → b + c ≠ 4 → a + b ≠ 0 → a + c ≠ 0 → b + c ≠ 0 →
      (a = 3 ∧ b = 3 ∧ c = 3) ∨ (a = 2 ∧ b = 1 ∧ c = 1) ∨
      (a = 1 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 1 ∧ c = 2) := by
  decide

private lemma exists_isolating_cons_replicate_zmod_five {x y : ZMod 5} {k : ℕ}
    (hy : y ≠ 0) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hsum : x + k • y = 0) :
    ∃ T : Multiset (ZMod 5), T.card = 5 ∧ (x ::ₘ Multiset.replicate k y) ≤ T ∧
      ∀ U ≤ T, U ∈ minimalZeroSumSequences (ZMod 5) →
        U = x ::ₘ Multiset.replicate k y := by
  have hyinv : y * y ^ 3 = 1 := zmod_five_mul_cube y hy
  refine exists_isolating_cons_replicate (M := 4) (k := k) (by omega) ?_ ?_
  · intro m hm1 hm4 h0
    rw [nsmul_eq_mul] at h0
    have hm0 : (m : ZMod 5) = 0 := by
      calc (m : ZMod 5) = (m : ZMod 5) * (y * y ^ 3) := by rw [hyinv, mul_one]
        _ = ((m : ZMod 5) * y) * y ^ 3 := by rw [mul_assoc]
        _ = 0 := by rw [h0, zero_mul]
    have hdvd : 5 ∣ m := (ZMod.natCast_eq_zero_iff m 5).mp hm0
    have := Nat.le_of_dvd hm1 hdvd
    omega
  · intro m hm4 h0
    have heq_mul : (m : ZMod 5) * y = (k : ZMod 5) * y := by
      simpa [nsmul_eq_mul] using add_left_cancel (h0.trans hsum.symm)
    have hmk : (m : ZMod 5) = (k : ZMod 5) := by
      calc (m : ZMod 5) = ((m : ZMod 5) * y) * y ^ 3 := by rw [mul_assoc, hyinv, mul_one]
        _ = ((k : ZMod 5) * y) * y ^ 3 := by rw [heq_mul]
        _ = (k : ZMod 5) := by rw [mul_assoc, hyinv, mul_one]
    have hval := congrArg ZMod.val hmk
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at hval
    exact hval

/-- Minimality of $\mathcal{A}(\mathbb{Z}/5\mathbb{Z})$ with respect to
$\mathrm{D}(\mathbb{Z}/5\mathbb{Z}) = 5$. -/
theorem isMinimalDavenportSet_zmod_five :
    IsMinimalDavenportSet (ZMod 5) (minimalZeroSumSequences (ZMod 5)) := by
  rw [isMinimalDavenportSet_minimalZeroSumSequences_iff_exists_isolating]
  intro W hW
  have hWmin := mem_minimalZeroSumSequences.mp hW
  have hWpos : 1 ≤ W.card := hWmin.card_pos
  have hWle : W.card ≤ 5 := by
    simpa [davenportConstant_zmod] using hWmin.card_le_davenportConstant
  rcases (by omega : W.card = 1 ∨ W.card = 5 ∨ (2 ≤ W.card ∧ W.card ≤ 4)) with
    hc1 | hc5 | ⟨hc2, hc4⟩
  · exact exists_isolating_of_card_eq_one hW hc1
  · exact exists_isolating_of_card_eq_davenport hW (by simpa [davenportConstant_zmod] using hc5)
  · obtain ⟨a, haW⟩ := Multiset.exists_mem_of_ne_zero hWmin.ne_zero
    have ha0 : a ≠ 0 := fun h0 ↦ hWmin.zero_not_mem_of_one_lt_card (by omega) (h0 ▸ haW)
    let e := zmodFiveMulEquiv a ha0
    let W' : Multiset (ZMod 5) := W.map e.symm
    have hW'min : IsMinimalZeroSum W' := (isMinimalZeroSum_map_addEquiv_iff e.symm).mpr hWmin
    have h1W' : (1 : ZMod 5) ∈ W' :=
      Multiset.mem_map.mpr ⟨a, haW, zmod_five_cube_mul a ha0⟩
    obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem h1W'
    have hRcard : R.card = W.card - 1 := by
      have h1 := congrArg Multiset.card hR
      simp only [W', Multiset.card_map, Multiset.card_cons] at h1; omega
    have h0R : (0 : ZMod 5) ∉ R := fun h0 ↦
      hW'min.zero_not_mem_of_one_lt_card (by simpa [W'] using (by omega : 1 < W.card))
        (hR ▸ Multiset.mem_cons_of_mem h0)
    have hRsum : R.sum = 4 := by
      have h0 : 1 + R.sum = 0 := by simpa [hR] using hW'min.sum_eq_zero
      have h4 : (1 : ZMod 5) + 4 = 0 := by decide
      calc R.sum = (1 + R.sum) + 4 := by rw [add_comm 1 R.sum, add_assoc, h4, add_zero]
        _ = 4 := by rw [h0, zero_add]
    have hform : ∃ x y : ZMod 5, ∃ k : ℕ, y ≠ 0 ∧ 1 ≤ k ∧ k ≤ 3 ∧ x + k • y = 0 ∧
        W' = x ::ₘ Multiset.replicate k y := by
      rcases (by omega : R.card = 1 ∨ R.card = 2 ∨ R.card = 3) with hr1 | hr2 | hr3
      · obtain ⟨x, rfl⟩ := Multiset.card_eq_one.mp hr1
        have hx : x = 4 := by simpa using hRsum
        refine ⟨4, 1, 1, by decide, le_rfl, by omega, by decide, ?_⟩
        rw [hR, hx]; exact Multiset.cons_swap 1 4 0
      · obtain ⟨r, hr⟩ := exists_ofFn_eq_of_card_eq hr2
        have hne4 (i : Fin 2) : r i ≠ 4 := fun h4 ↦ by
          have hsub : ({1, 4} : Multiset (ZMod 5)) ≤ W' := by
            rw [hR, ← hr]
            exact Multiset.cons_le_cons 1 (Multiset.singleton_le.mpr (mem_ofFn.mpr ⟨i, h4⟩))
          have hcard := congrArg Multiset.card (hW'min.eq_of_le hsub (by simp) (by decide))
          simp [hR, ← hr, card_ofFn] at hcard
        have hsum : r 0 + r 1 = 4 := by
          have := hRsum; rw [← hr, sum_ofFn, Fin.sum_univ_two] at this; exact this
        rcases zmod_five_two_elem_classify (r 0) (r 1)
          (fun h ↦ h0R (hr ▸ mem_ofFn.mpr ⟨0, h⟩)) (fun h ↦ h0R (hr ▸ mem_ofFn.mpr ⟨1, h⟩))
          (hne4 0) (hne4 1) hsum with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
        · refine ⟨3, 1, 2, by decide, by omega, by omega, by decide, ?_⟩
          rw [hR, ← hr, ofFn_two_eq, h0, h1]
          exact Multiset.ext.mpr fun z ↦ by
            simp only [Multiset.count_cons, Multiset.count_singleton, Multiset.count_replicate]
            fin_cases z <;> decide
        · refine ⟨3, 1, 2, by decide, by omega, by omega, by decide, ?_⟩
          rw [hR, ← hr, ofFn_two_eq, h0, h1]
          exact Multiset.ext.mpr fun z ↦ by
            simp only [Multiset.count_cons, Multiset.count_singleton, Multiset.count_replicate]
            fin_cases z <;> decide
        · refine ⟨1, 2, 2, by decide, by omega, by omega, by decide, ?_⟩
          rw [hR, ← hr, ofFn_two_eq, h0, h1]; rfl
      · obtain ⟨r, hr⟩ := exists_ofFn_eq_of_card_eq hr3
        have hne4 (i : Fin 3) : r i ≠ 4 := fun h4 ↦ by
          have hsub : ({1, 4} : Multiset (ZMod 5)) ≤ W' := by
            rw [hR, ← hr]
            exact Multiset.cons_le_cons 1 (Multiset.singleton_le.mpr (mem_ofFn.mpr ⟨i, h4⟩))
          have hcard := congrArg Multiset.card (hW'min.eq_of_le hsub (by simp) (by decide))
          simp [hR, ← hr, card_ofFn] at hcard
        have hpair4 (i j : Fin 3) (hij : i ≠ j) : r i + r j ≠ 4 := fun hp ↦ by
          have hsub : (1 : ZMod 5) ::ₘ {r i, r j} ≤ W' := by
            rw [hR, ← hr]
            exact Multiset.cons_le_cons 1 (pair_le_ofFn_three r hij)
          have hcard := congrArg Multiset.card (hW'min.eq_of_le hsub (by simp) (by
            have : (1 : ZMod 5) + (r i + r j) = 0 := by rw [hp]; decide
            simpa [add_assoc] using this))
          simp [hR, ← hr, card_ofFn] at hcard
        have hpair0 (i j : Fin 3) (hij : i ≠ j) : r i + r j ≠ 0 := fun hp ↦ by
          have hsub : ({r i, r j} : Multiset (ZMod 5)) ≤ W' := by
            rw [hR, ← hr]
            exact (pair_le_ofFn_three r hij).trans (Multiset.le_cons_self _ 1)
          have hcard := congrArg Multiset.card (hW'min.eq_of_le hsub (by simp) (by simpa using hp))
          simp [hR, ← hr, card_ofFn] at hcard
        have hcls := zmod_five_three_elem_classify (r 0) (r 1) (r 2)
          (fun h ↦ h0R (hr ▸ mem_ofFn.mpr ⟨0, h⟩)) (fun h ↦ h0R (hr ▸ mem_ofFn.mpr ⟨1, h⟩))
          (fun h ↦ h0R (hr ▸ mem_ofFn.mpr ⟨2, h⟩)) (hne4 0) (hne4 1) (hne4 2)
          (by have := hRsum; rw [← hr, sum_ofFn, Fin.sum_univ_three] at this; simpa [add_assoc])
          (hpair4 0 1 (by decide)) (hpair4 0 2 (by decide)) (hpair4 1 2 (by decide))
          (hpair0 0 1 (by decide)) (hpair0 0 2 (by decide)) (hpair0 1 2 (by decide))
        rcases hcls with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
        · refine ⟨1, 3, 3, by decide, by omega, by omega, by decide, ?_⟩
          rw [hR, ← hr, ofFn_three_eq, h0, h1, h2]; rfl
        · refine ⟨2, 1, 3, by decide, by omega, by omega, by decide, ?_⟩
          rw [hR, ← hr, ofFn_three_eq, h0, h1, h2]
          exact Multiset.ext.mpr fun z ↦ by
            simp only [Multiset.count_cons, Multiset.count_singleton, Multiset.count_replicate]
            fin_cases z <;> decide
        · refine ⟨2, 1, 3, by decide, by omega, by omega, by decide, ?_⟩
          rw [hR, ← hr, ofFn_three_eq, h0, h1, h2]
          exact Multiset.ext.mpr fun z ↦ by
            simp only [Multiset.count_cons, Multiset.count_singleton, Multiset.count_replicate]
            fin_cases z <;> decide
        · refine ⟨2, 1, 3, by decide, by omega, by omega, by decide, ?_⟩
          rw [hR, ← hr, ofFn_three_eq, h0, h1, h2]
          exact Multiset.ext.mpr fun z ↦ by
            simp only [Multiset.count_cons, Multiset.count_singleton, Multiset.count_replicate]
            fin_cases z <;> decide
    obtain ⟨x, y, k, hy, hk1, hk3, hxy_sum, hW'eq⟩ := hform
    have hW_eq : W = (e x) ::ₘ Multiset.replicate k (e y) := by
      have hmap : W'.map e = W := by rw [Multiset.map_map, e.self_comp_symm, Multiset.map_id]
      rw [← hmap, hW'eq, Multiset.map_cons, Multiset.map_replicate]
    rw [davenportConstant_zmod, hW_eq]
    exact exists_isolating_cons_replicate_zmod_five
      (fun h ↦ hy (e.injective (h.trans (map_zero e).symm))) hk1 hk3
      (by rw [← map_nsmul, ← map_add, hxy_sum, map_zero])

private lemma davenportConstant_pi_zmod_two (r : ℕ) :
    davenportConstant (Fin r → ZMod 2) = r + 1 := by
  let eqv : (Fin r → ZMod 2) ≃+ (Fin r → ZMod (2 ^ 1)) :=
    AddEquiv.piCongrRight fun _ ↦ (ZMod.ringEquivCongr (pow_one 2).symm).toAddEquiv
  rw [davenportConstant_congr eqv, davenportConstant_pi_zmod_prime_pow Nat.prime_two]
  simp [add_comm]

private lemma zmod_two_eq_zero_or_one : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

private lemma pi_zmod_two_eq_of_add_eq_zero {r : ℕ} {a b : Fin r → ZMod 2}
    (h : a + b = 0) : b = a := by
  ext i
  have hi := congrFun h i
  rcases zmod_two_eq_zero_or_one (a i) with ha | ha <;>
    rcases zmod_two_eq_zero_or_one (b i) with hb | hb <;> simp_all

private lemma ofFn_succ_last {α : Type*} {m : ℕ} (w : Fin (m + 1) → α) :
    ofFn w = w (Fin.last m) ::ₘ ofFn (fun i : Fin m ↦ w i.castSucc) := by
  rw [ofFn_eq_univ_val_map, ofFn_eq_univ_val_map]
  have huniv : (Finset.univ : Finset (Fin (m + 1))) =
      insert (Fin.last m) (Finset.univ.map Fin.castSuccEmb) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, true_and, true_iff]
    exact Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i
  have hnotMem : Fin.last m ∉ Finset.univ.map Fin.castSuccEmb := by
    simp [Fin.ne_of_lt (Fin.castSucc_lt_last _)]
  rw [huniv, Finset.insert_val_of_notMem hnotMem, Multiset.map_cons, Finset.map_val,
    Multiset.map_map]; rfl

/-- Minimality of $\mathcal{A}((\mathbb{Z}/2\mathbb{Z})^r)$ for every $r \ge 1$ with respect to
$\mathrm{D}((\mathbb{Z}/2\mathbb{Z})^r) = r + 1$. -/
theorem isMinimalDavenportSet_pi_zmod_two :
    ∀ r : ℕ, 1 ≤ r →
      IsMinimalDavenportSet (Fin r → ZMod 2) (minimalZeroSumSequences (Fin r → ZMod 2)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro r _
  rw [isMinimalDavenportSet_minimalZeroSumSequences_iff_exists_isolating]
  intro W hW
  have hWmin := mem_minimalZeroSumSequences.mp hW
  have hWpos : 1 ≤ W.card := hWmin.card_pos
  have hWle : W.card ≤ r + 1 := by
    simpa [davenportConstant_pi_zmod_two r] using hWmin.card_le_davenportConstant
  rcases eq_or_lt_of_le hWpos with hc1 | hc2
  · exact exists_isolating_of_card_eq_one hW hc1.symm
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, W.card = m + 1 := ⟨W.card - 1, by omega⟩
    have hm_le : m ≤ r := by omega
    obtain ⟨w, rfl⟩ := exists_ofFn_eq_of_card_eq hm
    let v : Fin m → (Fin r → ZMod 2) := fun i ↦ w i.castSucc
    have hv_sum : w (Fin.last m) = ∑ i : Fin m, v i := by
      apply pi_zmod_two_eq_of_add_eq_zero
      rw [← Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦ w i), ← sum_ofFn]
      exact hWmin.sum_eq_zero
    have hv_lin : LinearIndependent (ZMod 2) v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      let S : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ c j ≠ 0
      have hS_sum : ∑ j ∈ S, v j = 0 := by
        rw [← hc, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases zmod_two_eq_zero_or_one (c j) with h0 | h1 <;> simp [*]
      by_contra hci
      have hSne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩⟩
      let U : Multiset (Fin r → ZMod 2) := S.val.map v
      have hUle : U ≤ ofFn w := by
        rw [ofFn_succ_last]; refine le_trans ?_ (Multiset.le_cons_self _ _)
        rw [le_ofFn_iff]; exact ⟨S, rfl⟩
      have heq := hWmin.eq_of_le hUle (by simpa [U, Finset.val_eq_zero] using hSne.ne_empty)
        (by simpa [U] using hS_sum)
      have hcard_lt : U.card < (ofFn w).card := by
        have h2 : S.card ≤ m := (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
        simp only [U, Multiset.card_map, Finset.card_val, card_ofFn]; omega
      rw [heq] at hcard_lt; exact lt_irrefl _ hcard_lt
    let s : Set (Fin r → ZMod 2) := Set.range v
    have hs : LinearIndepOn (ZMod 2) id s := hv_lin.linearIndepOn_id
    let I : Set (Fin r → ZMod 2) := hs.extend (Set.subset_univ s)
    let b := Module.Basis.extend hs
    let _instFinI : Fintype I := Fintype.ofFinite I
    have hIcard : I.toFinset.card = r := by
      have h1 : I.toFinset.card = Fintype.card I := Set.toFinset_card I
      have h2 : Module.finrank (ZMod 2) (Fin r → ZMod 2) = Fintype.card I :=
        Module.finrank_eq_card_basis b
      have h3 : Module.finrank (ZMod 2) (Fin r → ZMod 2) = r := Module.finrank_fin_fun (ZMod 2)
      omega
    have hs_sub : s.toFinset ⊆ I.toFinset :=
      Set.toFinset_subset_toFinset.mpr (Module.Basis.subset_extend hs)
    have hs_fin : s.toFinset = Finset.univ.image v := by ext x; simp [s]
    have hs_card : s.toFinset.card = m := by
      rw [hs_fin, Finset.card_image_of_injective _ hv_lin.injective, Finset.card_fin]
    have hs_val : s.toFinset.val = ofFn v := by
      rw [hs_fin, Finset.image_val_of_injOn hv_lin.injective.injOn, ofFn_eq_univ_val_map]
    let J : Finset (Fin r → ZMod 2) := I.toFinset \ s.toFinset
    let T : Multiset (Fin r → ZMod 2) := ofFn w + J.val
    have hTcard : T.card = davenportConstant (Fin r → ZMod 2) := by
      rw [davenportConstant_pi_zmod_two r]
      have hJcard : J.card = r - m := by
        rw [Finset.card_sdiff_of_subset hs_sub, hIcard, hs_card]
      simp only [T, Multiset.card_add, card_ofFn, ← Finset.card_def, hJcard]; omega
    have hTsplit : T = w (Fin.last m) ::ₘ I.toFinset.val := by
      have hIval : s.toFinset.val + J.val = I.toFinset.val := by
        have hle := Finset.val_le_iff.mpr hs_sub
        rw [add_comm]; exact Multiset.sub_add_cancel hle
      rw [← hIval, hs_val]; simp only [T, ofFn_succ_last, Multiset.cons_add]; rfl
    have hsum_inj : ∀ A B : Finset (Fin r → ZMod 2),
        A ⊆ I.toFinset → B ⊆ I.toFinset → ∑ x ∈ A, x = ∑ x ∈ B, x → A = B := by
      intro A B hAI hBI hAB
      have hsum_eq (C : Finset (Fin r → ZMod 2)) (hCI : C ⊆ I.toFinset) :
          ∑ x : I, (if x.1 ∈ C then (1 : ZMod 2) else 0) • b x = ∑ x ∈ C, x := by
        have hcoe : ∀ x : I, b x = x.1 := fun x ↦ by rw [Module.Basis.coe_extend]
        simp_rw [hcoe, ite_smul, one_smul, zero_smul]; rw [← Finset.sum_filter]
        have himg : (Finset.univ.filter (fun x : I ↦ x.1 ∈ C)).image Subtype.val = C := by
          ext y
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Subtype.exists]
          exact ⟨fun ⟨_, _, hyC, heq⟩ ↦ heq ▸ hyC,
            fun hyC ↦ ⟨y, Set.mem_toFinset.mp (hCI hyC), hyC, rfl⟩⟩
        conv_rhs => rw [← himg]
        exact (Finset.sum_image (f := id) (fun x _ y _ h ↦ Subtype.ext h)).symm
      have hcomb :
          ∑ x : I, (if x.1 ∈ A then (1 : ZMod 2) else 0) • b x =
            ∑ x : I, (if x.1 ∈ B then (1 : ZMod 2) else 0) • b x := by
        rw [hsum_eq A hAI, hsum_eq B hBI, hAB]
      have hf := Fintype.linearIndependent_iffₛ.mp b.linearIndependent _ _ hcomb
      ext x
      by_cases hxI : x ∈ I.toFinset
      · have hfx := hf ⟨x, Set.mem_toFinset.mp hxI⟩
        by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp_all
      · exact ⟨fun hxA ↦ (hxI (hAI hxA)).elim, fun hxB ↦ (hxI (hBI hxB)).elim⟩
    refine ⟨T, hTcard, Multiset.le_add_right _ _, fun U hUT hUmin ↦ ?_⟩
    have hU := mem_minimalZeroSumSequences.mp hUmin
    rw [hTsplit] at hUT
    by_cases hwU : w (Fin.last m) ∈ U
    · obtain ⟨U', rfl⟩ := Multiset.exists_cons_of_mem hwU
      have hU'le : U' ≤ I.toFinset.val := (Multiset.cons_le_cons_iff _).mp hUT
      let A : Finset (Fin r → ZMod 2) := ⟨U', Multiset.nodup_of_le hU'le I.toFinset.nodup⟩
      have hU'sum : U'.sum = w (Fin.last m) :=
        pi_zmod_two_eq_of_add_eq_zero (by simpa [Multiset.sum_cons] using hU.sum_eq_zero)
      have hAsum : ∑ x ∈ A, x = ∑ x ∈ s.toFinset, x := by
        simp only [Finset.sum, A, Multiset.map_id']
        rw [hU'sum, hs_val, sum_ofFn, hv_sum]
      have hAeq : A = s.toFinset := hsum_inj A s.toFinset (Finset.val_le_iff.mp hU'le) hs_sub hAsum
      have hU'eq : U' = ofFn v := by
        calc U' = A.val := rfl
          _ = s.toFinset.val := congrArg Finset.val hAeq
          _ = ofFn v := hs_val
      rw [hU'eq, ofFn_succ_last]
    · have hUle : U ≤ I.toFinset.val := (Multiset.le_cons_of_notMem hwU).mp hUT
      let A : Finset (Fin r → ZMod 2) := ⟨U, Multiset.nodup_of_le hUle I.toFinset.nodup⟩
      have hAeq : A = ∅ := hsum_inj A ∅ (Finset.val_le_iff.mp hUle) (Finset.empty_subset _)
        (by simpa [A] using hU.sum_eq_zero)
      exact (hU.ne_zero (congrArg Finset.val hAeq)).elim

end PositiveGroups

end Papers.arxiv_2607_02132
