module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurence Boxer, "Corrigendum for Han's
   Corrigendum", arXiv:2601.08949 (v2), https://arxiv.org/abs/2601.08949. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.IntLineAut
public import PaperLib.Probability.Independence.DependencyGraph
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Papers.arxiv_2601_08949.CoveringVariants

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cycle Wrapping Counterexamples, Han's Remark 3.10, and Corollary 3.11

Formalization of Section 4 of Laurence Boxer's *Corrigendum for Han's Corrigendum*
(`arXiv:2601.08949v2`), analyzing the circular projection $p : \mathbb{N}^* \to C_n$ given by
$p(z) = c_{z \bmod n}$ onto `cycleGraph n` and onto arbitrary digital simple closed curves
$s : \mathrm{Fin}\,n \to V$ ($n \ge 4$), using canonical `SimpleGraph.natLineGraph` from
`PaperLib.Probability.Independence.DependencyGraph`.

## Main declarations

* **Digital half-line $\mathbb{N}^*$ (`SimpleGraph.natLineGraph`)**:
  `natLineGraphIsoIntLineInduce`, `mem_natLineGraph_digitalNeighborhood_one`,
  `natLineGraph_digitalNeighborhood_one_zero`, `natLineGraph_digitalNeighborhood_one_succ`.
* **Circular wrapping maps $p : \mathbb{N}^* \to C_n$ and $p_s : \mathbb{N}^* \to
\mathrm{range}(s)$**:
  `natCycleWrapMap`, `val_natCycleWrapMap`, `natCycleWrapMap_eq_intCycleWrapMap`,
  `natCycleWrapMap_surjective`, `natCycleWrapMap_digitalContinuous`,
  `isWLDigitalIso_natCycleWrapMap`, `natSimpleClosedCurveWrapMap`,
  `isWLDigitalIso_natSimpleClosedCurveWrapMap`.
* **Preimage neighborhood analysis & Section 4 boundary case** (`\label{Han3.10-1}`,
  `\label{Han3.10False}`): `HanAssertion3_10_1`, `iUnion_natCycleWrapMap_preimage_eq`,
  `preimage_digitalNeighborhood_natCycleWrapMap_eq_of_ne_last`,
  `zero_mem_preimage_digitalNeighborhood_last`, `zero_notMem_iUnion_preimage_last`,
  `preimage_digitalNeighborhood_natCycleWrapMap_iff`, `hanAssertion3_10_1_holds`,
  `not_proposition_4_2`, `not_forall_preimage_digitalNeighborhood_natCycleWrapMap`,
  `not_forall_preimage_digitalNeighborhood_natCycleWrapMap_four`, and simple closed curve
  counterparts `HanAssertion3_10_1_curve`,
  `preimage_digitalNeighborhood_natSimpleClosedCurveWrapMap_iff`,
  `hanAssertion3_10_1_curve_holds`, `not_proposition_4_2_curve`,
  `not_forall_preimage_digitalNeighborhood_natSimpleClosedCurveWrapMap`.
* **Failure of unique path lifting & Corollary 4.3** (`\label{Han3.11}`):
  `not_hasUniquePathLifting_natCycleWrapMap`, `not_isHanPseudoCoveringMap_natCycleWrapMap`,
  `hanPseudoCovering_implies_wlIso_surjective`, `exists_wlIso_surjective_not_hanPseudoCovering`,
  `not_hasUniquePathLifting_natSimpleClosedCurveWrapMap`,
  `not_isHanPseudoCoveringMap_natSimpleClosedCurveWrapMap`.
* **Separation of Pakdaman pseudocovering maps & non-vacuity** (Definition 3.5,
  `\label{PakPseudocovering}`): `isPakdamanPseudoCoveringMap_natCycleWrapMap`,
  `isPakdamanPseudoCoveringMap_natSimpleClosedCurveWrapMap`,
  `exists_isPakdamanPseudoCoveringMap_not_isDigitalCoveringMap`,
  `intCycleWrapMap_four_witnesses`, `section4_standing_hypotheses_nonvacuous`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.08949v2`, Section 4):
* Setup $p : \mathbb{N}^* \to C_n$, $p(z) = c_{z \bmod n}$: `SimpleGraph.natLineGraph`,
  `natCycleWrapMap`, `natCycleWrapMap_surjective`, `isWLDigitalIso_natCycleWrapMap`,
  `natSimpleClosedCurveWrapMap`, `isWLDigitalIso_natSimpleClosedCurveWrapMap`.
* Assertion 4.1 (`\label{Han3.10-1}`) and Proposition 4.2 (`\label{Han3.10False}`):
  `HanAssertion3_10_1`, `iUnion_natCycleWrapMap_preimage_eq`,
  `preimage_digitalNeighborhood_natCycleWrapMap_eq_of_ne_last`,
  `preimage_digitalNeighborhood_natCycleWrapMap_iff`, `hanAssertion3_10_1_holds`,
  `not_proposition_4_2`, `not_forall_preimage_digitalNeighborhood_natCycleWrapMap`,
  `HanAssertion3_10_1_curve`, `hanAssertion3_10_1_curve_holds`, `not_proposition_4_2_curve`.
* Corollary 4.3 (`\label{Han3.11}`): `not_hasUniquePathLifting_natCycleWrapMap`,
  `not_isHanPseudoCoveringMap_natCycleWrapMap`, `hanPseudoCovering_implies_wlIso_surjective`,
  `exists_wlIso_surjective_not_hanPseudoCovering`,
  `not_hasUniquePathLifting_natSimpleClosedCurveWrapMap`,
  `not_isHanPseudoCoveringMap_natSimpleClosedCurveWrapMap`.
* Section 3 separation remark for Definition 3.5 (`\label{PakPseudocovering}`):
  `isPakdamanPseudoCoveringMap_natCycleWrapMap`,
  `isPakdamanPseudoCoveringMap_natSimpleClosedCurveWrapMap`,
  `exists_isPakdamanPseudoCoveringMap_not_isDigitalCoveringMap`.

## Formalization notes

In `arXiv:2601.08949v2` Section 4 (lines 435–464), Proposition 4.2 (`\label{Han3.10False}`) states
without exception that Assertion 4.1 (`\label{Han3.10-1}`) is false, i.e., that
$p^{-1}(N(b)) = \bigcup_{e \in p^{-1}(b)} N(e)$ holds for every $b \in C_n$. While this equality
holds for all $b = c_j$ with $0 \le j \le n - 2$
(`preimage_digitalNeighborhood_natCycleWrapMap_eq_of_ne_last`), at $b = c_{n-1}$ the boundary
point $0 \in \mathbb{N}^*$ satisfies $p(0) = c_0 \in N(c_{n-1})$
(`zero_mem_preimage_digitalNeighborhood_last`) yet $0 \notin \bigcup_{e \in p^{-1}(c_{n-1})} N(e)$
(`zero_notMem_iUnion_preimage_last`). Thus Assertion 4.1 actually holds
(`hanAssertion3_10_1_holds`, `hanAssertion3_10_1_curve_holds`) and Proposition 4.2 is refuted
(`not_proposition_4_2`, `not_proposition_4_2_curve`), whereas Corollary 4.3 (`\label{Han3.11}`)
remains valid because its proof uses Theorem 3.4 (`\label{coverEquivs}`) rather than
Proposition 4.2. See `Papers/arxiv_2601_08949/README.md`.
-/

public section

namespace Papers.arxiv_2601_08949

open SimpleGraph

/-! ### 1. The Digital Half-Line $\mathbb{N}^*$ -/

section NatLineGraph

/-- Canonical graph isomorphism identifying `SimpleGraph.natLineGraph` with the induced subgraph of
`SimpleGraph.intLineGraph` on the nonnegative integers `Set.range (Nat.cast : ℕ → ℤ)`. -/
def natLineGraphIsoIntLineInduce :
    natLineGraph ≃g intLineGraph.induce (Set.range (Nat.cast : ℕ → ℤ)) where
  toFun a := ⟨(a : ℤ), a, rfl⟩
  invFun z := z.1.natAbs
  left_inv a := Int.natAbs_natCast a
  right_inv := by
    rintro ⟨_, a, rfl⟩
    exact Subtype.ext (by simp)
  map_rel_iff' {a b} := by
    simp only [Equiv.coe_fn_mk, comap_adj, intLineGraph_adj, natLineGraph_adj,
      Function.Embedding.coe_subtype]

/-- Membership characterization for unit digital neighborhoods in `SimpleGraph.natLineGraph`. -/
lemma mem_natLineGraph_digitalNeighborhood_one {a b : ℕ} :
    b ∈ natLineGraph.digitalNeighborhood a 1 ↔ |(a : ℤ) - b| ≤ 1 := by
  rw [mem_digitalNeighborhood_iff_edist, edist_natLineGraph, Nat.cast_one]
  exact_mod_cast (show (((a : ℤ) - b).natAbs : ℤ) ≤ 1 ↔ |(a : ℤ) - b| ≤ 1 by
    rw [Int.natCast_natAbs])

/-- The unit neighborhood of `0` in `SimpleGraph.natLineGraph` is `{0, 1}`. -/
theorem natLineGraph_digitalNeighborhood_one_zero :
    natLineGraph.digitalNeighborhood 0 1 = {0, 1} := by
  ext b
  rw [mem_natLineGraph_digitalNeighborhood_one, Set.mem_insert_iff, Set.mem_singleton_iff]
  simp only [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Int.natCast_nonneg b)]
  omega

/-- The unit neighborhood of `k + 1` in `SimpleGraph.natLineGraph` is `{k, k + 1, k + 2}`. -/
theorem natLineGraph_digitalNeighborhood_one_succ (k : ℕ) :
    natLineGraph.digitalNeighborhood (k + 1) 1 = {k, k + 1, k + 2} := by
  ext b
  rw [mem_natLineGraph_digitalNeighborhood_one, abs_le]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  push_cast
  omega

end NatLineGraph

/-! ### 2. The Circular Wrapping Map $p : \mathbb{N}^* \to C_n$ -/

section NatCycleWrap

/-- The circular projection $p : \mathbb{N}^* \to C_n$ defined by $p(z) = c_{z \bmod n}$. -/
def natCycleWrapMap (n : ℕ) [NeZero n] (z : ℕ) : Fin n :=
  ⟨z % n, Nat.mod_lt z (NeZero.pos n)⟩

/-- Value of `natCycleWrapMap n z` in `ℕ`. -/
@[simp, grind =]
lemma val_natCycleWrapMap (n : ℕ) [NeZero n] (z : ℕ) :
    (natCycleWrapMap n z).val = z % n := by
  rfl

/-- `natCycleWrapMap n` agrees with `SimpleGraph.intCycleWrapMap n` composed with `Nat.cast`. -/
lemma natCycleWrapMap_eq_intCycleWrapMap (n : ℕ) [NeZero n] (z : ℕ) :
    natCycleWrapMap n z = intCycleWrapMap n (z : ℤ) := by
  ext
  rw [val_natCycleWrapMap, val_intCycleWrapMap, ← Int.natCast_emod, Int.natAbs_natCast]

/-- `natCycleWrapMap n : ℕ → Fin n` is surjective for every `n ≠ 0`. -/
theorem natCycleWrapMap_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (natCycleWrapMap n) :=
  fun k ↦ ⟨k.val, Fin.ext (Nat.mod_eq_of_lt k.isLt)⟩

/-- `natCycleWrapMap n` is digitally continuous from `natLineGraph` to `cycleGraph n` for all
`3 ≤ n`. -/
theorem natCycleWrapMap_digitalContinuous {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    natLineGraph.DigitalContinuous (cycleGraph n) (natCycleWrapMap n) := by
  rw [digitalContinuous_iff]
  intro a b hab
  rw [natLineGraph_adj, abs_eq zero_le_one] at hab
  right
  rcases hab with h | h
  · have ha : a = b + 1 := by omega
    subst ha
    have hsucc : natCycleWrapMap n (b + 1) = natCycleWrapMap n b + 1 := by
      rw [natCycleWrapMap_eq_intCycleWrapMap, natCycleWrapMap_eq_intCycleWrapMap, Nat.cast_add,
        Nat.cast_one, intCycleWrapMap_add, intCycleWrapMap_one]
    rw [hsucc]
    exact (TauCeti.cycleGraph_adj_add_one hn (natCycleWrapMap n b)).symm
  · have hb : b = a + 1 := by omega
    subst hb
    have hsucc : natCycleWrapMap n (a + 1) = natCycleWrapMap n a + 1 := by
      rw [natCycleWrapMap_eq_intCycleWrapMap, natCycleWrapMap_eq_intCycleWrapMap, Nat.cast_add,
        Nat.cast_one, intCycleWrapMap_add, intCycleWrapMap_one]
    rw [hsucc]
    exact TauCeti.cycleGraph_adj_add_one hn (natCycleWrapMap n a)

/-- For every `4 ≤ n`, `natCycleWrapMap n : ℕ → Fin n` is a WL-isomorphism from `natLineGraph`
to `cycleGraph n`. -/
theorem isWLDigitalIso_natCycleWrapMap {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    IsWLDigitalIso natLineGraph (cycleGraph n) (natCycleWrapMap n) := by
  have hiso_int := isLocalDigitalIso_intCycleWrapMap (l := n) hn
  rw [isWLDigitalIso_iff]
  intro x
  have hmaps : Set.MapsTo (Nat.cast : ℕ → ℤ) (natLineGraph.digitalNeighborhood x 1)
      (intLineGraph.digitalNeighborhood (x : ℤ) 1) := by
    intro u hu
    rw [mem_natLineGraph_digitalNeighborhood_one, abs_le] at hu
    rw [mem_digitalNeighborhood_iff_edist, edist_intLineGraph, Nat.cast_le]
    omega
  refine ⟨fun u hu v hv huv ↦ ?_, fun u v hu hv ↦ ?_⟩
  · have hu' := hmaps hu
    have hv' := hmaps hv
    rw [natCycleWrapMap_eq_intCycleWrapMap, natCycleWrapMap_eq_intCycleWrapMap] at huv
    exact Nat.cast_injective ((hiso_int (x : ℤ)).1.injOn hu' hv' huv)
  · rw [natCycleWrapMap_eq_intCycleWrapMap, natCycleWrapMap_eq_intCycleWrapMap,
      (hiso_int (x : ℤ)).2 (hmaps hu) (hmaps hv), intLineGraph_adj, natLineGraph_adj]

/-- Wrapping map $z \mapsto s(z \bmod n)$ from $\mathbb{N}^*$ onto the range of an arbitrary
digital simple closed curve $s : \mathrm{Fin}\,n \to V$. -/
def natSimpleClosedCurveWrapMap {V : Type*} {n : ℕ} [NeZero n] (s : Fin n → V) (z : ℕ) :
    Set.range s :=
  ⟨s (natCycleWrapMap n z), natCycleWrapMap n z, rfl⟩

/-- Value of `natSimpleClosedCurveWrapMap s z` in `V`. -/
@[simp, grind =]
lemma val_natSimpleClosedCurveWrapMap {V : Type*} {n : ℕ} [NeZero n] (s : Fin n → V) (z : ℕ) :
    (natSimpleClosedCurveWrapMap s z).val = s (natCycleWrapMap n z) := by
  rfl

/-- For any simple closed curve `s` of length `4 ≤ n` in a simple graph `G`,
`natSimpleClosedCurveWrapMap s` is a WL-isomorphism from `natLineGraph` onto
`G.induce (Set.range s)`. -/
theorem isWLDigitalIso_natSimpleClosedCurveWrapMap {V : Type*} {G : SimpleGraph V} {n : ℕ}
    [NeZero n] (hn : 4 ≤ n) {s : Fin n → V} (hs : G.IsSimpleClosedCurve n s) :
    IsWLDigitalIso natLineGraph (G.induce (Set.range s)) (natSimpleClosedCurveWrapMap s) := by
  have hwl := isWLDigitalIso_natCycleWrapMap hn
  rw [isWLDigitalIso_iff] at hwl ⊢
  intro x
  refine ⟨fun u hu v hv huv ↦ ?_, fun u v hu hv ↦ ?_⟩
  · have hsub : s (natCycleWrapMap n u) = s (natCycleWrapMap n v) := congrArg Subtype.val huv
    exact (hwl x).1 hu hv (hs.2.1 hsub)
  · exact (hs.2.2 (natCycleWrapMap n u) (natCycleWrapMap n v)).trans ((hwl x).2 hu hv)

private lemma isoCycleGraph_natSimpleClosedCurveWrapMap {V : Type*} {G : SimpleGraph V} {n : ℕ}
    [NeZero n] {s : Fin n → V} (hs : G.IsSimpleClosedCurve n s) (z : ℕ) :
    hs.isoCycleGraph (natSimpleClosedCurveWrapMap s z) = natCycleWrapMap n z :=
  hs.isoCycleGraph_apply_self (natCycleWrapMap n z) ⟨natCycleWrapMap n z, rfl⟩

private lemma preimage_singleton_natSimpleClosedCurveWrapMap {V : Type*} {G : SimpleGraph V}
    {n : ℕ} [NeZero n] {s : Fin n → V} (hs : G.IsSimpleClosedCurve n s) (b : Set.range s) :
    (natSimpleClosedCurveWrapMap s) ⁻¹' {b} =
      (natCycleWrapMap n) ⁻¹' {hs.isoCycleGraph b} := by
  ext e
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  rw [← isoCycleGraph_natSimpleClosedCurveWrapMap hs e]
  exact hs.isoCycleGraph.injective.eq_iff.symm

private lemma preimage_digitalNeighborhood_natSimpleClosedCurveWrapMap_eq
    {V : Type*} {G : SimpleGraph V} {n : ℕ} [NeZero n] {s : Fin n → V}
    (hs : G.IsSimpleClosedCurve n s) (b : Set.range s) :
    (natSimpleClosedCurveWrapMap s) ⁻¹'
        (G.induce (Set.range s)).digitalNeighborhood b 1 =
      (natCycleWrapMap n) ⁻¹'
        (cycleGraph n).digitalNeighborhood (hs.isoCycleGraph b) 1 := by
  ext z
  simp only [Set.mem_preimage, digitalNeighborhood_one, Set.mem_insert_iff, mem_neighborSet]
  rw [← isoCycleGraph_natSimpleClosedCurveWrapMap hs z, hs.isoCycleGraph.injective.eq_iff,
    hs.isoCycleGraph.map_rel_iff]

end NatCycleWrap

/-! ### 3. Assertion 4.1 (Han's Remark 3.10(1)) and Boxer's Proposition 4.2 -/

section Proposition4_2

/-- Assertion 4.1 (Han's Remark 3.10(1), `\label{Han3.10-1}`): there exists a vertex `b` in `C_n`
such that $\bigcup_{e \in p^{-1}(b)} N(e) \neq p^{-1}(N(b))$. -/
def HanAssertion3_10_1 (n : ℕ) [NeZero n] : Prop :=
  ∃ b : Fin n,
    (⋃ e ∈ (natCycleWrapMap n) ⁻¹' {b}, natLineGraph.digitalNeighborhood e 1) ≠
      (natCycleWrapMap n) ⁻¹' (cycleGraph n).digitalNeighborhood b 1

/-- Definitional expansion of `HanAssertion3_10_1`. -/
lemma hanAssertion3_10_1_def (n : ℕ) [NeZero n] :
    HanAssertion3_10_1 n =
      (∃ b : Fin n,
        (⋃ e ∈ (natCycleWrapMap n) ⁻¹' {b}, natLineGraph.digitalNeighborhood e 1) ≠
          (natCycleWrapMap n) ⁻¹' (cycleGraph n).digitalNeighborhood b 1) := by
  rfl

/-- Logical characterization of `HanAssertion3_10_1`. -/
@[simp, grind =]
lemma hanAssertion3_10_1_iff (n : ℕ) [NeZero n] :
    HanAssertion3_10_1 n ↔
      ∃ b : Fin n,
        (⋃ e ∈ (natCycleWrapMap n) ⁻¹' {b}, natLineGraph.digitalNeighborhood e 1) ≠
          (natCycleWrapMap n) ⁻¹' (cycleGraph n).digitalNeighborhood b 1 := by
  rfl

/-- Explicit arithmetic progression characterization of $\bigcup_{e \in p^{-1}(b)} N(e)$ in
Assertion 4.1 (`\label{Han3.10-1}`): since $p^{-1}(b) = \{i n + b : i \in \mathbb{N}\}$, the
union over $e \in p^{-1}(b)$ coincides with $\bigcup_{i \in \mathbb{N}} N(i n + b)$. -/
theorem iUnion_natCycleWrapMap_preimage_eq (n : ℕ) [NeZero n] (b : Fin n) :
    (⋃ i : ℕ, natLineGraph.digitalNeighborhood (i * n + b.val) 1) =
      ⋃ e ∈ (natCycleWrapMap n) ⁻¹' {b}, natLineGraph.digitalNeighborhood e 1 := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
  constructor
  · rintro ⟨i, hzi⟩
    refine ⟨i * n + b.val, Fin.ext ?_, hzi⟩
    rw [val_natCycleWrapMap, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt b.isLt]
  · rintro ⟨e, he, hze⟩
    have hmod : e % n = b.val := congrArg Fin.val he
    refine ⟨e / n, ?_⟩
    have heq : e / n * n + b.val = e := by
      rw [← hmod, Nat.div_add_mod' e n]
    rwa [heq]

/-- Positive case of Proposition 4.2 (`\label{Han3.10False}`): for `4 ≤ n` and every `b : Fin n`
with `b.val ≠ n - 1` (i.e. $b = c_0$ or $b = c_j$ with $1 \le j \le n - 2$), the preimage
$p^{-1}(N(b))$ equals $\bigcup_{e \in p^{-1}(b)} N(e)$. -/
theorem preimage_digitalNeighborhood_natCycleWrapMap_eq_of_ne_last {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    {b : Fin n} (hb : b.val ≠ n - 1) :
    (natCycleWrapMap n) ⁻¹' (cycleGraph n).digitalNeighborhood b 1 =
      ⋃ e ∈ (natCycleWrapMap n) ⁻¹' {b}, natLineGraph.digitalNeighborhood e 1 := by
  ext z
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop]
  constructor
  · intro hz
    rw [digitalNeighborhood_one, Set.mem_insert_iff, mem_neighborSet] at hz
    rcases hz with hzb | hadj
    · exact ⟨z, hzb, natLineGraph.self_mem_digitalNeighborhood z 1⟩
    · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
      · have hmod : z % n = (b.val + 1) % n := by
          have := congrArg Fin.val h
          simpa [val_natCycleWrapMap, Fin.val_add, Fin.val_one',
            Nat.mod_eq_of_lt (by omega : 1 < n)] using this
        have hlt : b.val + 1 < n := by have := b.isLt; omega
        rw [Nat.mod_eq_of_lt hlt] at hmod
        have hz_pos : 0 < z := by
          by_contra hz0
          have hz_eq : z = 0 := by omega
          rw [hz_eq, Nat.zero_mod] at hmod
          omega
        have hadd := Nat.add_mod (z - 1) 1 n
        rw [Nat.sub_add_cancel hz_pos, hmod, Nat.mod_eq_of_lt (by omega : 1 < n)] at hadd
        have hlt1 : (z - 1) % n < n := Nat.mod_lt _ (by omega)
        have hrem : (z - 1) % n = b.val := by
          rcases Nat.lt_or_ge ((z - 1) % n + 1) n with hlt2 | hge2
          · rw [Nat.mod_eq_of_lt hlt2] at hadd; omega
          · have heq_n : (z - 1) % n + 1 = n := by omega
            rw [heq_n, Nat.mod_self] at hadd; omega
        refine ⟨z - 1, Fin.ext hrem,
          mem_natLineGraph_digitalNeighborhood_one.mpr (by rw [abs_le]; omega)⟩
      · have hmod : b.val = (z + 1) % n := by
          have := congrArg Fin.val h
          simpa [val_natCycleWrapMap, Fin.val_add, Fin.val_one',
            Nat.mod_eq_of_lt (by omega : 1 < n)] using this
        refine ⟨z + 1, Fin.ext hmod.symm,
          mem_natLineGraph_digitalNeighborhood_one.mpr (by rw [abs_le]; omega)⟩
  · rintro ⟨e, rfl, hze⟩
    exact (natCycleWrapMap_digitalContinuous (by omega)).mapsTo_digitalNeighborhood e 1 hze

/-- Boundary witness at $b = c_{n-1}$: $0 \in p^{-1}(N(c_{n-1}))$ because $p(0) = c_0$ is adjacent
to $c_{n-1}$ in $C_n$. -/
theorem zero_mem_preimage_digitalNeighborhood_last {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    0 ∈ (natCycleWrapMap n) ⁻¹'
      (cycleGraph n).digitalNeighborhood ⟨n - 1, by omega⟩ 1 := by
  rw [Set.mem_preimage, digitalNeighborhood_one, Set.mem_insert_iff, mem_neighborSet]
  right
  have hp0 : natCycleWrapMap n 0 = 0 := Fin.ext (Nat.zero_mod n)
  rw [hp0]
  have hwrap : (⟨n - 1, by omega⟩ : Fin n) + 1 = 0 := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < n)]
    have hsub : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
    rw [hsub, Nat.mod_self]
  simpa [hwrap] using TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ n) ⟨n - 1, by omega⟩

/-- Boundary witness at $b = c_{n-1}$: $0 \notin \bigcup_{e \in p^{-1}(c_{n-1})} N(e)$ because
every $e \in p^{-1}(c_{n-1})$ satisfies $e \ge n - 1 \ge 3$. -/
theorem zero_notMem_iUnion_preimage_last {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    0 ∉ ⋃ e ∈ (natCycleWrapMap n) ⁻¹' {⟨n - 1, by omega⟩},
      natLineGraph.digitalNeighborhood e 1 := by
  simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, exists_prop]
  rintro ⟨e, he, h0⟩
  rw [mem_natLineGraph_digitalNeighborhood_one, abs_le] at h0
  have he_mod : e % n = n - 1 := congrArg Fin.val he
  have he_ge : n - 1 ≤ e := he_mod ▸ Nat.mod_le e n
  omega

/-- Sharp characterization of $p^{-1}(N(b)) = \bigcup_{e \in p^{-1}(b)} N(e)$ for
$p : \mathbb{N}^* \to C_n$ ($4 \le n$): equality holds if and only if $b \neq c_{n-1}$. -/
theorem preimage_digitalNeighborhood_natCycleWrapMap_iff {n : ℕ} [NeZero n] (hn : 4 ≤ n)
    (b : Fin n) :
    ((natCycleWrapMap n) ⁻¹' (cycleGraph n).digitalNeighborhood b 1 =
      ⋃ e ∈ (natCycleWrapMap n) ⁻¹' {b}, natLineGraph.digitalNeighborhood e 1) ↔
      b.val ≠ n - 1 := by
  refine ⟨fun heq hb ↦ ?_, preimage_digitalNeighborhood_natCycleWrapMap_eq_of_ne_last hn⟩
  have hb_eq : b = ⟨n - 1, by omega⟩ := Fin.ext hb
  rw [hb_eq] at heq
  have h0 : 0 ∈ ⋃ e ∈ (natCycleWrapMap n) ⁻¹' {⟨n - 1, by omega⟩},
      natLineGraph.digitalNeighborhood e 1 := by
    rw [← heq]
    exact zero_mem_preimage_digitalNeighborhood_last hn
  exact zero_notMem_iUnion_preimage_last hn h0

/-- Assertion 4.1 (Han's Remark 3.10(1), `\label{Han3.10-1}`) actually holds for every $4 \le n$,
witnessed by $b = c_{n-1}$. -/
theorem hanAssertion3_10_1_holds {n : ℕ} [NeZero n] (hn : 4 ≤ n) : HanAssertion3_10_1 n := by
  refine ⟨⟨n - 1, by omega⟩, fun heq ↦ ?_⟩
  exact (preimage_digitalNeighborhood_natCycleWrapMap_iff hn ⟨n - 1, by omega⟩).mp heq.symm rfl

/-- Explicit refutation of Proposition 4.2 (`\label{Han3.10False}`): Proposition 4.2 asserts
the negation of Assertion 4.1 (Han's Remark 3.10(1), `\label{Han3.10-1}`), which is false for every
$4 \le n$. -/
theorem not_proposition_4_2 {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    ¬ (¬ HanAssertion3_10_1 n) :=
  not_not.mpr (hanAssertion3_10_1_holds hn)

/-- Disproof of the unrestricted statement of Proposition 4.2 (`\label{Han3.10False}`): for every
$4 \le n$, it is false that $p^{-1}(N(b)) = \bigcup_{e \in p^{-1}(b)} N(e)$ holds for all
$b \in C_n$. -/
theorem not_forall_preimage_digitalNeighborhood_natCycleWrapMap {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    ¬ ∀ b : Fin n,
      (natCycleWrapMap n) ⁻¹' (cycleGraph n).digitalNeighborhood b 1 =
        ⋃ e ∈ (natCycleWrapMap n) ⁻¹' {b}, natLineGraph.digitalNeighborhood e 1 := by
  intro hall
  exact (preimage_digitalNeighborhood_natCycleWrapMap_iff hn ⟨n - 1, by omega⟩).mp
    (hall ⟨n - 1, by omega⟩) rfl

/-- Concrete $n = 4$ disproof of the unrestricted statement of Proposition 4.2: for
$p : \mathbb{N}^* \to C_4$, $b = c_3$ violates $p^{-1}(N(b)) = \bigcup_{e \in p^{-1}(b)} N(e)$. -/
theorem not_forall_preimage_digitalNeighborhood_natCycleWrapMap_four :
    ¬ ∀ b : Fin 4,
      (natCycleWrapMap 4) ⁻¹' (cycleGraph 4).digitalNeighborhood b 1 =
        ⋃ e ∈ (natCycleWrapMap 4) ⁻¹' {b}, natLineGraph.digitalNeighborhood e 1 :=
  not_forall_preimage_digitalNeighborhood_natCycleWrapMap le_rfl

/-- Assertion 4.1 (Han's Remark 3.10(1), `\label{Han3.10-1}`) for the wrapping map
$p : \mathbb{N}^* \to C$ onto an arbitrary simple closed curve $s : \mathrm{Fin}\,n \to V$ in a
simple graph $G$. -/
def HanAssertion3_10_1_curve {V : Type*} (G : SimpleGraph V) {n : ℕ} [NeZero n]
    (s : Fin n → V) : Prop :=
  ∃ b : Set.range s,
    (⋃ e ∈ (natSimpleClosedCurveWrapMap s) ⁻¹' {b}, natLineGraph.digitalNeighborhood e 1) ≠
      (natSimpleClosedCurveWrapMap s) ⁻¹'
        (G.induce (Set.range s)).digitalNeighborhood b 1

/-- Definitional expansion of `HanAssertion3_10_1_curve`. -/
lemma hanAssertion3_10_1_curve_def {V : Type*} (G : SimpleGraph V) {n : ℕ} [NeZero n]
    (s : Fin n → V) :
    HanAssertion3_10_1_curve G s =
      (∃ b : Set.range s,
        (⋃ e ∈ (natSimpleClosedCurveWrapMap s) ⁻¹' {b}, natLineGraph.digitalNeighborhood e 1) ≠
          (natSimpleClosedCurveWrapMap s) ⁻¹'
            (G.induce (Set.range s)).digitalNeighborhood b 1) := by
  rfl

/-- Logical characterization of `HanAssertion3_10_1_curve`. -/
@[simp, grind =]
lemma hanAssertion3_10_1_curve_iff {V : Type*} (G : SimpleGraph V) {n : ℕ} [NeZero n]
    (s : Fin n → V) :
    HanAssertion3_10_1_curve G s ↔
      ∃ b : Set.range s,
        (⋃ e ∈ (natSimpleClosedCurveWrapMap s) ⁻¹' {b}, natLineGraph.digitalNeighborhood e 1) ≠
          (natSimpleClosedCurveWrapMap s) ⁻¹'
            (G.induce (Set.range s)).digitalNeighborhood b 1 := by
  rfl

/-- Sharp characterization of $p^{-1}(N(b)) = \bigcup_{e \in p^{-1}(b)} N(e)$ for the wrapping
map onto an arbitrary simple closed curve $s : \mathrm{Fin}\,n \to V$: equality holds if and
only if `(hs.isoCycleGraph b).val ≠ n - 1`. -/
theorem preimage_digitalNeighborhood_natSimpleClosedCurveWrapMap_iff
    {V : Type*} {G : SimpleGraph V} {n : ℕ} [NeZero n] {s : Fin n → V}
    (hs : G.IsSimpleClosedCurve n s) (b : Set.range s) :
    ((natSimpleClosedCurveWrapMap s) ⁻¹'
        (G.induce (Set.range s)).digitalNeighborhood b 1 =
      ⋃ e ∈ (natSimpleClosedCurveWrapMap s) ⁻¹' {b},
        natLineGraph.digitalNeighborhood e 1) ↔
      (hs.isoCycleGraph b).val ≠ n - 1 := by
  rw [preimage_digitalNeighborhood_natSimpleClosedCurveWrapMap_eq hs b,
    preimage_singleton_natSimpleClosedCurveWrapMap hs b]
  exact preimage_digitalNeighborhood_natCycleWrapMap_iff hs.1 (hs.isoCycleGraph b)

/-- Assertion 4.1 (Han's Remark 3.10(1), `\label{Han3.10-1}`) holds for the wrapping map onto any
simple closed curve $s : \mathrm{Fin}\,n \to V$, witnessed by $b = s(n - 1)$. -/
theorem hanAssertion3_10_1_curve_holds {V : Type*} {G : SimpleGraph V} {n : ℕ} [NeZero n]
    {s : Fin n → V} (hs : G.IsSimpleClosedCurve n s) :
    HanAssertion3_10_1_curve G s := by
  have hn : 4 ≤ n := hs.1
  let last : Fin n := ⟨n - 1, by omega⟩
  refine ⟨hs.isoCycleGraph.symm last, fun heq ↦ ?_⟩
  have hiff := (preimage_digitalNeighborhood_natSimpleClosedCurveWrapMap_iff hs
    (hs.isoCycleGraph.symm last)).mp heq.symm
  rw [hs.isoCycleGraph.apply_symm_apply last] at hiff
  exact hiff rfl

/-- Explicit refutation of Proposition 4.2 (`\label{Han3.10False}`) for the wrapping map
onto an arbitrary simple closed curve $s : \mathrm{Fin}\,n \to V$. -/
theorem not_proposition_4_2_curve {V : Type*} {G : SimpleGraph V} {n : ℕ} [NeZero n]
    {s : Fin n → V} (hs : G.IsSimpleClosedCurve n s) :
    ¬ (¬ HanAssertion3_10_1_curve G s) :=
  not_not.mpr (hanAssertion3_10_1_curve_holds hs)

/-- For any simple closed curve $s : \mathrm{Fin}\,n \to V$, it is false that
$p^{-1}(N(b)) = \bigcup_{e \in p^{-1}(b)} N(e)$ holds for all $b \in \mathrm{range}(s)$. -/
theorem not_forall_preimage_digitalNeighborhood_natSimpleClosedCurveWrapMap
    {V : Type*} {G : SimpleGraph V} {n : ℕ} [NeZero n] {s : Fin n → V}
    (hs : G.IsSimpleClosedCurve n s) :
    ¬ ∀ b : Set.range s,
      (natSimpleClosedCurveWrapMap s) ⁻¹'
          (G.induce (Set.range s)).digitalNeighborhood b 1 =
        ⋃ e ∈ (natSimpleClosedCurveWrapMap s) ⁻¹' {b},
          natLineGraph.digitalNeighborhood e 1 := by
  intro hall
  obtain ⟨b, hne⟩ := hanAssertion3_10_1_curve_holds hs
  exact hne (hall b).symm

end Proposition4_2

/-! ### 4. Unique Path Lifting Failure and Corollary 4.3 (`\label{Han3.11}`) -/

section Corollary4_3

/-- For every `4 ≤ n`, `natCycleWrapMap n : ℕ → Fin n` lacks the unique path lifting property:
the 1-step path $P = \{c_0, c_{n-1}\}$ in $C_n$ admits no digital path lift in $\mathbb{N}^*$
starting at $0 \in p^{-1}(c_0)$. -/
theorem not_hasUniquePathLifting_natCycleWrapMap {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    ¬ HasUniquePathLifting natLineGraph (cycleGraph n) (natCycleWrapMap n) := by
  intro hupl
  let last : Fin n := ⟨n - 1, by omega⟩
  let f : Set.Icc (0 : ℤ) 1 → Fin n := fun t ↦ if t.1 = 0 then 0 else last
  have hadj0 : (cycleGraph n).Adj 0 last := by
    have hwrap : last + 1 = 0 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega : 1 < n)]
      have hsub : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
      rw [hsub, Nat.mod_self]
    simpa [hwrap] using (TauCeti.cycleGraph_adj_add_one (by omega : 3 ≤ n) last).symm
  have hf_cont : (digitalIntervalGraph 0 1).DigitalContinuous (cycleGraph n) f := by
    rw [digitalContinuous_iff]
    intro s t hst
    rw [digitalIntervalGraph_adj, abs_eq zero_le_one] at hst
    have hs0 := s.2.1; have hs1 := s.2.2; have ht0 := t.2.1; have ht1 := t.2.2
    rcases hst with h | h
    · have hs : s.1 = 1 := by omega
      have ht : t.1 = 0 := by omega
      right
      dsimp only [f]
      split_ifs <;> first | exact hadj0.symm | omega
    · have hs : s.1 = 0 := by omega
      have ht : t.1 = 1 := by omega
      right
      dsimp only [f]
      split_ifs <;> first | exact hadj0 | omega
  have hp0 : natCycleWrapMap n 0 = 0 := Fin.ext (Nat.zero_mod n)
  have hf0 : f (digitalIntervalZero 1) = 0 := by
    dsimp only [f]
    rw [coe_digitalIntervalZero]
    split_ifs with h
    · rfl
    · exact False.elim (h rfl)
  obtain ⟨fLift, ⟨hlift, hfLift0⟩, _⟩ :=
    (hasUniquePathLifting_iff.mp hupl).2 0 0 hp0 1 f hf_cont hf0
  obtain ⟨hfLift_cont, hfLift_comp⟩ := isDigitalPathLift_iff.mp hlift
  let t₁ : Set.Icc (0 : ℤ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have h01 : (digitalIntervalGraph 0 1).Adj (digitalIntervalZero 1) t₁ := by
    rw [digitalIntervalGraph_adj, coe_digitalIntervalZero]
    simp [t₁]
  have hmem : fLift t₁ ∈ natLineGraph.digitalNeighborhood 0 1 := by
    rw [← hfLift0]
    exact hfLift_cont.mapsTo_digitalNeighborhood (digitalIntervalZero 1) 1 (by
      rw [digitalNeighborhood_one, Set.mem_insert_iff, mem_neighborSet]
      exact Or.inr h01)
  rw [natLineGraph_digitalNeighborhood_one_zero, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have hplast : natCycleWrapMap n (fLift t₁) = last := by
    have h : natCycleWrapMap n (fLift t₁) = f t₁ := congrFun hfLift_comp t₁
    dsimp only [f, t₁] at h
    split_ifs at h with h1
    · omega
    · exact h
  have hval := congrArg Fin.val hplast
  rw [val_natCycleWrapMap] at hval
  rcases hmem with h0 | h1
  · rw [h0, Nat.zero_mod] at hval
    dsimp [last] at hval
    omega
  · rw [h1, Nat.mod_eq_of_lt (by omega : 1 < n)] at hval
    dsimp [last] at hval
    omega

/-- For every `4 ≤ n`, `natCycleWrapMap n : ℕ → Fin n` is not a Han pseudo-covering map
(Definition 3.1, `\label{HanPseudocover}`). -/
theorem not_isHanPseudoCoveringMap_natCycleWrapMap {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    ¬ IsHanPseudoCoveringMap natLineGraph (cycleGraph n) (natCycleWrapMap n) := by
  intro hp
  have hcov : IsDigitalCoveringMap natLineGraph (cycleGraph n) (natCycleWrapMap n) :=
    hp.isDigitalCoveringMap
  have hloc : natLineGraph.IsLocalDigitalIso (cycleGraph n) (natCycleWrapMap n) :=
    (isDigitalCoveringMap_iff_isLocalDigitalIso
      (natCycleWrapMap_digitalContinuous (by omega)) (natCycleWrapMap_surjective n)).mp hcov
  exact not_hasUniquePathLifting_natCycleWrapMap hn (hasUniquePathLifting_of_isLocalDigitalIso hloc)

/-- **Corollary 4.3** (`\label{Han3.11}`, forward direction): Every Han pseudo-covering map
(Definition 3.1) is a WL-isomorphic surjection. -/
theorem hanPseudoCovering_implies_wlIso_surjective {V W : Type*} {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} {p : V → W} (hp : IsHanPseudoCoveringMap G₁ G₂ p) :
    IsWLDigitalIso G₁ G₂ p ∧ Function.Surjective p := by
  have hcov : IsDigitalCoveringMap G₁ G₂ p := hp.isDigitalCoveringMap
  obtain ⟨hcont, hsurj, _⟩ := isDigitalCoveringMap_iff.mp hcov
  have hloc : G₁.IsLocalDigitalIso G₂ p :=
    (isDigitalCoveringMap_iff_isLocalDigitalIso hcont hsurj).mp hcov
  exact ⟨isWLDigitalIso_of_isLocalDigitalIso hloc, hsurj⟩

/-- **Corollary 4.3** (`\label{Han3.11}`, non-converse): There exists a WL-isomorphic surjection
that is not a Han pseudo-covering map, witnessed by $p : \mathbb{N}^* \to C_4$. -/
theorem exists_wlIso_surjective_not_hanPseudoCovering :
    ∃ p : ℕ → Fin 4,
      IsWLDigitalIso natLineGraph (cycleGraph 4) p ∧
      Function.Surjective p ∧
      ¬ IsHanPseudoCoveringMap natLineGraph (cycleGraph 4) p :=
  ⟨natCycleWrapMap 4,
    isWLDigitalIso_natCycleWrapMap le_rfl,
    natCycleWrapMap_surjective 4,
    not_isHanPseudoCoveringMap_natCycleWrapMap le_rfl⟩

/-- For any simple closed curve `s` of length `4 ≤ n` in a simple graph `G`,
`natSimpleClosedCurveWrapMap s` lacks the unique path lifting property onto
`G.induce (Set.range s)`. -/
theorem not_hasUniquePathLifting_natSimpleClosedCurveWrapMap {V : Type*} {G : SimpleGraph V}
    {n : ℕ} [NeZero n] (hn : 4 ≤ n) {s : Fin n → V} (hs : G.IsSimpleClosedCurve n s) :
    ¬ HasUniquePathLifting natLineGraph (G.induce (Set.range s))
      (natSimpleClosedCurveWrapMap s) := by
  intro hupl
  refine not_hasUniquePathLifting_natCycleWrapMap hn (hasUniquePathLifting_iff.mpr
    ⟨natCycleWrapMap_digitalContinuous (by omega), fun b₀ e₀ he₀ m f hf hf0 ↦ ?_⟩)
  let φ := hs.isoCycleGraph
  have he₀' : natSimpleClosedCurveWrapMap s e₀ = φ.symm b₀ :=
    φ.injective ((isoCycleGraph_natSimpleClosedCurveWrapMap hs e₀).trans
      (he₀.trans (φ.apply_symm_apply b₀).symm))
  have hf' : (digitalIntervalGraph 0 (m : ℤ)).DigitalContinuous (G.induce (Set.range s))
      (φ.symm ∘ f) :=
    (SimpleGraph.Digital.isDigitalIso_of_iso φ.symm).digitalContinuous.comp hf
  have hf0' : (φ.symm ∘ f) (digitalIntervalZero m) = φ.symm b₀ := congrArg φ.symm hf0
  obtain ⟨fLift, ⟨hlift, hfLift0⟩, huniq⟩ :=
    (hasUniquePathLifting_iff.mp hupl).2 (φ.symm b₀) e₀ he₀' m (φ.symm ∘ f) hf' hf0'
  obtain ⟨hfLift_cont, hfLift_comp⟩ := isDigitalPathLift_iff.mp hlift
  refine ⟨fLift, ⟨isDigitalPathLift_iff.mpr ⟨hfLift_cont, ?_⟩, hfLift0⟩,
    fun g ⟨hglift, hg0⟩ ↦ ?_⟩
  · funext t
    calc natCycleWrapMap n (fLift t)
        = φ (natSimpleClosedCurveWrapMap s (fLift t)) :=
          (isoCycleGraph_natSimpleClosedCurveWrapMap hs (fLift t)).symm
      _ = φ (φ.symm (f t)) := congrArg φ (congrFun hfLift_comp t)
      _ = f t := φ.apply_symm_apply (f t)
  · obtain ⟨hg_cont, hg_comp⟩ := isDigitalPathLift_iff.mp hglift
    refine huniq g ⟨isDigitalPathLift_iff.mpr ⟨hg_cont, ?_⟩, hg0⟩
    funext t
    apply φ.injective
    calc φ (natSimpleClosedCurveWrapMap s (g t))
        = natCycleWrapMap n (g t) := isoCycleGraph_natSimpleClosedCurveWrapMap hs (g t)
      _ = f t := congrFun hg_comp t
      _ = φ (φ.symm (f t)) := (φ.apply_symm_apply (f t)).symm

/-- For any simple closed curve `s` of length `4 ≤ n` in a simple graph `G`,
`natSimpleClosedCurveWrapMap s` is not a Han pseudo-covering map onto `G.induce (Set.range s)`. -/
theorem not_isHanPseudoCoveringMap_natSimpleClosedCurveWrapMap {V : Type*} {G : SimpleGraph V}
    {n : ℕ} [NeZero n] (hn : 4 ≤ n) {s : Fin n → V} (hs : G.IsSimpleClosedCurve n s) :
    ¬ IsHanPseudoCoveringMap natLineGraph (G.induce (Set.range s))
      (natSimpleClosedCurveWrapMap s) := by
  intro hp
  have hcov := hp.isDigitalCoveringMap
  obtain ⟨hcont, hsurj, _⟩ := isDigitalCoveringMap_iff.mp hcov
  have hloc : natLineGraph.IsLocalDigitalIso (G.induce (Set.range s))
      (natSimpleClosedCurveWrapMap s) :=
    (isDigitalCoveringMap_iff_isLocalDigitalIso hcont hsurj).mp hcov
  exact not_hasUniquePathLifting_natSimpleClosedCurveWrapMap hn hs
    (hasUniquePathLifting_of_isLocalDigitalIso hloc)

end Corollary4_3

/-! ### 5. Separation of Pakdaman Pseudocovering Maps and Non-Vacuity -/

section PakdamanSeparation

private lemma disjoint_natLineGraph_digitalNeighborhood_of_natCycleWrapMap_eq {n : ℕ} [NeZero n]
    (hn : 4 ≤ n) {e₁ e₂ : ℕ} (hne : e₁ ≠ e₂) (heq : natCycleWrapMap n e₁ = natCycleWrapMap n e₂) :
    Disjoint (natLineGraph.digitalNeighborhood e₁ 1) (natLineGraph.digitalNeighborhood e₂ 1) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rw [mem_natLineGraph_digitalNeighborhood_one, abs_le] at hz₁ hz₂
  have hmod : e₁ % n = e₂ % n := congrArg Fin.val heq
  have hdiff : |(e₁ : ℤ) - e₂| ≤ 2 := by rw [abs_le]; omega
  have hdvd : (n : ℤ) ∣ (e₁ : ℤ) - e₂ := by
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod]
    have hm : ((e₁ : ℤ) % n) = ((e₂ : ℤ) % n) := by exact_mod_cast hmod
    rw [hm, sub_self, Int.zero_emod]
  obtain ⟨k, hk⟩ := hdvd
  have hkz : k ≠ 0 := fun hk0 ↦ hne (by rw [hk0, mul_zero] at hk; omega)
  have hmul : (n : ℤ) ≤ |(e₁ : ℤ) - e₂| := by
    rw [hk, abs_mul, abs_of_nonneg (Int.natCast_nonneg n)]
    have habsk : 1 ≤ |k| := Int.one_le_abs hkz
    nlinarith
  omega

/-- For every `4 ≤ n`, `natCycleWrapMap n : ℕ → Fin n` is a Pakdaman pseudocovering map
(Definition 3.5, `\label{PakPseudocovering}`). -/
theorem isPakdamanPseudoCoveringMap_natCycleWrapMap {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    IsPakdamanPseudoCoveringMap natLineGraph (cycleGraph n) (natCycleWrapMap n) := by
  have hcont := natCycleWrapMap_digitalContinuous (by omega : 3 ≤ n)
  have hsurj := natCycleWrapMap_surjective n
  have hwl := isWLDigitalIso_natCycleWrapMap hn
  rw [isPakdamanPseudoCoveringMap_iff]
  refine ⟨hsurj, fun b ↦ ⟨((natCycleWrapMap n) ⁻¹' {b} : Set ℕ), Subtype.val, Subtype.range_coe,
    ?_, ?_, ?_⟩⟩
  · rintro z hz
    rw [Set.mem_iUnion] at hz
    rcases hz with ⟨⟨e, he⟩, hze⟩
    rw [Set.mem_preimage]
    have hmap := hcont.mapsTo_digitalNeighborhood e 1 hze
    rwa [he] at hmap
  · intro i j hij
    exact disjoint_natLineGraph_digitalNeighborhood_of_natCycleWrapMap_eq hn
      (Subtype.coe_ne_coe.mpr hij) (i.prop.trans j.prop.symm)
  · intro ⟨e, _⟩
    rw [isWLDigitalIso_def] at hwl
    exact hwl e

/-- For any simple closed curve `s` of length `4 ≤ n` in a simple graph `G`,
`natSimpleClosedCurveWrapMap s` is a Pakdaman pseudocovering map onto `G.induce (Set.range s)`. -/
theorem isPakdamanPseudoCoveringMap_natSimpleClosedCurveWrapMap {V : Type*} {G : SimpleGraph V}
    {n : ℕ} [NeZero n] {s : Fin n → V} (hs : G.IsSimpleClosedCurve n s) :
    IsPakdamanPseudoCoveringMap natLineGraph (G.induce (Set.range s))
      (natSimpleClosedCurveWrapMap s) := by
  have hwl := isWLDigitalIso_natSimpleClosedCurveWrapMap hs.1 hs
  have hcont := hwl.digitalContinuous
  have hsurj : Function.Surjective (natSimpleClosedCurveWrapMap s) := by
    intro b
    let k : Fin n := hs.isoCycleGraph b
    refine ⟨k.val, hs.isoCycleGraph.injective ?_⟩
    rw [isoCycleGraph_natSimpleClosedCurveWrapMap hs k.val]
    exact Fin.ext (Nat.mod_eq_of_lt k.isLt)
  rw [isPakdamanPseudoCoveringMap_iff]
  refine ⟨hsurj, fun b ↦ ⟨((natSimpleClosedCurveWrapMap s) ⁻¹' {b} : Set ℕ), Subtype.val,
    Subtype.range_coe, ?_, ?_, ?_⟩⟩
  · rintro z hz
    rw [Set.mem_iUnion] at hz
    rcases hz with ⟨⟨e, he⟩, hze⟩
    rw [Set.mem_preimage]
    have hmap := hcont.mapsTo_digitalNeighborhood e 1 hze
    rwa [he] at hmap
  · intro i j hij
    have hi : natCycleWrapMap n i.1 = hs.isoCycleGraph b := by
      have hi' : i.1 ∈ (natCycleWrapMap n) ⁻¹' {hs.isoCycleGraph b} := by
        rw [← preimage_singleton_natSimpleClosedCurveWrapMap hs b]
        exact i.prop
      exact hi'
    have hj : natCycleWrapMap n j.1 = hs.isoCycleGraph b := by
      have hj' : j.1 ∈ (natCycleWrapMap n) ⁻¹' {hs.isoCycleGraph b} := by
        rw [← preimage_singleton_natSimpleClosedCurveWrapMap hs b]
        exact j.prop
      exact hj'
    exact disjoint_natLineGraph_digitalNeighborhood_of_natCycleWrapMap_eq hs.1
      (Subtype.coe_ne_coe.mpr hij) (hi.trans hj.symm)
  · intro ⟨e, _⟩
    rw [isWLDigitalIso_def] at hwl
    exact hwl e

/-- Pakdaman's separation result (Section 3, Definition 3.5 `\label{PakPseudocovering}` vs.
Definition 2.3 `\label{coveringDef}`): there exists a Pakdaman pseudocovering map that is not a
digital covering map and lacks unique path lifting, witnessed by $p : \mathbb{N}^* \to C_4$. -/
theorem exists_isPakdamanPseudoCoveringMap_not_isDigitalCoveringMap :
    ∃ p : ℕ → Fin 4,
      natLineGraph.DigitalContinuous (cycleGraph 4) p ∧
      IsPakdamanPseudoCoveringMap natLineGraph (cycleGraph 4) p ∧
      ¬ HasUniquePathLifting natLineGraph (cycleGraph 4) p ∧
      ¬ IsDigitalCoveringMap natLineGraph (cycleGraph 4) p :=
  ⟨natCycleWrapMap 4,
    natCycleWrapMap_digitalContinuous (by decide : 3 ≤ 4),
    isPakdamanPseudoCoveringMap_natCycleWrapMap le_rfl,
    not_hasUniquePathLifting_natCycleWrapMap le_rfl,
    fun hcov ↦ not_hasUniquePathLifting_natCycleWrapMap le_rfl
      (hasUniquePathLifting_of_isLocalDigitalIso
        ((isDigitalCoveringMap_iff_isLocalDigitalIso
          (natCycleWrapMap_digitalContinuous (by decide : 3 ≤ 4))
          (natCycleWrapMap_surjective 4)).mp hcov))⟩

/-- Positive intended-domain witness: the infinite-sheeted wrapping map
`intCycleWrapMap 4 : ℤ → Fin 4` from `intLineGraph` onto `cycleGraph 4` satisfies
`IsDigitalCoveringMap`, `IsHanPseudoCoveringMap`, `IsPLDigitalIso`, `IsWLDigitalIso`,
`IsPakdamanPseudoCoveringMap`, and `HasUniquePathLifting`. -/
theorem intCycleWrapMap_four_witnesses :
    IsDigitalCoveringMap intLineGraph (cycleGraph 4) (intCycleWrapMap 4) ∧
      IsHanPseudoCoveringMap intLineGraph (cycleGraph 4) (intCycleWrapMap 4) ∧
      IsPLDigitalIso intLineGraph (cycleGraph 4) (intCycleWrapMap 4) ∧
      IsWLDigitalIso intLineGraph (cycleGraph 4) (intCycleWrapMap 4) ∧
      IsPakdamanPseudoCoveringMap intLineGraph (cycleGraph 4) (intCycleWrapMap 4) ∧
      HasUniquePathLifting intLineGraph (cycleGraph 4) (intCycleWrapMap 4) := by
  have hloc : intLineGraph.IsLocalDigitalIso (cycleGraph 4) (intCycleWrapMap 4) :=
    isLocalDigitalIso_intCycleWrapMap le_rfl
  have hcont : intLineGraph.DigitalContinuous (cycleGraph 4) (intCycleWrapMap 4) :=
    hloc.digitalContinuous
  have hsurj : Function.Surjective (intCycleWrapMap 4) := intCycleWrapMap_surjective 4
  have hcov : IsDigitalCoveringMap intLineGraph (cycleGraph 4) (intCycleWrapMap 4) :=
    (isDigitalCoveringMap_iff_isLocalDigitalIso hcont hsurj).mpr hloc
  have hhan : IsHanPseudoCoveringMap intLineGraph (cycleGraph 4) (intCycleWrapMap 4) :=
    ((digitalCoveringMap_tfae hcont hsurj).out 1 3).mp hcov
  exact ⟨hcov, hhan, isPLDigitalIso_of_isLocalDigitalIso hloc,
    isWLDigitalIso_of_isLocalDigitalIso hloc, hcov.isPakdamanPseudoCoveringMap,
    hasUniquePathLifting_of_isLocalDigitalIso hloc⟩

/-- Standing-hypothesis non-vacuity witness for Section 4: `n = 4` with `cycleGraph 4`, `id`, and
`natCycleWrapMap 4` simultaneously inhabits all standing hypotheses (`NeZero n`, `4 ≤ n`,
`IsSimpleClosedCurve`, `DigitalContinuous`, `Function.Surjective`, and `IsWLDigitalIso`). -/
theorem section4_standing_hypotheses_nonvacuous :
    ∃ (n : ℕ) (_ : NeZero n),
      4 ≤ n ∧
      (cycleGraph n).IsSimpleClosedCurve n id ∧
      natLineGraph.DigitalContinuous (cycleGraph n) (natCycleWrapMap n) ∧
      Function.Surjective (natCycleWrapMap n) ∧
      IsWLDigitalIso natLineGraph (cycleGraph n) (natCycleWrapMap n) :=
  ⟨4, inferInstance, le_rfl, isSimpleClosedCurve_cycleGraph_id le_rfl,
    natCycleWrapMap_digitalContinuous (by decide : 3 ≤ 4),
    natCycleWrapMap_surjective 4, isWLDigitalIso_natCycleWrapMap le_rfl⟩

end PakdamanSeparation

end Papers.arxiv_2601_08949
