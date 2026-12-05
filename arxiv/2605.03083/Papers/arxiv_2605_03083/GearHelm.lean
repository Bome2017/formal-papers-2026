module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob A White, "Cyclic Sieving Phenomenon
   for Independent sets of graphs", arXiv:2605.03083 (v1), https://arxiv.org/abs/2605.03083.
   Original paper copyright (c) 2026 Jacob A White, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2605_03083.CyclePowers
public import Papers.arxiv_2605_03083.Whiskering

import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases

/-!
# Cyclic Sieving Phenomenon for Whiskered Cycles, Gear Graphs, and Helm Graphs

This module formalizes in Lean under standard Lean axioms the cyclic sieving theorems, explicit
root-of-unity evaluations, orbit decompositions, and concrete counterexamples for whiskered cycle
graphs, gear graphs $G_n$, and helm graphs $H_n$:

1. **Full-range cycle CSP polynomials**: proves that for `[NeZero n]` and every `j < n` (including
   $j = 0$ and the empty range $n < 2 j$ where $j < n$), `cyclePowerCSPPoly n 1 j` is a cyclic
   sieving polynomial for `↥((SimpleGraph.cycleGraph n).indepSetSet j)` under cyclic rotation by
   `Multiplicative (ZMod n)` without encountering vanishing $q$-integer denominators, and defines
   the totalized helper `cycleIndepCSPPoly` covering all `j : ℕ` when $2 \le n$.
2. **Whiskering of $C_6$ at $k = 3$**: defines `whiskerCycleSixPoly`, proves the cyclic sieving
   phenomenon for $3$-independent sets of `(SimpleGraph.cycleGraph 6).coronaK1` under
   `Multiplicative (ZMod 6)`, and evaluates `whiskerCycleSixPoly` at primitive roots of unity of
   orders $2$, $6$, and $3$.
3. **Gear graphs $G_n$ and index-$2$ cyclic rotation**: defines `gearGraph n` on
   `Option (Fin (2 * n))` together with its literal `[0, 2n]` vertex presentation `gearGraphFin n`
   and graph isomorphism `gearGraphIsoFinSucc`, constructs the index-$2$ cyclic subgroup
   `evenRotationSubgroup n` via `gearDoubleHom n`, establishes equivariant graph isomorphisms
   identifying $G_n \setminus \{2n\} \cong C_{2n}$ and $G_n \setminus N[2n] \cong \overline{K}_n$,
   and proves the gear-graph cyclic sieving theorem for $0 < k < 2n$, along with the $G_3$
   benchmark analysis and counterexamples.
4. **Helm graphs $H_n$**: defines `helmGraph n` on `Option (Fin n ⊕ Fin n)` from
   `(SimpleGraph.cycleGraph n).coronaK1`, establishes `Multiplicative (ZMod n)`-equivariant graph
   isomorphisms $H_n \setminus \{x\} \cong w(C_n)$ and $H_n \setminus N[x] \cong \overline{K}_n$,
   proves the helm-graph cyclic sieving theorem both in the denominator-safe range $0 < k < n$ and
   across all $0 < k$ for $2 \le n$, and analyzes the $H_6, k = 3$ benchmark and half-turn
   evaluation.

## Main declarations

* **Full-range cycle CSP**:
  `Papers.arxiv_2605_03083.exhibitsCSP_cycleGraph_of_lt`,
  `Papers.arxiv_2605_03083.cycleIndepCSPPoly`,
  `Papers.arxiv_2605_03083.exhibitsCSP_cycleGraph_of_two_le`.
* **Whiskering benchmark on $C_6$ ($k = 3$)**:
  `Papers.arxiv_2605_03083.whiskerCycleSixPoly`,
  `Papers.arxiv_2605_03083.exhibitsCSP_whiskerCycleSix`,
  `Papers.arxiv_2605_03083.eval_whiskerCycleSixPoly_of_order_two`,
  `Papers.arxiv_2605_03083.eval_whiskerCycleSixPoly_of_order_six`,
  `Papers.arxiv_2605_03083.eval_whiskerCycleSixPoly_of_order_three`.
* **Gear graphs $G_n$, index-$2$ rotation subgroup, and $G_3$ benchmark**:
  `Papers.arxiv_2605_03083.gearGraph`,
  `Papers.arxiv_2605_03083.gearGraphFin`,
  `Papers.arxiv_2605_03083.gearGraphIsoFinSucc`,
  `Papers.arxiv_2605_03083.gearDoubleHom`,
  `Papers.arxiv_2605_03083.evenRotationSubgroup`,
  `Papers.arxiv_2605_03083.evenRotationSubgroupMulEquiv`,
  `Papers.arxiv_2605_03083.natCard_evenRotationSubgroup`,
  `Papers.arxiv_2605_03083.index_evenRotationSubgroup`,
  `Papers.arxiv_2605_03083.instIsIsometricActionGearGraph`,
  `Papers.arxiv_2605_03083.gearDeleteNoneIso`,
  `Papers.arxiv_2605_03083.gearDeleteClosedNeighborhoodNoneIso`,
  `Papers.arxiv_2605_03083.gearGraphCSPPoly`,
  `Papers.arxiv_2605_03083.exhibitsCSP_gearGraph`,
  `Papers.arxiv_2605_03083.gearThreeExamplePoly`,
  `Papers.arxiv_2605_03083.gearThreeExamplePoly_eq`,
  `Papers.arxiv_2605_03083.exhibitsCSP_gearGraph_three`,
  `Papers.arxiv_2605_03083.not_isIndepSet_gearThree_02none`,
  `Papers.arxiv_2605_03083.natCard_indepSetSet_gearThree_two`,
  `Papers.arxiv_2605_03083.not_exhibitsCSP_gearThree_two`.
* **Helm graphs $H_n$ and $H_6$ benchmark**:
  `Papers.arxiv_2605_03083.helmGraph`,
  `Papers.arxiv_2605_03083.instIsIsometricActionHelmGraph`,
  `Papers.arxiv_2605_03083.helmDeleteNoneIso`,
  `Papers.arxiv_2605_03083.helmDeleteClosedNeighborhoodNoneIso`,
  `Papers.arxiv_2605_03083.helmGraphCSPPoly`,
  `Papers.arxiv_2605_03083.exhibitsCSP_helmGraph`,
  `Papers.arxiv_2605_03083.exhibitsCSP_helmGraph_of_two_le`,
  `Papers.arxiv_2605_03083.helmSixExamplePoly`,
  `Papers.arxiv_2605_03083.exhibitsCSP_helmGraph_six`,
  `Papers.arxiv_2605_03083.eval_neg_one_helmSixExamplePoly`,
  `Papers.arxiv_2605_03083.eval_neg_one_helmSixExamplePoly_ne_six`,
  `Papers.arxiv_2605_03083.natCard_fixedBy_helmSix_three_halfTurn`.

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2605.03083v1`):

* Section 3, lines 664–666 (Example 9, whiskering of $C_6$ at $k = 3$): `whiskerCycleSixPoly`,
  `exhibitsCSP_whiskerCycleSix`, `eval_whiskerCycleSixPoly_of_order_two`,
  `eval_whiskerCycleSixPoly_of_order_six`, `eval_whiskerCycleSixPoly_of_order_three`.
* Section 4, lines 673–726 (Gear graph $G_n$, Figure 1, and Proposition 10): `gearGraph`,
  `gearGraphFin`, `gearGraphIsoFinSucc`, `gearDoubleHom`, `evenRotationSubgroup`,
  `evenRotationSubgroupMulEquiv`, `natCard_evenRotationSubgroup`, `index_evenRotationSubgroup`,
  `instIsIsometricActionGearGraph`, `gearDeleteNoneIso`, `gearDeleteClosedNeighborhoodNoneIso`,
  `gearGraphCSPPoly`, `exhibitsCSP_gearGraph`.
* Section 4, lines 727–729 (Example 11, $G_3$ at $k = 3$): `gearThreeExamplePoly`,
  `gearThreeExamplePoly_eq`, `eval_one_gearThreeExamplePoly`,
  `eval_gearThreeExamplePoly_of_order_three`, `exhibitsCSP_gearGraph_three`,
  `mem_fixedPoints_gearThree_024`, `mem_fixedPoints_gearThree_135`,
  `stabilizer_gearThree_13none_eq_bot`, `natCard_orbit_gearThree_13none`.
* Section 4, lines 790–799 (Helm graph $H_n$, Figure 2, Proposition 12, and Example 13):
  `helmGraph`, `instIsIsometricActionHelmGraph`, `helmDeleteNoneIso`,
  `helmDeleteClosedNeighborhoodNoneIso`, `helmGraphCSPPoly`, `exhibitsCSP_helmGraph`,
  `exhibitsCSP_helmGraph_of_two_le`, `helmSixExamplePoly`, `exhibitsCSP_helmGraph_six`,
  `eval_helmSixExamplePoly_of_order_six`, `eval_helmSixExamplePoly_of_order_three`.

## Formalization Notes

* In `arxiv.tex` (`arXiv:2605.03083v1`), Section 4, Example 11,
  lines 727–729, the text sets $n = 3, k = 3$ on $G_3$, writes that $\{0, 2, 6\}$ generates a free
  orbit of size $3$, and concludes that $(\mathcal{I}_2(G_3), \mathcal{C}_3, f(q))$ exhibits the
  CSP with $f(q) = 2 + q + q^2 + q^3$. In $G_3$, central vertex $6$ (`none`) is adjacent to even
  cycle vertices $0, 2, 4$, so $\{0, 2, 6\}$ is not an independent set
  (`not_isIndepSet_gearThree_02none`), whereas $\{1, 3, 6\}$ (`{some 1, some 3, none}`) generates
  the free size-$3$ orbit (`stabilizer_gearThree_13none_eq_bot`, `natCard_orbit_gearThree_13none`);
  moreover, $|\mathcal{I}_2(G_3)| = 12 \neq 5 = f(1)$ (`natCard_indepSetSet_gearThree_two`), so the
  CSP holds for $\mathcal{I}_3(G_3)$ (`exhibitsCSP_gearGraph_three`) rather than
  $\mathcal{I}_2(G_3)$ (`not_exhibitsCSP_gearThree_two`).
* In `arxiv.tex` (`arXiv:2605.03083v1`), Section 4, Example 13,
  lines 796–799, the text states $f(-1) = 6$ for the $k = 3$ helm-graph polynomial $f(q)$ on $H_6$.
  Since $\binom{6}{2}_{q = -1} = \binom{3}{1} = 3$ and the $w(C_6)$ contribution vanishes at
  $q = -1$, the actual value is $f(-1) = 3 \neq 6$ (`eval_neg_one_helmSixExamplePoly`,
  `eval_neg_one_helmSixExamplePoly_ne_six`), matching the $3$ independent sets in
  $\mathcal{I}_3(H_6)$ fixed by the order-$2$ rotation on $H_6$
  (`natCard_fixedBy_helmSix_three_halfTurn`), so $(\mathcal{I}_3(H_6), \mathfrak{C}_6, f(q))$
  exhibits the CSP (`exhibitsCSP_helmGraph_six`).
-/

public section

namespace Papers.arxiv_2605_03083

/-! ### 1. Full-Range Cycle Graph CSP Polynomials -/

private def cyclePowerOneIso (n : ℕ) :
    (SimpleGraph.cycleGraph n).graphPower 1 ≃g SimpleGraph.cycleGraph n where
  toEquiv := Equiv.refl (Fin n)
  map_rel_iff' := by
    intro u v
    simp [SimpleGraph.graphPower_one]

private lemma isEmpty_indepSetSet_cycleGraph_of_lt {n j : ℕ} (hj2 : 2 ≤ j) (hlt : n < 2 * j) :
    IsEmpty ↥((SimpleGraph.cycleGraph n).indepSetSet j) := by
  refine ⟨fun ⟨S, hS⟩ ↦ ?_⟩
  have hS' : ((SimpleGraph.cycleGraph n).graphPower 1).IsNIndepSet j S := by
    rwa [SimpleGraph.graphPower_one]
  have hmem : S ∈ ((SimpleGraph.cycleGraph n).graphPower 1).indepSetFinset j :=
    SimpleGraph.mem_indepSetFinset_iff.mpr hS'
  have hemp : ((SimpleGraph.cycleGraph n).graphPower 1).indepSetFinset j = ∅ :=
    indepSetFinset_cycleGraph_graphPower_eq_empty_of_lt hj2 (by simpa using hlt)
  rw [hemp] at hmem
  exact Finset.notMem_empty S hmem

/-- For `[NeZero n]` and every `j < n`, the $j$-independent sets of `SimpleGraph.cycleGraph n`
exhibit the cyclic sieving phenomenon under `Multiplicative (ZMod n)` with respect to
`cyclePowerCSPPoly n 1 j`. -/
theorem exhibitsCSP_cycleGraph_of_lt {n : ℕ} [NeZero n] {j : ℕ} (hj : j < n) :
    ExhibitsCSP ↥((SimpleGraph.cycleGraph n).indepSetSet j)
      (Multiplicative (ZMod n)) (cyclePowerCSPPoly n 1 j) := by
  by_cases h2j : 2 * j ≤ n
  · have hcsp := exhibitsCSP_cycleGraph_graphPower_of_mul_le (n := n) (r := 1) (k := j) h2j
    exact (exhibitsCSP_indepSetSet_iff_of_iso (cyclePowerOneIso n) (fun _ _ ↦ rfl) j _).mp hcsp
  · have hj2 : 2 ≤ j := by omega
    have hlt : n < 2 * j := by omega
    have _ : IsEmpty ↥((SimpleGraph.cycleGraph n).indepSetSet j) :=
      isEmpty_indepSetSet_cycleGraph_of_lt hj2 hlt
    have hm : 0 < n - 1 * j := by omega
    have hne : QAnalogue.polyQInt ℂ (n - 1 * j) ≠ 0 := (QAnalogue.monic_polyQInt ℂ hm).ne_zero
    have hmul := mul_cyclePowerCSPPoly_eq (n := n) (r := 1) (k := j) (by omega)
    rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_eq_zero_of_lt _ (by omega : n - 1 * j < j),
      mul_zero] at hmul
    have hzero : cyclePowerCSPPoly n 1 j = 0 :=
      mul_left_cancel₀ hne (hmul.trans (mul_zero _).symm)
    rw [hzero]
    exact exhibitsCSP_of_isEmpty _ _

/-- Totalized cycle independent-set CSP polynomial, equal to `cyclePowerCSPPoly n 1 j` for `j < n`
and `0` for `n ≤ j`. -/
noncomputable def cycleIndepCSPPoly (n j : ℕ) : Polynomial ℂ :=
  if j < n then cyclePowerCSPPoly n 1 j else 0

/-- Definitional unfolding of `cycleIndepCSPPoly`. -/
lemma cycleIndepCSPPoly_def (n j : ℕ) :
    cycleIndepCSPPoly n j = if j < n then cyclePowerCSPPoly n 1 j else 0 := by
  rfl

/-- Value of `cycleIndepCSPPoly n j` when `j < n`. -/
@[simp, grind =]
lemma cycleIndepCSPPoly_of_lt {n j : ℕ} (hj : j < n) :
    cycleIndepCSPPoly n j = cyclePowerCSPPoly n 1 j := by
  rw [cycleIndepCSPPoly_def, ite_eq_left_iff.mpr fun h ↦ absurd hj h]

/-- Vanishing of `cycleIndepCSPPoly n j` when `n ≤ j`. -/
@[simp, grind =]
lemma cycleIndepCSPPoly_of_le {n j : ℕ} (hj : n ≤ j) :
    cycleIndepCSPPoly n j = 0 := by
  rw [cycleIndepCSPPoly_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hj)]

/-- For $2 \le n$, `cycleIndepCSPPoly n j` is a cyclic sieving polynomial for
`↥((SimpleGraph.cycleGraph n).indepSetSet j)` for every `j : ℕ`. -/
theorem exhibitsCSP_cycleGraph_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) (j : ℕ) :
    ExhibitsCSP ↥((SimpleGraph.cycleGraph n).indepSetSet j)
      (Multiplicative (ZMod n)) (cycleIndepCSPPoly n j) := by
  by_cases hj : j < n
  · rw [cycleIndepCSPPoly_of_lt hj]
    exact exhibitsCSP_cycleGraph_of_lt hj
  · have hnj : n ≤ j := not_lt.mp hj
    rw [cycleIndepCSPPoly_of_le hnj]
    have _ : IsEmpty ↥((SimpleGraph.cycleGraph n).indepSetSet j) :=
      isEmpty_indepSetSet_cycleGraph_of_lt (by omega) (by omega)
    exact exhibitsCSP_of_isEmpty _ _

/-! ### 2. Whiskering Benchmark on $C_6$ at $k = 3$ -/

/-- The cyclic sieving polynomial
$\binom{6}{3}_q + \frac{[6]_q}{[5]_q}\binom{5}{1}_q\binom{5}{2}_q +
\frac{[6]_q}{[4]_q}\binom{4}{2}_q\binom{4}{1}_q + \frac{[6]_q}{[3]_q}\binom{3}{3}_q$
for $3$-independent sets of the whiskered $6$-cycle `(SimpleGraph.cycleGraph 6).coronaK1`. -/
noncomputable def whiskerCycleSixPoly : Polynomial ℂ :=
  QAnalogue.polyQBinom ℂ 6 3 +
    cyclePowerCSPPoly 6 1 1 * QAnalogue.polyQBinom ℂ 5 2 +
    cyclePowerCSPPoly 6 1 2 * QAnalogue.polyQBinom ℂ 4 1 +
    cyclePowerCSPPoly 6 1 3

/-- Definitional unfolding of `whiskerCycleSixPoly`. -/
lemma whiskerCycleSixPoly_def :
    whiskerCycleSixPoly =
      QAnalogue.polyQBinom ℂ 6 3 +
        cyclePowerCSPPoly 6 1 1 * QAnalogue.polyQBinom ℂ 5 2 +
        cyclePowerCSPPoly 6 1 2 * QAnalogue.polyQBinom ℂ 4 1 +
        cyclePowerCSPPoly 6 1 3 := by
  rfl

private lemma whiskerCycleSixPoly_eq_sum :
    whiskerCycleSixPoly =
      ∑ j ∈ Finset.range (3 + 1),
        cyclePowerCSPPoly 6 1 j * QAnalogue.polyQBinom ℂ (6 - j) (3 - j) := by
  simp [whiskerCycleSixPoly_def, Finset.sum_range_succ]

/-- The $3$-independent sets of `(SimpleGraph.cycleGraph 6).coronaK1` under cyclic rotation by
`Multiplicative (ZMod 6)` exhibit the cyclic sieving phenomenon with respect to
`whiskerCycleSixPoly`. -/
theorem exhibitsCSP_whiskerCycleSix :
    ExhibitsCSP ↥(((SimpleGraph.cycleGraph 6).coronaK1).indepSetSet 3)
      (Multiplicative (ZMod 6)) whiskerCycleSixPoly := by
  rw [whiskerCycleSixPoly_eq_sum]
  simpa [Fintype.card_fin] using
    exhibitsCSP_coronaK1 (V := Fin 6) (C := Multiplicative (ZMod 6))
      (G := SimpleGraph.cycleGraph 6) 3 (fun j ↦ cyclePowerCSPPoly 6 1 j)
      (fun j hj ↦ exhibitsCSP_cycleGraph_of_lt (by omega))

/-- At any primitive square root of unity `ω : ℂ`, `whiskerCycleSixPoly` evaluates to `0`. -/
theorem eval_whiskerCycleSixPoly_of_order_two {ω : ℂ} (hω : IsPrimitiveRoot ω 2) :
    whiskerCycleSixPoly.eval ω = 0 := by
  rw [whiskerCycleSixPoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul]
  rw [eval_polyQBinom_primitiveRoot (n := 6) 3 (by decide) (by decide) hω,
    eval_cyclePowerCSPPoly_primitiveRoot_of_lt (n := 6) (r := 1) (k := 1)
      (by decide) (by decide) (by decide) hω,
    eval_polyQBinom_primitiveRoot (n := 4) 1 (by decide) (by decide) hω,
    eval_cyclePowerCSPPoly_primitiveRoot_of_lt (n := 6) (r := 1) (k := 3)
      (by decide) (by decide) (by decide) hω]
  norm_num

/-- At any primitive sixth root of unity `ω : ℂ`, `whiskerCycleSixPoly` evaluates to `0`. -/
theorem eval_whiskerCycleSixPoly_of_order_six {ω : ℂ} (hω : IsPrimitiveRoot ω 6) :
    whiskerCycleSixPoly.eval ω = 0 := by
  rw [whiskerCycleSixPoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul]
  rw [eval_polyQBinom_primitiveRoot (n := 6) 3 (by decide) dvd_rfl hω,
    eval_cyclePowerCSPPoly_primitiveRoot_of_lt (n := 6) (r := 1) (k := 1)
      (by decide) dvd_rfl (by decide) hω,
    eval_cyclePowerCSPPoly_primitiveRoot_of_lt (n := 6) (r := 1) (k := 2)
      (by decide) dvd_rfl (by decide) hω,
    eval_cyclePowerCSPPoly_primitiveRoot_of_lt (n := 6) (r := 1) (k := 3)
      (by decide) dvd_rfl (by decide) hω]
  norm_num

/-- At any primitive cube root of unity `ω : ℂ`, `whiskerCycleSixPoly` evaluates to `4`. -/
theorem eval_whiskerCycleSixPoly_of_order_three {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    whiskerCycleSixPoly.eval ω = 4 := by
  rw [whiskerCycleSixPoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul]
  rw [eval_polyQBinom_primitiveRoot (n := 6) 3 (by decide) (by decide) hω,
    eval_cyclePowerCSPPoly_primitiveRoot_of_lt (n := 6) (r := 1) (k := 1)
      (by decide) (by decide) (by decide) hω,
    eval_cyclePowerCSPPoly_primitiveRoot_of_lt (n := 6) (r := 1) (k := 2)
      (by decide) (by decide) (by decide) hω,
    eval_cyclePowerCSPPoly_primitiveRoot_of_lt (n := 6) (r := 1) (k := 3)
      (by decide) (by decide) (by decide) hω]
  norm_num

/-! ### 3. Gear Graphs $G_n$, Index-$2$ Rotation Subgroup, and Gear-Graph CSP -/

/-- The gear graph $G_n$ on `Option (Fin (2 * n))`, obtained from `SimpleGraph.cycleGraph (2 * n)`
on `some v` by adjoining a central vertex `none` adjacent to every even cycle vertex `some v`
(`Even v.val`). -/
def gearGraph (n : ℕ) : SimpleGraph (Option (Fin (2 * n))) where
  Adj u v :=
    match u, v with
    | some a, some b => (SimpleGraph.cycleGraph (2 * n)).Adj a b
    | none, some b => Even b.val
    | some a, none => Even a.val
    | none, none => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | none => exact h
    | some a => exact (SimpleGraph.cycleGraph (2 * n)).loopless.irrefl a h⟩

/-- Definitional unfolding of `gearGraph`. -/
lemma gearGraph_def (n : ℕ) :
    gearGraph n =
      { Adj := fun u v ↦
          match u, v with
          | some a, some b => (SimpleGraph.cycleGraph (2 * n)).Adj a b
          | none, some b => Even b.val
          | some a, none => Even a.val
          | none, none => False
        symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [SimpleGraph.adj_comm]⟩
        loopless := ⟨fun u h ↦ by
          cases u with
          | none => exact h
          | some a => exact (SimpleGraph.cycleGraph (2 * n)).loopless.irrefl a h⟩ } := by
  rfl

/-- Adjacency characterization of `gearGraph n`. -/
theorem gearGraph_adj {n : ℕ} {u v : Option (Fin (2 * n))} :
    (gearGraph n).Adj u v ↔
      match u, v with
      | some a, some b => (SimpleGraph.cycleGraph (2 * n)).Adj a b
      | none, some b => Even b.val
      | some a, none => Even a.val
      | none, none => False := by
  rfl

/-- Adjacency between two cycle vertices in `gearGraph n`. -/
@[simp, grind =]
lemma gearGraph_adj_some_some (n : ℕ) (a b : Fin (2 * n)) :
    (gearGraph n).Adj (some a) (some b) ↔ (SimpleGraph.cycleGraph (2 * n)).Adj a b := by
  rfl

/-- Adjacency between the central vertex `none` and a cycle vertex `some b` in `gearGraph n`. -/
@[simp, grind =]
lemma gearGraph_adj_none_some (n : ℕ) (b : Fin (2 * n)) :
    (gearGraph n).Adj none (some b) ↔ Even b.val := by
  rfl

/-- Adjacency between a cycle vertex `some a` and the central vertex `none` in `gearGraph n`. -/
@[simp, grind =]
lemma gearGraph_adj_some_none (n : ℕ) (a : Fin (2 * n)) :
    (gearGraph n).Adj (some a) none ↔ Even a.val := by
  rfl

/-- Irreflexivity of `gearGraph n` at `none`. -/
lemma not_gearGraph_adj_none_none (n : ℕ) :
    ¬ (gearGraph n).Adj none none := by
  exact id

/-- Decidable adjacency relation on `gearGraph n`. -/
instance instDecidableRelGearGraphAdj (n : ℕ) : DecidableRel (gearGraph n).Adj
  | some a, some b =>
    decidable_of_iff (((SimpleGraph.cycleGraph (2 * n)).graphPower 1).Adj a b)
      (by rw [SimpleGraph.graphPower_one, gearGraph_adj_some_some])
  | none, some b => decidable_of_iff (Even b.val) (gearGraph_adj_none_some n b).symm
  | some a, none => decidable_of_iff (Even a.val) (gearGraph_adj_some_none n a).symm
  | none, none => decidable_of_iff False (by simp)

/-- Literal vertex-interval model of the gear graph $G_n$ on `Fin (2 * n + 1)` ($[0, 2n]$),
extending `SimpleGraph.cycleGraph (2 * n)` on $[0, 2n - 1]$ by edges between `Fin.last (2 * n)`
($2n$) and $2i$ for $i \in [0, n - 1]$. -/
def gearGraphFin (n : ℕ) : SimpleGraph (Fin (2 * n + 1)) where
  Adj u v :=
    if hu : u.val < 2 * n then
      if hv : v.val < 2 * n then
        (SimpleGraph.cycleGraph (2 * n)).Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else
        ∃ i : Fin n, u.val = 2 * i.val
    else
      if v.val < 2 * n then
        ∃ i : Fin n, v.val = 2 * i.val
      else
        False
  symm := ⟨fun (u : Fin (2 * n + 1)) (v : Fin (2 * n + 1)) h ↦ by
    by_cases hu : u.val < 2 * n <;> by_cases hv : v.val < 2 * n <;>
      simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun (u : Fin (2 * n + 1)) h ↦ by
    by_cases hu : u.val < 2 * n
    · simp only [hu, ↓reduceDIte] at h
      exact (SimpleGraph.cycleGraph (2 * n)).loopless.irrefl ⟨u.val, hu⟩ h
    · simp only [hu, ↓reduceDIte, ↓reduceIte] at h⟩

/-- Definitional unfolding of `gearGraphFin`. -/
lemma gearGraphFin_def (n : ℕ) :
    gearGraphFin n =
      { Adj := fun u v ↦
          if hu : u.val < 2 * n then
            if hv : v.val < 2 * n then
              (SimpleGraph.cycleGraph (2 * n)).Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
            else
              ∃ i : Fin n, u.val = 2 * i.val
          else
            if v.val < 2 * n then
              ∃ i : Fin n, v.val = 2 * i.val
            else
              False
        symm := ⟨fun (u : Fin (2 * n + 1)) (v : Fin (2 * n + 1)) h ↦ by
          by_cases hu : u.val < 2 * n <;> by_cases hv : v.val < 2 * n <;>
            simp_all [SimpleGraph.adj_comm]⟩
        loopless := ⟨fun (u : Fin (2 * n + 1)) h ↦ by
          by_cases hu : u.val < 2 * n
          · simp only [hu, ↓reduceDIte] at h
            exact (SimpleGraph.cycleGraph (2 * n)).loopless.irrefl ⟨u.val, hu⟩ h
          · simp only [hu, ↓reduceDIte, ↓reduceIte] at h⟩ } := by
  rfl

private lemma even_fin_two_mul_iff {n : ℕ} (v : Fin (2 * n)) :
    Even v.val ↔ ∃ i : Fin n, v.val = 2 * i.val := by
  constructor
  · rintro ⟨m, hm⟩
    have hm_lt : m < n := by have := v.isLt; omega
    exact ⟨⟨m, hm_lt⟩, by dsimp; omega⟩
  · rintro ⟨i, hi⟩
    exact ⟨i.val, by omega⟩

/-- Graph isomorphism identifying `gearGraph n` on `Option (Fin (2 * n))` with `gearGraphFin n` on
`Fin (2 * n + 1)` by sending `some v` to `v.castSucc` and `none` to `Fin.last (2 * n)`. -/
def gearGraphIsoFinSucc (n : ℕ) : gearGraph n ≃g gearGraphFin n where
  toEquiv :=
    { toFun := fun u ↦
        match u with
        | some v => v.castSucc
        | none => Fin.last (2 * n)
      invFun := fun w ↦
        if hw : w.val < 2 * n then some ⟨w.val, hw⟩ else none
      left_inv := fun u ↦ by
        cases u with
        | some v => simp [v.isLt]
        | none => simp
      right_inv := fun w ↦ by
        by_cases hw : w.val < 2 * n
        · simp [hw]
        · apply Fin.ext
          have := w.isLt
          simp only [hw, ↓reduceDIte, Fin.val_last]
          omega }
  map_rel_iff' := by
    rintro (_ | a) (_ | b)
    · simp [gearGraphFin]
    · simp [gearGraphFin, b.isLt, even_fin_two_mul_iff]
    · simp [gearGraphFin, a.isLt, even_fin_two_mul_iff]
    · simp [gearGraphFin, a.isLt, b.isLt]

/-- Image of `some v` under `gearGraphIsoFinSucc n`. -/
@[simp, grind =]
lemma gearGraphIsoFinSucc_some (n : ℕ) (v : Fin (2 * n)) :
    gearGraphIsoFinSucc n (some v) = v.castSucc := by
  rfl

/-- Image of `none` under `gearGraphIsoFinSucc n`. -/
@[simp, grind =]
lemma gearGraphIsoFinSucc_none (n : ℕ) :
    gearGraphIsoFinSucc n none = Fin.last (2 * n) := by
  rfl

/-- Doubling group homomorphism `Multiplicative (ZMod n) →* Multiplicative (ZMod (2 * n))` sending
`ofAdd a` to `ofAdd (2 * a.val : ZMod (2 * n))`. -/
def gearDoubleHom (n : ℕ) [NeZero n] :
    Multiplicative (ZMod n) →* Multiplicative (ZMod (2 * n)) where
  toFun g := Multiplicative.ofAdd ((2 * (Multiplicative.toAdd g).val : ℕ) : ZMod (2 * n))
  map_one' := by simp
  map_mul' g₁ g₂ := by
    apply Multiplicative.toAdd.injective
    change ((2 * (Multiplicative.toAdd (g₁ * g₂)).val : ℕ) : ZMod (2 * n)) =
      ((2 * (Multiplicative.toAdd g₁).val : ℕ) : ZMod (2 * n)) +
        ((2 * (Multiplicative.toAdd g₂).val : ℕ) : ZMod (2 * n))
    rw [toAdd_mul]
    let a := Multiplicative.toAdd g₁
    let b := Multiplicative.toAdd g₂
    have hab : (a + b).val = (a.val + b.val) % n := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, ← Nat.cast_add]
      exact ZMod.val_natCast n (a.val + b.val)
    have hdiv := Nat.div_add_mod (a.val + b.val) n
    have hmul : 2 * (a.val + b.val) = (2 * n) * ((a.val + b.val) / n) + 2 * (a + b).val := by
      calc
        2 * (a.val + b.val)
            = 2 * (n * ((a.val + b.val) / n) + (a.val + b.val) % n) := by rw [hdiv]
        _ = (2 * n) * ((a.val + b.val) / n) + 2 * (a + b).val := by rw [hab]; ring
    have h2n : 2 * (n : ZMod (2 * n)) = 0 := by
      have h := ZMod.natCast_self (2 * n)
      push_cast at h
      exact h
    calc
      ((2 * (a + b).val : ℕ) : ZMod (2 * n))
          = ((((2 * n) * ((a.val + b.val) / n) + 2 * (a + b).val : ℕ)) : ZMod (2 * n)) := by
            push_cast; rw [h2n]; ring
      _ = ((2 * (a.val + b.val) : ℕ) : ZMod (2 * n)) := by rw [hmul]
      _ = ((2 * a.val : ℕ) : ZMod (2 * n)) + ((2 * b.val : ℕ) : ZMod (2 * n)) := by
            push_cast; ring

/-- Definitional evaluation of `Multiplicative.toAdd (gearDoubleHom n g)`. -/
lemma toAdd_gearDoubleHom (n : ℕ) [NeZero n] (g : Multiplicative (ZMod n)) :
    Multiplicative.toAdd (gearDoubleHom n g) =
      ((2 * (Multiplicative.toAdd g).val : ℕ) : ZMod (2 * n)) := by
  rfl

/-- Exact residue value of `Multiplicative.toAdd (gearDoubleHom n g)` in `ℕ`. -/
@[simp, grind =]
lemma val_toAdd_gearDoubleHom (n : ℕ) [NeZero n] (g : Multiplicative (ZMod n)) :
    (Multiplicative.toAdd (gearDoubleHom n g)).val = 2 * (Multiplicative.toAdd g).val := by
  have hlt : 2 * (Multiplicative.toAdd g).val < 2 * n := by
    have := ZMod.val_lt (Multiplicative.toAdd g); omega
  rw [toAdd_gearDoubleHom, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- `gearDoubleHom n` is injective for every `[NeZero n]`. -/
theorem gearDoubleHom_injective (n : ℕ) [NeZero n] :
    Function.Injective (gearDoubleHom n) := by
  intro g₁ g₂ h
  have hv := congrArg (fun x ↦ (Multiplicative.toAdd x).val) h
  rw [val_toAdd_gearDoubleHom, val_toAdd_gearDoubleHom] at hv
  have hv' : (Multiplicative.toAdd g₁).val = (Multiplicative.toAdd g₂).val := by omega
  exact Multiplicative.toAdd.injective (ZMod.val_injective n hv')

/-- The index-$2$ cyclic subgroup $\mathfrak{C}_n \le \mathcal{C}_{2n}$ of even rotations inside
`Multiplicative (ZMod (2 * n))`. -/
def evenRotationSubgroup (n : ℕ) [NeZero n] : Subgroup (Multiplicative (ZMod (2 * n))) :=
  (gearDoubleHom n).range

/-- Definitional unfolding of `evenRotationSubgroup`. -/
lemma evenRotationSubgroup_def (n : ℕ) [NeZero n] :
    evenRotationSubgroup n = (gearDoubleHom n).range := by
  rfl

/-- An element `g : Multiplicative (ZMod (2 * n))` lies in `evenRotationSubgroup n` if and only if
`(Multiplicative.toAdd g).val` is even. -/
theorem mem_evenRotationSubgroup_iff {n : ℕ} [NeZero n] (g : Multiplicative (ZMod (2 * n))) :
    g ∈ evenRotationSubgroup n ↔ Even (Multiplicative.toAdd g).val := by
  rw [evenRotationSubgroup_def, MonoidHom.mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    rw [val_toAdd_gearDoubleHom]
    exact even_two_mul _
  · rintro ⟨m, hm⟩
    have hm_lt : m < n := by
      have := ZMod.val_lt (Multiplicative.toAdd g); omega
    refine ⟨Multiplicative.ofAdd ((m : ℕ) : ZMod n), ?_⟩
    apply Multiplicative.toAdd.injective
    apply ZMod.val_injective (2 * n)
    rw [val_toAdd_gearDoubleHom, toAdd_ofAdd, ZMod.val_natCast, Nat.mod_eq_of_lt hm_lt]
    omega

/-- Multiplicative isomorphism between `↥(evenRotationSubgroup n)` and `Multiplicative (ZMod n)`.
-/
noncomputable def evenRotationSubgroupMulEquiv (n : ℕ) [NeZero n] :
    ↥(evenRotationSubgroup n) ≃* Multiplicative (ZMod n) :=
  (MulEquiv.ofBijective (gearDoubleHom n).rangeRestrict
    ⟨fun _ _ h ↦ gearDoubleHom_injective n (congrArg Subtype.val h),
      (gearDoubleHom n).rangeRestrict_surjective⟩).symm

/-- Coercion of `(evenRotationSubgroupMulEquiv n).symm a` to `Multiplicative (ZMod (2 * n))`. -/
@[simp, grind =]
lemma evenRotationSubgroupMulEquiv_symm_coe (n : ℕ) [NeZero n] (a : Multiplicative (ZMod n)) :
    (((evenRotationSubgroupMulEquiv n).symm a : ↥(evenRotationSubgroup n)) :
        Multiplicative (ZMod (2 * n))) =
      gearDoubleHom n a := by
  rfl

/-- Compatibility of `gearDoubleHom n` with `evenRotationSubgroupMulEquiv n`. -/
@[simp, grind =]
lemma gearDoubleHom_evenRotationSubgroupMulEquiv (n : ℕ) [NeZero n]
    (h : ↥(evenRotationSubgroup n)) :
    gearDoubleHom n (evenRotationSubgroupMulEquiv n h) = h.1 :=
  congrArg Subtype.val ((evenRotationSubgroupMulEquiv n).symm_apply_apply h)

/-- `↥(evenRotationSubgroup n)` is a cyclic group. -/
instance instIsCyclicEvenRotationSubgroup (n : ℕ) [NeZero n] :
    IsCyclic ↥(evenRotationSubgroup n) :=
  (evenRotationSubgroupMulEquiv n).isCyclic.mpr inferInstance

/-- `↥(evenRotationSubgroup n)` has cardinality `n`. -/
theorem natCard_evenRotationSubgroup (n : ℕ) [NeZero n] :
    Nat.card ↥(evenRotationSubgroup n) = n := by
  rw [Nat.card_congr (evenRotationSubgroupMulEquiv n).toEquiv, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, ZMod.card]

/-- `evenRotationSubgroup n` has index `2` in `Multiplicative (ZMod (2 * n))`. -/
theorem index_evenRotationSubgroup (n : ℕ) [NeZero n] :
    (evenRotationSubgroup n).index = 2 := by
  have hmul := Subgroup.index_mul_card (evenRotationSubgroup n)
  rw [natCard_evenRotationSubgroup, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
    ZMod.card] at hmul
  have hn : 0 < n := NeZero.pos n
  exact Nat.eq_of_mul_eq_mul_right hn hmul

/-- The action of `↥(evenRotationSubgroup n)` on `Option (Fin (2 * n))` (fixing `none` and rotating
`Fin (2 * n)` by even steps) preserves adjacency in `gearGraph n`. -/
instance instIsIsometricActionGearGraph (n : ℕ) [NeZero n] :
    (gearGraph n).IsIsometricAction ↥(evenRotationSubgroup n) :=
  isIsometricAction_of_adj_smul fun h u v hadj ↦ by
    have heven : Even (Multiplicative.toAdd h.1).val :=
      (mem_evenRotationSubgroup_iff h.1).mp h.2
    cases u with
    | none =>
      cases v with
      | none => exact absurd hadj id
      | some b =>
        change Even (h.1 • b).val
        rw [smul_fin_val, Nat.even_iff, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n), ← Nat.even_iff]
        exact hadj.add heven
    | some a =>
      cases v with
      | none =>
        change Even (h.1 • a).val
        rw [smul_fin_val, Nat.even_iff, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n), ← Nat.even_iff]
        exact hadj.add heven
      | some b =>
        change (SimpleGraph.cycleGraph (2 * n)).Adj (h.1 • a) (h.1 • b)
        exact (SimpleGraph.adj_smul (Γ := SimpleGraph.cycleGraph (2 * n)) h.1 a b).mpr hadj

/-- Graph isomorphism identifying `SimpleGraph.deleteVertex (gearGraph n) none`
($G_n \setminus \{2n\}$) with `SimpleGraph.cycleGraph (2 * n)`. -/
def gearDeleteNoneIso (n : ℕ) :
    SimpleGraph.deleteVertex (gearGraph n) none ≃g SimpleGraph.cycleGraph (2 * n) where
  toEquiv :=
    { toFun := fun u ↦
        match u with
        | ⟨some v, _⟩ => v
      invFun := fun v ↦ ⟨some v, Option.some_ne_none v⟩
      left_inv := fun ⟨u, hu⟩ ↦ by cases u with | none => exact absurd rfl hu | some v => rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    rintro ⟨_ | a, ha⟩ ⟨_ | b, hb⟩
    · exact absurd rfl ha
    · exact absurd rfl ha
    · exact absurd rfl hb
    · rfl

/-- Evaluation of `gearDeleteNoneIso n` on `⟨some v, h⟩`. -/
@[simp, grind =]
lemma gearDeleteNoneIso_apply_some (n : ℕ) (v : Fin (2 * n)) (hv : (some v : Option _) ≠ none) :
    gearDeleteNoneIso n ⟨some v, hv⟩ = v := by
  rfl

/-- Evaluation of `(gearDeleteNoneIso n).symm` at `v`. -/
@[simp, grind =]
lemma gearDeleteNoneIso_symm_apply (n : ℕ) (v : Fin (2 * n)) :
    (gearDeleteNoneIso n).symm v = ⟨some v, Option.some_ne_none v⟩ := by
  rfl

/-- `gearDeleteNoneIso n` intertwines the `↥(evenRotationSubgroup n)`-actions on
`SimpleGraph.deleteVertex (gearGraph n) none` and `Fin (2 * n)`. -/
theorem gearDeleteNoneIso_smul (n : ℕ) [NeZero n] (h : ↥(evenRotationSubgroup n))
    (u : {w : Option (Fin (2 * n)) // w ≠ none}) :
    gearDeleteNoneIso n (h • u) = h • gearDeleteNoneIso n u := by
  rcases u with ⟨_ | v, hv⟩
  · exact absurd rfl hv
  · rfl

private lemma not_cycleGraph_adj_of_odd {n : ℕ} {a b : Fin (2 * n)}
    (ha : ¬ Even a.val) (hb : ¬ Even b.val) :
    ¬ (SimpleGraph.cycleGraph (2 * n)).Adj a b := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Fin.elim0 a
  have _ : NeZero n := ⟨hn0⟩
  intro hadj
  rw [← SimpleGraph.graphPower_one (SimpleGraph.cycleGraph (2 * n)),
    SimpleGraph.cycleGraph_graphPower_adj_iff] at hadj
  obtain ⟨hne, hdist⟩ := hadj
  have hdist_ne : SimpleGraph.cycleDist (2 * n) a b ≠ 0 :=
    fun h0 ↦ hne (SimpleGraph.cycleDist_eq_zero_iff.mp h0)
  have h1 : SimpleGraph.cycleDist (2 * n) a b = 1 := by omega
  rw [SimpleGraph.cycleDist_def] at h1
  have hor : (a - b).val = 1 ∨ (b - a).val = 1 := by omega
  have ha_odd : a.val % 2 = 1 := Nat.not_even_iff.mp ha
  have hb_odd : b.val % 2 = 1 := Nat.not_even_iff.mp hb
  rcases hor with hab | hba
  · have hmod := congrArg (· % 2) (congrArg Fin.val (add_sub_cancel b a))
    rw [Fin.val_add, hab, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n)] at hmod
    omega
  · have hmod := congrArg (· % 2) (congrArg Fin.val (add_sub_cancel a b))
    rw [Fin.val_add, hba, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 n)] at hmod
    omega

/-- Graph isomorphism identifying `SimpleGraph.deleteClosedNeighborhood (gearGraph n) none`
($G_n \setminus N[2n]$, consisting of the $n$ odd cycle vertices) with the edgeless graph
`⊥ : SimpleGraph (Fin n)`. -/
def gearDeleteClosedNeighborhoodNoneIso (n : ℕ) :
    SimpleGraph.deleteClosedNeighborhood (gearGraph n) none ≃g (⊥ : SimpleGraph (Fin n)) where
  toEquiv :=
    { toFun := fun u ↦
        match u with
        | ⟨some v, _⟩ =>
          ⟨v.val / 2, by
            have := v.isLt; omega⟩
        | ⟨none, hu⟩ =>
          False.elim (hu ((gearGraph n).self_mem_closedNeighborSet none))
      invFun := fun i ↦
        ⟨some ⟨2 * i.val + 1, by have := i.isLt; omega⟩, fun hmem ↦ by
          rw [SimpleGraph.mem_closedNeighborSet] at hmem
          rcases hmem with h | hadj
          · cases h
          · rw [gearGraph_adj_none_some, Nat.even_iff] at hadj
            dsimp at hadj
            omega⟩
      left_inv := fun ⟨u, hu⟩ ↦ by
        rcases u with _ | v
        · exact absurd ((gearGraph n).self_mem_closedNeighborSet none) hu
        · apply Subtype.ext
          dsimp
          congr 1
          apply Fin.ext
          have hv_odd : v.val % 2 = 1 := by
            rw [SimpleGraph.mem_closedNeighborSet, not_or] at hu
            exact Nat.not_even_iff.mp hu.2
          dsimp
          omega
      right_inv := fun i ↦ by
        apply Fin.ext
        change (2 * i.val + 1) / 2 = i.val
        omega }
  map_rel_iff' := by
    rintro ⟨_ | a, ha⟩ ⟨_ | b, hb⟩
    · exact absurd ((gearGraph n).self_mem_closedNeighborSet none) ha
    · exact absurd ((gearGraph n).self_mem_closedNeighborSet none) ha
    · exact absurd ((gearGraph n).self_mem_closedNeighborSet none) hb
    · simp only [SimpleGraph.bot_adj, false_iff, SimpleGraph.deleteClosedNeighborhood_adj,
        gearGraph_adj_some_some]
      rw [SimpleGraph.mem_closedNeighborSet, not_or] at ha hb
      exact not_cycleGraph_adj_of_odd ha.2 hb.2

/-- Underlying `Option (Fin (2 * n))` vertex of
`(gearDeleteClosedNeighborhoodNoneIso n).symm i`. -/
@[simp, grind =]
lemma gearDeleteClosedNeighborhoodNoneIso_symm_val (n : ℕ) (i : Fin n) :
    (((gearDeleteClosedNeighborhoodNoneIso n).symm i :
        {w : Option (Fin (2 * n)) // w ∉ (gearGraph n).closedNeighborSet none}) :
      Option (Fin (2 * n))) =
      some ⟨2 * i.val + 1, by have := i.isLt; omega⟩ := by
  rfl

/-- `gearDeleteClosedNeighborhoodNoneIso n` intertwines the action of
`h : ↥(evenRotationSubgroup n)` with cyclic rotation by `evenRotationSubgroupMulEquiv n h` on
`Fin n`. -/
theorem gearDeleteClosedNeighborhoodNoneIso_smul (n : ℕ) [NeZero n]
    (h : ↥(evenRotationSubgroup n))
    (u : {w : Option (Fin (2 * n)) // w ∉ (gearGraph n).closedNeighborSet none}) :
    gearDeleteClosedNeighborhoodNoneIso n (h • u) =
      evenRotationSubgroupMulEquiv n h • gearDeleteClosedNeighborhoodNoneIso n u := by
  let a := evenRotationSubgroupMulEquiv n h
  have hh : h.1 = gearDoubleHom n a :=
    (gearDoubleHom_evenRotationSubgroupMulEquiv n h).symm
  let e := (gearDeleteClosedNeighborhoodNoneIso n).toEquiv
  obtain ⟨i, rfl⟩ := e.symm.surjective u
  change e (h • e.symm i) = a • e (e.symm i)
  apply e.symm.injective
  rw [e.symm_apply_apply, e.apply_symm_apply]
  apply Subtype.ext
  change h.1 • ((gearDeleteClosedNeighborhoodNoneIso n).symm i).1 =
    ((gearDeleteClosedNeighborhoodNoneIso n).symm (a • i)).1
  rw [gearDeleteClosedNeighborhoodNoneIso_symm_val, gearDeleteClosedNeighborhoodNoneIso_symm_val]
  change some (h.1 • (⟨2 * i.val + 1, _⟩ : Fin (2 * n))) =
    some (⟨2 * (a • i).val + 1, _⟩ : Fin (2 * n))
  congr 1
  apply Fin.ext
  dsimp
  rw [smul_fin_val, hh, val_toAdd_gearDoubleHom, smul_fin_val]
  set s := i.val + (Multiplicative.toAdd a).val
  have hdiv := Nat.div_add_mod s n
  have hlt : s % n < n := Nat.mod_lt s (NeZero.pos n)
  have h2s : 2 * i.val + 1 + 2 * (Multiplicative.toAdd a).val =
      (2 * (s % n) + 1) + (2 * n) * (s / n) := by
    calc
      2 * i.val + 1 + 2 * (Multiplicative.toAdd a).val = 2 * s + 1 := by dsimp [s]; ring
      _ = 2 * (n * (s / n) + s % n) + 1 := by rw [hdiv]
      _ = (2 * (s % n) + 1) + (2 * n) * (s / n) := by ring
  rw [h2s, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

/-- The cyclic sieving polynomial
$\frac{[2n]_q}{[2n - k]_q}\binom{2n - k}{k}_q + \binom{n}{k - 1}_q$ for $k$-independent sets of
the gear graph $G_n$. -/
noncomputable def gearGraphCSPPoly (n k : ℕ) : Polynomial ℂ :=
  cyclePowerCSPPoly (2 * n) 1 k + QAnalogue.polyQBinom ℂ n (k - 1)

/-- Definitional unfolding of `gearGraphCSPPoly`. -/
lemma gearGraphCSPPoly_def (n k : ℕ) :
    gearGraphCSPPoly n k = cyclePowerCSPPoly (2 * n) 1 k + QAnalogue.polyQBinom ℂ n (k - 1) := by
  rfl

/-- For `[NeZero n]` and $0 < k < 2n$, the $k$-independent sets of `gearGraph n` under the
index-$2$ cyclic subgroup `↥(evenRotationSubgroup n)` exhibit the cyclic sieving phenomenon with
respect to `gearGraphCSPPoly n k`. -/
theorem exhibitsCSP_gearGraph {n : ℕ} [NeZero n] {k : ℕ} (hk : 0 < k) (hkn : k < 2 * n) :
    ExhibitsCSP ↥((gearGraph n).indepSetSet k) ↥(evenRotationSubgroup n)
      (gearGraphCSPPoly n k) := by
  rw [gearGraphCSPPoly_def]
  refine exhibitsCSP_of_isFixedVertex (none : Option (Fin (2 * n))) hk ?_ ?_
  · let _ : (SimpleGraph.cycleGraph (2 * n)).IsIsometricAction ↥(evenRotationSubgroup n) :=
      isIsometricAction_comap (evenRotationSubgroup n).subtype (fun _ _ ↦ rfl)
    have hcyc :
        ExhibitsCSP ↥((SimpleGraph.cycleGraph (2 * n)).indepSetSet k)
          ↥(evenRotationSubgroup n) (cyclePowerCSPPoly (2 * n) 1 k) :=
      ExhibitsCSP.comap (evenRotationSubgroup n).subtype Subtype.coe_injective
        (fun _ _ ↦ rfl) (exhibitsCSP_cycleGraph_of_lt hkn)
    exact (exhibitsCSP_indepSetSet_iff_of_iso (gearDeleteNoneIso n)
      (gearDeleteNoneIso_smul n) k _).mpr hcyc
  · let e := indepSetSetEquivOfIso (gearDeleteClosedNeighborhoodNoneIso n) (k - 1)
    have he : ∀ (h : ↥(evenRotationSubgroup n))
        (S : ↥((SimpleGraph.deleteClosedNeighborhood (gearGraph n) none).indepSetSet (k - 1))),
        e (h • S) = evenRotationSubgroupMulEquiv n h • e S := by
      intro h S
      apply Subtype.ext
      ext j
      simp only [e, indepSetSetEquivOfIso_apply_val, val_smul_indepSetSet, Finset.mem_map,
        Equiv.coe_toEmbedding, MulAction.toPerm_apply]
      constructor
      · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨gearDeleteClosedNeighborhoodNoneIso n u, ⟨u, hu, rfl⟩,
          (gearDeleteClosedNeighborhoodNoneIso_smul n h u).symm⟩
      · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨h • u, ⟨u, hu, rfl⟩, gearDeleteClosedNeighborhoodNoneIso_smul n h u⟩
    let actPullback : MulAction ↥(evenRotationSubgroup n)
        ↥((⊥ : SimpleGraph (Fin n)).indepSetSet (k - 1)) :=
      MulAction.compHom _ (evenRotationSubgroupMulEquiv n).toMonoidHom
    have hbot :
        @ExhibitsCSP ↥((⊥ : SimpleGraph (Fin n)).indepSetSet (k - 1))
          ↥(evenRotationSubgroup n) _ actPullback (QAnalogue.polyQBinom ℂ n (k - 1)) :=
      @ExhibitsCSP.comap ↥((⊥ : SimpleGraph (Fin n)).indepSetSet (k - 1))
        (Multiplicative (ZMod n)) ↥(evenRotationSubgroup n) _ _ _ actPullback _
        (evenRotationSubgroupMulEquiv n).toMonoidHom (evenRotationSubgroupMulEquiv n).injective
        (fun _ _ ↦ rfl) (exhibitsCSP_fin_bot n (k - 1))
    exact (@ExhibitsCSP.of_equiv
      ↥((SimpleGraph.deleteClosedNeighborhood (gearGraph n) none).indepSetSet (k - 1))
      ↥((⊥ : SimpleGraph (Fin n)).indepSetSet (k - 1))
      ↥(evenRotationSubgroup n) _ _ actPullback _ e he).mpr hbot

/-! ### 4. Benchmark Orbits and Erratum Counterexamples on $G_3$ -/

/-- The cyclic sieving polynomial $\frac{[6]_q}{[3]_q}\binom{3}{3}_q + \binom{3}{2}_q$ for $G_3$ at
$k = 3$. -/
noncomputable def gearThreeExamplePoly : Polynomial ℂ :=
  cyclePowerCSPPoly 6 1 3 + QAnalogue.polyQBinom ℂ 3 2

/-- Definitional unfolding of `gearThreeExamplePoly`. -/
lemma gearThreeExamplePoly_def :
    gearThreeExamplePoly = cyclePowerCSPPoly 6 1 3 + QAnalogue.polyQBinom ℂ 3 2 := by
  rfl

/-- Agreement of `gearThreeExamplePoly` with `gearGraphCSPPoly 3 3`. -/
theorem gearThreeExamplePoly_eq_gearGraphCSPPoly :
    gearThreeExamplePoly = gearGraphCSPPoly 3 3 := by
  rw [gearThreeExamplePoly_def, gearGraphCSPPoly_def]

/-- Explicit expansion $2 + X + X^2 + X^3$ of `gearThreeExamplePoly`. -/
theorem gearThreeExamplePoly_eq :
    gearThreeExamplePoly = 2 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  rw [gearThreeExamplePoly_def, cyclePowerCSPPoly_eq_add (by decide) (by decide)]
  norm_num [Finset.sum_range_one, QAnalogue.polyQBinom_def, QAnalogue.qBinom_succ_succ,
    QAnalogue.qBinom_self, QAnalogue.qBinom_one_right, QAnalogue.qInt_succ, QAnalogue.qInt_zero]
  ring

/-- Evaluation of `gearThreeExamplePoly` at `1` equals `5`. -/
theorem eval_one_gearThreeExamplePoly :
    gearThreeExamplePoly.eval 1 = 5 := by
  rw [gearThreeExamplePoly_eq]
  norm_num

/-- At any primitive cube root of unity `ω : ℂ`, `gearThreeExamplePoly` evaluates to `2`. -/
theorem eval_gearThreeExamplePoly_of_order_three {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    gearThreeExamplePoly.eval ω = 2 := by
  have hsub : 1 - ω ≠ 0 := sub_ne_zero.mpr (hω.ne_one (by decide)).symm
  have hsum : 1 + ω + ω ^ 2 = 0 := by
    apply mul_left_cancel₀ hsub
    calc
      (1 - ω) * (1 + ω + ω ^ 2) = 1 - ω ^ 3 := by ring
      _ = (1 - ω) * 0 := by rw [hω.pow_eq_one]; ring
  rw [gearThreeExamplePoly_eq]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
  calc
    2 + ω + ω ^ 2 + ω ^ 3 = 1 + (1 + ω + ω ^ 2) + ω ^ 3 := by ring
    _ = 2 := by rw [hsum, hω.pow_eq_one]; ring

/-- The $3$-independent sets of `gearGraph 3` under `↥(evenRotationSubgroup 3)` exhibit the cyclic
sieving phenomenon with respect to `gearThreeExamplePoly`. -/
theorem exhibitsCSP_gearGraph_three :
    ExhibitsCSP ↥((gearGraph 3).indepSetSet 3) ↥(evenRotationSubgroup 3) gearThreeExamplePoly := by
  rw [gearThreeExamplePoly_eq_gearGraphCSPPoly]
  exact exhibitsCSP_gearGraph (n := 3) (k := 3) (by decide) (by decide)

/-- `{some 0, some 2, some 4}` is a $3$-independent set of `gearGraph 3`. -/
theorem mem_indepSetSet_gearThree_024 :
    ({some 0, some 2, some 4} : Finset (Option (Fin 6))) ∈ (gearGraph 3).indepSetSet 3 := by
  change (gearGraph 3).IsNIndepSet 3 {some 0, some 2, some 4}
  decide

/-- `{some 1, some 3, some 5}` is a $3$-independent set of `gearGraph 3`. -/
theorem mem_indepSetSet_gearThree_135 :
    ({some 1, some 3, some 5} : Finset (Option (Fin 6))) ∈ (gearGraph 3).indepSetSet 3 := by
  change (gearGraph 3).IsNIndepSet 3 {some 1, some 3, some 5}
  decide

/-- `{some 1, some 3, none}` is a $3$-independent set of `gearGraph 3`. -/
theorem mem_indepSetSet_gearThree_13none :
    ({some 1, some 3, none} : Finset (Option (Fin 6))) ∈ (gearGraph 3).indepSetSet 3 := by
  change (gearGraph 3).IsNIndepSet 3 {some 1, some 3, none}
  decide

private def gearThreeShiftEmb (c : Fin 3) : Option (Fin 6) ↪ Option (Fin 6) :=
  let d : Fin 6 := ⟨2 * c.val, by have := c.isLt; omega⟩
  { toFun := Option.map (fun v ↦ v + d)
    inj' := Option.map_injective (fun _ _ h ↦ add_right_cancel h) }

private lemma gearThreeShiftEmb_eq_toPerm (h : ↥(evenRotationSubgroup 3)) :
    (MulAction.toPerm h).toEmbedding =
      gearThreeShiftEmb
        ⟨(Multiplicative.toAdd (evenRotationSubgroupMulEquiv 3 h)).val,
          ZMod.val_lt (Multiplicative.toAdd (evenRotationSubgroupMulEquiv 3 h))⟩ := by
  let a := evenRotationSubgroupMulEquiv 3 h
  apply Function.Embedding.ext
  intro x
  cases x with
  | none => rfl
  | some v =>
    change some (h.1 • v) =
      some (v + ⟨2 * (Multiplicative.toAdd a).val, _⟩)
    congr 1
    rw [smul_fin_eq_add, ← gearDoubleHom_evenRotationSubgroupMulEquiv 3 h]
    congr 1
    apply Fin.ext
    exact val_toAdd_gearDoubleHom 3 a

/-- `{some 0, some 2, some 4}` is a fixed point of `↥(evenRotationSubgroup 3)` in
`↥((gearGraph 3).indepSetSet 3)`. -/
theorem mem_fixedPoints_gearThree_024 :
    (⟨{some 0, some 2, some 4}, mem_indepSetSet_gearThree_024⟩ :
        ↥((gearGraph 3).indepSetSet 3)) ∈
      MulAction.fixedPoints ↥(evenRotationSubgroup 3) ↥((gearGraph 3).indepSetSet 3) := by
  intro h
  apply Subtype.ext
  rw [val_smul_indepSetSet, gearThreeShiftEmb_eq_toPerm h]
  generalize
    (⟨(Multiplicative.toAdd (evenRotationSubgroupMulEquiv 3 h)).val,
      ZMod.val_lt (Multiplicative.toAdd (evenRotationSubgroupMulEquiv 3 h))⟩ : Fin 3) = c
  change ({some 0, some 2, some 4} : Finset (Option (Fin 6))).map (gearThreeShiftEmb c) =
    {some 0, some 2, some 4}
  clear h
  fin_cases c <;> decide

/-- `{some 1, some 3, some 5}` is a fixed point of `↥(evenRotationSubgroup 3)` in
`↥((gearGraph 3).indepSetSet 3)`. -/
theorem mem_fixedPoints_gearThree_135 :
    (⟨{some 1, some 3, some 5}, mem_indepSetSet_gearThree_135⟩ :
        ↥((gearGraph 3).indepSetSet 3)) ∈
      MulAction.fixedPoints ↥(evenRotationSubgroup 3) ↥((gearGraph 3).indepSetSet 3) := by
  intro h
  apply Subtype.ext
  rw [val_smul_indepSetSet, gearThreeShiftEmb_eq_toPerm h]
  generalize
    (⟨(Multiplicative.toAdd (evenRotationSubgroupMulEquiv 3 h)).val,
      ZMod.val_lt (Multiplicative.toAdd (evenRotationSubgroupMulEquiv 3 h))⟩ : Fin 3) = c
  change ({some 1, some 3, some 5} : Finset (Option (Fin 6))).map (gearThreeShiftEmb c) =
    {some 1, some 3, some 5}
  clear h
  fin_cases c <;> decide

/-- `{some 1, some 3, none}` has trivial stabilizer in `↥(evenRotationSubgroup 3)`. -/
theorem stabilizer_gearThree_13none_eq_bot :
    MulAction.stabilizer ↥(evenRotationSubgroup 3)
      (⟨{some 1, some 3, none}, mem_indepSetSet_gearThree_13none⟩ :
        ↥((gearGraph 3).indepSetSet 3)) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro h hh
  rw [MulAction.mem_stabilizer_iff] at hh
  have hfin : (h • (⟨{some 1, some 3, none}, mem_indepSetSet_gearThree_13none⟩ :
      ↥((gearGraph 3).indepSetSet 3))).1 = {some 1, some 3, none} :=
    congrArg Subtype.val hh
  rw [val_smul_indepSetSet, gearThreeShiftEmb_eq_toPerm h] at hfin
  let a := evenRotationSubgroupMulEquiv 3 h
  let c : Fin 3 := ⟨(Multiplicative.toAdd a).val, ZMod.val_lt (Multiplicative.toAdd a)⟩
  change ({some 1, some 3, none} : Finset (Option (Fin 6))).map (gearThreeShiftEmb c) =
    {some 1, some 3, none} at hfin
  have hc0 : c = 0 := by
    revert hfin
    generalize c = d
    intro hfin
    fin_cases d
    · rfl
    · exfalso; revert hfin; decide
    · exfalso; revert hfin; decide
  have ha1 : a = 1 := by
    apply Multiplicative.toAdd.injective
    apply ZMod.val_injective 3
    have hcv : (Multiplicative.toAdd a).val = 0 := congrArg Fin.val hc0
    rwa [toAdd_one, ZMod.val_zero]
  apply Subtype.ext
  rw [← gearDoubleHom_evenRotationSubgroupMulEquiv 3 h]
  change gearDoubleHom 3 a = (1 : Multiplicative (ZMod 6))
  rw [ha1, map_one]

/-- The `↥(evenRotationSubgroup 3)`-orbit of `{some 1, some 3, none}` in
`↥((gearGraph 3).indepSetSet 3)` is free of cardinality `3`. -/
theorem natCard_orbit_gearThree_13none :
    Nat.card (MulAction.orbit ↥(evenRotationSubgroup 3)
      (⟨{some 1, some 3, none}, mem_indepSetSet_gearThree_13none⟩ :
        ↥((gearGraph 3).indepSetSet 3))) = 3 := by
  let S : ↥((gearGraph 3).indepSetSet 3) :=
    ⟨{some 1, some 3, none}, mem_indepSetSet_gearThree_13none⟩
  have hprod := Nat.card_congr
    (MulAction.orbitProdStabilizerEquivGroup ↥(evenRotationSubgroup 3) S)
  rw [Nat.card_prod, stabilizer_gearThree_13none_eq_bot, Subgroup.card_bot, mul_one,
    natCard_evenRotationSubgroup] at hprod
  exact hprod

/-- Counterexample on `gearGraph 3`: `{some 0, some 2, none}` ($\{0, 2, 6\}$) is not an independent
set of `gearGraph 3` because central vertex `none` ($6$) is adjacent to `some 0` ($0$) and `some 2`
($2$). -/
theorem not_isIndepSet_gearThree_02none :
    ¬ (gearGraph 3).IsIndepSet ({some 0, some 2, none} : Set (Option (Fin 6))) := by
  intro hind
  refine hind (by simp) (by simp) (by decide : (none : Option (Fin 6)) ≠ some 0) ?_
  rw [gearGraph_adj_none_some]
  exact ⟨0, rfl⟩

/-- `gearGraph 3` has `12` independent sets of size `2`. -/
theorem natCard_indepSetSet_gearThree_two :
    Nat.card ↥((gearGraph 3).indepSetSet 2) = 12 := by
  rw [card_indepSetSet_eq_add_delete (gearGraph 3) none (by decide : 0 < 2),
    Nat.card_congr (indepSetSetEquivOfIso (gearDeleteNoneIso 3) 2),
    Nat.card_congr (indepSetSetEquivOfIso (gearDeleteClosedNeighborhoodNoneIso 3) 1)]
  have hcyc : Nat.card ↥((SimpleGraph.cycleGraph 6).indepSetSet 2) = 9 := by
    have hc := natCard_indepSetSet_cycleGraph_graphPower (n := 6) (r := 1) (k := 2)
      (by decide) (by decide)
    rw [SimpleGraph.graphPower_one] at hc
    norm_num at hc
    exact hc
  have hbot : Nat.card ↥((⊥ : SimpleGraph (Fin 3)).indepSetSet 1) = 3 := by
    have hb := (exhibitsCSP_fin_bot 3 1).card_eq_eval_one
    rw [QAnalogue.polyQBinom_eval_one] at hb
    exact Nat.cast_inj.mp (by simpa using hb)
  rw [hcyc, hbot]

/-- Counterexample on `gearGraph 3`: `↥((gearGraph 3).indepSetSet 2)` does not exhibit the cyclic
sieving phenomenon with respect to `gearThreeExamplePoly` since $|\mathcal{I}_2(G_3)| = 12 \neq 5$.
-/
theorem not_exhibitsCSP_gearThree_two :
    ¬ ExhibitsCSP ↥((gearGraph 3).indepSetSet 2)
        ↥(evenRotationSubgroup 3) gearThreeExamplePoly := by
  intro hcsp
  have hc := hcsp.card_eq_eval_one
  rw [natCard_indepSetSet_gearThree_two, eval_one_gearThreeExamplePoly] at hc
  norm_num at hc

/-! ### 5. Helm Graphs $H_n$, Helm-Graph CSP, and $H_6$ Benchmark & Counterexample -/

/-- The helm graph $H_n$ on `Option (Fin n ⊕ Fin n)`, obtained from
`(SimpleGraph.cycleGraph n).coronaK1` by adjoining a central vertex `none` adjacent to all cycle
vertices `some (Sum.inl i)` and non-adjacent to all pendant vertices `some (Sum.inr i)`. -/
def helmGraph (n : ℕ) : SimpleGraph (Option (Fin n ⊕ Fin n)) where
  Adj u v :=
    match u, v with
    | some a, some b => (SimpleGraph.cycleGraph n).coronaK1.Adj a b
    | none, some (Sum.inl _) => True
    | some (Sum.inl _), none => True
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with _ | (a | a) <;> rcases v with _ | (b | b) <;>
      simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun u h ↦ by
    rcases u with _ | a
    · exact h
    · exact (SimpleGraph.cycleGraph n).coronaK1.loopless.irrefl a h⟩

/-- Definitional unfolding of `helmGraph`. -/
lemma helmGraph_def (n : ℕ) :
    helmGraph n =
      { Adj := fun u v ↦
          match u, v with
          | some a, some b => (SimpleGraph.cycleGraph n).coronaK1.Adj a b
          | none, some (Sum.inl _) => True
          | some (Sum.inl _), none => True
          | _, _ => False
        symm := ⟨fun u v h ↦ by
          rcases u with _ | (a | a) <;> rcases v with _ | (b | b) <;>
            simp_all [SimpleGraph.adj_comm]⟩
        loopless := ⟨fun u h ↦ by
          rcases u with _ | a
          · exact h
          · exact (SimpleGraph.cycleGraph n).coronaK1.loopless.irrefl a h⟩ } := by
  rfl

/-- Adjacency characterization of `helmGraph n`. -/
theorem helmGraph_adj {n : ℕ} {u v : Option (Fin n ⊕ Fin n)} :
    (helmGraph n).Adj u v ↔
      match u, v with
      | some a, some b => (SimpleGraph.cycleGraph n).coronaK1.Adj a b
      | none, some (Sum.inl _) => True
      | some (Sum.inl _), none => True
      | _, _ => False := by
  rfl

/-- Adjacency between two non-central vertices in `helmGraph n`. -/
@[simp, grind =]
lemma helmGraph_adj_some_some (n : ℕ) (a b : Fin n ⊕ Fin n) :
    (helmGraph n).Adj (some a) (some b) ↔ (SimpleGraph.cycleGraph n).coronaK1.Adj a b := by
  rfl

/-- Central vertex `none` is adjacent to every cycle vertex `some (Sum.inl i)` in `helmGraph n`. -/
@[simp]
lemma helmGraph_adj_none_some_inl (n : ℕ) (i : Fin n) :
    (helmGraph n).Adj none (some (Sum.inl i)) := by
  trivial

/-- Every cycle vertex `some (Sum.inl i)` is adjacent to central vertex `none` in `helmGraph n`. -/
@[simp]
lemma helmGraph_adj_some_inl_none (n : ℕ) (i : Fin n) :
    (helmGraph n).Adj (some (Sum.inl i)) none := by
  trivial

/-- Central vertex `none` is non-adjacent to pendant vertex `some (Sum.inr i)` in `helmGraph n`. -/
@[simp]
lemma not_helmGraph_adj_none_some_inr (n : ℕ) (i : Fin n) :
    ¬ (helmGraph n).Adj none (some (Sum.inr i)) := by
  exact id

/-- Pendant vertex `some (Sum.inr i)` is non-adjacent to central vertex `none` in `helmGraph n`. -/
@[simp]
lemma not_helmGraph_adj_some_inr_none (n : ℕ) (i : Fin n) :
    ¬ (helmGraph n).Adj (some (Sum.inr i)) none := by
  exact id

/-- Irreflexivity of `helmGraph n` at `none`. -/
lemma not_helmGraph_adj_none_none (n : ℕ) :
    ¬ (helmGraph n).Adj none none := by
  exact id

/-- Decidable adjacency relation on `helmGraph n`. -/
instance instDecidableRelHelmGraphAdj (n : ℕ) : DecidableRel (helmGraph n).Adj
  | some a, some b =>
    let _ : DecidableRel (SimpleGraph.cycleGraph n).Adj := fun x y ↦
      decidable_of_iff (((SimpleGraph.cycleGraph n).graphPower 1).Adj x y)
        (by rw [SimpleGraph.graphPower_one])
    decidable_of_iff ((SimpleGraph.cycleGraph n).coronaK1.Adj a b)
      (helmGraph_adj_some_some n a b).symm
  | none, some (Sum.inl _) => decidable_of_iff True (by simp)
  | none, some (Sum.inr _) => decidable_of_iff False (by simp)
  | some (Sum.inl _), none => decidable_of_iff True (by simp)
  | some (Sum.inr _), none => decidable_of_iff False (by simp)
  | none, none => decidable_of_iff False (by simp)

/-- Cyclic rotation of `Multiplicative (ZMod n)` on `Option (Fin n ⊕ Fin n)` (fixing `none` and
rotating cycle and pendant vertices simultaneously) preserves adjacency in `helmGraph n`. -/
instance instIsIsometricActionHelmGraph (n : ℕ) [NeZero n] :
    (helmGraph n).IsIsometricAction (Multiplicative (ZMod n)) where
  adj_smul_iff g {u v} := by
    rcases u with _ | (a | a) <;> rcases v with _ | (b | b)
    · rfl
    · rfl
    · rfl
    · rfl
    · exact SimpleGraph.adj_smul (Γ := (SimpleGraph.cycleGraph n).coronaK1) g
        (Sum.inl a) (Sum.inl b)
    · exact SimpleGraph.adj_smul (Γ := (SimpleGraph.cycleGraph n).coronaK1) g
        (Sum.inl a) (Sum.inr b)
    · rfl
    · exact SimpleGraph.adj_smul (Γ := (SimpleGraph.cycleGraph n).coronaK1) g
        (Sum.inr a) (Sum.inl b)
    · exact SimpleGraph.adj_smul (Γ := (SimpleGraph.cycleGraph n).coronaK1) g
        (Sum.inr a) (Sum.inr b)

/-- Graph isomorphism identifying `SimpleGraph.deleteVertex (helmGraph n) none`
($H_n \setminus \{x\}$) with `(SimpleGraph.cycleGraph n).coronaK1` ($w(C_n)$). -/
def helmDeleteNoneIso (n : ℕ) :
    SimpleGraph.deleteVertex (helmGraph n) none ≃g (SimpleGraph.cycleGraph n).coronaK1 where
  toEquiv :=
    { toFun := fun u ↦
        match u with
        | ⟨some w, _⟩ => w
      invFun := fun w ↦ ⟨some w, Option.some_ne_none w⟩
      left_inv := fun ⟨u, hu⟩ ↦ by cases u with | none => exact absurd rfl hu | some w => rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    rintro ⟨_ | a, ha⟩ ⟨_ | b, hb⟩
    · exact absurd rfl ha
    · exact absurd rfl ha
    · exact absurd rfl hb
    · rfl

/-- Evaluation of `helmDeleteNoneIso n` on `⟨some w, hw⟩`. -/
@[simp, grind =]
lemma helmDeleteNoneIso_apply_some (n : ℕ) (w : Fin n ⊕ Fin n)
    (hw : (some w : Option _) ≠ none) :
    helmDeleteNoneIso n ⟨some w, hw⟩ = w := by
  rfl

/-- Evaluation of `(helmDeleteNoneIso n).symm` at `w`. -/
@[simp, grind =]
lemma helmDeleteNoneIso_symm_apply (n : ℕ) (w : Fin n ⊕ Fin n) :
    (helmDeleteNoneIso n).symm w = ⟨some w, Option.some_ne_none w⟩ := by
  rfl

/-- `helmDeleteNoneIso n` is `Multiplicative (ZMod n)`-equivariant. -/
theorem helmDeleteNoneIso_smul (n : ℕ) [NeZero n] (g : Multiplicative (ZMod n))
    (u : {w : Option (Fin n ⊕ Fin n) // w ≠ none}) :
    helmDeleteNoneIso n (g • u) = g • helmDeleteNoneIso n u := by
  rcases u with ⟨_ | w, hw⟩
  · exact absurd rfl hw
  · rfl

private lemma not_mem_closedNeighborSet_helm_inr (n : ℕ) (i : Fin n) :
    (some (Sum.inr i) : Option (Fin n ⊕ Fin n)) ∉ (helmGraph n).closedNeighborSet none := by
  rw [SimpleGraph.mem_closedNeighborSet, not_or]
  exact ⟨Option.some_ne_none _, not_helmGraph_adj_none_some_inr n i⟩

/-- Graph isomorphism identifying `SimpleGraph.deleteClosedNeighborhood (helmGraph n) none`
($H_n \setminus N[x]$, consisting of the $n$ pendant vertices) with `⊥ : SimpleGraph (Fin n)`. -/
def helmDeleteClosedNeighborhoodNoneIso (n : ℕ) :
    SimpleGraph.deleteClosedNeighborhood (helmGraph n) none ≃g (⊥ : SimpleGraph (Fin n)) where
  toEquiv :=
    { toFun := fun u ↦
        match u with
        | ⟨some (Sum.inr i), _⟩ => i
        | ⟨some (Sum.inl i), hu⟩ =>
          False.elim (hu ((SimpleGraph.mem_closedNeighborSet (helmGraph n) none
            (some (Sum.inl i))).mpr (Or.inr (helmGraph_adj_none_some_inl n i))))
        | ⟨none, hu⟩ =>
          False.elim (hu ((helmGraph n).self_mem_closedNeighborSet none))
      invFun := fun i ↦ ⟨some (Sum.inr i), not_mem_closedNeighborSet_helm_inr n i⟩
      left_inv := fun ⟨u, hu⟩ ↦ by
        rcases u with _ | (i | i)
        · exact absurd ((helmGraph n).self_mem_closedNeighborSet none) hu
        · exact absurd ((SimpleGraph.mem_closedNeighborSet (helmGraph n) none
            (some (Sum.inl i))).mpr (Or.inr (helmGraph_adj_none_some_inl n i))) hu
        · rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := by
    rintro ⟨_ | (a | a), ha⟩ ⟨_ | (b | b), hb⟩
    · exact absurd ((helmGraph n).self_mem_closedNeighborSet none) ha
    · exact absurd ((helmGraph n).self_mem_closedNeighborSet none) ha
    · exact absurd ((helmGraph n).self_mem_closedNeighborSet none) ha
    · exact absurd ((SimpleGraph.mem_closedNeighborSet (helmGraph n) none
        (some (Sum.inl a))).mpr (Or.inr (helmGraph_adj_none_some_inl n a))) ha
    · exact absurd ((SimpleGraph.mem_closedNeighborSet (helmGraph n) none
        (some (Sum.inl a))).mpr (Or.inr (helmGraph_adj_none_some_inl n a))) ha
    · exact absurd ((SimpleGraph.mem_closedNeighborSet (helmGraph n) none
        (some (Sum.inl a))).mpr (Or.inr (helmGraph_adj_none_some_inl n a))) ha
    · exact absurd ((helmGraph n).self_mem_closedNeighborSet none) hb
    · exact absurd ((SimpleGraph.mem_closedNeighborSet (helmGraph n) none
        (some (Sum.inl b))).mpr (Or.inr (helmGraph_adj_none_some_inl n b))) hb
    · simp

/-- Evaluation of `helmDeleteClosedNeighborhoodNoneIso n` on a pendant vertex
`some (Sum.inr i)`. -/
@[simp, grind =]
lemma helmDeleteClosedNeighborhoodNoneIso_apply_inr (n : ℕ) (i : Fin n)
    (hi : (some (Sum.inr i) : Option (Fin n ⊕ Fin n)) ∉
      (helmGraph n).closedNeighborSet none) :
    helmDeleteClosedNeighborhoodNoneIso n ⟨some (Sum.inr i), hi⟩ = i := by
  rfl

/-- Evaluation of `(helmDeleteClosedNeighborhoodNoneIso n).symm` at `i`. -/
@[simp, grind =]
lemma helmDeleteClosedNeighborhoodNoneIso_symm_apply (n : ℕ) (i : Fin n) :
    ((helmDeleteClosedNeighborhoodNoneIso n).symm i).1 = some (Sum.inr i) := by
  rfl

/-- `helmDeleteClosedNeighborhoodNoneIso n` is `Multiplicative (ZMod n)`-equivariant. -/
theorem helmDeleteClosedNeighborhoodNoneIso_smul (n : ℕ) [NeZero n] (g : Multiplicative (ZMod n))
    (u : {w : Option (Fin n ⊕ Fin n) // w ∉ (helmGraph n).closedNeighborSet none}) :
    helmDeleteClosedNeighborhoodNoneIso n (g • u) =
      g • helmDeleteClosedNeighborhoodNoneIso n u := by
  rcases u with ⟨_ | (i | i), hu⟩
  · exact absurd ((helmGraph n).self_mem_closedNeighborSet none) hu
  · exact absurd ((SimpleGraph.mem_closedNeighborSet (helmGraph n) none
      (some (Sum.inl i))).mpr (Or.inr (helmGraph_adj_none_some_inl n i))) hu
  · rfl

/-- The cyclic sieving polynomial
$\binom{n}{k - 1}_q + \sum_{j = 0}^k
\frac{[n]_q}{[n - j]_q}\binom{n - j}{j}_q\binom{n - j}{k - j}_q$
for $k$-independent sets of the helm graph $H_n$. -/
noncomputable def helmGraphCSPPoly (n k : ℕ) : Polynomial ℂ :=
  QAnalogue.polyQBinom ℂ n (k - 1) +
    ∑ j ∈ Finset.range (k + 1), cyclePowerCSPPoly n 1 j * QAnalogue.polyQBinom ℂ (n - j) (k - j)

/-- Definitional unfolding of `helmGraphCSPPoly`. -/
lemma helmGraphCSPPoly_def (n k : ℕ) :
    helmGraphCSPPoly n k =
      QAnalogue.polyQBinom ℂ n (k - 1) +
        ∑ j ∈ Finset.range (k + 1),
          cyclePowerCSPPoly n 1 j * QAnalogue.polyQBinom ℂ (n - j) (k - j) := by
  rfl

/-- For `[NeZero n]` and $0 < k < n$, the $k$-independent sets of `helmGraph n` under
`Multiplicative (ZMod n)` exhibit the cyclic sieving phenomenon with respect to
`helmGraphCSPPoly n k`. -/
theorem exhibitsCSP_helmGraph {n : ℕ} [NeZero n] {k : ℕ} (hk : 0 < k) (hkn : k < n) :
    ExhibitsCSP ↥((helmGraph n).indepSetSet k) (Multiplicative (ZMod n))
      (helmGraphCSPPoly n k) := by
  rw [helmGraphCSPPoly_def, add_comm]
  refine exhibitsCSP_of_isFixedVertex (none : Option (Fin n ⊕ Fin n)) hk ?_ ?_
  · have hcor :
        ExhibitsCSP ↥(((SimpleGraph.cycleGraph n).coronaK1).indepSetSet k)
          (Multiplicative (ZMod n))
          (∑ j ∈ Finset.range (k + 1),
            cyclePowerCSPPoly n 1 j * QAnalogue.polyQBinom ℂ (n - j) (k - j)) := by
      simpa [Fintype.card_fin] using
        exhibitsCSP_coronaK1 (V := Fin n) (C := Multiplicative (ZMod n))
          (G := SimpleGraph.cycleGraph n) k (fun j ↦ cyclePowerCSPPoly n 1 j)
          (fun j hj ↦ exhibitsCSP_cycleGraph_of_lt (lt_of_le_of_lt hj hkn))
    exact (exhibitsCSP_indepSetSet_iff_of_iso (helmDeleteNoneIso n)
      (helmDeleteNoneIso_smul n) k _).mpr hcor
  · exact (exhibitsCSP_indepSetSet_iff_of_iso (helmDeleteClosedNeighborhoodNoneIso n)
      (helmDeleteClosedNeighborhoodNoneIso_smul n) (k - 1) _).mpr (exhibitsCSP_fin_bot n (k - 1))

/-- Unrestricted helm-graph cyclic sieving theorem: for $2 \le n$ and every $0 < k$ (including
$k = n$ and $k = n + 1 = \alpha(H_n)$), `↥((helmGraph n).indepSetSet k)` exhibits the cyclic
sieving phenomenon with the truncated denominator-safe sum over `Finset.range (min (k + 1) n)`. -/
theorem exhibitsCSP_helmGraph_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) {k : ℕ} (hk : 0 < k) :
    ExhibitsCSP ↥((helmGraph n).indepSetSet k) (Multiplicative (ZMod n))
      (QAnalogue.polyQBinom ℂ n (k - 1) +
        ∑ j ∈ Finset.range (min (k + 1) n),
          cyclePowerCSPPoly n 1 j * QAnalogue.polyQBinom ℂ (n - j) (k - j)) := by
  have hsum_eq :
      (∑ j ∈ Finset.range (min (k + 1) n),
          cyclePowerCSPPoly n 1 j * QAnalogue.polyQBinom ℂ (n - j) (k - j)) =
        ∑ j ∈ Finset.range (k + 1),
          cycleIndepCSPPoly n j * QAnalogue.polyQBinom ℂ (n - j) (k - j) := by
    by_cases hkn : k + 1 ≤ n
    · rw [Nat.min_eq_left hkn]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [cycleIndepCSPPoly_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hj) hkn)]
    · have hnk : n ≤ k + 1 := by omega
      rw [Nat.min_eq_right hnk, ← Finset.sum_range_add_sum_Ico _ hnk]
      have htail :
          ∑ j ∈ Finset.Ico n (k + 1),
              cycleIndepCSPPoly n j * QAnalogue.polyQBinom ℂ (n - j) (k - j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [cycleIndepCSPPoly_of_le (Finset.mem_Ico.mp hj).1, zero_mul]
      rw [htail, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [cycleIndepCSPPoly_of_lt (Finset.mem_range.mp hj)]
  rw [hsum_eq, add_comm]
  refine exhibitsCSP_of_isFixedVertex (none : Option (Fin n ⊕ Fin n)) hk ?_ ?_
  · have hcor :
        ExhibitsCSP ↥(((SimpleGraph.cycleGraph n).coronaK1).indepSetSet k)
          (Multiplicative (ZMod n))
          (∑ j ∈ Finset.range (k + 1),
            cycleIndepCSPPoly n j * QAnalogue.polyQBinom ℂ (n - j) (k - j)) := by
      simpa [Fintype.card_fin] using
        exhibitsCSP_coronaK1 (V := Fin n) (C := Multiplicative (ZMod n))
          (G := SimpleGraph.cycleGraph n) k (cycleIndepCSPPoly n)
          (fun j _ ↦ exhibitsCSP_cycleGraph_of_two_le hn j)
    exact (exhibitsCSP_indepSetSet_iff_of_iso (helmDeleteNoneIso n)
      (helmDeleteNoneIso_smul n) k _).mpr hcor
  · exact (exhibitsCSP_indepSetSet_iff_of_iso (helmDeleteClosedNeighborhoodNoneIso n)
      (helmDeleteClosedNeighborhoodNoneIso_smul n) (k - 1) _).mpr (exhibitsCSP_fin_bot n (k - 1))

/-- The cyclic sieving polynomial $\binom{6}{2}_q + f_{w(C_6), 3}(q)$ for $3$-independent sets of
the helm graph $H_6$. -/
noncomputable def helmSixExamplePoly : Polynomial ℂ :=
  QAnalogue.polyQBinom ℂ 6 2 + whiskerCycleSixPoly

/-- Definitional unfolding of `helmSixExamplePoly`. -/
lemma helmSixExamplePoly_def :
    helmSixExamplePoly = QAnalogue.polyQBinom ℂ 6 2 + whiskerCycleSixPoly := by
  rfl

/-- Agreement of `helmSixExamplePoly` with `helmGraphCSPPoly 6 3`. -/
theorem helmSixExamplePoly_eq_helmGraphCSPPoly :
    helmSixExamplePoly = helmGraphCSPPoly 6 3 := by
  rw [helmSixExamplePoly_def, helmGraphCSPPoly_def, whiskerCycleSixPoly_eq_sum]

/-- The $3$-independent sets of `helmGraph 6` under `Multiplicative (ZMod 6)` exhibit the cyclic
sieving phenomenon with respect to `helmSixExamplePoly`. -/
theorem exhibitsCSP_helmGraph_six :
    ExhibitsCSP ↥((helmGraph 6).indepSetSet 3) (Multiplicative (ZMod 6)) helmSixExamplePoly := by
  rw [helmSixExamplePoly_eq_helmGraphCSPPoly]
  exact exhibitsCSP_helmGraph (n := 6) (k := 3) (by decide) (by decide)

/-- At any primitive sixth root of unity `ω : ℂ`, `helmSixExamplePoly` evaluates to `0`. -/
theorem eval_helmSixExamplePoly_of_order_six {ω : ℂ} (hω : IsPrimitiveRoot ω 6) :
    helmSixExamplePoly.eval ω = 0 := by
  rw [helmSixExamplePoly_def, Polynomial.eval_add,
    eval_polyQBinom_primitiveRoot 2 (by decide) dvd_rfl hω,
    eval_whiskerCycleSixPoly_of_order_six hω]
  norm_num

/-- At any primitive cube root of unity `ω : ℂ`, `helmSixExamplePoly` evaluates to `4`. -/
theorem eval_helmSixExamplePoly_of_order_three {ω : ℂ} (hω : IsPrimitiveRoot ω 3) :
    helmSixExamplePoly.eval ω = 4 := by
  rw [helmSixExamplePoly_def, Polynomial.eval_add,
    eval_polyQBinom_primitiveRoot 2 (by decide) (by decide : 3 ∣ 6) hω,
    eval_whiskerCycleSixPoly_of_order_three hω]
  norm_num

/-- At $q = -1$, `helmSixExamplePoly` evaluates to `3`. -/
theorem eval_neg_one_helmSixExamplePoly :
    helmSixExamplePoly.eval (-1) = 3 := by
  have hprim2 : IsPrimitiveRoot (-1 : ℂ) 2 :=
    IsPrimitiveRoot.neg_one (0 : ℕ) two_ne_zero.symm
  rw [helmSixExamplePoly_def, Polynomial.eval_add,
    eval_polyQBinom_primitiveRoot 2 (by decide) (by decide : 2 ∣ 6) hprim2,
    eval_whiskerCycleSixPoly_of_order_two hprim2]
  norm_num

/-- Refutation of $f(-1) = 6$ for `helmSixExamplePoly`. -/
theorem eval_neg_one_helmSixExamplePoly_ne_six :
    helmSixExamplePoly.eval (-1) ≠ 6 := by
  rw [eval_neg_one_helmSixExamplePoly]
  norm_num

/-- Exactly `3` independent sets of size `3` in `helmGraph 6` are fixed by the order-$2$ rotation
`Multiplicative.ofAdd (3 : ZMod 6)`. -/
theorem natCard_fixedBy_helmSix_three_halfTurn :
    Nat.card (MulAction.fixedBy ↥((helmGraph 6).indepSetSet 3)
      (Multiplicative.ofAdd (3 : ZMod 6))) = 3 := by
  have hord : orderOf (Multiplicative.ofAdd (3 : ZMod 6)) = 2 := by
    rw [orderOf_ofAdd_eq_addOrderOf, show (3 : ZMod 6) = ((3 : ℕ) : ZMod 6) by rfl,
      ZMod.addOrderOf_coe 3 (by decide)]
    decide
  have hprim : IsPrimitiveRoot (-1 : ℂ) (orderOf (Multiplicative.ofAdd (3 : ZMod 6))) := by
    rw [hord]
    exact IsPrimitiveRoot.neg_one (0 : ℕ) two_ne_zero.symm
  have hfix := exhibitsCSP_helmGraph_six.2.2.2 (Multiplicative.ofAdd (3 : ZMod 6)) (-1 : ℂ) hprim
  rw [eval_neg_one_helmSixExamplePoly] at hfix
  exact_mod_cast hfix

end Papers.arxiv_2605_03083
