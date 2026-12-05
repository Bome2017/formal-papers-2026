module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob A White, "Cyclic Sieving Phenomenon
   for Independent sets of graphs", arXiv:2605.03083 (v1), https://arxiv.org/abs/2605.03083.
   Original paper copyright (c) 2026 Jacob A White, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2605_03083.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Rat.Cast.Defs

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Data.Finset.Sort

/-!
# Independent-Set Generating Functions and Closed-Form Cycle-Power Polynomials

This module develops under standard Lean axioms the shifted vertex-sum generating functions
for $k$-independent sets of path powers $P_n^r$ and cycle powers $C_n^r$, together with the
exact polynomial divisibility and closed-form identities underlying the cycle-power cyclic
sieving polynomial $i_{k,r,n}(q)$:

1. **Path power adjacency and decidability**: characterizes adjacency in
   `(SimpleGraph.pathGraph n).graphPower r`, equips it with a computable `DecidableRel` instance,
   and proves `(SimpleGraph.pathGraph n).graphPower r ≤ (SimpleGraph.cycleGraph n).graphPower r`.
2. **Shifted vertex-sum statistic and generating functions**: defines `shiftedVertexSum`,
   `laurentIndepGen`, `indepGenPolyOfFinset`, and `indepGenPoly`, proves nonnegativity of
   `shiftedVertexSum` on independent sets of $P_n^r$ and $C_n^r$ (and hence compatibility of
   `indepGenPoly` with `laurentIndepGen` via `Polynomial.toLaurent`), proves specialization at $1$,
   and verifies the paper's benchmark calculations on $\{0, 5, 9, 11\}$ and $P_5^2$.
3. **Closed-form cycle-power polynomial and divisibility**: defines `cyclePowerCSPPoly`, proves
   that $[k]_X \mid [r k]_X$ with explicit quotient $\sum_{j = 0}^{r - 1} X^{j k}$, proves exact
   divisibility $[n - r k]_X \mid [n]_X \binom{n - r k}{k}_X$, and establishes the explicit
   decomposition of `cyclePowerCSPPoly` for $(r + 1) k \le n$.
4. **Closed formulas for $P_n^r$ and $C_n^r$**: proves
   $i_k(P_n^r, q) = \binom{n + r - r k}{k}_q$ for all $k > 0$ (and $i_0(P_n^r, q) = 1$), the
   cycle-power recursion expressing $i_k(C_n^r, q)$ in terms of $i_{k - 1}(P_{n - 1 - 2r}^r, q)$
   and $i_k(P_{n - r}^r, q)$, the closed formula $i_k(C_n^r, q) = i_{k,r,n}(q)$, and vanishing
   for $k \ge 2$ when $n < (r + 1) k$.
5. **Counting corollary**: evaluates at $q = 1$ to obtain
   $|\mathcal{I}_k(C_n^r)| = \frac{n}{n - r k} \binom{n - r k}{k}$ in $\mathbb{N}$ and
   $\mathbb{Q}$.

## Main declarations

* **Path powers**: `Papers.arxiv_2605_03083.pathGraph_graphPower_adj_iff`,
  `Papers.arxiv_2605_03083.instDecidableRelPathGraphPowerAdj`,
  `Papers.arxiv_2605_03083.pathGraph_graphPower_le_cycleGraph_graphPower`.
* **Generating functions**: `Papers.arxiv_2605_03083.shiftedVertexSum`,
  `Papers.arxiv_2605_03083.laurentIndepGen`, `Papers.arxiv_2605_03083.indepGenPolyOfFinset`,
  `Papers.arxiv_2605_03083.indepGenPoly`,
  `Papers.arxiv_2605_03083.shiftedVertexSum_nonneg_of_pathPower`,
  `Papers.arxiv_2605_03083.shiftedVertexSum_nonneg_of_cyclePower`,
  `Papers.arxiv_2605_03083.toLaurent_indepGenPoly_pathGraph_graphPower`,
  `Papers.arxiv_2605_03083.toLaurent_indepGenPoly_cycleGraph_graphPower`,
  `Papers.arxiv_2605_03083.eval_one_indepGenPoly`.
* **Cycle-power CSP polynomial and divisibility**:
  `Papers.arxiv_2605_03083.cyclePowerCSPPoly`,
  `Papers.arxiv_2605_03083.polyQInt_dvd_polyQInt_mul`,
  `Papers.arxiv_2605_03083.polyQInt_div_polyQInt_mul`,
  `Papers.arxiv_2605_03083.polyQInt_dvd_mul_polyQBinom`,
  `Papers.arxiv_2605_03083.mul_cyclePowerCSPPoly_eq`,
  `Papers.arxiv_2605_03083.cyclePowerCSPPoly_eq_add`.
* **Closed formulas and counting corollary**:
  `Papers.arxiv_2605_03083.indepGenPoly_pathGraph_graphPower_zero`,
  `Papers.arxiv_2605_03083.indepGenPoly_pathGraph_graphPower_of_pos`,
  `Papers.arxiv_2605_03083.indepGenPoly_pathGraph_graphPower`,
  `Papers.arxiv_2605_03083.indepGenPoly_cycleGraph_graphPower_rec`,
  `Papers.arxiv_2605_03083.indepGenPoly_cycleGraph_graphPower`,
  `Papers.arxiv_2605_03083.indepGenPoly_cycleGraph_graphPower_zero`,
  `Papers.arxiv_2605_03083.indepSetFinset_cycleGraph_graphPower_eq_empty_of_lt`,
  `Papers.arxiv_2605_03083.indepGenPoly_cycleGraph_graphPower_eq_zero_of_lt`,
  `Papers.arxiv_2605_03083.card_indepSetFinset_cycleGraph_graphPower_mul`,
  `Papers.arxiv_2605_03083.card_indepSetFinset_cycleGraph_graphPower`,
  `Papers.arxiv_2605_03083.natCard_indepSetSet_cycleGraph_graphPower`,
  `Papers.arxiv_2605_03083.card_indepSetFinset_cycleGraph_graphPower_rat`.

## Source correspondence

Corresponds to `arxiv.tex`:

* Section 1, lines 98–104 (Theorem 1, `\label{thm:main}` definition of $i_{k,r,n}(q)$ and its
  polynomiality): `cyclePowerCSPPoly`, `polyQInt_dvd_mul_polyQBinom`, `mul_cyclePowerCSPPoly_eq`,
  `cyclePowerCSPPoly_eq_add`.
* Section 1, line 359 (enumerative corollary for $|\mathcal{I}_k(C_n^r)|$):
  `card_indepSetFinset_cycleGraph_graphPower_mul`, `card_indepSetFinset_cycleGraph_graphPower`,
  `natCard_indepSetSet_cycleGraph_graphPower`, `card_indepSetFinset_cycleGraph_graphPower_rat`.
* Section 2, lines 405–416 (definition of $\mathrm{sum}_r(A)$, $i(\mathcal{J}, q)$, $i_k(G, q)$,
  nonnegativity, and examples): `shiftedVertexSum`, `shiftedVertexSum_example_twelve`,
  `laurentIndepGen`, `indepGenPolyOfFinset`, `indepGenPoly`,
  `shiftedVertexSum_nonneg_of_pathPower`, `shiftedVertexSum_nonneg_of_cyclePower`,
  `toLaurent_indepGenPoly_pathGraph_graphPower`, `toLaurent_indepGenPoly_cycleGraph_graphPower`,
  `indepSetFinset_pathGraph_five_graphPower_two`,
  `indepGenPoly_pathGraph_five_graphPower_two_eq_polyQBinom`,
  `indepGenPoly_pathGraph_five_graphPower_two_eq_poly`.
* Section 2, lines 418–461 (Proposition 3):
  `indepGenPoly_pathGraph_graphPower_of_pos`, `indepGenPoly_pathGraph_graphPower`,
  `indepGenPoly_cycleGraph_graphPower_rec`, `indepGenPoly_cycleGraph_graphPower`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_03083

/-! ### 1. Path Power Adjacency, Decidability, and Subgraph Inclusion -/

/-- Two vertices `u, v : Fin n` are adjacent in `(SimpleGraph.pathGraph n).graphPower r` if and
only if they are distinct and `max (u.val - v.val) (v.val - u.val) ≤ r`. -/
theorem pathGraph_graphPower_adj_iff {n r : ℕ} {u v : Fin n} :
    ((SimpleGraph.pathGraph n).graphPower r).Adj u v ↔
      u ≠ v ∧ max (u.val - v.val) (v.val - u.val) ≤ r := by
  rw [SimpleGraph.graphPower_adj, SimpleGraph.edist_pathGraph, Nat.cast_le]
  refine and_congr_right fun _ ↦ ?_
  have h : Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) = max (u.val - v.val) (v.val - u.val) := by
    omega
  rw [h]

/-- Arithmetic inequality form of `pathGraph_graphPower_adj_iff`. -/
theorem pathGraph_graphPower_adj_iff_le {n r : ℕ} {u v : Fin n} :
    ((SimpleGraph.pathGraph n).graphPower r).Adj u v ↔
      u ≠ v ∧ u.val ≤ v.val + r ∧ v.val ≤ u.val + r := by
  rw [pathGraph_graphPower_adj_iff]
  omega

/-- Decidable adjacency on `(SimpleGraph.pathGraph n).graphPower r`. -/
scoped instance instDecidableRelPathGraphPowerAdj (n r : ℕ) :
    DecidableRel ((SimpleGraph.pathGraph n).graphPower r).Adj :=
  fun _ _ ↦ decidable_of_iff' _ pathGraph_graphPower_adj_iff

/-- Every distance power of `SimpleGraph.pathGraph n` is a subgraph of the corresponding distance
power of `SimpleGraph.cycleGraph n`. -/
theorem pathGraph_graphPower_le_cycleGraph_graphPower (n r : ℕ) :
    (SimpleGraph.pathGraph n).graphPower r ≤ (SimpleGraph.cycleGraph n).graphPower r :=
  SimpleGraph.graphPower_mono SimpleGraph.pathGraph_le_cycleGraph le_rfl

/-! ### 2. Shifted Vertex-Sum Statistic and Generating Functions -/

/-- The shifted vertex sum $\mathrm{sum}_r(A) = -(r + 1) \binom{|A|}{2} + \sum_{a \in A} a$ for a
vertex subset `A : Finset (Fin n)`. -/
def shiftedVertexSum {n : ℕ} (r : ℕ) (A : Finset (Fin n)) : ℤ :=
  -((r + 1 : ℤ) * (Nat.choose A.card 2 : ℤ)) + ∑ a ∈ A, (a.val : ℤ)

/-- Definitional unfolding of `shiftedVertexSum`. -/
lemma shiftedVertexSum_def {n : ℕ} (r : ℕ) (A : Finset (Fin n)) :
    shiftedVertexSum r A = -((r + 1 : ℤ) * (Nat.choose A.card 2 : ℤ)) + ∑ a ∈ A, (a.val : ℤ) :=
  rfl

/-- Benchmark evaluation of `shiftedVertexSum`: for $n = 12$ and $r = 3$,
$\mathrm{sum}_3(\{0, 5, 9, 11\}) = 1$. -/
theorem shiftedVertexSum_example_twelve :
    shiftedVertexSum (n := 12) 3 ({0, 5, 9, 11} : Finset (Fin 12)) = 1 := by
  decide

/-- The Laurent-polynomial generating function $\sum_{A \in J} T^{\mathrm{sum}_r(A)}$ over a
family `J : Finset (Finset (Fin n))`. -/
noncomputable def laurentIndepGen {n : ℕ} (r : ℕ) (J : Finset (Finset (Fin n))) :
    LaurentPolynomial ℂ :=
  ∑ A ∈ J, LaurentPolynomial.T (shiftedVertexSum r A)

/-- Definitional unfolding of `laurentIndepGen`. -/
lemma laurentIndepGen_def {n : ℕ} (r : ℕ) (J : Finset (Finset (Fin n))) :
    laurentIndepGen r J = ∑ A ∈ J, LaurentPolynomial.T (shiftedVertexSum r A) :=
  rfl

/-- The polynomial generating function $\sum_{A \in J} X^{\mathrm{sum}_r(A)^+}$ over a family
`J : Finset (Finset (Fin n))`, truncating exponents at $0$ via `.toNat`. -/
noncomputable def indepGenPolyOfFinset {n : ℕ} (r : ℕ) (J : Finset (Finset (Fin n))) :
    Polynomial ℂ :=
  ∑ A ∈ J, Polynomial.X ^ (shiftedVertexSum r A).toNat

/-- Definitional unfolding of `indepGenPolyOfFinset`. -/
lemma indepGenPolyOfFinset_def {n : ℕ} (r : ℕ) (J : Finset (Finset (Fin n))) :
    indepGenPolyOfFinset r J = ∑ A ∈ J, Polynomial.X ^ (shiftedVertexSum r A).toNat :=
  rfl

/-- The shifted vertex-sum generating polynomial $i_k(G, q)$ over all $k$-independent sets of a
graph `G` on `Fin n`. -/
noncomputable def indepGenPoly {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r k : ℕ) : Polynomial ℂ :=
  indepGenPolyOfFinset r (G.indepSetFinset k)

/-- Definitional unfolding of `indepGenPoly`. -/
lemma indepGenPoly_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r k : ℕ) :
    indepGenPoly G r k = indepGenPolyOfFinset r (G.indepSetFinset k) :=
  rfl

private lemma orderEmbOfFin_sub_step_le_of_pathPower {n r k : ℕ} {A : Finset (Fin n)}
    (hcard : A.card = k)
    (hindep : ((SimpleGraph.pathGraph n).graphPower r).IsIndepSet (A : Set (Fin n))) :
    ∀ {d : ℕ} {j i : Fin k}, i.val = j.val + d →
      (A.orderEmbOfFin hcard j).val + d * (r + 1) ≤ (A.orderEmbOfFin hcard i).val
  | 0, j, i, hij => by
    have heq : i = j := Fin.ext (by omega)
    subst heq; simp
  | d + 1, j, i, hij => by
    let i' : Fin k := ⟨j.val + d, by omega⟩
    have ih := orderEmbOfFin_sub_step_le_of_pathPower hcard hindep (d := d) (j := j) (i := i') rfl
    have hlt : i' < i := by change j.val + d < i.val; omega
    have hu_mem : A.orderEmbOfFin hcard i' ∈ A := A.orderEmbOfFin_mem hcard i'
    have hv_mem : A.orderEmbOfFin hcard i ∈ A := A.orderEmbOfFin_mem hcard i
    have huv_lt : A.orderEmbOfFin hcard i' < A.orderEmbOfFin hcard i :=
      (A.orderEmbOfFin hcard).strictMono hlt
    have hnadj := hindep hu_mem hv_mem huv_lt.ne
    dsimp only at hnadj
    rw [pathGraph_graphPower_adj_iff] at hnadj
    have hval_lt : (A.orderEmbOfFin hcard i').val < (A.orderEmbOfFin hcard i).val := huv_lt
    have hstep : (A.orderEmbOfFin hcard i').val + (r + 1) ≤ (A.orderEmbOfFin hcard i).val := by
      by_contra hcon
      exact hnadj ⟨huv_lt.ne, by omega⟩
    calc
      (A.orderEmbOfFin hcard j).val + (d + 1) * (r + 1)
          = ((A.orderEmbOfFin hcard j).val + d * (r + 1)) + (r + 1) := by ring
      _ ≤ (A.orderEmbOfFin hcard i').val + (r + 1) := Nat.add_le_add_right ih (r + 1)
      _ ≤ (A.orderEmbOfFin hcard i).val := hstep

private lemma orderEmbOfFin_step_le_of_pathPower {n r k : ℕ} {A : Finset (Fin n)}
    (hcard : A.card = k)
    (hindep : ((SimpleGraph.pathGraph n).graphPower r).IsIndepSet (A : Set (Fin n)))
    (i : Fin k) :
    i.val * (r + 1) ≤ (A.orderEmbOfFin hcard i).val := by
  have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
  have hle := orderEmbOfFin_sub_step_le_of_pathPower hcard hindep
    (d := i.val) (j := ⟨0, hk⟩) (i := i) (by simp)
  omega

private lemma sum_fin_val_eq_choose_two (k : ℕ) : ∑ i : Fin k, i.val = Nat.choose k 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) k, Finset.sum_range_id, Nat.choose_two_right]

/-- Every $k$-independent set `A` of `(SimpleGraph.pathGraph n).graphPower r` satisfies
`0 ≤ shiftedVertexSum r A`. -/
theorem shiftedVertexSum_nonneg_of_pathPower {n r k : ℕ} {A : Finset (Fin n)}
    (hA : A ∈ ((SimpleGraph.pathGraph n).graphPower r).indepSetFinset k) :
    0 ≤ shiftedVertexSum r A := by
  rw [SimpleGraph.mem_indepSetFinset_iff] at hA
  have hcard : A.card = k := hA.card_eq
  have hsum_eq : ∑ a ∈ A, a.val = ∑ i : Fin k, (A.orderEmbOfFin hcard i).val := by
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ A hcard]
    rw [Finset.sum_map]; rfl
  have hsum_le : (r + 1) * Nat.choose k 2 ≤ ∑ a ∈ A, a.val := by
    rw [hsum_eq, ← sum_fin_val_eq_choose_two k, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm]
    exact orderEmbOfFin_step_le_of_pathPower hcard hA.isIndepSet i
  rw [shiftedVertexSum_def, hcard]
  have hcast : ((r + 1 : ℤ) * (Nat.choose k 2 : ℤ)) ≤ ∑ a ∈ A, (a.val : ℤ) := by
    exact_mod_cast hsum_le
  linarith

/-- Every $k$-independent set `A` of `(SimpleGraph.cycleGraph n).graphPower r` satisfies
`0 ≤ shiftedVertexSum r A`. -/
theorem shiftedVertexSum_nonneg_of_cyclePower {n r k : ℕ} {A : Finset (Fin n)}
    (hA : A ∈ ((SimpleGraph.cycleGraph n).graphPower r).indepSetFinset k) :
    0 ≤ shiftedVertexSum r A := by
  rw [SimpleGraph.mem_indepSetFinset_iff] at hA
  refine shiftedVertexSum_nonneg_of_pathPower (k := k) ?_
  rw [SimpleGraph.mem_indepSetFinset_iff]
  exact ⟨fun u hu v hv hne hadj ↦
    hA.isIndepSet hu hv hne (pathGraph_graphPower_le_cycleGraph_graphPower n r hadj), hA.card_eq⟩

/-- Whenever `shiftedVertexSum r A ≥ 0` on every `A ∈ J`, `Polynomial.toLaurent` maps
`indepGenPolyOfFinset r J` to `laurentIndepGen r J`. -/
theorem toLaurent_indepGenPolyOfFinset_of_nonneg {n r : ℕ} {J : Finset (Finset (Fin n))}
    (hJ : ∀ A ∈ J, 0 ≤ shiftedVertexSum r A) :
    (indepGenPolyOfFinset r J).toLaurent = laurentIndepGen r J := by
  rw [indepGenPolyOfFinset_def, laurentIndepGen_def, map_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [Polynomial.toLaurent_X_pow, Int.toNat_of_nonneg (hJ A hA)]

/-- Compatibility of `indepGenPoly` and `laurentIndepGen` on
`(SimpleGraph.pathGraph n).graphPower r`. -/
theorem toLaurent_indepGenPoly_pathGraph_graphPower (n r k : ℕ) :
    (indepGenPoly ((SimpleGraph.pathGraph n).graphPower r) r k).toLaurent =
      laurentIndepGen r (((SimpleGraph.pathGraph n).graphPower r).indepSetFinset k) :=
  toLaurent_indepGenPolyOfFinset_of_nonneg fun _ hA ↦ shiftedVertexSum_nonneg_of_pathPower hA

/-- Compatibility of `indepGenPoly` and `laurentIndepGen` on
`(SimpleGraph.cycleGraph n).graphPower r`. -/
theorem toLaurent_indepGenPoly_cycleGraph_graphPower (n r k : ℕ) :
    (indepGenPoly ((SimpleGraph.cycleGraph n).graphPower r) r k).toLaurent =
      laurentIndepGen r (((SimpleGraph.cycleGraph n).graphPower r).indepSetFinset k) :=
  toLaurent_indepGenPolyOfFinset_of_nonneg fun _ hA ↦ shiftedVertexSum_nonneg_of_cyclePower hA

/-- Evaluating `indepGenPoly G r k` at `1` yields the number of $k$-independent sets of `G`. -/
@[simp]
theorem eval_one_indepGenPoly {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r k : ℕ) :
    (indepGenPoly G r k).eval 1 = ((G.indepSetFinset k).card : ℂ) := by
  rw [indepGenPoly_def, indepGenPolyOfFinset_def]
  change (Polynomial.evalRingHom (1 : ℂ)) _ = _
  rw [map_sum]; simp

/-- For every graph `G` on `Fin n`, `indepGenPoly G r 0 = 1`. -/
@[simp]
theorem indepGenPoly_zero {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : ℕ) :
    indepGenPoly G r 0 = 1 := by
  have hset : G.indepSetFinset 0 = {∅} := by
    ext A
    simp only [SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff,
      Finset.card_eq_zero, Finset.mem_singleton]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ hx _ _ _ ↦ by simp [h] at hx, h⟩⟩
  rw [indepGenPoly_def, hset, indepGenPolyOfFinset_def, Finset.sum_singleton]
  simp [shiftedVertexSum_def]

/-- Benchmark enumeration: $\mathcal{I}_2(P_5^2) = \{\{0, 3\}, \{0, 4\}, \{1, 4\}\}$. -/
theorem indepSetFinset_pathGraph_five_graphPower_two :
    ((SimpleGraph.pathGraph 5).graphPower 2).indepSetFinset 2 = {{0, 3}, {0, 4}, {1, 4}} := by
  decide

/-- Benchmark evaluation: $i_2(P_5^2, q) = 1 + q + q^2$. -/
theorem indepGenPoly_pathGraph_five_graphPower_two_eq_poly :
    indepGenPoly ((SimpleGraph.pathGraph 5).graphPower 2) 2 2 =
      1 + Polynomial.X + Polynomial.X ^ 2 := by
  rw [indepGenPoly_def, indepSetFinset_pathGraph_five_graphPower_two, indepGenPolyOfFinset_def]
  have h1 : ({0, 3} : Finset (Fin 5)) ∉ ({{0, 4}, {1, 4}} : Finset (Finset (Fin 5))) := by
    decide
  have h2 :
      ({0, 4} : Finset (Fin 5)) ∉ ({({1, 4} : Finset (Fin 5))} : Finset (Finset (Fin 5))) := by
    decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  have hs03 : shiftedVertexSum (n := 5) 2 {0, 3} = 0 := by decide
  have hs04 : shiftedVertexSum (n := 5) 2 {0, 4} = 1 := by decide
  have hs14 : shiftedVertexSum (n := 5) 2 {1, 4} = 2 := by decide
  rw [hs03, hs04, hs14]; norm_num; ring

/-- Benchmark $q$-binomial identity: $i_2(P_5^2, q) = \binom{3}{2}_q$. -/
theorem indepGenPoly_pathGraph_five_graphPower_two_eq_polyQBinom :
    indepGenPoly ((SimpleGraph.pathGraph 5).graphPower 2) 2 2 = QAnalogue.polyQBinom ℂ 3 2 := by
  rw [indepGenPoly_pathGraph_five_graphPower_two_eq_poly]
  simp only [QAnalogue.polyQBinom_def, QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_self,
    QAnalogue.qBinom_one_right, QAnalogue.qBinom_zero_left_succ, QAnalogue.qBinom_zero_right,
    QAnalogue.qInt_zero]
  ring

/-! ### 3. Closed-Form Cycle-Power Polynomial and Exact Polynomial Divisibility -/

/-- The closed-form cycle-power polynomial
$i_{k,r,n}(q) = \frac{[n]_q}{[n - rk]_q} \binom{n - rk}{k}_q \in \mathbb{C}[X]$. -/
noncomputable def cyclePowerCSPPoly (n r k : ℕ) : Polynomial ℂ :=
  (QAnalogue.polyQInt ℂ n * QAnalogue.polyQBinom ℂ (n - r * k) k) /
    QAnalogue.polyQInt ℂ (n - r * k)

/-- Definitional unfolding of `cyclePowerCSPPoly`. -/
lemma cyclePowerCSPPoly_def (n r k : ℕ) :
    cyclePowerCSPPoly n r k =
      (QAnalogue.polyQInt ℂ n * QAnalogue.polyQBinom ℂ (n - r * k) k) /
        QAnalogue.polyQInt ℂ (n - r * k) :=
  rfl

private lemma polyQInt_mul_eq (r k : ℕ) :
    QAnalogue.polyQInt ℂ (r * k) =
      QAnalogue.polyQInt ℂ k * ∑ j ∈ Finset.range r, Polynomial.X ^ (j * k) := by
  rw [QAnalogue.polyQInt_def, mul_comm r k, QAnalogue.qInt_mul, QAnalogue.qInt_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← pow_mul, mul_comm k j]

/-- Exact divisibility $[k]_X \mid [rk]_X$ in $\mathbb{C}[X]$. -/
theorem polyQInt_dvd_polyQInt_mul (r k : ℕ) :
    QAnalogue.polyQInt ℂ k ∣ QAnalogue.polyQInt ℂ (r * k) :=
  ⟨∑ j ∈ Finset.range r, Polynomial.X ^ (j * k), polyQInt_mul_eq r k⟩

/-- For $0 < k$, the exact quotient $[rk]_X / [k]_X$ in $\mathbb{C}[X]$ equals
$\sum_{j = 0}^{r - 1} X^{j k}$. -/
theorem polyQInt_div_polyQInt_mul (r k : ℕ) (hk : 0 < k) :
    QAnalogue.polyQInt ℂ (r * k) / QAnalogue.polyQInt ℂ k =
      ∑ j ∈ Finset.range r, Polynomial.X ^ (j * k) := by
  have hne : QAnalogue.polyQInt ℂ k ≠ 0 := (QAnalogue.monic_polyQInt ℂ hk).ne_zero
  rw [polyQInt_mul_eq, mul_div_cancel_left₀ _ hne]

private lemma polyQInt_mul_polyQBinom_factor {n r k : ℕ} (hk : 0 < k) (h : (r + 1) * k ≤ n) :
    QAnalogue.polyQInt ℂ n * QAnalogue.polyQBinom ℂ (n - r * k) k =
      QAnalogue.polyQInt ℂ (n - r * k) *
        ((∑ j ∈ Finset.range r, Polynomial.X ^ (j * k)) *
            QAnalogue.polyQBinom ℂ (n - r * k - 1) (k - 1) +
          Polynomial.X ^ (r * k) * QAnalogue.polyQBinom ℂ (n - r * k) k) := by
  set m := n - r * k
  have hrk : r * k + m = n := by
    have : r * k ≤ n := by nlinarith
    omega
  have hm_ge : k ≤ m := by
    have : r * k + k ≤ n := by nlinarith
    omega
  have hm_pos : 0 < m := hk.trans_le hm_ge
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have habs :
      QAnalogue.polyQBinom ℂ m k * QAnalogue.polyQInt ℂ k =
        QAnalogue.polyQInt ℂ m * QAnalogue.polyQBinom ℂ (m - 1) (k - 1) := by
    rw [hd, hk', Nat.succ_sub_one, Nat.succ_sub_one, QAnalogue.polyQBinom_def,
      QAnalogue.polyQInt_def, QAnalogue.polyQInt_def, QAnalogue.polyQBinom_def]
    exact QAnalogue.qBinom_succ_mul_qInt (Polynomial.X : Polynomial ℂ) d k'
  have hadd :
      QAnalogue.polyQInt ℂ n =
        QAnalogue.polyQInt ℂ (r * k) + Polynomial.X ^ (r * k) * QAnalogue.polyQInt ℂ m := by
    conv_lhs => rw [← hrk]
    exact QAnalogue.qInt_add (Polynomial.X : Polynomial ℂ) (r * k) m
  calc
    QAnalogue.polyQInt ℂ n * QAnalogue.polyQBinom ℂ m k
        = QAnalogue.polyQInt ℂ (r * k) * QAnalogue.polyQBinom ℂ m k +
            Polynomial.X ^ (r * k) * QAnalogue.polyQInt ℂ m * QAnalogue.polyQBinom ℂ m k := by
          rw [hadd, add_mul]
    _ = (∑ j ∈ Finset.range r, Polynomial.X ^ (j * k)) *
            (QAnalogue.polyQBinom ℂ m k * QAnalogue.polyQInt ℂ k) +
          QAnalogue.polyQInt ℂ m * (Polynomial.X ^ (r * k) * QAnalogue.polyQBinom ℂ m k) := by
          rw [polyQInt_mul_eq]; ring
    _ = QAnalogue.polyQInt ℂ m *
          ((∑ j ∈ Finset.range r, Polynomial.X ^ (j * k)) *
              QAnalogue.polyQBinom ℂ (m - 1) (k - 1) +
            Polynomial.X ^ (r * k) * QAnalogue.polyQBinom ℂ m k) := by
          rw [habs]; ring

/-- Whenever $r k < n$, $[n - rk]_X$ divides $[n]_X \binom{n - rk}{k}_X$ in $\mathbb{C}[X]$. -/
theorem polyQInt_dvd_mul_polyQBinom {n r k : ℕ} (h : r * k < n) :
    QAnalogue.polyQInt ℂ (n - r * k) ∣
      QAnalogue.polyQInt ℂ n * QAnalogue.polyQBinom ℂ (n - r * k) k := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    by_cases hkn : (r + 1) * k ≤ n
    · exact ⟨_, polyQInt_mul_polyQBinom_factor hk hkn⟩
    · have hmul : (r + 1) * k = r * k + k := by ring
      have hlt : n - r * k < k := by omega
      rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_eq_zero_of_lt _ hlt, mul_zero]
      exact dvd_zero _

/-- Denominator-cleared identity for `cyclePowerCSPPoly` when $r k < n$:
$[n - rk]_X \cdot i_{k,r,n}(X) = [n]_X \binom{n - rk}{k}_X$. -/
theorem mul_cyclePowerCSPPoly_eq {n r k : ℕ} (h : r * k < n) :
    QAnalogue.polyQInt ℂ (n - r * k) * cyclePowerCSPPoly n r k =
      QAnalogue.polyQInt ℂ n * QAnalogue.polyQBinom ℂ (n - r * k) k := by
  have hm : 0 < n - r * k := Nat.sub_pos_of_lt h
  have hne : QAnalogue.polyQInt ℂ (n - r * k) ≠ 0 := (QAnalogue.monic_polyQInt ℂ hm).ne_zero
  rw [cyclePowerCSPPoly_def]
  exact EuclideanDomain.mul_div_cancel' hne (polyQInt_dvd_mul_polyQBinom h)

/-- Explicit polynomial decomposition of `cyclePowerCSPPoly` for $0 < k$ and $(r + 1) k \le n$:
$i_{k,r,n}(X) = \left(\sum_{j = 0}^{r - 1} X^{jk}\right)\binom{n - rk - 1}{k - 1}_X +
X^{rk}\binom{n - rk}{k}_X$. -/
theorem cyclePowerCSPPoly_eq_add {n r k : ℕ} (hk : 0 < k) (h : (r + 1) * k ≤ n) :
    cyclePowerCSPPoly n r k =
      (∑ j ∈ Finset.range r, Polynomial.X ^ (j * k)) *
          QAnalogue.polyQBinom ℂ (n - r * k - 1) (k - 1) +
        Polynomial.X ^ (r * k) * QAnalogue.polyQBinom ℂ (n - r * k) k := by
  have hrk : r * k < n := by nlinarith
  have hm : 0 < n - r * k := Nat.sub_pos_of_lt hrk
  have hne : QAnalogue.polyQInt ℂ (n - r * k) ≠ 0 := (QAnalogue.monic_polyQInt ℂ hm).ne_zero
  apply mul_left_cancel₀ hne
  rw [mul_cyclePowerCSPPoly_eq hrk, polyQInt_mul_polyQBinom_factor hk h]

/-! ### 4. Closed Formulas for Path Powers and Cycle Powers -/

private lemma indepGenPoly_congr_graph {n : ℕ} {G H : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G = H) (r k : ℕ) :
    indepGenPoly G r k = indepGenPoly H r k := by
  subst h; congr 2

private lemma indepGenPoly_bot (n k : ℕ) :
    indepGenPoly (⊥ : SimpleGraph (Fin n)) 0 k = QAnalogue.polyQBinom ℂ n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      have hempty : ((⊥ : SimpleGraph (Fin 0)).indepSetFinset (k + 1)) = ∅ := by
        ext A
        simp only [SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff,
          Finset.notMem_empty, iff_false, not_and]
        intro _ hcard
        have hle := A.card_le_univ
        rw [Fintype.card_fin] at hle; omega
      rw [indepGenPoly_def, hempty, indepGenPolyOfFinset_def, Finset.sum_empty,
        QAnalogue.polyQBinom_zero_left_succ]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [indepGenPoly_def, indepGenPolyOfFinset_def]
      let J := (⊥ : SimpleGraph (Fin (n + 1))).indepSetFinset (k + 1)
      let f : Finset (Fin (n + 1)) → Polynomial ℂ :=
        fun A ↦ Polynomial.X ^ (shiftedVertexSum 0 A).toNat
      have hsplit := Finset.sum_filter_add_sum_filter_not J (fun A ↦ Fin.last n ∉ A) f
      change ∑ A ∈ J, f A = QAnalogue.polyQBinom ℂ (n + 1) (k + 1)
      rw [← hsplit, QAnalogue.polyQBinom_def, QAnalogue.qBinom_succ_succ',
        ← QAnalogue.polyQBinom_def, ← QAnalogue.polyQBinom_def]
      have hlast_not : ∀ B : Finset (Fin n), Fin.last n ∉ B.map Fin.castSuccEmb := by
        intro B hmem
        rcases Finset.mem_map.mp hmem with ⟨b, _, hb⟩
        have hv := congrArg Fin.val hb; simp at hv; omega
      have hpre_img : ∀ B : Finset (Fin (n + 1)), Fin.last n ∉ B →
          (B.preimage Fin.castSucc (Fin.castSucc_injective n).injOn).image Fin.castSucc = B := by
        intro B hnot
        ext x; simp only [Finset.mem_image, Finset.mem_preimage]
        refine ⟨fun ⟨_, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ?_⟩
        have hne : x ≠ Fin.last n := fun h ↦ hnot (h ▸ hx)
        have hlt : x.val < n := by
          have := x.isLt; have hne' : x.val ≠ n := fun h ↦ hne (Fin.ext h); omega
        exact ⟨⟨x.val, hlt⟩, by simpa using hx, Fin.ext rfl⟩
      have hpart1 :
          ∑ A ∈ J with Fin.last n ∉ A, f A = QAnalogue.polyQBinom ℂ n (k + 1) := by
        rw [← ih (k + 1), indepGenPoly_def, indepGenPolyOfFinset_def]; symm
        refine Finset.sum_bij'
          (fun A _ ↦ A.map Fin.castSuccEmb)
          (fun B _ ↦ B.preimage Fin.castSucc (Fin.castSucc_injective n).injOn) ?_ ?_ ?_ ?_ ?_
        · intro A hA
          rw [SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff] at hA
          rw [Finset.mem_filter, SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff]
          exact ⟨⟨fun u _ v _ _ ↦ by simp, by rw [Finset.card_map, hA.2]⟩, hlast_not A⟩
        · intro B hB
          rw [Finset.mem_filter, SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff]
            at hB
          rw [SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff]
          exact ⟨fun u _ v _ _ ↦ by simp, by
            rw [← Finset.card_image_of_injective _ (Fin.castSucc_injective n),
              hpre_img B hB.2, hB.1.2]⟩
        · intro A _; ext x; simp
        · intro B hB
          rw [Finset.mem_filter] at hB
          simpa [Finset.map_eq_image] using hpre_img B hB.2
        · intro A _; dsimp [f]; simp [shiftedVertexSum_def]
      have hpart2 :
          ∑ A ∈ J with ¬ Fin.last n ∉ A, f A =
            Polynomial.X ^ (n - k) * QAnalogue.polyQBinom ℂ n k := by
        rw [← ih k, indepGenPoly_def, indepGenPolyOfFinset_def, Finset.mul_sum]; symm
        refine Finset.sum_bij'
          (fun B _ ↦ insert (Fin.last n) (B.map Fin.castSuccEmb))
          (fun A _ ↦ (A.erase (Fin.last n)).preimage Fin.castSucc (Fin.castSucc_injective n).injOn)
          ?_ ?_ ?_ ?_ ?_
        · intro B hB
          rw [SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff] at hB
          rw [Finset.mem_filter, SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff]
          exact ⟨⟨fun u _ v _ _ ↦ by simp, by
            rw [Finset.card_insert_of_notMem (hlast_not B), Finset.card_map, hB.2]⟩,
            not_not.mpr (Finset.mem_insert_self _ _)⟩
        · intro A hA
          rw [Finset.mem_filter, SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff]
            at hA
          rw [SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff]
          have hmem : Fin.last n ∈ A := not_not.mp hA.2
          exact ⟨fun u _ v _ _ ↦ by simp, by
            rw [← Finset.card_image_of_injective _ (Fin.castSucc_injective n),
              hpre_img (A.erase (Fin.last n)) (Finset.notMem_erase _ _),
              Finset.card_erase_of_mem hmem, hA.1.2, Nat.succ_sub_one]⟩
        · intro B _
          ext x
          simp only [Finset.mem_preimage, Finset.erase_insert (hlast_not B), Finset.mem_map,
            Fin.coe_castSuccEmb]
          exact ⟨fun ⟨a, ha, hae⟩ ↦ Fin.castSucc_injective n hae ▸ ha, fun hx ↦ ⟨x, hx, rfl⟩⟩
        · intro A hA
          rw [Finset.mem_filter] at hA
          have hmem : Fin.last n ∈ A := not_not.mp hA.2
          have himg := hpre_img (A.erase (Fin.last n)) (Finset.notMem_erase _ _)
          simpa [Finset.map_eq_image, himg] using Finset.insert_erase hmem
        · intro B hB
          rw [SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff] at hB
          have hkn : k ≤ n := by simpa [Fintype.card_fin, hB.2] using B.card_le_univ
          have hnonneg : 0 ≤ shiftedVertexSum 0 B := by
            refine shiftedVertexSum_nonneg_of_pathPower (n := n) (r := 0) (k := k) ?_
            rw [SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff]
            exact ⟨fun u _ v _ _ hadj ↦ by
              rw [SimpleGraph.graphPower_zero] at hadj; exact hadj, hB.2⟩
          have hch : Nat.choose (k + 1) 2 = Nat.choose k 2 + k := by
            rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
          have hshift :
              shiftedVertexSum 0 (insert (Fin.last n) (B.map Fin.castSuccEmb)) =
                ((n - k : ℕ) : ℤ) + shiftedVertexSum 0 B := by
            rw [shiftedVertexSum_def, Finset.card_insert_of_notMem (hlast_not B), Finset.card_map,
              hB.2, Finset.sum_insert (hlast_not B), Finset.sum_map, shiftedVertexSum_def,
              hB.2, hch]
            simp only [Nat.cast_add, Nat.cast_zero, zero_add, one_mul, Fin.val_last,
              Fin.coe_castSuccEmb, Fin.val_castSucc]
            have hsub : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := Int.ofNat_sub hkn
            linarith
          dsimp [f]
          rw [hshift, Int.toNat_add (Int.natCast_nonneg _) hnonneg, Int.toNat_natCast, pow_add]
      rw [hpart1, hpart2]

/-- Base case at $k = 0$ for path-power generating polynomials: $i_0(P_n^r, q) = 1$. -/
theorem indepGenPoly_pathGraph_graphPower_zero (n r : ℕ) :
    indepGenPoly ((SimpleGraph.pathGraph n).graphPower r) r 0 = 1 :=
  indepGenPoly_zero _ r

private def pathShiftDownFun {n r k m : ℕ} (hk : 0 < k) (hm : m = n - r * (k - 1))
    (A : Finset (Fin n)) (hA : ((SimpleGraph.pathGraph n).graphPower r).IsNIndepSet k A)
    (i : Fin k) : Fin m :=
  ⟨(A.orderEmbOfFin hA.card_eq i).val - r * i.val, by
    have hcard := hA.card_eq
    have hi_le : i.val ≤ k - 1 := Nat.le_pred_of_lt i.isLt
    let i_last : Fin k := ⟨k - 1, Nat.sub_lt hk one_pos⟩
    have hstep := orderEmbOfFin_step_le_of_pathPower hcard hA.isIndepSet i
    have hri : r * i.val ≤ (A.orderEmbOfFin hcard i).val := by nlinarith
    have hsub := orderEmbOfFin_sub_step_le_of_pathPower hcard hA.isIndepSet
      (d := (k - 1) - i.val) (j := i) (i := i_last) (by simp [i_last]; omega)
    have hlt_n := (A.orderEmbOfFin hcard i_last).isLt
    have hmul_id : r * (k - 1) = r * i.val + ((k - 1) - i.val) * r := by
      have : i.val + (k - 1 - i.val) = k - 1 := by omega
      calc r * (k - 1) = r * (i.val + (k - 1 - i.val)) := by rw [this]
        _ = r * i.val + (k - 1 - i.val) * r := by ring
    have hle_prod : ((k - 1) - i.val) * r ≤ ((k - 1) - i.val) * (r + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ r)
    omega⟩

private lemma pathShiftDownFun_strictMono {n r k m : ℕ} (hk : 0 < k) (hm : m = n - r * (k - 1))
    (A : Finset (Fin n)) (hA : ((SimpleGraph.pathGraph n).graphPower r).IsNIndepSet k A) :
    StrictMono (pathShiftDownFun hk hm A hA) := by
  intro i₁ i₂ hlt
  change (pathShiftDownFun hk hm A hA i₁).val < (pathShiftDownFun hk hm A hA i₂).val
  have hcard := hA.card_eq
  have hsub := orderEmbOfFin_sub_step_le_of_pathPower hcard hA.isIndepSet
    (d := i₂.val - i₁.val) (j := i₁) (i := i₂) (by omega)
  have h1le : 1 ≤ i₂.val - i₁.val := by change i₁.val < i₂.val at hlt; omega
  have hprod : (i₂.val - i₁.val) * r + 1 ≤ (i₂.val - i₁.val) * (r + 1) := by
    have : (i₂.val - i₁.val) * (r + 1) = (i₂.val - i₁.val) * r + (i₂.val - i₁.val) := by ring
    omega
  have hr_id : r * i₂.val = r * i₁.val + (i₂.val - i₁.val) * r := by
    have hlt' : i₁.val < i₂.val := hlt
    calc r * i₂.val = r * (i₁.val + (i₂.val - i₁.val)) := by congr 1; omega
      _ = r * i₁.val + (i₂.val - i₁.val) * r := by ring
  have hstep1 := orderEmbOfFin_step_le_of_pathPower hcard hA.isIndepSet i₁
  have hri1 : r * i₁.val ≤ (A.orderEmbOfFin hcard i₁).val := by nlinarith
  dsimp [pathShiftDownFun]; omega

private def pathShiftUpFun {n r k m : ℕ} (hm_le : m + r * (k - 1) ≤ n)
    (B : Finset (Fin m)) (hB : B.card = k) (i : Fin k) : Fin n :=
  ⟨(B.orderEmbOfFin hB i).val + r * i.val, by
    have hlt_m := (B.orderEmbOfFin hB i).isLt
    have hi_le : r * i.val ≤ r * (k - 1) := Nat.mul_le_mul_left r (Nat.le_pred_of_lt i.isLt)
    omega⟩

private lemma pathShiftUpFun_strictMono {n r k m : ℕ} (hm_le : m + r * (k - 1) ≤ n)
    (B : Finset (Fin m)) (hB : B.card = k) :
    StrictMono (pathShiftUpFun hm_le B hB) := by
  intro i₁ i₂ hlt
  change (pathShiftUpFun hm_le B hB i₁).val < (pathShiftUpFun hm_le B hB i₂).val
  have hlt_b : (B.orderEmbOfFin hB i₁).val < (B.orderEmbOfFin hB i₂).val :=
    (B.orderEmbOfFin hB).strictMono hlt
  have hi_le : r * i₁.val ≤ r * i₂.val := Nat.mul_le_mul_left r hlt.le
  dsimp [pathShiftUpFun]; omega

private lemma pathShiftUpFun_isNIndepSet {n r k m : ℕ} (hm_le : m + r * (k - 1) ≤ n)
    (B : Finset (Fin m)) (hB : B.card = k) :
    ((SimpleGraph.pathGraph n).graphPower r).IsNIndepSet k
      (Finset.univ.image (pathShiftUpFun hm_le B hB)) := by
  have ha_mono := pathShiftUpFun_strictMono hm_le B hB
  refine ⟨fun u hu v hv hne ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp hu with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨i₂, _, rfl⟩
    have hi_ne : i₁ ≠ i₂ := fun h ↦ hne (congrArg (pathShiftUpFun hm_le B hB) h)
    rw [pathGraph_graphPower_adj_iff]
    rintro ⟨_, hmax⟩
    dsimp only [pathShiftUpFun] at hmax
    rcases lt_or_gt_of_ne hi_ne with hlt | hlt
    · have hlt_b : (B.orderEmbOfFin hB i₁).val < (B.orderEmbOfFin hB i₂).val :=
        (B.orderEmbOfFin hB).strictMono hlt
      have hmul : r * i₁.val + r ≤ r * i₂.val := by
        calc r * i₁.val + r = r * (i₁.val + 1) := by ring
          _ ≤ r * i₂.val := Nat.mul_le_mul_left r hlt
      omega
    · have hlt_b : (B.orderEmbOfFin hB i₂).val < (B.orderEmbOfFin hB i₁).val :=
        (B.orderEmbOfFin hB).strictMono hlt
      have hmul : r * i₂.val + r ≤ r * i₁.val := by
        calc r * i₂.val + r = r * (i₂.val + 1) := by ring
          _ ≤ r * i₁.val := Nat.mul_le_mul_left r hlt
      omega
  · rw [Finset.card_image_of_injective _ ha_mono.injective, Finset.card_univ, Fintype.card_fin]

/-- General closed formula for path-power independent-set generating polynomials: for every
$n, r \in \mathbb{N}$ and $k > 0$,
$i_k(P_n^r, q) = \binom{n + r - rk}{k}_q$. -/
theorem indepGenPoly_pathGraph_graphPower_of_pos {n r k : ℕ} (hk : 0 < k) :
    indepGenPoly ((SimpleGraph.pathGraph n).graphPower r) r k =
      QAnalogue.polyQBinom ℂ (n + r - r * k) k := by
  by_cases hlt : n + r < r * k + k
  · have hm_lt : n + r - r * k < k := by omega
    have hempty : ((SimpleGraph.pathGraph n).graphPower r).indepSetFinset k = ∅ := by
      ext A
      simp only [SimpleGraph.mem_indepSetFinset_iff, Finset.notMem_empty, iff_false]
      intro hA
      have hcard := hA.card_eq
      let i_last : Fin k := ⟨k - 1, Nat.sub_lt hk one_pos⟩
      have hstep := orderEmbOfFin_step_le_of_pathPower hcard hA.isIndepSet i_last
      have hlt_n := (A.orderEmbOfFin hcard i_last).isLt
      have hle : (k - 1) * (r + 1) + 1 ≤ n := by dsimp [i_last] at hstep hlt_n; omega
      have hmul : (k - 1) * (r + 1) + 1 + r = r * k + k := by
        have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
        calc (k - 1) * (r + 1) + 1 + r = r * (k - 1 + 1) + (k - 1 + 1) := by ring
          _ = r * k + k := by rw [← hk1]
      omega
    rw [indepGenPoly_def, hempty, indepGenPolyOfFinset_def, Finset.sum_empty,
      QAnalogue.polyQBinom_def, QAnalogue.qBinom_eq_zero_of_lt _ hm_lt]
  · have hle : r * k + k ≤ n + r := by omega
    set m := n + r - r * k
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    have hrk_eq : r * k = r * (k - 1) + r := by
      calc r * k = r * ((k - 1) + 1) := by rw [← hk1]
        _ = r * (k - 1) + r := by ring
    have hm_eq : m = n - r * (k - 1) := by omega
    have hm_le : m + r * (k - 1) ≤ n := by omega
    rw [← indepGenPoly_bot m k, indepGenPoly_def, indepGenPoly_def, indepGenPolyOfFinset_def,
      indepGenPolyOfFinset_def]
    refine Finset.sum_bij'
      (fun A hA ↦ Finset.univ.image
        (pathShiftDownFun hk hm_eq A (SimpleGraph.mem_indepSetFinset_iff.mp hA)))
      (fun B hB ↦ Finset.univ.image
        (pathShiftUpFun hm_le B (SimpleGraph.mem_indepSetFinset_iff.mp hB).card_eq))
      ?_ ?_ ?_ ?_ ?_
    · intro A hA
      have hA' := SimpleGraph.mem_indepSetFinset_iff.mp hA
      rw [SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff]
      refine ⟨fun u _ v _ _ ↦ by simp, ?_⟩
      rw [Finset.card_image_of_injective _ (pathShiftDownFun_strictMono hk hm_eq A hA').injective,
        Finset.card_univ, Fintype.card_fin]
    · intro B hB
      rw [SimpleGraph.mem_indepSetFinset_iff]
      exact pathShiftUpFun_isNIndepSet hm_le B (SimpleGraph.mem_indepSetFinset_iff.mp hB).card_eq
    · intro A hA
      have hA' := SimpleGraph.mem_indepSetFinset_iff.mp hA
      let b := pathShiftDownFun hk hm_eq A hA'
      have hb_mono := pathShiftDownFun_strictMono hk hm_eq A hA'
      set B : Finset (Fin m) := Finset.univ.image b
      have hcardB : B.card = k := by
        rw [Finset.card_image_of_injective _ hb_mono.injective, Finset.card_univ, Fintype.card_fin]
      have huniq : b = B.orderEmbOfFin hcardB :=
        Finset.orderEmbOfFin_unique hcardB (fun x ↦ Finset.mem_image_of_mem b (Finset.mem_univ x))
          hb_mono
      have hback : ∀ i : Fin k,
          pathShiftUpFun hm_le B hcardB i = A.orderEmbOfFin hA'.card_eq i := by
        intro i; apply Fin.ext
        have hbi : (B.orderEmbOfFin hcardB i).val = (b i).val :=
          congrArg (fun f : Fin k → Fin m ↦ (f i).val) huniq.symm
        have hstep := orderEmbOfFin_step_le_of_pathPower hA'.card_eq hA'.isIndepSet i
        have hri : r * i.val ≤ (A.orderEmbOfFin hA'.card_eq i).val := by nlinarith
        dsimp [pathShiftUpFun, b, pathShiftDownFun] at hbi ⊢; omega
      conv_rhs => rw [← Finset.image_orderEmbOfFin_univ A hA'.card_eq]
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (hback i).symm.trans hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, (hback i).trans hi⟩⟩
    · intro B hB
      have hB' := SimpleGraph.mem_indepSetFinset_iff.mp hB
      let a := pathShiftUpFun hm_le B hB'.card_eq
      have ha_mono := pathShiftUpFun_strictMono hm_le B hB'.card_eq
      set A : Finset (Fin n) := Finset.univ.image a
      have hA_mem := pathShiftUpFun_isNIndepSet hm_le B hB'.card_eq
      have huniq : a = A.orderEmbOfFin hA_mem.card_eq :=
        Finset.orderEmbOfFin_unique hA_mem.card_eq
          (fun x ↦ Finset.mem_image_of_mem a (Finset.mem_univ x)) ha_mono
      have hback : ∀ i : Fin k,
          pathShiftDownFun hk hm_eq A hA_mem i = B.orderEmbOfFin hB'.card_eq i := by
        intro i; apply Fin.ext
        have hai : (A.orderEmbOfFin hA_mem.card_eq i).val = (a i).val :=
          congrArg (fun f : Fin k → Fin n ↦ (f i).val) huniq.symm
        dsimp [pathShiftDownFun, a, pathShiftUpFun] at hai ⊢; omega
      conv_rhs => rw [← Finset.image_orderEmbOfFin_univ B hB'.card_eq]
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, (hback i).symm.trans hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, (hback i).trans hi⟩⟩
    · intro A hA
      have hA' := SimpleGraph.mem_indepSetFinset_iff.mp hA
      let b := pathShiftDownFun hk hm_eq A hA'
      have hb_mono := pathShiftDownFun_strictMono hk hm_eq A hA'
      set B : Finset (Fin m) := Finset.univ.image b
      have hcardB : B.card = k := by
        rw [Finset.card_image_of_injective _ hb_mono.injective, Finset.card_univ, Fintype.card_fin]
      have hsumA :
          ∑ a ∈ A, (a.val : ℤ) = ∑ i : Fin k, ((A.orderEmbOfFin hA'.card_eq i).val : ℤ) := by
        conv_lhs => rw [← Finset.map_orderEmbOfFin_univ A hA'.card_eq]
        rw [Finset.sum_map]; rfl
      have hsumB : ∑ x ∈ B, (x.val : ℤ) = ∑ i : Fin k, ((b i).val : ℤ) := by
        change ∑ x ∈ Finset.univ.image b, (x.val : ℤ) = _
        rw [Finset.sum_image (fun x _ y _ hxy ↦ hb_mono.injective hxy)]
      have hsum_rel :
          ∑ i : Fin k, ((b i).val : ℤ) =
            (∑ i : Fin k, ((A.orderEmbOfFin hA'.card_eq i).val : ℤ)) -
              (r : ℤ) * (Nat.choose k 2 : ℤ) := by
        have hpt : ∀ i : Fin k, ((b i).val : ℤ) =
            ((A.orderEmbOfFin hA'.card_eq i).val : ℤ) - (r : ℤ) * (i.val : ℤ) := by
          intro i
          have hstep := orderEmbOfFin_step_le_of_pathPower hA'.card_eq hA'.isIndepSet i
          have hri : r * i.val ≤ (A.orderEmbOfFin hA'.card_eq i).val := by nlinarith
          dsimp [b, pathShiftDownFun]; exact_mod_cast Int.ofNat_sub hri
        simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hch : ∑ i : Fin k, (i.val : ℤ) = (Nat.choose k 2 : ℤ) := by
          exact_mod_cast sum_fin_val_eq_choose_two k
        rw [hch]
      have hwt : shiftedVertexSum r A = shiftedVertexSum 0 B := by
        rw [shiftedVertexSum_def, hA'.card_eq, hsumA, shiftedVertexSum_def, hcardB, hsumB, hsum_rel]
        push_cast; ring
      rw [hwt]

/-- Closed formula for path-power independent-set generating polynomials when
$0 < k$ and $(r + 1) k \le n$:
$i_k(P_n^r, q) = \binom{n - rk + r}{k}_q$. -/
theorem indepGenPoly_pathGraph_graphPower {n r k : ℕ} (hk : 0 < k) (hkn : (r + 1) * k ≤ n) :
    indepGenPoly ((SimpleGraph.pathGraph n).graphPower r) r k =
      QAnalogue.polyQBinom ℂ (n - r * k + r) k := by
  have hrk : r * k ≤ n := by nlinarith
  rw [indepGenPoly_pathGraph_graphPower_of_pos hk]
  congr 1; omega

/-- Base case at $k = 0$ for cycle-power generating polynomials: $i_0(C_n^r, q) = 1$. -/
theorem indepGenPoly_cycleGraph_graphPower_zero (n r : ℕ) :
    indepGenPoly ((SimpleGraph.cycleGraph n).graphPower r) r 0 = 1 :=
  indepGenPoly_zero _ r

private lemma indepGenPoly_cycleGraph_graphPower_one (n r : ℕ) :
    indepGenPoly ((SimpleGraph.cycleGraph n).graphPower r) r 1 = QAnalogue.polyQInt ℂ n := by
  rw [indepGenPoly_def, indepGenPolyOfFinset_def, QAnalogue.polyQInt_def, QAnalogue.qInt_def]
  have h1 :
      ((SimpleGraph.cycleGraph n).graphPower r).indepSetFinset 1 =
        Finset.univ.image (fun v : Fin n ↦ ({v} : Finset (Fin n))) := by
    ext A
    simp only [SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.card_eq_one]
    exact ⟨fun ⟨_, v, hv⟩ ↦ ⟨v, hv.symm⟩, fun ⟨v, hv⟩ ↦ ⟨fun x hx y hy hxy ↦ by
      rw [← hv] at hx hy; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact absurd (hx.trans hy.symm) hxy, ⟨v, hv.symm⟩⟩⟩
  rw [h1, Finset.sum_image (fun u _ v _ huv ↦ Finset.singleton_injective huv)]
  have hcongr :
      ∑ v : Fin n, (Polynomial.X : Polynomial ℂ) ^ (shiftedVertexSum r {v}).toNat =
        ∑ v : Fin n, (Polynomial.X : Polynomial ℂ) ^ v.val := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hs : shiftedVertexSum r ({v} : Finset (Fin n)) = (v.val : ℤ) := by
      simp [shiftedVertexSum_def]
    rw [hs, Int.toNat_natCast]
  rw [hcongr, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (Polynomial.X : Polynomial ℂ) ^ i) n]

private lemma cycleDist_fin_lt_of_lt {n : ℕ} {j₁ j₂ : ℕ} (hj₁ : j₁ < n) (hj₂ : j₂ < n)
    (h12 : j₁ < j₂) :
    SimpleGraph.cycleDist n ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ ≤ j₂ - j₁ := by
  rw [SimpleGraph.cycleDist_def]
  refine min_le_of_left_le ?_
  have hlt : (⟨j₁, hj₁⟩ : Fin n) < ⟨j₂, hj₂⟩ := h12
  rw [Fin.coe_sub_iff_le.mpr hlt.le]

private lemma cycleGraph_graphPower_adj_of_lt {n r j₁ j₂ : ℕ} (hj₁ : j₁ < n) (hj₂ : j₂ < n)
    (h12 : j₁ < j₂) (hdiff : j₂ - j₁ ≤ r) :
    ((SimpleGraph.cycleGraph n).graphPower r).Adj ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ := by
  rw [SimpleGraph.cycleGraph_graphPower_adj_iff]
  refine ⟨fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, ?_⟩
  exact (cycleDist_fin_lt_of_lt hj₁ hj₂ h12).trans hdiff

private lemma not_cycleGraph_graphPower_adj_of_bounds {n r : ℕ} {a b : Fin n}
    (hgap : r < max (a.val - b.val) (b.val - a.val))
    (ha_hi : a.val + r < n + b.val) (hb_hi : b.val + r < n + a.val) :
    ¬ ((SimpleGraph.cycleGraph n).graphPower r).Adj a b := by
  rw [SimpleGraph.cycleGraph_graphPower_adj_iff]
  rintro ⟨hne, hdist⟩
  rw [SimpleGraph.cycleDist_def, min_le_iff] at hdist
  rcases lt_or_gt_of_ne hne with hab | hba
  · have hsub1 : (b - a).val = b.val - a.val := Fin.coe_sub_iff_le.mpr hab.le
    have hsub2 : (a - b).val = n + a.val - b.val := by
      have h := Fin.coe_sub_iff_lt.mpr hab; omega
    omega
  · have hsub1 : (a - b).val = a.val - b.val := Fin.coe_sub_iff_le.mpr hba.le
    have hsub2 : (b - a).val = n + b.val - a.val := by
      have h := Fin.coe_sub_iff_lt.mpr hba; omega
    omega

private lemma indepSet_cycleGraph_graphPower_mem_bounds {n r : ℕ} (hrn : r ≤ n)
    {j : ℕ} (hj : j < r) {A : Finset (Fin n)}
    (hA : ((SimpleGraph.cycleGraph n).graphPower r).IsIndepSet (A : Set (Fin n)))
    (hjA : (⟨j, hj.trans_le hrn⟩ : Fin n) ∈ A)
    {a : Fin n} (haA : a ∈ A) (hne : a ≠ ⟨j, hj.trans_le hrn⟩) :
    j + r + 1 ≤ a.val ∧ a.val + r + 1 ≤ n + j := by
  let v₀ : Fin n := ⟨j, hj.trans_le hrn⟩
  have hnadj := hA hjA haA hne.symm
  dsimp only at hnadj
  rw [SimpleGraph.cycleGraph_graphPower_adj_iff] at hnadj
  have hgt : r < SimpleGraph.cycleDist n v₀ a := by
    by_contra hle; exact hnadj ⟨hne.symm, Nat.le_of_not_lt hle⟩
  rw [SimpleGraph.cycleDist_def, lt_min_iff] at hgt
  have hval_ne : a.val ≠ j := fun h ↦ hne (Fin.ext h)
  have hj_lt_a : j < a.val := by
    by_contra hle
    have ha_lt : a < v₀ := show a.val < j by omega
    have hsub : (v₀ - a).val = j - a.val := by
      simpa [v₀] using Fin.coe_sub_iff_le.mpr ha_lt.le
    omega
  have ha_gt : v₀ < a := hj_lt_a
  have hsub1 : (a - v₀).val = a.val - j := by
    simpa [v₀] using Fin.coe_sub_iff_le.mpr ha_gt.le
  have hsub2 : (v₀ - a).val = n + j - a.val := by
    have h := Fin.coe_sub_iff_lt.mpr ha_gt
    have hv₀ : v₀.val = j := rfl
    omega
  omega

private def cycleLowDown {n r : ℕ} (hr2n : 2 * r + 2 ≤ n) (j : ℕ) (a : Fin n) :
    Fin (n - 1 - 2 * r) :=
  if h : a.val - (j + r + 1) < n - 1 - 2 * r then ⟨a.val - (j + r + 1), h⟩ else ⟨0, by omega⟩

private lemma cycleLowDown_val {n r : ℕ} (hr2n : 2 * r + 2 ≤ n) (j : ℕ) {a : Fin n}
    (ha : a.val + r + 1 ≤ n + j) :
    (cycleLowDown hr2n j a).val = a.val - (j + r + 1) := by
  have hlt : a.val - (j + r + 1) < n - 1 - 2 * r := by omega
  simp [cycleLowDown, hlt]

private lemma cycleLowPart_eq {n r k : ℕ} (hk : 0 < k) (hr2n : 2 * r + 2 ≤ n)
    {j : ℕ} (hj : j < r) :
    ∑ A ∈ ((SimpleGraph.cycleGraph n).graphPower r).indepSetFinset k with
        (⟨j, by omega⟩ : Fin n) ∈ A,
      Polynomial.X ^ (shiftedVertexSum r A).toNat =
      Polynomial.X ^ (j * k) *
        indepGenPoly ((SimpleGraph.pathGraph (n - 1 - 2 * r)).graphPower r) r (k - 1) := by
  have hrn : r ≤ n := by omega
  let v₀ : Fin n := ⟨j, hj.trans_le hrn⟩
  let fdown : Fin n → Fin (n - 1 - 2 * r) := cycleLowDown hr2n j
  let g : Fin (n - 1 - 2 * r) → Fin n := fun c ↦ ⟨c.val + j + r + 1, by omega⟩
  have hg_inj : Function.Injective g := fun c₁ c₂ h ↦
    Fin.ext (by have hv := congrArg Fin.val h; dsimp [g] at hv; omega)
  have hv0_not : ∀ C : Finset (Fin (n - 1 - 2 * r)), v₀ ∉ C.image g := by
    intro C hmem
    rcases Finset.mem_image.mp hmem with ⟨c, _, hc⟩
    have hv := congrArg Fin.val hc; dsimp [v₀, g] at hv; omega
  have hinj_on_of : ∀ {A : Finset (Fin n)},
      ((SimpleGraph.cycleGraph n).graphPower r).IsIndepSet (A : Set (Fin n)) → v₀ ∈ A →
      Set.InjOn fdown (A.erase v₀) := by
    intro A hA hv₀ a₁ ha₁ a₂ ha₂ heq
    have hb₁ := indepSet_cycleGraph_graphPower_mem_bounds hrn hj hA hv₀
      (Finset.mem_of_mem_erase ha₁) (Finset.mem_erase.mp ha₁).1
    have hb₂ := indepSet_cycleGraph_graphPower_mem_bounds hrn hj hA hv₀
      (Finset.mem_of_mem_erase ha₂) (Finset.mem_erase.mp ha₂).1
    have hval := congrArg Fin.val heq; dsimp [fdown] at hval
    rw [cycleLowDown_val hr2n j hb₁.2, cycleLowDown_val hr2n j hb₂.2] at hval
    exact Fin.ext (by omega)
  have hi : ∀ A ∈ Finset.filter (fun A ↦ v₀ ∈ A)
        (((SimpleGraph.cycleGraph n).graphPower r).indepSetFinset k),
      (A.erase v₀).image fdown ∈
        ((SimpleGraph.pathGraph (n - 1 - 2 * r)).graphPower r).indepSetFinset (k - 1) := by
    intro A hA
    rw [Finset.mem_filter, SimpleGraph.mem_indepSetFinset_iff] at hA
    rw [SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff]
    refine ⟨fun c₁ hc₁ c₂ hc₂ hne ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hc₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨a₂, ha₂, rfl⟩
      have hb₁ := indepSet_cycleGraph_graphPower_mem_bounds hrn hj hA.1.isIndepSet hA.2
        (Finset.mem_of_mem_erase ha₁) (Finset.mem_erase.mp ha₁).1
      have hb₂ := indepSet_cycleGraph_graphPower_mem_bounds hrn hj hA.1.isIndepSet hA.2
        (Finset.mem_of_mem_erase ha₂) (Finset.mem_erase.mp ha₂).1
      have ha_ne : a₁ ≠ a₂ := fun h ↦ hne (congrArg fdown h)
      have hnadj_p : ¬ ((SimpleGraph.pathGraph n).graphPower r).Adj a₁ a₂ := fun hadj ↦
        hA.1.isIndepSet (Finset.mem_of_mem_erase ha₁) (Finset.mem_of_mem_erase ha₂) ha_ne
          (pathGraph_graphPower_le_cycleGraph_graphPower n r hadj)
      rw [pathGraph_graphPower_adj_iff] at hnadj_p ⊢
      rintro ⟨_, hmax⟩; apply hnadj_p; refine ⟨ha_ne, ?_⟩
      dsimp only [fdown] at hmax
      rw [cycleLowDown_val hr2n j hb₁.2, cycleLowDown_val hr2n j hb₂.2] at hmax; omega
    · rw [Finset.card_image_of_injOn (hinj_on_of hA.1.isIndepSet hA.2),
        Finset.card_erase_of_mem hA.2, hA.1.card_eq]
  rw [indepGenPoly_def, indepGenPolyOfFinset_def, Finset.mul_sum]
  refine Finset.sum_bij' (fun A _ ↦ (A.erase v₀).image fdown) (fun C _ ↦ insert v₀ (C.image g))
    hi ?_ ?_ ?_ ?_
  · intro C hC
    rw [SimpleGraph.mem_indepSetFinset_iff] at hC
    rw [Finset.mem_filter, SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff]
    refine ⟨⟨fun u hu v hv hne ↦ ?_, ?_⟩, Finset.mem_insert_self _ _⟩
    · change u ∈ insert v₀ (C.image g) at hu; change v ∈ insert v₀ (C.image g) at hv
      rw [Finset.mem_insert] at hu hv
      have hadj_v0 : ∀ c : Fin (n - 1 - 2 * r),
          ¬ ((SimpleGraph.cycleGraph n).graphPower r).Adj v₀ (g c) := fun c ↦
        not_cycleGraph_graphPower_adj_of_bounds (by dsimp [v₀, g]; omega)
          (by dsimp [v₀, g]; omega) (by have := c.isLt; dsimp [v₀, g]; omega)
      rcases hu with rfl | hu'
      · rcases hv with rfl | hv'
        · exact absurd rfl hne
        · rcases Finset.mem_image.mp hv' with ⟨c, _, rfl⟩; exact hadj_v0 c
      · rcases Finset.mem_image.mp hu' with ⟨c₁, hc₁, rfl⟩
        rcases hv with rfl | hv'
        · exact fun h ↦ hadj_v0 c₁ h.symm
        · rcases Finset.mem_image.mp hv' with ⟨c₂, hc₂, rfl⟩
          have hc_ne : c₁ ≠ c₂ := fun h ↦ hne (congrArg g h)
          have hnadj_p := hC.isIndepSet hc₁ hc₂ hc_ne
          dsimp only at hnadj_p; rw [pathGraph_graphPower_adj_iff] at hnadj_p
          have hgap : r < max (c₁.val - c₂.val) (c₂.val - c₁.val) := by
            by_contra hle; exact hnadj_p ⟨hc_ne, by omega⟩
          have hc1_lt := c₁.isLt; have hc2_lt := c₂.isLt
          exact not_cycleGraph_graphPower_adj_of_bounds
            (by dsimp [g]; omega) (by dsimp [g]; omega) (by dsimp [g]; omega)
    · rw [Finset.card_insert_of_notMem (hv0_not C), Finset.card_image_of_injective _ hg_inj,
        hC.card_eq]
      omega
  · intro A hA
    rw [Finset.mem_filter, SimpleGraph.mem_indepSetFinset_iff] at hA
    ext a; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨c, ⟨a', ⟨ha'ne, ha'A⟩, hca'⟩, rfl⟩)
      · exact hA.2
      · have hb := indepSet_cycleGraph_graphPower_mem_bounds hrn hj hA.1.isIndepSet hA.2
          ha'A ha'ne
        have hval := congrArg Fin.val hca'; dsimp [fdown] at hval
        rw [cycleLowDown_val hr2n j hb.2] at hval
        exact (Fin.ext (by dsimp [g]; omega) : a' = g c) ▸ ha'A
    · intro haA
      by_cases hav0 : a = v₀
      · exact Or.inl hav0
      · refine Or.inr ⟨fdown a, ⟨a, ⟨hav0, haA⟩, rfl⟩, Fin.ext ?_⟩
        have hb := indepSet_cycleGraph_graphPower_mem_bounds hrn hj hA.1.isIndepSet hA.2
          haA hav0
        dsimp [g, fdown]; rw [cycleLowDown_val hr2n j hb.2]; omega
  · intro C _
    ext c; simp only [Finset.erase_insert (hv0_not C), Finset.mem_image]
    constructor
    · rintro ⟨a, ⟨c', hc', rfl⟩, hca⟩
      have hc'_lt := c'.isLt
      have hval := congrArg Fin.val hca; dsimp [fdown] at hval
      rw [cycleLowDown_val hr2n j (by dsimp [g]; omega)] at hval
      dsimp [g] at hval
      exact (Fin.ext (by omega) : c' = c) ▸ hc'
    · intro hc
      have hc_lt := c.isLt
      refine ⟨g c, ⟨c, hc, rfl⟩, Fin.ext ?_⟩
      dsimp [fdown]; rw [cycleLowDown_val hr2n j (by dsimp [g]; omega)]; dsimp [g]; omega
  · intro A hA
    have hC_nonneg : 0 ≤ shiftedVertexSum r ((A.erase v₀).image fdown) :=
      shiftedVertexSum_nonneg_of_pathPower (hi A hA)
    rw [Finset.mem_filter, SimpleGraph.mem_indepSetFinset_iff] at hA
    have hinj := hinj_on_of hA.1.isIndepSet hA.2
    have hC_card : ((A.erase v₀).image fdown).card = k - 1 := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hA.2, hA.1.card_eq]
    have hsum_er :
        ∑ a ∈ A.erase v₀, (a.val : ℤ) =
          ((k - 1 : ℕ) : ℤ) * ((j + r + 1 : ℕ) : ℤ) +
            ∑ c ∈ (A.erase v₀).image fdown, (c.val : ℤ) := by
      have h1 :
          ∑ c ∈ (A.erase v₀).image fdown, (c.val : ℤ) =
            ∑ a ∈ A.erase v₀, ((a.val : ℤ) - ((j + r + 1 : ℕ) : ℤ)) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hb := indepSet_cycleGraph_graphPower_mem_bounds hrn hj hA.1.isIndepSet hA.2
          (Finset.mem_of_mem_erase ha) (Finset.mem_erase.mp ha).1
        dsimp [fdown]; rw [cycleLowDown_val hr2n j hb.2]
        exact_mod_cast Int.ofNat_sub hb.1
      rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem hA.2,
        hA.1.card_eq, nsmul_eq_mul]
      ring
    have hsumA : ∑ a ∈ A, (a.val : ℤ) = (j : ℤ) + ∑ a ∈ A.erase v₀, (a.val : ℤ) := by
      rw [← Finset.sum_erase_add A _ hA.2, add_comm]
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    have hch : Nat.choose k 2 = Nat.choose (k - 1) 2 + (k - 1) := by
      conv_lhs => rw [hk_eq]
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hshift :
        shiftedVertexSum r A =
          ((j * k : ℕ) : ℤ) + shiftedVertexSum r ((A.erase v₀).image fdown) := by
      rw [shiftedVertexSum_def, hA.1.card_eq, hsumA, hsum_er, shiftedVertexSum_def, hC_card, hch]
      have hk_cast : ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) := by exact_mod_cast hk_eq.symm
      push_cast; nlinarith [hk_cast]
    rw [hshift, Int.toNat_add (Int.natCast_nonneg _) hC_nonneg, Int.toNat_natCast, pow_add]

private def cycleHighDown {n r : ℕ} (hrn : r < n) (a : Fin n) : Fin (n - r) :=
  ⟨a.val - r, by have := a.isLt; omega⟩

private lemma cycleHighPart_eq {n r k : ℕ} (hrn : r < n) :
    ∑ A ∈ ((SimpleGraph.cycleGraph n).graphPower r).indepSetFinset k with
        ¬ (∃ j : ℕ, ∃ hj : j < r, (⟨j, hj.trans hrn⟩ : Fin n) ∈ A),
      Polynomial.X ^ (shiftedVertexSum r A).toNat =
      Polynomial.X ^ (r * k) *
        indepGenPoly ((SimpleGraph.pathGraph (n - r)).graphPower r) r k := by
  let fdown := cycleHighDown hrn
  let g : Fin (n - r) → Fin n := fun c ↦ ⟨c.val + r, by omega⟩
  have hg_inj : Function.Injective g := fun c₁ c₂ h ↦
    Fin.ext (by have hv := congrArg Fin.val h; dsimp [g] at hv; omega)
  have hge_of_mem : ∀ {A : Finset (Fin n)},
      (¬ ∃ j : ℕ, ∃ hj : j < r, (⟨j, hj.trans hrn⟩ : Fin n) ∈ A) →
      ∀ a ∈ A, r ≤ a.val := by
    intro A hnot a ha; by_contra hlt
    exact hnot ⟨a.val, Nat.lt_of_not_le hlt, by simpa using ha⟩
  have hinj_on_of : ∀ {A : Finset (Fin n)},
      (∀ a ∈ A, r ≤ a.val) → Set.InjOn fdown A := by
    intro A hge_r a₁ ha₁ a₂ ha₂ heq
    have h1 := hge_r a₁ ha₁; have h2 := hge_r a₂ ha₂
    have hv := congrArg Fin.val heq; dsimp [fdown, cycleHighDown] at hv
    exact Fin.ext (by omega)
  have hi : ∀ A ∈ Finset.filter
        (fun A ↦ ¬ ∃ j : ℕ, ∃ hj : j < r, (⟨j, hj.trans hrn⟩ : Fin n) ∈ A)
        (((SimpleGraph.cycleGraph n).graphPower r).indepSetFinset k),
      A.image fdown ∈ ((SimpleGraph.pathGraph (n - r)).graphPower r).indepSetFinset k := by
    intro A hA
    rw [Finset.mem_filter, SimpleGraph.mem_indepSetFinset_iff] at hA
    rw [SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff]
    have hge_r := hge_of_mem hA.2
    refine ⟨fun c₁ hc₁ c₂ hc₂ hne ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hc₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨a₂, ha₂, rfl⟩
      have h1 := hge_r a₁ ha₁; have h2 := hge_r a₂ ha₂
      have ha_ne : a₁ ≠ a₂ := fun h ↦ hne (congrArg fdown h)
      have hnadj_p : ¬ ((SimpleGraph.pathGraph n).graphPower r).Adj a₁ a₂ := fun hadj ↦
        hA.1.isIndepSet ha₁ ha₂ ha_ne (pathGraph_graphPower_le_cycleGraph_graphPower n r hadj)
      rw [pathGraph_graphPower_adj_iff] at hnadj_p ⊢
      rintro ⟨_, hmax⟩; apply hnadj_p; refine ⟨ha_ne, ?_⟩
      dsimp only [fdown, cycleHighDown] at hmax; omega
    · rw [Finset.card_image_of_injOn (hinj_on_of hge_r), hA.1.card_eq]
  rw [indepGenPoly_def, indepGenPolyOfFinset_def, Finset.mul_sum]
  refine Finset.sum_bij' (fun A _ ↦ A.image fdown) (fun C _ ↦ C.image g) hi ?_ ?_ ?_ ?_
  · intro C hC
    rw [SimpleGraph.mem_indepSetFinset_iff] at hC
    rw [Finset.mem_filter, SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff]
    refine ⟨⟨fun u hu v hv hne ↦ ?_, ?_⟩, ?_⟩
    · change u ∈ C.image g at hu; change v ∈ C.image g at hv
      rcases Finset.mem_image.mp hu with ⟨c₁, hc₁, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨c₂, hc₂, rfl⟩
      have hc_ne : c₁ ≠ c₂ := fun h ↦ hne (congrArg g h)
      have hnadj_p := hC.isIndepSet hc₁ hc₂ hc_ne
      dsimp only at hnadj_p; rw [pathGraph_graphPower_adj_iff] at hnadj_p
      have hgap : r < max (c₁.val - c₂.val) (c₂.val - c₁.val) := by
        by_contra hle; exact hnadj_p ⟨hc_ne, by omega⟩
      have hc1_lt := c₁.isLt; have hc2_lt := c₂.isLt
      exact not_cycleGraph_graphPower_adj_of_bounds
        (by dsimp [g]; omega) (by dsimp [g]; omega) (by dsimp [g]; omega)
    · rw [Finset.card_image_of_injective _ hg_inj, hC.card_eq]
    · rintro ⟨j, hj, hjmem⟩
      rcases Finset.mem_image.mp hjmem with ⟨c, _, hc⟩
      have hv := congrArg Fin.val hc; dsimp [g] at hv; omega
  · intro A hA
    rw [Finset.mem_filter] at hA
    have hge_r := hge_of_mem hA.2
    ext a; simp only [Finset.mem_image]; constructor
    · rintro ⟨c, ⟨a', ha', hca'⟩, rfl⟩
      have h1 := hge_r a' ha'; have hv := congrArg Fin.val hca'
      dsimp [fdown, cycleHighDown] at hv
      exact (Fin.ext (by dsimp [g]; omega) : a' = g c) ▸ ha'
    · intro ha
      have h1 := hge_r a ha
      exact ⟨fdown a, ⟨a, ha, rfl⟩, Fin.ext (by dsimp [g, fdown, cycleHighDown]; omega)⟩
  · intro C _
    ext c; simp only [Finset.mem_image]; constructor
    · rintro ⟨a, ⟨c', hc', rfl⟩, hca⟩
      have hv := congrArg Fin.val hca; dsimp [fdown, cycleHighDown, g] at hv
      exact (Fin.ext (by omega) : c' = c) ▸ hc'
    · intro hc
      exact ⟨g c, ⟨c, hc, rfl⟩, Fin.ext (by dsimp [fdown, cycleHighDown, g]; omega)⟩
  · intro A hA
    have hC_nonneg : 0 ≤ shiftedVertexSum r (A.image fdown) :=
      shiftedVertexSum_nonneg_of_pathPower (hi A hA)
    rw [Finset.mem_filter, SimpleGraph.mem_indepSetFinset_iff] at hA
    have hge_r := hge_of_mem hA.2
    have hinj := hinj_on_of hge_r
    have hC_card : (A.image fdown).card = k := by
      rw [Finset.card_image_of_injOn hinj, hA.1.card_eq]
    have hsum_rel :
        ∑ c ∈ A.image fdown, (c.val : ℤ) = (∑ a ∈ A, (a.val : ℤ)) - ((r * k : ℕ) : ℤ) := by
      have h1 : ∑ c ∈ A.image fdown, (c.val : ℤ) = ∑ a ∈ A, ((a.val : ℤ) - (r : ℤ)) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        dsimp [fdown, cycleHighDown]
        exact_mod_cast Int.ofNat_sub (hge_r a ha)
      rw [h1, Finset.sum_sub_distrib, Finset.sum_const, hA.1.card_eq, nsmul_eq_mul]
      push_cast; ring
    have hshift :
        shiftedVertexSum r A = ((r * k : ℕ) : ℤ) + shiftedVertexSum r (A.image fdown) := by
      rw [shiftedVertexSum_def, hA.1.card_eq, shiftedVertexSum_def, hC_card, hsum_rel]; ring
    rw [hshift, Int.toNat_add (Int.natCast_nonneg _) hC_nonneg, Int.toNat_natCast, pow_add]

/-- Recursive formula for cycle-power independent-set generating polynomials for $0 < k$ and
$(r + 1) k \le n$:
$i_k(C_n^r, q) = \frac{[r k]_q}{[k]_q} i_{k - 1}(P_{n - 1 - 2r}^r, q) +
q^{r k} i_k(P_{n - r}^r, q)$. -/
theorem indepGenPoly_cycleGraph_graphPower_rec {n r k : ℕ} (hk : 0 < k) (hkn : (r + 1) * k ≤ n) :
    indepGenPoly ((SimpleGraph.cycleGraph n).graphPower r) r k =
      (QAnalogue.polyQInt ℂ (r * k) / QAnalogue.polyQInt ℂ k) *
          indepGenPoly ((SimpleGraph.pathGraph (n - 1 - 2 * r)).graphPower r) r (k - 1) +
        Polynomial.X ^ (r * k) *
          indepGenPoly ((SimpleGraph.pathGraph (n - r)).graphPower r) r k := by
  by_cases hr0 : r = 0
  · subst hr0
    simp only [zero_mul, QAnalogue.polyQInt_zero, EuclideanDomain.zero_div, pow_zero, one_mul,
      Nat.sub_zero, zero_add]
    rw [indepGenPoly_congr_graph (SimpleGraph.graphPower_zero _) 0 k,
      indepGenPoly_congr_graph (SimpleGraph.graphPower_zero _) 0 k]
  have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
  by_cases hk1 : k = 1
  · subst hk1
    rw [indepGenPoly_cycleGraph_graphPower_one, indepGenPoly_pathGraph_graphPower_zero,
      mul_one, polyQInt_div_polyQInt_mul r 1 one_pos]
    have hsum_r : ∑ j ∈ Finset.range r, (Polynomial.X : Polynomial ℂ) ^ (j * 1) =
        QAnalogue.polyQInt ℂ r := by
      simp [QAnalogue.polyQInt_def, QAnalogue.qInt_def]
    rw [hsum_r, indepGenPoly_pathGraph_graphPower_of_pos one_pos, mul_one]
    have hnr : n - r + r - r = n - r := by omega
    rw [hnr, QAnalogue.polyQBinom_def, QAnalogue.qBinom_one_right, ← QAnalogue.polyQInt_def]
    have hadd_n : r + (n - r) = n := by omega
    conv_lhs => rw [← hadd_n]
    exact QAnalogue.qInt_add (Polynomial.X : Polynomial ℂ) r (n - r)
  have hk2 : 2 ≤ k := by omega
  have hr2n : 2 * r + 2 ≤ n := by nlinarith
  have hrn : r < n := by omega
  let J := ((SimpleGraph.cycleGraph n).graphPower r).indepSetFinset k
  let hasLow : Finset (Fin n) → Prop :=
    fun A ↦ ∃ j : ℕ, ∃ hj : j < r, (⟨j, hj.trans hrn⟩ : Fin n) ∈ A
  let f : Finset (Fin n) → Polynomial ℂ :=
    fun A ↦ Polynomial.X ^ (shiftedVertexSum r A).toNat
  let 𝒜 : ℕ → Finset (Finset (Fin n)) := fun j ↦
    if hj : j < r then J.filter fun A ↦ (⟨j, hj.trans hrn⟩ : Fin n) ∈ A else ∅
  rw [indepGenPoly_def, indepGenPolyOfFinset_def]
  change ∑ A ∈ J, f A = _
  rw [← Finset.sum_filter_add_sum_filter_not J hasLow f]
  have hlow_eq : J.filter hasLow = (Finset.range r).biUnion 𝒜 := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, hasLow]
    constructor
    · rintro ⟨hAJ, j, hj, hjA⟩
      refine ⟨j, hj, ?_⟩
      dsimp only [𝒜]; split_ifs
      rw [Finset.mem_filter]; exact ⟨hAJ, hjA⟩
    · rintro ⟨j, hj, hmem⟩
      dsimp only [𝒜] at hmem; split_ifs at hmem
      rw [Finset.mem_filter] at hmem
      exact ⟨hmem.1, j, hj, hmem.2⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range r : Set ℕ) 𝒜 := by
    intro j₁ hj₁ j₂ hj₂ hne
    simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    dsimp only [Function.onFun, 𝒜]
    split_ifs
    rw [Finset.disjoint_left]
    intro A hA₁ hA₂
    rw [Finset.mem_filter] at hA₁ hA₂
    have hA_indep := (SimpleGraph.mem_indepSetFinset_iff.mp hA₁.1).isIndepSet
    have hne_v : (⟨j₁, hj₁.trans hrn⟩ : Fin n) ≠ ⟨j₂, hj₂.trans hrn⟩ := fun h ↦
      hne (congrArg Fin.val h)
    apply hA_indep hA₁.2 hA₂.2 hne_v
    rcases lt_or_gt_of_ne hne with h12 | h21
    · exact cycleGraph_graphPower_adj_of_lt (hj₁.trans hrn) (hj₂.trans hrn) h12 (by omega)
    · exact (cycleGraph_graphPower_adj_of_lt (hj₂.trans hrn) (hj₁.trans hrn) h21
        (by omega)).symm
  have hsum_low :
      ∑ A ∈ J with hasLow A, f A =
        (QAnalogue.polyQInt ℂ (r * k) / QAnalogue.polyQInt ℂ k) *
          indepGenPoly ((SimpleGraph.pathGraph (n - 1 - 2 * r)).graphPower r) r (k - 1) := by
    rw [hlow_eq, Finset.sum_biUnion hdisj]
    have hcongr :
        ∑ j ∈ Finset.range r, ∑ A ∈ 𝒜 j, f A =
          ∑ j ∈ Finset.range r, Polynomial.X ^ (j * k) *
            indepGenPoly ((SimpleGraph.pathGraph (n - 1 - 2 * r)).graphPower r) r (k - 1) := by
      refine Finset.sum_congr rfl fun j hjr ↦ ?_
      have hj : j < r := Finset.mem_range.mp hjr
      dsimp only [𝒜]; split_ifs
      exact cycleLowPart_eq hk hr2n hj
    rw [hcongr, ← Finset.sum_mul, polyQInt_div_polyQInt_mul r k hk]
  have hsum_high :
      ∑ A ∈ J with ¬ hasLow A, f A =
        Polynomial.X ^ (r * k) *
          indepGenPoly ((SimpleGraph.pathGraph (n - r)).graphPower r) r k :=
    cycleHighPart_eq hrn
  rw [hsum_low, hsum_high]

/-- Closed formula for cycle-power independent-set generating polynomials for $0 < k$ and
$(r + 1) k \le n$:
$i_k(C_n^r, q) = i_{k,r,n}(q) = \frac{[n]_q}{[n - rk]_q} \binom{n - rk}{k}_q$. -/
theorem indepGenPoly_cycleGraph_graphPower {n r k : ℕ} (hk : 0 < k) (hkn : (r + 1) * k ≤ n) :
    indepGenPoly ((SimpleGraph.cycleGraph n).graphPower r) r k = cyclePowerCSPPoly n r k := by
  rw [indepGenPoly_cycleGraph_graphPower_rec hk hkn, cyclePowerCSPPoly_eq_add hk hkn,
    polyQInt_div_polyQInt_mul r k hk]
  have h1 :
      indepGenPoly ((SimpleGraph.pathGraph (n - 1 - 2 * r)).graphPower r) r (k - 1) =
        QAnalogue.polyQBinom ℂ (n - r * k - 1) (k - 1) := by
    by_cases hk1 : k = 1
    · subst hk1; simp
    · have hk2 : 2 ≤ k := by omega
      have hkm1 : 0 < k - 1 := by omega
      have hr2n : 2 * r + 2 ≤ n := by nlinarith
      have hrk_lt : r * k < n := by nlinarith
      rw [indepGenPoly_pathGraph_graphPower_of_pos hkm1]
      congr 1
      have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
      have hrk_eq : r * k = r * (k - 1) + r := by
        calc r * k = r * ((k - 1) + 1) := by rw [← hk_eq]
          _ = r * (k - 1) + r := by ring
      omega
  have h2 :
      indepGenPoly ((SimpleGraph.pathGraph (n - r)).graphPower r) r k =
        QAnalogue.polyQBinom ℂ (n - r * k) k := by
    have hrn : r ≤ n := by nlinarith
    rw [indepGenPoly_pathGraph_graphPower_of_pos hk]
    congr 1; omega
  rw [h1, h2]

/-- Vanishing of $\mathcal{I}_k(C_n^r)$ when $2 \le k$ and $n < (r + 1) k$. -/
theorem indepSetFinset_cycleGraph_graphPower_eq_empty_of_lt {n r k : ℕ} (hk : 2 ≤ k)
    (h : n < (r + 1) * k) :
    ((SimpleGraph.cycleGraph n).graphPower r).indepSetFinset k = ∅ := by
  ext A
  simp only [SimpleGraph.mem_indepSetFinset_iff, Finset.notMem_empty, iff_false]
  intro hA
  have hcard : A.card = k := hA.card_eq
  let a := A.orderEmbOfFin hcard
  let i0 : Fin k := ⟨0, by omega⟩
  let il : Fin k := ⟨k - 1, by omega⟩
  have hnadj_p : ((SimpleGraph.pathGraph n).graphPower r).IsIndepSet (A : Set (Fin n)) :=
    fun u hu v hv hne hadj ↦
      hA.isIndepSet hu hv hne (pathGraph_graphPower_le_cycleGraph_graphPower n r hadj)
  have hsub := orderEmbOfFin_sub_step_le_of_pathPower hcard hnadj_p
    (d := k - 1) (j := i0) (i := il) (by simp [i0, il])
  have hi0_lt : i0 < il := by change (0 : ℕ) < k - 1; omega
  have ha0_lt_l : a i0 < a il := a.strictMono hi0_lt
  have hne : a il ≠ a i0 := ha0_lt_l.ne'
  have hnadj := hA.isIndepSet (A.orderEmbOfFin_mem hcard il) (A.orderEmbOfFin_mem hcard i0) hne
  dsimp only at hnadj
  rw [SimpleGraph.cycleGraph_graphPower_adj_iff] at hnadj
  have hgt : r < SimpleGraph.cycleDist n (a il) (a i0) := by
    by_contra hle; exact hnadj ⟨hne, Nat.le_of_not_lt hle⟩
  rw [SimpleGraph.cycleDist_def, lt_min_iff] at hgt
  have hwrap : (a i0 - a il).val = n + (a i0).val - (a il).val := by
    have hc := Fin.coe_sub_iff_lt.mpr ha0_lt_l; omega
  have hlt_n := (a il).isLt
  have hle_n : (k - 1) * (r + 1) + (r + 1) ≤ n := by
    dsimp only [a] at hgt hlt_n hwrap; omega
  have hmul : (k - 1) * (r + 1) + (r + 1) = (r + 1) * k := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega : 0 < k)).symm
    calc (k - 1) * (r + 1) + (r + 1) = (r + 1) * ((k - 1) + 1) := by ring
      _ = (r + 1) * k := by rw [← hk_eq]
  omega

/-- Vanishing of $i_k(C_n^r, q)$ when $2 \le k$ and $n < (r + 1) k$. -/
theorem indepGenPoly_cycleGraph_graphPower_eq_zero_of_lt {n r k : ℕ} (hk : 2 ≤ k)
    (h : n < (r + 1) * k) :
    indepGenPoly ((SimpleGraph.cycleGraph n).graphPower r) r k = 0 := by
  rw [indepGenPoly_def, indepSetFinset_cycleGraph_graphPower_eq_empty_of_lt hk h,
    indepGenPolyOfFinset_def, Finset.sum_empty]

/-! ### 5. Counting Corollary for $|\mathcal{I}_k(C_n^r)|$ -/

/-- Denominator-cleared counting identity for $k$-independent sets of $C_n^r$ when $0 < k$ and
$(r + 1) k \le n$:
$|\mathcal{I}_k(C_n^r)| \cdot (n - rk) = n \binom{n - rk}{k}$. -/
theorem card_indepSetFinset_cycleGraph_graphPower_mul {n r k : ℕ} (hk : 0 < k)
    (hkn : (r + 1) * k ≤ n) :
    (((SimpleGraph.cycleGraph n).graphPower r).indepSetFinset k).card * (n - r * k) =
      n * Nat.choose (n - r * k) k := by
  have hrk : r * k < n := by nlinarith
  have hpoly := mul_cyclePowerCSPPoly_eq hrk
  rw [← indepGenPoly_cycleGraph_graphPower hk hkn] at hpoly
  have heval := congrArg (Polynomial.eval (1 : ℂ)) hpoly
  simp only [Polynomial.eval_mul, QAnalogue.eval_polyQInt, QAnalogue.qInt_one_left,
    eval_one_indepGenPoly, QAnalogue.polyQBinom_eval_one] at heval
  have heval_nat :
      (((n - r * k : ℕ) : ℂ) *
          ((((SimpleGraph.cycleGraph n).graphPower r).indepSetFinset k).card : ℂ)) =
        ((n : ℂ) * (Nat.choose (n - r * k) k : ℂ)) := heval
  rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_inj] at heval_nat
  linarith

/-- Closed-form cardinality of $\mathcal{I}_k(C_n^r)$ in $\mathbb{N}$ for $0 < k$ and
$(r + 1) k \le n$:
$|\mathcal{I}_k(C_n^r)| = n \binom{n - rk}{k} / (n - rk)$. -/
theorem card_indepSetFinset_cycleGraph_graphPower {n r k : ℕ} (hk : 0 < k)
    (hkn : (r + 1) * k ≤ n) :
    (((SimpleGraph.cycleGraph n).graphPower r).indepSetFinset k).card =
      n * Nat.choose (n - r * k) k / (n - r * k) := by
  have hrk : r * k < n := by nlinarith
  have hpos : 0 < n - r * k := by omega
  exact Nat.eq_div_of_mul_eq_left hpos.ne' (card_indepSetFinset_cycleGraph_graphPower_mul hk hkn)

/-- `Nat.card` form of the closed formula for $|\mathcal{I}_k(C_n^r)|$ when $0 < k$ and
$(r + 1) k \le n$. -/
theorem natCard_indepSetSet_cycleGraph_graphPower {n r k : ℕ} (hk : 0 < k)
    (hkn : (r + 1) * k ≤ n) :
    Nat.card ↥(((SimpleGraph.cycleGraph n).graphPower r).indepSetSet k) =
      n * Nat.choose (n - r * k) k / (n - r * k) := by
  rw [natCard_indepSetSet_eq_card_indepSetFinset]
  exact card_indepSetFinset_cycleGraph_graphPower hk hkn

/-- Rational closed formula for $|\mathcal{I}_k(C_n^r)|$ when $0 < k$ and $(r + 1) k \le n$:
$|\mathcal{I}_k(C_n^r)| = \frac{n}{n - rk} \binom{n - rk}{k}$ in $\mathbb{Q}$. -/
theorem card_indepSetFinset_cycleGraph_graphPower_rat {n r k : ℕ} (hk : 0 < k)
    (hkn : (r + 1) * k ≤ n) :
    ((((SimpleGraph.cycleGraph n).graphPower r).indepSetFinset k).card : ℚ) =
      (n : ℚ) / (n - r * k : ℚ) * (Nat.choose (n - r * k) k : ℚ) := by
  have hrk : r * k < n := by nlinarith
  have hpos : 0 < n - r * k := by omega
  have hden_eq : ((n - r * k : ℕ) : ℚ) = (n : ℚ) - (r : ℚ) * (k : ℚ) := by
    rw [Nat.cast_sub hrk.le, Nat.cast_mul]
  have hden_ne : (n : ℚ) - (r : ℚ) * (k : ℚ) ≠ 0 := by
    rw [← hden_eq]
    exact Nat.cast_ne_zero.mpr hpos.ne'
  have hmul :
      ((((SimpleGraph.cycleGraph n).graphPower r).indepSetFinset k).card : ℚ) *
          ((n : ℚ) - (r : ℚ) * (k : ℚ)) =
        (n : ℚ) * (Nat.choose (n - r * k) k : ℚ) := by
    rw [← hden_eq]
    exact_mod_cast card_indepSetFinset_cycleGraph_graphPower_mul hk hkn
  rw [div_mul_eq_mul_div, eq_div_iff hden_ne]
  exact hmul

end Papers.arxiv_2605_03083
