module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Cames van Batenburg and Samuel Korsky,
   "Asymptotically attaining the Moore bound", arXiv:2608.03965 (v1),
   https://arxiv.org/abs/2608.03965. Original paper copyright (c) 2026 Wouter Cames van Batenburg
   and Samuel Korsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2608_03965.ExtremalBounds
public import Papers.arxiv_2608_03965.FlagCounting
public import Papers.arxiv_2608_03965.HalvedFlagMetric

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Asymptotically Attaining the Moore Bound

This module combines the halved-flag graph construction over prime-power finite fields with
Moore-bound polynomial estimates and Prime Number Theorem parameter selection to formalize the main
results of Wouter Cames van Batenburg and Samuel Korsky, *Asymptotically attaining the Moore bound*
(`arXiv:2608.03965v1`), under standard Lean axioms:

1. **Finite-division-ring bounds**: over a finite division ring $F$ ($q = |F|$) and a
   $(2k + 1)$-dimensional left $F$-vector space $V$, `SimpleGraph.halvedFlagGraph` has order
   $N_q = [2k + 1]_q! / (q + 1)^k$ and maximum degree at most $K_q = (q + 1)^k ((q + 1)^k - 1)$.
2. **Prime-power halved flag graphs $H_{k, q}$**: for every prime power $q$ and $k \ge 1$,
   `SimpleGraph.primePowHalvedFlagGraph k q hq` on
   $\mathcal{P}_{\mathrm{even}}(\mathbb{F}_q^{2k + 1})$ is regular of degree $\Delta_q \le K_q$,
   has order $N_q$ and exact diameter $k$, satisfies $\Delta_q \sim K_q$ and $N_q \sim \Delta_q^k$
   as $q \to \infty$ through prime powers, and satisfies
   $|V(H_{k, q})|^{1/k} / \Delta(H_{k, q}) \ge N_q^{1/k} / K_q = 1 - (2k - 1)/q + O_k(q^{-2})$ for
   $k \ge 2$.
3. **Asymptotic vertex limit**: bounding `SimpleGraph.ediam` by $k$ is equivalent on nonempty
   finite graphs to connectedness plus `SimpleGraph.diam ≤ k`, and $n_k(d) / d^k \to 1$ as
   $d \to \infty$ for every fixed $k \ge 1$ (`SimpleGraph.tendsto_maxOrderDegDiam_div_pow`),
   resolving Bollobás's conjecture.
4. **Bipartite closed double covers and edge limit**: applying
   `SimpleGraph.closedBipartiteDoubleCover` to $H_{k, q}$ gives bipartite $(\Delta_q + 1)$-regular
   graphs of line-graph diameter at most $k + 1$ and $N_q (\Delta_q + 1)$ edges, proving
   $\liminf_{d \to \infty} h_\ell(d) / d^\ell \ge 1$ (and matching lower bounds for
   `SimpleGraph.maxEdgesDegLineDiam` and `SimpleGraph.maxBipartiteEdgesDegLineDiam`) for every
   fixed $\ell \ge 2$, together with concrete witnesses at $(k, q) = (1, 2)$ and $(2, 2)$.

## Main declarations

- `Module.OddSubflag.instFintype`, `Module.EvenSubflag.instFintype`, `Module.PrimePowEvenSubflag`,
  `Module.EvenSubflag.nonempty_of_finrank_eq`,
  `SimpleGraph.card_evenSubflag_eq_halvedFlagOrderFormula`,
  `SimpleGraph.degree_halvedFlagGraph_le_halvedFlagDegBound`,
  `SimpleGraph.maxDegree_halvedFlagGraph_le_halvedFlagDegBound`.
- `SimpleGraph.primePowHalvedFlagGraph`, `SimpleGraph.isRegularOfDegree_primePowHalvedFlagGraph`,
  `SimpleGraph.degree_primePowHalvedFlagGraph_eq_maxDegree`, `SimpleGraph.card_primePowEvenSubflag`,
  `SimpleGraph.maxDegree_primePowHalvedFlagGraph_le`,
  `SimpleGraph.maxDegree_primePowHalvedFlagGraph_le_pow_mul`,
  `SimpleGraph.maxDegree_primePowHalvedFlagGraph_pos`,
  `SimpleGraph.connected_primePowHalvedFlagGraph`, `SimpleGraph.ediam_primePowHalvedFlagGraph`,
  `SimpleGraph.diam_primePowHalvedFlagGraph`,
  `SimpleGraph.tendsto_maxDegree_primePowHalvedFlagGraph_atTop`,
  `SimpleGraph.tendsto_maxDegree_primePowHalvedFlagGraph_div_degBound`,
  `SimpleGraph.tendsto_card_primePowHalvedFlagGraph_div_maxDegree_pow`,
  `SimpleGraph.tendsto_halvedFlagOrderFormula_div_maxDegree_pow`,
  `SimpleGraph.halvedFlagOrderFormula_rpow_div_degBound_le_primePowHalvedFlagGraph`,
  `SimpleGraph.isBigO_primePow_halvedFlagOrderFormula_rpow_div_degBound`.
- `SimpleGraph.ediam_le_natCast_iff_connected_and_diam_le`,
  `SimpleGraph.maxOrderDegDiam_eq_sSup_connected_diam`, `SimpleGraph.tendsto_mooreBoundOdd_div_pow`,
  `SimpleGraph.halvedFlagOrderFormula_degreePrimeParam_le_maxOrderDegDiam`,
  `SimpleGraph.tendsto_maxOrderDegDiam_div_pow`,
  `SimpleGraph.tendsto_maxOrderDegDiam_div_mooreBoundOdd`,
  `SimpleGraph.eventually_one_sub_mul_pow_le_maxOrderDegDiam`.
- `SimpleGraph.bipartiteHalvedFlagGraph`, `SimpleGraph.isBipartite_bipartiteHalvedFlagGraph`,
  `SimpleGraph.isRegularOfDegree_bipartiteHalvedFlagGraph`,
  `SimpleGraph.maxDegree_bipartiteHalvedFlagGraph`, `SimpleGraph.maxBipartiteEdgesDegLineDiam`,
  `SimpleGraph.ediam_lineGraph_bipartiteHalvedFlagGraph_le`,
  `SimpleGraph.diam_lineGraph_bipartiteHalvedFlagGraph_le`,
  `SimpleGraph.card_edgeFinset_bipartiteHalvedFlagGraph`,
  `SimpleGraph.tendsto_card_edgeFinset_bipartiteHalvedFlagGraph_degreePrimeParam_div_pow`,
  `SimpleGraph.one_le_liminf_maxBipartiteEdgesDegLineDiam_div_pow`,
  `SimpleGraph.one_le_liminf_maxEdgesDegLineDiam_div_pow`,
  `SimpleGraph.one_le_liminf_lineDiamEdgeBound_div_pow`,
  `SimpleGraph.eventually_one_sub_mul_pow_le_maxEdgesDegLineDiam`,
  `SimpleGraph.eventually_one_sub_mul_pow_le_lineDiamEdgeBound`,
  `SimpleGraph.primePowHalvedFlagGraph_one_two_spec`,
  `SimpleGraph.primePowHalvedFlagGraph_two_two_spec`,
  `SimpleGraph.bipartiteHalvedFlagGraph_two_two_spec`.

## Source correspondence

`degree_diameter_CamesvanBatenburg_Korsky_version4august2026.tex`
(`arXiv:2608.03965v1`):
- Section 1, `\eqref{eq:nkd}` & `\eqref{eq:moore}` (`lines 128–135`):
  `SimpleGraph.ediam_le_natCast_iff_connected_and_diam_le`,
  `SimpleGraph.maxOrderDegDiam_eq_sSup_connected_diam`, `SimpleGraph.tendsto_mooreBoundOdd_div_pow`.
- Section 1, Theorem 1.1 (`\label{thm:vertex}`, `lines 147–152`, `335–345`):
  `SimpleGraph.halvedFlagOrderFormula_degreePrimeParam_le_maxOrderDegDiam`,
  `SimpleGraph.tendsto_maxOrderDegDiam_div_pow`,
  `SimpleGraph.tendsto_maxOrderDegDiam_div_mooreBoundOdd`,
  `SimpleGraph.eventually_one_sub_mul_pow_le_maxOrderDegDiam`.
- Section 1, Corollary 1.2 (`\label{cor:edge}`, `lines 168–176`, `379–403`):
  `SimpleGraph.bipartiteHalvedFlagGraph`, `SimpleGraph.maxBipartiteEdgesDegLineDiam`,
  `SimpleGraph.tendsto_card_edgeFinset_bipartiteHalvedFlagGraph_degreePrimeParam_div_pow`,
  `SimpleGraph.one_le_liminf_maxBipartiteEdgesDegLineDiam_div_pow`,
  `SimpleGraph.one_le_liminf_maxEdgesDegLineDiam_div_pow`,
  `SimpleGraph.one_le_liminf_lineDiamEdgeBound_div_pow`,
  `SimpleGraph.eventually_one_sub_mul_pow_le_lineDiamEdgeBound`.
- Section 3, Proposition 3.1 (`\label{prop:H}`, `lines 248–333`) & Remark 3.2 (`lines 347–352`):
  `Module.PrimePowEvenSubflag`, `SimpleGraph.primePowHalvedFlagGraph`,
  `SimpleGraph.isRegularOfDegree_primePowHalvedFlagGraph`, `SimpleGraph.card_primePowEvenSubflag`,
  `SimpleGraph.maxDegree_primePowHalvedFlagGraph_le_pow_mul`,
  `SimpleGraph.ediam_primePowHalvedFlagGraph`, `SimpleGraph.diam_primePowHalvedFlagGraph`,
  `SimpleGraph.tendsto_maxDegree_primePowHalvedFlagGraph_div_degBound`,
  `SimpleGraph.tendsto_card_primePowHalvedFlagGraph_div_maxDegree_pow`,
  `SimpleGraph.halvedFlagOrderFormula_rpow_div_degBound_le_primePowHalvedFlagGraph`,
  `SimpleGraph.isBigO_primePow_halvedFlagOrderFormula_rpow_div_degBound`.
-/

@[expose] public section

open Filter
open scoped Asymptotics Finset Topology

namespace Papers.arxiv_2608_03965

/-! ### 1. Finite Instances and Finite-Division-Ring Halved-Flag Bounds -/

namespace Module

open _root_.Module

/-- Over a finite division ring `F`, odd-rank partial subflags of length `t` form a `Fintype`. -/
noncomputable instance OddSubflag.instFintype {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] (t : ℕ) : Fintype (OddSubflag F t V) := Fintype.ofFinite _

/-- Over a finite division ring `F`, even-rank partial subflags of length `t` form a `Fintype`. -/
noncomputable instance EvenSubflag.instFintype {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] (t : ℕ) : Fintype (EvenSubflag F t V) := Fintype.ofFinite _

/-- Classical decidable equality on `Module.EvenSubflag`. -/
noncomputable instance EvenSubflag.instDecidableEq {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] (t : ℕ) : DecidableEq (EvenSubflag F t V) := Classical.decEq _

/-- In a `(2 * k + 1)`-dimensional vector space `V` over `F`, `Module.EvenSubflag F (2 * k + 1) V`
is nonempty. -/
theorem EvenSubflag.nonempty_of_finrank_eq {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {k : ℕ} (hV : Module.finrank F V = 2 * k + 1) :
    Nonempty (EvenSubflag F (2 * k + 1) V) :=
  let F₀ := CompleteFlag.ofBasis (Module.finBasisOfFinrankEq F V hV)
  ⟨⟨CompleteFlag.evenSubflag F₀, mem_evenSubflagSet_iff.mpr ⟨F₀, rfl⟩⟩⟩

/-- Even-rank partial subflags $\mathcal{P}_{\mathrm{even}}(\mathbb{F}_q^{2k + 1})$ in
`Fin (2 * k + 1) → GaloisField.PrimePowField q hq`. -/
abbrev PrimePowEvenSubflag (k q : ℕ) (hq : IsPrimePow q) : Type :=
  EvenSubflag (GaloisField.PrimePowField q hq) (2 * k + 1)
    (Fin (2 * k + 1) → GaloisField.PrimePowField q hq)

end Module

namespace SimpleGraph

open _root_.SimpleGraph

section FiniteDivisionRingBounds

/-- Classical decidable adjacency instance on `SimpleGraph.halvedFlagGraph`. -/
noncomputable instance instDecidableRelHalvedFlagGraphAdj {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] (k : ℕ) : DecidableRel (halvedFlagGraph F k V).Adj :=
  Classical.decRel _

/-- In a `(2 * k + 1)`-dimensional vector space `V` over a finite division ring `F`,
`Fintype.card (Module.EvenSubflag F (2 * k + 1) V) =
QAnalogue.halvedFlagOrderFormula k (Fintype.card F)`. -/
theorem card_evenSubflag_eq_halvedFlagOrderFormula {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] {k : ℕ} (hV : Module.finrank F V = 2 * k + 1) :
    Fintype.card (Module.EvenSubflag F (2 * k + 1) V) =
      QAnalogue.halvedFlagOrderFormula k (Fintype.card F) :=
  Fintype.card_eq_nat_card.trans (Module.EvenSubflag.natCard_eq_halvedFlagOrderFormula hV)

/-- Over a finite division ring `F`, every vertex `P` of `halvedFlagGraph F k V` has degree at most
`QAnalogue.halvedFlagDegBound k (Fintype.card F)`. -/
theorem degree_halvedFlagGraph_le_halvedFlagDegBound {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] {k : ℕ} (P : Module.EvenSubflag F (2 * k + 1) V) :
    (halvedFlagGraph F k V).degree P ≤ QAnalogue.halvedFlagDegBound k (Fintype.card F) := by
  rw [← (halvedFlagGraph F k V).card_neighborSet_eq_degree P, ← Nat.card_eq_fintype_card,
    QAnalogue.halvedFlagDegBound_def]
  exact natCard_neighborSet_halvedFlagGraph_le (Module.EvenSubflag.natCard_compatible_oddSubflag P)
    (fun Q _ ↦ Module.OddSubflag.natCard_compatible_evenSubflag Q)

/-- Over a finite division ring `F`, `(halvedFlagGraph F k V).maxDegree` is at most
`QAnalogue.halvedFlagDegBound k (Fintype.card F)`. -/
theorem maxDegree_halvedFlagGraph_le_halvedFlagDegBound {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] (k : ℕ) :
    (halvedFlagGraph F k V).maxDegree ≤ QAnalogue.halvedFlagDegBound k (Fintype.card F) :=
  maxDegree_le_of_forall_degree_le _ _ fun P ↦ degree_halvedFlagGraph_le_halvedFlagDegBound P

end FiniteDivisionRingBounds

/-! ### 2. Prime-Power Halved Flag Graph $H_{k, q}$, Diameter, and $q \to \infty$ Asymptotics -/

section PrimePowHalvedFlagGraph

/-- The concrete halved flag graph $H_{k, q}$ on `Module.PrimePowEvenSubflag k q hq`. -/
noncomputable def primePowHalvedFlagGraph (k q : ℕ) (hq : IsPrimePow q) :
    SimpleGraph (Module.PrimePowEvenSubflag k q hq) :=
  halvedFlagGraph (GaloisField.PrimePowField q hq) k
    (Fin (2 * k + 1) → GaloisField.PrimePowField q hq)

/-- Definitional unfolding of `SimpleGraph.primePowHalvedFlagGraph`. -/
theorem primePowHalvedFlagGraph_def (k q : ℕ) (hq : IsPrimePow q) :
    primePowHalvedFlagGraph k q hq = halvedFlagGraph (GaloisField.PrimePowField q hq) k
      (Fin (2 * k + 1) → GaloisField.PrimePowField q hq) := rfl

@[simp, grind =]
theorem primePowHalvedFlagGraph_adj {k q : ℕ} {hq : IsPrimePow q}
    (P P' : Module.PrimePowEvenSubflag k q hq) :
    (primePowHalvedFlagGraph k q hq).Adj P P' ↔
      P ≠ P' ∧ ∃ Q : Module.OddSubflag (GaloisField.PrimePowField q hq) (2 * k + 1)
        (Fin (2 * k + 1) → GaloisField.PrimePowField q hq),
        Module.SubflagCompatible Q P ∧ Module.SubflagCompatible Q P' := Iff.rfl

/-- Classical decidable adjacency instance on `SimpleGraph.primePowHalvedFlagGraph`. -/
noncomputable instance instDecidableRelPrimePowHalvedFlagGraphAdj (k q : ℕ) (hq : IsPrimePow q) :
    DecidableRel (primePowHalvedFlagGraph k q hq).Adj := Classical.decRel _

/-- The vertex type of `primePowHalvedFlagGraph k q hq` is nonempty. -/
instance instNonemptyPrimePowEvenSubflag (k q : ℕ) (hq : IsPrimePow q) :
    Nonempty (Module.PrimePowEvenSubflag k q hq) :=
  Module.EvenSubflag.nonempty_of_finrank_eq (Module.finrank_fin_fun _)

/-- `primePowHalvedFlagGraph k q hq` is regular of degree its `maxDegree`. -/
theorem isRegularOfDegree_primePowHalvedFlagGraph (k q : ℕ) (hq : IsPrimePow q) :
    (primePowHalvedFlagGraph k q hq).IsRegularOfDegree
      (primePowHalvedFlagGraph k q hq).maxDegree := by
  convert isRegularOfDegree_halvedFlagGraph (K := GaloisField.PrimePowField q hq) (k := k)
    (V := Fin (2 * k + 1) → GaloisField.PrimePowField q hq) <;>
    exact primePowHalvedFlagGraph_def k q hq

/-- Every vertex of `primePowHalvedFlagGraph k q hq` has degree equal to its `maxDegree`. -/
theorem degree_primePowHalvedFlagGraph_eq_maxDegree {k q : ℕ} {hq : IsPrimePow q}
    (P : Module.PrimePowEvenSubflag k q hq) :
    (primePowHalvedFlagGraph k q hq).degree P = (primePowHalvedFlagGraph k q hq).maxDegree :=
  isRegularOfDegree_primePowHalvedFlagGraph k q hq P

/-- The vertex count of $H_{k, q}$ equals `QAnalogue.halvedFlagOrderFormula k q`. -/
theorem card_primePowEvenSubflag_eq_halvedFlagOrderFormula (k q : ℕ) (hq : IsPrimePow q) :
    Fintype.card (Module.PrimePowEvenSubflag k q hq) = QAnalogue.halvedFlagOrderFormula k q := by
  rw [card_evenSubflag_eq_halvedFlagOrderFormula (Module.finrank_fin_fun _),
    GaloisField.card_primePowField]

/-- Exact vertex count $|V(H_{k, q})| = [2k + 1]_q! / (q + 1)^k$ of $H_{k, q}$. -/
theorem card_primePowEvenSubflag (k q : ℕ) (hq : IsPrimePow q) :
    Fintype.card (Module.PrimePowEvenSubflag k q hq) =
      QAnalogue.qFactorial q (2 * k + 1) / (q + 1) ^ k :=
  (card_primePowEvenSubflag_eq_halvedFlagOrderFormula k q hq).trans
    (QAnalogue.halvedFlagOrderFormula_def k q)

/-- Degree upper bound $\Delta(H_{k, q}) \le K_q$ in terms of `QAnalogue.halvedFlagDegBound`. -/
theorem maxDegree_primePowHalvedFlagGraph_le (k q : ℕ) (hq : IsPrimePow q) :
    (primePowHalvedFlagGraph k q hq).maxDegree ≤ QAnalogue.halvedFlagDegBound k q := by
  refine (le_of_eq (by congr 1)).trans ((maxDegree_halvedFlagGraph_le_halvedFlagDegBound
    (F := GaloisField.PrimePowField q hq)
    (V := Fin (2 * k + 1) → GaloisField.PrimePowField q hq) k).trans_eq ?_)
  rw [GaloisField.card_primePowField]

/-- Explicit degree upper bound $\Delta(H_{k, q}) \le (q + 1)^k ((q + 1)^k - 1)$. -/
theorem maxDegree_primePowHalvedFlagGraph_le_pow_mul (k q : ℕ) (hq : IsPrimePow q) :
    (primePowHalvedFlagGraph k q hq).maxDegree ≤ (q + 1) ^ k * ((q + 1) ^ k - 1) :=
  (maxDegree_primePowHalvedFlagGraph_le k q hq).trans_eq (QAnalogue.halvedFlagDegBound_def k q)

/-- For every `k : ℕ` and prime power `q`, `primePowHalvedFlagGraph k q hq` is connected. -/
theorem connected_primePowHalvedFlagGraph (k q : ℕ) (hq : IsPrimePow q) :
    (primePowHalvedFlagGraph k q hq).Connected :=
  primePowHalvedFlagGraph_def k q hq ▸ connected_halvedFlagGraph (Module.finrank_fin_fun _)

/-- For `k ≥ 1` and every prime power `q`, `(primePowHalvedFlagGraph k q hq).ediam = k`. -/
theorem ediam_primePowHalvedFlagGraph {k q : ℕ} (hk : 1 ≤ k) (hq : IsPrimePow q) :
    (primePowHalvedFlagGraph k q hq).ediam = k :=
  primePowHalvedFlagGraph_def k q hq ▸ ediam_halvedFlagGraph hk (Module.finrank_fin_fun _)

/-- For `k ≥ 1` and every prime power `q`, `(primePowHalvedFlagGraph k q hq).diam = k`. -/
theorem diam_primePowHalvedFlagGraph {k q : ℕ} (hk : 1 ≤ k) (hq : IsPrimePow q) :
    (primePowHalvedFlagGraph k q hq).diam = k :=
  primePowHalvedFlagGraph_def k q hq ▸ diam_halvedFlagGraph hk (Module.finrank_fin_fun _)

private lemma two_le_orderFormula_of_pos {k q : ℕ} (hk : 1 ≤ k) (hq : 2 ≤ q) :
    2 ≤ QAnalogue.halvedFlagOrderFormula k q := by
  have hfac : 3 * (q + 1) ^ k ≤ QAnalogue.qFactorial q (2 * k + 1) := by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · change 3 * (q + 1) ^ 1 ≤ QAnalogue.qFactorial q 3
        rw [pow_one, QAnalogue.qFactorial_succ, QAnalogue.qFactorial_succ,
          QAnalogue.qFactorial_succ, QAnalogue.qFactorial_zero, one_mul, QAnalogue.qInt_one_right,
          one_mul, QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one, QAnalogue.qInt_succ,
          QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]; nlinarith
      · have hstep : QAnalogue.qFactorial q (2 * (k + 1) + 1) =
            QAnalogue.qFactorial q (2 * k + 1) * QAnalogue.qInt q (2 * k + 2) *
              QAnalogue.qInt q (2 * k + 3) := by
          change QAnalogue.qFactorial q (2 * k + 3) = _
          rw [QAnalogue.qFactorial_succ q (2 * k + 2), QAnalogue.qFactorial_succ q (2 * k + 1)]
        have hq_even : q + 1 ≤ QAnalogue.qInt q (2 * k + 2) := by
          rw [show 2 * k + 2 = (2 * k) + 2 from rfl, QAnalogue.qInt_succ, QAnalogue.qInt_succ]
          have h1 : 1 ≤ q ^ (2 * k) := Nat.one_le_pow _ _ (by omega)
          have h2 : q ≤ q ^ (2 * k + 1) :=
            (pow_one q).symm.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
          omega
        have hq_odd : 1 ≤ QAnalogue.qInt q (2 * k + 3) := by rw [QAnalogue.qInt_succ']; omega
        rw [hstep, pow_succ, ← mul_assoc]
        exact (Nat.mul_le_mul (ih (Nat.pos_of_ne_zero hk0)) hq_even).trans
          (Nat.le_mul_of_pos_right _ hq_odd)
  have hmul := QAnalogue.halvedFlagOrderFormula_mul_pow k q
  have hpos : 0 < (q + 1) ^ k := Nat.pow_pos (by omega)
  by_contra! hlt
  have hprod :=
    Nat.mul_le_mul_right ((q + 1) ^ k) (by omega : QAnalogue.halvedFlagOrderFormula k q ≤ 1)
  rw [hmul, one_mul] at hprod; omega

private lemma orderFormula_le_maxDegree_add_one_pow {k q : ℕ} (hk : 1 ≤ k) (hq : IsPrimePow q) :
    QAnalogue.halvedFlagOrderFormula k q ≤
      ((primePowHalvedFlagGraph k q hq).maxDegree + 1) ^ k := by
  rw [← card_primePowEvenSubflag_eq_halvedFlagOrderFormula k q hq]
  exact (card_le_mooreBoundOdd_of_ediam_le (primePowHalvedFlagGraph k q hq) le_rfl
    (ediam_primePowHalvedFlagGraph hk hq).le).trans (mooreBoundOdd_le_add_one_pow _ _)

/-- For `k ≥ 1` and every prime power `q`, `0 < (primePowHalvedFlagGraph k q hq).maxDegree`. -/
theorem maxDegree_primePowHalvedFlagGraph_pos {k q : ℕ} (hk : 1 ≤ k) (hq : IsPrimePow q) :
    0 < (primePowHalvedFlagGraph k q hq).maxDegree := by
  have hmoore := orderFormula_le_maxDegree_add_one_pow hk hq
  have hN2 := two_le_orderFormula_of_pos hk hq.two_le
  by_contra! hle0; rw [Nat.le_zero.mp hle0, zero_add, one_pow] at hmoore; omega

/-- The subtype `{q : ℕ // IsPrimePow q}` of prime powers is nonempty, witnessed by `2`. -/
instance instNonemptyPrimePowSubtype : Nonempty {q : ℕ // IsPrimePow q} :=
  ⟨⟨2, Nat.prime_two.isPrimePow⟩⟩

/-- The subtype `{q : ℕ // IsPrimePow q}` of prime powers has no maximum element. -/
instance instNoMaxOrderPrimePowSubtype : NoMaxOrder {q : ℕ // IsPrimePow q} where
  exists_gt q :=
    let ⟨p, hp_le, hp_prime⟩ := Nat.exists_infinite_primes (q.1 + 1)
    ⟨⟨p, hp_prime.isPrimePow⟩, Nat.lt_of_succ_le hp_le⟩

/-- Coercion from `{q : ℕ // IsPrimePow q}` to `ℕ` tends to `atTop` along `atTop`. -/
theorem tendsto_coe_primePow_atTop :
    Tendsto (Subtype.val : {q : ℕ // IsPrimePow q} → ℕ) atTop atTop :=
  tendsto_atTop.mpr fun n ↦
    let ⟨p, hp_le, hp_prime⟩ := Nat.exists_infinite_primes n
    (eventually_ge_atTop (⟨p, hp_prime.isPrimePow⟩ : {q : ℕ // IsPrimePow q})).mono
      fun _ hq ↦ hp_le.trans hq

/-- For fixed `k ≥ 1`, `(primePowHalvedFlagGraph k q.1 q.2).maxDegree` tends to `∞` as `q` tends
to `∞` through prime powers. -/
theorem tendsto_maxDegree_primePowHalvedFlagGraph_atTop {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun q : {q : ℕ // IsPrimePow q} ↦ (primePowHalvedFlagGraph k q.1 q.2).maxDegree)
      atTop atTop := by
  rw [tendsto_atTop]; intro M
  have hN_atTop : Tendsto (fun q : {q : ℕ // IsPrimePow q} ↦
      QAnalogue.halvedFlagOrderFormula k q.1) atTop atTop := tendsto_atTop.mpr fun B ↦ by
    have hev := (QAnalogue.tendsto_halvedFlagOrderFormula_div_pow k).eventually
      (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [tendsto_coe_primePow_atTop.eventually (eventually_ge_atTop (2 * B + 1)),
      tendsto_coe_primePow_atTop.eventually hev] with q hq_ge hq_half
    have hpow_ge : 2 * B + 1 ≤ q.1 ^ (2 * k ^ 2) :=
      (pow_one q.1 ▸ hq_ge).trans (Nat.pow_le_pow_right (by omega) (by nlinarith))
    have hmul := (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (by omega)) _)).mp hq_half
    have hp_cast : (2 * (B : ℝ) + 1) ≤ (q.1 : ℝ) ^ (2 * k ^ 2) := by exact_mod_cast hpow_ge
    exact_mod_cast (by linarith : (B : ℝ) ≤ (QAnalogue.halvedFlagOrderFormula k q.1 : ℝ))
  filter_upwards [hN_atTop.eventually_ge_atTop ((M + 1) ^ k + 1)] with q hq
  have hmoore := orderFormula_le_maxDegree_add_one_pow hk q.2
  by_contra! hlt
  have hpow := Nat.pow_le_pow_left (by omega : (primePowHalvedFlagGraph k q.1 q.2).maxDegree + 1
    ≤ M + 1) k
  omega

/-- For fixed `k ≥ 1`, $\Delta(H_{k, q}) / K_q \to 1$ as $q \to \infty$ through prime powers. -/
theorem tendsto_maxDegree_primePowHalvedFlagGraph_div_degBound {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun q : {q : ℕ // IsPrimePow q} ↦
      ((primePowHalvedFlagGraph k q.1 q.2).maxDegree : ℝ) /
        (QAnalogue.halvedFlagDegBound k q.1 : ℝ)) atTop (𝓝 1) := by
  have hNK : Tendsto (fun q : {q : ℕ // IsPrimePow q} ↦
      (QAnalogue.halvedFlagOrderFormula k q.1 : ℝ) /
        (QAnalogue.halvedFlagDegBound k q.1 : ℝ) ^ k) atTop (𝓝 1) :=
    (QAnalogue.tendsto_halvedFlagOrderFormula_div_degBound_pow k hk).comp
      tendsto_coe_primePow_atTop
  have hroot : Tendsto (fun q : {q : ℕ // IsPrimePow q} ↦
      ((QAnalogue.halvedFlagOrderFormula k q.1 : ℝ) /
        (QAnalogue.halvedFlagDegBound k q.1 : ℝ) ^ k) ^ (1 / (k : ℝ))) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using hNK.rpow_const (Or.inl one_ne_zero)
  have hK_atTop : Tendsto (fun q : {q : ℕ // IsPrimePow q} ↦
      (QAnalogue.halvedFlagDegBound k q.1 : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun q ↦ Nat.cast_le.mpr (maxDegree_primePowHalvedFlagGraph_le k q.1 q.2))
      (tendsto_natCast_atTop_atTop.comp (tendsto_maxDegree_primePowHalvedFlagGraph_atTop hk))
  have hlow : Tendsto (fun q : {q : ℕ // IsPrimePow q} ↦
      ((QAnalogue.halvedFlagOrderFormula k q.1 : ℝ) /
        (QAnalogue.halvedFlagDegBound k q.1 : ℝ) ^ k) ^ (1 / (k : ℝ)) -
        1 / (QAnalogue.halvedFlagDegBound k q.1 : ℝ)) atTop (𝓝 1) := by
    simpa using hroot.sub ((tendsto_inv_atTop_zero.comp hK_atTop).congr fun _ ↦ (one_div _).symm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun q ↦ ?_) (fun q ↦ ?_)
  · have hK_pos : 0 < (QAnalogue.halvedFlagDegBound k q.1 : ℝ) :=
      Nat.cast_pos.mpr (QAnalogue.halvedFlagDegBound_pos hk q.2.two_le)
    have hN_le : (QAnalogue.halvedFlagOrderFormula k q.1 : ℝ) ≤
        (((primePowHalvedFlagGraph k q.1 q.2).maxDegree : ℝ) + 1) ^ k := by
      exact_mod_cast orderFormula_le_maxDegree_add_one_pow hk q.2
    have hquot : (QAnalogue.halvedFlagOrderFormula k q.1 : ℝ) /
        (QAnalogue.halvedFlagDegBound k q.1 : ℝ) ^ k ≤
        ((((primePowHalvedFlagGraph k q.1 q.2).maxDegree : ℝ) + 1) /
          (QAnalogue.halvedFlagDegBound k q.1 : ℝ)) ^ k := by
      rw [div_pow]; exact div_le_div_of_nonneg_right hN_le (pow_nonneg hK_pos.le k)
    have hrpow := Real.rpow_le_rpow (by positivity) hquot (one_div_nonneg.mpr (Nat.cast_nonneg k))
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hbase : 0 ≤ (((primePowHalvedFlagGraph k q.1 q.2).maxDegree : ℝ) + 1) /
        (QAnalogue.halvedFlagDegBound k q.1 : ℝ) := by positivity
    have hrhs : (((((primePowHalvedFlagGraph k q.1 q.2).maxDegree : ℝ) + 1) /
        (QAnalogue.halvedFlagDegBound k q.1 : ℝ)) ^ k) ^ (1 / (k : ℝ)) =
        ((primePowHalvedFlagGraph k q.1 q.2).maxDegree : ℝ) /
          (QAnalogue.halvedFlagDegBound k q.1 : ℝ) +
          1 / (QAnalogue.halvedFlagDegBound k q.1 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase, one_div, mul_inv_cancel₀ hk_ne,
        Real.rpow_one, add_div]
    have hfin := hrpow.trans_eq hrhs; dsimp only; linarith
  · exact (div_le_one (Nat.cast_pos.mpr (QAnalogue.halvedFlagDegBound_pos hk q.2.two_le))).mpr
      (Nat.cast_le.mpr (maxDegree_primePowHalvedFlagGraph_le k q.1 q.2))

/-- For fixed `k ≥ 1`, $N_q / \Delta(H_{k, q})^k \to 1$ as $q \to \infty$ through prime powers. -/
theorem tendsto_halvedFlagOrderFormula_div_maxDegree_pow {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun q : {q : ℕ // IsPrimePow q} ↦
      (QAnalogue.halvedFlagOrderFormula k q.1 : ℝ) /
        ((primePowHalvedFlagGraph k q.1 q.2).maxDegree : ℝ) ^ k) atTop (𝓝 1) := by
  have hNK := (QAnalogue.tendsto_halvedFlagOrderFormula_div_degBound_pow k hk).comp
    tendsto_coe_primePow_atTop
  have hDK : Tendsto (fun q : {q : ℕ // IsPrimePow q} ↦
      (((primePowHalvedFlagGraph k q.1 q.2).maxDegree : ℝ) /
        (QAnalogue.halvedFlagDegBound k q.1 : ℝ)) ^ k) atTop (𝓝 1) := by
    simpa using (tendsto_maxDegree_primePowHalvedFlagGraph_div_degBound hk).pow k
  have hquot := hNK.div hDK one_ne_zero; rw [div_one] at hquot; refine hquot.congr fun q ↦ ?_
  have hK0 : (QAnalogue.halvedFlagDegBound k q.1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (QAnalogue.halvedFlagDegBound_pos hk q.2.two_le).ne'
  have hD0 : ((primePowHalvedFlagGraph k q.1 q.2).maxDegree : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (maxDegree_primePowHalvedFlagGraph_pos hk q.2).ne'
  change ((QAnalogue.halvedFlagOrderFormula k q.1 : ℝ) /
    (QAnalogue.halvedFlagDegBound k q.1 : ℝ) ^ k) /
    (((primePowHalvedFlagGraph k q.1 q.2).maxDegree : ℝ) /
      (QAnalogue.halvedFlagDegBound k q.1 : ℝ)) ^ k = _
  rw [div_pow]; field_simp [hK0, hD0]

/-- For fixed `k ≥ 1`, $|V(H_{k, q})| / \Delta(H_{k, q})^k \to 1$ as $q \to \infty$ through prime
powers. -/
theorem tendsto_card_primePowHalvedFlagGraph_div_maxDegree_pow {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun q : {q : ℕ // IsPrimePow q} ↦
      (Fintype.card (Module.PrimePowEvenSubflag k q.1 q.2) : ℝ) /
        ((primePowHalvedFlagGraph k q.1 q.2).maxDegree : ℝ) ^ k) atTop (𝓝 1) :=
  (tendsto_halvedFlagOrderFormula_div_maxDegree_pow hk).congr fun q ↦ by
    rw [card_primePowEvenSubflag_eq_halvedFlagOrderFormula]

/-- For `k ≥ 2` and every prime power `q`, $|V(H_{k, q})|^{1/k} / \Delta(H_{k, q}) \ge
N_q^{1/k} / K_q$. -/
theorem halvedFlagOrderFormula_rpow_div_degBound_le_primePowHalvedFlagGraph {k q : ℕ}
    (hk : 2 ≤ k) (hq : IsPrimePow q) :
    (QAnalogue.halvedFlagOrderFormula k q : ℝ) ^ (1 / (k : ℝ)) /
        (QAnalogue.halvedFlagDegBound k q : ℝ) ≤
      (Fintype.card (Module.PrimePowEvenSubflag k q hq) : ℝ) ^ (1 / (k : ℝ)) /
        ((primePowHalvedFlagGraph k q hq).maxDegree : ℝ) := by
  rw [card_primePowEvenSubflag_eq_halvedFlagOrderFormula]
  exact div_le_div_of_nonneg_left (by positivity)
    (Nat.cast_pos.mpr (maxDegree_primePowHalvedFlagGraph_pos (by omega) hq))
    (Nat.cast_le.mpr (maxDegree_primePowHalvedFlagGraph_le k q hq))

/-- Along prime powers $q \to \infty$ for fixed $k \ge 2$,
$N_q^{1/k} / K_q - (1 - (2k - 1)/q) = O(q^{-2})$. -/
theorem isBigO_primePow_halvedFlagOrderFormula_rpow_div_degBound {k : ℕ} (hk : 2 ≤ k) :
    (fun q : {q : ℕ // IsPrimePow q} ↦
      (QAnalogue.halvedFlagOrderFormula k q.1 : ℝ) ^ (1 / (k : ℝ)) /
        (QAnalogue.halvedFlagDegBound k q.1 : ℝ) - (1 - (2 * (k : ℝ) - 1) / (q.1 : ℝ)))
      =O[atTop] (fun q : {q : ℕ // IsPrimePow q} ↦ ((q.1 : ℝ) ^ 2)⁻¹) :=
  (QAnalogue.isBigO_halvedFlagOrderFormula_rpow_div_degBound k hk).comp_tendsto
    tendsto_coe_primePow_atTop

end PrimePowHalvedFlagGraph

/-! ### 3. Equivalence of `ediam` with `Connected ∧ diam ≤ ·` -/

section DiamEquivalence

/-- On any nonempty finite vertex type `V`, `G.ediam ≤ k` holds if and only if `G` is connected and
`G.diam ≤ k`. -/
theorem ediam_le_natCast_iff_connected_and_diam_le {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) (k : ℕ) :
    G.ediam ≤ (k : ℕ∞) ↔ G.Connected ∧ G.diam ≤ k := by
  refine ⟨fun hed ↦ ?_, fun ⟨hconn, hdiam⟩ ↦ ?_⟩
  · have hne : G.ediam ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top k) hed
    exact ⟨G.connected_of_ediam_ne_top hne,
      by rw [SimpleGraph.diam]; simpa using ENat.toNat_le_toNat hed (ENat.natCast_ne_top k)⟩
  · rw [← ENat.natCast_toNat (G.connected_iff_ediam_ne_top.mp hconn)]
    exact Nat.cast_le.mpr hdiam

/-- Characterization of `SimpleGraph.maxOrderDegDiam` over nonempty connected finite graphs with
`ℕ`-valued diameter at most `k`. -/
theorem maxOrderDegDiam_eq_sSup_connected_diam (k d : ℕ) :
    maxOrderDegDiam k d =
      sSup {n : ℕ | ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V)
        (_ : DecidableRel G.Adj),
        G.Connected ∧ G.maxDegree ≤ d ∧ G.diam ≤ k ∧ Fintype.card V = n} := by
  set S : Set ℕ := {n : ℕ | ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V)
    (_ : DecidableRel G.Adj), G.Connected ∧ G.maxDegree ≤ d ∧ G.diam ≤ k ∧ Fintype.card V = n}
  have hsub : S ⊆ maxOrderDegDiamSet k d := fun n ⟨V, hF, _, G, hD, hconn, hd, hdiam, hcard⟩ ↦
    ⟨V, hF, G, hD, hd, (ediam_le_natCast_iff_connected_and_diam_le G k).mpr ⟨hconn, hdiam⟩, hcard⟩
  have h1_mem : 1 ∈ S := ⟨Fin 1, inferInstance, inferInstance, ⊥, inferInstance,
    Connected.of_subsingleton, by simp, by simp, by simp⟩
  refine le_antisymm ?_ (csSup_le_csSup (bddAbove_maxOrderDegDiamSet k d) ⟨1, h1_mem⟩ hsub)
  obtain ⟨V, hF, G, hD, hd, hed, hcard⟩ := (isGreatest_maxOrderDegDiam k d).1
  cases isEmpty_or_nonempty V with
  | inl _ =>
    have h0 : maxOrderDegDiam k d = 0 := hcard.symm.trans Fintype.card_eq_zero
    have h1 := one_le_maxOrderDegDiam k d; omega
  | inr hne =>
    obtain ⟨hconn, hdiam⟩ := (ediam_le_natCast_iff_connected_and_diam_le G k).mp hed
    exact le_csSup ((bddAbove_maxOrderDegDiamSet k d).mono hsub)
      ⟨V, hF, hne, G, hD, hconn, hd, hdiam, hcard⟩

end DiamEquivalence

/-! ### 4. Asymptotic Vertex Limit: Resolving Bollobás's Conjecture -/

section VertexLimit

/-- For every fixed `k ≥ 1`, `mooreBoundOdd d k / d ^ k → 1` as `d → ∞`. -/
theorem tendsto_mooreBoundOdd_div_pow {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun d : ℕ ↦ (mooreBoundOdd d k : ℝ) / (d : ℝ) ^ k) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := (isBigO_mooreBoundOdd_sub_pow k hk).bound
  have hzero : Tendsto (fun d : ℕ ↦ ((mooreBoundOdd d k : ℝ) - (d : ℝ) ^ k) / (d : ℝ) ^ k)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun d : ℕ ↦ |C| * ((d : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul |C|
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 1, hC] with d hd hCd
    have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
    have hpow_pos : 0 < (d : ℝ) ^ k := pow_pos hd_pos k
    have hC_abs := hCd.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
    rw [Real.norm_of_nonneg (pow_nonneg hd_pos.le _)] at hC_abs
    rw [norm_div, Real.norm_of_nonneg hpow_pos.le]
    refine (div_le_div_of_nonneg_right hC_abs hpow_pos.le).trans_eq ?_
    have hpow1_ne : (d : ℝ) ^ (k - 1) ≠ 0 := pow_ne_zero _ hd_pos.ne'
    rw [show (d : ℝ) ^ k = (d : ℝ) ^ (k - 1) * (d : ℝ) by rw [← pow_succ, Nat.sub_add_cancel hk]]
    field_simp [hd_pos.ne', hpow1_ne]
  have hadd := hzero.add (tendsto_const_nhds (x := (1 : ℝ))); rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hpow_ne : (d : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))
  rw [sub_div, div_self hpow_ne, sub_add_cancel]

/-- For `k ≥ 1` and `d ≥ 3 ^ (2 * k)`,
`QAnalogue.halvedFlagOrderFormula k (Nat.degreePrimeParam k d) ≤ maxOrderDegDiam k d`. -/
theorem halvedFlagOrderFormula_degreePrimeParam_le_maxOrderDegDiam {k d : ℕ} (hk : 1 ≤ k)
    (hd : 3 ^ (2 * k) ≤ d) :
    QAnalogue.halvedFlagOrderFormula k (Nat.degreePrimeParam k d) ≤ maxOrderDegDiam k d := by
  have hq : IsPrimePow (Nat.degreePrimeParam k d) := Nat.isPrimePow_degreePrimeParam hk hd
  exact card_primePowEvenSubflag_eq_halvedFlagOrderFormula k _ hq ▸
    card_le_maxOrderDegDiam (primePowHalvedFlagGraph k _ hq)
      ((maxDegree_primePowHalvedFlagGraph_le k _ hq).trans
        (Nat.halvedFlagDegBound_degreePrimeParam_lt hk hd).le)
      (ediam_primePowHalvedFlagGraph hk hq).le

/-- Asymptotic attainment of the leading degree-diameter vertex bound: for every fixed integer
`k ≥ 1`, `maxOrderDegDiam k d / d ^ k → 1` as `d → ∞`. -/
theorem tendsto_maxOrderDegDiam_div_pow {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun d : ℕ ↦ (maxOrderDegDiam k d : ℝ) / (d : ℝ) ^ k) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (Nat.tendsto_halvedFlagOrderFormula_degreePrimeParam_div_pow k hk)
    (tendsto_mooreBoundOdd_div_pow hk)
    ((eventually_ge_atTop (3 ^ (2 * k))).mono fun _ hd ↦ div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (halvedFlagOrderFormula_degreePrimeParam_le_maxOrderDegDiam hk hd))
      (by positivity))
    (Eventually.of_forall fun d ↦ div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (maxOrderDegDiam_le_mooreBoundOdd k d)) (by positivity))

/-- For every fixed `k ≥ 1`, `maxOrderDegDiam k d / mooreBoundOdd d k → 1` as `d → ∞`. -/
theorem tendsto_maxOrderDegDiam_div_mooreBoundOdd {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun d : ℕ ↦ (maxOrderDegDiam k d : ℝ) / (mooreBoundOdd d k : ℝ)) atTop (𝓝 1) := by
  have hquot := (tendsto_maxOrderDegDiam_div_pow hk).div
    (tendsto_mooreBoundOdd_div_pow hk) one_ne_zero
  rw [div_one] at hquot; refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  exact div_div_div_cancel_right₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))) _ _

/-- For every fixed `k ≥ 1` and `ε > 0`, eventually `(1 - ε) * d ^ k ≤ maxOrderDegDiam k d`. -/
theorem eventually_one_sub_mul_pow_le_maxOrderDegDiam {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, (1 - ε) * (d : ℝ) ^ k ≤ (maxOrderDegDiam k d : ℝ) := by
  filter_upwards [eventually_ge_atTop 1, (tendsto_maxOrderDegDiam_div_pow hk).eventually
    (Ici_mem_nhds (by linarith : 1 - ε < 1))] with d hd hge
  exact (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hd) k)).mp hge

end VertexLimit

/-! ### 5. Bipartite Edge Construction and Line-Graph Diameter Asymptotics -/

section EdgeLimit

/-- The closed bipartite double cover $B(H_{k, q})$ of `primePowHalvedFlagGraph k q hq`. -/
noncomputable def bipartiteHalvedFlagGraph (k q : ℕ) (hq : IsPrimePow q) :
    SimpleGraph (Module.PrimePowEvenSubflag k q hq ⊕ Module.PrimePowEvenSubflag k q hq) :=
  closedBipartiteDoubleCover (primePowHalvedFlagGraph k q hq)

/-- Definitional unfolding of `SimpleGraph.bipartiteHalvedFlagGraph`. -/
theorem bipartiteHalvedFlagGraph_def (k q : ℕ) (hq : IsPrimePow q) :
    bipartiteHalvedFlagGraph k q hq =
      closedBipartiteDoubleCover (primePowHalvedFlagGraph k q hq) := rfl

/-- Decidable adjacency instance on `SimpleGraph.bipartiteHalvedFlagGraph`. -/
noncomputable instance instDecidableRelBipartiteHalvedFlagGraphAdj (k q : ℕ) (hq : IsPrimePow q) :
    DecidableRel (bipartiteHalvedFlagGraph k q hq).Adj := Classical.decRel _

/-- For all `k : ℕ` and prime powers `q`, `bipartiteHalvedFlagGraph k q hq` is bipartite. -/
theorem isBipartite_bipartiteHalvedFlagGraph (k q : ℕ) (hq : IsPrimePow q) :
    (bipartiteHalvedFlagGraph k q hq).IsBipartite :=
  bipartiteHalvedFlagGraph_def k q hq ▸ isBipartite_closedBipartiteDoubleCover _

/-- `bipartiteHalvedFlagGraph k q hq` is regular of degree
`(primePowHalvedFlagGraph k q hq).maxDegree + 1`. -/
theorem isRegularOfDegree_bipartiteHalvedFlagGraph (k q : ℕ) (hq : IsPrimePow q) :
    (bipartiteHalvedFlagGraph k q hq).IsRegularOfDegree
      ((primePowHalvedFlagGraph k q hq).maxDegree + 1) := by
  convert IsRegularOfDegree.closedBipartiteDoubleCover
    (isRegularOfDegree_primePowHalvedFlagGraph k q hq)
  exact bipartiteHalvedFlagGraph_def k q hq

/-- Exact maximum degree `(primePowHalvedFlagGraph k q hq).maxDegree + 1` of
`bipartiteHalvedFlagGraph k q hq`. -/
theorem maxDegree_bipartiteHalvedFlagGraph (k q : ℕ) (hq : IsPrimePow q) :
    (bipartiteHalvedFlagGraph k q hq).maxDegree =
      (primePowHalvedFlagGraph k q hq).maxDegree + 1 := by
  convert maxDegree_closedBipartiteDoubleCover (primePowHalvedFlagGraph k q hq)
  exact bipartiteHalvedFlagGraph_def k q hq

/-- Upper bound `maxDegree ≤ QAnalogue.halvedFlagDegBound k q + 1` on
`bipartiteHalvedFlagGraph k q hq`. -/
theorem maxDegree_bipartiteHalvedFlagGraph_le (k q : ℕ) (hq : IsPrimePow q) :
    (bipartiteHalvedFlagGraph k q hq).maxDegree ≤ QAnalogue.halvedFlagDegBound k q + 1 :=
  (maxDegree_bipartiteHalvedFlagGraph k q hq).le.trans
    (Nat.add_le_add_right (maxDegree_primePowHalvedFlagGraph_le k q hq) 1)

/-- For `k ≥ 1` and every prime power `q`, `(bipartiteHalvedFlagGraph k q hq).lineGraph.ediam ≤
k + 1`. -/
theorem ediam_lineGraph_bipartiteHalvedFlagGraph_le {k q : ℕ} (hk : 1 ≤ k) (hq : IsPrimePow q) :
    (bipartiteHalvedFlagGraph k q hq).lineGraph.ediam ≤ (k + 1 : ℕ) := by
  rw [bipartiteHalvedFlagGraph_def, Nat.cast_add, Nat.cast_one,
    ← ediam_primePowHalvedFlagGraph hk hq]
  exact ediam_lineGraph_closedBipartiteDoubleCover_le (primePowHalvedFlagGraph k q hq)

/-- For `k ≥ 1` and every prime power `q`, `(bipartiteHalvedFlagGraph k q hq).lineGraph.diam ≤
k + 1`. -/
theorem diam_lineGraph_bipartiteHalvedFlagGraph_le {k q : ℕ} (hk : 1 ≤ k) (hq : IsPrimePow q) :
    (bipartiteHalvedFlagGraph k q hq).lineGraph.diam ≤ k + 1 :=
  bipartiteHalvedFlagGraph_def k q hq ▸
    (diam_lineGraph_closedBipartiteDoubleCover_le (primePowHalvedFlagGraph k q hq)).trans_eq
      (congrArg (· + 1) (diam_primePowHalvedFlagGraph hk hq))

/-- Exact edge count `#edgeFinset = N_q * (Δ_q + 1)` of `bipartiteHalvedFlagGraph k q hq`. -/
theorem card_edgeFinset_bipartiteHalvedFlagGraph (k q : ℕ) (hq : IsPrimePow q) :
    #(bipartiteHalvedFlagGraph k q hq).edgeFinset =
      QAnalogue.halvedFlagOrderFormula k q *
        ((primePowHalvedFlagGraph k q hq).maxDegree + 1) := by
  have hcard : #(bipartiteHalvedFlagGraph k q hq).edgeFinset =
      Fintype.card (Module.PrimePowEvenSubflag k q hq) *
        ((primePowHalvedFlagGraph k q hq).maxDegree + 1) := by
    convert IsRegularOfDegree.card_edgeFinset_closedBipartiteDoubleCover
      (isRegularOfDegree_primePowHalvedFlagGraph k q hq)
    exact bipartiteHalvedFlagGraph_def k q hq
  rw [hcard, card_primePowEvenSubflag_eq_halvedFlagOrderFormula]

/-- For `ℓ ≥ 2` and `d ≥ 3 ^ (2 * (ℓ - 1))`, `bipartiteHalvedFlagGraph` at
`Nat.degreePrimeParam (ℓ - 1) d` is bipartite. -/
theorem isBipartite_bipartiteHalvedFlagGraph_degreePrimeParam {ℓ d : ℕ} (hℓ : 2 ≤ ℓ)
    (hd : 3 ^ (2 * (ℓ - 1)) ≤ d) :
    (bipartiteHalvedFlagGraph (ℓ - 1) (Nat.degreePrimeParam (ℓ - 1) d)
      (Nat.isPrimePow_degreePrimeParam (by omega) hd)).IsBipartite :=
  isBipartite_bipartiteHalvedFlagGraph _ _ _

/-- For `ℓ ≥ 2` and `d ≥ 3 ^ (2 * (ℓ - 1))`, `bipartiteHalvedFlagGraph` at
`Nat.degreePrimeParam (ℓ - 1) d` has maximum degree at most `d`. -/
theorem maxDegree_bipartiteHalvedFlagGraph_degreePrimeParam_le {ℓ d : ℕ} (hℓ : 2 ≤ ℓ)
    (hd : 3 ^ (2 * (ℓ - 1)) ≤ d) :
    (bipartiteHalvedFlagGraph (ℓ - 1) (Nat.degreePrimeParam (ℓ - 1) d)
      (Nat.isPrimePow_degreePrimeParam (by omega) hd)).maxDegree ≤ d :=
  (maxDegree_bipartiteHalvedFlagGraph_le _ _ _).trans
    (Nat.halvedFlagDegBound_degreePrimeParam_add_one_le (by omega) hd)

/-- For `ℓ ≥ 2` and `d ≥ 3 ^ (2 * (ℓ - 1))`, the line graph of `bipartiteHalvedFlagGraph` at
`Nat.degreePrimeParam (ℓ - 1) d` has extended diameter at most `ℓ`. -/
theorem ediam_lineGraph_bipartiteHalvedFlagGraph_degreePrimeParam_le {ℓ d : ℕ} (hℓ : 2 ≤ ℓ)
    (hd : 3 ^ (2 * (ℓ - 1)) ≤ d) :
    (bipartiteHalvedFlagGraph (ℓ - 1) (Nat.degreePrimeParam (ℓ - 1) d)
      (Nat.isPrimePow_degreePrimeParam (by omega) hd)).lineGraph.ediam ≤ ℓ := by
  simpa [show ℓ - 1 + 1 = ℓ by omega] using
    ediam_lineGraph_bipartiteHalvedFlagGraph_le (by omega : 1 ≤ ℓ - 1)
      (Nat.isPrimePow_degreePrimeParam (by omega) hd)

/-- For `ℓ ≥ 2` and `d ≥ 3 ^ (2 * (ℓ - 1))`, the line graph of `bipartiteHalvedFlagGraph` at
`Nat.degreePrimeParam (ℓ - 1) d` has `ℕ`-valued diameter at most `ℓ`. -/
theorem diam_lineGraph_bipartiteHalvedFlagGraph_degreePrimeParam_le {ℓ d : ℕ} (hℓ : 2 ≤ ℓ)
    (hd : 3 ^ (2 * (ℓ - 1)) ≤ d) :
    (bipartiteHalvedFlagGraph (ℓ - 1) (Nat.degreePrimeParam (ℓ - 1) d)
      (Nat.isPrimePow_degreePrimeParam (by omega) hd)).lineGraph.diam ≤ ℓ := by
  simpa [show ℓ - 1 + 1 = ℓ by omega] using
    diam_lineGraph_bipartiteHalvedFlagGraph_le (by omega : 1 ≤ ℓ - 1)
      (Nat.isPrimePow_degreePrimeParam (by omega) hd)

/-- For every fixed `ℓ ≥ 2`, the edge count of `bipartiteHalvedFlagGraph (ℓ - 1) q hq` at
`q = Nat.degreePrimeParam (ℓ - 1) d` divided by `d ^ ℓ` converges to `1` as `d → ∞`. -/
theorem tendsto_card_edgeFinset_bipartiteHalvedFlagGraph_degreePrimeParam_div_pow {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) :
    Tendsto (fun d : ℕ ↦ if hd : 3 ^ (2 * (ℓ - 1)) ≤ d then
      (#(bipartiteHalvedFlagGraph (ℓ - 1) (Nat.degreePrimeParam (ℓ - 1) d)
        (Nat.isPrimePow_degreePrimeParam (by omega) hd)).edgeFinset : ℝ) / (d : ℝ) ^ ℓ
      else 0) atTop (𝓝 1) := by
  set k := ℓ - 1; have hk : 1 ≤ k := by omega
  set fsub : ℕ → {q : ℕ // IsPrimePow q} := fun d ↦
    ⟨if hd : 3 ^ (2 * k) ≤ d then Nat.degreePrimeParam k d else 2,
      by split_ifs with hd'
         · exact Nat.isPrimePow_degreePrimeParam hk hd'
         · exact Nat.prime_two.isPrimePow⟩
  have hsub_atTop : Tendsto fsub atTop atTop := tendsto_atTop.mpr fun q₀ ↦ by
    filter_upwards [eventually_ge_atTop (3 ^ (2 * k)),
      (Nat.tendsto_degreePrimeParam_atTop k hk).eventually_ge_atTop q₀.1] with d hd hqd
    change q₀.1 ≤ (fsub d).1; dsimp only [fsub]; rw [dite_eq_left hd]; exact hqd
  have hDK : Tendsto (fun d : ℕ ↦ if hd : 3 ^ (2 * k) ≤ d then
      ((primePowHalvedFlagGraph k (Nat.degreePrimeParam k d)
        (Nat.isPrimePow_degreePrimeParam hk hd)).maxDegree : ℝ) /
        (QAnalogue.halvedFlagDegBound k (Nat.degreePrimeParam k d) : ℝ) else 1) atTop (𝓝 1) := by
    let gDK : {q : ℕ // IsPrimePow q} → ℝ := fun q ↦
      ((primePowHalvedFlagGraph k q.1 q.2).maxDegree : ℝ) /
        (QAnalogue.halvedFlagDegBound k q.1 : ℝ)
    refine ((tendsto_maxDegree_primePowHalvedFlagGraph_div_degBound hk).comp hsub_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (3 ^ (2 * k))] with d hd
    have hfsub : fsub d = ⟨Nat.degreePrimeParam k d, Nat.isPrimePow_degreePrimeParam hk hd⟩ :=
      Subtype.ext (dite_eq_left hd)
    change gDK (fsub d) = _; rw [hfsub, dite_eq_left hd]
  have hDd : Tendsto (fun d : ℕ ↦ if hd : 3 ^ (2 * k) ≤ d then
      (((primePowHalvedFlagGraph k (Nat.degreePrimeParam k d)
        (Nat.isPrimePow_degreePrimeParam hk hd)).maxDegree : ℝ) + 1) / (d : ℝ) else 1)
      atTop (𝓝 1) := by
    have hinv : Tendsto (fun d : ℕ ↦ 1 / (d : ℝ)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun _ ↦ (one_div _).symm
    have hcomb := (hDK.mul (Nat.tendsto_halvedFlagDegBound_degreePrimeParam_div k hk)).add hinv
    rw [mul_one, add_zero] at hcomb; refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (3 ^ (2 * k))] with d hd
    simp only [hd, ↓reduceDIte]
    have hK0 : (QAnalogue.halvedFlagDegBound k (Nat.degreePrimeParam k d) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr
        (QAnalogue.halvedFlagDegBound_pos hk (Nat.two_le_degreePrimeParam hk hd)).ne'
    have hd0 : (d : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (lt_of_lt_of_le (Nat.pow_pos (by decide)) hd).ne'
    field_simp [hK0, hd0]
  have hprod := (Nat.tendsto_halvedFlagOrderFormula_degreePrimeParam_div_pow k hk).mul hDd
  rw [mul_one] at hprod; refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (3 ^ (2 * k))] with d hd
  dsimp only [k] at hd ⊢
  rw [dite_eq_left hd, dite_eq_left hd, card_edgeFinset_bipartiteHalvedFlagGraph, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  have hpow_split : (d : ℝ) ^ ℓ = (d : ℝ) ^ (ℓ - 1) * (d : ℝ) := by
    rw [← pow_succ, show ℓ - 1 + 1 = ℓ by omega]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_of_lt_of_le (Nat.pow_pos (by decide)) hd).ne'
  rw [hpow_split]; field_simp [hd0]

private lemma ediam_eq_of_iso' {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G ≃g G') : G.ediam = G'.ediam :=
  le_antisymm (ediam_le_of_edist_le fun u v ↦ (f.edist_eq u v).symm.le.trans edist_le_ediam)
    (ediam_le_of_edist_le fun u v ↦ (f.symm.edist_eq u v).symm.le.trans edist_le_ediam)

private lemma isBipartite_of_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (f : G ≃g G') (hG : G.IsBipartite) : G'.IsBipartite :=
  let ⟨c, hc⟩ := hG
  ⟨fun w ↦ c (f.symm w), fun hadj ↦ hc ((f.symm.map_adj_iff).mpr hadj)⟩

/-- Edge counts `#G.edgeFinset` of finite bipartite simple graphs `G` with `G.maxDegree ≤ d` and
`G.lineGraph.ediam ≤ ℓ`. -/
def maxBipartiteEdgesDegLineDiamSet (ℓ d : ℕ) : Set ℕ :=
  {m : ℕ | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
    G.IsBipartite ∧ G.maxDegree ≤ d ∧ G.lineGraph.ediam ≤ ℓ ∧ #G.edgeFinset = m}

/-- Definitional unfolding of `SimpleGraph.maxBipartiteEdgesDegLineDiamSet`. -/
theorem maxBipartiteEdgesDegLineDiamSet_def (ℓ d : ℕ) :
    maxBipartiteEdgesDegLineDiamSet ℓ d =
      {m : ℕ | ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        G.IsBipartite ∧ G.maxDegree ≤ d ∧ G.lineGraph.ediam ≤ ℓ ∧ #G.edgeFinset = m} := rfl

@[simp, grind =]
theorem mem_maxBipartiteEdgesDegLineDiamSet_iff {ℓ d m : ℕ} :
    m ∈ maxBipartiteEdgesDegLineDiamSet ℓ d ↔
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        G.IsBipartite ∧ G.maxDegree ≤ d ∧ G.lineGraph.ediam ≤ ℓ ∧ #G.edgeFinset = m := Iff.rfl

/-- Maximum number of edges in a finite bipartite simple graph `G` with `G.maxDegree ≤ d` and
`G.lineGraph.ediam ≤ ℓ`. -/
noncomputable def maxBipartiteEdgesDegLineDiam (ℓ d : ℕ) : ℕ :=
  sSup (maxBipartiteEdgesDegLineDiamSet ℓ d)

/-- Definitional unfolding of `SimpleGraph.maxBipartiteEdgesDegLineDiam`. -/
theorem maxBipartiteEdgesDegLineDiam_def (ℓ d : ℕ) :
    maxBipartiteEdgesDegLineDiam ℓ d = sSup (maxBipartiteEdgesDegLineDiamSet ℓ d) := rfl

/-- The edgeless graph on one vertex witnesses `0 ∈ maxBipartiteEdgesDegLineDiamSet ℓ d`. -/
theorem zero_mem_maxBipartiteEdgesDegLineDiamSet (ℓ d : ℕ) :
    0 ∈ maxBipartiteEdgesDegLineDiamSet ℓ d :=
  ⟨Fin 1, inferInstance, ⊥, inferInstance, ⟨fun _ ↦ 0, by simp⟩, by simp,
    by simp [ediam_eq_zero_of_subsingleton], by simp⟩

/-- The set `maxBipartiteEdgesDegLineDiamSet ℓ d` is bounded above. -/
theorem bddAbove_maxBipartiteEdgesDegLineDiamSet (ℓ d : ℕ) :
    BddAbove (maxBipartiteEdgesDegLineDiamSet ℓ d) :=
  (bddAbove_maxEdgesDegLineDiamSet ℓ d).mono fun _ ⟨V, hF, G, hD, _, hd, hℓ, hcard⟩ ↦
    mem_maxEdgesDegLineDiamSet_iff.mpr ⟨V, hF, G, hD, hd, hℓ, hcard⟩

/-- `maxBipartiteEdgesDegLineDiam ℓ d` is greatest in `maxBipartiteEdgesDegLineDiamSet ℓ d`. -/
theorem isGreatest_maxBipartiteEdgesDegLineDiam (ℓ d : ℕ) :
    IsGreatest (maxBipartiteEdgesDegLineDiamSet ℓ d) (maxBipartiteEdgesDegLineDiam ℓ d) :=
  ⟨Nat.sSup_mem ⟨0, zero_mem_maxBipartiteEdgesDegLineDiamSet ℓ d⟩
      (bddAbove_maxBipartiteEdgesDegLineDiamSet ℓ d),
    fun _ hm ↦ le_csSup (bddAbove_maxBipartiteEdgesDegLineDiamSet ℓ d) hm⟩

/-- Every finite bipartite simple graph `G` with `G.maxDegree ≤ d` and `G.lineGraph.ediam ≤ ℓ` has
at most `maxBipartiteEdgesDegLineDiam ℓ d` edges. -/
theorem card_edgeFinset_le_maxBipartiteEdgesDegLineDiam {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ℓ d : ℕ} (hbip : G.IsBipartite) (hd : G.maxDegree ≤ d)
    (hℓ : G.lineGraph.ediam ≤ ℓ) : #G.edgeFinset ≤ maxBipartiteEdgesDegLineDiam ℓ d := by
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.overFin rfl
  let iso : G ≃g G' := G.overFinIso rfl
  let _ : DecidableRel G'.Adj := Classical.decRel _
  exact (isGreatest_maxBipartiteEdgesDegLineDiam ℓ d).2 ⟨_, inferInstance, G', inferInstance,
    isBipartite_of_iso iso hbip, iso.maxDegree_eq.symm.trans_le hd,
    (ediam_eq_of_iso' iso.lineGraph).symm.trans_le hℓ, iso.card_edgeFinset_eq.symm⟩

/-- For all `ℓ, d : ℕ`, `maxBipartiteEdgesDegLineDiam ℓ d ≤ maxEdgesDegLineDiam ℓ d`. -/
theorem maxBipartiteEdgesDegLineDiam_le_maxEdgesDegLineDiam (ℓ d : ℕ) :
    maxBipartiteEdgesDegLineDiam ℓ d ≤ maxEdgesDegLineDiam ℓ d :=
  let ⟨_, _, G, _, _, hd, hℓ, hcard⟩ := (isGreatest_maxBipartiteEdgesDegLineDiam ℓ d).1
  hcard ▸ card_edgeFinset_le_maxEdgesDegLineDiam G hd hℓ

/-- Explicit upper-boundedness guard for `maxEdgesDegLineDiam ℓ d / d ^ ℓ` along `atTop`. -/
theorem isBoundedUnder_le_maxEdgesDegLineDiam_div_pow (ℓ : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (fun d : ℕ ↦ (maxEdgesDegLineDiam ℓ d : ℝ) / (d : ℝ) ^ ℓ) :=
  isBoundedUnder_of_eventually_le (a := (3 : ℝ) ^ ℓ) <| (eventually_ge_atTop 1).mono fun d hd ↦ by
    have hmoore : maxEdgesDegLineDiam ℓ d ≤ (3 * d) ^ ℓ :=
      (maxEdgesDegLineDiam_le_mooreBoundOdd ℓ d).trans
        ((mooreBoundOdd_le_add_one_pow (2 * d) ℓ).trans (Nat.pow_le_pow_left (by omega) ℓ))
    refine (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hd) ℓ)).mpr ?_
    rw [← mul_pow]; exact_mod_cast hmoore

/-- Explicit coboundedness guard for `Filter.liminf` of `maxEdgesDegLineDiam ℓ d / d ^ ℓ`. -/
theorem isCoboundedUnder_ge_maxEdgesDegLineDiam_div_pow (ℓ : ℕ) :
    IsCoboundedUnder (· ≥ ·) atTop (fun d : ℕ ↦ (maxEdgesDegLineDiam ℓ d : ℝ) / (d : ℝ) ^ ℓ) :=
  (isBoundedUnder_le_maxEdgesDegLineDiam_div_pow ℓ).isCobounded_flip

/-- Explicit upper-boundedness guard for `lineDiamEdgeBound ℓ d / d ^ ℓ` along `atTop`. -/
theorem isBoundedUnder_le_lineDiamEdgeBound_div_pow (ℓ : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (fun d : ℕ ↦ (lineDiamEdgeBound ℓ d : ℝ) / (d : ℝ) ^ ℓ) := by
  obtain ⟨B, hB⟩ := (isBoundedUnder_le_maxEdgesDegLineDiam_div_pow ℓ).eventually_le
  refine isBoundedUnder_of_eventually_le (a := B + 1) ?_
  filter_upwards [eventually_ge_atTop 1, hB] with d hd hBd
  have hpow1 : (1 : ℝ) ≤ (d : ℝ) ^ ℓ := one_le_pow₀ (by exact_mod_cast hd)
  rw [lineDiamEdgeBound_def, Nat.cast_add, Nat.cast_one, add_div]
  linarith [(div_le_one (by linarith : 0 < (d : ℝ) ^ ℓ)).mpr hpow1]

/-- Explicit coboundedness guard for `Filter.liminf` of `lineDiamEdgeBound ℓ d / d ^ ℓ`. -/
theorem isCoboundedUnder_ge_lineDiamEdgeBound_div_pow (ℓ : ℕ) :
    IsCoboundedUnder (· ≥ ·) atTop (fun d : ℕ ↦ (lineDiamEdgeBound ℓ d : ℝ) / (d : ℝ) ^ ℓ) :=
  (isBoundedUnder_le_lineDiamEdgeBound_div_pow ℓ).isCobounded_flip

/-- Explicit upper-boundedness guard for `maxBipartiteEdgesDegLineDiam ℓ d / d ^ ℓ`. -/
theorem isBoundedUnder_le_maxBipartiteEdgesDegLineDiam_div_pow (ℓ : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop
      (fun d : ℕ ↦ (maxBipartiteEdgesDegLineDiam ℓ d : ℝ) / (d : ℝ) ^ ℓ) :=
  (isBoundedUnder_le_maxEdgesDegLineDiam_div_pow ℓ).mono_le <| Eventually.of_forall fun d ↦
    div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (maxBipartiteEdgesDegLineDiam_le_maxEdgesDegLineDiam ℓ d)) (by positivity)

/-- Explicit coboundedness guard for `maxBipartiteEdgesDegLineDiam ℓ d / d ^ ℓ`. -/
theorem isCoboundedUnder_ge_maxBipartiteEdgesDegLineDiam_div_pow (ℓ : ℕ) :
    IsCoboundedUnder (· ≥ ·) atTop
      (fun d : ℕ ↦ (maxBipartiteEdgesDegLineDiam ℓ d : ℝ) / (d : ℝ) ^ ℓ) :=
  (isBoundedUnder_le_maxBipartiteEdgesDegLineDiam_div_pow ℓ).isCobounded_flip

/-- For every fixed `ℓ ≥ 2`, `1 ≤ liminf (maxBipartiteEdgesDegLineDiam ℓ d / d ^ ℓ)` as `d → ∞`. -/
theorem one_le_liminf_maxBipartiteEdgesDegLineDiam_div_pow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (1 : ℝ) ≤
      Filter.liminf (fun d : ℕ ↦ (maxBipartiteEdgesDegLineDiam ℓ d : ℝ) / (d : ℝ) ^ ℓ) atTop := by
  have hlim := tendsto_card_edgeFinset_bipartiteHalvedFlagGraph_degreePrimeParam_div_pow hℓ
  rw [← hlim.liminf_eq]
  refine Filter.liminf_le_liminf ?_ hlim.isBoundedUnder_ge
    (isCoboundedUnder_ge_maxBipartiteEdgesDegLineDiam_div_pow ℓ)
  filter_upwards [eventually_ge_atTop (3 ^ (2 * (ℓ - 1)))] with d hd
  simp only [hd, ↓reduceDIte]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (card_edgeFinset_le_maxBipartiteEdgesDegLineDiam _
      (isBipartite_bipartiteHalvedFlagGraph_degreePrimeParam hℓ hd)
      (maxDegree_bipartiteHalvedFlagGraph_degreePrimeParam_le hℓ hd)
      (ediam_lineGraph_bipartiteHalvedFlagGraph_degreePrimeParam_le hℓ hd))) (by positivity)

/-- For every fixed `ℓ ≥ 2`, `1 ≤ liminf (maxEdgesDegLineDiam ℓ d / d ^ ℓ)` as `d → ∞`. -/
theorem one_le_liminf_maxEdgesDegLineDiam_div_pow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (1 : ℝ) ≤ Filter.liminf (fun d : ℕ ↦ (maxEdgesDegLineDiam ℓ d : ℝ) / (d : ℝ) ^ ℓ) atTop :=
  (one_le_liminf_maxBipartiteEdgesDegLineDiam_div_pow hℓ).trans <|
    Filter.liminf_le_liminf
      (Eventually.of_forall fun d ↦ div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (maxBipartiteEdgesDegLineDiam_le_maxEdgesDegLineDiam ℓ d)) (by positivity))
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun d ↦
        div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg d) ℓ)))
      (isCoboundedUnder_ge_maxEdgesDegLineDiam_div_pow ℓ)

/-- Asymptotic edge lower bound for $h_\ell(d)$: for every fixed integer `ℓ ≥ 2`,
`1 ≤ liminf (lineDiamEdgeBound ℓ d / d ^ ℓ)` as `d → ∞`. -/
theorem one_le_liminf_lineDiamEdgeBound_div_pow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (1 : ℝ) ≤ Filter.liminf (fun d : ℕ ↦ (lineDiamEdgeBound ℓ d : ℝ) / (d : ℝ) ^ ℓ) atTop :=
  (one_le_liminf_maxEdgesDegLineDiam_div_pow hℓ).trans <|
    Filter.liminf_le_liminf
      (Eventually.of_forall fun d ↦ div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (lineDiamEdgeBound_def ℓ d ▸ Nat.le_succ _)) (by positivity))
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall fun d ↦
        div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg d) ℓ)))
      (isCoboundedUnder_ge_lineDiamEdgeBound_div_pow ℓ)

/-- For every fixed `ℓ ≥ 2` and `ε > 0`, eventually `(1 - ε) * d ^ ℓ ≤ maxEdgesDegLineDiam ℓ d`. -/
theorem eventually_one_sub_mul_pow_le_maxEdgesDegLineDiam {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ d : ℕ in atTop, (1 - ε) * (d : ℝ) ^ ℓ ≤ (maxEdgesDegLineDiam ℓ d : ℝ) := by
  filter_upwards [eventually_ge_atTop (3 ^ (2 * (ℓ - 1))),
    (tendsto_card_edgeFinset_bipartiteHalvedFlagGraph_degreePrimeParam_div_pow hℓ).eventually
      (Ici_mem_nhds (by linarith : 1 - ε < 1))] with d hd hge
  change 1 - ε ≤ _ at hge; simp only [hd, ↓reduceDIte] at hge
  refine ((le_div_iff₀ (pow_pos (Nat.cast_pos.mpr
    (lt_of_lt_of_le (Nat.pow_pos (by decide)) hd)) ℓ)).mp hge).trans ?_
  exact_mod_cast card_edgeFinset_le_maxEdgesDegLineDiam _
    (maxDegree_bipartiteHalvedFlagGraph_degreePrimeParam_le hℓ hd)
    (ediam_lineGraph_bipartiteHalvedFlagGraph_degreePrimeParam_le hℓ hd)

/-- For every fixed `ℓ ≥ 2` and `ε > 0`, eventually `(1 - ε) * d ^ ℓ ≤ lineDiamEdgeBound ℓ d`. -/
theorem eventually_one_sub_mul_pow_le_lineDiamEdgeBound {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ d : ℕ in atTop, (1 - ε) * (d : ℝ) ^ ℓ ≤ (lineDiamEdgeBound ℓ d : ℝ) :=
  (eventually_one_sub_mul_pow_le_maxEdgesDegLineDiam hℓ hε).mono fun d hd ↦
    hd.trans (Nat.cast_le.mpr (lineDiamEdgeBound_def ℓ d ▸ Nat.le_succ _))

end EdgeLimit

/-! ### 6. Concrete Non-Degenerate Intended-Domain Witnesses -/

section ConcreteWitnesses

/-- Concrete witness at `(k, q) = (1, 2)` (Fano-plane parameter): $H_{1, 2}$ has `7` vertices,
diameter `1`, and exact maximum degree `6`. -/
theorem primePowHalvedFlagGraph_one_two_spec :
    let hq2 : IsPrimePow 2 := Nat.prime_two.isPrimePow
    Fintype.card (Module.PrimePowEvenSubflag 1 2 hq2) = 7 ∧
      (primePowHalvedFlagGraph 1 2 hq2).diam = 1 ∧
      (primePowHalvedFlagGraph 1 2 hq2).maxDegree = 6 := by
  intro hq2
  have hcard : Fintype.card (Module.PrimePowEvenSubflag 1 2 hq2) = 7 :=
    (card_primePowEvenSubflag_eq_halvedFlagOrderFormula 1 2 hq2).trans
      QAnalogue.halvedFlagOrderFormula_one_two
  have hdeg_le : (primePowHalvedFlagGraph 1 2 hq2).maxDegree ≤ 6 :=
    (maxDegree_primePowHalvedFlagGraph_le 1 2 hq2).trans_eq QAnalogue.halvedFlagDegBound_one_two
  have hmoore := card_le_mooreBoundOdd_of_ediam_le (primePowHalvedFlagGraph 1 2 hq2) le_rfl
    (ediam_primePowHalvedFlagGraph le_rfl hq2).le
  rw [hcard, mooreBoundOdd_one_right] at hmoore
  exact ⟨hcard, diam_primePowHalvedFlagGraph le_rfl hq2, by omega⟩

/-- Concrete higher-rank witness at `(k, q) = (2, 2)` ($\mathbb{F}_2^5$): $H_{2, 2}$ has `1085`
vertices, diameter `2`, and `33 ≤ maxDegree ∧ maxDegree ≤ 72`. -/
theorem primePowHalvedFlagGraph_two_two_spec :
    let hq2 : IsPrimePow 2 := Nat.prime_two.isPrimePow
    Fintype.card (Module.PrimePowEvenSubflag 2 2 hq2) = 1085 ∧
      (primePowHalvedFlagGraph 2 2 hq2).diam = 2 ∧
      33 ≤ (primePowHalvedFlagGraph 2 2 hq2).maxDegree ∧
      (primePowHalvedFlagGraph 2 2 hq2).maxDegree ≤ 72 := by
  intro hq2
  have hcard : Fintype.card (Module.PrimePowEvenSubflag 2 2 hq2) = 1085 :=
    (card_primePowEvenSubflag_eq_halvedFlagOrderFormula 2 2 hq2).trans
      QAnalogue.halvedFlagOrderFormula_two_two
  have hdeg_le : (primePowHalvedFlagGraph 2 2 hq2).maxDegree ≤ 72 :=
    (maxDegree_primePowHalvedFlagGraph_le 2 2 hq2).trans_eq QAnalogue.halvedFlagDegBound_two_two
  have hmoore : 1085 ≤ mooreBoundOdd (primePowHalvedFlagGraph 2 2 hq2).maxDegree 2 :=
    hcard ▸ card_le_mooreBoundOdd_of_ediam_le (primePowHalvedFlagGraph 2 2 hq2) le_rfl
      (ediam_primePowHalvedFlagGraph (by decide) hq2).le
  have hdeg_ge : 33 ≤ (primePowHalvedFlagGraph 2 2 hq2).maxDegree := by
    by_contra! hlt
    set Δ := (primePowHalvedFlagGraph 2 2 hq2).maxDegree
    have h3 : Δ * (Δ - 1) ≤ 32 * 31 := Nat.mul_le_mul (by omega) (by omega)
    rw [mooreBoundOdd_succ, mooreBoundOdd_one_right, pow_one] at hmoore; omega
  exact ⟨hcard, diam_primePowHalvedFlagGraph (by decide) hq2, hdeg_ge, hdeg_le⟩

/-- Concrete bipartite edge witness at `(k, q) = (2, 2)` (`ℓ = 3 ≥ 2`). -/
theorem bipartiteHalvedFlagGraph_two_two_spec :
    let hq2 : IsPrimePow 2 := Nat.prime_two.isPrimePow
    (bipartiteHalvedFlagGraph 2 2 hq2).IsBipartite ∧
      (bipartiteHalvedFlagGraph 2 2 hq2).maxDegree ≤ 73 ∧
      (bipartiteHalvedFlagGraph 2 2 hq2).lineGraph.diam ≤ 3 ∧
      36890 ≤ #(bipartiteHalvedFlagGraph 2 2 hq2).edgeFinset := by
  intro hq2; obtain ⟨_, _, hdeg_ge, hdeg_le⟩ := primePowHalvedFlagGraph_two_two_spec
  refine ⟨isBipartite_bipartiteHalvedFlagGraph 2 2 hq2, ?_,
    diam_lineGraph_bipartiteHalvedFlagGraph_le (by decide) hq2, ?_⟩
  · rw [maxDegree_bipartiteHalvedFlagGraph]; omega
  · rw [card_edgeFinset_bipartiteHalvedFlagGraph 2 2 hq2,
      QAnalogue.halvedFlagOrderFormula_two_two]; omega

end ConcreteWitnesses

end SimpleGraph

end Papers.arxiv_2608_03965
