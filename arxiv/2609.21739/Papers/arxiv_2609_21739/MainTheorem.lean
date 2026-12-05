module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihir Neve, Alexey Pokrovskiy, Andrey
   Shapiro, "Range of Clique Counts in Graphs", arXiv:2609.21739,
   https://arxiv.org/abs/2609.21739. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21739.BaseGraphCount
public import Papers.arxiv_2609_21739.ErdosErne
public import Papers.arxiv_2609_21739.Intervals

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorem: Asymptotic Lower Bound on the Range of Clique Counts

This module formalizes Section 4 and the main theorems of *Range of Clique Counts in Graphs* by
Neve, Pokrovskiy, and Shapiro (`arXiv:2609.21739`) under standard Lean axioms.

By gluing base graphs $H_{x_i}$ along their shared $m$-clique cores via `familyCliqueSum` and
padding with $n - N$ isolated vertices, we construct $2^{m - 8}$ simple graphs on $n$ vertices
with pairwise distinct clique counts, establishing $|\Gamma(n)| \ge 2^{n - 4 \ln(2) \log_2^3(n)}$
for all sufficiently large $n$.

## Main declarations

* `Papers.arxiv_2609_21739.gluedVertexCount`, `Papers.arxiv_2609_21739.gluedBaseGraph`,
  `Papers.arxiv_2609_21739.constructedGraph`: the $w$-fold clique sum of base graphs along
  `coreCliqueSet` and its $n$-vertex extension with $n - N$ isolated vertices.
* `Papers.arxiv_2609_21739.cliqueCount_constructedGraph`: exact clique count identity
  $\gamma(G_x) = C + x + \sum_{i < w} 2^{1 + a_{i+1}} f_i(x_i)$ on $[1, 2^{a_w}]$.
* `Papers.arxiv_2609_21739.claim_injection`: injectivity of $x \mapsto \gamma(G_x)$ on
  $[1, 2^{a_w}]$ (Claim 4.1.1).
* `Papers.arxiv_2609_21739.exists_injective_cliqueCount_family`: existence of an injective family
  of $n$-vertex graphs indexed by $[1, 2^{m - 8}]$ for sufficiently large $n$ (Theorem 4.1).
* `Papers.arxiv_2609_21739.eventually_two_rpow_le_card_cliqueCountRange`,
  `Papers.arxiv_2609_21739.eventually_two_rpow_le_ncard_cliqueCountRange`: main lower bound
  $|\Gamma(n)| \ge 2^{n - 4 \ln(2) \log_2^3(n)}$ for sufficiently large $n$ (Theorem 1.2).
* `Papers.arxiv_2609_21739.eventually_erdos_erne_bounds`,
  `Papers.arxiv_2609_21739.eventually_logb_card_cliqueCountRange_between`: combined Erdős–Erné
  bounds $2^{n - 6 n^{5/6}} \le |\Gamma(n)| = o(2^{n - 0.4 \log_2 n})$ (Theorem 1.1) and the
  two-sided logarithmic inequality $n - 4 \ln(2) \log_2^3(n) \le \log_2 |\Gamma(n)| \le
  n - 0.4 \log_2(n)$ (Section 5).

## Source correspondence

* Section 1 (Introduction, lines 108–120): Theorems 1.1 (`thm:erdos_erne`) and 1.2 (`thm:main`).
* Section 4 (Proof of Theorem `thm:main`, lines 348–437): Theorem 4.1, equation `(eqTH1)`,
  clique sum $H_x$ and $n$-vertex graph $G_x$, and Claim 4.1.1 (`clm:injection`).
* Section 5 (Concluding Remarks, line 441): two-sided logarithmic bounds on $\log_2 |\Gamma(n)|$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21739

open scoped Finset

/-! ### 1. Clique Sum of Base Graphs and $n$-Vertex Extension -/

/-- Total vertex count $N = m + 2 \sum_{i < w} \ell_i$ of the $w$-fold clique sum of the base
graphs for $m = \mathrm{coreCliqueSize}(n)$. -/
noncomputable def gluedVertexCount (n : ℕ) : ℕ :=
  let m := coreCliqueSize n
  m + 2 * ∑ i ∈ Finset.range (numIntervals m), maxStepExp m (intervalSeq m i)

lemma gluedVertexCount_def (n : ℕ) :
    gluedVertexCount n =
      coreCliqueSize n +
        2 * ∑ i ∈ Finset.range (numIntervals (coreCliqueSize n)),
          maxStepExp (coreCliqueSize n) (intervalSeq (coreCliqueSize n) i) := by
  rfl

private theorem stepAdmissible (n : ℕ)
    (i : Fin (numIntervals (coreCliqueSize n))) :
    intervalSeq (coreCliqueSize n) i.1 +
      (maxStepExp (coreCliqueSize n) (intervalSeq (coreCliqueSize n) i.1) + 3) *
        2 ^ maxStepExp (coreCliqueSize n) (intervalSeq (coreCliqueSize n) i.1) ≤
      coreCliqueSize n :=
  maxStepExp_spec (eight_le_coreCliqueSize n)
    (intervalSeq_le_sub_eight_of_lt (eight_le_coreCliqueSize n) i.2)

private theorem one_le_stepExp (n : ℕ)
    (i : Fin (numIntervals (coreCliqueSize n))) :
    1 ≤ maxStepExp (coreCliqueSize n) (intervalSeq (coreCliqueSize n) i.1) :=
  one_le_maxStepExp (eight_le_coreCliqueSize n)
    (intervalSeq_le_sub_eight_of_lt (eight_le_coreCliqueSize n) i.2)

private noncomputable def summandGraph (n x : ℕ)
    (i : Fin (numIntervals (coreCliqueSize n))) :
    SimpleGraph
      (Fin (coreCliqueSize n +
        2 * maxStepExp (coreCliqueSize n) (intervalSeq (coreCliqueSize n) i.1))) :=
  baseGraph (intervalSeq (coreCliqueSize n) i.1)
    (maxStepExp (coreCliqueSize n) (intervalSeq (coreCliqueSize n) i.1))
    (coreCliqueSize n) (stepAdmissible n i) (mixedRadixCoord (coreCliqueSize n) x i.1)

/-- The designated $m$-clique $M_0^i$ inside the $i$-th base-graph summand. -/
noncomputable abbrev summandCoreSet (n : ℕ)
    (i : Fin (numIntervals (coreCliqueSize n))) :
    Set (Fin (coreCliqueSize n +
      2 * maxStepExp (coreCliqueSize n) (intervalSeq (coreCliqueSize n) i.1))) :=
  coreCliqueSet (coreCliqueSize n)
    (maxStepExp (coreCliqueSize n) (intervalSeq (coreCliqueSize n) i.1))

/-- The $w$-fold clique sum $H_x$ of the base graphs $H_{x_0}, \dots, H_{x_{w-1}}$ along their
shared $m$-clique cores `coreCliqueSet`. -/
noncomputable def gluedBaseGraph (n x : ℕ) :
    SimpleGraph (FamilyCliqueSumVertex (coreCliqueSize n) (summandCoreSet n)) :=
  familyCliqueSum
    (fun i ↦ baseGraph_isClique_core (intervalSeq (coreCliqueSize n) i.1)
      (maxStepExp (coreCliqueSize n) (intervalSeq (coreCliqueSize n) i.1))
      (coreCliqueSize n) (stepAdmissible n i) (mixedRadixCoord (coreCliqueSize n) x i.1))
    (fun i ↦ coreCliqueEquiv (coreCliqueSize n)
      (maxStepExp (coreCliqueSize n) (intervalSeq (coreCliqueSize n) i.1)))

/-- `Nat.card` of the vertex set of `gluedBaseGraph n x` equals `gluedVertexCount n`. -/
theorem natCard_gluedBaseGraph_vertex (n : ℕ) :
    Nat.card (FamilyCliqueSumVertex (coreCliqueSize n) (summandCoreSet n)) =
      gluedVertexCount n := by
  rw [natCard_familyCliqueSumVertex_eq_add_sum
    (fun i ↦ coreCliqueEquiv (coreCliqueSize n)
      (maxStepExp (coreCliqueSize n) (intervalSeq (coreCliqueSize n) i.1)))
    (fun i ↦ Fintype.card_fin _), gluedVertexCount_def]
  congr 1
  rw [← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range
      (fun i ↦ maxStepExp (coreCliqueSize n) (intervalSeq (coreCliqueSize n) i))]

/-- Exact clique count identity for `gluedBaseGraph n x` on $x \in [1, 2^{a_w}]$:
$\gamma(H_x) + (w - 1) 2^m = \sum_{i < w} C_i + (x - 1) + \sum_{i < w} 2^{1 + a_{i+1}} f_i(x_i)$. -/
theorem cliqueCount_gluedBaseGraph {n x : ℕ}
    (hx : x ∈ Set.Icc 1 (2 ^ intervalSeq (coreCliqueSize n) (numIntervals (coreCliqueSize n)))) :
    cliqueCount (gluedBaseGraph n x) +
        (numIntervals (coreCliqueSize n) - 1) * 2 ^ coreCliqueSize n =
      (∑ i ∈ Finset.range (numIntervals (coreCliqueSize n)),
        baseGraphConst (intervalSeq (coreCliqueSize n) i)
          (maxStepExp (coreCliqueSize n) (intervalSeq (coreCliqueSize n) i))
          (coreCliqueSize n)) +
      (x - 1) +
      ∑ i ∈ Finset.range (numIntervals (coreCliqueSize n)),
        2 ^ (1 + intervalSeq (coreCliqueSize n) (i + 1)) *
          baseGraphCarry
            (maxStepExp (coreCliqueSize n) (intervalSeq (coreCliqueSize n) i))
            (mixedRadixCoord (coreCliqueSize n) x i) := by
  set m := coreCliqueSize n
  set w := numIntervals m
  have hw_pos : 0 < w := one_le_numIntervals (eight_le_coreCliqueSize n)
  rw [gluedBaseGraph, cliqueCount_familyCliqueSum hw_pos]
  have hterm : ∀ i : Fin w,
      cliqueCount (summandGraph n x i) =
        baseGraphConst (intervalSeq m i.1) (maxStepExp m (intervalSeq m i.1)) m +
          2 ^ intervalSeq m i.1 * (mixedRadixCoord m x i.1 - 1) +
          2 ^ (1 + intervalSeq m (i.1 + 1)) *
            baseGraphCarry (maxStepExp m (intervalSeq m i.1)) (mixedRadixCoord m x i.1) := by
    intro i
    rw [summandGraph, cliqueCount_baseGraph (one_le_stepExp n i) (stepAdmissible n i)
      (mixedRadixCoord_mem_Icc m x i.1)]
    have hexp : intervalSeq m i.1 + 2 ^ maxStepExp m (intervalSeq m i.1) + 1 =
        1 + intervalSeq m (i.1 + 1) := by
      rw [intervalSeq_succ]
      ring
    rw [hexp]
  change ∑ i : Fin w, cliqueCount (summandGraph n x i) = _
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Fin.sum_univ_eq_sum_range
      (fun i ↦ baseGraphConst (intervalSeq m i) (maxStepExp m (intervalSeq m i)) m),
    Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ intervalSeq m i * (mixedRadixCoord m x i - 1)),
    Fin.sum_univ_eq_sum_range
      (fun i ↦ 2 ^ (1 + intervalSeq m (i + 1)) *
        baseGraphCarry (maxStepExp m (intervalSeq m i)) (mixedRadixCoord m x i)),
    ← sub_one_eq_sum_mixedRadixCoord hx]

private noncomputable def transportSimpleGraph {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) :
    SimpleGraph W :=
  SimpleGraph.comap e.symm G

private def transportSimpleGraphIso {V W : Type*} (e : V ≃ W) (G : SimpleGraph V) :
    G ≃g transportSimpleGraph e G where
  toEquiv := e
  map_rel_iff' := by simp [transportSimpleGraph]

/-- The $n$-vertex graph $G_x$ obtained by adding $n - N$ isolated vertices to `gluedBaseGraph n x`
when $N = \mathrm{gluedVertexCount}(n) \le n$ (and `⊥` otherwise). -/
noncomputable def constructedGraph (n x : ℕ) : SimpleGraph (Fin n) := by
  classical
  exact if hN : gluedVertexCount n ≤ n then
    let _ : Fintype (FamilyCliqueSumVertex (coreCliqueSize n) (summandCoreSet n)) :=
      Fintype.ofFinite _
    have hcard : Fintype.card
        (FamilyCliqueSumVertex (coreCliqueSize n) (summandCoreSet n) ⊕
          Fin (n - gluedVertexCount n)) = n := by
      rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, natCard_gluedBaseGraph_vertex,
        Fintype.card_fin]
      omega
    transportSimpleGraph (Fintype.equivFinOfCardEq hcard)
      (gluedBaseGraph n x ⊕g (⊥ : SimpleGraph (Fin (n - gluedVertexCount n))))
  else ⊥

/-- Additive constant $C$ in the clique-count formula $\gamma(G_x) = C + x + \sum_{i < w}
2^{1 + a_{i+1}} f_i(x_i)$. -/
noncomputable def constructedGraphConst (n : ℕ) : ℕ :=
  let m := coreCliqueSize n
  let w := numIntervals m
  (∑ i ∈ Finset.range w,
      baseGraphConst (intervalSeq m i) (maxStepExp m (intervalSeq m i)) m) -
    (w - 1) * 2 ^ m + (n - gluedVertexCount n) - 1

/-- **Exact Clique Count of $G_x$**: whenever $\mathrm{gluedVertexCount}(n) \le n$ and
$x \in [1, 2^{a_w}]$,
$\gamma(G_x) = C + x + \sum_{i < w} 2^{1 + a_{i+1}} f_i(x_i)$. -/
theorem cliqueCount_constructedGraph {n x : ℕ} (hN : gluedVertexCount n ≤ n)
    (hx : x ∈ Set.Icc 1 (2 ^ intervalSeq (coreCliqueSize n) (numIntervals (coreCliqueSize n)))) :
    cliqueCount (constructedGraph n x) =
      constructedGraphConst n + x +
        ∑ i ∈ Finset.range (numIntervals (coreCliqueSize n)),
          2 ^ (1 + intervalSeq (coreCliqueSize n) (i + 1)) *
            baseGraphCarry
              (maxStepExp (coreCliqueSize n) (intervalSeq (coreCliqueSize n) i))
              (mixedRadixCoord (coreCliqueSize n) x i) := by
  classical
  set m := coreCliqueSize n
  set w := numIntervals m
  have hw_pos : 1 ≤ w := one_le_numIntervals (eight_le_coreCliqueSize n)
  have hG : cliqueCount (constructedGraph n x) =
      cliqueCount (gluedBaseGraph n x) + (n - gluedVertexCount n) := by
    simp only [constructedGraph, hN, ↓reduceDIte]
    let _ : Fintype (FamilyCliqueSumVertex m (summandCoreSet n)) := Fintype.ofFinite _
    have hcard : Fintype.card
        (FamilyCliqueSumVertex m (summandCoreSet n) ⊕ Fin (n - gluedVertexCount n)) = n := by
      rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, natCard_gluedBaseGraph_vertex,
        Fintype.card_fin]
      omega
    rw [← cliqueCount_congr (transportSimpleGraphIso (Fintype.equivFinOfCardEq hcard) _),
      cliqueCount_sum_bot, Fintype.card_fin]
  have hsum_ge : w * 2 ^ m ≤
      ∑ i ∈ Finset.range w,
        baseGraphConst (intervalSeq m i) (maxStepExp m (intervalSeq m i)) m := by
    calc
      w * 2 ^ m = ∑ _i ∈ Finset.range w, 2 ^ m := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range w,
            baseGraphConst (intervalSeq m i) (maxStepExp m (intervalSeq m i)) m := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [baseGraphConst_def]
          exact Nat.le_add_right _ _
  have hw_mul : (w - 1) * 2 ^ m + 2 ^ m = w * 2 ^ m := by
    calc
      (w - 1) * 2 ^ m + 2 ^ m = ((w - 1) + 1) * 2 ^ m := by ring
      _ = w * 2 ^ m := by rw [Nat.sub_add_cancel hw_pos]
  have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hx1 : 1 ≤ x := hx.1
  have hbase := cliqueCount_gluedBaseGraph hx
  rw [hG, constructedGraphConst]
  dsimp only [m, w] at hbase hsum_ge hw_mul h2m_pos ⊢
  omega

/-! ### 2. Claim 4.1.1, Theorem 4.1, and Main Asymptotic Bounds -/

/-- **Claim 4.1.1 (`clm:injection`)**: whenever $\mathrm{gluedVertexCount}(n) \le n$, the clique
count map $x \mapsto \gamma(G_x)$ is injective on $[1, 2^{a_w}]$. -/
theorem claim_injection {n x y : ℕ} (hN : gluedVertexCount n ≤ n)
    (hx : x ∈ Set.Icc 1 (2 ^ intervalSeq (coreCliqueSize n) (numIntervals (coreCliqueSize n))))
    (hy : y ∈ Set.Icc 1 (2 ^ intervalSeq (coreCliqueSize n) (numIntervals (coreCliqueSize n))))
    (hxy : x ≠ y) :
    cliqueCount (constructedGraph n x) ≠ cliqueCount (constructedGraph n y) := by
  rw [cliqueCount_constructedGraph hN hx, cliqueCount_constructedGraph hN hy]
  have hsep := weighted_sum_mixedRadixCoord_ne hx hy hxy
    (fun i xi ↦
      baseGraphCarry (maxStepExp (coreCliqueSize n) (intervalSeq (coreCliqueSize n) i)) xi)
  omega

/-- **Theorem 4.1**: for all sufficiently large $n$, setting $m = n - \lfloor 4 \ln(2) \log_2^3(n)
\rfloor + 8$, there exists a family of $n$-vertex simple graphs $G_x$ indexed by
$x \in [1, 2^{m - 8}]$ with pairwise distinct clique counts. -/
theorem exists_injective_cliqueCount_family :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ G : ℕ → SimpleGraph (Fin n),
        Set.InjOn (fun x ↦ cliqueCount (G x)) (Set.Icc 1 (2 ^ (coreCliqueSize n - 8))) := by
  filter_upwards [eventually_vertexCount_le] with n hn
  have hN : gluedVertexCount n ≤ n := hn.2.2
  refine ⟨constructedGraph n, fun x hx y hy hxy ↦ ?_⟩
  by_contra hne
  have hsub : Set.Icc 1 (2 ^ (coreCliqueSize n - 8)) ⊆
      Set.Icc 1 (2 ^ intervalSeq (coreCliqueSize n) (numIntervals (coreCliqueSize n))) := by
    refine Set.Icc_subset_Icc_right ?_
    exact Nat.pow_le_pow_right (by decide)
      (sub_eight_lt_intervalSeq_numIntervals (eight_le_coreCliqueSize n)).le
  exact claim_injection hN (hsub hx) (hsub hy) hne hxy

/-- **Theorem 1.2 (`thm:main`, `Nat.card` form)**: for all sufficiently large $n$, the number of
distinct clique counts attainable by $n$-vertex simple graphs satisfies
$|\Gamma(n)| \ge 2^{n - 4 \ln(2) \log_2^3(n)}$. -/
theorem eventually_two_rpow_le_card_cliqueCountRange :
    ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) ^ ((n : ℝ) - 4 * Real.log 2 * (Real.logb 2 (n : ℝ)) ^ 3) ≤
        (Nat.card (cliqueCountRange n) : ℝ) := by
  filter_upwards [exists_injective_cliqueCount_family,
    eventually_two_rpow_le_two_pow_coreCliqueSize] with n ⟨G, hG⟩ hpow
  set m := coreCliqueSize n
  let Gsub : ↥(Set.Icc 1 (2 ^ (m - 8))) → SimpleGraph (Fin n) := fun x ↦ G x.1
  have hinj : Function.Injective (fun x ↦ cliqueCount (Gsub x)) :=
    fun x y hxy ↦ Subtype.ext (hG x.2 y.2 hxy)
  have hcard_le := card_le_natCard_cliqueCountRange_of_injective Gsub hinj
  have hcard_dom : Nat.card ↥(Set.Icc 1 (2 ^ (m - 8))) = 2 ^ (m - 8) := by
    have hfin : Fintype.card ↥(Set.Icc 1 (2 ^ (m - 8))) = #(Finset.Icc 1 (2 ^ (m - 8))) :=
      Fintype.card_ofFinset (Finset.Icc 1 (2 ^ (m - 8))) fun _ ↦ Finset.mem_Icc
    have hpow1 : 1 ≤ 2 ^ (m - 8) := Nat.one_le_two_pow
    rw [Nat.card_eq_fintype_card, hfin, Nat.card_Icc]
    omega
  rw [hcard_dom] at hcard_le
  have hcast : ((2 ^ (m - 8) : ℕ) : ℝ) ≤ (Nat.card (cliqueCountRange n) : ℝ) := by
    exact_mod_cast hcard_le
  exact hpow.trans hcast

/-- **Theorem 1.2 (`thm:main`, `Set.ncard` form)**: for all sufficiently large $n$,
$|\Gamma(n)| \ge 2^{n - 4 \ln(2) \log_2^3(n)}$. -/
theorem eventually_two_rpow_le_ncard_cliqueCountRange :
    ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) ^ ((n : ℝ) - 4 * Real.log 2 * (Real.logb 2 (n : ℝ)) ^ 3) ≤
        ((cliqueCountRange n).ncard : ℝ) := by
  simpa [Set.ncard_def] using eventually_two_rpow_le_card_cliqueCountRange

/-- **Erdős–Erné Lower Bound**: for all sufficiently large $n$,
$|\Gamma(n)| \ge 2^{n - 6 n^{5/6}}$. -/
theorem eventually_two_rpow_sub_six_le_card_cliqueCountRange :
    ∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) ^ ((n : ℝ) - 6 * (n : ℝ) ^ ((5 : ℝ) / 6)) ≤
        (Nat.card (cliqueCountRange n) : ℝ) := by
  filter_upwards [eventually_two_rpow_le_card_cliqueCountRange,
    eventually_four_log_two_logb_cube_le_six_rpow] with n hmain hcomp
  have hrpow : (2 : ℝ) ^ ((n : ℝ) - 6 * (n : ℝ) ^ ((5 : ℝ) / 6)) ≤
      (2 : ℝ) ^ ((n : ℝ) - 4 * Real.log 2 * (Real.logb 2 (n : ℝ)) ^ 3) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact hrpow.trans hmain

/-- **Theorem 1.1 (`thm:erdos_erne`)**: for all sufficiently large $n$,
$2^{n - 6 n^{5/6}} \le |\Gamma(n)|$ and $|\Gamma(n)| = o(2^{n - 0.4 \log_2 n})$. -/
theorem eventually_erdos_erne_bounds :
    (∀ᶠ n : ℕ in Filter.atTop,
      (2 : ℝ) ^ ((n : ℝ) - 6 * (n : ℝ) ^ ((5 : ℝ) / 6)) ≤
        (Nat.card (cliqueCountRange n) : ℝ)) ∧
    ((fun n : ℕ ↦ (Nat.card (cliqueCountRange n) : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) - 0.4 * Real.logb 2 (n : ℝ)))) :=
  ⟨eventually_two_rpow_sub_six_le_card_cliqueCountRange, card_cliqueCountRange_isLittleO⟩

/-- **Concluding Remarks Two-Sided Logarithmic Bound**: for all sufficiently large $n$,
$n - 4 \ln(2) \log_2^3(n) \le \log_2 |\Gamma(n)| \le n - 0.4 \log_2(n)$. -/
theorem eventually_logb_card_cliqueCountRange_between :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) - 4 * Real.log 2 * (Real.logb 2 (n : ℝ)) ^ 3 ≤
        Real.logb 2 (Nat.card (cliqueCountRange n) : ℝ) ∧
      Real.logb 2 (Nat.card (cliqueCountRange n) : ℝ) ≤
        (n : ℝ) - 0.4 * Real.logb 2 (n : ℝ) := by
  filter_upwards [eventually_two_rpow_le_card_cliqueCountRange,
    eventually_logb_card_cliqueCountRange_le] with n hlow hhigh
  refine ⟨?_, hhigh⟩
  calc
    (n : ℝ) - 4 * Real.log 2 * (Real.logb 2 (n : ℝ)) ^ 3
      = Real.logb 2 ((2 : ℝ) ^ ((n : ℝ) - 4 * Real.log 2 * (Real.logb 2 (n : ℝ)) ^ 3)) :=
        (Real.logb_rpow (by norm_num) (by norm_num)).symm
    _ ≤ Real.logb 2 (Nat.card (cliqueCountRange n) : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) hlow

end Papers.arxiv_2609_21739
