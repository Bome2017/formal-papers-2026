module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav Taranchuk, "$K_{2, t+1}$-free
   graphs containing an optimal number of $K_{t, t}$'s", arXiv:2606.02855,
   https://arxiv.org/abs/2606.02855v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02855.CommonNeighbors
public import Papers.arxiv_2606_02855.UpperBound

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

/-!
# Optimal $K_{t, t}$ Copy Counts in $K_{2, t+1}$-Free Graphs and Concluding Remarks

This module completes the formalization of Vladislav Taranchuk,
*"$K_{2, t+1}$-free graphs containing an optimal number of $K_{t, t}$'s"* (`arXiv:2606.02855v1`),
under standard Lean axioms:

1. **Line-pair counting and degenerate-configuration bound in $\Gamma_{t, e}$**: each unordered
   non-adjacent vertex pair $\{v, w\}$ with $v_1 \neq w_1$ deterministically produces an unordered
   pair $\{M(v, w), N(v, w)\}$ of $|F|$-affine lines that either forms an unlabelled copy of
   $K_{|F|, |F|}$ (`Disjoint M N`) or intersects in a single self-algebraically-adjacent vertex
   (`BadLinePairs`, producing $K_{1, |F|-1, |F|-1}$), with at most $2 \binom{|F|}{2} = |F|(|F|-1)$
   valid vertex pairs per line-pair and at most $|K|^2 = |F| |V|$ bad line-pairs.
2. **Main asymptotic theorem**: for any prime power $t$, integer $e > 1$, and
   $n = t^{2e - 1}$, combining the explicit lower bound from `canonicalGammaGraph` with the
   double-counting upper bound yields the finite-$e$ sandwich `thm_main_bounds` and the asymptotic
   evaluations `tendsto_generalizedExtremalNumber_div`, `thm_main_isLittleO`, and `thm_main`:
   $\mathrm{ex}(n, K_{t, t}, K_{2, t+1}) = (1 + o(1)) \frac{n^2}{2 t (t - 1)}$.
3. **Concluding remarks and open conjecture**: monotonicity of $\mathrm{ex}(n, K_{t, t},
   K_{2, t+1})$ extends the prime-power construction to all $n$, yielding
   $(1 - o(1)) \frac{n^2}{2 t^5 (t - 1)} \le \mathrm{ex}(n, K_{t, t}, K_{2, t+1})$, which strictly
   improves upon $\frac{n^2}{4 t^2 t!}$ for every prime power $t > 5$ (sharp at $t = 5$); and
   Conjecture 3.1 (`SimpleGraph.CompleteBipartiteCopyTuranConjecture`) is linked to both the
   prime-power subsequence theorem and its one-sided lower-bound reduction.

## Main declarations

* `Papers.arxiv_2606_02855.IsValidPair`, `Papers.arxiv_2606_02855.two_mul_card_validPairs_eq`,
  `Papers.arxiv_2606_02855.two_mul_card_validPairs_ge`: valid non-adjacent vertex pairs with
  distinct first coordinates and their exact and lower-bound counts.
* `Papers.arxiv_2606_02855.linePairOfSym2`, `Papers.arxiv_2606_02855.linePairOfValidPair`,
  `Papers.arxiv_2606_02855.IsBadLinePair`, `Papers.arxiv_2606_02855.BadLinePairs`,
  `Papers.arxiv_2606_02855.two_mul_copyCount_add_badLinePairs_ge`,
  `Papers.arxiv_2606_02855.card_badLinePairs_le`,
  `Papers.arxiv_2606_02855.copyCount_gammaGraph_ge`: deterministic line-pair map, fiber bound,
  bad-configuration bound $|K|^2$, and general lower bound on $N(K_{|F|, |F|}, \Gamma)$.
* `Papers.arxiv_2606_02855.canonicalGammaGraph_copyCount_ge`,
  `Papers.arxiv_2606_02855.generalizedExtremalNumber_ktt_ge_of_isPrimePow`,
  `Papers.arxiv_2606_02855.thm_main_bounds`,
  `Papers.arxiv_2606_02855.tendsto_generalizedExtremalNumber_div`,
  `Papers.arxiv_2606_02855.thm_main_isLittleO`,
  `Papers.arxiv_2606_02855.thm_main`: Theorem 1.1 in finite-$e$ and asymptotic forms.
* `Papers.arxiv_2606_02855.eventually_le_generalizedExtremalNumber_of_isPrimePow`,
  `Papers.arxiv_2606_02855.exists_tendsto_zero_generalizedExtremalNumber_ge`,
  `Papers.arxiv_2606_02855.leading_coeff_gt_pohoata_tidor_yu`,
  `Papers.arxiv_2606_02855.leading_coeff_lt_pohoata_tidor_yu_five`,
  `Papers.arxiv_2606_02855.completeBipartiteCopyTuranConjectureAt_implies_thm_main`,
  `Papers.arxiv_2606_02855.completeBipartiteCopyTuranConjectureAt_iff_eventually_ge`:
  Section 3 monotonicity bound, constant comparison, and Conjecture 3.1 equivalences.

## Source correspondence

* Section 1, Theorem 1.1 (`\label{T: Main}`, `Turan__1_.tex`, lines 99–104):
  `thm_main_bounds`, `tendsto_generalizedExtremalNumber_div`, `thm_main_isLittleO`, `thm_main`.
* Section 2, Proof of Theorem 1.1 (`Turan__1_.tex`, lines 202–216):
  `IsValidPair`, `two_mul_card_validPairs_ge`, `linePairOfValidPair`, `BadLinePairs`,
  `two_mul_copyCount_add_badLinePairs_ge`, `card_badLinePairs_le`, `copyCount_gammaGraph_ge`,
  `canonicalGammaGraph_copyCount_ge`, `generalizedExtremalNumber_ktt_ge_of_isPrimePow`.
* Section 3, Concluding Remarks (`Turan__1_.tex`, lines 218–236) and Conjecture 3.1
  (`Turan__1_.tex`, lines 232–236):
  `eventually_le_generalizedExtremalNumber_of_isPrimePow`,
  `exists_tendsto_zero_generalizedExtremalNumber_ge`,
  `leading_coeff_gt_pohoata_tidor_yu`, `leading_coeff_lt_pohoata_tidor_yu_five`,
  `eventually_pohoata_tidor_yu_lt_generalizedExtremalNumber`,
  `completeBipartiteCopyTuranConjectureAt_implies_thm_main`,
  `eventually_generalizedExtremalNumber_le_one_add_mul`,
  `completeBipartiteCopyTuranConjectureAt_iff_eventually_ge`,
  `completeBipartiteCopyTuranConjecture_iff_eventually_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_02855

open Polynomial SimpleGraph Finset Filter
open scoped Topology Asymptotics

/-! ### 1. Counting Valid Pairs, Bad Configurations, and $K_{|F|, |F|}$ Copies in $\Gamma$ -/

section ValidPairDefs

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
variable {L : K[X]}

/-- Predicate on unordered vertex pairs `p : Sym2 (Vertex hL)` asserting that `p = s(v, w)` has
distinct first coordinates `v.1 ≠ w.1` and non-adjacent endpoints in `gammaGraph hL`. -/
def IsValidPair (hL : L.IsQLinearized (Nat.card F)) (p : Sym2 (Vertex hL)) : Prop :=
  Sym2.lift ⟨fun v w ↦ v.1 ≠ w.1 ∧ ¬ (gammaGraph hL).Adj v w,
    fun _ _ ↦ propext ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁.symm, fun hadj ↦ h₂ hadj.symm⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨h₁.symm, fun hadj ↦ h₂ hadj.symm⟩⟩⟩ p

/-- Explicit unfolding of `IsValidPair`. -/
theorem isValidPair_def (hL : L.IsQLinearized (Nat.card F)) (p : Sym2 (Vertex hL)) :
    IsValidPair hL p =
      Sym2.lift ⟨fun v w ↦ v.1 ≠ w.1 ∧ ¬ (gammaGraph hL).Adj v w,
        fun _ _ ↦ propext ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁.symm, fun hadj ↦ h₂ hadj.symm⟩,
          fun ⟨h₁, h₂⟩ ↦ ⟨h₁.symm, fun hadj ↦ h₂ hadj.symm⟩⟩⟩ p := by
  rfl

/-- Characterization of `IsValidPair` on an explicit unordered pair `s(v, w)`. -/
@[simp]
theorem isValidPair_mk_iff (hL : L.IsQLinearized (Nat.card F)) (v w : Vertex hL) :
    IsValidPair hL s(v, w) ↔ v.1 ≠ w.1 ∧ ¬ (gammaGraph hL).Adj v w := by
  rfl

/-- Every valid unordered vertex pair is non-diagonal. -/
theorem IsValidPair.not_isDiag {hL : L.IsQLinearized (Nat.card F)} {p : Sym2 (Vertex hL)}
    (hp : IsValidPair hL p) : ¬ p.IsDiag := by
  induction p using Sym2.ind with
  | _ v w =>
    rw [Sym2.mk_isDiag_iff]
    exact fun h ↦ hp.1 (congrArg Prod.fst h)

end ValidPairDefs

section ValidPairCount

variable {F K : Type*} [Field F] [Finite F] [Field K] [Fintype K] [Algebra F K]
variable {L : K[X]}

/-- Exact double count of valid unordered vertex pairs in `gammaGraph hL`. -/
theorem two_mul_card_validPairs_eq (hL : L.IsQLinearized (Nat.card F)) :
    2 * Nat.card {p : Sym2 (Vertex hL) // IsValidPair hL p} =
      Fintype.card (Vertex hL) *
        (Fintype.card (Vertex hL) - Fintype.card (imageSpace hL) - (Fintype.card K - 1)) := by
  classical
  let Ord := {q : Vertex hL × Vertex hL // q.1.1 ≠ q.2.1 ∧ ¬ (gammaGraph hL).Adj q.1 q.2}
  let Unord := {p : Sym2 (Vertex hL) // IsValidPair hL p}
  let π : Ord → Unord := fun q ↦ ⟨s(q.1.1, q.1.2), q.2⟩
  have hfib (p : Unord) : Nat.card {q : Ord // π q = p} = 2 := by
    rcases p with ⟨p, hp⟩
    induction p using Sym2.ind with
    | _ v w =>
      have hvw : v ≠ w := fun h ↦ hp.1 (congrArg Prod.fst h)
      have hp' : w.1 ≠ v.1 ∧ ¬ (gammaGraph hL).Adj w v :=
        ⟨hp.1.symm, fun hadj ↦ hp.2 hadj.symm⟩
      let toFib : Bool → {q : Ord // π q = ⟨s(v, w), hp⟩} := fun b ↦
        if b then ⟨⟨(w, v), hp'⟩, Subtype.ext Sym2.eq_swap⟩
        else ⟨⟨(v, w), hp⟩, rfl⟩
      have hinj : Function.Injective toFib := by
        intro b₁ b₂ h
        cases b₁ <;> cases b₂
        · rfl
        · exact absurd (congrArg (fun x ↦ x.1.1.1) h) hvw
        · exact absurd (congrArg (fun x ↦ x.1.1.1) h).symm hvw
        · rfl
      have hsurj : Function.Surjective toFib := by
        rintro ⟨⟨⟨v', w'⟩, h'⟩, heq⟩
        rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨false, Subtype.ext (Subtype.ext rfl)⟩
        · exact ⟨true, Subtype.ext (Subtype.ext rfl)⟩
      rw [← Nat.card_congr (Equiv.ofBijective toFib ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card,
        Fintype.card_bool]
  have hOrd1 : Nat.card Ord = 2 * Nat.card Unord := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv π), Nat.card_sigma]
    simp only [hfib, sum_const, card_univ, smul_eq_mul, mul_comm, Fintype.card_eq_nat_card]
  let eSigma : Ord ≃ Σ v : Vertex hL, {w : Vertex hL // w.1 ≠ v.1 ∧ ¬ (gammaGraph hL).Adj v w} :=
    { toFun := fun ⟨⟨v, w⟩, hfst, hnadj⟩ ↦ ⟨v, ⟨w, hfst.symm, hnadj⟩⟩
      invFun := fun ⟨v, ⟨w, hfst, hnadj⟩⟩ ↦ ⟨(v, w), hfst.symm, hnadj⟩
      left_inv := fun ⟨⟨_, _⟩, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _, _⟩⟩ ↦ rfl }
  have hOrd2 : Nat.card Ord =
      Fintype.card (Vertex hL) *
        (Fintype.card (Vertex hL) - Fintype.card (imageSpace hL) - (Fintype.card K - 1)) := by
    rw [Nat.card_congr eSigma, Nat.card_sigma]
    simp only [card_fst_ne_and_not_gammaGraph_adj hL, sum_const, card_univ, smul_eq_mul]
  exact hOrd1.symm.trans hOrd2

/-- Lower bound $|V| (|V| - |K| - |R_L|) \le 2 |\mathrm{ValidPairs}|$ on valid vertex pairs. -/
theorem two_mul_card_validPairs_ge (hL : L.IsQLinearized (Nat.card F)) :
    Fintype.card (Vertex hL) *
        (Fintype.card (Vertex hL) - Fintype.card K - Fintype.card (imageSpace hL)) ≤
      2 * Nat.card {p : Sym2 (Vertex hL) // IsValidPair hL p} := by
  rw [two_mul_card_validPairs_eq hL]
  refine Nat.mul_le_mul_left _ ?_
  omega

end ValidPairCount

section GammaCopyLowerBound

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
variable {L : K[X]}

/-- Deterministic map sending any unordered vertex pair `s(v, w)` to the unordered pair
`s(affineLine hL v w, commonAlgNeighborFinset hL v w)`. -/
noncomputable def linePairOfSym2 (hL : L.IsQLinearized (Nat.card F))
    (p : Sym2 (Vertex hL)) : Sym2 (Finset (Vertex hL)) :=
  Sym2.lift ⟨fun v w ↦ s(affineLine hL v w, commonAlgNeighborFinset hL v w),
    fun v w ↦ by dsimp only; rw [affineLine_comm hL v w, commonAlgNeighborFinset_comm hL v w]⟩ p

/-- Explicit unfolding of `linePairOfSym2`. -/
theorem linePairOfSym2_def (hL : L.IsQLinearized (Nat.card F)) (p : Sym2 (Vertex hL)) :
    linePairOfSym2 hL p =
      Sym2.lift ⟨fun v w ↦ s(affineLine hL v w, commonAlgNeighborFinset hL v w),
        fun v w ↦ by
          dsimp only; rw [affineLine_comm hL v w, commonAlgNeighborFinset_comm hL v w]⟩ p := by
  rfl

/-- Evaluation of `linePairOfSym2` on `s(v, w)`. -/
@[simp]
theorem linePairOfSym2_mk (hL : L.IsQLinearized (Nat.card F)) (v w : Vertex hL) :
    linePairOfSym2 hL s(v, w) = s(affineLine hL v w, commonAlgNeighborFinset hL v w) := by
  rfl

/-- Deterministic map from valid unordered vertex pairs to unordered line-pairs `{M, N}`. -/
noncomputable def linePairOfValidPair (hL : L.IsQLinearized (Nat.card F))
    (p : {p : Sym2 (Vertex hL) // IsValidPair hL p}) : Sym2 (Finset (Vertex hL)) :=
  linePairOfSym2 hL p.1

/-- Explicit unfolding of `linePairOfValidPair`. -/
theorem linePairOfValidPair_def (hL : L.IsQLinearized (Nat.card F)) :
    linePairOfValidPair hL = fun p ↦ linePairOfSym2 hL p.1 := by
  rfl

/-- Evaluation of `linePairOfValidPair` in terms of `linePairOfSym2`. -/
@[simp]
theorem linePairOfValidPair_apply (hL : L.IsQLinearized (Nat.card F))
    (p : {p : Sym2 (Vertex hL) // IsValidPair hL p}) :
    linePairOfValidPair hL p = linePairOfSym2 hL p.1 := by
  rfl

/-- Predicate characterizing degenerate unordered line-pairs `B = s(M, N)` arising from a valid
vertex pair whose two $F$-affine lines intersect non-trivially. -/
def IsBadLinePair (hL : L.IsQLinearized (Nat.card F))
    (B : Sym2 (Finset (Vertex hL))) : Prop :=
  ∃ v w : Vertex hL, v.1 ≠ w.1 ∧ ¬ (gammaGraph hL).Adj v w ∧
    ¬ Disjoint (affineLine hL v w) (commonAlgNeighborFinset hL v w) ∧
    B = s(affineLine hL v w, commonAlgNeighborFinset hL v w)

/-- Explicit unfolding of `IsBadLinePair`. -/
theorem isBadLinePair_def (hL : L.IsQLinearized (Nat.card F))
    (B : Sym2 (Finset (Vertex hL))) :
    IsBadLinePair hL B =
      (∃ v w : Vertex hL, v.1 ≠ w.1 ∧ ¬ (gammaGraph hL).Adj v w ∧
        ¬ Disjoint (affineLine hL v w) (commonAlgNeighborFinset hL v w) ∧
        B = s(affineLine hL v w, commonAlgNeighborFinset hL v w)) := by
  rfl

/-- Characterization of `IsBadLinePair`. -/
@[simp]
theorem isBadLinePair_iff (hL : L.IsQLinearized (Nat.card F))
    {B : Sym2 (Finset (Vertex hL))} :
    IsBadLinePair hL B ↔
      ∃ v w : Vertex hL, v.1 ≠ w.1 ∧ ¬ (gammaGraph hL).Adj v w ∧
        ¬ Disjoint (affineLine hL v w) (commonAlgNeighborFinset hL v w) ∧
        B = s(affineLine hL v w, commonAlgNeighborFinset hL v w) := by
  rfl

/-- Subtype of degenerate unordered line-pairs `{M, N}` arising from valid vertex pairs. -/
abbrev BadLinePairs (hL : L.IsQLinearized (Nat.card F)) : Type _ :=
  {B : Sym2 (Finset (Vertex hL)) // IsBadLinePair hL B}

/-- When $\dim_F(\ker L) = 1$, a line-pair is bad iff `#(M ∩ N) = 1` for some valid pair `(v, w)`
generating it. -/
theorem isBadLinePair_iff_card_inter_eq_one (hL : L.IsQLinearized (Nat.card F))
    [DecidableEq (Vertex hL)] (hker : Module.finrank F hL.rootSubmodule = 1)
    {B : Sym2 (Finset (Vertex hL))} :
    IsBadLinePair hL B ↔
      ∃ v w : Vertex hL, v.1 ≠ w.1 ∧ ¬ (gammaGraph hL).Adj v w ∧
        #(affineLine hL v w ∩ commonAlgNeighborFinset hL v w) = 1 ∧
        B = s(affineLine hL v w, commonAlgNeighborFinset hL v w) := by
  rw [isBadLinePair_iff]
  refine exists_congr fun v ↦ exists_congr fun w ↦ and_congr_right fun hfst ↦
    and_congr_right fun hnadj ↦ and_congr_left fun _ ↦ ?_
  rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
  rcases card_inter_affineLine_commonAlgNeighborFinset_eq_zero_or_one hL hker hnadj hfst with h | h
  · omega
  · omega

/-- Every bad line-pair witnesses a copy of $K_{1, |F|-1, |F|-1}$ in `gammaGraph hL` when
$\dim_F(\ker L) = 1$. -/
theorem completeTripartiteGraph_isContained_of_isBadLinePair (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) (B : BadLinePairs hL) :
    completeTripartiteGraph 1 (Fintype.card F - 1) (Fintype.card F - 1) ⊑ gammaGraph hL := by
  classical
  rcases (isBadLinePair_iff_card_inter_eq_one hL hker).mp B.2 with ⟨v, w, hfst, hnadj, h1, _⟩
  exact completeTripartiteGraph_isContained_of_card_inter_eq_one hL hker hnadj hfst h1

/-- Every valid vertex pair maps under `linePairOfValidPair` to either an unlabelled
$K_{|F|, |F|}$ copy (`IsCompleteBipartitePair`) or a bad line-pair (`IsBadLinePair`). -/
theorem linePairOfValidPair_good_or_bad (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1)
    (p : {p : Sym2 (Vertex hL) // IsValidPair hL p}) :
    (gammaGraph hL).IsCompleteBipartitePair (Fintype.card F) (linePairOfValidPair hL p) ∨
      IsBadLinePair hL (linePairOfValidPair hL p) := by
  rcases p with ⟨p, hp⟩
  induction p using Sym2.ind with
  | _ v w =>
    rcases hp with ⟨hfst, hnadj⟩
    by_cases hdisj : Disjoint (affineLine hL v w) (commonAlgNeighborFinset hL v w)
    · exact .inl ((isCompleteBipartitePair_mk_iff _ _ _ _).mpr
        (isCompleteBipartiteSubgraphWith_of_disjoint hL hker hfst hdisj))
    · exact .inr ⟨v, w, hfst, hnadj, hdisj, rfl⟩

/-- No unordered line-pair can be simultaneously a disjoint $K_{|F|, |F|}$ pair and a bad
intersecting line-pair. -/
theorem not_isCompleteBipartitePair_and_isBadLinePair (hL : L.IsQLinearized (Nat.card F))
    {B : Sym2 (Finset (Vertex hL))} :
    ¬ ((gammaGraph hL).IsCompleteBipartitePair (Fintype.card F) B ∧ IsBadLinePair hL B) := by
  rintro ⟨hgood, v, w, _, _, hndisj, rfl⟩
  rw [isCompleteBipartitePair_mk_iff, isCompleteBipartiteSubgraphWith_iff] at hgood
  exact hndisj hgood.2.2.1

private lemma card_parts_of_good_or_bad (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) {B : Sym2 (Finset (Vertex hL))}
    (hB : (gammaGraph hL).IsCompleteBipartitePair (Fintype.card F) B ∨ IsBadLinePair hL B) :
    ∀ S ∈ B, #S = Fintype.card F := by
  rcases hB with hgood | ⟨v, w, hfst, _, _, rfl⟩
  · induction B using Sym2.ind with
    | _ M N =>
      rw [isCompleteBipartitePair_mk_iff, isCompleteBipartiteSubgraphWith_iff] at hgood
      intro S hS
      rcases Sym2.mem_iff.mp hS with rfl | rfl
      · exact hgood.1
      · exact hgood.2.1
  · have hvw : v ≠ w := fun h ↦ hfst (congrArg Prod.fst h)
    intro S hS
    rcases Sym2.mem_iff.mp hS with rfl | rfl
    · exact card_affineLine_of_ne hL hvw
    · exact card_commonAlgNeighborFinset hL hker hfst

/-- Fiber bound: any unordered pair `B` of $|F|$-element vertex sets has at most
`2 * (Fintype.card F).choose 2` valid vertex pairs mapping to `B` under `linePairOfValidPair`. -/
theorem card_preimage_linePairOfValidPair_le (hL : L.IsQLinearized (Nat.card F))
    {B : Sym2 (Finset (Vertex hL))} (hB : ∀ S ∈ B, #S = Fintype.card F) :
    Nat.card {p : {p : Sym2 (Vertex hL) // IsValidPair hL p} // linePairOfValidPair hL p = B} ≤
      2 * (Fintype.card F).choose 2 := by
  let toSub : {p : {p : Sym2 (Vertex hL) // IsValidPair hL p} // linePairOfValidPair hL p = B} →
      {q : Sym2 (Vertex hL) // ¬ q.IsDiag ∧ ∃ S ∈ B, ∀ u ∈ q, u ∈ S} :=
    fun ⟨⟨q, hq⟩, heq⟩ ↦
      ⟨q, hq.not_isDiag, by
        induction q using Sym2.ind with
        | _ v w =>
          refine ⟨affineLine hL v w, ?_, fun u hu ↦ mem_affineLine_of_mem_sym2 hL hu⟩
          rw [← heq]
          exact Sym2.mem_mk_left _ _⟩
  have hinj : Function.Injective toSub := by
    rintro ⟨⟨q₁, _⟩, _⟩ ⟨⟨q₂, _⟩, _⟩ h
    have hq : q₁ = q₂ := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext hq)
  exact (Nat.card_le_card_of_injective toSub hinj).trans (card_sym2_sub_parts_le hB)

private lemma two_mul_choose_two_nat (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right, mul_comm]
  exact Nat.div_mul_cancel (Nat.even_mul_pred_self m).two_dvd

/-- Line-pair double-counting inequality in `gammaGraph hL`: valid unordered vertex pairs are
bounded by `|F| * (|F| - 1)` times the sum of $K_{|F|, |F|}$ copies and bad line-pairs. -/
theorem card_validPairs_le_mul_copyCount_add_badLinePairs (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) :
    Nat.card {p : Sym2 (Vertex hL) // IsValidPair hL p} ≤
      Fintype.card F * (Fintype.card F - 1) *
        ((gammaGraph hL).copyCount
            (completeBipartiteGraph (Fin (Fintype.card F)) (Fin (Fintype.card F))) +
          Nat.card (BadLinePairs hL)) := by
  classical
  let Valid := {p : Sym2 (Vertex hL) // IsValidPair hL p}
  let GoodOrBad := {B : Sym2 (Finset (Vertex hL)) //
    (gammaGraph hL).IsCompleteBipartitePair (Fintype.card F) B ∨ IsBadLinePair hL B}
  let φ : Valid → GoodOrBad := fun p ↦
    ⟨linePairOfValidPair hL p, linePairOfValidPair_good_or_bad hL hker p⟩
  have hfib_le (b : GoodOrBad) :
      Nat.card {p : Valid // φ p = b} ≤ Fintype.card F * (Fintype.card F - 1) := by
    have heq : Nat.card {p : Valid // φ p = b} =
        Nat.card {p : Valid // linePairOfValidPair hL p = b.1} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
        ⟨congrArg Subtype.val, fun h ↦ Subtype.ext h⟩)
    rw [heq, ← two_mul_choose_two_nat (Fintype.card F)]
    exact card_preimage_linePairOfValidPair_le hL (card_parts_of_good_or_bad hL hker b.2)
  have hValid : Nat.card Valid ≤
      Fintype.card F * (Fintype.card F - 1) * Nat.card GoodOrBad := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv φ), Nat.card_sigma]
    calc
      (∑ b : GoodOrBad, Nat.card {p : Valid // φ p = b}) ≤
          ∑ _ : GoodOrBad, Fintype.card F * (Fintype.card F - 1) :=
        Finset.sum_le_sum fun b _ ↦ hfib_le b
      _ = Fintype.card F * (Fintype.card F - 1) * Nat.card GoodOrBad := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm,
          ← Nat.card_eq_fintype_card (α := GoodOrBad)]
  let eSplit : GoodOrBad ≃
      {B : Sym2 (Finset (Vertex hL)) //
        (gammaGraph hL).IsCompleteBipartitePair (Fintype.card F) B} ⊕
      BadLinePairs hL :=
    { toFun := fun ⟨B, hB⟩ ↦
        if hg : (gammaGraph hL).IsCompleteBipartitePair (Fintype.card F) B
        then .inl ⟨B, hg⟩
        else .inr ⟨B, hB.resolve_left hg⟩
      invFun := Sum.elim (fun ⟨B, hg⟩ ↦ ⟨B, .inl hg⟩) (fun ⟨B, hb⟩ ↦ ⟨B, .inr hb⟩)
      left_inv := fun ⟨B, hB⟩ ↦ by dsimp only; split_ifs <;> rfl
      right_inv := by
        rintro (⟨B, hg⟩ | ⟨B, hb⟩)
        · simp [hg]
        · have hng : ¬ (gammaGraph hL).IsCompleteBipartitePair (Fintype.card F) B :=
            fun hg ↦ not_isCompleteBipartitePair_and_isBadLinePair hL ⟨hg, hb⟩
          simp [hng] }
  have ht1 : 1 ≤ Fintype.card F := Nat.one_le_of_lt Fintype.one_lt_card
  have hGoodOrBad : Nat.card GoodOrBad =
      (gammaGraph hL).copyCount
          (completeBipartiteGraph (Fin (Fintype.card F)) (Fin (Fintype.card F))) +
        Nat.card (BadLinePairs hL) := by
    rw [Nat.card_congr eSplit, Nat.card_sum,
      ← copyCount_completeBipartiteGraph_self_eq (gammaGraph hL) ht1]
  rwa [hGoodOrBad] at hValid

/-- Cleared-denominator lower bound on `copyCount K_{|F|, |F|} + Nat.card (BadLinePairs hL)`. -/
theorem two_mul_copyCount_add_badLinePairs_ge (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) :
    Fintype.card (Vertex hL) *
        (Fintype.card (Vertex hL) - Fintype.card K - Fintype.card (imageSpace hL)) ≤
      2 * Fintype.card F * (Fintype.card F - 1) *
        ((gammaGraph hL).copyCount
            (completeBipartiteGraph (Fin (Fintype.card F)) (Fin (Fintype.card F))) +
          Nat.card (BadLinePairs hL)) := by
  refine (two_mul_card_validPairs_ge hL).trans ?_
  have h := Nat.mul_le_mul_left 2 (card_validPairs_le_mul_copyCount_add_badLinePairs hL hker)
  simpa only [mul_assoc] using h

/-- Upper bound `Nat.card (BadLinePairs hL) ≤ |K| * |K|` obtained by recovering each bad
line-pair from its self-algebraically-adjacent intersection vertex `z` and a neighbor `v`. -/
theorem card_badLinePairs_le (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) :
    Nat.card (BadLinePairs hL) ≤ Fintype.card K * Fintype.card K := by
  let P := {q : Vertex hL × Vertex hL // AlgAdj hL q.1 q.1 ∧ (gammaGraph hL).Adj q.1 q.2}
  have hex (b : BadLinePairs hL) :
      ∃ q : P, s(affineLine hL q.1.1 q.1.2, commonAlgNeighborFinset hL q.1.1 q.1.2) = b.1 := by
    rcases b with ⟨B, v, w, hfst, hnadj, hndisj, rfl⟩
    obtain ⟨z, hz, hadj, _, heq⟩ :=
      exists_self_algAdj_recovery_of_not_disjoint hL hker hnadj hfst hndisj
    exact ⟨⟨(z, v), hz, hadj⟩, heq.symm⟩
  let sec : BadLinePairs hL → P := fun b ↦ (hex b).choose
  have hsec_inj : Function.Injective sec := by
    intro b₁ b₂ h
    have h₁ := (hex b₁).choose_spec
    have h₂ := (hex b₂).choose_spec
    change s(affineLine hL (sec b₁).1.1 (sec b₁).1.2,
      commonAlgNeighborFinset hL (sec b₁).1.1 (sec b₁).1.2) = b₁.1 at h₁
    rw [h] at h₁
    exact Subtype.ext (h₁.symm.trans h₂)
  exact (Nat.card_le_card_of_injective sec hsec_inj).trans
    (card_self_algAdj_and_gammaGraph_adj_le hL)

/-- Cleared-denominator integer lower bound on unlabelled $K_{|F|, |F|}$ copies in `gammaGraph hL`
after bounding bad line-pairs by `|K| * |K|`. -/
theorem two_mul_copyCount_gammaGraph_add_ge (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) :
    Fintype.card (Vertex hL) *
        (Fintype.card (Vertex hL) - Fintype.card K - Fintype.card (imageSpace hL)) ≤
      2 * Fintype.card F * (Fintype.card F - 1) *
        ((gammaGraph hL).copyCount
            (completeBipartiteGraph (Fin (Fintype.card F)) (Fin (Fintype.card F))) +
          Fintype.card K * Fintype.card K) :=
  (two_mul_copyCount_add_badLinePairs_ge hL hker).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (card_badLinePairs_le hL hker) _))

private lemma real_mul_sub_sub_le_cast (v q r : ℕ) :
    (v : ℝ) * ((v : ℝ) - (q : ℝ) - (r : ℝ)) ≤ ((v * (v - q - r) : ℕ) : ℝ) := by
  by_cases hle : q + r ≤ v
  · have hsub : v - q - r = v - (q + r) := Nat.sub_sub v q r
    rw [hsub, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_add]
    ring_nf
    exact le_rfl
  · have hneg : (v : ℝ) - (q : ℝ) - (r : ℝ) ≤ 0 := by
      have hlt : (v : ℝ) < (q : ℝ) + (r : ℝ) := by exact_mod_cast not_le.mp hle
      linarith
    have hnonpos : (v : ℝ) * ((v : ℝ) - (q : ℝ) - (r : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg v) hneg
    exact hnonpos.trans (Nat.cast_nonneg _)

/-- General non-asymptotic real lower bound on the number of unlabelled $K_{|F|, |F|}$ copies in
`gammaGraph hL` when $\dim_F(\ker L) = 1$. -/
theorem copyCount_gammaGraph_ge (hL : L.IsQLinearized (Nat.card F))
    (hker : Module.finrank F hL.rootSubmodule = 1) :
    (Fintype.card (Vertex hL) : ℝ) *
        ((Fintype.card (Vertex hL) : ℝ) - (Fintype.card K : ℝ) -
          (Fintype.card (imageSpace hL) : ℝ)) /
      (2 * (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1)) -
      (Fintype.card F : ℝ) * (Fintype.card (Vertex hL) : ℝ) ≤
      ((gammaGraph hL).copyCount
        (completeBipartiteGraph (Fin (Fintype.card F)) (Fin (Fintype.card F))) : ℝ) := by
  have ht2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt Fintype.one_lt_card
  have hden : (0 : ℝ) < 2 * (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1) := by
    have ht1 : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
    positivity
  have hnat := two_mul_copyCount_gammaGraph_add_ge hL hker
  have hcast : ((Fintype.card (Vertex hL) *
      (Fintype.card (Vertex hL) - Fintype.card K - Fintype.card (imageSpace hL)) : ℕ) : ℝ) ≤
      (2 * (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1)) *
        (((gammaGraph hL).copyCount
          (completeBipartiteGraph (Fin (Fintype.card F)) (Fin (Fintype.card F))) : ℝ) +
          (Fintype.card K : ℝ) * (Fintype.card K : ℝ)) := by
    have ht1 : 1 ≤ Fintype.card F := Nat.one_le_of_lt Fintype.one_lt_card
    have hr : ((Fintype.card (Vertex hL) *
        (Fintype.card (Vertex hL) - Fintype.card K - Fintype.card (imageSpace hL)) : ℕ) : ℝ) ≤
        ((2 * Fintype.card F * (Fintype.card F - 1) *
          ((gammaGraph hL).copyCount
            (completeBipartiteGraph (Fin (Fintype.card F)) (Fin (Fintype.card F))) +
            Fintype.card K * Fintype.card K) : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_sub ht1, mul_assoc] using hr
  have hle := (real_mul_sub_sub_le_cast _ _ _).trans hcast
  have hdiv : (Fintype.card (Vertex hL) : ℝ) *
      ((Fintype.card (Vertex hL) : ℝ) - (Fintype.card K : ℝ) -
        (Fintype.card (imageSpace hL) : ℝ)) /
      (2 * (Fintype.card F : ℝ) * ((Fintype.card F : ℝ) - 1)) ≤
      ((gammaGraph hL).copyCount
        (completeBipartiteGraph (Fin (Fintype.card F)) (Fin (Fintype.card F))) : ℝ) +
        (Fintype.card K : ℝ) * (Fintype.card K : ℝ) := by
    rw [div_le_iff₀ hden]
    linarith
  have hKK : (Fintype.card K : ℝ) * (Fintype.card K : ℝ) =
      (Fintype.card F : ℝ) * (Fintype.card (Vertex hL) : ℝ) := by
    have hm := card_mul_card_vertex hL hker
    have hm' : ((Fintype.card F * Fintype.card (Vertex hL) : ℕ) : ℝ) =
        ((Fintype.card K ^ 2 : ℕ) : ℝ) := by exact_mod_cast hm
    simpa [sq] using hm'.symm
  linarith

end GammaCopyLowerBound

/-! ### 2. Canonical Prime-Power Construction and Main Asymptotic Theorem -/

section MainTheorem

/-- Explicit non-asymptotic lower bound on the number of unlabelled $K_{t, t}$ copies in
`canonicalGammaGraph ht e` for any prime power $t$ and integer $e \ge 1$. -/
theorem canonicalGammaGraph_copyCount_ge {t e : ℕ} (ht : IsPrimePow t) (he : 1 ≤ e) :
    ((t ^ (2 * e - 1) : ℕ) : ℝ) *
        (((t ^ (2 * e - 1) : ℕ) : ℝ) - ((t ^ e : ℕ) : ℝ) - ((t ^ (e - 1) : ℕ) : ℝ)) /
      (2 * (t : ℝ) * ((t : ℝ) - 1)) - (t : ℝ) * ((t ^ (2 * e - 1) : ℕ) : ℝ) ≤
      ((canonicalGammaGraph ht e).copyCount
        (completeBipartiteGraph (Fin t) (Fin t)) : ℝ) := by
  have hbase := copyCount_gammaGraph_ge (canonicalIsQLinearized ht e) (canonicalFinrankKer ht e)
  have hF := card_baseField ht he
  have hK := card_extField ht he
  have hIm := card_canonicalImageSpace ht he
  have hV := card_canonicalVertex ht he
  have hcongr : (gammaGraph (canonicalIsQLinearized ht e)).copyCount
      (completeBipartiteGraph (Fin (Fintype.card (BaseField ht e)))
        (Fin (Fintype.card (BaseField ht e)))) =
      (canonicalGammaGraph ht e).copyCount (completeBipartiteGraph (Fin t) (Fin t)) := by
    rw [canonicalGammaGraph_def]
    exact copyCount_iso_congr SimpleGraph.Iso.refl
      (completeBipartiteGraphCongr (finCongr hF) (finCongr hF))
  change (Fintype.card (CanonicalVertex ht e) : ℝ) *
      ((Fintype.card (CanonicalVertex ht e) : ℝ) - (Fintype.card (ExtField ht e) : ℝ) -
        (Fintype.card (imageSpace (canonicalIsQLinearized ht e)) : ℝ)) /
      (2 * (Fintype.card (BaseField ht e) : ℝ) *
        ((Fintype.card (BaseField ht e) : ℝ) - 1)) -
      (Fintype.card (BaseField ht e) : ℝ) * (Fintype.card (CanonicalVertex ht e) : ℝ) ≤ _ at hbase
  rwa [hcongr, hV, hK, hIm, hF] at hbase

/-- Explicit non-asymptotic lower bound on $\mathrm{ex}(t^{2e - 1}, K_{t, t}, K_{2, t+1})$ for
every prime power $t$ and integer $e > 1$. -/
theorem generalizedExtremalNumber_ktt_ge_of_isPrimePow {t e : ℕ} (ht : IsPrimePow t)
    (he : 1 < e) :
    ((t ^ (2 * e - 1) : ℕ) : ℝ) *
        (((t ^ (2 * e - 1) : ℕ) : ℝ) - ((t ^ e : ℕ) : ℝ) - ((t ^ (e - 1) : ℕ) : ℝ)) /
      (2 * (t : ℝ) * ((t : ℝ) - 1)) - (t : ℝ) * ((t ^ (2 * e - 1) : ℕ) : ℝ) ≤
      (generalizedExtremalNumber (t ^ (2 * e - 1))
        (completeBipartiteGraph (Fin t) (Fin t))
        (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) := by
  have he1 : 1 ≤ e := he.le
  refine (canonicalGammaGraph_copyCount_ge ht he1).trans ?_
  exact_mod_cast copyCount_le_generalizedExtremalNumber
    (H := completeBipartiteGraph (Fin t) (Fin t))
    (card_canonicalVertex ht he1) (canonicalGammaGraph_free ht he1)

/-- Explicit two-sided finite-$e$ bounds on $\mathrm{ex}(n, K_{t, t}, K_{2, t+1})$ when $t$ is a
prime power, $e > 1$, and $n = t^{2e - 1}$. -/
theorem thm_main_bounds {t e n : ℕ} (ht : IsPrimePow t) (he : 1 < e)
    (hn : n = t ^ (2 * e - 1)) :
    (n : ℝ) * ((n : ℝ) - ((t ^ e : ℕ) : ℝ) - ((t ^ (e - 1) : ℕ) : ℝ)) /
        (2 * (t : ℝ) * ((t : ℝ) - 1)) - (t : ℝ) * (n : ℝ) ≤
      (generalizedExtremalNumber n
        (completeBipartiteGraph (Fin t) (Fin t))
        (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) ∧
    (generalizedExtremalNumber n
        (completeBipartiteGraph (Fin t) (Fin t))
        (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) ≤
      (n.choose 2 : ℝ) / (2 * (t.choose 2 : ℝ)) := by
  subst hn
  have ht2 : 2 ≤ t := ht.two_le
  have htn : t ≤ t ^ (2 * e - 1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < t) (by omega : 1 ≤ 2 * e - 1)
  exact ⟨generalizedExtremalNumber_ktt_ge_of_isPrimePow ht he, prop_upBound ht2 htn⟩

private lemma tendsto_inv_pow_atTop {t : ℕ} (ht : 2 ≤ t) :
    Tendsto (fun e : ℕ ↦ ((t : ℝ)⁻¹) ^ e) atTop (nhds 0) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht_gt : (1 : ℝ) < (t : ℝ) := by
    have : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  exact tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr ht_pos.le) (inv_lt_one_of_one_lt₀ ht_gt)

/-- Ratio-limit formulation of the main theorem: for any prime power $t$,
$\mathrm{ex}(t^{2e - 1}, K_{t, t}, K_{2, t+1}) / \frac{(t^{2e - 1})^2}{2 t (t - 1)} \to 1$
as $e \to \infty$. -/
theorem tendsto_generalizedExtremalNumber_div {t : ℕ} (ht : IsPrimePow t) :
    Tendsto
      (fun e : ℕ ↦
        (generalizedExtremalNumber (t ^ (2 * e - 1))
          (completeBipartiteGraph (Fin t) (Fin t))
          (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) /
          (((t ^ (2 * e - 1) : ℕ) : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1))))
      atTop (nhds 1) := by
  have ht2 : 2 ≤ t := ht.two_le
  have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have hden : (0 : ℝ) < 2 * (t : ℝ) * ((t : ℝ) - 1) := by
    have : (0 : ℝ) < (t : ℝ) - 1 := by linarith
    positivity
  let D : ℝ := 2 * (t : ℝ) * ((t : ℝ) - 1)
  let r : ℝ := (t : ℝ)⁻¹
  let low : ℕ → ℝ := fun e ↦
    1 - (t : ℝ) * r ^ e - r ^ e - D * (t : ℝ) ^ 2 * r ^ e * r ^ e
  have hr0 : Tendsto (fun e : ℕ ↦ r ^ e) atTop (nhds 0) := tendsto_inv_pow_atTop ht2
  have hlow_lim : Tendsto low atTop (nhds 1) := by
    have h1 : Tendsto (fun e : ℕ ↦ (t : ℝ) * r ^ e) atTop (nhds 0) := by
      simpa using hr0.const_mul (t : ℝ)
    have h2 : Tendsto (fun e : ℕ ↦ D * (t : ℝ) ^ 2 * r ^ e * r ^ e) atTop (nhds 0) := by
      have hmul := (hr0.const_mul (D * (t : ℝ) ^ 2)).mul hr0
      simpa [mul_assoc] using hmul
    simpa [low] using (((tendsto_const_nhds (x := (1 : ℝ))).sub h1).sub hr0).sub h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with e he
    have he1 : 1 ≤ e := he.le
    have ht_ne : (t : ℝ) ≠ 0 := by positivity
    have hA_pos : (0 : ℝ) < (t : ℝ) ^ e := by positivity
    have hB_pos : (0 : ℝ) < (t : ℝ) ^ (e - 1) := by positivity
    have hg_pos : (0 : ℝ) < (((t ^ (2 * e - 1) : ℕ) : ℝ) ^ 2 / D) := by
      have hn_pos : (0 : ℝ) < ((t ^ (2 * e - 1) : ℕ) : ℝ) := by
        have : 0 < t ^ (2 * e - 1) := Nat.pow_pos (by omega)
        exact_mod_cast this
      exact div_pos (sq_pos_of_pos hn_pos) hden
    have hge := generalizedExtremalNumber_ktt_ge_of_isPrimePow ht he
    have hdiv := div_le_div_of_nonneg_right hge hg_pos.le
    refine le_trans ?_ hdiv
    have hpow_split : ((t ^ (2 * e - 1) : ℕ) : ℝ) = (t : ℝ) ^ e * (t : ℝ) ^ (e - 1) := by
      rw [Nat.cast_pow, ← pow_add]
      congr 1
      omega
    have hA_eq : (t : ℝ) ^ e = (t : ℝ) * (t : ℝ) ^ (e - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel he1]
      rw [pow_succ']
    have hr_pow : r ^ e = ((t : ℝ) ^ e)⁻¹ := inv_pow (t : ℝ) e
    have hB_inv : ((t : ℝ) ^ (e - 1))⁻¹ = (t : ℝ) * r ^ e := by
      have hB_ne : (t : ℝ) ^ (e - 1) ≠ 0 := hB_pos.ne'
      rw [hr_pow, hA_eq]
      field_simp
    rw [hpow_split, Nat.cast_pow, Nat.cast_pow]
    change low e ≤
      (((t : ℝ) ^ e * (t : ℝ) ^ (e - 1)) *
        ((t : ℝ) ^ e * (t : ℝ) ^ (e - 1) - (t : ℝ) ^ e - (t : ℝ) ^ (e - 1)) / D -
        (t : ℝ) * ((t : ℝ) ^ e * (t : ℝ) ^ (e - 1))) /
      (((t : ℝ) ^ e * (t : ℝ) ^ (e - 1)) ^ 2 / D)
    have halg : ((t : ℝ) ^ e * (t : ℝ) ^ (e - 1)) *
        ((t : ℝ) ^ e * (t : ℝ) ^ (e - 1) - (t : ℝ) ^ e - (t : ℝ) ^ (e - 1)) / D -
        (t : ℝ) * ((t : ℝ) ^ e * (t : ℝ) ^ (e - 1)) =
        (1 - ((t : ℝ) ^ (e - 1))⁻¹ - ((t : ℝ) ^ e)⁻¹ -
          D * (t : ℝ) * ((t : ℝ) ^ e)⁻¹ * ((t : ℝ) ^ (e - 1))⁻¹) *
        (((t : ℝ) ^ e * (t : ℝ) ^ (e - 1)) ^ 2 / D) := by
      have hD_ne : D ≠ 0 := hden.ne'
      have hA_ne : (t : ℝ) ^ e ≠ 0 := hA_pos.ne'
      have hB_ne : (t : ℝ) ^ (e - 1) ≠ 0 := hB_pos.ne'
      field_simp
    rw [halg, mul_div_cancel_right₀ _
      (div_pos (sq_pos_of_pos (mul_pos hA_pos hB_pos)) hden).ne', hB_inv, ← hr_pow]
    dsimp only [low]
    ring_nf
    exact le_rfl
  · filter_upwards [eventually_gt_atTop 1] with e _
    have hg_pos : (0 : ℝ) < (((t ^ (2 * e - 1) : ℕ) : ℝ) ^ 2 / D) := by
      have hn_pos : (0 : ℝ) < ((t ^ (2 * e - 1) : ℕ) : ℝ) := by
        have : 0 < t ^ (2 * e - 1) := Nat.pow_pos (by omega)
        exact_mod_cast this
      exact div_pos (sq_pos_of_pos hn_pos) hden
    rw [div_le_one hg_pos]
    exact generalizedExtremalNumber_cast_le_sq_div ht2

/-- Asymptotic `=o[atTop]` formulation of the main theorem for prime powers $t$ along
$n = t^{2e - 1}$. -/
theorem thm_main_isLittleO {t : ℕ} (ht : IsPrimePow t) :
    (fun e : ℕ ↦
      (generalizedExtremalNumber (t ^ (2 * e - 1))
        (completeBipartiteGraph (Fin t) (Fin t))
        (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) -
        ((t ^ (2 * e - 1) : ℕ) : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1)))
      =o[atTop]
      (fun e : ℕ ↦ ((t ^ (2 * e - 1) : ℕ) : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1))) := by
  have ht2 : 2 ≤ t := ht.two_le
  have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have hden : (0 : ℝ) < 2 * (t : ℝ) * ((t : ℝ) - 1) := by
    have : (0 : ℝ) < (t : ℝ) - 1 := by linarith
    positivity
  have hg_ne : ∀ e : ℕ, ((t ^ (2 * e - 1) : ℕ) : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1)) ≠ 0 := by
    intro e
    have hn_pos : (0 : ℝ) < ((t ^ (2 * e - 1) : ℕ) : ℝ) := by
      have : 0 < t ^ (2 * e - 1) := Nat.pow_pos (by omega)
      exact_mod_cast this
    exact (div_pos (sq_pos_of_pos hn_pos) hden).ne'
  rw [Asymptotics.isLittleO_iff_tendsto'
    (Filter.Eventually.of_forall fun e h0 ↦ absurd h0 (hg_ne e))]
  have hlim := (tendsto_generalizedExtremalNumber_div ht).sub_const (1 : ℝ)
  rw [sub_self] at hlim
  refine hlim.congr fun e ↦ ?_
  rw [sub_div, div_self (hg_ne e)]

/-- Main asymptotic theorem in $(1 + o(1))$ display-equation form: for any prime power $t$, there
exists $o : \mathbb{N} \to \mathbb{R}$ with $o(e) \to 0$ as $e \to \infty$ such that for all
$e > 1$ and $n = t^{2e - 1}$,
$\mathrm{ex}(n, K_{t, t}, K_{2, t+1}) = (1 + o(e)) \frac{n^2}{2 t (t - 1)}$. -/
theorem thm_main {t : ℕ} (ht : IsPrimePow t) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (nhds 0) ∧
      ∀ e : ℕ, 1 < e → ∀ n : ℕ, n = t ^ (2 * e - 1) →
        (generalizedExtremalNumber n
          (completeBipartiteGraph (Fin t) (Fin t))
          (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) =
          (1 + o e) * ((n : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1))) := by
  have ht2 : 2 ≤ t := ht.two_le
  have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have hden : (0 : ℝ) < 2 * (t : ℝ) * ((t : ℝ) - 1) := by
    have : (0 : ℝ) < (t : ℝ) - 1 := by linarith
    positivity
  let g : ℕ → ℝ := fun e ↦ ((t ^ (2 * e - 1) : ℕ) : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1))
  let o : ℕ → ℝ := fun e ↦
    (generalizedExtremalNumber (t ^ (2 * e - 1))
      (completeBipartiteGraph (Fin t) (Fin t))
      (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) / g e - 1
  have ho : Tendsto o atTop (nhds 0) := by
    have h := (tendsto_generalizedExtremalNumber_div ht).sub_const (1 : ℝ)
    rwa [sub_self] at h
  refine ⟨o, ho, fun e _ n hn ↦ ?_⟩
  subst hn
  have hg_ne : g e ≠ 0 := by
    have hn_pos : (0 : ℝ) < ((t ^ (2 * e - 1) : ℕ) : ℝ) := by
      have : 0 < t ^ (2 * e - 1) := Nat.pow_pos (by omega)
      exact_mod_cast this
    exact (div_pos (sq_pos_of_pos hn_pos) hden).ne'
  dsimp only [o, g]
  rw [add_sub_cancel, div_mul_cancel₀ _ hg_ne]

end MainTheorem

/-! ### 3. General-$n$ Monotonicity Bound, Constant Comparison, and Open Conjecture -/

section ConcludingRemarks

private lemma odd_pow_step_of_ge_cube {t n : ℕ} (ht : 2 ≤ t) (hn : t ^ 3 ≤ n) :
    let e := (Nat.log t n + 1) / 2
    1 < e ∧ t ^ (2 * e - 1) ≤ n ∧ n < t ^ 2 * t ^ (2 * e - 1) := by
  have ht1 : 1 < t := by omega
  have hn0 : n ≠ 0 := by
    have : 0 < t ^ 3 := Nat.pow_pos (by omega)
    omega
  have hk3 : 3 ≤ Nat.log t n := Nat.le_log_of_pow_le ht1 hn
  set k := Nat.log t n
  let e := (k + 1) / 2
  have he : 1 < e := by omega
  have hle_k : 2 * e - 1 ≤ k := by omega
  have hk_le : k + 1 ≤ 2 + (2 * e - 1) := by omega
  have hpow_le : t ^ (2 * e - 1) ≤ n :=
    (Nat.pow_le_pow_right (by omega) hle_k).trans (Nat.pow_log_le_self t hn0)
  have hlt_pow : n < t ^ 2 * t ^ (2 * e - 1) := by
    calc
      n < t ^ (k + 1) := Nat.lt_pow_succ_log_self ht1 n
      _ ≤ t ^ (2 + (2 * e - 1)) := Nat.pow_le_pow_right (by omega) hk_le
      _ = t ^ 2 * t ^ (2 * e - 1) := pow_add t 2 (2 * e - 1)
  exact ⟨he, hpow_le, hlt_pow⟩

private lemma tendsto_half_succ_log_atTop {t : ℕ} (ht : 2 ≤ t) :
    Tendsto (fun n : ℕ ↦ (Nat.log t n + 1) / 2) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨t ^ (2 * b), fun n hn ↦ ?_⟩
  have hk : 2 * b ≤ Nat.log t n := Nat.le_log_of_pow_le (by omega) hn
  omega

/-- General-$n$ asymptotic lower bound via vertex-count monotonicity: for any prime power $t$ and
every $\varepsilon > 0$, eventually
$(1 - \varepsilon) \frac{n^2}{2 t^5 (t - 1)} \le \mathrm{ex}(n, K_{t, t}, K_{2, t+1})$. -/
theorem eventually_le_generalizedExtremalNumber_of_isPrimePow {t : ℕ} (ht : IsPrimePow t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (1 - ε) * ((n : ℝ) ^ 2 / (2 * (t : ℝ) ^ 5 * ((t : ℝ) - 1))) ≤
        (generalizedExtremalNumber n
          (completeBipartiteGraph (Fin t) (Fin t))
          (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) := by
  have ht2 : 2 ≤ t := ht.two_le
  have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have hden5 : (0 : ℝ) < 2 * (t : ℝ) ^ 5 * ((t : ℝ) - 1) := by
    have : (0 : ℝ) < (t : ℝ) - 1 := by linarith
    positivity
  by_cases hε1 : 1 ≤ ε
  · refine Filter.Eventually.of_forall fun n ↦ ?_
    have hnonpos : (1 - ε) * ((n : ℝ) ^ 2 / (2 * (t : ℝ) ^ 5 * ((t : ℝ) - 1))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg (sq_nonneg _) hden5.le)
    exact hnonpos.trans (Nat.cast_nonneg _)
  · have h1ε : 0 < 1 - ε := by linarith
    have hden1 : (0 : ℝ) < 2 * (t : ℝ) * ((t : ℝ) - 1) := by
      have : (0 : ℝ) < (t : ℝ) - 1 := by linarith
      positivity
    have hlim := tendsto_generalizedExtremalNumber_div ht
    have hev_e : ∀ᶠ e : ℕ in atTop,
        1 - ε ≤
          (generalizedExtremalNumber (t ^ (2 * e - 1))
            (completeBipartiteGraph (Fin t) (Fin t))
            (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) /
            (((t ^ (2 * e - 1) : ℕ) : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1))) :=
      ((tendsto_order.mp hlim).1 (1 - ε) (by linarith)).mono fun _ h ↦ h.le
    have hev_n := (tendsto_half_succ_log_atTop ht2).eventually hev_e
    filter_upwards [eventually_ge_atTop (t ^ 3), hev_n] with n hn3 hn_ratio
    obtain ⟨_, hm_le, hn_lt⟩ := odd_pow_step_of_ge_cube ht2 hn3
    set e := (Nat.log t n + 1) / 2
    set m := t ^ (2 * e - 1)
    have hm_pos : (0 : ℝ) < ((m : ℕ) : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1)) := by
      have : 0 < m := Nat.pow_pos (by omega)
      have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast this
      exact div_pos (sq_pos_of_pos hm_r) hden1
    have hex_m : (1 - ε) * (((m : ℕ) : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1))) ≤
        (generalizedExtremalNumber m
          (completeBipartiteGraph (Fin t) (Fin t))
          (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) :=
      (le_div_iff₀ hm_pos).mp hn_ratio
    have hmono : (generalizedExtremalNumber m
        (completeBipartiteGraph (Fin t) (Fin t))
        (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) ≤
        (generalizedExtremalNumber n
          (completeBipartiteGraph (Fin t) (Fin t))
          (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) := by
      exact_mod_cast generalizedExtremalNumber_mono_completeBipartiteGraph
        (a := 2) (b := t + 1) hm_le (by decide) (by omega)
        (completeBipartiteGraph (Fin t) (Fin t))
    have hn_lt_r : (n : ℝ) ≤ (t : ℝ) ^ 2 * (m : ℝ) := by
      have : ((n : ℕ) : ℝ) < ((t ^ 2 * m : ℕ) : ℝ) := by exact_mod_cast hn_lt
      simpa [Nat.cast_mul, Nat.cast_pow] using this.le
    have hsq_le : (n : ℝ) ^ 2 ≤ (t : ℝ) ^ 4 * (m : ℝ) ^ 2 := by
      calc
        (n : ℝ) ^ 2 ≤ ((t : ℝ) ^ 2 * (m : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg n) hn_lt_r 2
        _ = (t : ℝ) ^ 4 * (m : ℝ) ^ 2 := by ring
    have hdiv_le : (n : ℝ) ^ 2 / (2 * (t : ℝ) ^ 5 * ((t : ℝ) - 1)) ≤
        (m : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1)) := by
      have hden_eq : 2 * (t : ℝ) ^ 5 * ((t : ℝ) - 1) =
          (t : ℝ) ^ 4 * (2 * (t : ℝ) * ((t : ℝ) - 1)) := by ring
      rw [hden_eq, ← div_div, div_le_iff₀ hden1]
      have hdiv4 : (n : ℝ) ^ 2 / (t : ℝ) ^ 4 ≤ (m : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      calc
        (n : ℝ) ^ 2 / (t : ℝ) ^ 4 ≤ (m : ℝ) ^ 2 := hdiv4
        _ = (m : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1)) *
            (2 * (t : ℝ) * ((t : ℝ) - 1)) := (div_mul_cancel₀ _ hden1.ne').symm
    exact (mul_le_mul_of_nonneg_left hdiv_le h1ε.le).trans (hex_m.trans hmono)

/-- Display-formula $(1 - o(1))$ lower bound valid for all $n \in \mathbb{N}$ when $t$ is a prime
power: $(1 - o(n)) \frac{n^2}{2 t^5 (t - 1)} \le \mathrm{ex}(n, K_{t, t}, K_{2, t+1})$ with
$o(n) \to 0$. -/
theorem exists_tendsto_zero_generalizedExtremalNumber_ge {t : ℕ} (ht : IsPrimePow t) :
    ∃ o : ℕ → ℝ, Tendsto o atTop (nhds 0) ∧
      ∀ n : ℕ,
        (1 - o n) * ((n : ℝ) ^ 2 / (2 * (t : ℝ) ^ 5 * ((t : ℝ) - 1))) ≤
          (generalizedExtremalNumber n
            (completeBipartiteGraph (Fin t) (Fin t))
            (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) := by
  have ht2 : 2 ≤ t := ht.two_le
  have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have hden5 : (0 : ℝ) < 2 * (t : ℝ) ^ 5 * ((t : ℝ) - 1) := by
    have : (0 : ℝ) < (t : ℝ) - 1 := by linarith
    positivity
  let base : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 2 / (2 * (t : ℝ) ^ 5 * ((t : ℝ) - 1))
  let exVal : ℕ → ℝ := fun n ↦
    (generalizedExtremalNumber n
      (completeBipartiteGraph (Fin t) (Fin t))
      (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ)
  let o : ℕ → ℝ := fun n ↦ if n = 0 then 0 else max 0 (1 - exVal n / base n)
  have ho_nonneg : ∀ n : ℕ, 0 ≤ o n := by
    intro n
    dsimp only [o]
    split_ifs
    · exact le_rfl
    · exact le_max_left 0 _
  have ho_tendsto : Tendsto o atTop (nhds 0) := by
    rw [tendsto_order]
    refine ⟨fun c hc ↦ Filter.Eventually.of_forall fun n ↦ hc.trans_le (ho_nonneg n), fun c hc ↦ ?_⟩
    have hc2 : 0 < c / 2 := half_pos hc
    filter_upwards [eventually_ge_atTop 1,
      eventually_le_generalizedExtremalNumber_of_isPrimePow ht hc2] with n hn1 hbound
    have hn0 : n ≠ 0 := by omega
    have hbase_pos : 0 < base n := by
      have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      exact div_pos (sq_pos_of_pos hn_r) hden5
    have hdiv : 1 - c / 2 ≤ exVal n / base n := (le_div_iff₀ hbase_pos).mpr hbound
    have hsub : 1 - exVal n / base n ≤ c / 2 := by linarith
    simp only [o, hn0, ↓reduceIte]
    exact (max_le hc2.le hsub).trans_lt (half_lt_self hc)
  refine ⟨o, ho_tendsto, fun n ↦ ?_⟩
  by_cases hn0 : n = 0
  · subst hn0
    simp
  · have hbase_pos : 0 < base n := by
      have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      exact div_pos (sq_pos_of_pos hn_r) hden5
    have hle : 1 - exVal n / base n ≤ o n := by
      simp only [o, hn0, ↓reduceIte]
      exact le_max_right 0 _
    have h1 : 1 - o n ≤ exVal n / base n := by linarith
    exact (le_div_iff₀ hbase_pos).mp h1

private lemma pow_three_mul_pred_lt_two_mul_factorial {t : ℕ} (ht : 6 ≤ t) :
    t ^ 3 * (t - 1) < 2 * t.factorial := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hquad : (k + 1) ^ 2 < k ^ 2 * (k - 1) := by
      have hk5 : 5 ≤ k - 1 := by omega
      have h1 : (k + 1) ^ 2 < 5 * k ^ 2 := by nlinarith
      have h2 : 5 * k ^ 2 ≤ k ^ 2 * (k - 1) := by
        rw [mul_comm 5 (k ^ 2)]
        exact Nat.mul_le_mul_left (k ^ 2) hk5
      exact h1.trans_le h2
    have hstep : (k + 1) ^ 3 * k < (k + 1) * (k ^ 3 * (k - 1)) := by
      calc
        (k + 1) ^ 3 * k = ((k + 1) * k) * (k + 1) ^ 2 := by ring
        _ < ((k + 1) * k) * (k ^ 2 * (k - 1)) :=
          Nat.mul_lt_mul_of_pos_left hquad (by positivity)
        _ = (k + 1) * (k ^ 3 * (k - 1)) := by ring
    calc
      (k + 1) ^ 3 * (k + 1 - 1) = (k + 1) ^ 3 * k := by simp
      _ < (k + 1) * (k ^ 3 * (k - 1)) := hstep
      _ < (k + 1) * (2 * k.factorial) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = 2 * (k + 1).factorial := by rw [Nat.factorial_succ]; ring

/-- For every integer $t > 5$, the leading coefficient $\frac{1}{2 t^5 (t - 1)}$ strictly exceeds
$\frac{1}{4 t^2 t!}$. -/
theorem leading_coeff_gt_pohoata_tidor_yu {t : ℕ} (ht : 5 < t) :
    (1 : ℝ) / (4 * (t : ℝ) ^ 2 * (t.factorial : ℝ)) <
      (1 : ℝ) / (2 * (t : ℝ) ^ 5 * ((t : ℝ) - 1)) := by
  have ht6 : 6 ≤ t := ht
  have ht1 : 1 ≤ t := by omega
  have hnat := pow_three_mul_pred_lt_two_mul_factorial ht6
  have hreal : (t : ℝ) ^ 3 * ((t : ℝ) - 1) < 2 * (t.factorial : ℝ) := by
    have hr : ((t ^ 3 * (t - 1) : ℕ) : ℝ) < ((2 * t.factorial : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub ht1] using hr
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht_sub : (0 : ℝ) < (t : ℝ) - 1 := by
    have : (6 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht6
    linarith
  have hden_pos : (0 : ℝ) < 2 * (t : ℝ) ^ 5 * ((t : ℝ) - 1) := by positivity
  have hden_lt : 2 * (t : ℝ) ^ 5 * ((t : ℝ) - 1) < 4 * (t : ℝ) ^ 2 * (t.factorial : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hreal (by positivity : (0 : ℝ) < 2 * (t : ℝ) ^ 2)
    linarith [show 2 * (t : ℝ) ^ 2 * ((t : ℝ) ^ 3 * ((t : ℝ) - 1)) =
        2 * (t : ℝ) ^ 5 * ((t : ℝ) - 1) by ring,
      show 2 * (t : ℝ) ^ 2 * (2 * (t.factorial : ℝ)) =
        4 * (t : ℝ) ^ 2 * (t.factorial : ℝ) by ring]
  exact one_div_lt_one_div_of_lt hden_pos hden_lt

/-- Sharpness of the threshold $t > 5$: at $t = 5$, $\frac{1}{2 \cdot 5^5 \cdot 4} = \frac{1}{25000}
< \frac{1}{12000} = \frac{1}{4 \cdot 5^2 \cdot 5!}$. -/
theorem leading_coeff_lt_pohoata_tidor_yu_five :
    (1 : ℝ) / (2 * (5 : ℝ) ^ 5 * ((5 : ℝ) - 1)) <
      (1 : ℝ) / (4 * (5 : ℝ) ^ 2 * ((5 : ℕ).factorial : ℝ)) := by
  have hf : (5 : ℕ).factorial = 120 := by decide
  rw [hf]
  norm_num

/-- For any prime power $t > 5$, $\mathrm{ex}(n, K_{t, t}, K_{2, t+1})$ eventually strictly exceeds
$\frac{n^2}{4 t^2 t!}$. -/
theorem eventually_pohoata_tidor_yu_lt_generalizedExtremalNumber {t : ℕ} (ht : IsPrimePow t)
    (ht5 : 5 < t) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 2 / (4 * (t : ℝ) ^ 2 * (t.factorial : ℝ)) <
        (generalizedExtremalNumber n
          (completeBipartiteGraph (Fin t) (Fin t))
          (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) := by
  let c₁ : ℝ := (1 : ℝ) / (4 * (t : ℝ) ^ 2 * (t.factorial : ℝ))
  let c₂ : ℝ := (1 : ℝ) / (2 * (t : ℝ) ^ 5 * ((t : ℝ) - 1))
  have hc_lt : c₁ < c₂ := leading_coeff_gt_pohoata_tidor_yu ht5
  have hc₂_pos : 0 < c₂ := by
    have : (6 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht5
    have : (0 : ℝ) < (t : ℝ) - 1 := by linarith
    dsimp only [c₂]
    positivity
  have hε : 0 < (c₂ - c₁) / (2 * c₂) := div_pos (by linarith) (by positivity)
  filter_upwards [eventually_ge_atTop 1,
    eventually_le_generalizedExtremalNumber_of_isPrimePow ht hε] with n hn1 hge
  have hn_sq : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    exact sq_pos_of_pos hn_r
  have hmid : c₁ < (1 - (c₂ - c₁) / (2 * c₂)) * c₂ := by
    have hc₂_ne : c₂ ≠ 0 := hc₂_pos.ne'
    have hcalc : (1 - (c₂ - c₁) / (2 * c₂)) * c₂ = (c₁ + c₂) / 2 := by
      field_simp
      ring
    rw [hcalc]
    linarith
  calc
    (n : ℝ) ^ 2 / (4 * (t : ℝ) ^ 2 * (t.factorial : ℝ)) = c₁ * (n : ℝ) ^ 2 := by
      dsimp only [c₁]; ring
    _ < ((1 - (c₂ - c₁) / (2 * c₂)) * c₂) * (n : ℝ) ^ 2 := mul_lt_mul_of_pos_right hmid hn_sq
    _ = (1 - (c₂ - c₁) / (2 * c₂)) * ((n : ℝ) ^ 2 / (2 * (t : ℝ) ^ 5 * ((t : ℝ) - 1))) := by
      dsimp only [c₂]; ring
    _ ≤ (generalizedExtremalNumber n
          (completeBipartiteGraph (Fin t) (Fin t))
          (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) := hge

/-- Assuming `CompleteBipartiteCopyTuranConjectureAt t` for $t \ge 2$ recovers the odd-power
asymptotic evaluation along $e \mapsto t^{2e - 1}$ via filter composition. -/
theorem completeBipartiteCopyTuranConjectureAt_implies_thm_main {t : ℕ} (ht : 2 ≤ t)
    (hconj : CompleteBipartiteCopyTuranConjectureAt t) :
    (fun e : ℕ ↦
      (generalizedExtremalNumber (t ^ (2 * e - 1))
        (completeBipartiteGraph (Fin t) (Fin t))
        (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) -
        ((t ^ (2 * e - 1) : ℕ) : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1)))
      =o[atTop]
      (fun e : ℕ ↦ ((t ^ (2 * e - 1) : ℕ) : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1))) := by
  have hpow_top : Tendsto (fun e : ℕ ↦ t ^ (2 * e - 1)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b + 1, fun e he ↦ ?_⟩
    have hexp : b ≤ 2 * e - 1 := by omega
    exact le_trans (Nat.lt_pow_self (by omega : 1 < t)).le
      (Nat.pow_le_pow_right (by omega) hexp)
  exact hconj.comp_tendsto hpow_top

/-- Unconditional asymptotic upper bound valid for ALL integers $t \ge 2$ (not just prime powers):
for every $\varepsilon > 0$, eventually
$\mathrm{ex}(n, K_{t, t}, K_{2, t+1}) \le (1 + \varepsilon) \frac{n^2}{2 t (t - 1)}$. -/
theorem eventually_generalizedExtremalNumber_le_one_add_mul {t : ℕ} (ht : 2 ≤ t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (generalizedExtremalNumber n
        (completeBipartiteGraph (Fin t) (Fin t))
        (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) ≤
        (1 + ε) * ((n : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1))) := by
  have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hden : (0 : ℝ) < 2 * (t : ℝ) * ((t : ℝ) - 1) := by
    have : (0 : ℝ) < (t : ℝ) - 1 := by linarith
    positivity
  refine Filter.Eventually.of_forall fun n ↦ (generalizedExtremalNumber_cast_le_sq_div ht).trans ?_
  have hnn : 0 ≤ (n : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1)) :=
    div_nonneg (sq_nonneg _) hden.le
  nlinarith

/-- Because the $\frac{n^2}{2 t (t - 1)}$ upper bound holds unconditionally for every $t \ge 2$,
`CompleteBipartiteCopyTuranConjectureAt t` is equivalent to the matching $(1 - \varepsilon)$
asymptotic lower bound. -/
theorem completeBipartiteCopyTuranConjectureAt_iff_eventually_ge {t : ℕ} (ht : 2 ≤ t) :
    CompleteBipartiteCopyTuranConjectureAt t ↔
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in atTop,
          (1 - ε) * ((n : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1))) ≤
            (generalizedExtremalNumber n
              (completeBipartiteGraph (Fin t) (Fin t))
              (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) := by
  have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hden : (0 : ℝ) < 2 * (t : ℝ) * ((t : ℝ) - 1) := by
    have : (0 : ℝ) < (t : ℝ) - 1 := by linarith
    positivity
  rw [completeBipartiteCopyTuranConjectureAt_iff_tendsto ht, tendsto_order]
  constructor
  · rintro ⟨hlow, _⟩ ε hε
    filter_upwards [eventually_ge_atTop 1, hlow (1 - ε) (by linarith)] with n hn1 hgt
    have hg_pos : (0 : ℝ) < (n : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1)) := by
      have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      exact div_pos (sq_pos_of_pos hn_r) hden
    exact (le_div_iff₀ hg_pos).mp hgt.le
  · intro hge
    refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
    · have hε : 0 < (1 - c) / 2 := by linarith
      filter_upwards [eventually_ge_atTop 1, hge ((1 - c) / 2) hε] with n hn1 hle
      have hg_pos : (0 : ℝ) < (n : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1)) := by
        have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        exact div_pos (sq_pos_of_pos hn_r) hden
      have hdiv : 1 - (1 - c) / 2 ≤
          (generalizedExtremalNumber n
            (completeBipartiteGraph (Fin t) (Fin t))
            (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) /
            ((n : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1))) :=
        (le_div_iff₀ hg_pos).mpr hle
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn1
      have hg_pos : (0 : ℝ) < (n : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1)) := by
        have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        exact div_pos (sq_pos_of_pos hn_r) hden
      have hdiv1 : (generalizedExtremalNumber n
          (completeBipartiteGraph (Fin t) (Fin t))
          (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) /
          ((n : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1))) ≤ 1 :=
        (div_le_one hg_pos).mpr (generalizedExtremalNumber_cast_le_sq_div ht)
      linarith

/-- Global equivalence reducing `CompleteBipartiteCopyTuranConjecture` to the matching
$(1 - \varepsilon)$ asymptotic lower bound for all $t \ge 2$. -/
theorem completeBipartiteCopyTuranConjecture_iff_eventually_ge :
    CompleteBipartiteCopyTuranConjecture ↔
      ∀ t : ℕ, 2 ≤ t → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in atTop,
          (1 - ε) * ((n : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1))) ≤
            (generalizedExtremalNumber n
              (completeBipartiteGraph (Fin t) (Fin t))
              (completeBipartiteGraph (Fin 2) (Fin (t + 1))) : ℝ) := by
  rw [completeBipartiteCopyTuranConjecture_iff]
  exact forall_congr' fun _ ↦ imp_congr_right fun ht ↦
    completeBipartiteCopyTuranConjectureAt_iff_eventually_ge ht

end ConcludingRemarks

/-! ### 4. Concrete Prime-Power Non-Vacuity Witnesses ($t = 2, 3, 7, 9$) -/

section NonVacuityWitnesses

private lemma isPrimePow_two : IsPrimePow 2 :=
  Nat.Prime.isPrimePow Nat.prime_two

private lemma isPrimePow_three : IsPrimePow 3 :=
  Nat.Prime.isPrimePow Nat.prime_three

private lemma isPrimePow_seven : IsPrimePow 7 :=
  Nat.Prime.isPrimePow (by decide : Nat.Prime 7)

private lemma isPrimePow_nine : IsPrimePow 9 :=
  (isPrimePow_nat_iff 9).mpr ⟨3, 2, Nat.prime_three, by decide, rfl⟩

/-- Non-vacuity witness at $t = 3, e = 2, n = 27$: the canonical prime-power graph has $27$
vertices, is $K_{2, 4}$-free, and satisfies the upper bound of `thm_main_bounds`. -/
theorem nonvacuity_three_two :
    Fintype.card (CanonicalVertex (Nat.Prime.isPrimePow Nat.prime_three) 2) = 27 ∧
      (completeBipartiteGraph (Fin 2) (Fin 4)).Free
        (canonicalGammaGraph (Nat.Prime.isPrimePow Nat.prime_three) 2) ∧
      (generalizedExtremalNumber 27
          (completeBipartiteGraph (Fin 3) (Fin 3))
          (completeBipartiteGraph (Fin 2) (Fin 4)) : ℝ) ≤
        ((27 : ℕ).choose 2 : ℝ) / (2 * ((3 : ℕ).choose 2 : ℝ)) :=
  ⟨card_canonicalVertex isPrimePow_three (by decide),
    canonicalGammaGraph_free isPrimePow_three (by decide),
    (thm_main_bounds isPrimePow_three (by decide : 1 < 2) rfl).2⟩

/-- Non-vacuity witness at $t = 3, e = 3, n = 243$: the canonical prime-power construction forces
at least $3463$ unlabelled copies of $K_{3, 3}$ in a $243$-vertex $K_{2, 4}$-free graph. -/
theorem generalizedExtremalNumber_three_243_ge :
    3463 ≤ generalizedExtremalNumber 243
      (completeBipartiteGraph (Fin 3) (Fin 3))
      (completeBipartiteGraph (Fin 2) (Fin 4)) := by
  have hlow := (thm_main_bounds isPrimePow_three (by decide : 1 < 3) (by decide : 243 = _)).1
  by_contra! hlt
  have hle : generalizedExtremalNumber 243
      (completeBipartiteGraph (Fin 3) (Fin 3))
      (completeBipartiteGraph (Fin 2) (Fin 4)) ≤ 3462 := by omega
  have hle_r : (generalizedExtremalNumber 243
      (completeBipartiteGraph (Fin 3) (Fin 3))
      (completeBipartiteGraph (Fin 2) (Fin 4)) : ℝ) ≤ 3462 := by exact_mod_cast hle
  have hbad := hlow.trans hle_r
  norm_num at hbad

/-- Non-vacuity witness at $t = 7, e = 2, n = 343$ and $t = 7 > 5$: the canonical prime-power
graph at $(7, 2)$ has $343$ vertices and is $K_{2, 8}$-free, the asymptotic ratio limit holds at
$t = 7$, and $\mathrm{ex}(n, K_{7, 7}, K_{2, 8})$ eventually exceeds
$\frac{n^2}{4 \cdot 7^2 \cdot 7!}$. -/
theorem nonvacuity_seven_two :
    Fintype.card (CanonicalVertex (Nat.Prime.isPrimePow (by decide : Nat.Prime 7)) 2) = 343 ∧
      (completeBipartiteGraph (Fin 2) (Fin 8)).Free
        (canonicalGammaGraph (Nat.Prime.isPrimePow (by decide : Nat.Prime 7)) 2) ∧
      Tendsto
        (fun e : ℕ ↦
          (generalizedExtremalNumber (7 ^ (2 * e - 1))
            (completeBipartiteGraph (Fin 7) (Fin 7))
            (completeBipartiteGraph (Fin 2) (Fin 8)) : ℝ) /
            (((7 ^ (2 * e - 1) : ℕ) : ℝ) ^ 2 / (2 * (7 : ℝ) * ((7 : ℝ) - 1))))
        atTop (nhds 1) ∧
      ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ 2 / (4 * (7 : ℝ) ^ 2 * ((7 : ℕ).factorial : ℝ)) <
          (generalizedExtremalNumber n
            (completeBipartiteGraph (Fin 7) (Fin 7))
            (completeBipartiteGraph (Fin 2) (Fin 8)) : ℝ) :=
  ⟨card_canonicalVertex isPrimePow_seven (by decide),
    canonicalGammaGraph_free isPrimePow_seven (by decide),
    tendsto_generalizedExtremalNumber_div isPrimePow_seven,
    eventually_pohoata_tidor_yu_lt_generalizedExtremalNumber isPrimePow_seven (by decide)⟩

/-- Non-vacuity witness at $t = 2, e = 3, n = 32$ (characteristic $2$) and composite prime power
$t = 9, e = 3, n = 59049$. -/
theorem nonvacuity_two_and_nine :
    96 ≤ generalizedExtremalNumber 32
      (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 2) (Fin 3)) ∧
    Tendsto
      (fun e : ℕ ↦
        (generalizedExtremalNumber (9 ^ (2 * e - 1))
          (completeBipartiteGraph (Fin 9) (Fin 9))
          (completeBipartiteGraph (Fin 2) (Fin 10)) : ℝ) /
          (((9 ^ (2 * e - 1) : ℕ) : ℝ) ^ 2 / (2 * (9 : ℝ) * ((9 : ℝ) - 1))))
      atTop (nhds 1) := by
  refine ⟨?_, tendsto_generalizedExtremalNumber_div isPrimePow_nine⟩
  have hlow := (thm_main_bounds isPrimePow_two (by decide : 1 < 3) (by decide : 32 = _)).1
  by_contra! hlt
  have hle : generalizedExtremalNumber 32
      (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 2) (Fin 3)) ≤ 95 := by omega
  have hle_r : (generalizedExtremalNumber 32
      (completeBipartiteGraph (Fin 2) (Fin 2))
      (completeBipartiteGraph (Fin 2) (Fin 3)) : ℝ) ≤ 95 := by exact_mod_cast hle
  have hbad := hlow.trans hle_r
  norm_num at hbad

end NonVacuityWitnesses

end Papers.arxiv_2606_02855
