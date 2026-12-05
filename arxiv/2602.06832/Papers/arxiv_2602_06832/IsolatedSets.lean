module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Fraiman, Michael Nisenzon, "Exact
   recovery for seeded graph matching", arXiv:2602.06832, https://arxiv.org/abs/2602.06832.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2602_06832.AlgorithmsRelaxed
public import Papers.arxiv_2602_06832.Model

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Sym.Sym2
import Mathlib.Probability.Moments.Variance

/-!
# Isolated Intersection Sets and Second-Moment Concentration of `|I|`

Formalization of the isolated intersection vertex set `I`, the hard-isolated subset `J ⊆ I`, and
the second-moment concentration proof `|I| = n^{1 - α - λ s^2 + o(1)}` with probability `1 - o(1)`
(`lem:i_size`) from Nicolas Fraiman and Michael Nisenzon, *Exact recovery for seeded graph matching*
(`arXiv:2602.06832`).

## Main declarations

- `isolatedIntersectSet`, `hardIsolatedSet`, `hardIsolatedSet_subset_isolatedIntersectSet`.
- `iSize_mean_concentration`, `iSize_concentration`.

## Source correspondence

- `graph_matching.tex`, Section 4.1 (`lem:i_size`, Definition of Hard isolated vertices).
-/

@[expose] public section

namespace Papers.arxiv_2602_06832

open MeasureTheory ProbabilityTheory unitInterval Filter
open scoped ENNReal NNReal

/-! ### 1. Isolated intersection sets `I` and `J` -/

section IsolatedSets

/-- Unrevealed vertices isolated in the intersection graph `(A ∧ B^π)` under the true
correspondence `π`: `I := {u ∈ U | ∀ v, ¬ (A(u, v) ∧ B(π u, π v))}`. -/
noncomputable def isolatedIntersectSet {V : Type*} [Fintype V] [DecidableEq V]
    (ω : SCBMOmega V) (R : Finset V) (π : Equiv.Perm V) : Finset V := by
  classical
  exact (unrevealedSet R).filter fun u ↦
    ∀ v : V, ¬ ((graphA ω).Adj u v ∧ (graphB π ω).Adj (π u) (π v))

lemma isolatedIntersectSet_def {V : Type*} [Fintype V] [DecidableEq V]
    (ω : SCBMOmega V) (R : Finset V) (π : Equiv.Perm V) :
    isolatedIntersectSet ω R π = by
      classical
      exact (unrevealedSet R).filter fun u ↦
        ∀ v : V, ¬ ((graphA ω).Adj u v ∧ (graphB π ω).Adj (π u) (π v)) := rfl

@[simp, grind =]
lemma mem_isolatedIntersectSet {V : Type*} [Fintype V] [DecidableEq V]
    (ω : SCBMOmega V) (R : Finset V) (π : Equiv.Perm V) (u : V) :
    u ∈ isolatedIntersectSet ω R π ↔
      u ∈ unrevealedSet R ∧ ∀ v : V, ¬ ((graphA ω).Adj u v ∧ (graphB π ω).Adj (π u) (π v)) := by
  classical
  simp [isolatedIntersectSet]

lemma isolatedIntersectSet_subset_unrevealedSet {V : Type*} [Fintype V] [DecidableEq V]
    (ω : SCBMOmega V) (R : Finset V) (π : Equiv.Perm V) :
    isolatedIntersectSet ω R π ⊆ unrevealedSet R :=
  fun u hu ↦ (mem_isolatedIntersectSet ω R π u).mp hu |>.1

lemma mem_isolatedIntersectSet_iff_sum_zero {V : Type*} [Fintype V] [DecidableEq V]
    (ω : SCBMOmega V) (R : Finset V) (π : Equiv.Perm V) (u : V)
    [DecidableRel (graphA ω).Adj] [DecidableRel (graphB π ω).Adj] :
    u ∈ isolatedIntersectSet ω R π ↔
      u ∈ unrevealedSet R ∧
        ∑ v : V, (if (graphA ω).Adj u v ∧ (graphB π ω).Adj (π u) (π v)
          then (1 : ℕ) else 0) = 0 := by
  rw [mem_isolatedIntersectSet, Finset.sum_eq_zero_iff]
  refine and_congr_right fun _ ↦ ⟨fun h v _ ↦ ite_eq_right (h v), fun h v ↦ ?_⟩
  have hv := h v (Finset.mem_univ v)
  by_contra hcov; rw [ite_eq_left hcov] at hv; exact Nat.one_ne_zero hv

lemma mem_isolatedIntersectSet_iff_graphBPrime {V : Type*} [Fintype V] [DecidableEq V]
    (ω : SCBMOmega V) (R : Finset V) (π : Equiv.Perm V) (u : V) :
    u ∈ isolatedIntersectSet ω R π ↔
      u ∈ unrevealedSet R ∧ ∀ v : V, ¬ ((graphA ω).Adj u v ∧ (graphBPrime ω).Adj u v) := by
  simp only [mem_isolatedIntersectSet, graphB_adj_perm]

/-- Hard-isolated vertices `J ⊆ I`: unrevealed vertices `u ∈ I` having no `A`-edges to `U`,
no `B`-edges from `π u` to `V \ π(R)`, and no `B(w, π r)` edge whenever `A(u, r)` holds for
`w ∈ V \ π(R)` and `r ∈ R`. -/
noncomputable def hardIsolatedSet {V : Type*} [Fintype V] [DecidableEq V]
    (ω : SCBMOmega V) (R : Finset V) (π : Equiv.Perm V) : Finset V := by
  classical
  exact (isolatedIntersectSet ω R π).filter fun u ↦
    (∀ v ∈ unrevealedSet R, ¬ (graphA ω).Adj u v) ∧
    (∀ w ∈ unrevealedTarget R π, ¬ (graphB π ω).Adj (π u) w) ∧
    (∀ w ∈ unrevealedTarget R π, ∀ r ∈ R, (graphA ω).Adj u r → ¬ (graphB π ω).Adj w (π r))

lemma hardIsolatedSet_def {V : Type*} [Fintype V] [DecidableEq V]
    (ω : SCBMOmega V) (R : Finset V) (π : Equiv.Perm V) :
    hardIsolatedSet ω R π = by
      classical
      exact (isolatedIntersectSet ω R π).filter fun u ↦
        (∀ v ∈ unrevealedSet R, ¬ (graphA ω).Adj u v) ∧
        (∀ w ∈ unrevealedTarget R π, ¬ (graphB π ω).Adj (π u) w) ∧
        (∀ w ∈ unrevealedTarget R π, ∀ r ∈ R,
          (graphA ω).Adj u r → ¬ (graphB π ω).Adj w (π r)) := rfl

@[simp, grind =]
lemma mem_hardIsolatedSet {V : Type*} [Fintype V] [DecidableEq V]
    (ω : SCBMOmega V) (R : Finset V) (π : Equiv.Perm V) (u : V) :
    u ∈ hardIsolatedSet ω R π ↔
      u ∈ isolatedIntersectSet ω R π ∧
      (∀ v ∈ unrevealedSet R, ¬ (graphA ω).Adj u v) ∧
      (∀ w ∈ unrevealedTarget R π, ¬ (graphB π ω).Adj (π u) w) ∧
      (∀ w ∈ unrevealedTarget R π, ∀ r ∈ R,
        (graphA ω).Adj u r → ¬ (graphB π ω).Adj w (π r)) := by
  classical simp [hardIsolatedSet]

lemma hardIsolatedSet_subset_isolatedIntersectSet {V : Type*} [Fintype V] [DecidableEq V]
    (ω : SCBMOmega V) (R : Finset V) (π : Equiv.Perm V) :
    hardIsolatedSet ω R π ⊆ isolatedIntersectSet ω R π :=
  fun u hu ↦ (mem_hardIsolatedSet ω R π u).mp hu |>.1

lemma hardIsolatedSet_subset_unrevealedSet {V : Type*} [Fintype V] [DecidableEq V]
    (ω : SCBMOmega V) (R : Finset V) (π : Equiv.Perm V) :
    hardIsolatedSet ω R π ⊆ unrevealedSet R :=
  (hardIsolatedSet_subset_isolatedIntersectSet ω R π).trans
    (isolatedIntersectSet_subset_unrevealedSet ω R π)

lemma mem_hardIsolatedSet_iff_graphBPrime {V : Type*} [Fintype V] [DecidableEq V]
    (ω : SCBMOmega V) (R : Finset V) (π : Equiv.Perm V) (u : V) :
    u ∈ hardIsolatedSet ω R π ↔
      u ∈ isolatedIntersectSet ω R π ∧
      (∀ v ∈ unrevealedSet R, ¬ (graphA ω).Adj u v) ∧
      (∀ v ∈ unrevealedSet R, ¬ (graphBPrime ω).Adj u v) ∧
      (∀ y ∈ unrevealedSet R, ∀ r ∈ R,
        (graphA ω).Adj u r → ¬ (graphBPrime ω).Adj y r) := by
  rw [mem_hardIsolatedSet]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun ⟨hB, hcr⟩ ↦ ?_, fun ⟨hB, hcr⟩ ↦ ?_⟩
  · refine ⟨fun v hv ↦ ?_, fun y hy r hr hA ↦ ?_⟩
    · simpa [graphB_adj_perm] using hB (π v) (permRestrictToTarget R π ⟨v, hv⟩).2
    · simpa [graphB_adj_perm] using hcr (π y) (permRestrictToTarget R π ⟨y, hy⟩).2 r hr hA
  · refine ⟨fun w hw ↦ ?_, fun w hw r hr hA ↦ ?_⟩
    · set y := (permRestrictToTarget R π).symm ⟨w, hw⟩
      have hyw : π y.1 = w := congrArg Subtype.val ((permRestrictToTarget R π).apply_symm_apply _)
      rw [← hyw, graphB_adj_perm]; exact hB y.1 y.2
    · set y := (permRestrictToTarget R π).symm ⟨w, hw⟩
      have hyw : π y.1 = w := congrArg Subtype.val ((permRestrictToTarget R π).apply_symm_apply _)
      rw [← hyw, graphB_adj_perm]; exact hcr y.1 y.2 r hr hA

end IsolatedSets

/-! ### 2. Second-moment concentration of `|I|` -/

section ISizeConcentration

/-- Finset of all unordered non-diagonal edge slots incident to vertex `u`. -/
def incidentEdges {V : Type*} [Fintype V] [DecidableEq V] (u : V) : Finset (EdgeIndex V) :=
  Finset.univ.filter fun e ↦ u ∈ e.1

lemma incidentEdges_def {V : Type*} [Fintype V] [DecidableEq V] (u : V) :
    incidentEdges u = Finset.univ.filter fun e : EdgeIndex V ↦ u ∈ e.1 := rfl

@[simp, grind =]
lemma mem_incidentEdges {V : Type*} [Fintype V] [DecidableEq V] (u : V) (e : EdgeIndex V) :
    e ∈ incidentEdges u ↔ u ∈ e.1 := by simp [incidentEdges]

lemma mkEdgeIndex_mem_incidentEdges {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (h : u ≠ v) : mkEdgeIndex h ∈ incidentEdges u := by
  simp [incidentEdges, mkEdgeIndex_val]

private lemma inter_incidentEdges_eq_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {u v : V} (huv : u ≠ v) : incidentEdges u ∩ incidentEdges v = {mkEdgeIndex huv} := by
  ext e
  simp only [Finset.mem_inter, mem_incidentEdges, Finset.mem_singleton, Subtype.ext_iff,
    mkEdgeIndex_val]
  exact Sym2.mem_and_mem_iff huv

private lemma prod_incidentEdges {V : Type*} [Fintype V] [DecidableEq V] {M : Type*}
    [CommMonoid M] (u : V) (f : EdgeIndex V → M) :
    ∏ e ∈ incidentEdges u, f e =
      ∏ v ∈ Finset.univ.erase u, if h : u = v then 1 else f (mkEdgeIndex h) := by
  refine Finset.prod_bij'
    (fun e he ↦ Sym2.Mem.other ((Finset.mem_filter.mp he).2))
    (fun v hv ↦ mkEdgeIndex (Finset.ne_of_mem_erase hv).symm)
    (fun e he ↦ Finset.mem_erase.mpr
      ⟨Sym2.other_ne e.2 (Finset.mem_filter.mp he).2, Finset.mem_univ _⟩)
    (fun v hv ↦ mkEdgeIndex_mem_incidentEdges (Finset.ne_of_mem_erase hv).symm)
    (fun e he ↦ Subtype.ext (Sym2.other_spec (Finset.mem_filter.mp he).2))
    (fun v hv ↦ by
      have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
      rcases Sym2.eq_iff.mp (Sym2.other_spec (by simp : u ∈ (mkEdgeIndex huv).1)) with
        ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd h1 huv)
    (fun e he ↦ by
      have hu := (Finset.mem_filter.mp he).2
      rw [dite_eq_right (fun h ↦ absurd h (Sym2.other_ne e.2 hu).symm)]
      exact congrArg f (Subtype.ext (Sym2.other_spec hu).symm))

/-- Complement of `(true, true, true)` in `Bool × Bool × Bool`: event that an edge is absent from
the intersection graph `A ∧ B'`. -/
def badEdgeTripleSet : Set (Bool × Bool × Bool) :=
  {t | ¬ (t.1 = true ∧ t.2.1 = true ∧ t.2.2 = true)}

lemma badEdgeTripleSet_def :
    badEdgeTripleSet = {t : Bool × Bool × Bool | ¬ (t.1 = true ∧ t.2.1 = true ∧ t.2.2 = true)} :=
  rfl

lemma setOf_mem_isolatedIntersectSet_eq_biInter {V : Type*} [Fintype V] [DecidableEq V]
    {R : Finset V} (π : Equiv.Perm V) {u : V} (hu : u ∈ unrevealedSet R) :
    {ω : SCBMOmega V | u ∈ isolatedIntersectSet ω R π} =
      ⋂ e ∈ incidentEdges u, (fun ω : SCBMOmega V ↦ ω e) ⁻¹' badEdgeTripleSet := by
  ext ω
  simp only [mem_isolatedIntersectSet_iff_graphBPrime, hu, true_and, Set.mem_ofPred_eq,
    Set.mem_iInter, Set.mem_preimage, badEdgeTripleSet, mem_incidentEdges]
  refine ⟨fun h e hu_in ↦ ?_, fun h v ↦ ?_⟩
  · have hne : u ≠ Sym2.Mem.other hu_in := (Sym2.other_ne e.2 hu_in).symm
    have hev : mkEdgeIndex hne = e := Subtype.ext (Sym2.other_spec hu_in)
    have hadj := h (Sym2.Mem.other hu_in)
    rw [graphA_adj_of_ne ω hne, graphBPrime_adj_of_ne ω hne, hev] at hadj; tauto
  · by_cases huv : u = v
    · subst huv; simp
    · have hadj := h (mkEdgeIndex huv) (by simp)
      rw [graphA_adj_of_ne ω huv, graphBPrime_adj_of_ne ω huv]; tauto

lemma edgeTripleMeasure_real_badEdgeTripleSet (q s : unitInterval) :
    (edgeTripleMeasure q s).real badEdgeTripleSet = 1 - (q : ℝ) * (s : ℝ) ^ 2 := by
  have hcompl : badEdgeTripleSet =
      {t : Bool × Bool × Bool | t.1 = true ∧ t.2.1 = true ∧ t.2.2 = true}ᶜ := rfl
  rw [hcompl, measureReal_compl (.of_discrete), probReal_univ, edgeTripleMeasure_real_AB]

private lemma scbmBaseMeasure_real_iInter_bad {V : Type*} [Fintype V] [DecidableEq V]
    (q : EdgeIndex V → unitInterval) (s : unitInterval) (S : Finset (EdgeIndex V)) :
    (scbmBaseMeasure q s).real
        (⋂ e ∈ S, (fun ω : SCBMOmega V ↦ ω e) ⁻¹' badEdgeTripleSet) =
      ∏ e ∈ S, (1 - (q e : ℝ) * (s : ℝ) ^ 2) := by
  rw [measureReal_def, (iIndepFun_eval_scbmBaseMeasure q s).measure_inter_preimage_eq_mul
    S (sets := fun _ ↦ badEdgeTripleSet) (fun _ _ ↦ .of_discrete), ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [← measureReal_def, ← map_measureReal_apply (measurable_pi_apply e) .of_discrete,
    map_eval_scbmBaseMeasure, edgeTripleMeasure_real_badEdgeTripleSet]

lemma scbmBaseMeasure_real_mem_isolatedIntersectSet {V : Type*} [Fintype V] [DecidableEq V]
    (q : EdgeIndex V → unitInterval) (s : unitInterval) {R : Finset V} (π : Equiv.Perm V)
    {u : V} (hu : u ∈ unrevealedSet R) :
    (scbmBaseMeasure q s).real {ω | u ∈ isolatedIntersectSet ω R π} =
      ∏ e ∈ incidentEdges u, (1 - (q e : ℝ) * (s : ℝ) ^ 2) := by
  rw [setOf_mem_isolatedIntersectSet_eq_biInter π hu, scbmBaseMeasure_real_iInter_bad]

private lemma scbmBaseMeasure_real_inter_mul_eq {V : Type*} [Fintype V] [DecidableEq V]
    (q : EdgeIndex V → unitInterval) (s : unitInterval) {R : Finset V} (π : Equiv.Perm V)
    {u v : V} (hu : u ∈ unrevealedSet R) (hv : v ∈ unrevealedSet R) (huv : u ≠ v) :
    (1 - (q (mkEdgeIndex huv) : ℝ) * (s : ℝ) ^ 2) *
        (scbmBaseMeasure q s).real
          {ω | u ∈ isolatedIntersectSet ω R π ∧ v ∈ isolatedIntersectSet ω R π} =
      (scbmBaseMeasure q s).real {ω | u ∈ isolatedIntersectSet ω R π} *
        (scbmBaseMeasure q s).real {ω | v ∈ isolatedIntersectSet ω R π} := by
  have hinter : {ω : SCBMOmega V | u ∈ isolatedIntersectSet ω R π ∧
      v ∈ isolatedIntersectSet ω R π} =
      ⋂ e ∈ incidentEdges u ∪ incidentEdges v,
        (fun ω : SCBMOmega V ↦ ω e) ⁻¹' badEdgeTripleSet := by
    have hset : {ω : SCBMOmega V | u ∈ isolatedIntersectSet ω R π ∧
        v ∈ isolatedIntersectSet ω R π} =
        {ω | u ∈ isolatedIntersectSet ω R π} ∩ {ω | v ∈ isolatedIntersectSet ω R π} := rfl
    rw [hset, setOf_mem_isolatedIntersectSet_eq_biInter π hu,
      setOf_mem_isolatedIntersectSet_eq_biInter π hv]
    ext ω; simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Finset.mem_union]
    exact ⟨fun ⟨h1, h2⟩ e he ↦ he.elim (h1 e) (h2 e),
      fun h ↦ ⟨fun e he ↦ h e (.inl he), fun e he ↦ h e (.inr he)⟩⟩
  rw [hinter, scbmBaseMeasure_real_iInter_bad,
    scbmBaseMeasure_real_mem_isolatedIntersectSet _ _ _ hu,
    scbmBaseMeasure_real_mem_isolatedIntersectSet _ _ _ hv, mul_comm]
  have hpi := Finset.prod_union_inter (s₁ := incidentEdges u) (s₂ := incidentEdges v)
    (f := fun e ↦ (1 - (q e : ℝ) * (s : ℝ) ^ 2))
  rwa [inter_incidentEdges_eq_singleton huv, Finset.prod_singleton] at hpi

/-- Exact per-vertex isolation probability in `A ∧ B'` on `2m + 2` vertices under balanced
communities. -/
noncomputable def isoVertexProb (m : ℕ) (a b : ℝ) (s : unitInterval) : ℝ :=
  let n : ℝ := (2 * m + 2 : ℕ)
  (1 - (clampUnit (a * Real.log n / n) : ℝ) * (s : ℝ) ^ 2) ^ m *
    (1 - (clampUnit (b * Real.log n / n) : ℝ) * (s : ℝ) ^ 2) ^ (m + 1)

private lemma scbmModelMeasure_real_mem_isolatedIntersectSet_eq {m : ℕ}
    {R : Finset (Fin (2 * m + 2))} {lab : Fin (2 * m + 2) → Bool}
    (hlab : IsBalancedCommunities (Fin (2 * m + 2)) lab)
    (a b : ℝ) (s : unitInterval) (π : Equiv.Perm (Fin (2 * m + 2)))
    {u : Fin (2 * m + 2)} (hu : u ∈ unrevealedSet R) :
    (scbmModelMeasure a b s lab).real {ω | u ∈ isolatedIntersectSet ω R π} =
      isoVertexProb m a b s := by
  rw [scbmModelMeasure_def, scbmBaseMeasure_real_mem_isolatedIntersectSet _ s π hu,
    prod_incidentEdges]
  let pa : ℝ := 1 - (clampUnit (a * Real.log (2 * m + 2 : ℕ) / (2 * m + 2 : ℕ)) : ℝ) * (s : ℝ) ^ 2
  let pb : ℝ := 1 - (clampUnit (b * Real.log (2 * m + 2 : ℕ) / (2 * m + 2 : ℕ)) : ℝ) * (s : ℝ) ^ 2
  have hcongr : ∀ v ∈ Finset.univ.erase u,
      (if h : u = v then (1 : ℝ)
       else 1 - (edgeProb (Fintype.card (Fin (2 * m + 2))) a b lab (mkEdgeIndex h) : ℝ) *
         (s : ℝ) ^ 2) = if lab v = lab u then pa else pb := fun v hv ↦ by
    have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    rw [dite_eq_right (fun h ↦ absurd h huv), edgeProb_mkEdgeIndex, Fintype.card_fin]
    by_cases hlv : lab v = lab u
    · rw [ite_eq_left hlv.symm, ite_eq_left hlv]
    · rw [ite_eq_right (Ne.symm hlv), ite_eq_right hlv]
  rw [Finset.prod_congr rfl hcongr,
    ← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase u) (fun v ↦ lab v = lab u)]
  have hcard1 : ((Finset.univ.erase u).filter fun v ↦ lab v = lab u).card = m := by
    have hsplit : (Finset.univ.filter fun v ↦ lab v = lab u) =
        insert u ((Finset.univ.erase u).filter fun v ↦ lab v = lab u) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase, ne_eq]; tauto
    have htot := card_filter_eq_div_two_of_isBalancedCommunities hlab (lab u)
    rw [Fintype.card_fin, hsplit, Finset.card_insert_of_notMem (by simp)] at htot; omega
  have hcard2 : ((Finset.univ.erase u).filter fun v ↦ ¬ (lab v = lab u)).card = m + 1 := by
    have heq : (Finset.univ.filter fun v ↦ lab v = !(lab u)) =
        (Finset.univ.erase u).filter fun v ↦ ¬ (lab v = lab u) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      by_cases hvu : v = u
      · simp [hvu]
      · simp [hvu]; cases lab u <;> cases lab v <;> simp
    rw [← heq, card_filter_eq_div_two_of_isBalancedCommunities hlab (!(lab u)), Fintype.card_fin]
    omega
  rw [Finset.prod_congr rfl fun x hx ↦ ite_eq_left (Finset.mem_filter.mp hx).2,
    Finset.prod_const, hcard1,
    Finset.prod_congr rfl fun x hx ↦ ite_eq_right (Finset.mem_filter.mp hx).2,
    Finset.prod_const, hcard2]; rfl

lemma integral_card_finset_indicator {V : Type*} [Fintype V] [DecidableEq V]
    (P : Measure (SCBMOmega V)) [IsFiniteMeasure P] (R : Finset V)
    (F : SCBMOmega V → Finset V) (hF : ∀ ω, F ω ⊆ unrevealedSet R) :
    ∫ ω : SCBMOmega V, ((F ω).card : ℝ) ∂P = ∑ u ∈ unrevealedSet R, P.real {ω | u ∈ F ω} := by
  have hsum : (fun ω : SCBMOmega V ↦ ((F ω).card : ℝ)) =
      fun ω ↦ ∑ u ∈ unrevealedSet R, Set.indicator {ω | u ∈ F ω} 1 ω := by
    ext ω
    have hsub : F ω = (unrevealedSet R).filter (fun u ↦ u ∈ F ω) := by
      ext u; simp only [Finset.mem_filter]; exact iff_and_self.mpr fun hu ↦ hF ω hu
    conv_lhs => rw [hsub, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u ∈ F ω <;> simp [Set.indicator, hu]
  rw [hsum, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  exact Finset.sum_congr rfl fun _ _ ↦
    integral_indicator_one (Set.Finite.measurableSet (Set.toFinite _))

lemma integral_card_isolatedIntersectSet_eq {m : ℕ}
    {R : Finset (Fin (2 * m + 2))} {lab : Fin (2 * m + 2) → Bool}
    (hlab : IsBalancedCommunities (Fin (2 * m + 2)) lab)
    (a b : ℝ) (s : unitInterval) (π : Equiv.Perm (Fin (2 * m + 2))) :
    ∫ ω, ((isolatedIntersectSet ω R π).card : ℝ) ∂scbmModelMeasure a b s lab =
      ((unrevealedSet R).card : ℝ) * isoVertexProb m a b s := by
  rw [integral_card_finset_indicator _ R _
      (fun ω ↦ isolatedIntersectSet_subset_unrevealedSet ω R π),
    Finset.sum_congr rfl fun u hu ↦
      scbmModelMeasure_real_mem_isolatedIntersectSet_eq hlab a b s π hu,
    Finset.sum_const, nsmul_eq_mul]

private lemma variance_card_isolatedIntersectSet_le {V : Type*} [Fintype V] [DecidableEq V]
    (q : EdgeIndex V → unitInterval) (s : unitInterval) (R : Finset V) (π : Equiv.Perm V)
    {M : ℝ} (hM0 : 0 ≤ M) (hMhalf : M ≤ 1 / 2)
    (hM : ∀ e : EdgeIndex V, (q e : ℝ) * (s : ℝ) ^ 2 ≤ M) :
    let P := scbmBaseMeasure q s
    let mu := ∫ ω, ((isolatedIntersectSet ω R π).card : ℝ) ∂P
    Var[fun ω ↦ ((isolatedIntersectSet ω R π).card : ℝ); P] ≤ mu + 2 * M * mu ^ 2 := by
  intro P mu
  let X : V → SCBMOmega V → ℝ := fun u ω ↦ Set.indicator {ω | u ∈ isolatedIntersectSet ω R π} 1 ω
  have hsum_fn :
      (fun ω ↦ ((isolatedIntersectSet ω R π).card : ℝ)) = ∑ u ∈ unrevealedSet R, X u := by
    ext ω; simp only [Finset.sum_apply, X]
    have hsub : isolatedIntersectSet ω R π =
        (unrevealedSet R).filter (fun u ↦ u ∈ isolatedIntersectSet ω R π) := by
      ext u; simp only [Finset.mem_filter]
      exact iff_and_self.mpr fun hu ↦ isolatedIntersectSet_subset_unrevealedSet ω R π hu
    conv_lhs => rw [hsub, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u ∈ isolatedIntersectSet ω R π <;> simp [Set.indicator, hu]
  have hmem : ∀ u ∈ unrevealedSet R, MemLp (X u) 2 P := fun _ _ ↦
    MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_of_finite _)) 1
      (.of_forall fun ω ↦ by simp only [X, Set.indicator, Pi.one_apply]; split_ifs <;> norm_num)
  have hmu_eq : mu = ∑ u ∈ unrevealedSet R, P.real {ω | u ∈ isolatedIntersectSet ω R π} :=
    integral_card_finset_indicator P R _ (fun ω ↦ isolatedIntersectSet_subset_unrevealedSet ω R π)
  rw [hsum_fn, variance_sum' hmem]
  have hcov_le : ∀ u ∈ unrevealedSet R, ∀ v ∈ unrevealedSet R, cov[X u, X v; P] ≤
      (if u = v then P.real {ω | u ∈ isolatedIntersectSet ω R π} else 0) +
        2 * M * P.real {ω | u ∈ isolatedIntersectSet ω R π} *
          P.real {ω | v ∈ isolatedIntersectSet ω R π} := by
    intro u hu v hv; rw [covariance_eq_sub (hmem u hu) (hmem v hv)]
    have hEX : ∀ w, ∫ ω, X w ω ∂P = P.real {ω | w ∈ isolatedIntersectSet ω R π} := fun w ↦ by
      simp [X, integral_indicator_one (Set.Finite.measurableSet (Set.toFinite _))]
    have hprod_eq : ∫ ω, (X u * X v) ω ∂P =
        P.real {ω | u ∈ isolatedIntersectSet ω R π ∧ v ∈ isolatedIntersectSet ω R π} := by
      have hind : (X u * X v) = Set.indicator
          {ω | u ∈ isolatedIntersectSet ω R π ∧ v ∈ isolatedIntersectSet ω R π} 1 := by
        ext ω; simp only [Pi.mul_apply, X, Set.indicator, Pi.one_apply, Set.mem_ofPred_eq]
        by_cases huω : u ∈ isolatedIntersectSet ω R π <;>
          by_cases hvω : v ∈ isolatedIntersectSet ω R π <;> simp [huω, hvω]
      rw [hind, integral_indicator_one (Set.Finite.measurableSet (Set.toFinite _))]
    rw [hEX u, hEX v, hprod_eq]
    by_cases huv : u = v
    · subst huv; rw [ite_eq_left rfl, show {ω : SCBMOmega V | u ∈ isolatedIntersectSet ω R π ∧
        u ∈ isolatedIntersectSet ω R π} = {ω | u ∈ isolatedIntersectSet ω R π} by ext; simp]
      nlinarith [sq_nonneg (P.real {ω | u ∈ isolatedIntersectSet ω R π}),
        measureReal_nonneg (μ := P) (s := {ω | u ∈ isolatedIntersectSet ω R π})]
    · rw [ite_eq_right huv]
      have hmul := scbmBaseMeasure_real_inter_mul_eq q s π hu hv huv
      have hpuv_nn : 0 ≤ P.real
          {ω | u ∈ isolatedIntersectSet ω R π ∧ v ∈ isolatedIntersectSet ω R π} :=
        measureReal_nonneg
      dsimp [P] at hmul ⊢
      have hbound_uv := le_trans (mul_le_mul_of_nonneg_right (by
        have := hM (mkEdgeIndex huv); linarith :
        (1 / 2 : ℝ) ≤ 1 - (q (mkEdgeIndex huv) : ℝ) * (s : ℝ) ^ 2) hpuv_nn) hmul.le
      nlinarith [mul_le_mul_of_nonneg_right (hM (mkEdgeIndex huv)) hpuv_nn,
        mul_le_mul_of_nonneg_left hbound_uv (by linarith : 0 ≤ 2 * M)]
  calc ∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedSet R, cov[X u, X v; P]
      ≤ ∑ u ∈ unrevealedSet R, ∑ v ∈ unrevealedSet R,
          ((if u = v then P.real {ω | u ∈ isolatedIntersectSet ω R π} else 0) +
            2 * M * P.real {ω | u ∈ isolatedIntersectSet ω R π} *
              P.real {ω | v ∈ isolatedIntersectSet ω R π}) :=
        Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ hcov_le u hu v hv
    _ = mu + 2 * M * mu ^ 2 := by
        simp_rw [Finset.sum_add_distrib]; congr 1
        · rw [hmu_eq]
          exact Finset.sum_congr rfl fun u hu ↦ by rw [Finset.sum_ite_eq, ite_eq_left hu]
        · rw [hmu_eq, pow_two]; simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma tendsto_two_mul_add_two_atTop :
    Tendsto (fun m : ℕ ↦ ((2 * m + 2 : ℕ) : ℝ)) atTop atTop :=
  tendsto_atTop_atTop.mpr fun B ↦ ⟨Nat.ceil (max B 0), fun m hm ↦ by
    have := le_trans (le_max_left B 0) (Nat.le_ceil (max B 0))
    have := (Nat.cast_le (α := ℝ)).mpr hm; push_cast; linarith⟩

private lemma tendsto_log_div_two_mul_add_two :
    Tendsto (fun m : ℕ ↦ Real.log ((2 * m + 2 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ))
      atTop (nhds 0) :=
  ((isLittleO_log_rpow_rpow_atTop 1 zero_lt_one).tendsto_div_nhds_zero.comp
    tendsto_two_mul_add_two_atTop).congr' (.of_forall fun m ↦ by simp)

/-- Upper bound `max a b * log n / n` on the parent SBM edge probability at `n = 2m + 2`. -/
noncomputable def maxEdgeProb (m : ℕ) (a b : ℝ) : ℝ :=
  max a b * Real.log ((2 * m + 2 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ)

lemma maxEdgeProb_def (m : ℕ) (a b : ℝ) :
    maxEdgeProb m a b = max a b * Real.log ((2 * m + 2 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ) := rfl

lemma maxEdgeProb_nonneg {m : ℕ} {a b : ℝ} (ha : 0 ≤ a) : 0 ≤ maxEdgeProb m a b := by
  have hn : (2 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by norm_cast; omega
  have hlog : 0 ≤ Real.log ((2 * m + 2 : ℕ) : ℝ) := (Real.log_pos (by linarith)).le
  have hmax : 0 ≤ max a b := le_trans ha (le_max_left a b)
  dsimp [maxEdgeProb]; positivity

lemma maxEdgeProb_tendsto (a b : ℝ) :
    Tendsto (fun m ↦ maxEdgeProb m a b) atTop (nhds 0) :=
  (by simpa using tendsto_const_nhds.mul tendsto_log_div_two_mul_add_two :
    Tendsto (fun m : ℕ ↦
      max a b * (Real.log ((2 * m + 2 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ))) atTop (nhds 0)).congr
    fun m ↦ by simp [maxEdgeProb, mul_div_assoc]

lemma edgeProb_le_maxEdgeProb {m : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hm : maxEdgeProb m a b ≤ 1) (lab : Fin (2 * m + 2) → Bool)
    (e : EdgeIndex (Fin (2 * m + 2))) :
    (edgeProb (Fintype.card (Fin (2 * m + 2))) a b lab e : ℝ) ≤ maxEdgeProb m a b := by
  let n := 2 * m + 2; rcases e with ⟨⟨u, v⟩, huv⟩
  have hne : u ≠ v := by simpa using huv
  rw [show (⟨s(u, v), huv⟩ : EdgeIndex (Fin n)) = mkEdgeIndex hne from rfl,
    edgeProb_mkEdgeIndex, Fintype.card_fin]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by dsimp [n]; norm_cast; omega
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hq0 : 0 ≤ (if lab u = lab v then a else b) * Real.log (n : ℝ) / (n : ℝ) := by
    split_ifs <;> positivity
  have hqM : (if lab u = lab v then a else b) * Real.log (n : ℝ) / (n : ℝ) ≤
      maxEdgeProb m a b := by
    dsimp [maxEdgeProb]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by
      split_ifs <;> [exact le_max_left a b; exact le_max_right a b]) hlog_pos.le) hn_pos.le
  rw [coe_clampUnit_of_mem hq0 (le_trans hqM hm)]; exact hqM

private lemma isoVertexProb_nonneg (m : ℕ) (a b : ℝ) (s : unitInterval) :
    0 ≤ isoVertexProb m a b s := by
  let n : ℝ := (2 * m + 2 : ℕ)
  have hs2 : (s : ℝ) ^ 2 ≤ 1 := by nlinarith [unitInterval.nonneg s, unitInterval.le_one s]
  have hterm : ∀ x : ℝ, 0 ≤ 1 - (clampUnit x : ℝ) * (s : ℝ) ^ 2 := fun x ↦ by
    have := unitInterval.le_one (clampUnit x); have := unitInterval.nonneg (clampUnit x)
    nlinarith [sq_nonneg (s : ℝ)]
  exact mul_nonneg (pow_nonneg (hterm _) m) (pow_nonneg (hterm _) (m + 1))

private lemma pow_one_sub_ge_exp_neg {x η : ℝ} (hx0 : 0 ≤ x) (hxη : x ≤ η) (hη : η < 1) (k : ℕ) :
    Real.exp (- (k : ℝ) * (x / (1 - η))) ≤ (1 - x) ^ k := by
  have hx1 : 0 < 1 - x := by linarith
  have h_exp : 1 / (1 - x) ≤ Real.exp (x / (1 - x)) := by
    rw [show 1 / (1 - x) = x / (1 - x) + 1 by field_simp [hx1.ne']; ring]
    exact Real.add_one_le_exp _
  have h_rec : Real.exp (- (x / (1 - x))) ≤ 1 - x := by
    rw [Real.exp_neg, ← one_div]
    simpa [one_div] using one_div_le_one_div_of_le (by positivity) h_exp
  have h1 : Real.exp (- (x / (1 - η))) ≤ 1 - x := le_trans (Real.exp_le_exp.mpr
    (neg_le_neg (div_le_div_of_nonneg_left hx0 (by linarith : 0 < 1 - η) (by linarith)))) h_rec
  rw [show - (k : ℝ) * (x / (1 - η)) = (k : ℝ) * (- (x / (1 - η))) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h1 k

private lemma pow_one_sub_le_exp_neg {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    (1 - x) ^ k ≤ Real.exp (- (k : ℝ) * x) := by
  rw [show - (k : ℝ) * x = (k : ℝ) * (-x) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg x) k

private lemma isoVertexProb_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : unitInterval)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m : ℕ in atTop,
      let n : ℝ := ((2 * m + 2 : ℕ) : ℝ)
      n ^ (-((a + b) / 2) * (s : ℝ) ^ 2 - δ) ≤ isoVertexProb m a b s ∧
        isoVertexProb m a b s ≤ n ^ (-((a + b) / 2) * (s : ℝ) ^ 2 + δ) := by
  have hM_tendsto := maxEdgeProb_tendsto a b
  have hratio : Tendsto (fun m : ℕ ↦ ((a + b) / 2) * (s : ℝ) ^ 2 / (1 - maxEdgeProb m a b))
      atTop (nhds (((a + b) / 2) * (s : ℝ) ^ 2)) := by
    have hdiv := (tendsto_const_nhds (x := ((a + b) / 2) * (s : ℝ) ^ 2)).div
      (tendsto_const_nhds.sub hM_tendsto) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [sub_zero, div_one] at hdiv; exact hdiv
  have ha_tendsto : Tendsto (fun m : ℕ ↦ a * (s : ℝ) ^ 2 / ((2 * m + 2 : ℕ) : ℝ))
      atTop (nhds 0) := by simpa using tendsto_const_nhds.div_atTop tendsto_two_mul_add_two_atTop
  filter_upwards [hM_tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    hratio.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ)),
    ha_tendsto.eventually (gt_mem_nhds hδ)] with m hm_half hm_ratio hm_a
  dsimp only; set n : ℝ := ((2 * m + 2 : ℕ) : ℝ)
  have hn_ge2 : (2 : ℝ) ≤ n := by dsimp [n]; norm_cast; omega
  have hn_pos : 0 < n := by linarith
  have hlog_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have ha0 : 0 ≤ a * Real.log n / n := by positivity
  have hb0 : 0 ≤ b * Real.log n / n := by positivity
  have hs0 : 0 ≤ (s : ℝ) ^ 2 := sq_nonneg _
  have hs1 : (s : ℝ) ^ 2 ≤ 1 := by nlinarith [unitInterval.nonneg s, unitInterval.le_one s]
  have hM_eq : maxEdgeProb m a b = max a b * Real.log n / n := rfl
  have hM_lt : max a b * Real.log n / n < 1 / 2 := hM_eq ▸ hm_half
  have ha_le_M : a * Real.log n / n ≤ max a b * Real.log n / n :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left a b) hlog_pos.le) hn_pos.le
  have hb_le_M : b * Real.log n / n ≤ max a b * Real.log n / n :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right a b) hlog_pos.le) hn_pos.le
  have hxa_le : (a * Real.log n / n) * (s : ℝ) ^ 2 ≤ max a b * Real.log n / n :=
    le_trans (mul_le_of_le_one_right ha0 hs1) ha_le_M
  have hxb_le : (b * Real.log n / n) * (s : ℝ) ^ 2 ≤ max a b * Real.log n / n :=
    le_trans (mul_le_of_le_one_right hb0 hs1) hb_le_M
  have hprob_eq : isoVertexProb m a b s =
      (1 - (a * Real.log n / n) * (s : ℝ) ^ 2) ^ m *
        (1 - (b * Real.log n / n) * (s : ℝ) ^ 2) ^ (m + 1) := by
    dsimp only [isoVertexProb]
    change (1 - (clampUnit (a * Real.log n / n) : ℝ) * (s : ℝ) ^ 2) ^ m *
        (1 - (clampUnit (b * Real.log n / n) : ℝ) * (s : ℝ) ^ 2) ^ (m + 1) = _
    rw [coe_clampUnit_of_mem ha0 (by linarith : a * Real.log n / n ≤ 1),
      coe_clampUnit_of_mem hb0 (by linarith : b * Real.log n / n ≤ 1)]
  have hm_cast : (m : ℝ) = n / 2 - 1 := by dsimp [n]; push_cast; ring
  have hm1_cast : ((m + 1 : ℕ) : ℝ) = n / 2 := by dsimp [n]; push_cast; ring
  rw [hprob_eq, Real.rpow_def_of_pos hn_pos, Real.rpow_def_of_pos hn_pos]
  constructor
  · have hM_lt1 : max a b * Real.log n / n < 1 := hM_lt.trans (by norm_num)
    have hexp_mul := mul_le_mul (pow_one_sub_ge_exp_neg (mul_nonneg ha0 hs0) hxa_le hM_lt1 m)
      (pow_one_sub_ge_exp_neg (mul_nonneg hb0 hs0) hxb_le hM_lt1 (m + 1))
      (Real.exp_pos _).le (pow_nonneg (by linarith) _)
    rw [← Real.exp_add] at hexp_mul
    have hM1 : 0 < 1 - maxEdgeProb m a b := by linarith
    have hstep1 := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ m :
      (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ)) (by positivity :
        0 ≤ ((a * Real.log n / n) * (s : ℝ) ^ 2) / (1 - maxEdgeProb m a b))
    have hstep2 : ((m + 1 : ℕ) : ℝ) * (((a * Real.log n / n) * (s : ℝ) ^ 2) /
          (1 - maxEdgeProb m a b)) +
        ((m + 1 : ℕ) : ℝ) * (((b * Real.log n / n) * (s : ℝ) ^ 2) /
          (1 - maxEdgeProb m a b)) =
        Real.log n * (((a + b) / 2) * (s : ℝ) ^ 2 / (1 - maxEdgeProb m a b)) := by
      rw [hm1_cast]; field_simp [hn_pos.ne', hM1.ne']
    have hstep3 := mul_le_mul_of_nonneg_left hm_ratio.le hlog_pos.le
    rw [← hM_eq] at hexp_mul
    exact le_trans (Real.exp_le_exp.mpr (by linarith)) hexp_mul
  · have hexp_mul := mul_le_mul
      (pow_one_sub_le_exp_neg (by linarith : (a * Real.log n / n) * (s : ℝ) ^ 2 ≤ 1) m)
      (pow_one_sub_le_exp_neg (by linarith : (b * Real.log n / n) * (s : ℝ) ^ 2 ≤ 1) (m + 1))
      (pow_nonneg (by linarith) _) (Real.exp_pos _).le
    rw [← Real.exp_add] at hexp_mul
    have heq_alg : -(m : ℝ) * ((a * Real.log n / n) * (s : ℝ) ^ 2) +
        -((m + 1 : ℕ) : ℝ) * ((b * Real.log n / n) * (s : ℝ) ^ 2) =
        Real.log n * (-((a + b) / 2) * (s : ℝ) ^ 2 + a * (s : ℝ) ^ 2 / n) := by
      rw [hm_cast, hm1_cast]; field_simp [hn_pos.ne']; ring
    exact le_trans hexp_mul (Real.exp_le_exp.mpr
      (by rw [heq_alg]; exact mul_le_mul_of_nonneg_left (by linarith) hlog_pos.le))

lemma unrevealed_card_eventually_bounds {α : ℝ} {Rseq : (n : ℕ) → Finset (Fin n)}
    {labSeq : (n : ℕ) → Fin n → Bool} (hseq : IsAdmissibleSCBMSeq α Rseq labSeq) :
    ∀ᶠ m : ℕ in atTop,
      let n : ℝ := ((2 * m + 2 : ℕ) : ℝ)
      (1 / 2 : ℝ) * n ^ (1 - α) ≤ ((unrevealedSet (Rseq (2 * m + 2))).card : ℝ) ∧
        ((unrevealedSet (Rseq (2 * m + 2))).card : ℝ) ≤ (4 / 3 : ℝ) * n ^ (1 - α) := by
  filter_upwards [hseq.unrevealed_asymp.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
    hseq.unrevealed_asymp.eventually (gt_mem_nhds (show (1 : ℝ) < 4 / 3 by norm_num))] with m h1 h2
  have hpos : (0 : ℝ) < ((2 * m + 2 : ℕ) : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos (by positivity) _
  exact ⟨(lt_div_iff₀ hpos).mp (by simpa using h1) |>.le,
    (div_lt_iff₀ hpos).mp (by simpa using h2) |>.le⟩

/-- For an admissible SCSBM sequence below the threshold `((a + b) / 2) * s^2 < 1 - α`,
the isolated intersection size `|I|` concentrates around its expectation `E[|I|]` within
`[(1/2) E[|I|], (3/2) E[|I|]]` with probability `1 - o(1)`, uniformly over `π`. -/
theorem iSize_mean_concentration {α : ℝ} {Rseq : (n : ℕ) → Finset (Fin n)}
    {labSeq : (n : ℕ) → Fin n → Bool}
    (hseq : IsAdmissibleSCBMSeq α Rseq labSeq)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : unitInterval)
    (hs_cond : ((a + b) / 2) * (s : ℝ) ^ 2 < 1 - α) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (nhds 0) ∧
      ∀ m (π : Equiv.Perm (Fin (2 * m + 2))),
        let n := 2 * m + 2
        let P := scbmModelMeasure a b s (labSeq n)
        let mu := ∫ ω, ((isolatedIntersectSet ω (Rseq n) π).card : ℝ) ∂P
        P.real {ω | (1 / 2 : ℝ) * mu ≤ ((isolatedIntersectSet ω (Rseq n) π).card : ℝ) ∧
          ((isolatedIntersectSet ω (Rseq n) π).card : ℝ) ≤ (3 / 2 : ℝ) * mu} ≥ 1 - err m := by
  let M : ℕ → ℝ := fun m ↦ maxEdgeProb m a b
  let muSeq : ℕ → ℝ := fun m ↦ ((unrevealedSet (Rseq (2 * m + 2))).card : ℝ) * isoVertexProb m a b s
  let err : ℕ → ℝ := fun m ↦
    if 0 < muSeq m ∧ M m ≤ 1 / 2 then min 1 (4 * (1 / muSeq m + 2 * M m)) else 1
  have hM_tendsto : Tendsto M atTop (nhds 0) := maxEdgeProb_tendsto a b
  let gap : ℝ := 1 - α - ((a + b) / 2) * (s : ℝ) ^ 2
  have hmu_tendsto : Tendsto muSeq atTop atTop := by
    have hlow : ∀ᶠ m : ℕ in atTop,
        (1 / 2 : ℝ) * ((2 * m + 2 : ℕ) : ℝ) ^ (gap / 2) ≤ muSeq m := by
      filter_upwards [isoVertexProb_bounds ha hb s (half_pos (sub_pos.mpr hs_cond)),
        unrevealed_card_eventually_bounds hseq] with m ⟨hprob_low, _⟩ ⟨hU_card, _⟩
      set n : ℝ := ((2 * m + 2 : ℕ) : ℝ); have hn_pos : 0 < n := by dsimp [n]; positivity
      calc (1 / 2 : ℝ) * n ^ (gap / 2)
          = ((1 / 2 : ℝ) * n ^ (1 - α)) * n ^ (-((a + b) / 2) * (s : ℝ) ^ 2 - gap / 2) := by
            rw [mul_assoc, ← Real.rpow_add hn_pos]; congr 2; dsimp [gap]; ring
        _ ≤ _ := mul_le_mul hU_card hprob_low (Real.rpow_nonneg hn_pos.le _) (by positivity)
    exact tendsto_atTop_mono' atTop hlow (Tendsto.const_mul_atTop (by norm_num)
      ((tendsto_rpow_atTop (half_pos (sub_pos.mpr hs_cond))).comp tendsto_two_mul_add_two_atTop))
  have herr_tendsto : Tendsto err atTop (nhds 0) := by
    have hev : err =ᶠ[atTop] fun m ↦ min 1 (4 * (1 / muSeq m + 2 * M m)) := by
      filter_upwards [hmu_tendsto.eventually_gt_atTop 0,
        hM_tendsto.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with m h1 h2
      exact ite_eq_left ⟨h1, h2⟩
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hmu_tendsto
    have h2 : Tendsto (fun m ↦ (2 : ℝ) * M m) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul hM_tendsto
    have hlim : Tendsto (fun m ↦ min 1 (4 * (1 / muSeq m + 2 * M m))) atTop (nhds 0) := by
      rw [show (0 : ℝ) = min 1 (4 * (0 + 0)) by norm_num]
      exact (tendsto_const_nhds (x := (1 : ℝ))).min ((h1.add h2).const_mul 4)
    exact hlim.congr' hev.symm
  refine ⟨err, herr_tendsto, fun m π ↦ ?_⟩
  let n := 2 * m + 2; let P := scbmModelMeasure a b s (labSeq n); let mu := muSeq m
  have hmu_int : ∫ ω, ((isolatedIntersectSet ω (Rseq n) π).card : ℝ) ∂P = mu :=
    integral_card_isolatedIntersectSet_eq (hseq.balanced_comm n ⟨m + 1, by omega⟩) a b s π
  dsimp only
  change P.real {ω | (1 / 2 : ℝ) * (∫ ω, ((isolatedIntersectSet ω (Rseq n) π).card : ℝ) ∂P) ≤
      ((isolatedIntersectSet ω (Rseq n) π).card : ℝ) ∧
    ((isolatedIntersectSet ω (Rseq n) π).card : ℝ) ≤
      (3 / 2 : ℝ) * (∫ ω, ((isolatedIntersectSet ω (Rseq n) π).card : ℝ) ∂P)} ≥ 1 - err m
  rw [hmu_int]
  by_cases hcond : 0 < mu ∧ M m ≤ 1 / 2
  · rcases hcond with ⟨hmu_pos, hM_half⟩
    rw [show err m = min 1 (4 * (1 / mu + 2 * M m)) from ite_eq_left ⟨hmu_pos, hM_half⟩]
    rcases le_or_gt 1 (4 * (1 / mu + 2 * M m)) with hmin | hmin
    · rw [min_eq_left hmin, sub_self]; exact measureReal_nonneg
    · rw [min_eq_right hmin.le]
      have hvar_le : Var[fun ω ↦ ((isolatedIntersectSet ω (Rseq n) π).card : ℝ); P] ≤
          mu + 2 * M m * mu ^ 2 := by
        have hv := variance_card_isolatedIntersectSet_le
          (edgeProb (Fintype.card (Fin n)) a b (labSeq n)) s (Rseq n) π
          (maxEdgeProb_nonneg ha.le) hM_half fun e ↦
            le_trans (mul_le_of_le_one_right (unitInterval.nonneg _)
              (by nlinarith [unitInterval.nonneg s, unitInterval.le_one s]))
              (edgeProb_le_maxEdgeProb ha hb (by linarith) (labSeq n) e)
        dsimp only at hv; rw [← scbmModelMeasure_def] at hv
        change Var[fun ω ↦ ((isolatedIntersectSet ω (Rseq n) π).card : ℝ); P] ≤
          (∫ ω, ((isolatedIntersectSet ω (Rseq n) π).card : ℝ) ∂P) +
            2 * M m * (∫ ω, ((isolatedIntersectSet ω (Rseq n) π).card : ℝ) ∂P) ^ 2 at hv
        rwa [hmu_int] at hv
      have hmem : MemLp (fun ω ↦ ((isolatedIntersectSet ω (Rseq n) π).card : ℝ)) 2 P :=
        MemLp.of_bound (Measurable.aestronglyMeasurable (measurable_of_finite _))
          (Fintype.card (Fin n) : ℝ) (.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
            exact Nat.cast_le.mpr (Finset.card_le_univ _))
      have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hmem (half_pos hmu_pos)
      rw [hmu_int] at hcheb
      have hcheb_real :
          P.real {ω | mu / 2 ≤ |((isolatedIntersectSet ω (Rseq n) π).card : ℝ) - mu|} ≤
            4 * (1 / mu + 2 * M m) := by
        rw [measureReal_def]
        have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
        rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at htoReal
        have h1 : (mu + 2 * M m * mu ^ 2) / (mu / 2) ^ 2 = 4 * (1 / mu + 2 * M m) := by
          field_simp [hmu_pos.ne']; ring
        exact le_trans htoReal (h1 ▸ div_le_div_of_nonneg_right hvar_le (sq_nonneg _))
      let Good : Set (SCBMOmega (Fin n)) :=
        {ω | (1 / 2 : ℝ) * mu ≤ ((isolatedIntersectSet ω (Rseq n) π).card : ℝ) ∧
          ((isolatedIntersectSet ω (Rseq n) π).card : ℝ) ≤ (3 / 2 : ℝ) * mu}
      have hcompl_sub : Goodᶜ ⊆
          {ω | mu / 2 ≤ |((isolatedIntersectSet ω (Rseq n) π).card : ℝ) - mu|} := fun ω hω ↦ by
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Good, not_and_or, not_le] at hω
        simp only [Set.mem_ofPred_eq]
        rcases hω with hlt | hgt <;>
          [rw [abs_of_nonpos (by linarith)]; rw [abs_of_nonneg (by linarith)]] <;> linarith
      have hcompl_eq : P.real Goodᶜ = 1 - P.real Good := by
        rw [measureReal_compl (Set.Finite.measurableSet (Set.toFinite _)), probReal_univ]
      linarith [le_trans (measureReal_mono hcompl_sub) hcheb_real]
  · rw [show err m = 1 from ite_eq_right hcond, sub_self]; exact measureReal_nonneg

lemma eventually_rpow_bounds_mul_isoVertexProb {α : ℝ} {Rseq : (n : ℕ) → Finset (Fin n)}
    {labSeq : (n : ℕ) → Fin n → Bool} (hseq : IsAdmissibleSCBMSeq α Rseq labSeq)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : unitInterval) {δ : ℝ} (hδ : 0 < δ)
    {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop,
      let n : ℝ := ((2 * m + 2 : ℕ) : ℝ)
      let mu := ((unrevealedSet (Rseq (2 * m + 2))).card : ℝ) * isoVertexProb m a b s
      0 < mu ∧ n ^ (1 - α - ((a + b) / 2) * (s : ℝ) ^ 2 - δ) ≤ c * mu ∧
        (3 / 2 : ℝ) * mu ≤ n ^ (1 - α - ((a + b) / 2) * (s : ℝ) ^ 2 + δ) := by
  let hdelta : ℝ := δ / 2; let K : ℝ := max 2 (2 / c)
  have hpow_large : ∀ᶠ m : ℕ in atTop, K ≤ ((2 * m + 2 : ℕ) : ℝ) ^ hdelta :=
    ((tendsto_rpow_atTop (half_pos hδ)).comp tendsto_two_mul_add_two_atTop).eventually_ge_atTop K
  filter_upwards [isoVertexProb_bounds ha hb s (half_pos hδ),
    unrevealed_card_eventually_bounds hseq, hpow_large] with m ⟨hp_low, hp_upp⟩ ⟨hUl, hUu⟩ hpow
  set n : ℝ := ((2 * m + 2 : ℕ) : ℝ); have hn_pos : 0 < n := by positivity
  have hmu_pos : 0 < ((unrevealedSet (Rseq (2 * m + 2))).card : ℝ) * isoVertexProb m a b s :=
    mul_pos (lt_of_lt_of_le (by positivity) hUl)
      (lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hp_low)
  have hlow_inv : n ^ (-hdelta) ≤ c / 2 := by
    rw [Real.rpow_neg hn_pos.le, inv_le_iff_one_le_mul₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) hpow)
      (by positivity : 0 ≤ c / 2)
    have hEq : (2 / c) * (c / 2) = 1 := by field_simp [hc.ne']
    linarith
  refine ⟨hmu_pos, ?_, ?_⟩
  · have hmul := mul_le_mul hlow_inv
      (mul_le_mul hUl hp_low (Real.rpow_nonneg hn_pos.le _) (by positivity))
      (by positivity) (by positivity : 0 ≤ c / 2)
    have hrw : n ^ (-hdelta) * (n ^ (1 - α) * n ^ (-((a + b) / 2) * (s : ℝ) ^ 2 - hdelta)) =
        n ^ (1 - α - ((a + b) / 2) * (s : ℝ) ^ 2 - δ) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; dsimp [hdelta]; ring
    linarith
  · have hmul := mul_le_mul (le_trans (le_max_left _ _) hpow)
      (mul_le_mul hUu hp_upp (isoVertexProb_nonneg m a b s) (by positivity)) (by positivity)
      (by positivity)
    have hrw : n ^ hdelta * ((4 / 3 : ℝ) * n ^ (1 - α) *
        n ^ (-((a + b) / 2) * (s : ℝ) ^ 2 + hdelta)) =
        (4 / 3 : ℝ) * n ^ (1 - α - ((a + b) / 2) * (s : ℝ) ^ 2 + δ) := by
      have : n ^ hdelta * (n ^ (1 - α) * n ^ (-((a + b) / 2) * (s : ℝ) ^ 2 + hdelta)) =
          n ^ (1 - α - ((a + b) / 2) * (s : ℝ) ^ 2 + δ) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; dsimp [hdelta]; ring
      linarith
    linarith

/-- For an admissible SCSBM sequence below the threshold `((a + b) / 2) * s^2 < 1 - α`,
`|I| = n^{1 - α - ((a + b) / 2) s^2 + o(1)}` with probability `1 - o(1)`, uniformly over `π`. -/
theorem iSize_concentration {α : ℝ} {Rseq : (n : ℕ) → Finset (Fin n)}
    {labSeq : (n : ℕ) → Fin n → Bool}
    (hseq : IsAdmissibleSCBMSeq α Rseq labSeq)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : unitInterval)
    (hs_cond : ((a + b) / 2) * (s : ℝ) ^ 2 < 1 - α) :
    ∀ δ > 0, ∃ err : ℕ → ℝ, Tendsto err atTop (nhds 0) ∧
      ∀ m (π : Equiv.Perm (Fin (2 * m + 2))),
        let n := 2 * m + 2
        (scbmModelMeasure a b s (labSeq n)).real
          {ω | (n : ℝ) ^ (1 - α - ((a + b) / 2) * (s : ℝ) ^ 2 - δ) ≤
              ((isolatedIntersectSet ω (Rseq n) π).card : ℝ) ∧
            ((isolatedIntersectSet ω (Rseq n) π).card : ℝ) ≤
              (n : ℝ) ^ (1 - α - ((a + b) / 2) * (s : ℝ) ^ 2 + δ)} ≥ 1 - err m := by
  intro δ hδ
  obtain ⟨err₀, herr₀_tendsto, herr₀⟩ := iSize_mean_concentration hseq ha hb s hs_cond
  classical
  rcases eventually_atTop.mp (eventually_rpow_bounds_mul_isoVertexProb hseq ha hb s hδ
    (show (0 : ℝ) < 1 / 2 by norm_num)) with ⟨N, hN⟩
  let err : ℕ → ℝ := fun m ↦ if N ≤ m then err₀ m else 1
  refine ⟨err, herr₀_tendsto.congr' (eventually_atTop.mpr ⟨N, fun m hm ↦ by simp [err, hm]⟩),
    fun m π ↦ ?_⟩
  by_cases hm : N ≤ m
  · obtain ⟨_, hlow, hupp⟩ := hN m hm
    rw [show err m = err₀ m by simp [err, hm]]
    have herr_m := herr₀ m π; dsimp only at herr_m
    rw [integral_card_isolatedIntersectSet_eq
      (hseq.balanced_comm (2 * m + 2) ⟨m + 1, by omega⟩) a b s π] at herr_m
    exact le_trans herr_m (measureReal_mono fun ω ⟨h1, h2⟩ ↦ ⟨le_trans hlow h1, le_trans h2 hupp⟩)
  · rw [show err m = 1 by simp [err, hm], sub_self]; exact measureReal_nonneg

end ISizeConcentration

end Papers.arxiv_2602_06832
