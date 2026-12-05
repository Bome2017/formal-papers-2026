module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Munoz George, Humberto
   Muñoz-George, Kevin Muñoz George, "Probabilities of random monomial ideals associated to
   large graphs", arXiv:2601.06739, https://arxiv.org/abs/2601.06739. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2601_06739.Basic

import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Sym.Card
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Moments, Chebyshev Lower Bound, and Threshold for $T = K_3 \sqcup K_3$

This module establishes the first and second moments, Chebyshev lower-tail bound, and threshold
function for the induced subgraph count `inducedSubgraphCount graphT` of the disjoint union of two
triangles $T = K_3 \sqcup K_3$ in the Erdős–Rényi random graph $G(n, p)$:

1. **Cylinder probabilities and disjoint-support independence**:
   exact cylinder formulas under `ProbabilityTheory.erdosRenyiMeasure (Fin n) p` and
   independence of induced-subgraph events on vertex subsets sharing at most one vertex.
2. **Expectation and unordered-component erratum**:
   exact identity
   $\mathbb{E}[Y_T(n, p)] = 10 \binom{n}{6} p^6 (1 - p)^9$
   (`expectation_inducedSubgraphCount_graphT`) together with an explicit witness at $n = 6, p = 1/2$
   (`erratum_expectation_T_counterexample`).
3. **Second-moment overlap analysis and variance bounds**:
   stratified overlap bounds for $|S \cap W| \in \{2, \dots, 6\}$ giving both the $1/4$-sharpened
   bound (`variance_inducedSubgraphCount_graphT_quarter_le`) and the direct 8-term bound
   (`variance_inducedSubgraphCount_graphT`).
4. **Chebyshev lower bound and threshold function**:
   Chebyshev positivity bound (`prob_zero_lt_inducedSubgraphCount_graphT_ge`) and the sharp
   threshold $p (1 - p)^{3/2} = \Theta(1 / n)$ for containing $T$ as an induced subgraph
   (`tendsto_prob_inducedSubgraphCount_graphT_zero`,
   `tendsto_prob_inducedSubgraphCount_graphT_one`).

## Main declarations

- `Papers.arxiv_2601_06739.expectation_inducedSubgraphCount_graphT`: exact expectation of
  `inducedSubgraphCount graphT`.
- `Papers.arxiv_2601_06739.variance_inducedSubgraphCount_graphT_quarter_le`: variance upper bound
  with the sharp $1/4$ prefactor.
- `Papers.arxiv_2601_06739.variance_inducedSubgraphCount_graphT`: eight-term variance upper bound.
- `Papers.arxiv_2601_06739.erratum_expectation_T_counterexample`: counterexample at $n = 6$,
  $p = 1/2$ showing $\mathbb{E}[Y_T(6, 1/2)] = 10 / 2^{15} \neq 20 / 2^{15}$.
- `Papers.arxiv_2601_06739.prob_zero_lt_inducedSubgraphCount_graphT_ge`: Chebyshev lower bound on
  $\mathbb{P}(Y_T(n, p) > 0)$.
- `Papers.arxiv_2601_06739.tendsto_prob_inducedSubgraphCount_graphT_zero`: subcritical limit
  $\mathbb{P}(Y_T(n, p) > 0) \to 0$ when $p (1 - p)^{3/2} = o(1 / n)$.
- `Papers.arxiv_2601_06739.tendsto_prob_inducedSubgraphCount_graphT_one`: supercritical limit
  $\mathbb{P}(Y_T(n, p) > 0) \to 1$ when $1 / n = o(p (1 - p)^{3/2})$.

## Source correspondence

- `\label{Proposition: Moments of T}`, and
  `\label{Equation: Variance of T}`: `expectation_inducedSubgraphCount_graphT`,
  `variance_inducedSubgraphCount_graphT_quarter_le`, and `variance_inducedSubgraphCount_graphT`.
- `\label{Corollary: Lower bound of T}`: `prob_zero_lt_inducedSubgraphCount_graphT_ge`.
- Section 4 threshold corollary for $T$: `tendsto_prob_inducedSubgraphCount_graphT_zero` and
  `tendsto_prob_inducedSubgraphCount_graphT_one`.

## Formalization Notes

- In `\label{Equation: Expectation of T}`, the source writes
  $\mathbb{E}(Y_T(n, p)) = \binom{n}{6} \binom{6}{3} p^6 (1 - p)^9 = 20 \binom{n}{6} p^6 (1 - p)^9$
  by counting 3-element subsets $A \subset V$ for one triangle without dividing by $2$ for the
  symmetry $A \leftrightarrow V \setminus A$ swapping the two isomorphic components of
  $T = K_3 \sqcup K_3$. The exact expectation has coefficient $\frac{1}{2}\binom{6}{3} = 10$
  (`expectation_inducedSubgraphCount_graphT`), witnessed at $n = 6, p = 1/2$ by
  `erratum_expectation_T_counterexample`. In `\label{Equation: Variance of T}`, the overlap counts
  for $|V \cap W| \in \{2, 3, 5\}$ have no overcount while the first $|V \cap W| = 4$ term ($24$ vs
  $12$) and the $|V \cap W| = 6$ term ($20$ vs $10$) overcount by $2$; nevertheless, the binomial
  prefactors $\binom{n}{6}\binom{6}{k}\binom{n-6}{6-k} \le \frac{\binom{6}{k}}{6!(6-k)!} n^{12-k}$
  yield true leading coefficients $\le 1/8 \le 1/4$ on all eight terms
  (`variance_inducedSubgraphCount_graphT_quarter_le`). Because $(1/4) / 10^2 = 1 / 400$,
  `\label{Corollary: Lower bound of T}` (`prob_zero_lt_inducedSubgraphCount_graphT_ge`) remains
  valid as stated.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped Asymptotics Topology

namespace Papers.arxiv_2601_06739

/-! ### 1. Cylinder Events, Pair Supports, and Independence -/

section CylinderAndIndependence

private def pairSupport {n : ℕ} (X : Finset (Fin n)) :
    Finset {x : Sym2 (Fin n) // ¬ x.IsDiag} :=
  Finset.univ.filter fun e ↦ ∀ v ∈ e.1, v ∈ X

private lemma mem_pairSupport {n : ℕ} (X : Finset (Fin n))
    (e : {x : Sym2 (Fin n) // ¬ x.IsDiag}) : e ∈ pairSupport X ↔ ∀ v ∈ e.1, v ∈ X := by
  simp [pairSupport]

private lemma mem_pairSupport_mk {n : ℕ} (X : Finset (Fin n)) {u v : Fin n}
    (hnd : ¬ (s(u, v)).IsDiag) :
    (⟨s(u, v), hnd⟩ : {x : Sym2 (Fin n) // ¬ x.IsDiag}) ∈ pairSupport X ↔ u ∈ X ∧ v ∈ X := by
  rw [mem_pairSupport]
  exact ⟨fun h ↦ ⟨h u (Sym2.mem_mk_left u v), h v (Sym2.mem_mk_right u v)⟩,
    fun ⟨hu, hv⟩ w hw ↦ by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩

private lemma card_pairSupport {n : ℕ} (X : Finset (Fin n)) :
    (pairSupport X).card = X.card.choose 2 := by
  rw [← Fintype.card_coe, ← Fintype.card_coe X, ← Sym2.card_subtype_not_diag (α := X)]
  let f : {e : Sym2 X // ¬ e.IsDiag} → pairSupport X := fun e ↦
    ⟨⟨e.1.map Subtype.val, by
      rcases e with ⟨e, he⟩; induction e using Sym2.ind with
      | _ u v => simpa [Sym2.mk_isDiag_iff, Subtype.val_inj] using he⟩,
      (mem_pairSupport X _).mpr fun v hv ↦ by
        rcases Sym2.mem_map.mp hv with ⟨w, _, rfl⟩; exact w.2⟩
  refine (Fintype.card_of_bijective (f := f) ⟨?_, ?_⟩).symm
  · rintro ⟨e₁, _⟩ ⟨e₂, _⟩ h
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective
      (congrArg (fun x : pairSupport X ↦ x.1.1) h))
  · rintro ⟨⟨e, he⟩, hmem⟩
    rw [mem_pairSupport] at hmem; obtain ⟨⟨u, v⟩, rfl⟩ := Quot.exists_rep e
    exact ⟨⟨s(⟨u, hmem u (Sym2.mem_mk_left u v)⟩, ⟨v, hmem v (Sym2.mem_mk_right u v)⟩),
      Sym2.mk_isDiag_iff.not.mpr fun h ↦
        Sym2.mk_isDiag_iff.not.mp he (congrArg Subtype.val h)⟩, Subtype.ext (Subtype.ext rfl)⟩

private lemma disjoint_pairSupport_of_disjoint {n : ℕ} {X Y : Finset (Fin n)}
    (hXY : Disjoint X Y) : Disjoint (pairSupport X) (pairSupport Y) := by
  rw [Finset.disjoint_left]
  intro ⟨e, _⟩ hX hY
  induction e using Sym2.ind with
  | _ u v =>
    exact Finset.disjoint_left.mp hXY
      ((mem_pairSupport X _).mp hX u (Sym2.mem_mk_left u v))
      ((mem_pairSupport Y _).mp hY u (Sym2.mem_mk_left u v))

private def crossPairs {n : ℕ} (X Y : Finset (Fin n)) :
    Finset {x : Sym2 (Fin n) // ¬ x.IsDiag} :=
  Finset.univ.filter fun e ↦ ∃ u ∈ X, ∃ v ∈ Y, e.1 = s(u, v)

private lemma mem_crossPairs {n : ℕ} (X Y : Finset (Fin n))
    (e : {x : Sym2 (Fin n) // ¬ x.IsDiag}) :
    e ∈ crossPairs X Y ↔ ∃ u ∈ X, ∃ v ∈ Y, e.1 = s(u, v) := by
  simp [crossPairs]

private lemma card_crossPairs_of_disjoint {n : ℕ} {X Y : Finset (Fin n)} (hXY : Disjoint X Y) :
    (crossPairs X Y).card = X.card * Y.card := by
  rw [← Finset.card_product]
  refine (Finset.card_bij
    (fun (p : Fin n × Fin n) (hp : p ∈ X ×ˢ Y) ↦
      (⟨s(p.1, p.2), Sym2.mk_isDiag_iff.not.mpr fun h ↦
        Finset.disjoint_left.mp hXY (Finset.mem_product.mp hp).1
          (h ▸ (Finset.mem_product.mp hp).2)⟩ :
        {x : Sym2 (Fin n) // ¬ x.IsDiag}))
    (fun p hp ↦ (mem_crossPairs X Y _).mpr
      ⟨p.1, (Finset.mem_product.mp hp).1, p.2, (Finset.mem_product.mp hp).2, rfl⟩)
    (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun e he ↦ ?_)).symm
  · have h1 := (Finset.mem_product.mp hp₁).1; have h2 := (Finset.mem_product.mp hp₂).2
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h11, h22⟩ | ⟨h12, _⟩
    · exact Prod.ext h11 h22
    · exact absurd (h12 ▸ h2) (Finset.disjoint_left.mp hXY h1)
  · obtain ⟨u, hu, v, hv, heq⟩ := (mem_crossPairs X Y e).mp he
    exact ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, Subtype.ext heq.symm⟩

private def graphCylinder (n : ℕ)
    (Epos Eneg : Finset {x : Sym2 (Fin n) // ¬ x.IsDiag}) :
    Set (SimpleGraph (Fin n)) :=
  {G | (∀ e ∈ Epos, e.1 ∈ G.edgeSet) ∧ (∀ e ∈ Eneg, e.1 ∉ G.edgeSet)}

private lemma graphCylinder_inter (n : ℕ)
    (Epos₁ Eneg₁ Epos₂ Eneg₂ : Finset {x : Sym2 (Fin n) // ¬ x.IsDiag}) :
    graphCylinder n Epos₁ Eneg₁ ∩ graphCylinder n Epos₂ Eneg₂ =
      graphCylinder n (Epos₁ ∪ Epos₂) (Eneg₁ ∪ Eneg₂) := by
  ext G
  simp only [Set.mem_inter_iff, graphCylinder, Set.mem_ofPred_eq, Finset.mem_union]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun e he ↦ he.elim (h1.1 e) (h2.1 e),
      fun e he ↦ he.elim (h1.2 e) (h2.2 e)⟩,
    fun ⟨hp, hn⟩ ↦ ⟨⟨fun e he ↦ hp e (Or.inl he), fun e he ↦ hn e (Or.inl he)⟩,
      ⟨fun e he ↦ hp e (Or.inr he), fun e he ↦ hn e (Or.inr he)⟩⟩⟩

private lemma graphCylinder_eq_empty_of_not_disjoint (n : ℕ)
    {Epos Eneg : Finset {x : Sym2 (Fin n) // ¬ x.IsDiag}} (h : ¬ Disjoint Epos Eneg) :
    graphCylinder n Epos Eneg = ∅ := by
  obtain ⟨e, he1, he2⟩ := Finset.not_disjoint_iff.mp h
  ext G
  simp only [graphCylinder, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hpos hneg ↦ hneg e he2 (hpos e he1)

private lemma erdosRenyiMeasure_real_graphCylinder (n : ℕ) (p : unitInterval)
    {Epos Eneg : Finset {x : Sym2 (Fin n) // ¬ x.IsDiag}} (hdisj : Disjoint Epos Eneg) :
    (erdosRenyiMeasure (Fin n) p).real (graphCylinder n Epos Eneg) =
      (p : ℝ) ^ Epos.card * (1 - (p : ℝ)) ^ Eneg.card := by
  classical
  let ι := {x : Sym2 (Fin n) // ¬ x.IsDiag}
  let S : Set ι := ((Epos ∪ Eneg : Finset ι) : Set ι)
  let ω₀ : S → Bool := fun e ↦ decide (e.1 ∈ Epos)
  have hpre : edgeBoolEquiv (Fin n) ⁻¹' graphCylinder n Epos Eneg =
      S.domRestrict ⁻¹' ({ω₀} : Set (S → Bool)) := by
    ext ω
    simp only [Set.mem_preimage, graphCylinder, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      funext_iff, Set.domRestrict_apply, S, ω₀]
    constructor
    · rintro ⟨hpos, hneg⟩ ⟨e, he⟩
      rcases Finset.mem_union.mp he with he | he
      · have h1 := hpos e he; rw [edgeBoolEquiv_mem_edgeSet] at h1; simp [h1, he]
      · have h1 := hneg e he; rw [edgeBoolEquiv_mem_edgeSet, Bool.not_eq_true] at h1
        simp [h1, Finset.disjoint_right.mp hdisj he]
    · intro h
      refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
      · rw [edgeBoolEquiv_mem_edgeSet]; simpa [he] using h ⟨e, Finset.mem_union_left _ he⟩
      · rw [edgeBoolEquiv_mem_edgeSet, Bool.not_eq_true]
        simpa [Finset.disjoint_right.mp hdisj he] using h ⟨e, Finset.mem_union_right _ he⟩
  rw [erdosRenyiMeasure_real_apply, hpre, bernoulliHomMeasure_def, measureReal_def,
    ← Measure.map_apply (Measurable.of_eval fun e ↦ measurable_pi_apply e.1)
      (by rw [measurableSpace_pi_bool_eq_top]; trivial),
    map_domRestrict_bernoulliProdMeasure, ← measureReal_def, bernoulliProdMeasure_real_singleton]
  have hprod : (∏ e : S, if ω₀ e then (p : ℝ) else 1 - (p : ℝ)) =
      ∏ e ∈ Epos ∪ Eneg, if e ∈ Epos then (p : ℝ) else 1 - (p : ℝ) :=
    (Finset.prod_coe_sort (Epos ∪ Eneg)
      (fun e ↦ if decide (e ∈ Epos) then (p : ℝ) else 1 - (p : ℝ))).trans
      (Finset.prod_congr rfl fun e _ ↦ by by_cases he : e ∈ Epos <;> simp [he])
  rw [hprod, Finset.prod_union hdisj,
    Finset.prod_congr rfl fun e he ↦ ite_eq_left he, Finset.prod_const,
    Finset.prod_congr rfl fun e he ↦ ite_eq_right (Finset.disjoint_right.mp hdisj he),
    Finset.prod_const]

private def graphEventT {n : ℕ} (S : Finset (Fin n)) : Set (SimpleGraph (Fin n)) :=
  {G | Nonempty (G.induce (S : Set (Fin n)) ≃g graphT)}

private lemma preimage_graphEventT_eq_domRestrict {n : ℕ} (S : Finset (Fin n)) :
    ∃ A : Set (((pairSupport S : Finset {x : Sym2 (Fin n) // ¬ x.IsDiag}) :
        Set {x : Sym2 (Fin n) // ¬ x.IsDiag}) → Bool),
      edgeBoolEquiv (Fin n) ⁻¹' graphEventT S =
        ((pairSupport S : Finset {x : Sym2 (Fin n) // ¬ x.IsDiag}) :
          Set {x : Sym2 (Fin n) // ¬ x.IsDiag}).domRestrict ⁻¹' A := by
  let ι := {x : Sym2 (Fin n) // ¬ x.IsDiag}
  let PS : Set ι := (pairSupport S : Finset ι)
  let extConfig : (PS → Bool) → (ι → Bool) := fun η e ↦
    if he : e ∈ pairSupport S then η ⟨e, he⟩ else false
  refine ⟨{η | edgeBoolEquiv (Fin n) (extConfig η) ∈ graphEventT S}, ?_⟩
  ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, graphEventT]
  have hinduce : (edgeBoolEquiv (Fin n) (extConfig (PS.domRestrict ω))).induce (S : Set (Fin n)) =
      (edgeBoolEquiv (Fin n) ω).induce (S : Set (Fin n)) := by
    ext u v
    simp only [SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
      SimpleGraph.edgeBoolEquiv_adj]
    have hmem : ∀ (a b : S) (hab : a.1 ≠ b.1),
        (⟨s(a.1, b.1), Sym2.mk_isDiag_iff.not.mpr hab⟩ : ι) ∈ pairSupport S :=
      fun a b hab ↦ (mem_pairSupport_mk S (Sym2.mk_isDiag_iff.not.mpr hab)).mpr ⟨a.2, b.2⟩
    constructor <;> rintro ⟨huv, hval⟩ <;> refine ⟨huv, ?_⟩
    · simpa [extConfig, hmem u v huv] using hval
    · simpa [extConfig, hmem u v huv] using hval
  rw [hinduce]

private lemma erdosRenyiMeasure_real_graphEventT_inter_of_inter_card_le_one {n : ℕ}
    (p : unitInterval) {S W : Finset (Fin n)} (hSW : (S ∩ W).card ≤ 1) :
    (erdosRenyiMeasure (Fin n) p).real (graphEventT S ∩ graphEventT W) =
      (erdosRenyiMeasure (Fin n) p).real (graphEventT S) *
        (erdosRenyiMeasure (Fin n) p).real (graphEventT W) := by
  let ι := {x : Sym2 (Fin n) // ¬ x.IsDiag}
  have hdisj_pairs : Disjoint (pairSupport S) (pairSupport W) := by
    rw [Finset.disjoint_left]
    intro ⟨e, hnd⟩ heS heW
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨huS, hvS⟩ := (mem_pairSupport_mk S hnd).mp heS
      obtain ⟨huW, hvW⟩ := (mem_pairSupport_mk W hnd).mp heW
      have hsub : ({u, v} : Finset (Fin n)) ⊆ S ∩ W := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_inter.mpr ⟨huS, huW⟩
        · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_inter.mpr ⟨hvS, hvW⟩
      have h2 : 2 ≤ (S ∩ W).card := by
        simpa [Finset.card_pair (Sym2.mk_isDiag_iff.not.mp hnd)] using Finset.card_le_card hsub
      omega
  obtain ⟨AS, hpreS⟩ := preimage_graphEventT_eq_domRestrict S
  obtain ⟨AW, hpreW⟩ := preimage_graphEventT_eq_domRestrict W
  have hinter := congrArg ENNReal.toReal
    ((indepFun_iff_measure_inter_preimage_eq_mul.mp
      (indepFun_domRestrict_bernoulliProdMeasure (fun _ ↦ p)
        (Finset.disjoint_coe.mpr hdisj_pairs))) AS AW
      (by rw [measurableSpace_pi_bool_eq_top]; trivial)
      (by rw [measurableSpace_pi_bool_eq_top]; trivial))
  rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ← measureReal_def,
    ← hpreS, ← hpreW, ← Set.preimage_inter, ← bernoulliHomMeasure_def,
    ← erdosRenyiMeasure_real_apply, ← erdosRenyiMeasure_real_apply,
    ← erdosRenyiMeasure_real_apply] at hinter
  exact hinter

end CylinderAndIndependence

/-! ### 2. Two-Triangle Partition Cylinders and Expectation of `Y_T` -/

section FirstMoment

private def triPos {n : ℕ} (S A : Finset (Fin n)) :
    Finset {x : Sym2 (Fin n) // ¬ x.IsDiag} :=
  pairSupport A ∪ pairSupport (S \ A)

private def triNeg {n : ℕ} (S A : Finset (Fin n)) :
    Finset {x : Sym2 (Fin n) // ¬ x.IsDiag} :=
  crossPairs A (S \ A)

private lemma mem_triPos_iff {n : ℕ} {S A : Finset (Fin n)} {u v : Fin n}
    (hu : u ∈ S) (hv : v ∈ S) (hnd : ¬ (s(u, v)).IsDiag) :
    (⟨s(u, v), hnd⟩ : {x : Sym2 (Fin n) // ¬ x.IsDiag}) ∈ triPos S A ↔
      (u ∈ A ↔ v ∈ A) := by
  simp only [triPos, Finset.mem_union, mem_pairSupport_mk, Finset.mem_sdiff, hu, hv, true_and]
  tauto

private lemma mem_triNeg_iff {n : ℕ} {S A : Finset (Fin n)} {u v : Fin n}
    (hu : u ∈ S) (hv : v ∈ S) (hnd : ¬ (s(u, v)).IsDiag) :
    (⟨s(u, v), hnd⟩ : {x : Sym2 (Fin n) // ¬ x.IsDiag}) ∈ triNeg S A ↔
      ¬ (u ∈ A ↔ v ∈ A) := by
  simp only [triNeg, mem_crossPairs, Sym2.eq_iff, Finset.mem_sdiff]
  constructor
  · rintro ⟨a, ha, b, ⟨_, hb⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> tauto
  · intro h
    by_cases huA : u ∈ A
    · exact ⟨u, huA, v, ⟨hv, fun hvA ↦ h ⟨fun _ ↦ hvA, fun _ ↦ huA⟩⟩, Or.inl ⟨rfl, rfl⟩⟩
    · have hvA : v ∈ A := by
        by_contra hvA; exact h ⟨fun h1 ↦ absurd h1 huA, fun h2 ↦ absurd h2 hvA⟩
      exact ⟨v, hvA, u, ⟨hu, huA⟩, Or.inr ⟨rfl, rfl⟩⟩

private lemma endpoints_mem_of_mem_triPos {n : ℕ} {S A : Finset (Fin n)} (hAS : A ⊆ S)
    {u v : Fin n} (hnd : ¬ (s(u, v)).IsDiag)
    (h : (⟨s(u, v), hnd⟩ : {x : Sym2 (Fin n) // ¬ x.IsDiag}) ∈ triPos S A) :
    u ∈ S ∧ v ∈ S := by
  rcases Finset.mem_union.mp h with hA | hSA
  · obtain ⟨hu, hv⟩ := (mem_pairSupport_mk A hnd).mp hA; exact ⟨hAS hu, hAS hv⟩
  · obtain ⟨hu, hv⟩ := (mem_pairSupport_mk (S \ A) hnd).mp hSA
    exact ⟨(Finset.mem_sdiff.mp hu).1, (Finset.mem_sdiff.mp hv).1⟩

private lemma endpoints_mem_of_mem_triNeg {n : ℕ} {S A : Finset (Fin n)} (hAS : A ⊆ S)
    {u v : Fin n} (hnd : ¬ (s(u, v)).IsDiag)
    (h : (⟨s(u, v), hnd⟩ : {x : Sym2 (Fin n) // ¬ x.IsDiag}) ∈ triNeg S A) :
    u ∈ S ∧ v ∈ S := by
  obtain ⟨a, ha, b, hb, heq⟩ := (mem_crossPairs A (S \ A) _).mp h
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hAS ha, (Finset.mem_sdiff.mp hb).1⟩
  · exact ⟨(Finset.mem_sdiff.mp hb).1, hAS ha⟩

private lemma disjoint_triPos_triNeg {n : ℕ} (S A : Finset (Fin n)) :
    Disjoint (triPos S A) (triNeg S A) := by
  rw [Finset.disjoint_left]
  intro e hpos hneg
  obtain ⟨u, hu, v, hv, heq⟩ := (mem_crossPairs A (S \ A) e).mp hneg
  rcases Finset.mem_union.mp hpos with hA | hSA
  · exact (Finset.mem_sdiff.mp hv).2 ((mem_pairSupport A e).mp hA v (heq ▸ Sym2.mem_mk_right u v))
  · exact (Finset.mem_sdiff.mp ((mem_pairSupport (S \ A) e).mp hSA u
      (heq ▸ Sym2.mem_mk_left u v))).2 hu

private lemma triPos_sdiff {n : ℕ} {S A : Finset (Fin n)} (hAS : A ⊆ S) :
    triPos S (S \ A) = triPos S A := by
  rw [triPos, triPos, Finset.sdiff_sdiff_eq_self hAS, Finset.union_comm]

private lemma triNeg_sdiff {n : ℕ} {S A : Finset (Fin n)} (hAS : A ⊆ S) :
    triNeg S (S \ A) = triNeg S A := by
  ext e
  simp only [triNeg, mem_crossPairs, Finset.sdiff_sdiff_eq_self hAS]
  exact ⟨fun ⟨u, hu, v, hv, h⟩ ↦ ⟨v, hv, u, hu, h.trans Sym2.eq_swap⟩,
    fun ⟨u, hu, v, hv, h⟩ ↦ ⟨v, hv, u, hu, h.trans Sym2.eq_swap⟩⟩

private lemma card_sdiff_eq_three {n : ℕ} {S A : Finset (Fin n)} (hS : S.card = 6)
    (hA : A ∈ S.powersetCard 3) : (S \ A).card = 3 := by
  obtain ⟨hAS, hAc⟩ := Finset.mem_powersetCard.mp hA
  have h := Finset.card_sdiff_add_card_eq_card hAS; omega

private lemma card_triPos {n : ℕ} {S A : Finset (Fin n)} (hS : S.card = 6)
    (hA : A ∈ S.powersetCard 3) : (triPos S A).card = 6 := by
  have hSAc := card_sdiff_eq_three hS hA
  have hAc := (Finset.mem_powersetCard.mp hA).2
  rw [triPos, Finset.card_union_of_disjoint
    (disjoint_pairSupport_of_disjoint disjoint_sdiff_self_right),
    card_pairSupport, card_pairSupport, hAc, hSAc]
  norm_num

private lemma card_triNeg {n : ℕ} {S A : Finset (Fin n)} (hS : S.card = 6)
    (hA : A ∈ S.powersetCard 3) : (triNeg S A).card = 9 := by
  rw [triNeg, card_crossPairs_of_disjoint disjoint_sdiff_self_right,
    (Finset.mem_powersetCard.mp hA).2, card_sdiff_eq_three hS hA]

private lemma graphCylinder_tri_subset_graphEventT {n : ℕ} {S A : Finset (Fin n)}
    (hS : S.card = 6) (hA : A ∈ S.powersetCard 3) :
    graphCylinder n (triPos S A) (triNeg S A) ⊆ graphEventT S := by
  classical
  intro G ⟨hpos, hneg⟩
  obtain ⟨hAS, hAc⟩ := Finset.mem_powersetCard.mp hA
  have hSAc := card_sdiff_eq_three hS hA
  let eA : A ≃ Fin 3 := Fintype.equivOfCardEq ((Fintype.card_coe A).trans hAc)
  let eSA : (S \ A : Finset (Fin n)) ≃ Fin 3 :=
    Fintype.equivOfCardEq ((Fintype.card_coe (S \ A)).trans hSAc)
  have hdisj : Disjoint (A : Set (Fin n)) ((S \ A : Finset (Fin n)) : Set (Fin n)) :=
    Finset.disjoint_coe.mpr disjoint_sdiff_self_right
  have hmem_union : ∀ z : Fin n, z ∈ (S : Set (Fin n)) ↔
      z ∈ ((A : Set (Fin n)) ∪ ((S \ A : Finset (Fin n)) : Set (Fin n))) := fun z ↦ by
    simp only [Finset.mem_coe, Set.mem_union, Finset.mem_sdiff]
    exact ⟨fun hz ↦ by by_cases hzA : z ∈ A <;> simp [hz, hzA],
      fun hz ↦ hz.elim (fun h ↦ hAS h) (fun h ↦ h.1)⟩
  let e : S ≃ Fin 6 :=
    (Equiv.subtypeEquivRight hmem_union).trans
      ((Equiv.Set.union hdisj).trans ((Equiv.sumCongr eA eSA).trans finSumFinEquiv))
  have he_lt : ∀ x : S, (e x).val < 3 ↔ x.1 ∈ A := fun x ↦ by
    by_cases hx : x.1 ∈ A
    · have h1 : Equiv.Set.union hdisj (Equiv.subtypeEquivRight hmem_union x) =
          Sum.inl ⟨x.1, hx⟩ := Equiv.Set.union_apply_left hdisj hx
      dsimp only [e]
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, h1, Equiv.sumCongr_apply,
        Sum.map_inl, finSumFinEquiv_apply_left, Fin.val_castAdd]
      exact ⟨fun _ ↦ hx, fun _ ↦ (eA ⟨x.1, hx⟩).isLt⟩
    · have hxSA : x.1 ∈ (S \ A : Finset (Fin n)) := Finset.mem_sdiff.mpr ⟨x.2, hx⟩
      have h1 : Equiv.Set.union hdisj (Equiv.subtypeEquivRight hmem_union x) =
          Sum.inr ⟨x.1, hxSA⟩ := Equiv.Set.union_apply_right hdisj hxSA
      dsimp only [e]
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, h1, Equiv.sumCongr_apply,
        Sum.map_inr, finSumFinEquiv_apply_right, Fin.val_natAdd]
      exact ⟨fun h ↦ by omega, fun h ↦ absurd h hx⟩
  refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
  rw [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, graphT_adj]
  have hne_iff : e u ≠ e v ↔ u.1 ≠ v.1 := e.injective.ne_iff.trans Subtype.coe_ne_coe.symm
  constructor
  · intro hadjT
    have heuv : e u ≠ e v := by rcases hadjT with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> exact h
    have huv : u.1 ≠ v.1 := hne_iff.mp heuv
    have huvA : u.1 ∈ A ↔ v.1 ∈ A := by
      rcases hadjT with ⟨hu3, hv3, _⟩ | ⟨hu3, hv3, _⟩
      · exact ⟨fun _ ↦ (he_lt v).mp hv3, fun _ ↦ (he_lt u).mp hu3⟩
      · have huA : u.1 ∉ A := (he_lt u).not.mp (by omega)
        have hvA : v.1 ∉ A := (he_lt v).not.mp (by omega)
        exact ⟨fun h ↦ absurd h huA, fun h ↦ absurd h hvA⟩
    exact (G.mem_edgeSet).mp (hpos _ ((mem_triPos_iff u.2 v.2
      (Sym2.mk_isDiag_iff.not.mpr huv)).mpr huvA))
  · intro hadj
    have huv : u.1 ≠ v.1 := G.ne_of_adj hadj
    have hnd := Sym2.mk_isDiag_iff.not.mpr huv
    have huvA : u.1 ∈ A ↔ v.1 ∈ A := by
      by_contra hnot
      exact hneg _ ((mem_triNeg_iff u.2 v.2 hnd).mpr hnot) ((G.mem_edgeSet).mpr hadj)
    by_cases hu : u.1 ∈ A
    · exact Or.inl ⟨(he_lt u).mpr hu, (he_lt v).mpr (huvA.mp hu), hne_iff.mpr huv⟩
    · exact Or.inr ⟨Nat.not_lt.mp ((he_lt u).not.mpr hu),
        Nat.not_lt.mp ((he_lt v).not.mpr (mt huvA.mpr hu)), hne_iff.mpr huv⟩

private lemma exists_mem_graphCylinder_tri_of_mem_graphEventT {n : ℕ} {S : Finset (Fin n)}
    {G : SimpleGraph (Fin n)} (hG : G ∈ graphEventT S) :
    ∃ A ∈ S.powersetCard 3, G ∈ graphCylinder n (triPos S A) (triNeg S A) := by
  classical
  obtain ⟨e⟩ := hG
  let f : Fin 3 → Fin n := fun i ↦ (e.symm ⟨i.val, by omega⟩).1
  have hf_inj : Function.Injective f := fun i j hij ↦ Fin.ext (Fin.mk.inj
    (e.symm.injective (Subtype.ext hij)))
  let A : Finset (Fin n) := Finset.univ.image f
  have hAS : A ⊆ S := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact (e.symm ⟨i.val, by omega⟩).2
  have hAc : A.card = 3 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hmemA : ∀ x : S, x.1 ∈ A ↔ (e x).val < 3 := fun x ↦ by
    simp only [A, Finset.mem_image, Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨i, hi⟩
      rw [← (e.symm_apply_eq.mp (Subtype.ext hi) : (⟨i.val, by omega⟩ : Fin 6) = e x)]
      exact i.isLt
    · intro hlt
      exact ⟨⟨(e x).val, hlt⟩, by
        have h1 : (⟨(e x).val, by omega⟩ : Fin 6) = e x := Fin.ext rfl
        rw [h1, e.symm_apply_apply]⟩
  refine ⟨A, Finset.mem_powersetCard.mpr ⟨hAS, hAc⟩, fun p hp ↦ ?_, fun p hp hmem ↦ ?_⟩
  · rcases p with ⟨x, hnd⟩
    induction x using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
      obtain ⟨huS, hvS⟩ := endpoints_mem_of_mem_triPos hAS hnd hp
      have huvA := (mem_triPos_iff huS hvS hnd).mp hp
      let u' : S := ⟨u, huS⟩; let v' : S := ⟨v, hvS⟩
      have heuv : e u' ≠ e v' := e.injective.ne (Subtype.coe_ne_coe.mp huv)
      have hadjT : graphT.Adj (e u') (e v') := (graphT_adj _ _).mpr (by
        by_cases huA : u ∈ A
        · exact Or.inl ⟨(hmemA u').mp huA, (hmemA v').mp (huvA.mp huA), heuv⟩
        · have hvA : v ∉ A := mt huvA.mpr huA
          exact Or.inr ⟨Nat.not_lt.mp ((hmemA u').not.mp huA),
            Nat.not_lt.mp ((hmemA v').not.mp hvA), heuv⟩)
      exact (G.mem_edgeSet).mpr (e.map_adj_iff.mp hadjT)
  · rcases p with ⟨x, hnd⟩
    induction x using Sym2.ind with
    | _ u v =>
      obtain ⟨huS, hvS⟩ := endpoints_mem_of_mem_triNeg hAS hnd hp
      have huvA := (mem_triNeg_iff huS hvS hnd).mp hp
      let u' : S := ⟨u, huS⟩; let v' : S := ⟨v, hvS⟩
      have hadj : (G.induce (S : Set (Fin n))).Adj u' v' := (G.mem_edgeSet).mp hmem
      rcases (graphT_adj _ _).mp (e.map_adj_iff.mpr hadj) with
        ⟨hu3, hv3, _⟩ | ⟨hu3, hv3, _⟩
      · exact huvA ⟨fun _ ↦ (hmemA v').mpr hv3, fun _ ↦ (hmemA u').mpr hu3⟩
      · exact huvA ⟨fun h ↦ absurd h ((hmemA u').not.mpr (Nat.not_lt.mpr hu3)),
          fun h ↦ absurd h ((hmemA v').not.mpr (Nat.not_lt.mpr hv3))⟩

private lemma disjoint_graphCylinder_tri_of_ne {n : ℕ} {S : Finset (Fin n)} (hS : S.card = 6)
    {A₁ A₂ : Finset (Fin n)} (hA₁ : A₁ ∈ S.powersetCard 3) (hA₂ : A₂ ∈ S.powersetCard 3)
    (hne1 : A₂ ≠ A₁) (hne2 : A₂ ≠ S \ A₁) :
    Disjoint (graphCylinder n (triPos S A₁) (triNeg S A₁))
      (graphCylinder n (triPos S A₂) (triNeg S A₂)) := by
  obtain ⟨hA₁S, hA₁c⟩ := Finset.mem_powersetCard.mp hA₁
  obtain ⟨hA₂S, hA₂c⟩ := Finset.mem_powersetCard.mp hA₂
  have hSA₁c := card_sdiff_eq_three hS hA₁
  obtain ⟨y, hyA₂, hyA₁⟩ : ∃ y ∈ A₂, y ∉ A₁ := by
    by_contra hsub; push Not at hsub; exact hne1 (Finset.eq_of_subset_of_card_le hsub (by omega))
  obtain ⟨x, hxA₂, hxSA₁⟩ : ∃ x ∈ A₂, x ∉ S \ A₁ := by
    by_contra hsub; push Not at hsub; exact hne2 (Finset.eq_of_subset_of_card_le hsub (by omega))
  have hxA₁ : x ∈ A₁ := by by_contra hxn; exact hxSA₁ (Finset.mem_sdiff.mpr ⟨hA₂S hxA₂, hxn⟩)
  have hxy : x ≠ y := fun h ↦ hyA₁ (h ▸ hxA₁)
  have hnd := Sym2.mk_isDiag_iff.not.mpr hxy
  rw [Set.disjoint_iff_inter_eq_empty, graphCylinder_inter]
  refine graphCylinder_eq_empty_of_not_disjoint n (Finset.not_disjoint_iff.mpr
    ⟨⟨s(x, y), hnd⟩,
      Finset.mem_union_right _ ((mem_triPos_iff (hA₂S hxA₂) (hA₂S hyA₂) hnd).mpr
        (by simp [hxA₂, hyA₂])),
      Finset.mem_union_left _ ((mem_triNeg_iff (hA₁S hxA₁) (hA₂S hyA₂) hnd).mpr
        (by simp [hxA₁, hyA₁]))⟩)

private lemma two_mul_indicator_graphEventT_eq_sum {n : ℕ} {S : Finset (Fin n)} (hS : S.card = 6)
    (G : SimpleGraph (Fin n)) :
    2 * (graphEventT S).indicator (1 : SimpleGraph (Fin n) → ℝ) G =
      ∑ A ∈ S.powersetCard 3,
        (graphCylinder n (triPos S A) (triNeg S A)).indicator
          (1 : SimpleGraph (Fin n) → ℝ) G := by
  by_cases hG : G ∈ graphEventT S
  · obtain ⟨A₀, hA₀, hGA₀⟩ := exists_mem_graphCylinder_tri_of_mem_graphEventT hG
    obtain ⟨hA₀S, hA₀c⟩ := Finset.mem_powersetCard.mp hA₀
    let A₁ : Finset (Fin n) := S \ A₀
    have hA₁ : A₁ ∈ S.powersetCard 3 :=
      Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, card_sdiff_eq_three hS hA₀⟩
    have hne : A₁ ≠ A₀ := fun heq ↦ by
      have hdisj : Disjoint A₀ A₁ := disjoint_sdiff_self_right
      rw [heq, Finset.disjoint_self_iff_empty] at hdisj
      rw [hdisj, Finset.card_empty] at hA₀c; omega
    have hGA₁ : G ∈ graphCylinder n (triPos S A₁) (triNeg S A₁) := by
      rw [graphCylinder, triPos_sdiff hA₀S, triNeg_sdiff hA₀S]; exact hGA₀
    rw [← Finset.add_sum_erase (S.powersetCard 3) _ hA₀,
      ← Finset.add_sum_erase ((S.powersetCard 3).erase A₀) _ (Finset.mem_erase.mpr ⟨hne, hA₁⟩),
      Finset.sum_eq_zero (fun A hA ↦ Set.indicator_of_notMem
        (Set.disjoint_left.mp (disjoint_graphCylinder_tri_of_ne hS hA₀
          (Finset.mem_erase.mp (Finset.mem_erase.mp hA).2).2
          (Finset.mem_erase.mp (Finset.mem_erase.mp hA).2).1
          (Finset.mem_erase.mp hA).1) hGA₀) _),
      add_zero, Set.indicator_of_mem hG, Set.indicator_of_mem hGA₀, Set.indicator_of_mem hGA₁]
    norm_num
  · rw [Finset.sum_eq_zero (fun A hA ↦ Set.indicator_of_notMem
      (fun h ↦ hG (graphCylinder_tri_subset_graphEventT hS hA h)) _),
      Set.indicator_of_notMem hG, mul_zero]

private lemma erdosRenyiMeasure_real_graphEventT (n : ℕ) (p : unitInterval)
    {S : Finset (Fin n)} (hS : S.card = 6) :
    (erdosRenyiMeasure (Fin n) p).real (graphEventT S) =
      10 * (p : ℝ) ^ 6 * (1 - (p : ℝ)) ^ 9 := by
  let μ := erdosRenyiMeasure (Fin n) p
  have hint1 : ∫ G, 2 * (graphEventT S).indicator (1 : SimpleGraph (Fin n) → ℝ) G ∂μ =
      2 * μ.real (graphEventT S) := by
    rw [integral_const_mul, integral_indicator_one (Set.toFinite _).measurableSet]
  have hint2 : ∫ G, (∑ A ∈ S.powersetCard 3,
        (graphCylinder n (triPos S A) (triNeg S A)).indicator
          (1 : SimpleGraph (Fin n) → ℝ) G) ∂μ =
      ∑ A ∈ S.powersetCard 3, μ.real (graphCylinder n (triPos S A) (triNeg S A)) :=
    integral_sum_indicator_one μ (S.powersetCard 3) _ fun _ _ ↦ (Set.toFinite _).measurableSet
  rw [funext (two_mul_indicator_graphEventT_eq_sum hS), hint2] at hint1
  have hterm : ∀ A ∈ S.powersetCard 3,
      μ.real (graphCylinder n (triPos S A) (triNeg S A)) =
        (p : ℝ) ^ 6 * (1 - (p : ℝ)) ^ 9 := fun A hA ↦ by
    rw [erdosRenyiMeasure_real_graphCylinder n p (disjoint_triPos_triNeg S A),
      card_triPos hS hA, card_triNeg hS hA]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, hS, nsmul_eq_mul,
    show Nat.choose 6 3 = 20 from by decide] at hint1
  norm_num at hint1; linarith

private lemma coe_inducedSubgraphCount_graphT_eq_sum {n : ℕ} (G : SimpleGraph (Fin n)) :
    (inducedSubgraphCount graphT G : ℝ) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 6,
        (graphEventT S).indicator (1 : SimpleGraph (Fin n) → ℝ) G := by
  classical
  rw [coe_inducedSubgraphCount_eq_sum]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS6 ↦ ?_
  have hnot : G ∉ graphEventT S := fun ⟨e⟩ ↦ hS6 (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S,
    by simpa using (Fintype.card_congr e.toEquiv).trans (Fintype.card_fin 6)⟩)
  exact Set.indicator_of_notMem hnot _

private lemma memLp_inducedSubgraphCount_graphT (n : ℕ) (p : unitInterval) :
    MemLp (fun G : SimpleGraph (Fin n) ↦ (inducedSubgraphCount graphT G : ℝ)) 2
      (ProbabilityTheory.erdosRenyiMeasure (Fin n) p) := by
  rw [funext coe_inducedSubgraphCount_graphT_eq_sum]
  exact memLp_finsetSum ((Finset.univ : Finset (Fin n)).powersetCard 6) fun S _ ↦
    (memLp_const (μ := ProbabilityTheory.erdosRenyiMeasure (Fin n) p) (p := 2) (1 : ℝ)).indicator
      (Set.toFinite _).measurableSet.nullMeasurableSet

/-- Exact first moment of the induced $T = K_3 \sqcup K_3$ count in $G(n, p)$:
$\mathbb{E}[Y_T(n, p)] = 10 \binom{n}{6} p^6 (1 - p)^9$. -/
theorem expectation_inducedSubgraphCount_graphT (n : ℕ) (p : unitInterval) :
    ∫ G, (inducedSubgraphCount graphT G : ℝ) ∂(ProbabilityTheory.erdosRenyiMeasure (Fin n) p) =
      10 * (n.choose 6 : ℝ) * (p : ℝ) ^ 6 * (1 - (p : ℝ)) ^ 9 := by
  let μ := ProbabilityTheory.erdosRenyiMeasure (Fin n) p
  let K : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 6
  rw [funext coe_inducedSubgraphCount_graphT_eq_sum,
    integral_sum_indicator_one μ K _ fun _ _ ↦ (Set.toFinite _).measurableSet]
  have hterm : ∀ S ∈ K, μ.real (graphEventT S) = 10 * (p : ℝ) ^ 6 * (1 - (p : ℝ)) ^ 9 :=
    fun S hS ↦ erdosRenyiMeasure_real_graphEventT n p (Finset.mem_powersetCard.mp hS).2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  simp only [K, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  ring

end FirstMoment

/-! ### 3. Overlap Compatibility and Variance of `Y_T` -/

section SecondMoment

private noncomputable def overlapTerm (p : unitInterval) (k r : ℕ) : ℝ :=
  (p : ℝ) ^ (12 - (r.choose 2 + (k - r).choose 2)) *
    (1 - (p : ℝ)) ^ (18 - r * (k - r))

private noncomputable def varBound8 (n : ℕ) (p : unitInterval) : ℝ :=
  (n : ℝ) ^ 10 * (p : ℝ) ^ 11 * (1 - (p : ℝ)) ^ 18 +
  (n : ℝ) ^ 10 * (p : ℝ) ^ 12 * (1 - (p : ℝ)) ^ 17 +
  (n : ℝ) ^ 9 * (p : ℝ) ^ 11 * (1 - (p : ℝ)) ^ 16 +
  (n : ℝ) ^ 9 * (p : ℝ) ^ 9 * (1 - (p : ℝ)) ^ 18 +
  (n : ℝ) ^ 8 * (p : ℝ) ^ 10 * (1 - (p : ℝ)) ^ 14 +
  (n : ℝ) ^ 8 * (p : ℝ) ^ 9 * (1 - (p : ℝ)) ^ 15 +
  (n : ℝ) ^ 7 * (p : ℝ) ^ 8 * (1 - (p : ℝ)) ^ 12 +
  (n : ℝ) ^ 6 * (p : ℝ) ^ 6 * (1 - (p : ℝ)) ^ 9

private lemma card_powersetCard_filter_inter_eq {n : ℕ} (U J T : Finset (Fin n))
    (hJU : J ⊆ U) (hTJ : T ⊆ J) {m : ℕ} (hm : T.card ≤ m) :
    ((U.powersetCard m).filter (fun X ↦ X ∩ J = T)).card =
      (U.card - J.card).choose (m - T.card) := by
  rw [show (U.card - J.card).choose (m - T.card) = ((U \ J).powersetCard (m - T.card)).card
    from by rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hJU]]
  refine Finset.card_bij (fun X _ ↦ X \ J) ?_ ?_ ?_
  · intro X hX
    rcases Finset.mem_filter.mp hX with ⟨hXU, hXJ⟩
    rcases Finset.mem_powersetCard.mp hXU with ⟨hXU', hXm⟩
    have hcard := Finset.card_sdiff_add_card_inter X J; rw [hXJ, hXm] at hcard
    exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hXU' le_rfl, by omega⟩
  · intro X₁ hX₁ X₂ hX₂ heq
    have hsplit : ∀ X : Finset (Fin n), X = (X ∩ J) ∪ (X \ J) := fun X ↦ by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [hsplit X₁, hsplit X₂, (Finset.mem_filter.mp hX₁).2, (Finset.mem_filter.mp hX₂).2, heq]
  · intro Y hY
    rcases Finset.mem_powersetCard.mp hY with ⟨hYUJ, hYm⟩
    have hdisj : Disjoint T Y := Finset.disjoint_left.mpr fun x hxT hxY ↦
      (Finset.mem_sdiff.mp (hYUJ hxY)).2 (hTJ hxT)
    refine ⟨T ∪ Y, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.union_subset (hTJ.trans hJU) (hYUJ.trans Finset.sdiff_subset),
        by rw [Finset.card_union_of_disjoint hdisj, hYm]; omega⟩, ?_⟩, ?_⟩
    · ext x; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨hx, hxJ⟩ ↦ hx.elim id
          (fun hxY ↦ False.elim ((Finset.mem_sdiff.mp (hYUJ hxY)).2 hxJ)),
        fun hxT ↦ ⟨Or.inl hxT, hTJ hxT⟩⟩
    · ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      exact ⟨fun ⟨hx, hxJ⟩ ↦ hx.elim (fun hxT ↦ False.elim (hxJ (hTJ hxT))) id,
        fun hxY ↦ ⟨Or.inr hxY, (Finset.mem_sdiff.mp (hYUJ hxY)).2⟩⟩

private lemma card_powersetCard_filter_inter_card_eq {n : ℕ} (U J : Finset (Fin n))
    (hJU : J ⊆ U) {m r : ℕ} (hrm : r ≤ m) :
    ((U.powersetCard m).filter (fun X ↦ (X ∩ J).card = r)).card =
      J.card.choose r * (U.card - J.card).choose (m - r) := by
  have hmaps : ∀ X ∈ (U.powersetCard m).filter (fun X ↦ (X ∩ J).card = r),
      X ∩ J ∈ J.powersetCard r := fun X hX ↦
    Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, (Finset.mem_filter.mp hX).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hterm : ∀ T ∈ J.powersetCard r,
      (((U.powersetCard m).filter (fun X ↦ (X ∩ J).card = r)).filter
        (fun X ↦ X ∩ J = T)).card = (U.card - J.card).choose (m - r) := by
    intro T hT
    rcases Finset.mem_powersetCard.mp hT with ⟨hTJ, hTr⟩
    have hfilt : ((U.powersetCard m).filter (fun X ↦ (X ∩ J).card = r)).filter
        (fun X ↦ X ∩ J = T) = (U.powersetCard m).filter (fun X ↦ X ∩ J = T) := by
      ext X; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3 ▸ hTr⟩, h3⟩⟩
    rw [hfilt, card_powersetCard_filter_inter_eq U J T hJU hTJ (hTr ▸ hrm), hTr]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]

private lemma not_disjoint_tri_of_not_compat {n : ℕ} {S W A B : Finset (Fin n)}
    (hcompat : ¬ (B ∩ (S ∩ W) = A ∩ (S ∩ W) ∨
      B ∩ (S ∩ W) = (S ∩ W) \ (A ∩ (S ∩ W)))) :
    ¬ Disjoint (triPos S A ∪ triPos W B) (triNeg S A ∪ triNeg W B) := by
  have hpair : ∃ x ∈ S ∩ W, ∃ y ∈ S ∩ W,
      ¬ ((x ∈ A ↔ y ∈ A) ↔ (x ∈ B ↔ y ∈ B)) := by
    by_contra h
    push Not at h
    rcases Finset.eq_empty_or_nonempty (S ∩ W) with hem | ⟨z, hz⟩
    · exact hcompat (Or.inl (by simp [hem]))
    · by_cases hzAB : z ∈ B ↔ z ∈ A
      · exact hcompat (Or.inl (Finset.ext fun x ↦ ⟨
          fun hx ↦ have ⟨hxB, hxSW⟩ := Finset.mem_inter.mp hx
            have := h x hxSW z hz; Finset.mem_inter.mpr ⟨by tauto, hxSW⟩,
          fun hx ↦ have ⟨hxA, hxSW⟩ := Finset.mem_inter.mp hx
            have := h x hxSW z hz; Finset.mem_inter.mpr ⟨by tauto, hxSW⟩⟩))
      · refine hcompat (Or.inr (Finset.ext fun x ↦ ?_))
        rw [Finset.mem_inter, Finset.mem_sdiff]
        exact ⟨fun ⟨hxB, hxSW⟩ ↦ have := h x hxSW z hz; ⟨hxSW, fun hxAJ ↦ by
            have hxA := (Finset.mem_inter.mp hxAJ).1; tauto⟩,
          fun ⟨hxSW, hxAJ⟩ ↦ have := h x hxSW z hz; ⟨by
            by_contra hxB; exact hxAJ (Finset.mem_inter.mpr ⟨by tauto, hxSW⟩), hxSW⟩⟩
  obtain ⟨x, hxSW, y, hySW, hdiff⟩ := hpair
  have hxy : x ≠ y := fun h ↦ hdiff (by subst h; tauto)
  have hnd := Sym2.mk_isDiag_iff.not.mpr hxy
  obtain ⟨hxS, hxW⟩ := Finset.mem_inter.mp hxSW
  obtain ⟨hyS, hyW⟩ := Finset.mem_inter.mp hySW
  rw [Finset.not_disjoint_iff]
  by_cases hA : x ∈ A ↔ y ∈ A
  · exact ⟨⟨s(x, y), hnd⟩,
      Finset.mem_union_left _ ((mem_triPos_iff hxS hyS hnd).mpr hA),
      Finset.mem_union_right _ ((mem_triNeg_iff hxW hyW hnd).mpr (by tauto))⟩
  · exact ⟨⟨s(x, y), hnd⟩,
      Finset.mem_union_right _ ((mem_triPos_iff hxW hyW hnd).mpr (by tauto)),
      Finset.mem_union_left _ ((mem_triNeg_iff hxS hyS hnd).mpr hA)⟩

private lemma disjoint_triPos_left_triNeg_right {n : ℕ} {S W A B : Finset (Fin n)}
    (hAS : A ⊆ S) (hBW : B ⊆ W)
    (hcompat : B ∩ (S ∩ W) = A ∩ (S ∩ W) ∨ B ∩ (S ∩ W) = (S ∩ W) \ (A ∩ (S ∩ W))) :
    Disjoint (triPos S A) (triNeg W B) := by
  rw [Finset.disjoint_left]
  rintro ⟨e, hnd⟩ hpos hneg
  induction e using Sym2.ind with
  | _ u v =>
    obtain ⟨huS, hvS⟩ := endpoints_mem_of_mem_triPos hAS hnd hpos
    obtain ⟨huW, hvW⟩ := endpoints_mem_of_mem_triNeg hBW hnd hneg
    have huvA := (mem_triPos_iff huS hvS hnd).mp hpos
    have huvB := (mem_triNeg_iff huW hvW hnd).mp hneg
    have huSW : u ∈ S ∩ W := Finset.mem_inter.mpr ⟨huS, huW⟩
    have hvSW : v ∈ S ∩ W := Finset.mem_inter.mpr ⟨hvS, hvW⟩
    rcases hcompat with h | h
    · have hu := Finset.ext_iff.mp h u; have hv := Finset.ext_iff.mp h v
      simp only [Finset.mem_inter, huSW, hvSW, and_true] at hu hv; tauto
    · have hu := Finset.ext_iff.mp h u; have hv := Finset.ext_iff.mp h v
      simp only [Finset.mem_inter, Finset.mem_sdiff, huSW, hvSW, and_true, true_and] at hu hv; tauto

private lemma disjoint_tri_of_compat {n : ℕ} {S W A B : Finset (Fin n)}
    (hAS : A ⊆ S) (hBW : B ⊆ W)
    (hcompat : B ∩ (S ∩ W) = A ∩ (S ∩ W) ∨ B ∩ (S ∩ W) = (S ∩ W) \ (A ∩ (S ∩ W))) :
    Disjoint (triPos S A ∪ triPos W B) (triNeg S A ∪ triNeg W B) := by
  have hcompat' : A ∩ (W ∩ S) = B ∩ (W ∩ S) ∨ A ∩ (W ∩ S) = (W ∩ S) \ (B ∩ (W ∩ S)) := by
    rw [Finset.inter_comm W S]
    rcases hcompat with h | h
    · exact Or.inl h.symm
    · exact Or.inr (by rw [h, Finset.sdiff_sdiff_eq_self Finset.inter_subset_right])
  exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
    ⟨disjoint_triPos_triNeg S A, disjoint_triPos_left_triNeg_right hAS hBW hcompat⟩,
    Finset.disjoint_union_right.mpr
    ⟨disjoint_triPos_left_triNeg_right hBW hAS hcompat', disjoint_triPos_triNeg W B⟩⟩

private lemma compat_mem_iff {n : ℕ} {S W A B : Finset (Fin n)}
    (hcompat : B ∩ (S ∩ W) = A ∩ (S ∩ W) ∨ B ∩ (S ∩ W) = (S ∩ W) \ (A ∩ (S ∩ W))) :
    (∀ x ∈ S ∩ W, x ∈ B ↔ x ∈ A) ∨ (∀ x ∈ S ∩ W, x ∈ B ↔ x ∉ A) := by
  rcases hcompat with h | h
  · exact Or.inl fun x hx ↦ by
      have := Finset.ext_iff.mp h x; simpa [Finset.mem_inter, hx] using this
  · exact Or.inr fun x hx ↦ by
      have := Finset.ext_iff.mp h x; simpa [Finset.mem_inter, Finset.mem_sdiff, hx] using this

private lemma card_triPos_inter_of_compat {n : ℕ} {S W A B : Finset (Fin n)}
    (hAS : A ⊆ S) (hBW : B ⊆ W)
    (hcompat : B ∩ (S ∩ W) = A ∩ (S ∩ W) ∨ B ∩ (S ∩ W) = (S ∩ W) \ (A ∩ (S ∩ W))) :
    (triPos S A ∩ triPos W B).card =
      (A ∩ (S ∩ W)).card.choose 2 + ((S ∩ W) \ (A ∩ (S ∩ W))).card.choose 2 := by
  have hinter : triPos S A ∩ triPos W B =
      pairSupport (A ∩ (S ∩ W)) ∪ pairSupport ((S ∩ W) \ (A ∩ (S ∩ W))) := by
    ext ⟨e, hnd⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_inter, Finset.mem_union, mem_pairSupport_mk, mem_pairSupport_mk]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨huS, hvS⟩ := endpoints_mem_of_mem_triPos hAS hnd h1
        obtain ⟨huW, hvW⟩ := endpoints_mem_of_mem_triPos hBW hnd h2
        have huvA := (mem_triPos_iff huS hvS hnd).mp h1
        have huJ : u ∈ S ∩ W := Finset.mem_inter.mpr ⟨huS, huW⟩
        have hvJ : v ∈ S ∩ W := Finset.mem_inter.mpr ⟨hvS, hvW⟩
        by_cases huA : u ∈ A
        · exact Or.inl ⟨Finset.mem_inter.mpr ⟨huA, huJ⟩, Finset.mem_inter.mpr ⟨huvA.mp huA, hvJ⟩⟩
        · have hvA : v ∉ A := fun hvA ↦ huA (huvA.mpr hvA)
          exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨huJ, fun h ↦ huA (Finset.mem_inter.mp h).1⟩,
            Finset.mem_sdiff.mpr ⟨hvJ, fun h ↦ hvA (Finset.mem_inter.mp h).1⟩⟩
      · intro h
        have huJ_hvJ : u ∈ S ∩ W ∧ v ∈ S ∩ W ∧ (u ∈ A ↔ v ∈ A) := by
          rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact ⟨(Finset.mem_inter.mp hu).2, (Finset.mem_inter.mp hv).2,
              by simp [(Finset.mem_inter.mp hu).1, (Finset.mem_inter.mp hv).1]⟩
          · obtain ⟨huJ, huAJ⟩ := Finset.mem_sdiff.mp hu
            obtain ⟨hvJ, hvAJ⟩ := Finset.mem_sdiff.mp hv
            exact ⟨huJ, hvJ, by
              have huA : u ∉ A := fun h ↦ huAJ (Finset.mem_inter.mpr ⟨h, huJ⟩)
              have hvA : v ∉ A := fun h ↦ hvAJ (Finset.mem_inter.mpr ⟨h, hvJ⟩)
              simp [huA, hvA]⟩
        obtain ⟨huJ, hvJ, huvA⟩ := huJ_hvJ
        obtain ⟨huS, huW⟩ := Finset.mem_inter.mp huJ; obtain ⟨hvS, hvW⟩ := Finset.mem_inter.mp hvJ
        refine ⟨(mem_triPos_iff huS hvS hnd).mpr huvA, (mem_triPos_iff huW hvW hnd).mpr ?_⟩
        rcases compat_mem_iff hcompat with hB | hB <;> · have := hB u huJ; have := hB v hvJ; tauto
  rw [hinter, Finset.card_union_of_disjoint
    (disjoint_pairSupport_of_disjoint disjoint_sdiff_self_right),
    card_pairSupport, card_pairSupport]

private lemma card_triNeg_inter_of_compat {n : ℕ} {S W A B : Finset (Fin n)}
    (hAS : A ⊆ S) (hBW : B ⊆ W)
    (hcompat : B ∩ (S ∩ W) = A ∩ (S ∩ W) ∨ B ∩ (S ∩ W) = (S ∩ W) \ (A ∩ (S ∩ W))) :
    (triNeg S A ∩ triNeg W B).card =
      (A ∩ (S ∩ W)).card * ((S ∩ W) \ (A ∩ (S ∩ W))).card := by
  have hinter : triNeg S A ∩ triNeg W B =
      crossPairs (A ∩ (S ∩ W)) ((S ∩ W) \ (A ∩ (S ∩ W))) := by
    ext ⟨e, hnd⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_inter, mem_crossPairs]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨huS, hvS⟩ := endpoints_mem_of_mem_triNeg hAS hnd h1
        obtain ⟨huW, hvW⟩ := endpoints_mem_of_mem_triNeg hBW hnd h2
        have huvA := (mem_triNeg_iff huS hvS hnd).mp h1
        have huJ : u ∈ S ∩ W := Finset.mem_inter.mpr ⟨huS, huW⟩
        have hvJ : v ∈ S ∩ W := Finset.mem_inter.mpr ⟨hvS, hvW⟩
        by_cases huA : u ∈ A
        · have hvA : v ∉ A := fun hvA ↦ huvA ⟨fun _ ↦ hvA, fun _ ↦ huA⟩
          exact ⟨u, Finset.mem_inter.mpr ⟨huA, huJ⟩,
            v, Finset.mem_sdiff.mpr ⟨hvJ, fun h ↦ hvA (Finset.mem_inter.mp h).1⟩, rfl⟩
        · have hvA : v ∈ A := by
            by_contra hvA; exact huvA ⟨fun h ↦ absurd h huA, fun h ↦ absurd h hvA⟩
          exact ⟨v, Finset.mem_inter.mpr ⟨hvA, hvJ⟩,
            u, Finset.mem_sdiff.mpr ⟨huJ, fun h ↦ huA (Finset.mem_inter.mp h).1⟩, Sym2.eq_swap⟩
      · rintro ⟨a, haAJ, b, hbJA, heq⟩
        obtain ⟨haA, haJ⟩ := Finset.mem_inter.mp haAJ
        obtain ⟨hbJ, hbAJ⟩ := Finset.mem_sdiff.mp hbJA
        have hbA : b ∉ A := fun h ↦ hbAJ (Finset.mem_inter.mpr ⟨h, hbJ⟩)
        have huJ : u ∈ S ∩ W := by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        have hvJ : v ∈ S ∩ W := by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        obtain ⟨huS, huW⟩ := Finset.mem_inter.mp huJ; obtain ⟨hvS, hvW⟩ := Finset.mem_inter.mp hvJ
        have huvA : ¬ (u ∈ A ↔ v ∈ A) := by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
        refine ⟨(mem_triNeg_iff huS hvS hnd).mpr huvA, (mem_triNeg_iff huW hvW hnd).mpr ?_⟩
        rcases compat_mem_iff hcompat with hB | hB <;> · have := hB u huJ; have := hB v hvJ; tauto
  rw [hinter, card_crossPairs_of_disjoint disjoint_sdiff_self_right]

private lemma prob_cylinder_inter_of_compat {n : ℕ} (p : unitInterval)
    {S W A B : Finset (Fin n)} (hS : S.card = 6) (hW : W.card = 6)
    (hA : A ∈ S.powersetCard 3) (hB : B ∈ W.powersetCard 3)
    (hcompat : B ∩ (S ∩ W) = A ∩ (S ∩ W) ∨ B ∩ (S ∩ W) = (S ∩ W) \ (A ∩ (S ∩ W))) :
    (erdosRenyiMeasure (Fin n) p).real
        (graphCylinder n (triPos S A) (triNeg S A) ∩
          graphCylinder n (triPos W B) (triNeg W B)) =
      overlapTerm p (S ∩ W).card (A ∩ (S ∩ W)).card := by
  obtain ⟨hAS, _⟩ := Finset.mem_powersetCard.mp hA
  obtain ⟨hBW, _⟩ := Finset.mem_powersetCard.mp hB
  rw [graphCylinder_inter, erdosRenyiMeasure_real_graphCylinder n p
    (disjoint_tri_of_compat hAS hBW hcompat)]
  have hsdiff_card : ((S ∩ W) \ (A ∩ (S ∩ W))).card = (S ∩ W).card - (A ∩ (S ∩ W)).card :=
    Finset.card_sdiff_of_subset Finset.inter_subset_right
  have hpos_uni := Finset.card_union_add_card_inter (triPos S A) (triPos W B)
  rw [card_triPos hS hA, card_triPos hW hB, card_triPos_inter_of_compat hAS hBW hcompat,
    hsdiff_card] at hpos_uni
  have hneg_uni := Finset.card_union_add_card_inter (triNeg S A) (triNeg W B)
  rw [card_triNeg hS hA, card_triNeg hW hB, card_triNeg_inter_of_compat hAS hBW hcompat,
    hsdiff_card] at hneg_uni
  rw [overlapTerm]; congr 2 <;> omega

private lemma prob_cylinder_inter_sum_B {n : ℕ} (p : unitInterval)
    {S W A : Finset (Fin n)} (hS : S.card = 6) (hW : W.card = 6)
    (hA : A ∈ S.powersetCard 3) (hk2 : 2 ≤ (S ∩ W).card) :
    ∑ B ∈ W.powersetCard 3,
        (erdosRenyiMeasure (Fin n) p).real
          (graphCylinder n (triPos S A) (triNeg S A) ∩
            graphCylinder n (triPos W B) (triNeg W B)) =
      (((6 - (S ∩ W).card).choose (3 - (A ∩ (S ∩ W)).card) +
          (6 - (S ∩ W).card).choose (3 - ((S ∩ W).card - (A ∩ (S ∩ W)).card)) : ℕ) : ℝ) *
        overlapTerm p (S ∩ W).card (A ∩ (S ∩ W)).card := by
  obtain ⟨hAS, hAc⟩ := Finset.mem_powersetCard.mp hA
  set J := S ∩ W; set k := J.card; set AJ := A ∩ J; set r := AJ.card
  have hJW : J ⊆ W := Finset.inter_subset_right
  have hAJ_sub : AJ ⊆ J := Finset.inter_subset_right
  have hJA_sub : J \ AJ ⊆ J := Finset.sdiff_subset
  have hr3 : r ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans_eq hAc
  have hkr3 : k - r ≤ 3 := by
    have hJA_eq : J \ AJ = J \ A := by
      ext x; simp only [AJ, Finset.mem_sdiff, Finset.mem_inter]; tauto
    rw [← Finset.card_sdiff_of_subset hAJ_sub, hJA_eq]
    exact (Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.inter_subset_left le_rfl)).trans_eq
      (card_sdiff_eq_three hS hA)
  let Pcompat : Finset (Fin n) → Prop := fun B ↦ B ∩ J = AJ ∨ B ∩ J = J \ AJ
  rw [← Finset.sum_filter_of_ne (fun B _ hne ↦ by_contra fun hn ↦ hne (by
    rw [graphCylinder_inter, graphCylinder_eq_empty_of_not_disjoint n
      (not_disjoint_tri_of_not_compat hn), measureReal_empty]))]
  have hne_AJ : AJ ≠ J \ AJ := fun heq ↦ by
    obtain ⟨x, hxJ⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
    by_cases hx : x ∈ AJ
    · have hx' := hx; rw [heq] at hx'; exact (Finset.mem_sdiff.mp hx').2 hx
    · exact hx (heq ▸ Finset.mem_sdiff.mpr ⟨hxJ, hx⟩)
  have hdisj_filt : Disjoint ((W.powersetCard 3).filter (fun B ↦ B ∩ J = AJ))
      ((W.powersetCard 3).filter (fun B ↦ B ∩ J = J \ AJ)) :=
    Finset.disjoint_left.mpr fun B h1 h2 ↦
      hne_AJ ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [show (W.powersetCard 3).filter Pcompat = (W.powersetCard 3).filter (fun B ↦ B ∩ J = AJ) ∪
      (W.powersetCard 3).filter (fun B ↦ B ∩ J = J \ AJ)
    from by ext B; simp only [Finset.mem_filter, Finset.mem_union, Pcompat]; tauto,
    Finset.sum_union hdisj_filt]
  have hfiber : ∀ T ⊆ J, T.card ≤ 3 → (T = AJ ∨ T = J \ AJ) →
      ∑ B ∈ (W.powersetCard 3).filter (fun B ↦ B ∩ J = T),
        (erdosRenyiMeasure (Fin n) p).real
          (graphCylinder n (triPos S A) (triNeg S A) ∩
            graphCylinder n (triPos W B) (triNeg W B)) =
      ((6 - k).choose (3 - T.card) : ℝ) * overlapTerm p k r := by
    intro T hTJ hT3 hT
    have hconst : ∀ B ∈ (W.powersetCard 3).filter (fun B ↦ B ∩ J = T),
        (erdosRenyiMeasure (Fin n) p).real
          (graphCylinder n (triPos S A) (triNeg S A) ∩
            graphCylinder n (triPos W B) (triNeg W B)) = overlapTerm p k r := fun B hB ↦
      prob_cylinder_inter_of_compat p hS hW hA (Finset.mem_filter.mp hB).1
        (hT.elim (fun h ↦ Or.inl ((Finset.mem_filter.mp hB).2.trans h))
          (fun h ↦ Or.inr ((Finset.mem_filter.mp hB).2.trans h)))
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
      card_powersetCard_filter_inter_eq W J T hJW hTJ hT3, hW]
  have hcard_sdiff : (J \ AJ).card = k - r := Finset.card_sdiff_of_subset hAJ_sub
  rw [hfiber AJ hAJ_sub hr3 (Or.inl rfl), hfiber (J \ AJ) hJA_sub (hcard_sdiff ▸ hkr3) (Or.inr rfl),
    hcard_sdiff, Nat.cast_add, add_mul]

private lemma four_mul_prob_inter_eq {n : ℕ} (p : unitInterval)
    {S W : Finset (Fin n)} (hS : S.card = 6) (hW : W.card = 6) (hk2 : 2 ≤ (S ∩ W).card) :
    4 * (erdosRenyiMeasure (Fin n) p).real (graphEventT S ∩ graphEventT W) =
      ∑ r ∈ Finset.range 4,
        (((S ∩ W).card.choose r * (6 - (S ∩ W).card).choose (3 - r) *
          ((6 - (S ∩ W).card).choose (3 - r) +
            (6 - (S ∩ W).card).choose (3 - ((S ∩ W).card - r))) : ℕ) : ℝ) *
          overlapTerm p (S ∩ W).card r := by
  let μ := erdosRenyiMeasure (Fin n) p
  let J := S ∩ W; let k := J.card
  let cyl : Finset (Fin n) × Finset (Fin n) → Set (SimpleGraph (Fin n)) :=
    fun AB ↦ graphCylinder n (triPos S AB.1) (triNeg S AB.1) ∩
      graphCylinder n (triPos W AB.2) (triNeg W AB.2)
  have hfun : (fun G : SimpleGraph (Fin n) ↦
        4 * (graphEventT S ∩ graphEventT W).indicator (1 : SimpleGraph (Fin n) → ℝ) G) =
      fun G ↦ ∑ AB ∈ S.powersetCard 3 ×ˢ W.powersetCard 3,
        (cyl AB).indicator (1 : SimpleGraph (Fin n) → ℝ) G := by
    ext G
    have hprod : 4 * (graphEventT S ∩ graphEventT W).indicator (1 : SimpleGraph (Fin n) → ℝ) G =
        (2 * (graphEventT S).indicator (1 : SimpleGraph (Fin n) → ℝ) G) *
        (2 * (graphEventT W).indicator (1 : SimpleGraph (Fin n) → ℝ) G) := by
      by_cases h1 : G ∈ graphEventT S <;> by_cases h2 : G ∈ graphEventT W <;>
        simp [h1, h2]; norm_num
    rw [hprod, two_mul_indicator_graphEventT_eq_sum hS, two_mul_indicator_graphEventT_eq_sum hW,
      Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    by_cases h1 : G ∈ graphCylinder n (triPos S A) (triNeg S A) <;>
      by_cases h2 : G ∈ graphCylinder n (triPos W B) (triNeg W B) <;> simp [cyl, h1, h2]
  have hint : 4 * μ.real (graphEventT S ∩ graphEventT W) =
      ∑ A ∈ S.powersetCard 3, ∑ B ∈ W.powersetCard 3, μ.real (cyl (A, B)) := by
    have hL : ∫ G, 4 * (graphEventT S ∩ graphEventT W).indicator
          (1 : SimpleGraph (Fin n) → ℝ) G ∂μ =
        4 * μ.real (graphEventT S ∩ graphEventT W) := by
      rw [integral_const_mul, integral_indicator_one (Set.toFinite _).measurableSet]
    have hR : ∫ G, (∑ AB ∈ S.powersetCard 3 ×ˢ W.powersetCard 3,
          (cyl AB).indicator (1 : SimpleGraph (Fin n) → ℝ) G) ∂μ =
        ∑ AB ∈ S.powersetCard 3 ×ˢ W.powersetCard 3, μ.real (cyl AB) :=
      integral_sum_indicator_one μ (S.powersetCard 3 ×ˢ W.powersetCard 3) _
        fun _ _ ↦ (Set.toFinite _).measurableSet
    rw [← hL, hfun, hR, Finset.sum_product]
  rw [hint, Finset.sum_congr rfl fun A hA ↦ prob_cylinder_inter_sum_B p hS hW hA hk2]
  have hmaps : ∀ A ∈ S.powersetCard 3, (A ∩ J).card ∈ Finset.range 4 := fun A hA ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.card_le_card Finset.inter_subset_left).trans_eq (Finset.mem_powersetCard.mp hA).2))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr3 : r ≤ 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hconst : ∀ A ∈ (S.powersetCard 3).filter (fun A ↦ (A ∩ J).card = r),
      (((6 - k).choose (3 - (A ∩ J).card) +
          (6 - k).choose (3 - (k - (A ∩ J).card)) : ℕ) : ℝ) * overlapTerm p k (A ∩ J).card =
      (((6 - k).choose (3 - r) + (6 - k).choose (3 - (k - r)) : ℕ) : ℝ) *
        overlapTerm p k r := fun A hA ↦ by rw [(Finset.mem_filter.mp hA).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    card_powersetCard_filter_inter_card_eq S J Finset.inter_subset_left hr3, hS]
  push_cast; ring

private lemma four_mul_prob_inter_bound_of_card_eq {n : ℕ} (p : unitInterval)
    {S W : Finset (Fin n)} (hS : S.card = 6) (hW : W.card = 6)
    {k : ℕ} (hk : (S ∩ W).card = k) (hk2 : 2 ≤ k) :
    4 * (erdosRenyiMeasure (Fin n) p).real (graphEventT S ∩ graphEventT W) ≤
      if k = 2 then 4 * (16 * (p : ℝ) ^ 11 * (1 - (p : ℝ)) ^ 18 +
          36 * (p : ℝ) ^ 12 * (1 - (p : ℝ)) ^ 17)
      else if k = 3 then 4 * (27 * (p : ℝ) ^ 11 * (1 - (p : ℝ)) ^ 16 +
          (p : ℝ) ^ 9 * (1 - (p : ℝ)) ^ 18)
      else if k = 4 then 4 * (12 * (p : ℝ) ^ 10 * (1 - (p : ℝ)) ^ 14 +
          4 * (p : ℝ) ^ 9 * (1 - (p : ℝ)) ^ 15)
      else if k = 5 then 4 * (10 * (p : ℝ) ^ 8 * (1 - (p : ℝ)) ^ 12)
      else if k = 6 then 4 * (10 * (p : ℝ) ^ 6 * (1 - (p : ℝ)) ^ 9)
      else 0 := by
  have hk6 : k ≤ 6 := hk ▸ (Finset.card_le_card Finset.inter_subset_left).trans_eq hS
  rw [four_mul_prob_inter_eq p hS hW (hk ▸ hk2), hk]
  have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [↓reduceIte, overlapTerm, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, Nat.choose_zero_right, Nat.choose_zero_succ,
        Nat.choose_succ_succ]
      norm_num; linarith

private lemma choose_six_mul_choose_sub_le (n k : ℕ) (hk : k ≤ 6) :
    (n.choose 6 : ℝ) * ((n - 6).choose (6 - k) : ℝ) ≤
      (n : ℝ) ^ (12 - k) / (720 * ((6 - k).factorial : ℝ)) := by
  have h1 : (n.choose 6 : ℝ) ≤ (n : ℝ) ^ 6 / 720 := by
    simpa [Nat.factorial_succ] using (Nat.choose_le_pow_div 6 n)
  have h2 : ((n - 6).choose (6 - k) : ℝ) ≤ (n : ℝ) ^ (6 - k) / ((6 - k).factorial : ℝ) := by
    have h2a : ((n - 6).choose (6 - k) : ℝ) ≤
        ((n - 6 : ℕ) : ℝ) ^ (6 - k) / ((6 - k).factorial : ℝ) :=
      Nat.choose_le_pow_div (6 - k) (n - 6)
    have h2b : ((n - 6 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 6
    exact h2a.trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h2b (6 - k)) (Nat.cast_nonneg _))
  have hmul := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
  have hpow : (n : ℝ) ^ 6 * (n : ℝ) ^ (6 - k) = (n : ℝ) ^ (12 - k) := by
    rw [← pow_add, show 6 + (6 - k) = 12 - k by omega]
  calc (n.choose 6 : ℝ) * ((n - 6).choose (6 - k) : ℝ)
      ≤ ((n : ℝ) ^ 6 / 720) * ((n : ℝ) ^ (6 - k) / ((6 - k).factorial : ℝ)) := hmul
    _ = (n : ℝ) ^ (12 - k) / (720 * ((6 - k).factorial : ℝ)) := by rw [← hpow]; ring

private lemma variance_eq_sum_cov {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (s : Finset α) (A : α → Set Ω)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    Var[fun ω ↦ ∑ i ∈ s, (A i).indicator (1 : Ω → ℝ) ω; P] =
      ∑ i ∈ s, ∑ j ∈ s, (P.real (A i ∩ A j) - P.real (A i) * P.real (A j)) := by
  have hLp : MemLp (fun ω ↦ ∑ i ∈ s, (A i).indicator (1 : Ω → ℝ) ω) 2 P :=
    memLp_finsetSum s fun i hi ↦
      (memLp_const (μ := P) (p := 2) (1 : ℝ)).indicator (hA i hi).nullMeasurableSet
  rw [variance_eq_sub hLp]
  change (∫ ω, (∑ i ∈ s, (A i).indicator (1 : Ω → ℝ) ω) ^ 2 ∂P) -
    (∫ ω, ∑ i ∈ s, (A i).indicator (1 : Ω → ℝ) ω ∂P) ^ 2 = _
  rw [integral_sq_sum_indicator_one P s A hA, integral_sum_indicator_one P s A hA, sq,
    Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]

/-- Sharp quarter-prefactor variance upper bound for the induced $T = K_3 \sqcup K_3$ count in
$G(n, p)$. -/
theorem variance_inducedSubgraphCount_graphT_quarter_le (n : ℕ) (p : unitInterval) :
    ProbabilityTheory.variance
        (fun G : SimpleGraph (Fin n) ↦ (inducedSubgraphCount graphT G : ℝ))
        (ProbabilityTheory.erdosRenyiMeasure (Fin n) p) ≤
      (1 / 4 : ℝ) *
        ((n : ℝ) ^ 10 * (p : ℝ) ^ 11 * (1 - (p : ℝ)) ^ 18 +
          (n : ℝ) ^ 10 * (p : ℝ) ^ 12 * (1 - (p : ℝ)) ^ 17 +
          (n : ℝ) ^ 9 * (p : ℝ) ^ 11 * (1 - (p : ℝ)) ^ 16 +
          (n : ℝ) ^ 9 * (p : ℝ) ^ 9 * (1 - (p : ℝ)) ^ 18 +
          (n : ℝ) ^ 8 * (p : ℝ) ^ 10 * (1 - (p : ℝ)) ^ 14 +
          (n : ℝ) ^ 8 * (p : ℝ) ^ 9 * (1 - (p : ℝ)) ^ 15 +
          (n : ℝ) ^ 7 * (p : ℝ) ^ 8 * (1 - (p : ℝ)) ^ 12 +
          (n : ℝ) ^ 6 * (p : ℝ) ^ 6 * (1 - (p : ℝ)) ^ 9) := by
  classical
  let μ := ProbabilityTheory.erdosRenyiMeasure (Fin n) p
  let K : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 6
  let X : SimpleGraph (Fin n) → ℝ := fun G ↦ (inducedSubgraphCount graphT G : ℝ)
  have hvar_eq : ProbabilityTheory.variance X μ =
      ∑ S ∈ K, ∑ W ∈ K, (μ.real (graphEventT S ∩ graphEventT W) -
        μ.real (graphEventT S) * μ.real (graphEventT W)) := by
    rw [show X = fun G ↦ ∑ S ∈ K, (graphEventT S).indicator (1 : SimpleGraph (Fin n) → ℝ) G
      from funext coe_inducedSubgraphCount_graphT_eq_sum]
    exact variance_eq_sum_cov μ K graphEventT fun _ _ ↦ (Set.toFinite _).measurableSet
  have h4var : 4 * ProbabilityTheory.variance X μ ≤
      ∑ S ∈ K, ∑ W ∈ K.filter (fun W ↦ 2 ≤ (S ∩ W).card),
        4 * μ.real (graphEventT S ∩ graphEventT W) := by
    rw [hvar_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not K (fun W ↦ 2 ≤ (S ∩ W).card)]
    have hzero : ∑ W ∈ K.filter (fun W ↦ ¬ 2 ≤ (S ∩ W).card),
        (μ.real (graphEventT S ∩ graphEventT W) -
          μ.real (graphEventT S) * μ.real (graphEventT W)) = 0 :=
      Finset.sum_eq_zero fun W hW ↦ by
        have hle1 : (S ∩ W).card ≤ 1 := by have := (Finset.mem_filter.mp hW).2; omega
        rw [erdosRenyiMeasure_real_graphEventT_inter_of_inter_card_le_one p hle1, sub_self]
    rw [hzero, add_zero, Finset.mul_sum]
    exact Finset.sum_le_sum fun W _ ↦ mul_le_mul_of_nonneg_left
      (sub_le_self _ (mul_nonneg measureReal_nonneg measureReal_nonneg)) (by norm_num)
  let f : ℕ → ℝ := fun k ↦
    if k = 2 then 4 * (16 * (p : ℝ) ^ 11 * (1 - (p : ℝ)) ^ 18 +
        36 * (p : ℝ) ^ 12 * (1 - (p : ℝ)) ^ 17)
    else if k = 3 then 4 * (27 * (p : ℝ) ^ 11 * (1 - (p : ℝ)) ^ 16 +
        (p : ℝ) ^ 9 * (1 - (p : ℝ)) ^ 18)
    else if k = 4 then 4 * (12 * (p : ℝ) ^ 10 * (1 - (p : ℝ)) ^ 14 +
        4 * (p : ℝ) ^ 9 * (1 - (p : ℝ)) ^ 15)
    else if k = 5 then 4 * (10 * (p : ℝ) ^ 8 * (1 - (p : ℝ)) ^ 12)
    else if k = 6 then 4 * (10 * (p : ℝ) ^ 6 * (1 - (p : ℝ)) ^ 9)
    else 0
  have hS_bound : ∀ S ∈ K,
      (∑ W ∈ K.filter (fun W ↦ 2 ≤ (S ∩ W).card),
        4 * μ.real (graphEventT S ∩ graphEventT W)) ≤
      ∑ k ∈ Finset.Icc 2 6,
        (((6 : ℕ).choose k * (n - 6).choose (6 - k) : ℕ) : ℝ) * f k := by
    intro S hS
    have hScard : S.card = 6 := (Finset.mem_powersetCard.mp hS).2
    refine (Finset.sum_le_sum fun W hW ↦ four_mul_prob_inter_bound_of_card_eq p hScard
      (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hW).1).2
      (k := (S ∩ W).card) rfl (Finset.mem_filter.mp hW).2).trans_eq ?_
    have hmaps : ∀ W ∈ K.filter (fun W ↦ 2 ≤ (S ∩ W).card),
        (S ∩ W).card ∈ Finset.Icc 2 6 := fun W hW ↦
      Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hW).2,
        (Finset.card_le_card Finset.inter_subset_left).trans_eq hScard⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk6 : k ≤ 6 := (Finset.mem_Icc.mp hk).2
    have hconst : ∀ W ∈ (K.filter (fun W ↦ 2 ≤ (S ∩ W).card)).filter
          (fun W ↦ (S ∩ W).card = k),
        f (S ∩ W).card = f k := fun W hW ↦ by rw [(Finset.mem_filter.mp hW).2]
    have hfilt : (K.filter (fun W ↦ 2 ≤ (S ∩ W).card)).filter (fun W ↦ (S ∩ W).card = k) =
        K.filter (fun W ↦ (W ∩ S).card = k) := by
      ext W; simp only [Finset.mem_filter, Finset.inter_comm W S]
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3 ▸ hk2⟩, h3⟩⟩
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfilt,
      card_powersetCard_filter_inter_card_eq Finset.univ S (Finset.subset_univ S) hk6,
      hScard, Finset.card_univ, Fintype.card_fin]
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hq0 : 0 ≤ 1 - (p : ℝ) := unitInterval.one_sub_nonneg p
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsum_all : (∑ S ∈ K, ∑ W ∈ K.filter (fun W ↦ 2 ≤ (S ∩ W).card),
        4 * μ.real (graphEventT S ∩ graphEventT W)) ≤
      ∑ k ∈ Finset.Icc 2 6,
        ((n.choose 6 * (n - 6).choose (6 - k) : ℕ) : ℝ) * ((6 : ℕ).choose k : ℝ) * f k := by
    have h1 := Finset.sum_le_sum hS_bound
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    simp only [K, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h1
    rw [Finset.mul_sum] at h1
    exact h1.trans_eq (Finset.sum_congr rfl fun k _ ↦ by push_cast; ring)
  have hf_nn : ∀ k ∈ Finset.Icc 2 6, 0 ≤ f k := fun k hk ↦ by
    have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
      have := (Finset.mem_Icc.mp hk).1; have := (Finset.mem_Icc.mp hk).2; omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl <;> simp only [f, ↓reduceIte] <;> positivity
  have hsum_pow : (∑ k ∈ Finset.Icc 2 6,
        ((n.choose 6 * (n - 6).choose (6 - k) : ℕ) : ℝ) * ((6 : ℕ).choose k : ℝ) * f k) ≤
      ∑ k ∈ Finset.Icc 2 6,
        ((n : ℝ) ^ (12 - k) / (720 * ((6 - k).factorial : ℝ))) *
          ((6 : ℕ).choose k : ℝ) * f k :=
    Finset.sum_le_sum fun k hk ↦ by
      have hch := choose_six_mul_choose_sub_le n k (Finset.mem_Icc.mp hk).2
      push_cast
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hch (Nat.cast_nonneg _)) (hf_nn k hk)
  have hfinal : (∑ k ∈ Finset.Icc 2 6,
        ((n : ℝ) ^ (12 - k) / (720 * ((6 - k).factorial : ℝ))) *
          ((6 : ℕ).choose k : ℝ) * f k) ≤ varBound8 n p := by
    have hIcc : Finset.Icc 2 6 = {2, 3, 4, 5, 6} := by decide
    have hfac : Nat.factorial 4 = 24 ∧ Nat.factorial 3 = 6 ∧ Nat.factorial 2 = 2 ∧
        Nat.factorial 1 = 1 ∧ Nat.factorial 0 = 1 := by decide
    have hch : Nat.choose 6 2 = 15 ∧ Nat.choose 6 3 = 20 ∧ Nat.choose 6 4 = 15 ∧
        Nat.choose 6 5 = 6 ∧ Nat.choose 6 6 = 1 := by decide
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only [f, varBound8]; simp only [hfac, hch]; norm_num
    nlinarith [mul_nonneg (pow_nonneg hn0 10) (mul_nonneg (pow_nonneg hp0 11) (pow_nonneg hq0 18)),
      mul_nonneg (pow_nonneg hn0 10) (mul_nonneg (pow_nonneg hp0 12) (pow_nonneg hq0 17)),
      mul_nonneg (pow_nonneg hn0 9) (mul_nonneg (pow_nonneg hp0 11) (pow_nonneg hq0 16)),
      mul_nonneg (pow_nonneg hn0 9) (mul_nonneg (pow_nonneg hp0 9) (pow_nonneg hq0 18)),
      mul_nonneg (pow_nonneg hn0 8) (mul_nonneg (pow_nonneg hp0 10) (pow_nonneg hq0 14)),
      mul_nonneg (pow_nonneg hn0 8) (mul_nonneg (pow_nonneg hp0 9) (pow_nonneg hq0 15)),
      mul_nonneg (pow_nonneg hn0 7) (mul_nonneg (pow_nonneg hp0 8) (pow_nonneg hq0 12)),
      mul_nonneg (pow_nonneg hn0 6) (mul_nonneg (pow_nonneg hp0 6) (pow_nonneg hq0 9))]
  have hle_bound8 : 4 * ProbabilityTheory.variance X μ ≤ varBound8 n p :=
    h4var.trans (hsum_all.trans (hsum_pow.trans hfinal))
  change ProbabilityTheory.variance X μ ≤ (1 / 4 : ℝ) * varBound8 n p
  linarith

/-- Variance upper bound for the induced $T = K_3 \sqcup K_3$ count in $G(n, p)$. -/
theorem variance_inducedSubgraphCount_graphT (n : ℕ) (p : unitInterval) :
    ProbabilityTheory.variance
        (fun G : SimpleGraph (Fin n) ↦ (inducedSubgraphCount graphT G : ℝ))
        (ProbabilityTheory.erdosRenyiMeasure (Fin n) p) ≤
      (n : ℝ) ^ 10 * (p : ℝ) ^ 11 * (1 - (p : ℝ)) ^ 18 +
        (n : ℝ) ^ 10 * (p : ℝ) ^ 12 * (1 - (p : ℝ)) ^ 17 +
        (n : ℝ) ^ 9 * (p : ℝ) ^ 11 * (1 - (p : ℝ)) ^ 16 +
        (n : ℝ) ^ 9 * (p : ℝ) ^ 9 * (1 - (p : ℝ)) ^ 18 +
        (n : ℝ) ^ 8 * (p : ℝ) ^ 10 * (1 - (p : ℝ)) ^ 14 +
        (n : ℝ) ^ 8 * (p : ℝ) ^ 9 * (1 - (p : ℝ)) ^ 15 +
        (n : ℝ) ^ 7 * (p : ℝ) ^ 8 * (1 - (p : ℝ)) ^ 12 +
        (n : ℝ) ^ 6 * (p : ℝ) ^ 6 * (1 - (p : ℝ)) ^ 9 := by
  have hq : ProbabilityTheory.variance
      (fun G : SimpleGraph (Fin n) ↦ (inducedSubgraphCount graphT G : ℝ))
      (ProbabilityTheory.erdosRenyiMeasure (Fin n) p) ≤ (1 / 4 : ℝ) * varBound8 n p :=
    variance_inducedSubgraphCount_graphT_quarter_le n p
  have hnonneg : 0 ≤ varBound8 n p := by
    have := unitInterval.nonneg p; have := unitInterval.one_sub_nonneg p
    dsimp [varBound8]; positivity
  change _ ≤ varBound8 n p
  linarith

end SecondMoment

/-! ### 4. Erratum Witness, Chebyshev Lower Bound, and Threshold Function -/

section ChebyshevAndThreshold

/-- Witness at $n = 6$ and $p = 1/2$ showing that $\mathbb{E}[Y_T(6, 1/2)] = 10 / 2^{15}$, whereas
the unquotiented formula $20 \binom{6}{6} p^6 (1 - p)^9$ evaluates to $20 / 2^{15}$. -/
theorem erratum_expectation_T_counterexample :
    let p : unitInterval := ⟨1 / 2, by norm_num⟩
    ∫ G, (inducedSubgraphCount graphT G : ℝ) ∂(ProbabilityTheory.erdosRenyiMeasure (Fin 6) p) =
        10 / 2 ^ 15 ∧
      20 * ((Nat.choose 6 6 : ℕ) : ℝ) * (p : ℝ) ^ 6 * (1 - (p : ℝ)) ^ 9 = 20 / 2 ^ 15 ∧
      (10 : ℝ) / 2 ^ 15 ≠ 20 / 2 ^ 15 := by
  intro p
  rw [expectation_inducedSubgraphCount_graphT 6 p]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [p]

/-- Chebyshev second-moment lower bound for containing $T = K_3 \sqcup K_3$ as an induced
subgraph in $G(n, p)$. -/
theorem prob_zero_lt_inducedSubgraphCount_graphT_ge (n : ℕ) (hn : 6 ≤ n) (p : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    1 - ((n : ℝ) ^ 10 * (p : ℝ) ^ 11 * (1 - (p : ℝ)) ^ 18 +
          (n : ℝ) ^ 10 * (p : ℝ) ^ 12 * (1 - (p : ℝ)) ^ 17 +
          (n : ℝ) ^ 9 * (p : ℝ) ^ 11 * (1 - (p : ℝ)) ^ 16 +
          (n : ℝ) ^ 9 * (p : ℝ) ^ 9 * (1 - (p : ℝ)) ^ 18 +
          (n : ℝ) ^ 8 * (p : ℝ) ^ 10 * (1 - (p : ℝ)) ^ 14 +
          (n : ℝ) ^ 8 * (p : ℝ) ^ 9 * (1 - (p : ℝ)) ^ 15 +
          (n : ℝ) ^ 7 * (p : ℝ) ^ 8 * (1 - (p : ℝ)) ^ 12 +
          (n : ℝ) ^ 6 * (p : ℝ) ^ 6 * (1 - (p : ℝ)) ^ 9) /
        (400 * (n.choose 6 : ℝ) ^ 2 * (p : ℝ) ^ 12 * (1 - (p : ℝ)) ^ 18) ≤
      (ProbabilityTheory.erdosRenyiMeasure (Fin n) p).real
        {G : SimpleGraph (Fin n) | 0 < inducedSubgraphCount graphT G} := by
  let μ := ProbabilityTheory.erdosRenyiMeasure (Fin n) p
  let Z : SimpleGraph (Fin n) → ℝ := fun G ↦ (inducedSubgraphCount graphT G : ℝ)
  have hExp : ∫ G, Z G ∂μ = 10 * (n.choose 6 : ℝ) * (p : ℝ) ^ 6 * (1 - (p : ℝ)) ^ 9 :=
    expectation_inducedSubgraphCount_graphT n p
  have hch_pos : (0 : ℝ) < (n.choose 6 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hq_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hExp_pos : 0 < ∫ G, Z G ∂μ := by rw [hExp]; positivity
  have hcheb := measureReal_eq_zero_le_variance_div_sq
    (memLp_inducedSubgraphCount_graphT n p) (Filter.Eventually.of_forall fun G ↦ Nat.cast_nonneg _)
    hExp_pos
  have hcompl : {G : SimpleGraph (Fin n) | Z G = 0} =
      {G : SimpleGraph (Fin n) | 0 < inducedSubgraphCount graphT G}ᶜ := by
    ext G; simp only [Z, Set.mem_ofPred_eq, Set.mem_compl_iff, Nat.cast_eq_zero]; omega
  rw [hcompl, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet] at hcheb
  have hvar : ProbabilityTheory.variance Z μ ≤ (1 / 4 : ℝ) * varBound8 n p :=
    variance_inducedSubgraphCount_graphT_quarter_le n p
  have hExp_sq : (∫ G, Z G ∂μ) ^ 2 =
      100 * (n.choose 6 : ℝ) ^ 2 * (p : ℝ) ^ 12 * (1 - (p : ℝ)) ^ 18 := by rw [hExp]; ring
  have hden_pos : 0 < 400 * (n.choose 6 : ℝ) ^ 2 * (p : ℝ) ^ 12 * (1 - (p : ℝ)) ^ 18 := by
    positivity
  have hdiv_le : ProbabilityTheory.variance Z μ / (∫ G, Z G ∂μ) ^ 2 ≤
      varBound8 n p / (400 * (n.choose 6 : ℝ) ^ 2 * (p : ℝ) ^ 12 * (1 - (p : ℝ)) ^ 18) := by
    rw [hExp_sq]
    have h1 := div_le_div_of_nonneg_right (by linarith : 4 * ProbabilityTheory.variance Z μ ≤
      varBound8 n p) hden_pos.le
    have h4 : 4 * ProbabilityTheory.variance Z μ /
          (400 * (n.choose 6 : ℝ) ^ 2 * (p : ℝ) ^ 12 * (1 - (p : ℝ)) ^ 18) =
        ProbabilityTheory.variance Z μ /
          (100 * (n.choose 6 : ℝ) ^ 2 * (p : ℝ) ^ 12 * (1 - (p : ℝ)) ^ 18) := by
      have hne : (n.choose 6 : ℝ) ^ 2 * (p : ℝ) ^ 12 * (1 - (p : ℝ)) ^ 18 ≠ 0 := by positivity
      field_simp [hne]; ring
    linarith
  change 1 - varBound8 n p / _ ≤ _
  linarith

/-- Subcritical threshold limit: if $p (1 - p)^{3/2} = o(1 / n)$, then the probability that
$G(n, p)$ contains an induced copy of $T = K_3 \sqcup K_3$ converges to $0$. -/
theorem tendsto_prob_inducedSubgraphCount_graphT_zero (p : ℕ → unitInterval)
    (hp : (fun n : ℕ ↦ (p n : ℝ) * (1 - (p n : ℝ)) ^ ((3 : ℝ) / 2)) =o[Filter.atTop]
      (fun n : ℕ ↦ (1 : ℝ) / n)) :
    Filter.Tendsto
      (fun n ↦ (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) | 0 < inducedSubgraphCount graphT G})
      Filter.atTop (nhds 0) := by
  let u : ℕ → ℝ := fun n ↦ (n : ℝ) * ((p n : ℝ) * (1 - (p n : ℝ)) ^ ((3 : ℝ) / 2))
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds 0) := by
    refine hp.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [u]; field_simp [hn0]
  have hbound : ∀ n : ℕ,
      (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) | 0 < inducedSubgraphCount graphT G} ≤
      10 * (u n) ^ 6 := by
    intro n
    let μ := ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)
    let E : Set (SimpleGraph (Fin n)) := {G | 0 < inducedSubgraphCount graphT G}
    have hmarkov : μ.real E ≤ ∫ G, (inducedSubgraphCount graphT G : ℝ) ∂μ := by
      rw [← integral_indicator_one (Set.toFinite E).measurableSet]
      refine integral_mono
        ((integrable_const (1 : ℝ)).indicator (Set.toFinite E).measurableSet)
        (integrable_inducedSubgraphCount graphT n (p n)) fun G ↦ ?_
      by_cases hG : G ∈ E
      · have h1 : (1 : ℝ) ≤ (inducedSubgraphCount graphT G : ℝ) := by exact_mod_cast hG
        simpa [E, hG] using h1
      · simp [E, hG]
    rw [expectation_inducedSubgraphCount_graphT n (p n)] at hmarkov
    have hch : (n.choose 6 : ℝ) ≤ (n : ℝ) ^ 6 := by exact_mod_cast Nat.choose_le_pow n 6
    have hp0 : 0 ≤ (p n : ℝ) := unitInterval.nonneg (p n)
    have hq0 : 0 ≤ 1 - (p n : ℝ) := unitInterval.one_sub_nonneg (p n)
    have hpow : (u n) ^ 6 = (n : ℝ) ^ 6 * (p n : ℝ) ^ 6 * (1 - (p n : ℝ)) ^ 9 := by
      dsimp only [u]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((1 - (p n : ℝ)) ^ ((3 : ℝ) / 2)) 6,
        ← Real.rpow_mul hq0, show ((3 : ℝ) / 2) * ((6 : ℕ) : ℝ) = ((9 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      ring
    have hmul : 10 * (n.choose 6 : ℝ) * (p n : ℝ) ^ 6 * (1 - (p n : ℝ)) ^ 9 ≤
        10 * (u n) ^ 6 := by
      rw [hpow]
      have h1 : 10 * (n.choose 6 : ℝ) ≤ 10 * (n : ℝ) ^ 6 := by linarith
      linarith [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (pow_nonneg hp0 6)) (pow_nonneg hq0 9)]
    exact hmarkov.trans hmul
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hbound
    (by simpa using (tendsto_const_nhds (x := (10 : ℝ))).mul (hu_tendsto.pow 6))

private lemma choose_six_ge_pow_div {n : ℕ} (hn : 6 ≤ n) :
    (n : ℝ) ^ 6 / (720 * 6 ^ 6) ≤ (n.choose 6 : ℝ) := by
  have hnat : n ^ 6 ≤ 6 ^ 6 * (720 * n.choose 6) := by
    have hdesc : 720 * n.choose 6 = ∏ i ∈ Finset.range 6, (n - i) := by
      simpa [Nat.factorial_succ] using
        (Nat.descFactorial_eq_factorial_mul_choose n 6).symm.trans
          (Nat.descFactorial_eq_prod_range n 6)
    have h6 : 6 ^ 6 = ∏ _ ∈ Finset.range 6, 6 := by rw [Finset.prod_const, Finset.card_range]
    have hn6 : n ^ 6 = ∏ _ ∈ Finset.range 6, n := by rw [Finset.prod_const, Finset.card_range]
    rw [hdesc, h6, hn6, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun i hi ↦ by have := Finset.mem_range.mp hi; omega
  have hreal : (n : ℝ) ^ 6 ≤ 6 ^ 6 * (720 * (n.choose 6 : ℝ)) := by exact_mod_cast hnat
  linarith

private lemma eight_terms_le_eight_div_sq {nR p₀ q₀ u : ℝ} (hn : 1 ≤ nR)
    (hp0 : 0 ≤ p₀) (hp1 : p₀ ≤ 1) (hq0 : 0 < q₀) (hq1 : q₀ ≤ 1) (hu1 : 1 ≤ u)
    (hu2 : u ^ 2 = nR ^ 2 * p₀ ^ 2 * q₀ ^ 3)
    (hu3 : u ^ 3 = nR ^ 3 * p₀ ^ 3 * (q₀ ^ ((3 : ℝ) / 2)) ^ 3) :
    nR ^ 10 * p₀ ^ 11 * q₀ ^ 18 + nR ^ 10 * p₀ ^ 12 * q₀ ^ 17 +
      nR ^ 9 * p₀ ^ 11 * q₀ ^ 16 + nR ^ 9 * p₀ ^ 9 * q₀ ^ 18 +
      nR ^ 8 * p₀ ^ 10 * q₀ ^ 14 + nR ^ 8 * p₀ ^ 9 * q₀ ^ 15 +
      nR ^ 7 * p₀ ^ 8 * q₀ ^ 12 + nR ^ 6 * p₀ ^ 6 * q₀ ^ 9 ≤
      8 * ((nR ^ 12 * p₀ ^ 12 * q₀ ^ 18) / u ^ 2) := by
  set D : ℝ := nR ^ 12 * p₀ ^ 12 * q₀ ^ 18
  have hD_nn : 0 ≤ D := by positivity
  have hu_pos : 0 < u := by linarith
  have hq_nn : 0 ≤ q₀ := hq0.le
  have hle_D : ∀ {x : ℝ} {m : ℕ}, 0 < u ^ m → u ^ 2 ≤ u ^ m → x * u ^ m ≤ D → x ≤ D / u ^ 2 :=
    fun hum_pos hum hxD ↦ ((le_div_iff₀ hum_pos).mpr hxD).trans
      (div_le_div_of_nonneg_left hD_nn (sq_pos_of_pos hu_pos) hum)
  have hr_le : ∀ m : ℝ, 2 ≤ m → m ≤ 9 / 2 → (q₀ ^ ((3 : ℝ) / 2)) ^ 3 ≤ q₀ ^ m := fun m _ hm2 ↦ by
    rw [← Real.rpow_natCast (q₀ ^ ((3 : ℝ) / 2)) 3, ← Real.rpow_mul hq_nn]
    exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by linarith)
  have hu3_q2 : u ^ 3 ≤ nR ^ 3 * p₀ ^ 3 * q₀ ^ 2 :=
    hu3 ▸ mul_le_mul_of_nonneg_left (by simpa using hr_le 2 le_rfl (by norm_num)) (by positivity)
  have hu3_q3 : u ^ 3 ≤ nR ^ 3 * p₀ ^ 3 * q₀ ^ 3 := hu3 ▸
    mul_le_mul_of_nonneg_left (by simpa using hr_le 3 (by norm_num) (by norm_num)) (by positivity)
  have hu3_1 : u ^ 3 ≤ nR ^ 3 * p₀ ^ 3 := hu3 ▸ by
    simpa using mul_le_mul_of_nonneg_left
      (pow_le_one₀ (Real.rpow_nonneg hq_nn _) (Real.rpow_le_one hq_nn hq1 (by norm_num)))
      (by positivity : 0 ≤ nR ^ 3 * p₀ ^ 3)
  have hu4 : u ^ 4 = nR ^ 4 * p₀ ^ 4 * q₀ ^ 6 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2]; ring
  have hu6 : u ^ 6 = nR ^ 6 * p₀ ^ 6 * q₀ ^ 9 := by rw [show u ^ 6 = (u ^ 2) ^ 3 by ring, hu2]; ring
  have hpq_le : ∀ b c : ℕ, 12 ≤ b → 18 ≤ c → nR ^ 12 * p₀ ^ b * q₀ ^ c ≤ D := fun b c hb hc ↦
    mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0 hp1 hb) (by positivity))
      (pow_le_pow_of_le_one hq_nn hq1 hc) (by positivity) (by positivity)
  have hn11_le : nR ^ 11 * p₀ ^ 12 * q₀ ^ 18 ≤ D :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hn (by norm_num)) (by positivity)) (by positivity)
  have ht1 : nR ^ 10 * p₀ ^ 11 * q₀ ^ 18 ≤ D / u ^ 2 := hle_D (sq_pos_of_pos hu_pos) le_rfl
    ((le_of_eq (by rw [hu2]; ring)).trans (hpq_le 13 21 (by norm_num) (by norm_num)))
  have ht2 : nR ^ 10 * p₀ ^ 12 * q₀ ^ 17 ≤ D / u ^ 2 := hle_D (sq_pos_of_pos hu_pos) le_rfl
    ((le_of_eq (by rw [hu2]; ring)).trans (hpq_le 14 20 (by norm_num) (by norm_num)))
  have ht3 : nR ^ 9 * p₀ ^ 11 * q₀ ^ 16 ≤ D / u ^ 2 :=
    hle_D (pow_pos hu_pos 3) (pow_le_pow_right₀ hu1 (by norm_num))
      ((mul_le_mul_of_nonneg_left hu3_q2 (by positivity)).trans
        ((le_of_eq (by ring)).trans (hpq_le 14 18 (by norm_num) le_rfl)))
  have ht4 : nR ^ 9 * p₀ ^ 9 * q₀ ^ 18 ≤ D / u ^ 2 :=
    hle_D (pow_pos hu_pos 3) (pow_le_pow_right₀ hu1 (by norm_num))
      ((mul_le_mul_of_nonneg_left hu3_1 (by positivity)).trans (le_of_eq (by simp only [D]; ring)))
  have ht5 : nR ^ 8 * p₀ ^ 10 * q₀ ^ 14 ≤ D / u ^ 2 :=
    hle_D (pow_pos hu_pos 4) (pow_le_pow_right₀ hu1 (by norm_num))
      ((le_of_eq (by rw [hu4]; ring)).trans (hpq_le 14 20 (by norm_num) (by norm_num)))
  have ht6 : nR ^ 8 * p₀ ^ 9 * q₀ ^ 15 ≤ D / u ^ 2 :=
    hle_D (pow_pos hu_pos 3) (pow_le_pow_right₀ hu1 (by norm_num))
      ((mul_le_mul_of_nonneg_left hu3_q3 (by positivity)).trans
        ((le_of_eq (by ring)).trans hn11_le))
  have ht7 : nR ^ 7 * p₀ ^ 8 * q₀ ^ 12 ≤ D / u ^ 2 :=
    hle_D (pow_pos hu_pos 4) (pow_le_pow_right₀ hu1 (by norm_num))
      ((le_of_eq (by rw [hu4]; ring)).trans hn11_le)
  have ht8 : nR ^ 6 * p₀ ^ 6 * q₀ ^ 9 ≤ D / u ^ 2 :=
    hle_D (pow_pos hu_pos 6) (pow_le_pow_right₀ hu1 (by norm_num))
      (le_of_eq (by rw [hu6]; simp only [D]; ring))
  linarith

/-- Supercritical threshold limit: if $1 / n = o(p (1 - p)^{3/2})$, then the probability that
$G(n, p)$ contains an induced copy of $T = K_3 \sqcup K_3$ converges to $1$. -/
theorem tendsto_prob_inducedSubgraphCount_graphT_one (p : ℕ → unitInterval)
    (hp : (fun n : ℕ ↦ (1 : ℝ) / n) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ) * (1 - (p n : ℝ)) ^ ((3 : ℝ) / 2))) :
    Filter.Tendsto
      (fun n ↦ (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) | 0 < inducedSubgraphCount graphT G})
      Filter.atTop (nhds 1) := by
  let f : ℕ → ℝ := fun n ↦ (p n : ℝ) * (1 - (p n : ℝ)) ^ ((3 : ℝ) / 2)
  let u : ℕ → ℝ := fun n ↦ (n : ℝ) * f n
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := fun n ↦
    mul_nonneg (unitInterval.nonneg (p n)) (Real.rpow_nonneg (unitInterval.one_sub_nonneg (p n)) _)
  have hu_tendsto : Filter.Tendsto u Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro b
    let M : ℝ := max b 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
    filter_upwards [eventually_ge_atTop 1, hp.bound (by positivity : 0 < 1 / M)] with n hn1 hle
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (hf_nonneg n)] at hle
    have hMn : M ≤ (n : ℝ) * f n := by
      calc M = (1 / (n : ℝ)) * (M * (n : ℝ)) := by field_simp [hn_pos.ne']
        _ ≤ ((1 / M) * f n) * (M * (n : ℝ)) := mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (n : ℝ) * f n := by field_simp [hM_pos.ne']
    exact (le_max_left b 1).trans hMn
  let C : ℝ := 8 * (720 * 6 ^ 6) ^ 2 / 400
  have hC_pos : 0 < C := by positivity
  have hlow_ev : ∀ᶠ n in Filter.atTop,
      1 - C / (u n) ^ 2 ≤
        (ProbabilityTheory.erdosRenyiMeasure (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) | 0 < inducedSubgraphCount graphT G} := by
    filter_upwards [hu_tendsto.eventually_ge_atTop 6] with n hu6
    set p₀ : ℝ := (p n : ℝ); set q₀ : ℝ := 1 - (p n : ℝ)
    have hp_le1 : p₀ ≤ 1 := unitInterval.le_one (p n)
    have hq_le1 : q₀ ≤ 1 := unitInterval.one_sub_le_one (p n)
    have hp_nn : 0 ≤ p₀ := unitInterval.nonneg (p n)
    have hq_nn : 0 ≤ q₀ := unitInterval.one_sub_nonneg (p n)
    have hf_le1 : f n ≤ 1 :=
      (mul_le_mul hp_le1 (Real.rpow_le_one hq_nn hq_le1 (by norm_num))
        (Real.rpow_nonneg hq_nn _) zero_le_one).trans_eq (one_mul 1)
    have hn6 : 6 ≤ n := by
      exact_mod_cast (calc (6 : ℝ) ≤ u n := hu6
        _ = (n : ℝ) * f n := rfl
        _ ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hf_le1 (Nat.cast_nonneg n)
        _ = (n : ℝ) := mul_one _)
    have hp_pos : 0 < p₀ := by
      by_contra h
      have huz : u n = 0 := by simp [u, f, p₀, le_antisymm (le_of_not_gt h) hp_nn]
      linarith
    have hp_lt1 : p₀ < 1 := by
      by_contra h
      have hqz : q₀ = 0 := by dsimp [q₀]; linarith [le_antisymm hp_le1 (le_of_not_gt h)]
      have huz : u n = 0 := by
        dsimp only [u, f, q₀] at hqz ⊢
        rw [hqz, Real.zero_rpow (by norm_num), mul_zero, mul_zero]
      linarith
    have hq_pos : 0 < q₀ := sub_pos.mpr hp_lt1
    have hcheb := prob_zero_lt_inducedSubgraphCount_graphT_ge n hn6 (p n) hp_pos hp_lt1
    change 1 - varBound8 n (p n) / _ ≤ _ at hcheb
    have hu2 : (u n) ^ 2 = (n : ℝ) ^ 2 * p₀ ^ 2 * q₀ ^ 3 := by
      dsimp only [u, f]
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (q₀ ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hq_nn,
        show ((3 : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    have hu3 : (u n) ^ 3 = (n : ℝ) ^ 3 * p₀ ^ 3 * (q₀ ^ ((3 : ℝ) / 2)) ^ 3 := by
      dsimp only [u, f]; ring
    have hnum_le : varBound8 n (p n) ≤ 8 * (((n : ℝ) ^ 12 * p₀ ^ 12 * q₀ ^ 18) / (u n) ^ 2) :=
      eight_terms_le_eight_div_sq (by exact_mod_cast (by omega : 1 ≤ n))
        hp_nn hp_le1 hq_pos hq_le1 (by linarith) hu2 hu3
    set D : ℝ := (n : ℝ) ^ 12 * p₀ ^ 12 * q₀ ^ 18
    have hD_pos : 0 < D := by positivity
    have hden_low : (400 / (720 * 6 ^ 6) ^ 2) * D ≤
        400 * (n.choose 6 : ℝ) ^ 2 * p₀ ^ 12 * q₀ ^ 18 := by
      have h1 : (400 / (720 * 6 ^ 6) ^ 2) * (n : ℝ) ^ 12 ≤ 400 * (n.choose 6 : ℝ) ^ 2 := by
        have hsq : (n : ℝ) ^ 12 / (720 * 6 ^ 6) ^ 2 ≤ (n.choose 6 : ℝ) ^ 2 := by
          simpa [div_pow, ← pow_mul] using
            (pow_le_pow_left₀ (by positivity) (choose_six_ge_pow_div hn6) 2)
        linarith
      calc (400 / (720 * 6 ^ 6) ^ 2) * D
          = ((400 / (720 * 6 ^ 6) ^ 2) * (n : ℝ) ^ 12) * p₀ ^ 12 * q₀ ^ 18 := by simp only [D]; ring
        _ ≤ (400 * (n.choose 6 : ℝ) ^ 2) * p₀ ^ 12 * q₀ ^ 18 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h1 (pow_nonneg hp_nn 12)) (pow_nonneg hq_nn 18)
        _ = 400 * (n.choose 6 : ℝ) ^ 2 * p₀ ^ 12 * q₀ ^ 18 := by ring
    have hratio : varBound8 n (p n) /
        (400 * (n.choose 6 : ℝ) ^ 2 * p₀ ^ 12 * q₀ ^ 18) ≤ C / (u n) ^ 2 := by
      refine (div_le_div₀ (by positivity) hnum_le (by positivity) hden_low).trans_eq ?_
      simp only [C]; field_simp [hD_pos.ne']
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hu_tendsto)))
    tendsto_const_nhds hlow_ev (Eventually.of_forall fun _ ↦ measureReal_le_one)

end ChebyshevAndThreshold

end Papers.arxiv_2601_06739

end
