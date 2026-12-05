module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Luca Avena, Diego Garlaschelli, Rajat Subhra Hazra, Frank den Hollander, "Renormalisation of
   Inhomogeneous Random Graphs", arXiv:2607.12459 (v1, 2026-07-14),
   https://arxiv.org/abs/2607.12459. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Papers.arxiv_2607_12459.Model

import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Specific Relative Entropies for Loopy Random Graphs

This module defines the edge and self-loop marginal laws (`edgeGraphLaw`, `loopGraphLaw`), proves
tensorization of `klDiv` on finite Boolean product spaces (`klDiv_pi_bool`), defines the normalized
specific relative entropies `S^{≠}` (`specificEdgeKL`), `S^{=}` (`specificLoopKL`), and
`Δ = S^{≠} + S^{=}` (`totalSpecificKL`), expands them as sums of `binaryKL`, and establishes
renormalisation contraction (`klDiv_greedyRenorm_le`, Section 1.5 Remark 8).

## Main declarations

* `Papers.arxiv_2607_12459.edgeGraphLaw`, `Papers.arxiv_2607_12459.loopGraphLaw`: marginal
  laws on off-diagonal edges and diagonal self-loops, equal to product Bernoulli measures.
* `Papers.arxiv_2607_12459.klDiv_pi_bool`: tensorization of `klDiv` on finite Boolean products.
* `Papers.arxiv_2607_12459.specificEdgeKLENNReal`,
  `Papers.arxiv_2607_12459.specificLoopKLENNReal`,
  `Papers.arxiv_2607_12459.totalSpecificKLENNReal`,
  `Papers.arxiv_2607_12459.specificEdgeKL`, `Papers.arxiv_2607_12459.specificLoopKL`,
  `Papers.arxiv_2607_12459.totalSpecificKL`: separately normalized `ℝ≥0∞`- and `ℝ`-valued
  specific relative entropies and their sum `Δ`.
* `Papers.arxiv_2607_12459.specificEdgeKL_eq_sum`,
  `Papers.arxiv_2607_12459.specificLoopKL_eq_sum`,
  `Papers.arxiv_2607_12459.specificEdgeKL_eq_sum_log`,
  `Papers.arxiv_2607_12459.specificLoopKL_eq_sum_log`: explicit finite-sum `binaryKL` and
  logarithmic expansions.
* `Papers.arxiv_2607_12459.klDiv_greedyRenorm_le`: monotonicity of full relative entropy under
  greedy aggregation (Remark 8).

## Source correspondence

* `RIHRG-final-14072026.tex` Section 2.2 (`ss.relentr`) and Section 1.5 Remark 8.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2607_12459

section SpecificRelativeEntropy

/-- Marginal probability law on off-diagonal edges `{e : Sym2 V // ¬ e.IsDiag} → Bool`. -/
def edgeGraphLaw (V : Type*) [Fintype V] (p : Sym2 V → unitInterval) :
    Measure ({e : Sym2 V // ¬ e.IsDiag} → Bool) :=
  (loopyGraphMeasure V p).map (fun G e ↦ G e.1)

/-- Definitional unfolding of `edgeGraphLaw`. -/
lemma edgeGraphLaw_def (V : Type*) [Fintype V] (p : Sym2 V → unitInterval) :
    edgeGraphLaw V p = (loopyGraphMeasure V p).map (fun G e ↦ G e.1) := (rfl)

/-- `edgeGraphLaw V p` is a probability measure. -/
instance instIsProbabilityMeasureEdgeGraphLaw (V : Type*) [Fintype V]
    (p : Sym2 V → unitInterval) : IsProbabilityMeasure (edgeGraphLaw V p) := by
  rw [edgeGraphLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr
    inferInstance

/-- Marginal probability law on diagonal self-loops `V → Bool`. -/
def loopGraphLaw (V : Type*) [Fintype V] (p : Sym2 V → unitInterval) : Measure (V → Bool) :=
  (loopyGraphMeasure V p).map (fun G v ↦ G s(v, v))

/-- Definitional unfolding of `loopGraphLaw`. -/
lemma loopGraphLaw_def (V : Type*) [Fintype V] (p : Sym2 V → unitInterval) :
    loopGraphLaw V p = (loopyGraphMeasure V p).map (fun G v ↦ G s(v, v)) := (rfl)

/-- `loopGraphLaw V p` is a probability measure. -/
instance instIsProbabilityMeasureLoopGraphLaw (V : Type*) [Fintype V]
    (p : Sym2 V → unitInterval) : IsProbabilityMeasure (loopGraphLaw V p) := by
  rw [loopGraphLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr
    inferInstance

/-- `edgeGraphLaw V p` equals the product Bernoulli measure over off-diagonal pairs. -/
theorem edgeGraphLaw_eq_pi (V : Type*) [Fintype V] [DecidableEq V] (p : Sym2 V → unitInterval) :
    edgeGraphLaw V p = Measure.pi fun e : {e : Sym2 V // ¬ e.IsDiag} ↦
      bernoulliMeasure true false (p e.1) := by
  have hm : Measurable (fun G : Sym2 V → Bool ↦ fun e : {e : Sym2 V // ¬ e.IsDiag} ↦ G e.1) :=
    measurable_pi_iff.mpr fun e ↦ measurable_pi_apply e.1
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [edgeGraphLaw_def, Measure.map_apply hm (MeasurableSet.univ_pi hs), loopyGraphMeasure_def]
  let t : Sym2 V → Set Bool := fun e ↦ if h : e.IsDiag then Set.univ else s ⟨e, h⟩
  have hpre : (fun (G : Sym2 V → Bool) (e : {e : Sym2 V // ¬ e.IsDiag}) ↦ G e.1) ⁻¹'
      (Set.univ.pi s) = Set.univ.pi t := by
    ext G
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, t]
    constructor
    · intro h e
      by_cases he : e.IsDiag
      · simp [he]
      · simp [he, h ⟨e, he⟩]
    · intro h ⟨e, he⟩
      simpa [he] using h e
  rw [hpre, Measure.pi_pi, ← Fintype.prod_subtype_mul_prod_subtype (fun e : Sym2 V ↦ e.IsDiag)
    (fun e ↦ bernoulliMeasure true false (p e) (t e))]
  have hcompl : (∏ e : {e : Sym2 V // e.IsDiag}, bernoulliMeasure true false (p e.1) (t e.1)) =
      1 :=
    Finset.prod_eq_one fun e _ ↦ by simp [t, e.2]
  rw [hcompl, one_mul]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  simp [t, e.2]

/-- `loopGraphLaw V p` equals the product Bernoulli measure over diagonal self-loops `s(v, v)`. -/
theorem loopGraphLaw_eq_pi (V : Type*) [Fintype V] (p : Sym2 V → unitInterval) :
    loopGraphLaw V p = Measure.pi fun v : V ↦ bernoulliMeasure true false (p s(v, v)) := by
  classical
  have hm : Measurable (fun G : Sym2 V → Bool ↦ fun v : V ↦ G s(v, v)) :=
    measurable_pi_iff.mpr fun v ↦ measurable_pi_apply s(v, v)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [loopGraphLaw_def, Measure.map_apply hm (MeasurableSet.univ_pi hs), loopyGraphMeasure_def]
  let t : Sym2 V → Set Bool := fun e ↦ if h : e.IsDiag then s (e.diagElem h) else Set.univ
  have hpre : (fun (G : Sym2 V → Bool) (v : V) ↦ G s(v, v)) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi t := by
    ext G
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, t]
    constructor
    · intro h e
      by_cases he : e.IsDiag
      · simp only [he, ↓reduceDIte]
        have heq : s(e.diagElem he, e.diagElem he) = e := Sym2.diag_diagElem he
        have hv := h (e.diagElem he)
        rwa [heq] at hv
      · simp [he]
    · intro h v
      have hd : (s(v, v) : Sym2 V).IsDiag := Sym2.diag_isDiag v
      simpa [hd, Sym2.diagElem_mk] using h s(v, v)
  rw [hpre, Measure.pi_pi, ← Fintype.prod_subtype_mul_prod_subtype (fun e : Sym2 V ↦ e.IsDiag)
    (fun e ↦ bernoulliMeasure true false (p e) (t e))]
  have hcompl : (∏ e : {e : Sym2 V // ¬ e.IsDiag}, bernoulliMeasure true false (p e.1)
      (t e.1)) = 1 :=
    Finset.prod_eq_one fun e _ ↦ by
      have he : ¬ e.1.IsDiag := e.2
      simp [t, he]
  rw [hcompl, mul_one]
  let eDiag : V ≃ {e : Sym2 V // e.IsDiag} :=
    ⟨fun v ↦ ⟨s(v, v), Sym2.diag_isDiag v⟩, fun e ↦ e.1.diagElem e.2,
      fun v ↦ Sym2.diagElem_mk (Sym2.diag_isDiag v),
      fun ⟨e, he⟩ ↦ Subtype.ext (Sym2.diag_diagElem he)⟩
  refine (Fintype.prod_equiv eDiag
    (fun v ↦ bernoulliMeasure true false (p s(v, v)) (s v))
    (fun e ↦ bernoulliMeasure true false (p e.1) (t e.1))
    fun v ↦ ?_).symm
  have hd : (s(v, v) : Sym2 V).IsDiag := Sym2.diag_isDiag v
  simp [eDiag, t, hd, Sym2.diagElem_mk]

private lemma klDiv_pi_fin_bool : ∀ (n : ℕ) (μ ν : Fin n → Measure Bool)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)],
    klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i : Fin n, klDiv (μ i) (ν i)
  | 0, μ, ν, _, _ => by
      have heq : Measure.pi μ = Measure.pi ν := by
        ext s _
        rcases Set.eq_empty_or_nonempty s with rfl | ⟨f, hf⟩
        · simp
        · have hsu : s = Set.univ := Set.eq_univ_iff_forall.mpr fun g ↦ by
            rw [Subsingleton.elim g f]; exact hf
          simp [hsu, measure_univ]
      rw [heq, klDiv_self]
      simp
  | n + 1, μ, ν, hμ, hν => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Bool) 0
      have hmp₁ := measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) ↦ μ i) 0
      have hmp₂ := measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) ↦ ν i) 0
      have heq_kl : klDiv (Measure.pi μ) (Measure.pi ν) =
          klDiv ((μ 0).prod (Measure.pi fun i : Fin n ↦ μ (Fin.succAbove 0 i)))
            ((ν 0).prod (Measure.pi fun i : Fin n ↦ ν (Fin.succAbove 0 i))) := by
        refine le_antisymm ?_ ?_
        · rw [← hmp₁.map_eq, ← hmp₂.map_eq]
          have he2 := klDiv_map_le ((Measure.pi μ).map e) ((Measure.pi ν).map e) e.symm.measurable
          rwa [MeasurableEquiv.map_symm_map e, MeasurableEquiv.map_symm_map e] at he2
        · rw [← hmp₁.map_eq, ← hmp₂.map_eq]
          exact klDiv_map_le (Measure.pi μ) (Measure.pi ν) e.measurable
      rw [heq_kl, TauCeti.klDiv_prod_prod_eq_add (by simp [measure_univ])]
      simp only [measure_univ, one_mul, Fin.succAbove_zero]
      rw [klDiv_pi_fin_bool n (fun i ↦ μ i.succ) (fun i ↦ ν i.succ), Fin.sum_univ_succ]

/-- **Tensorization of `klDiv` on finite Boolean product spaces**:
`klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i, klDiv (μ i) (ν i)`. -/
theorem klDiv_pi_bool {ι : Type*} [Fintype ι] (μ ν : ι → Measure Bool)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    klDiv (Measure.pi μ) (Measure.pi ν) = ∑ i : ι, klDiv (μ i) (ν i) := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let Φ : (Fin (Fintype.card ι) → Bool) ≃ᵐ (ι → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ : ι ↦ Bool) e.symm
  have hmp₁ := measurePreserving_piCongrLeft (fun i : ι ↦ μ i) e.symm
  have hmp₂ := measurePreserving_piCongrLeft (fun i : ι ↦ ν i) e.symm
  have hkl : klDiv (Measure.pi μ) (Measure.pi ν) =
      klDiv (Measure.pi fun i ↦ μ (e.symm i)) (Measure.pi fun i ↦ ν (e.symm i)) := by
    refine le_antisymm ?_ ?_
    · rw [← hmp₁.map_eq, ← hmp₂.map_eq]
      exact klDiv_map_le (Measure.pi fun i ↦ μ (e.symm i))
        (Measure.pi fun i ↦ ν (e.symm i)) Φ.measurable
    · rw [← hmp₁.map_eq, ← hmp₂.map_eq]
      have h1 := klDiv_map_le ((Measure.pi fun i ↦ μ (e.symm i)).map Φ)
        ((Measure.pi fun i ↦ ν (e.symm i)).map Φ) Φ.symm.measurable
      rwa [MeasurableEquiv.map_symm_map Φ, MeasurableEquiv.map_symm_map Φ] at h1
  rw [hkl, klDiv_pi_fin_bool (Fintype.card ι) (fun i ↦ μ (e.symm i)) (fun i ↦ ν (e.symm i))]
  exact Equiv.sum_comp e.symm (fun i ↦ klDiv (μ i) (ν i))

/-- Extended-nonnegative-real edge specific relative entropy
`S^{≠}(P_p ∣ P_q) = C(|V|, 2)⁻¹ * D_KL(P_p^{≠} ‖ P_q^{≠})` in `ℝ≥0∞` (equal to `0` when
`|V| ≤ 1`, and preserving `⊤` when `D_KL = ⊤` for `|V| ≥ 2`). -/
def specificEdgeKLENNReal (V : Type*) [Fintype V] (p q : Sym2 V → unitInterval) : ℝ≥0∞ :=
  ENNReal.ofReal (((Fintype.card V).choose 2 : ℝ)⁻¹) * klDiv (edgeGraphLaw V p) (edgeGraphLaw V q)

/-- Definitional unfolding of `specificEdgeKLENNReal`. -/
lemma specificEdgeKLENNReal_def (V : Type*) [Fintype V] (p q : Sym2 V → unitInterval) :
    specificEdgeKLENNReal V p q =
      ENNReal.ofReal (((Fintype.card V).choose 2 : ℝ)⁻¹) *
        klDiv (edgeGraphLaw V p) (edgeGraphLaw V q) := (rfl)

/-- Extended-nonnegative-real self-loop specific relative entropy
`S^{=}(P_p ∣ P_q) = |V|⁻¹ * D_KL(P_p^{=} ‖ P_q^{=})` in `ℝ≥0∞`. -/
def specificLoopKLENNReal (V : Type*) [Fintype V] (p q : Sym2 V → unitInterval) : ℝ≥0∞ :=
  ENNReal.ofReal ((Fintype.card V : ℝ)⁻¹) * klDiv (loopGraphLaw V p) (loopGraphLaw V q)

/-- Definitional unfolding of `specificLoopKLENNReal`. -/
lemma specificLoopKLENNReal_def (V : Type*) [Fintype V] (p q : Sym2 V → unitInterval) :
    specificLoopKLENNReal V p q =
      ENNReal.ofReal ((Fintype.card V : ℝ)⁻¹) * klDiv (loopGraphLaw V p) (loopGraphLaw V q) :=
  (rfl)

/-- Extended-nonnegative-real total specific relative entropy divergence
`Δ(P_p, P_q) = S^{≠}(P_p ∣ P_q) + S^{=}(P_p ∣ P_q)` in `ℝ≥0∞`. -/
def totalSpecificKLENNReal (V : Type*) [Fintype V] (p q : Sym2 V → unitInterval) : ℝ≥0∞ :=
  specificEdgeKLENNReal V p q + specificLoopKLENNReal V p q

/-- Definitional unfolding of `totalSpecificKLENNReal`. -/
lemma totalSpecificKLENNReal_def (V : Type*) [Fintype V] (p q : Sym2 V → unitInterval) :
    totalSpecificKLENNReal V p q =
      specificEdgeKLENNReal V p q + specificLoopKLENNReal V p q := (rfl)

/-- Edge specific relative entropy `S^{≠}(P_p ∣ P_q) = C(|V|, 2)⁻¹ * D_KL(P_p^{≠} ‖ P_q^{≠})`
as a real number (defined to be `0` when `|V| ≤ 1`). -/
def specificEdgeKL (V : Type*) [Fintype V] (p q : Sym2 V → unitInterval) : ℝ :=
  ((Fintype.card V).choose 2 : ℝ)⁻¹ * (klDiv (edgeGraphLaw V p) (edgeGraphLaw V q)).toReal

/-- Definitional unfolding of `specificEdgeKL`. -/
lemma specificEdgeKL_def (V : Type*) [Fintype V] (p q : Sym2 V → unitInterval) :
    specificEdgeKL V p q =
      ((Fintype.card V).choose 2 : ℝ)⁻¹ * (klDiv (edgeGraphLaw V p) (edgeGraphLaw V q)).toReal :=
  (rfl)

/-- Self-loop specific relative entropy `S^{=}(P_p ∣ P_q) = |V|⁻¹ * D_KL(P_p^{=} ‖ P_q^{=})`
as a real number. -/
def specificLoopKL (V : Type*) [Fintype V] (p q : Sym2 V → unitInterval) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * (klDiv (loopGraphLaw V p) (loopGraphLaw V q)).toReal

/-- Definitional unfolding of `specificLoopKL`. -/
lemma specificLoopKL_def (V : Type*) [Fintype V] (p q : Sym2 V → unitInterval) :
    specificLoopKL V p q =
      (Fintype.card V : ℝ)⁻¹ * (klDiv (loopGraphLaw V p) (loopGraphLaw V q)).toReal := (rfl)

/-- Total specific relative entropy divergence `Δ(P_p, P_q) = S^{≠}(P_p ∣ P_q) + S^{=}(P_p ∣ P_q)`.
-/
def totalSpecificKL (V : Type*) [Fintype V] (p q : Sym2 V → unitInterval) : ℝ :=
  specificEdgeKL V p q + specificLoopKL V p q

/-- Definitional unfolding of `totalSpecificKL`. -/
lemma totalSpecificKL_def (V : Type*) [Fintype V] (p q : Sym2 V → unitInterval) :
    totalSpecificKL V p q = specificEdgeKL V p q + specificLoopKL V p q := (rfl)

/-- `(specificEdgeKLENNReal V p q).toReal` agrees with `specificEdgeKL V p q`. -/
@[simp]
lemma toReal_specificEdgeKLENNReal (V : Type*) [Fintype V] (p q : Sym2 V → unitInterval) :
    (specificEdgeKLENNReal V p q).toReal = specificEdgeKL V p q := by
  rw [specificEdgeKLENNReal_def, specificEdgeKL_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _))]

/-- `(specificLoopKLENNReal V p q).toReal` agrees with `specificLoopKL V p q`. -/
@[simp]
lemma toReal_specificLoopKLENNReal (V : Type*) [Fintype V] (p q : Sym2 V → unitInterval) :
    (specificLoopKLENNReal V p q).toReal = specificLoopKL V p q := by
  rw [specificLoopKLENNReal_def, specificLoopKL_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Nat.cast_nonneg _))]

/-- Nonnegativity of `specificEdgeKL`. -/
@[simp]
lemma specificEdgeKL_nonneg (V : Type*) [Fintype V] (p q : Sym2 V → unitInterval) :
    0 ≤ specificEdgeKL V p q := by
  rw [specificEdgeKL_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ENNReal.toReal_nonneg

/-- Nonnegativity of `specificLoopKL`. -/
@[simp]
lemma specificLoopKL_nonneg (V : Type*) [Fintype V] (p q : Sym2 V → unitInterval) :
    0 ≤ specificLoopKL V p q := by
  rw [specificLoopKL_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ENNReal.toReal_nonneg

/-- Nonnegativity of `totalSpecificKL`. -/
@[simp]
lemma totalSpecificKL_nonneg (V : Type*) [Fintype V] (p q : Sym2 V → unitInterval) :
    0 ≤ totalSpecificKL V p q :=
  add_nonneg (specificEdgeKL_nonneg V p q) (specificLoopKL_nonneg V p q)

/-- Exact `ENNReal` binary-KL tensorization for off-diagonal edges:
`klDiv (edgeGraphLaw V p) (edgeGraphLaw V q) = ∑ e ∈ nonDiagPairs V, binaryKL (p e) (q e)`. -/
theorem klDiv_edgeGraphLaw_eq_sum (V : Type*) [Fintype V] [DecidableEq V]
    (p q : Sym2 V → unitInterval) :
    klDiv (edgeGraphLaw V p) (edgeGraphLaw V q) =
      ∑ e ∈ nonDiagPairs V, binaryKL (p e) (q e) := by
  rw [edgeGraphLaw_eq_pi, edgeGraphLaw_eq_pi, klDiv_pi_bool]
  simp only [← binaryKL_def]
  rw [nonDiagPairs_def]
  exact Finset.sum_bij (fun e _ ↦ e.1)
    (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun e he ↦ ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Exact `ENNReal` binary-KL tensorization for diagonal self-loops:
`klDiv (loopGraphLaw V p) (loopGraphLaw V q) = ∑ v : V, binaryKL (p s(v, v)) (q s(v, v))`. -/
theorem klDiv_loopGraphLaw_eq_sum (V : Type*) [Fintype V] (p q : Sym2 V → unitInterval) :
    klDiv (loopGraphLaw V p) (loopGraphLaw V q) =
      ∑ v : V, binaryKL (p s(v, v)) (q s(v, v)) := by
  rw [loopGraphLaw_eq_pi, loopGraphLaw_eq_pi, klDiv_pi_bool]
  simp only [← binaryKL_def]

/-- Finiteness of `specificEdgeKLENNReal V p q` when `0 < q e < 1` off-diagonal. -/
lemma specificEdgeKLENNReal_ne_top (V : Type*) [Fintype V] (p q : Sym2 V → unitInterval)
    (hq : ∀ e, ¬ e.IsDiag → (q e : ℝ) ∈ Set.Ioo 0 1) :
    specificEdgeKLENNReal V p q ≠ ⊤ := by
  classical
  rw [specificEdgeKLENNReal_def, klDiv_edgeGraphLaw_eq_sum]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr fun e he ↦
    binaryKL_ne_top_of_pos_of_lt_one (p e) (hq e (mem_nonDiagPairs_iff.mp he)).1
      (hq e (mem_nonDiagPairs_iff.mp he)).2)

/-- Finiteness of `specificLoopKLENNReal V p q` when `0 < q s(v, v) < 1` on the diagonal. -/
lemma specificLoopKLENNReal_ne_top (V : Type*) [Fintype V] (p q : Sym2 V → unitInterval)
    (hq : ∀ v : V, (q s(v, v) : ℝ) ∈ Set.Ioo 0 1) :
    specificLoopKLENNReal V p q ≠ ⊤ := by
  rw [specificLoopKLENNReal_def, klDiv_loopGraphLaw_eq_sum]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr fun v _ ↦
    binaryKL_ne_top_of_pos_of_lt_one (p s(v, v)) (hq v).1 (hq v).2)

/-- Exact `ofReal` representation of `specificEdgeKLENNReal` when `0 < q e < 1` off-diagonal. -/
lemma specificEdgeKLENNReal_eq_ofReal (V : Type*) [Fintype V] (p q : Sym2 V → unitInterval)
    (hq : ∀ e, ¬ e.IsDiag → (q e : ℝ) ∈ Set.Ioo 0 1) :
    specificEdgeKLENNReal V p q = ENNReal.ofReal (specificEdgeKL V p q) := by
  rw [← toReal_specificEdgeKLENNReal, ENNReal.ofReal_toReal (specificEdgeKLENNReal_ne_top V p q hq)]

/-- Exact `ofReal` representation of `specificLoopKLENNReal` when `0 < q s(v, v) < 1`. -/
lemma specificLoopKLENNReal_eq_ofReal (V : Type*) [Fintype V] (p q : Sym2 V → unitInterval)
    (hq : ∀ v : V, (q s(v, v) : ℝ) ∈ Set.Ioo 0 1) :
    specificLoopKLENNReal V p q = ENNReal.ofReal (specificLoopKL V p q) := by
  rw [← toReal_specificLoopKLENNReal, ENNReal.ofReal_toReal (specificLoopKLENNReal_ne_top V p q hq)]

/-- Exact `ofReal` representation of `totalSpecificKLENNReal` when all reference probabilities lie
in `(0, 1)`. -/
lemma totalSpecificKLENNReal_eq_ofReal (V : Type*) [Fintype V] (p q : Sym2 V → unitInterval)
    (hq_ne : ∀ e, ¬ e.IsDiag → (q e : ℝ) ∈ Set.Ioo 0 1)
    (hq_eq : ∀ v : V, (q s(v, v) : ℝ) ∈ Set.Ioo 0 1) :
    totalSpecificKLENNReal V p q = ENNReal.ofReal (totalSpecificKL V p q) := by
  rw [totalSpecificKLENNReal_def, totalSpecificKL_def,
    specificEdgeKLENNReal_eq_ofReal V p q hq_ne, specificLoopKLENNReal_eq_ofReal V p q hq_eq,
    ENNReal.ofReal_add (specificEdgeKL_nonneg V p q) (specificLoopKL_nonneg V p q)]

/-- Exact real-valued binary-KL average formula for `specificEdgeKL` when every off-diagonal
reference probability `q e` lies strictly in `(0, 1)`. -/
theorem specificEdgeKL_eq_sum (V : Type*) [Fintype V] [DecidableEq V]
    (p q : Sym2 V → unitInterval) (hq : ∀ e, ¬ e.IsDiag → (q e : ℝ) ∈ Set.Ioo 0 1) :
    specificEdgeKL V p q =
      ((Fintype.card V).choose 2 : ℝ)⁻¹ *
        ∑ e ∈ nonDiagPairs V, (binaryKL (p e) (q e)).toReal := by
  rw [specificEdgeKL_def, klDiv_edgeGraphLaw_eq_sum,
    ENNReal.toReal_sum fun e he ↦ binaryKL_ne_top_of_pos_of_lt_one (p e)
      (hq e (mem_nonDiagPairs_iff.mp he)).1 (hq e (mem_nonDiagPairs_iff.mp he)).2]

/-- Exact real-valued binary-KL average formula for `specificLoopKL` when every diagonal
reference probability `q s(v, v)` lies strictly in `(0, 1)`. -/
theorem specificLoopKL_eq_sum (V : Type*) [Fintype V]
    (p q : Sym2 V → unitInterval) (hq : ∀ v : V, (q s(v, v) : ℝ) ∈ Set.Ioo 0 1) :
    specificLoopKL V p q =
      (Fintype.card V : ℝ)⁻¹ *
        ∑ v : V, (binaryKL (p s(v, v)) (q s(v, v))).toReal := by
  rw [specificLoopKL_def, klDiv_loopGraphLaw_eq_sum,
    ENNReal.toReal_sum fun v _ ↦ binaryKL_ne_top_of_pos_of_lt_one (p s(v, v)) (hq v).1 (hq v).2]

/-- Explicit log-ratio formula for `specificEdgeKL V p q` when `0 < q e < 1` off-diagonal. -/
theorem specificEdgeKL_eq_sum_log (V : Type*) [Fintype V] [DecidableEq V]
    (p q : Sym2 V → unitInterval) (hq : ∀ e, ¬ e.IsDiag → (q e : ℝ) ∈ Set.Ioo 0 1) :
    specificEdgeKL V p q =
      ((Fintype.card V).choose 2 : ℝ)⁻¹ *
        ∑ e ∈ nonDiagPairs V,
          ((p e : ℝ) * Real.log ((p e : ℝ) / q e) +
            (1 - (p e : ℝ)) * Real.log ((1 - (p e : ℝ)) / (1 - q e))) := by
  rw [specificEdgeKL_eq_sum V p q hq]
  congr 1
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hqe := hq e (mem_nonDiagPairs_iff.mp he)
  have hnn : 0 ≤ (p e : ℝ) * Real.log ((p e : ℝ) / q e) +
      (1 - (p e : ℝ)) * Real.log ((1 - (p e : ℝ)) / (1 - q e)) := by
    by_contra hneg
    push Not at hneg
    have h0 : binaryKL (p e) (q e) = 0 := by
      rw [binaryKL_of_pos_of_lt_one (p e) hqe.1 hqe.2, ENNReal.ofReal_eq_zero.mpr hneg.le]
    have hpq : p e = q e := binaryKL_eq_zero_iff.mp h0
    rw [hpq] at hneg
    simp at hneg
  rw [binaryKL_of_pos_of_lt_one (p e) hqe.1 hqe.2, ENNReal.toReal_ofReal hnn]

/-- Explicit log-ratio formula for `specificLoopKL V p q` when `0 < q s(v, v) < 1`. -/
theorem specificLoopKL_eq_sum_log (V : Type*) [Fintype V]
    (p q : Sym2 V → unitInterval) (hq : ∀ v : V, (q s(v, v) : ℝ) ∈ Set.Ioo 0 1) :
    specificLoopKL V p q =
      (Fintype.card V : ℝ)⁻¹ *
        ∑ v : V,
          ((p s(v, v) : ℝ) * Real.log ((p s(v, v) : ℝ) / q s(v, v)) +
            (1 - (p s(v, v) : ℝ)) * Real.log ((1 - (p s(v, v) : ℝ)) / (1 - q s(v, v)))) := by
  rw [specificLoopKL_eq_sum V p q hq]
  congr 1
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hqv := hq v
  have hnn : 0 ≤ (p s(v, v) : ℝ) * Real.log ((p s(v, v) : ℝ) / q s(v, v)) +
      (1 - (p s(v, v) : ℝ)) * Real.log ((1 - (p s(v, v) : ℝ)) / (1 - q s(v, v))) := by
    by_contra hneg
    push Not at hneg
    have h0 : binaryKL (p s(v, v)) (q s(v, v)) = 0 := by
      rw [binaryKL_of_pos_of_lt_one (p s(v, v)) hqv.1 hqv.2, ENNReal.ofReal_eq_zero.mpr hneg.le]
    have hpq : p s(v, v) = q s(v, v) := binaryKL_eq_zero_iff.mp h0
    rw [hpq] at hneg
    simp at hneg
  rw [binaryKL_of_pos_of_lt_one (p s(v, v)) hqv.1 hqv.2, ENNReal.toReal_ofReal hnn]

/-- Contraction property of full graph relative entropy under greedy aggregation (Section 1.5,
Remark 8): `D_KL(T P_p ‖ T P_q) ≤ D_KL(P_p ‖ P_q)`. -/
theorem klDiv_greedyRenorm_le {V W : Type*} [Fintype V]
    (π : V → W) (p q : Sym2 V → unitInterval) :
    klDiv ((loopyGraphMeasure V p).map (greedyRenorm π))
        ((loopyGraphMeasure V q).map (greedyRenorm π)) ≤
      klDiv (loopyGraphMeasure V p) (loopyGraphMeasure V q) :=
  klDiv_map_le (loopyGraphMeasure V p) (loopyGraphMeasure V q) (measurable_of_finite _)

end SpecificRelativeEntropy

end Papers.arxiv_2607_12459
