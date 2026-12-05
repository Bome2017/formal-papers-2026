module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Millen Kanabar, Michael Gastpar, "Minimax
   bounds for watermarked and masked recursive discrete distribution estimation",
   arXiv:2608.31091 (v1), https://arxiv.org/abs/2608.31091v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.MinimaxRisk
public import Papers.arxiv_2608_31091.Setup

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Minimax Lower Bounds for Watermarked Recursive Estimation (Lemma 4 and Theorem 1)

Formalizes the Paninski hypercube family, Lemma 4 (`\label{lem:lower-bound-partial}`,
Eqs. (14)–(15)), the single-stage posterior KL bound (Eqs. (17) and (19)) and recursive KL
chain-rule bound (Eq. (16), `\eqref{eq:watermark-kl-ub}`), and Theorem 1
(`\label{thm:watermark-lb}`, Eq. (6)) of `arXiv:2608.31091v1` (*Minimax bounds for watermarked and
masked recursive discrete distribution estimation* by Millen Kanabar and Michael Gastpar).

## Main declarations

* `Papers.arxiv_2608_31091.paninskiDist`: the Paninski hypercube family $p_u \in \Delta_k$
  for $k \ge 2$ and $0 \le \delta \le 1$, indexed by $u \in \{0, 1\}^{\lfloor k/2 \rfloor}$.
* `Papers.arxiv_2608_31091.l2Sq_paninski_lower_bound`,
  `Papers.arxiv_2608_31091.sum_paninskiCoordLoss_le_l2Loss`,
  `Papers.arxiv_2608_31091.two_mul_sq_div_le_max_paninskiCoordLoss`,
  `Papers.arxiv_2608_31091.chiSqSimplex_paninski_eq`: Assouad coordinate decomposition,
  $2\delta^2/k^2$ coordinate loss separation, and exact pairwise $\chi^2$-divergence on the
  Paninski family.
* `Papers.arxiv_2608_31091.paninski_assouad_lower_bound`,
  `Papers.arxiv_2608_31091.lemma_lower_bound_partial`,
  `Papers.arxiv_2608_31091.unassistedMinimaxRisk_lower_bound_partial`: Paninski–Assouad
  minimax lower bound (Lemma 4) via Le Cam two-point testing and Cauchy–Schwarz.
* `Papers.arxiv_2608_31091.klDiv_watermarkPosteriorX_le`,
  `Papers.arxiv_2608_31091.klDiv_watermarkSingleSample_paninski_le`,
  `Papers.arxiv_2608_31091.klDiv_watermarkBatchMeasure_paninski_le`,
  `Papers.arxiv_2608_31091.klDiv_watermarkKernel_paninski_le`: conditional posterior KL bound
  and multi-stage KL chain-rule upper bound along the recursive watermarked sampling kernel.
* `Papers.arxiv_2608_31091.watermark_minimaxRisk_lower_bound`: Theorem 1 minimax $\ell_2^2$
  lower bound $r_{t, k}^{(\mathrm{w})} \ge \frac{1}{512 \cdot S}$ whenever $S \ge k/4$.

## Source correspondence

* `watermarking_arxiv.tex` (`arXiv:2608.31091v1`):
  Theorem 1 (`\label{thm:watermark-lb}`, Eq. (6), lines 208–213), Lemma 4
  (`\label{lem:lower-bound-partial}`, Eqs. (14)–(15), lines 336–347), and Appendix A.1
  (Eqs. (16)–(23), lines 351–388).

## Formalization Notes

None for Lemma 4 and Theorem 1.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators unitInterval

namespace Papers.arxiv_2608_31091

/-! ### Helper lemmas for finite spaces and KL tensorization -/

section Helpers

private instance instCountablyGeneratedOfFinite {β : Type*} [Finite β] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] : MeasurableSpace.CountablyGenerated β := by
  have : Countable β := Finite.to_countable
  infer_instance

private lemma ofReal_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ENNReal.ofReal (f i) := by
  calc ENNReal.ofReal (∑ i ∈ s, f i)
      ≤ ENNReal.ofReal (∑ i ∈ s, max (f i) 0) :=
        ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ ↦ le_max_left _ _)
    _ = ∑ i ∈ s, ENNReal.ofReal (max (f i) 0) :=
        ENNReal.ofReal_sum_of_nonneg fun i _ ↦ le_max_right _ _
    _ = ∑ i ∈ s, ENNReal.ofReal (f i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self,
    Measure.map_id, Measure.map_id] at h

private lemma klDiv_map_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure (α × β)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map Prod.swap) (ν.map Prod.swap) = klDiv μ ν :=
  klDiv_map_measurableEquiv MeasurableEquiv.prodComm μ ν

private lemma klDiv_pi_const_le {α : Type*} [MeasurableSpace α] (n : ℕ)
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν) ≤
      (n : ℝ≥0∞) * klDiv μ ν := by
  induction n with
  | zero =>
      have huniq : (Measure.pi fun _ : Fin 0 ↦ μ) = Measure.pi fun _ : Fin 0 ↦ ν := by
        ext s _
        by_cases hne : s.Nonempty
        · obtain ⟨x, hx⟩ := hne
          have hsu : s = Set.univ := by
            ext y; simp only [Set.mem_univ, iff_true]; rwa [Subsingleton.elim y x]
          rw [hsu, measure_univ, measure_univ]
        · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty, measure_empty]
      rw [huniq, klDiv_self]
      simp
  | succ n ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
      have hμ := (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ μ) 0).map_eq
      have hν := (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ ν) 0).map_eq
      rw [← klDiv_map_measurableEquiv e, hμ, hν]
      change klDiv (μ.prod (Measure.pi fun _ : Fin n ↦ μ))
        (ν.prod (Measure.pi fun _ : Fin n ↦ ν)) ≤ ((n + 1 : ℕ) : ℝ≥0∞) * klDiv μ ν
      rw [TauCeti.klDiv_prod_prod]
      calc klDiv μ ν + klDiv (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ ν)
          ≤ klDiv μ ν + (n : ℝ≥0∞) * klDiv μ ν := add_le_add_right ih _
        _ = ((n + 1 : ℕ) : ℝ≥0∞) * klDiv μ ν := by
            rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

end Helpers

/-! ### Paninski hypercube family and coordinate decomposition -/

section PaninskiFamily

/-- Lower half index $j \in \mathrm{Fin}\,k$ associated to hypercube coordinate
$j \in \mathrm{Fin}\,(k / 2)$. -/
@[expose] def paninskiLeft {k : ℕ} (j : Fin (k / 2)) : Fin k := ⟨j.1, by omega⟩

/-- Upper half index $k/2 + j \in \mathrm{Fin}\,k$ associated to hypercube coordinate
$j \in \mathrm{Fin}\,(k / 2)$. -/
@[expose] def paninskiRight {k : ℕ} (j : Fin (k / 2)) : Fin k := ⟨k / 2 + j.1, by omega⟩

@[simp, grind =]
lemma paninskiLeft_val {k : ℕ} (j : Fin (k / 2)) : (paninskiLeft j).1 = j.1 := by rfl

@[simp, grind =]
lemma paninskiRight_val {k : ℕ} (j : Fin (k / 2)) : (paninskiRight j).1 = k / 2 + j.1 := by rfl

lemma paninskiLeft_ne_paninskiRight {k : ℕ} (j₁ j₂ : Fin (k / 2)) :
    paninskiLeft j₁ ≠ paninskiRight j₂ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [paninskiLeft_val, paninskiRight_val] at hv
  omega

lemma paninskiLeft_injective {k : ℕ} : Function.Injective (paninskiLeft (k := k)) := by
  intro j₁ j₂ h
  have hv := congrArg Fin.val h
  simp only [paninskiLeft_val] at hv
  exact Fin.ext hv

lemma paninskiRight_injective {k : ℕ} : Function.Injective (paninskiRight (k := k)) := by
  intro j₁ j₂ h
  have hv := congrArg Fin.val h
  simp only [paninskiRight_val] at hv
  exact Fin.ext (by omega)

private lemma sum_fin_eq_sum_paninskiLeft_add_sum_paninskiRight_add_tail {k : ℕ}
    (g : Fin k → ℝ) :
    ∑ x : Fin k, g x =
      (∑ j : Fin (k / 2), g (paninskiLeft j)) +
        (∑ j : Fin (k / 2), g (paninskiRight j)) +
        ∑ x ∈ Finset.univ.filter (fun x : Fin k ↦ 2 * (k / 2) ≤ x.1), g x := by
  let S₁ : Finset (Fin k) := Finset.univ.filter (fun x : Fin k ↦ x.1 < k / 2)
  let S₂ : Finset (Fin k) := Finset.univ.filter (fun x : Fin k ↦ k / 2 ≤ x.1 ∧ x.1 < 2 * (k / 2))
  let S₃ : Finset (Fin k) := Finset.univ.filter (fun x : Fin k ↦ 2 * (k / 2) ≤ x.1)
  have h12 : ∑ x : Fin k, g x = (∑ x ∈ S₁, g x) + ∑ x ∈ S₂ ∪ S₃, g x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin k ↦ x.1 < k / 2) g]
    congr 1
    have hcomp : Finset.univ.filter (fun x : Fin k ↦ ¬ x.1 < k / 2) = S₂ ∪ S₃ := by
      ext x
      simp only [S₂, S₃, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      omega
    rw [hcomp]
  have hdisj : Disjoint S₂ S₃ := by
    rw [Finset.disjoint_left]
    intro x hx2 hx3
    simp only [S₂, S₃, Finset.mem_filter, Finset.mem_univ, true_and] at hx2 hx3
    omega
  have hS₁ : ∑ x ∈ S₁, g x = ∑ j : Fin (k / 2), g (paninskiLeft j) := by
    symm
    refine Finset.sum_bij (fun j _ ↦ paninskiLeft j) (fun j _ ↦ by simp [S₁])
      (fun _ _ _ _ h ↦ paninskiLeft_injective h) ?_ (fun _ _ ↦ rfl)
    intro x hx
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨⟨x.1, hx⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hS₂ : ∑ x ∈ S₂, g x = ∑ j : Fin (k / 2), g (paninskiRight j) := by
    symm
    refine Finset.sum_bij (fun j _ ↦ paninskiRight j) (fun j _ ↦ by simp [S₂]; omega)
      (fun _ _ _ _ h ↦ paninskiRight_injective h) ?_ (fun _ _ ↦ rfl)
    intro x hx
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨⟨x.1 - k / 2, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
    simp only [paninskiRight_val]
    omega
  rw [h12, Finset.sum_union hdisj, hS₁, hS₂, add_assoc]

private noncomputable def paninskiOffset (k : ℕ) (δ : ℝ) (u : Fin (k / 2) → Bool)
    (x : Fin k) : ℝ :=
  if hx1 : x.1 < k / 2 then (if u ⟨x.1, hx1⟩ then -1 else 1) * (δ / k)
  else if hx2 : x.1 < 2 * (k / 2) then
    -(if u ⟨x.1 - k / 2, by omega⟩ then -1 else 1) * (δ / k)
  else 0

private lemma paninskiOffset_paninskiLeft {k : ℕ} (δ : ℝ) (u : Fin (k / 2) → Bool)
    (j : Fin (k / 2)) :
    paninskiOffset k δ u (paninskiLeft j) = (if u j then -1 else 1) * (δ / k) := by
  have h1 : (paninskiLeft j).1 < k / 2 := j.2
  have heq : (⟨(paninskiLeft j).1, h1⟩ : Fin (k / 2)) = j := Fin.ext (by simp)
  simp only [paninskiOffset, h1, ↓reduceDIte, heq]

private lemma paninskiOffset_paninskiRight {k : ℕ} (δ : ℝ) (u : Fin (k / 2) → Bool)
    (j : Fin (k / 2)) :
    paninskiOffset k δ u (paninskiRight j) = -(if u j then -1 else 1) * (δ / k) := by
  have h1 : ¬ (paninskiRight j).1 < k / 2 := by simp
  have h2 : (paninskiRight j).1 < 2 * (k / 2) := by simp; omega
  have heq : (⟨(paninskiRight j).1 - k / 2, by omega⟩ : Fin (k / 2)) = j := Fin.ext (by simp)
  simp only [paninskiOffset, h1, h2, ↓reduceDIte, heq]

private lemma paninskiOffset_tail {k : ℕ} (δ : ℝ) (u : Fin (k / 2) → Bool) {x : Fin k}
    (hx : 2 * (k / 2) ≤ x.1) : paninskiOffset k δ u x = 0 := by
  have h1 : ¬ x.1 < k / 2 := by omega
  have h2 : ¬ x.1 < 2 * (k / 2) := by omega
  simp only [paninskiOffset, h1, h2, ↓reduceDIte]

/-- The Paninski family $p_u \in \Delta_k$ parameterized by $u \in \mathrm{Fin}\,(k/2) \to
\mathrm{Bool}$ and perturbation $\delta \in [0, 1]$. For odd $k$, the extra coordinate $k - 1$
carries fixed mass $1 / k$. -/
noncomputable def paninskiDist {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (u : Fin (k / 2) → Bool) : Simplex k :=
  ⟨fun x ↦ 1 / (k : ℝ) + paninskiOffset k δ u x, by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    refine isProbDist_iff.mpr ⟨fun x ↦ ?_, ?_⟩
    · dsimp only [paninskiOffset]
      have hsub : 0 ≤ 1 / (k : ℝ) - δ / k := by
        rw [sub_nonneg]; exact div_le_div_of_nonneg_right hδ1 hk0.le
      have hadd : 0 ≤ 1 / (k : ℝ) + δ / k := add_nonneg (by positivity) (div_nonneg hδ0 hk0.le)
      split_ifs <;> linarith
    · simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, one_div, mul_inv_cancel₀ hk0.ne']
      have hsum : ∑ x : Fin k, paninskiOffset k δ u x = 0 := by
        rw [sum_fin_eq_sum_paninskiLeft_add_sum_paninskiRight_add_tail (k := k)]
        have htail : ∑ x ∈ Finset.univ.filter (fun x : Fin k ↦ 2 * (k / 2) ≤ x.1),
            paninskiOffset k δ u x = 0 :=
          Finset.sum_eq_zero fun x hx ↦
            paninskiOffset_tail δ u (Finset.mem_filter.mp hx).2
        simp_rw [paninskiOffset_paninskiLeft, paninskiOffset_paninskiRight, htail,
          add_zero, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun j _ ↦ by ring
      rw [hsum, add_zero]⟩

lemma paninskiDist_apply_lt {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (u : Fin (k / 2) → Bool) {x : Fin k} (hx : x.1 < k / 2) :
    (paninskiDist hk hδ0 hδ1 u).1 x =
      1 / (k : ℝ) + (if u ⟨x.1, hx⟩ then -1 else 1) * (δ / k) := by
  change 1 / (k : ℝ) + paninskiOffset k δ u x = _
  simp only [paninskiOffset, hx, ↓reduceDIte]

lemma paninskiDist_apply_ge_lt {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (u : Fin (k / 2) → Bool) {x : Fin k} (hx1 : k / 2 ≤ x.1) (hx2 : x.1 < 2 * (k / 2)) :
    (paninskiDist hk hδ0 hδ1 u).1 x =
      1 / (k : ℝ) - (if u ⟨x.1 - k / 2, by omega⟩ then -1 else 1) * (δ / k) := by
  change 1 / (k : ℝ) + paninskiOffset k δ u x = _
  have h1 : ¬ x.1 < k / 2 := by omega
  simp only [paninskiOffset, h1, hx2, ↓reduceDIte]; ring

lemma paninskiDist_apply_ge {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (u : Fin (k / 2) → Bool) {x : Fin k} (hx : 2 * (k / 2) ≤ x.1) :
    (paninskiDist hk hδ0 hδ1 u).1 x = 1 / (k : ℝ) := by
  change 1 / (k : ℝ) + paninskiOffset k δ u x = _
  rw [paninskiOffset_tail δ u hx, add_zero]

@[simp, grind =]
lemma paninskiDist_apply_paninskiLeft {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (u : Fin (k / 2) → Bool) (j : Fin (k / 2)) :
    (paninskiDist hk hδ0 hδ1 u).1 (paninskiLeft j) =
      1 / (k : ℝ) + (if u j then -1 else 1) * (δ / k) := by
  change 1 / (k : ℝ) + paninskiOffset k δ u (paninskiLeft j) = _
  rw [paninskiOffset_paninskiLeft]

@[simp, grind =]
lemma paninskiDist_apply_paninskiRight {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (u : Fin (k / 2) → Bool) (j : Fin (k / 2)) :
    (paninskiDist hk hδ0 hδ1 u).1 (paninskiRight j) =
      1 / (k : ℝ) - (if u j then -1 else 1) * (δ / k) := by
  change 1 / (k : ℝ) + paninskiOffset k δ u (paninskiRight j) = _
  rw [paninskiOffset_paninskiRight]; ring

lemma paninskiDist_hypercubeFlip_apply_of_ne {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (u : Fin (k / 2) → Bool) (j : Fin (k / 2)) {x : Fin k}
    (hx0 : x ≠ paninskiLeft j) (hx1 : x ≠ paninskiRight j) :
    (paninskiDist hk hδ0 hδ1 (hypercubeFlip u j)).1 x = (paninskiDist hk hδ0 hδ1 u).1 x := by
  by_cases hlt : x.1 < k / 2
  · have hj : (⟨x.1, hlt⟩ : Fin (k / 2)) ≠ j := fun h ↦
      hx0 (Fin.ext (by simpa using congrArg Fin.val h))
    rw [paninskiDist_apply_lt hk hδ0 hδ1 _ hlt, paninskiDist_apply_lt hk hδ0 hδ1 _ hlt,
      hypercubeFlip_of_ne u hj]
  · by_cases hlt2 : x.1 < 2 * (k / 2)
    · have hj : (⟨x.1 - k / 2, by omega⟩ : Fin (k / 2)) ≠ j := by
        intro h
        have hv := congrArg Fin.val h
        simp only at hv
        exact hx1 (Fin.ext (by simp only [paninskiRight_val]; omega))
      rw [paninskiDist_apply_ge_lt hk hδ0 hδ1 _ (by omega) hlt2,
        paninskiDist_apply_ge_lt hk hδ0 hδ1 _ (by omega) hlt2,
        hypercubeFlip_of_ne u hj]
    · rw [paninskiDist_apply_ge hk hδ0 hδ1 _ (by omega),
        paninskiDist_apply_ge hk hδ0 hδ1 _ (by omega)]

lemma paninskiDist_ge_one_sub_div {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (u : Fin (k / 2) → Bool) (x : Fin k) :
    (1 - δ) / (k : ℝ) ≤ (paninskiDist hk hδ0 hδ1 u).1 x := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1m : (1 - δ) / (k : ℝ) = 1 / k - δ / k := by ring
  by_cases hlt : x.1 < k / 2
  · rw [paninskiDist_apply_lt hk hδ0 hδ1 _ hlt]
    cases u ⟨x.1, hlt⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;>
      linarith [div_nonneg hδ0 hk0.le]
  · by_cases hlt2 : x.1 < 2 * (k / 2)
    · rw [paninskiDist_apply_ge_lt hk hδ0 hδ1 _ (by omega) hlt2]
      cases u ⟨x.1 - k / 2, by omega⟩ <;>
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;>
        linarith [div_nonneg hδ0 hk0.le]
    · rw [paninskiDist_apply_ge hk hδ0 hδ1 _ (by omega)]
      linarith [div_nonneg hδ0 hk0.le]

/-- Real coordinate decomposition lower bound for squared $\ell_2$ loss on the Paninski
family. -/
lemma l2Sq_paninski_lower_bound {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (u : Fin (k / 2) → Bool) (q : Simplex k) :
    ∑ j : Fin (k / 2),
        (((paninskiDist hk hδ0 hδ1 u).1 (paninskiLeft j) - q.1 (paninskiLeft j)) ^ 2 +
          ((paninskiDist hk hδ0 hδ1 u).1 (paninskiRight j) - q.1 (paninskiRight j)) ^ 2) ≤
      l2Sq (paninskiDist hk hδ0 hδ1 u).1 q.1 := by
  rw [l2Sq_def, sum_fin_eq_sum_paninskiLeft_add_sum_paninskiRight_add_tail (k := k),
    Finset.sum_add_distrib]
  have htail : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin k ↦ 2 * (k / 2) ≤ x.1),
      ((paninskiDist hk hδ0 hδ1 u).1 x - q.1 x) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Coordinate loss $\ell_{\mathrm{coord}}(j, b, q)$ for Assouad's method on the Paninski
family. -/
noncomputable def paninskiCoordLoss {k : ℕ} (_hk : 2 ≤ k) (δ : ℝ)
    (j : Fin (k / 2)) (b : Bool) (q : Simplex k) : ℝ≥0∞ :=
  ENNReal.ofReal
    (((1 / (k : ℝ) + (if b then -1 else 1) * (δ / k)) - q.1 (paninskiLeft j)) ^ 2 +
      ((1 / (k : ℝ) - (if b then -1 else 1) * (δ / k)) - q.1 (paninskiRight j)) ^ 2)

lemma paninskiCoordLoss_def {k : ℕ} (hk : 2 ≤ k) (δ : ℝ) (j : Fin (k / 2)) (b : Bool)
    (q : Simplex k) :
    paninskiCoordLoss hk δ j b q =
      ENNReal.ofReal
        (((1 / (k : ℝ) + (if b then -1 else 1) * (δ / k)) - q.1 (paninskiLeft j)) ^ 2 +
          ((1 / (k : ℝ) - (if b then -1 else 1) * (δ / k)) - q.1 (paninskiRight j)) ^ 2) := by
  rfl

@[fun_prop]
lemma measurable_paninskiCoordLoss {k : ℕ} (hk : 2 ≤ k) (δ : ℝ) (j : Fin (k / 2)) (b : Bool) :
    Measurable (paninskiCoordLoss hk δ j b) := by
  have hfn : paninskiCoordLoss hk δ j b = fun q : Simplex k ↦
      ENNReal.ofReal
        (((1 / (k : ℝ) + (if b then -1 else 1) * (δ / k)) - q.1 (paninskiLeft j)) ^ 2 +
          ((1 / (k : ℝ) - (if b then -1 else 1) * (δ / k)) - q.1 (paninskiRight j)) ^ 2) :=
    funext (paninskiCoordLoss_def hk δ j b)
  rw [hfn]
  have h1 : Measurable (fun q : Simplex k ↦ q.1 (paninskiLeft j)) :=
    (measurable_pi_apply (paninskiLeft j)).comp measurable_subtype_coe
  have h2 : Measurable (fun q : Simplex k ↦ q.1 (paninskiRight j)) :=
    (measurable_pi_apply (paninskiRight j)).comp measurable_subtype_coe
  exact (((measurable_const.sub h1).pow_const 2).add
    ((measurable_const.sub h2).pow_const 2)).ennreal_ofReal

lemma sum_paninskiCoordLoss_le_l2Loss {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (u : Fin (k / 2) → Bool) (q : Simplex k) :
    ∑ j : Fin (k / 2), paninskiCoordLoss hk δ j (u j) q ≤
      l2Loss (paninskiDist hk hδ0 hδ1 u) q := by
  simp only [paninskiCoordLoss_def, l2Loss_def]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ∑ j : Fin (k / 2),
          (((1 / (k : ℝ) + (if u j then -1 else 1) * (δ / k)) - q.1 (paninskiLeft j)) ^ 2 +
            ((1 / (k : ℝ) - (if u j then -1 else 1) * (δ / k)) - q.1 (paninskiRight j)) ^ 2)
      = ∑ j : Fin (k / 2),
          (((paninskiDist hk hδ0 hδ1 u).1 (paninskiLeft j) - q.1 (paninskiLeft j)) ^ 2 +
            ((paninskiDist hk hδ0 hδ1 u).1 (paninskiRight j) -
              q.1 (paninskiRight j)) ^ 2) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [paninskiDist_apply_paninskiLeft, paninskiDist_apply_paninskiRight]
    _ ≤ l2Sq (paninskiDist hk hδ0 hδ1 u).1 q.1 :=
        l2Sq_paninski_lower_bound hk hδ0 hδ1 u q

lemma two_mul_sq_div_le_max_paninskiCoordLoss {k : ℕ} (hk : 2 ≤ k) (δ : ℝ) (j : Fin (k / 2))
    (q : Simplex k) :
    ENNReal.ofReal (2 * δ ^ 2 / (k : ℝ) ^ 2) ≤
      max (paninskiCoordLoss hk δ j false q) (paninskiCoordLoss hk δ j true q) := by
  simp only [paninskiCoordLoss_def, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul]
  rw [← ENNReal.ofReal_max]
  refine ENNReal.ofReal_le_ofReal ?_
  set a := 1 / (k : ℝ) + δ / k
  set b := 1 / (k : ℝ) + -(δ / k)
  set c := 1 / (k : ℝ) - δ / k
  set d := 1 / (k : ℝ) - -(δ / k)
  have h1 : 2 * δ ^ 2 / (k : ℝ) ^ 2 ≤ ((a - q.1 (paninskiLeft j)) ^ 2 +
      (c - q.1 (paninskiRight j)) ^ 2 + ((b - q.1 (paninskiLeft j)) ^ 2 +
        (d - q.1 (paninskiRight j)) ^ 2)) / 2 := by
    have hsq1 : (a - b) ^ 2 / 2 ≤
        (a - q.1 (paninskiLeft j)) ^ 2 + (b - q.1 (paninskiLeft j)) ^ 2 := by
      have : 0 ≤ (a + b - 2 * q.1 (paninskiLeft j)) ^ 2 := sq_nonneg _
      linarith
    have hsq2 : (c - d) ^ 2 / 2 ≤
        (c - q.1 (paninskiRight j)) ^ 2 + (d - q.1 (paninskiRight j)) ^ 2 := by
      have : 0 ≤ (c + d - 2 * q.1 (paninskiRight j)) ^ 2 := sq_nonneg _
      linarith
    have hid : ((a - b) ^ 2 / 2 + (c - d) ^ 2 / 2) / 2 = 2 * δ ^ 2 / (k : ℝ) ^ 2 := by
      dsimp only [a, b, c, d]; ring
    linarith
  exact h1.trans (by linarith [le_max_left ((a - q.1 (paninskiLeft j)) ^ 2 +
    (c - q.1 (paninskiRight j)) ^ 2) ((b - q.1 (paninskiLeft j)) ^ 2 +
      (d - q.1 (paninskiRight j)) ^ 2), le_max_right ((a - q.1 (paninskiLeft j)) ^ 2 +
    (c - q.1 (paninskiRight j)) ^ 2) ((b - q.1 (paninskiLeft j)) ^ 2 +
      (d - q.1 (paninskiRight j)) ^ 2)])

/-- Exact Pearson $\chi^2$-divergence between adjacent Paninski distributions
`u` and `hypercubeFlip u j` for `0 ≤ δ < 1`. -/
lemma chiSqSimplex_paninski_eq {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (u : Fin (k / 2) → Bool) (j : Fin (k / 2)) :
    chiSqSimplex (paninskiDist hk hδ0 hδ1.le u)
        (paninskiDist hk hδ0 hδ1.le (hypercubeFlip u j)) =
      ENNReal.ofReal (8 * δ ^ 2 / ((k : ℝ) * (1 - δ ^ 2))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hpos : ∀ x : Fin k, 0 < (paninskiDist hk hδ0 hδ1.le (hypercubeFlip u j)).1 x := fun x ↦
    lt_of_lt_of_le (div_pos h1δ hk0) (paninskiDist_ge_one_sub_div hk hδ0 hδ1.le _ x)
  have hac : (paninskiDist hk hδ0 hδ1.le u).toMeasure ≪
      (paninskiDist hk hδ0 hδ1.le (hypercubeFlip u j)).toMeasure :=
    (simplex_toMeasure_ac_iff _ _).mpr fun x hx ↦ False.elim ((hpos x).ne' hx)
  rw [chiSqSimplex_eq_ofReal_sum_of_ac hac]
  congr 1
  let p₀ := paninskiDist hk hδ0 hδ1.le u
  let p₁ := paninskiDist hk hδ0 hδ1.le (hypercubeFlip u j)
  have hsupport : ∑ x : Fin k, p₁.1 x * (p₀.1 x / p₁.1 x - 1) ^ 2 =
      ∑ x ∈ ({paninskiLeft j, paninskiRight j} : Finset (Fin k)),
        p₁.1 x * (p₀.1 x / p₁.1 x - 1) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hxmem ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxmem
    have hEq : p₀.1 x = p₁.1 x :=
      (paninskiDist_hypercubeFlip_apply_of_ne hk hδ0 hδ1.le u j hxmem.1 hxmem.2).symm
    rw [hEq, div_self (hpos x).ne', sub_self, sq, mul_zero, mul_zero]
  rw [hsupport, Finset.sum_pair (paninskiLeft_ne_paninskiRight j j)]
  simp only [p₀, p₁, paninskiDist_apply_paninskiLeft, paninskiDist_apply_paninskiRight,
    hypercubeFlip_self]
  have h1m : (1 - δ) / (k : ℝ) ≠ 0 := (div_pos h1δ hk0).ne'
  have h1p : (1 + δ) / (k : ℝ) ≠ 0 := (div_pos (by linarith) hk0).ne'
  have h1δ2 : 1 - δ ^ 2 ≠ 0 := by nlinarith
  cases hu : u j <;>
    simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte, one_mul,
      neg_one_mul] <;>
    rw [show (1 : ℝ) / k + -(δ / k) = (1 - δ) / k by ring,
      show (1 : ℝ) / k + δ / k = (1 + δ) / k by ring,
      show (1 : ℝ) / k - -(δ / k) = (1 + δ) / k by ring,
      show (1 : ℝ) / k - δ / k = (1 - δ) / k by ring] <;>
    · field_simp [hk0.ne', h1m, h1p, h1δ2]; ring

lemma chiSqSimplex_paninski_le {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (u : Fin (k / 2) → Bool) (j : Fin (k / 2)) :
    chiSqSimplex (paninskiDist hk hδ0 hδ1.le u)
        (paninskiDist hk hδ0 hδ1.le (hypercubeFlip u j)) ≤
      ENNReal.ofReal (8 * δ ^ 2 / ((k : ℝ) * (1 - δ ^ 2))) :=
  (chiSqSimplex_paninski_eq hk hδ0 hδ1 u j).le

end PaninskiFamily

/-! ### Paninski–Assouad minimax lower bound (Lemma 4) -/

section Lemma4

/-- Unconditional `ℝ≥0∞` uniform-KL Paninski–Assouad lower bound via
`ProbabilityTheory.assouad_minimaxRisk_lower_bound`. -/
theorem paninski_assouad_lower_bound_of_klDiv_le {k : ℕ} (hk : 2 ≤ k) {Ω : Type*}
    [MeasurableSpace Ω] (P : Kernel (Simplex k) Ω) [IsMarkovKernel P] {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) {β : ℝ≥0∞}
    (hkl : ∀ (j : Fin (k / 2)) (u : Fin (k / 2) → Bool), u j = false →
      klDiv (P (paninskiDist hk hδ0 hδ1 u))
        (P (paninskiDist hk hδ0 hδ1 (hypercubeFlip u j))) ≤ β) :
    ENNReal.ofReal (((k / 2 : ℕ) : ℝ) * (δ ^ 2 / (k : ℝ) ^ 2)) *
        ((1 : ℝ≥0∞) - (β / 2) ^ (1 / 2 : ℝ)) ≤
      minimaxRisk (l2Loss (k := k)) P := by
  let L : ℝ := 2 * δ ^ 2 / (k : ℝ) ^ 2
  have hbound := assouad_minimaxRisk_lower_bound (P := P) (θ := paninskiDist hk hδ0 hδ1)
    (ℓ := l2Loss (k := k)) (ℓCoord := paninskiCoordLoss hk δ) (by positivity)
    (fun u q ↦ sum_paninskiCoordLoss_le_l2Loss hk hδ0 hδ1 u q)
    (fun j ↦ measurable_paninskiCoordLoss hk δ j false)
    (fun j q ↦ two_mul_sq_div_le_max_paninskiCoordLoss hk δ j q) hkl
  have hcoef : ((k / 2 : ℕ) : ℝ) * L / 2 = ((k / 2 : ℕ) : ℝ) * (δ ^ 2 / (k : ℝ) ^ 2) := by
    dsimp only [L]; ring
  rwa [hcoef] at hbound

private lemma iSup_prop_eq_of_true {α : Type*} [ConditionallyCompleteLattice α]
    (p : Prop) (hp : p) (a : α) : (⨆ _ : p, a) = a := by
  have : Nonempty p := ⟨hp⟩
  exact ciSup_const

private lemma sum_hypercube_eq_sum_filter_false {d : ℕ} (j : Fin d)
    (f : (Fin d → Bool) → ℝ≥0∞) :
    (∑ u : Fin d → Bool, f u) =
      ∑ u ∈ Finset.univ.filter (fun u : Fin d → Bool ↦ u j = false),
        (f u + f (hypercubeFlip u j)) := by
  set H₀ := Finset.univ.filter (fun u : Fin d → Bool ↦ u j = false)
  set H₁ := Finset.univ.filter (fun u : Fin d → Bool ↦ ¬ u j = false)
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun u : Fin d → Bool ↦ u j = false) f).symm
  have hbij : ∑ v ∈ H₁, f v = ∑ u ∈ H₀, f (hypercubeFlip u j) := by
    refine (Finset.sum_nbij' (fun u ↦ hypercubeFlip u j) (fun v ↦ hypercubeFlip v j)
      ?_ ?_ ?_ ?_ ?_).symm
    · intro u hu
      simp only [H₀, H₁, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; simp [hu]
    · intro v hv
      simp only [H₀, H₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rw [Bool.not_eq_false] at hv; simp [hv]
    · exact fun u _ ↦ hypercubeFlip_hypercubeFlip u j
    · exact fun v _ ↦ hypercubeFlip_hypercubeFlip v j
    · exact fun _ _ ↦ rfl
  rw [hsplit, hbij, Finset.sum_add_distrib]

private lemma two_mul_card_filter_false_eq {d : ℕ} (j : Fin d) :
    2 * (Finset.univ.filter (fun u : Fin d → Bool ↦ u j = false)).card = 2 ^ d := by
  have h := sum_hypercube_eq_sum_filter_false j (fun _ ↦ (1 : ℝ≥0∞))
  have hrhs : (∑ _u ∈ Finset.univ.filter (fun u : Fin d → Bool ↦ u j = false),
      ((1 : ℝ≥0∞) + 1)) =
      ((2 * (Finset.univ.filter (fun u : Fin d → Bool ↦ u j = false)).card : ℕ) : ℝ≥0∞) := by
    rw [Finset.sum_const, nsmul_eq_mul, one_add_one_eq_two, mul_comm, Nat.cast_mul, Nat.cast_ofNat]
  rw [show (∑ _u : Fin d → Bool, (1 : ℝ≥0∞)) = ((2 ^ d : ℕ) : ℝ≥0∞) by simp, hrhs] at h
  exact_mod_cast h.symm

/-- Average-KL Paninski–Assouad minimax lower bound for an arbitrary Markov kernel
`P : Kernel (Simplex k) Ω` (`2 ≤ k`, `0 ≤ δ ≤ 1`, finite-KL guard `hkl`), proved via Le Cam's
two-point testing inequality and Cauchy–Schwarz. -/
theorem paninski_assouad_lower_bound {k : ℕ} (hk : 2 ≤ k) {Ω : Type*} [MeasurableSpace Ω]
    (P : Kernel (Simplex k) Ω) [IsMarkovKernel P] {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hkl : ∀ (j : Fin (k / 2)) (u : Fin (k / 2) → Bool), u j = false →
      klDiv (P (paninskiDist hk hδ0 hδ1 u))
        (P (paninskiDist hk hδ0 hδ1 (hypercubeFlip u j))) ≠ ⊤) :
    ENNReal.ofReal (((k / 2 : ℕ) : ℝ) * (δ ^ 2 / (k : ℝ) ^ 2) *
        max (1 - √(((1 / ((k / 2 : ℕ) : ℝ)) * ∑ j : Fin (k / 2),
          ⨆ (u : Fin (k / 2) → Bool) (_ : u j = false),
            (klDiv (P (paninskiDist hk hδ0 hδ1 u))
              (P (paninskiDist hk hδ0 hδ1 (hypercubeFlip u j)))).toReal) / 2)) 0) ≤
      minimaxRisk (l2Loss (k := k)) P := by
  let d : ℕ := k / 2
  have hd_pos : 0 < d := by dsimp only [d]; omega
  have hd_rpos : (0 : ℝ) < d := by exact_mod_cast hd_pos
  let θ : (Fin d → Bool) → Simplex k := paninskiDist hk hδ0 hδ1
  let L : ℝ := 2 * δ ^ 2 / (k : ℝ) ^ 2
  have hL : 0 ≤ L := by positivity
  let M : Fin d → ℝ := fun j ↦
    ⨆ (u : Fin d → Bool) (_ : u j = false), (klDiv (P (θ u)) (P (θ (hypercubeFlip u j)))).toReal
  have hbdd : ∀ j : Fin d, BddAbove (Set.range fun u : Fin d → Bool ↦ ⨆ (_ : u j = false),
      (klDiv (P (θ u)) (P (θ (hypercubeFlip u j)))).toReal) :=
    fun _ ↦ Set.Finite.bddAbove (Set.finite_range _)
  have hM_nonneg : ∀ j : Fin d, 0 ≤ M j := fun j ↦ by
    let u₀ : Fin d → Bool := fun _ ↦ false
    calc (0 : ℝ) ≤ (klDiv (P (θ u₀)) (P (θ (hypercubeFlip u₀ j)))).toReal := ENNReal.toReal_nonneg
      _ = ⨆ (_ : u₀ j = false), _ := (iSup_prop_eq_of_true (u₀ j = false) rfl _).symm
      _ ≤ M j := le_ciSup (hbdd j) u₀
  have hle_M : ∀ (j : Fin d) (u : Fin d → Bool), u j = false →
      (klDiv (P (θ u)) (P (θ (hypercubeFlip u j)))).toReal ≤ M j := fun j u huj ↦
    ((iSup_prop_eq_of_true (u j = false) huj _).symm).trans_le (le_ciSup (hbdd j) u)
  let avgM : ℝ := (1 / (d : ℝ)) * ∑ j : Fin d, M j
  have havgM_nonneg : 0 ≤ avgM :=
    mul_nonneg (one_div_nonneg.mpr hd_rpos.le) (Finset.sum_nonneg fun j _ ↦ hM_nonneg j)
  have hcs : ∑ j : Fin d, √(M j / 2) ≤ (d : ℝ) * √(avgM / 2) := by
    have hsq_le : (∑ j : Fin d, √(M j / 2)) ^ 2 ≤ ((d : ℝ) * √(avgM / 2)) ^ 2 := by
      calc (∑ j : Fin d, √(M j / 2)) ^ 2
          ≤ (Finset.univ : Finset (Fin d)).card * ∑ j : Fin d, (√(M j / 2)) ^ 2 :=
            _root_.sq_sum_le_card_mul_sum_sq
        _ = (d : ℝ) * ∑ j : Fin d, (M j / 2) := by
            simp only [Finset.card_univ, Fintype.card_fin]
            congr 1
            exact Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (div_nonneg (hM_nonneg j) zero_le_two)
        _ = ((d : ℝ) * √(avgM / 2)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (div_nonneg havgM_nonneg zero_le_two)]
            dsimp only [avgM]; rw [← Finset.sum_div]; field_simp [hd_rpos.ne']
    exact le_of_sq_le_sq hsq_le (mul_nonneg hd_rpos.le (Real.sqrt_nonneg _))
  refine le_minimaxRisk_iff.mpr fun κ hκ ↦ ?_
  let Q : (Fin d → Bool) → Measure (Simplex k) := fun u ↦ (κ ∘ₖ P) (θ u)
  have hpair : ∀ (j : Fin d) (u : Fin d → Bool), u j = false →
      ENNReal.ofReal (L * (1 - √(M j / 2))) ≤
        (∫⁻ q, paninskiCoordLoss hk δ j (u j) q ∂(Q u)) +
          ∫⁻ q, paninskiCoordLoss hk δ j (hypercubeFlip u j j) q ∂(Q (hypercubeFlip u j)) := by
    intro j u huj
    let Ppair : Kernel Bool Ω := Kernel.mk (fun b : Bool ↦
      if b then P (θ (hypercubeFlip u j)) else P (θ u)) (measurable_of_countable _)
    have hPpair : IsMarkovKernel Ppair :=
      ⟨fun b ↦ by simp only [Ppair, Kernel.coe_mk]; cases b <;> dsimp <;> infer_instance⟩
    have hlc := le_cam_estimatorRisk_add_ge (P := Ppair) (κ := κ) hL
      (isLossSeparated_iff.mpr fun q ↦ two_mul_sq_div_le_max_paninskiCoordLoss hk δ j q)
      (measurable_paninskiCoordLoss hk δ j false)
    have hkl_eq : klDiv (Ppair false) (Ppair true) =
        klDiv (P (θ u)) (P (θ (hypercubeFlip u j))) := by simp [Ppair]
    have he0 : estimatorRisk (paninskiCoordLoss hk δ j) Ppair κ false =
        ∫⁻ q, paninskiCoordLoss hk δ j (u j) q ∂(Q u) := by
      rw [estimatorRisk_def, Kernel.comp_apply, huj]; simp [Ppair, Q, Kernel.comp_apply]
    have he1 : estimatorRisk (paninskiCoordLoss hk δ j) Ppair κ true =
        ∫⁻ q, paninskiCoordLoss hk δ j (hypercubeFlip u j j) q ∂(Q (hypercubeFlip u j)) := by
      rw [estimatorRisk_def, Kernel.comp_apply, hypercubeFlip_self, huj, Bool.not_false]
      simp [Ppair, Q, Kernel.comp_apply]
    rw [he0, he1, hkl_eq, one_sub_div_two_rpow_half_eq_ofReal (hkl j u huj),
      ← ENNReal.ofReal_mul hL] at hlc
    refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hL)) hlc
    have hsqM : √((klDiv (P (θ u)) (P (θ (hypercubeFlip u j)))).toReal / 2) ≤ √(M j / 2) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hle_M j u huj) zero_le_two)
    exact le_trans (by linarith) (le_max_left _ _)
  have hcoord : ∀ j : Fin d,
      ((2 ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((L / 2) * (1 - √(M j / 2))) ≤
        ∑ u : Fin d → Bool, ∫⁻ q, paninskiCoordLoss hk δ j (u j) q ∂(Q u) := fun j ↦ by
    set H₀ := Finset.univ.filter (fun u : Fin d → Bool ↦ u j = false)
    rw [sum_hypercube_eq_sum_filter_false j, ← two_mul_card_filter_false_eq j, Nat.cast_mul,
      Nat.cast_ofNat]
    have h2 : 2 * ENNReal.ofReal ((L / 2) * (1 - √(M j / 2))) =
        ENNReal.ofReal (L * (1 - √(M j / 2))) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]; congr 1; ring
    calc (2 : ℝ≥0∞) * H₀.card * ENNReal.ofReal ((L / 2) * (1 - √(M j / 2)))
        = ∑ _u ∈ H₀, ENNReal.ofReal (L * (1 - √(M j / 2))) := by
          rw [mul_assoc, mul_comm (H₀.card : ℝ≥0∞), ← mul_assoc, h2, Finset.sum_const,
            nsmul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ H₀, ((∫⁻ q, paninskiCoordLoss hk δ j (u j) q ∂(Q u)) +
            ∫⁻ q, paninskiCoordLoss hk δ j (hypercubeFlip u j j) q ∂(Q (hypercubeFlip u j))) :=
          Finset.sum_le_sum fun u hu ↦ hpair j u (Finset.mem_filter.mp hu).2
  set Rmax := ⨆ p : Simplex k, estimatorRisk (l2Loss (k := k)) P κ p
  have hlhs_eq : ENNReal.ofReal ((d : ℝ) * (δ ^ 2 / (k : ℝ) ^ 2) * max (1 - √(avgM / 2)) 0) =
      ENNReal.ofReal ((d : ℝ) * (L / 2) * (1 - √(avgM / 2))) := by
    have hnn : 0 ≤ (d : ℝ) * (δ ^ 2 / (k : ℝ) ^ 2) := by positivity
    rw [show (L / 2 : ℝ) = δ ^ 2 / (k : ℝ) ^ 2 by dsimp only [L]; ring,
      mul_max_of_nonneg _ _ hnn, mul_zero]; simp
  rw [hlhs_eq]
  refine (ENNReal.mul_le_mul_iff_right (by positivity : ((2 ^ d : ℕ) : ℝ≥0∞) ≠ 0)
    (ENNReal.natCast_ne_top _)).mp ?_
  calc ((2 ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((d : ℝ) * (L / 2) * (1 - √(avgM / 2)))
      ≤ ((2 ^ d : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (∑ j : Fin d, (L / 2) * (1 - √(M j / 2))) := by
        gcongr
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one,
          show (d : ℝ) * (L / 2) * (1 - √(avgM / 2)) = (L / 2) * ((d : ℝ) * (1 - √(avgM / 2)))
            by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hL zero_le_two)
    _ ≤ ((2 ^ d : ℕ) : ℝ≥0∞) * ∑ j : Fin d, ENNReal.ofReal ((L / 2) * (1 - √(M j / 2))) := by
        gcongr; exact ofReal_sum_le Finset.univ _
    _ = ∑ j : Fin d, ((2 ^ d : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((L / 2) * (1 - √(M j / 2))) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ j : Fin d, ∑ u : Fin d → Bool, ∫⁻ q, paninskiCoordLoss hk δ j (u j) q ∂(Q u) :=
        Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = ∑ u : Fin d → Bool, ∑ j : Fin d, ∫⁻ q, paninskiCoordLoss hk δ j (u j) q ∂(Q u) :=
        Finset.sum_comm
    _ ≤ ∑ u : Fin d → Bool, estimatorRisk (l2Loss (k := k)) P κ (θ u) := by
        refine Finset.sum_le_sum fun u _ ↦ ?_
        rw [← lintegral_finsetSum _ fun j _ ↦ measurable_paninskiCoordLoss hk δ j (u j),
          estimatorRisk_def]
        exact lintegral_mono fun q ↦ sum_paninskiCoordLoss_le_l2Loss hk hδ0 hδ1 u q
    _ ≤ ∑ _u : Fin d → Bool, Rmax := Finset.sum_le_sum fun u _ ↦ le_iSup _ (θ u)
    _ = ((2 ^ d : ℕ) : ℝ≥0∞) * Rmax := by simp

/-- Paninski–Assouad minimax lower bound for any Markov kernel `P : Kernel (Simplex k) Ω`
when `k` is even (`2 ≤ k`). -/
theorem lemma_lower_bound_partial {k : ℕ} (hk : 2 ≤ k) (heven : Even k) {Ω : Type*}
    [MeasurableSpace Ω] (P : Kernel (Simplex k) Ω) [IsMarkovKernel P] {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1)
    (hkl : ∀ (j : Fin (k / 2)) (u : Fin (k / 2) → Bool), u j = false →
      klDiv (P (paninskiDist hk hδ0 hδ1 u))
        (P (paninskiDist hk hδ0 hδ1 (hypercubeFlip u j))) ≠ ⊤) :
    ENNReal.ofReal ((δ ^ 2 / (4 * (k : ℝ))) *
        max (1 - √((2 / (k : ℝ)) * ∑ j : Fin (k / 2),
          ⨆ (u : Fin (k / 2) → Bool) (_ : u j = false),
            (klDiv (P (paninskiDist hk hδ0 hδ1 u))
              (P (paninskiDist hk hδ0 hδ1 (hypercubeFlip u j)))).toReal)) 0) ≤
      minimaxRisk (l2Loss (k := k)) P := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkd_r : ((k / 2 : ℕ) : ℝ) = (k : ℝ) / 2 := by
    have : 2 * ((k / 2 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Nat.mul_div_cancel' heven.two_dvd
    linarith
  let Ssum : ℝ := ∑ j : Fin (k / 2), ⨆ (u : Fin (k / 2) → Bool) (_ : u j = false),
    (klDiv (P (paninskiDist hk hδ0 hδ1 u)) (P (paninskiDist hk hδ0 hδ1 (hypercubeFlip u j)))).toReal
  have hS_nonneg : 0 ≤ Ssum := Finset.sum_nonneg fun j _ ↦ by
    let u₀ : Fin (k / 2) → Bool := fun _ ↦ false
    have hbdd := Set.Finite.bddAbove (Set.finite_range fun v : Fin (k / 2) → Bool ↦
      ⨆ (_ : v j = false), (klDiv (P (paninskiDist hk hδ0 hδ1 v))
        (P (paninskiDist hk hδ0 hδ1 (hypercubeFlip v j)))).toReal)
    exact ENNReal.toReal_nonneg.trans (((iSup_prop_eq_of_true (u₀ j = false) rfl _).symm).trans_le
      (le_ciSup hbdd u₀))
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (paninski_assouad_lower_bound hk P hδ0 hδ1 hkl)
  have hcoef : δ ^ 2 / (4 * (k : ℝ)) ≤ ((k / 2 : ℕ) : ℝ) * (δ ^ 2 / (k : ℝ) ^ 2) := by
    rw [hkd_r]
    have hdiff : (k : ℝ) / 2 * (δ ^ 2 / (k : ℝ) ^ 2) - δ ^ 2 / (4 * (k : ℝ)) =
        δ ^ 2 / (4 * (k : ℝ)) := by field_simp [hk0.ne']; ring
    linarith [show 0 ≤ δ ^ 2 / (4 * (k : ℝ)) by positivity]
  have hsqrt : √(((1 / ((k / 2 : ℕ) : ℝ)) * Ssum) / 2) ≤ √((2 / (k : ℝ)) * Ssum) := by
    rw [hkd_r, one_div_div]
    exact Real.sqrt_le_sqrt (half_le_self (mul_nonneg (div_nonneg zero_le_two hk0.le) hS_nonneg))
  exact mul_le_mul hcoef (max_le_max (by linarith) le_rfl) (le_max_right _ _) (by positivity)

/-- Paninski–Assouad minimax lower bound specialized to `unassistedMinimaxRisk`
when `k` is even (`2 ≤ k`). -/
theorem unassistedMinimaxRisk_lower_bound_partial {k : ℕ} (hk : 2 ≤ k) (heven : Even k)
    (n : ℕ → ℕ) (α : ℕ → unitInterval) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (μU : Measure (∀ i, U i)) [IsProbabilityMeasure μU]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → UDataHist n k i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hkl : ∀ (j : Fin (k / 2)) (u : Fin (k / 2) → Bool), u j = false →
      klDiv (unassistedKernel n α μU est hest t (paninskiDist hk hδ0 hδ1 u))
        (unassistedKernel n α μU est hest t (paninskiDist hk hδ0 hδ1 (hypercubeFlip u j))) ≠ ⊤) :
    ENNReal.ofReal ((δ ^ 2 / (4 * (k : ℝ))) *
        max (1 - √((2 / (k : ℝ)) * ∑ j : Fin (k / 2),
          ⨆ (u : Fin (k / 2) → Bool) (_ : u j = false),
            (klDiv (unassistedKernel n α μU est hest t (paninskiDist hk hδ0 hδ1 u))
              (unassistedKernel n α μU est hest t
                (paninskiDist hk hδ0 hδ1 (hypercubeFlip u j)))).toReal)) 0) ≤
      unassistedMinimaxRisk n α μU est hest t := by
  rw [unassistedMinimaxRisk_def]
  exact lemma_lower_bound_partial hk heven (unassistedKernel n α μU est hest t) hδ0 hδ1 hkl

end Lemma4

/-! ### Single-stage posterior KL bound (Eqs. 17 & 19) and recursive KL chain rule (Eq. 16) -/

section WatermarkKLBound

private lemma sum_watermarkMarginal_mul_tildeAlpha_sq_all {kW : ℕ} (α : unitInterval)
    (Q₀ Q₁ : Simplex kW) :
    ∑ w : Fin kW, (watermarkMarginal α Q₀ Q₁).1 w * tildeAlpha α Q₀ Q₁ w ^ 2 =
      (α : ℝ) ^ 2 * (1 + (chiSqSimplex Q₁ (watermarkMarginal α Q₀ Q₁)).toReal) := by
  rcases (unitInterval.nonneg α).eq_or_lt with h0 | hpos
  · simp [tildeAlpha_def, ← h0]
  · exact sum_watermarkMarginal_mul_tildeAlpha_sq hpos Q₀ Q₁

/-- Sharp posterior conditional KL bound for `watermarkPosteriorX` on adjacent Paninski
distributions (`δ ≤ 1 / 4`), featuring the exact `1 / 2` weighting on the deviation indicator sum
across `{paninskiLeft j, paninskiRight j}`. -/
lemma klDiv_watermarkPosteriorX_le_sharp {k kW : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 4) (u : Fin (k / 2) → Bool) (j : Fin (k / 2)) (α : unitInterval)
    (Q₀ Q₁ : Simplex kW) (qhat : Simplex k) (w : Fin kW) :
    klDiv (watermarkPosteriorX (paninskiDist hk hδ0 (by linarith) u) α Q₀ Q₁ qhat w).toMeasure
        (watermarkPosteriorX (paninskiDist hk hδ0 (by linarith) (hypercubeFlip u j))
          α Q₀ Q₁ qhat w).toMeasure ≤
      ENNReal.ofReal ((8 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2))) *
        (tildeAlpha α Q₀ Q₁ w ^ 2 + (tildeAlpha α Q₀ Q₁ w / 2) *
          ∑ x ∈ ({paninskiLeft j, paninskiRight j} : Finset (Fin k)),
            if 1 / (4 * (k : ℝ)) ≤ |qhat.1 x - (paninskiDist hk hδ0 (by linarith) u).1 x|
            then (1 : ℝ) else 0)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let p₀ := paninskiDist hk hδ0 (by linarith) u
  let p₁ := paninskiDist hk hδ0 (by linarith) (hypercubeFlip u j)
  let P₀ := watermarkPosteriorX p₀ α Q₀ Q₁ qhat w
  let P₁ := watermarkPosteriorX p₁ α Q₀ Q₁ qhat w
  let a := tildeAlpha α Q₀ Q₁ w
  have ha0 : 0 ≤ a := tildeAlpha_nonneg α Q₀ Q₁ w
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr (tildeAlpha_le_one α Q₀ Q₁ w)
  have hden_pos : 0 < 9 / 16 - δ ^ 2 := by nlinarith
  rcases ha0.eq_or_lt with ha_eq | ha_pos
  · have hPeq : P₀ = P₁ := Subtype.ext (funext fun x ↦ by
      simp only [P₀, P₁, watermarkPosteriorX_apply, show tildeAlpha α Q₀ Q₁ w = 0 from ha_eq.symm,
        zero_mul, zero_add])
    change klDiv P₀.toMeasure P₁.toMeasure ≤ _
    rw [congrArg Simplex.toMeasure hPeq, klDiv_self]; exact zero_le
  · have hp1_ge : ∀ x : Fin k, (1 - δ) / (k : ℝ) ≤ p₁.1 x := fun x ↦
      paninskiDist_ge_one_sub_div hk hδ0 (by linarith) (hypercubeFlip u j) x
    have hp0_ge : ∀ x : Fin k, (1 - δ) / (k : ℝ) ≤ p₀.1 x := fun x ↦
      paninskiDist_ge_one_sub_div hk hδ0 (by linarith) u x
    have hP1_pos : ∀ x ∈ ({paninskiLeft j, paninskiRight j} : Finset (Fin k)), 0 < P₁.1 x :=
      fun x _ ↦ by
      have h1 : 0 < a * p₁.1 x :=
        mul_pos ha_pos (lt_of_lt_of_le (div_pos (by linarith) hk0) (hp1_ge x))
      have h2 : 0 ≤ (1 - a) * qhat.1 x := mul_nonneg h1a (qhat.2.nonneg x)
      change 0 < (watermarkPosteriorX p₁ α Q₀ Q₁ qhat w).1 x
      rw [watermarkPosteriorX_apply]; linarith
    have hP_eq : ∀ {x : Fin k}, x ≠ paninskiLeft j → x ≠ paninskiRight j → P₀.1 x = P₁.1 x :=
      fun hx0 hx1 ↦ by
      simp only [P₀, P₁, watermarkPosteriorX_apply]
      rw [paninskiDist_hypercubeFlip_apply_of_ne hk hδ0 (by linarith) u j hx0 hx1]
    have hac : P₀.toMeasure ≪ P₁.toMeasure := by
      rw [simplex_toMeasure_ac_iff]
      intro x hx
      by_cases hx0 : x = paninskiLeft j
      · exact False.elim ((hP1_pos x (by simp [hx0])).ne' hx)
      · by_cases hx1 : x = paninskiRight j
        · exact False.elim ((hP1_pos x (by simp [hx1])).ne' hx)
        · rw [hP_eq hx0 hx1, hx]
    calc klDiv P₀.toMeasure P₁.toMeasure
        ≤ chiSqDiv P₀.toMeasure P₁.toMeasure := klDiv_le_chiSqDiv P₀.toMeasure P₁.toMeasure
      _ = chiSqSimplex P₀ P₁ := (chiSqSimplex_def P₀ P₁).symm
      _ = ENNReal.ofReal (∑ x : Fin k, P₁.1 x * (P₀.1 x / P₁.1 x - 1) ^ 2) :=
          chiSqSimplex_eq_ofReal_sum_of_ac hac
      _ ≤ ENNReal.ofReal ((8 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2))) *
            (a ^ 2 + (a / 2) * ∑ x ∈ ({paninskiLeft j, paninskiRight j} : Finset (Fin k)),
              if 1 / (4 * (k : ℝ)) ≤ |qhat.1 x - p₀.1 x| then (1 : ℝ) else 0)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsupport : ∑ x : Fin k, P₁.1 x * (P₀.1 x / P₁.1 x - 1) ^ 2 =
              ∑ x ∈ ({paninskiLeft j, paninskiRight j} : Finset (Fin k)),
                P₁.1 x * (P₀.1 x / P₁.1 x - 1) ^ 2 := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hxmem ↦ ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxmem
            rcases (P₁.2.nonneg x).eq_or_lt with h0 | hpos
            · simp [← h0]
            · rw [hP_eq hxmem.1 hxmem.2, div_self hpos.ne', sub_self, sq, mul_zero, mul_zero]
          rw [hsupport]
          have hcoord_le : ∀ x ∈ ({paninskiLeft j, paninskiRight j} : Finset (Fin k)),
              P₁.1 x * (P₀.1 x / P₁.1 x - 1) ^ 2 ≤ (4 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2))) *
                (a ^ 2 + a * (if 1 / (4 * (k : ℝ)) ≤ |qhat.1 x - p₀.1 x| then (1 : ℝ) else 0)) :=
            fun x hx ↦ by
            have hP1x_pos : 0 < P₁.1 x := hP1_pos x hx
            have hpd : (p₀.1 x - p₁.1 x) ^ 2 = 4 * δ ^ 2 / (k : ℝ) ^ 2 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;>
                [simp only [p₀, p₁, paninskiDist_apply_paninskiLeft, hypercubeFlip_self];
                  simp only [p₀, p₁, paninskiDist_apply_paninskiRight, hypercubeFlip_self]] <;>
                cases u j <;> simp <;> ring
            have hdiff : (P₀.1 x - P₁.1 x) ^ 2 = 4 * a ^ 2 * δ ^ 2 / (k : ℝ) ^ 2 := by
              have hPdiff : P₀.1 x - P₁.1 x = a * (p₀.1 x - p₁.1 x) := by
                simp only [P₀, P₁, watermarkPosteriorX_apply, a]; ring
              rw [hPdiff, mul_pow, hpd]; ring
            rw [show P₁.1 x * (P₀.1 x / P₁.1 x - 1) ^ 2 = (P₀.1 x - P₁.1 x) ^ 2 / P₁.1 x by
              field_simp [hP1x_pos.ne'], hdiff]
            split_ifs with hdev
            · have hP1x_ge : a * (9 / 16 - δ ^ 2) / (k : ℝ) ≤ P₁.1 x := by
                calc a * (9 / 16 - δ ^ 2) / (k : ℝ)
                    ≤ a * ((1 - δ) / (k : ℝ)) := by
                      rw [mul_div_assoc]
                      exact mul_le_mul_of_nonneg_left
                        (div_le_div_of_nonneg_right (by nlinarith) hk0.le) ha0
                  _ ≤ a * p₁.1 x := mul_le_mul_of_nonneg_left (hp1_ge x) ha0
                  _ ≤ a * p₁.1 x + (1 - a) * qhat.1 x :=
                      le_add_of_nonneg_right (mul_nonneg h1a (qhat.2.nonneg x))
                  _ = P₁.1 x := (watermarkPosteriorX_apply p₁ α Q₀ Q₁ qhat w x).symm
              calc 4 * a ^ 2 * δ ^ 2 / (k : ℝ) ^ 2 / P₁.1 x
                  ≤ 4 * a ^ 2 * δ ^ 2 / (k : ℝ) ^ 2 / (a * (9 / 16 - δ ^ 2) / (k : ℝ)) :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity) hP1x_ge
                _ = (4 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2))) * a := by
                    field_simp [hk0.ne', ha_pos.ne', hden_pos.ne']
                _ ≤ (4 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2))) * (a ^ 2 + a * 1) := by
                    gcongr; linarith [sq_nonneg a]
            · have hlt : |qhat.1 x - p₀.1 x| < 1 / (4 * (k : ℝ)) := not_le.mp hdev
              have hq_ge : (3 / 4 - δ) / (k : ℝ) ≤ qhat.1 x := by
                have habs := (abs_lt.mp hlt).1; have hp₀ := hp0_ge x
                have : (3 / 4 - δ) / (k : ℝ) = (1 - δ) / (k : ℝ) - 1 / (4 * (k : ℝ)) := by
                  field_simp [hk0.ne']; ring
                linarith
              have hp1_ge' : (3 / 4 - δ) / (k : ℝ) ≤ p₁.1 x :=
                (div_le_div_of_nonneg_right (by linarith) hk0.le).trans (hp1_ge x)
              have hP1x_ge : (9 / 16 - δ ^ 2) / (k : ℝ) ≤ P₁.1 x := by
                calc (9 / 16 - δ ^ 2) / (k : ℝ)
                    ≤ (3 / 4 - δ) / (k : ℝ) := div_le_div_of_nonneg_right (by nlinarith) hk0.le
                  _ = a * ((3 / 4 - δ) / (k : ℝ)) + (1 - a) * ((3 / 4 - δ) / (k : ℝ)) := by ring
                  _ ≤ a * p₁.1 x + (1 - a) * qhat.1 x :=
                      add_le_add (mul_le_mul_of_nonneg_left hp1_ge' ha0)
                        (mul_le_mul_of_nonneg_left hq_ge h1a)
                  _ = P₁.1 x := (watermarkPosteriorX_apply p₁ α Q₀ Q₁ qhat w x).symm
              calc 4 * a ^ 2 * δ ^ 2 / (k : ℝ) ^ 2 / P₁.1 x
                  ≤ 4 * a ^ 2 * δ ^ 2 / (k : ℝ) ^ 2 / ((9 / 16 - δ ^ 2) / (k : ℝ)) :=
                    div_le_div_of_nonneg_left (by positivity) (div_pos hden_pos hk0) hP1x_ge
                _ = (4 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2))) * (a ^ 2 + a * 0) := by
                    field_simp [hk0.ne', hden_pos.ne']; ring
          have hcard : ({paninskiLeft j, paninskiRight j} : Finset (Fin k)).card = 2 :=
            Finset.card_pair (paninskiLeft_ne_paninskiRight j j)
          calc ∑ x ∈ ({paninskiLeft j, paninskiRight j} : Finset (Fin k)),
                  P₁.1 x * (P₀.1 x / P₁.1 x - 1) ^ 2
              ≤ ∑ x ∈ ({paninskiLeft j, paninskiRight j} : Finset (Fin k)),
                  (4 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2))) * (a ^ 2 + a *
                    (if 1 / (4 * (k : ℝ)) ≤ |qhat.1 x - p₀.1 x| then (1 : ℝ) else 0)) :=
                Finset.sum_le_sum hcoord_le
            _ = (8 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2))) *
                  (a ^ 2 + (a / 2) * ∑ x ∈ ({paninskiLeft j, paninskiRight j} : Finset (Fin k)),
                    if 1 / (4 * (k : ℝ)) ≤ |qhat.1 x - p₀.1 x| then (1 : ℝ) else 0) := by
                rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul,
                  ← Finset.mul_sum]; ring

/-- Single-sample posterior KL bound for `watermarkPosteriorX` on adjacent Paninski
distributions (`δ ≤ 1 / 4`). -/
lemma klDiv_watermarkPosteriorX_le {k kW : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 4) (u : Fin (k / 2) → Bool) (j : Fin (k / 2)) (α : unitInterval)
    (Q₀ Q₁ : Simplex kW) (qhat : Simplex k) (w : Fin kW) :
    klDiv (watermarkPosteriorX (paninskiDist hk hδ0 (by linarith) u) α Q₀ Q₁ qhat w).toMeasure
        (watermarkPosteriorX (paninskiDist hk hδ0 (by linarith) (hypercubeFlip u j))
          α Q₀ Q₁ qhat w).toMeasure ≤
      ENNReal.ofReal ((8 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2))) *
        (tildeAlpha α Q₀ Q₁ w ^ 2 + tildeAlpha α Q₀ Q₁ w *
          ∑ x ∈ ({paninskiLeft j, paninskiRight j} : Finset (Fin k)),
            if 1 / (4 * (k : ℝ)) ≤ |qhat.1 x - (paninskiDist hk hδ0 (by linarith) u).1 x|
            then (1 : ℝ) else 0)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine (klDiv_watermarkPosteriorX_le_sharp hk hδ0 hδ1 u j α Q₀ Q₁ qhat w).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hden_pos : 0 < 9 / 16 - δ ^ 2 := by nlinarith
  have hs_nn : 0 ≤ ∑ x ∈ ({paninskiLeft j, paninskiRight j} : Finset (Fin k)),
      if 1 / (4 * (k : ℝ)) ≤ |qhat.1 x - (paninskiDist hk hδ0 (by linarith) u).1 x|
      then (1 : ℝ) else 0 := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (half_le_self (tildeAlpha_nonneg α Q₀ Q₁ w)) hs_nn)) (by positivity)

/-- Single-sample watermarked KL bound obtained by integrating `klDiv_watermarkPosteriorX_le_sharp`
against $\bar{Q}_\alpha$ via `watermarkSingleSample_map_swap_eq_compProd` and
`TauCeti.klDiv_compProd_right`. -/
lemma klDiv_watermarkSingleSample_paninski_le {k kW : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 4) (u : Fin (k / 2) → Bool) (j : Fin (k / 2)) (α : unitInterval)
    (Q₀ Q₁ : Simplex kW) (qhat : Simplex k) :
    klDiv (watermarkSingleSample (paninskiDist hk hδ0 (by linarith) u) α Q₀ Q₁ qhat)
        (watermarkSingleSample (paninskiDist hk hδ0 (by linarith) (hypercubeFlip u j))
          α Q₀ Q₁ qhat) ≤
      ENNReal.ofReal ((8 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2))) *
        ((α : ℝ) ^ 2 * (1 + (chiSqSimplex Q₁ (watermarkMarginal α Q₀ Q₁)).toReal) +
          ((α : ℝ) / 2) * ∑ x ∈ ({paninskiLeft j, paninskiRight j} : Finset (Fin k)),
            if 1 / (4 * (k : ℝ)) ≤ |qhat.1 x - (paninskiDist hk hδ0 (by linarith) u).1 x|
            then (1 : ℝ) else 0)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let p₀ := paninskiDist hk hδ0 (by linarith) u
  let p₁ := paninskiDist hk hδ0 (by linarith) (hypercubeFlip u j)
  let Qbar := watermarkMarginal α Q₀ Q₁
  let mkK := fun p ↦ Kernel.mk (fun w ↦ (watermarkPosteriorX p α Q₀ Q₁ qhat w).toMeasure)
    (measurable_of_countable _)
  have hκ₀ : IsMarkovKernel (mkK p₀) := ⟨fun _ ↦ by simp only [mkK, Kernel.coe_mk]; infer_instance⟩
  have hκ₁ : IsMarkovKernel (mkK p₁) := ⟨fun _ ↦ by simp only [mkK, Kernel.coe_mk]; infer_instance⟩
  rw [← klDiv_map_swap, watermarkSingleSample_map_swap_eq_compProd,
    watermarkSingleSample_map_swap_eq_compProd]
  change klDiv (Qbar.toMeasure ⊗ₘ mkK p₀) (Qbar.toMeasure ⊗ₘ mkK p₁) ≤ _
  rw [TauCeti.klDiv_compProd_right, lintegral_fintype]
  let C : ℝ := 8 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2))
  let D : ℝ := ∑ x ∈ ({paninskiLeft j, paninskiRight j} : Finset (Fin k)),
    if 1 / (4 * (k : ℝ)) ≤ |qhat.1 x - p₀.1 x| then (1 : ℝ) else 0
  have hden_pos : 0 < 9 / 16 - δ ^ 2 := by nlinarith
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hD_nn : 0 ≤ D := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hterm_nn : ∀ w, 0 ≤ C * (tildeAlpha α Q₀ Q₁ w ^ 2 + (tildeAlpha α Q₀ Q₁ w / 2) * D) :=
    fun w ↦ mul_nonneg hC_nn (add_nonneg (sq_nonneg _)
      (mul_nonneg (div_nonneg (tildeAlpha_nonneg α Q₀ Q₁ w) zero_le_two) hD_nn))
  calc ∑ w : Fin kW, klDiv (mkK p₀ w) (mkK p₁ w) * Qbar.toMeasure {w}
      ≤ ∑ w : Fin kW,
          ENNReal.ofReal (Qbar.1 w *
            (C * (tildeAlpha α Q₀ Q₁ w ^ 2 + (tildeAlpha α Q₀ Q₁ w / 2) * D))) := by
        refine Finset.sum_le_sum fun w _ ↦ ?_
        rw [Simplex.toMeasure_singleton, ENNReal.ofReal_mul (Qbar.2.nonneg w),
          mul_comm (ENNReal.ofReal (Qbar.1 w))]
        gcongr
        exact klDiv_watermarkPosteriorX_le_sharp hk hδ0 hδ1 u j α Q₀ Q₁ qhat w
    _ = ENNReal.ofReal (∑ w : Fin kW, Qbar.1 w *
          (C * (tildeAlpha α Q₀ Q₁ w ^ 2 + (tildeAlpha α Q₀ Q₁ w / 2) * D))) :=
        (ENNReal.ofReal_sum_of_nonneg fun w _ ↦ mul_nonneg (Qbar.2.nonneg w) (hterm_nn w)).symm
    _ = ENNReal.ofReal (C * ((α : ℝ) ^ 2 * (1 + (chiSqSimplex Q₁ Qbar).toReal) +
          ((α : ℝ) / 2) * D)) := by
        congr 1
        calc ∑ w : Fin kW, Qbar.1 w *
              (C * (tildeAlpha α Q₀ Q₁ w ^ 2 + (tildeAlpha α Q₀ Q₁ w / 2) * D))
            = C * ((∑ w : Fin kW, Qbar.1 w * tildeAlpha α Q₀ Q₁ w ^ 2) +
                (D / 2) * ∑ w : Fin kW, Qbar.1 w * tildeAlpha α Q₀ Q₁ w) := by
              have hexp : ∀ w : Fin kW, Qbar.1 w *
                  (C * (tildeAlpha α Q₀ Q₁ w ^ 2 + (tildeAlpha α Q₀ Q₁ w / 2) * D)) =
                  C * (Qbar.1 w * tildeAlpha α Q₀ Q₁ w ^ 2) +
                  C * ((D / 2) * (Qbar.1 w * tildeAlpha α Q₀ Q₁ w)) := fun w ↦ by ring
              simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
          _ = C * ((α : ℝ) ^ 2 * (1 + (chiSqSimplex Q₁ Qbar).toReal) + ((α : ℝ) / 2) * D) := by
              rw [sum_watermarkMarginal_mul_tildeAlpha_sq_all α Q₀ Q₁,
                sum_watermarkMarginal_mul_tildeAlpha α Q₀ Q₁]; ring

/-- Batch watermarked KL bound across `m` i.i.d. single-stage samples given previous estimate
`qhat`. -/
lemma klDiv_watermarkBatchMeasure_paninski_le {k kW : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 4) (u : Fin (k / 2) → Bool) (j : Fin (k / 2)) (m : ℕ) (α : unitInterval)
    (Q₀ Q₁ : Simplex kW) (qhat : Simplex k) :
    klDiv (watermarkBatchMeasure m (paninskiDist hk hδ0 (by linarith) u) α Q₀ Q₁ qhat)
        (watermarkBatchMeasure m (paninskiDist hk hδ0 (by linarith) (hypercubeFlip u j))
          α Q₀ Q₁ qhat) ≤
      ENNReal.ofReal ((8 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2))) *
        ((m : ℝ) * (α : ℝ) ^ 2 * (1 + (chiSqSimplex Q₁ (watermarkMarginal α Q₀ Q₁)).toReal) +
          ((m : ℝ) * (α : ℝ) / 2) *
            ∑ x ∈ ({paninskiLeft j, paninskiRight j} : Finset (Fin k)),
              if 1 / (4 * (k : ℝ)) ≤ |qhat.1 x - (paninskiDist hk hδ0 (by linarith) u).1 x|
              then (1 : ℝ) else 0)) := by
  let p₀ := paninskiDist hk hδ0 (by linarith) u
  let p₁ := paninskiDist hk hδ0 (by linarith) (hypercubeFlip u j)
  rw [watermarkBatchMeasure_def, watermarkBatchMeasure_def]
  calc klDiv ((Measure.pi fun _ : Fin m ↦ watermarkSingleSample p₀ α Q₀ Q₁ qhat).map _)
        ((Measure.pi fun _ : Fin m ↦ watermarkSingleSample p₁ α Q₀ Q₁ qhat).map _)
      ≤ klDiv (Measure.pi fun _ : Fin m ↦ watermarkSingleSample p₀ α Q₀ Q₁ qhat)
          (Measure.pi fun _ : Fin m ↦ watermarkSingleSample p₁ α Q₀ Q₁ qhat) :=
        klDiv_map_le _ _ (measurable_of_countable _)
    _ ≤ (m : ℝ≥0∞) * klDiv (watermarkSingleSample p₀ α Q₀ Q₁ qhat)
          (watermarkSingleSample p₁ α Q₀ Q₁ qhat) := klDiv_pi_const_le m _ _
    _ ≤ (m : ℝ≥0∞) * ENNReal.ofReal ((8 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2))) *
          ((α : ℝ) ^ 2 * (1 + (chiSqSimplex Q₁ (watermarkMarginal α Q₀ Q₁)).toReal) +
            ((α : ℝ) / 2) * ∑ x ∈ ({paninskiLeft j, paninskiRight j} : Finset (Fin k)),
              if 1 / (4 * (k : ℝ)) ≤ |qhat.1 x - p₀.1 x| then (1 : ℝ) else 0)) := by
        gcongr; exact klDiv_watermarkSingleSample_paninski_le hk hδ0 hδ1 u j α Q₀ Q₁ qhat
    _ = ENNReal.ofReal ((8 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2))) *
          ((m : ℝ) * (α : ℝ) ^ 2 * (1 + (chiSqSimplex Q₁ (watermarkMarginal α Q₀ Q₁)).toReal) +
            ((m : ℝ) * (α : ℝ) / 2) * ∑ x ∈ ({paninskiLeft j, paninskiRight j} : Finset (Fin k)),
              if 1 / (4 * (k : ℝ)) ≤ |qhat.1 x - p₀.1 x| then (1 : ℝ) else 0)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]
        congr 1; ring

private lemma klDiv_watermarkStage0Measure_paninski_le {k kW : ℕ} (hk : 2 ≤ k) [NeZero kW]
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) (u : Fin (k / 2) → Bool) (j : Fin (k / 2))
    (n0 : ℕ) :
    klDiv (watermarkStage0Measure (kW := kW) n0 (paninskiDist hk hδ0 (by linarith) u))
        (watermarkStage0Measure (kW := kW) n0
          (paninskiDist hk hδ0 (by linarith) (hypercubeFlip u j))) ≤
      ENNReal.ofReal ((8 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2))) * (n0 : ℝ)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hden_pos : 0 < 9 / 16 - δ ^ 2 := by nlinarith
  let p₀ := paninskiDist hk hδ0 (by linarith) u
  let p₁ := paninskiDist hk hδ0 (by linarith) (hypercubeFlip u j)
  rw [watermarkStage0Measure_def, watermarkStage0Measure_def, TauCeti.klDiv_prod_prod, klDiv_self,
    add_zero]
  have hkl1 : klDiv p₀.toMeasure p₁.toMeasure ≤
      ENNReal.ofReal (8 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2))) := by
    calc klDiv p₀.toMeasure p₁.toMeasure
        ≤ chiSqDiv p₀.toMeasure p₁.toMeasure := klDiv_le_chiSqDiv p₀.toMeasure p₁.toMeasure
      _ = chiSqSimplex p₀ p₁ := (chiSqSimplex_def p₀ p₁).symm
      _ = ENNReal.ofReal (8 * δ ^ 2 / ((k : ℝ) * (1 - δ ^ 2))) :=
          chiSqSimplex_paninski_eq hk hδ0 (by linarith) u j
      _ ≤ ENNReal.ofReal (8 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2))) := by
          refine ENNReal.ofReal_le_ofReal ?_
          exact div_le_div_of_nonneg_left (by positivity) (mul_pos hk0 hden_pos)
            (mul_le_mul_of_nonneg_left (by linarith) hk0.le)
  calc klDiv (Measure.pi fun _ : Fin n0 ↦ p₀.toMeasure)
          (Measure.pi fun _ : Fin n0 ↦ p₁.toMeasure)
      ≤ (n0 : ℝ≥0∞) * klDiv p₀.toMeasure p₁.toMeasure := klDiv_pi_const_le n0 _ _
    _ ≤ (n0 : ℝ≥0∞) * ENNReal.ofReal (8 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2))) := by gcongr
    _ = ENNReal.ofReal ((8 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2))) * (n0 : ℝ)) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n0), mul_comm]

private def prefixTrunc {U : ℕ → Type*} {i : ℕ}
    (u : (j : Fin (i + 2)) → U j.1) : (j : Fin (i + 1)) → U j.1 :=
  fun j ↦ u j.castSucc

@[fun_prop]
private lemma measurable_prefixTrunc {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)] (i : ℕ) :
    Measurable (prefixTrunc (U := U) (i := i)) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc

private lemma map_auxPrefix_succ_trunc {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (μU : Measure (∀ i, U i)) (i : ℕ) :
    (μU.map (auxPrefix (i + 1))).map (prefixTrunc (U := U) (i := i)) =
      μU.map (auxPrefix i) := by
  rw [Measure.map_map (measurable_prefixTrunc i) (measurable_auxPrefix (i + 1))]
  rfl

private lemma watermarkKernel_apply_eq_compProd {k kW : ℕ} [NeZero kW] (n : ℕ → ℕ)
    (α : ℕ → unitInterval) (Q₀ Q₁ : Simplex kW) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (μU : Measure (∀ i, U i)) [IsProbabilityMeasure μU]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (i : ℕ) (p : Simplex k) :
    watermarkKernel n α Q₀ Q₁ μU est hest i p =
      (μU.map (auxPrefix i)) ⊗ₘ
        ((watermarkDataKernel n α Q₀ Q₁ est hest i).comap
          (Prod.mk p) measurable_prodMk_left) := by
  rw [watermarkKernel_def]
  ext s hs
  rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]
  simp only [Kernel.const_apply, Kernel.comap_apply]

private lemma measurableSet_est_dev {k kW : ℕ} (n : ℕ → ℕ)
    {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (i : ℕ) (p : Simplex k) (x : Fin k) (ρ : ℝ) :
    MeasurableSet {uh : ((j : Fin (i + 1)) → U j.1) × WDataHist n k kW i |
      ρ ≤ |(est i uh.1 uh.2).1 x - p.1 x|} := by
  have hest' : Measurable (fun uh : ((j : Fin (i + 1)) → U j.1) × WDataHist n k kW i ↦
      est i uh.1 uh.2) := measurable_from_prod_countable_left (hest i)
  have hx : Measurable (fun uh : ((j : Fin (i + 1)) → U j.1) × WDataHist n k kW i ↦
      |(est i uh.1 uh.2).1 x - p.1 x|) :=
    continuous_abs.measurable.comp
      ((((measurable_pi_apply x).comp measurable_subtype_coe).comp hest').sub measurable_const)
  exact measurableSet_le measurable_const hx

private lemma watermarkStep_lintegral_le {k kW : ℕ} (hk : 2 ≤ k) [NeZero kW] (n : ℕ → ℕ)
    (α : ℕ → unitInterval) (Q₀ Q₁ : Simplex kW) {U : ℕ → Type*} [∀ i, MeasurableSpace (U i)]
    (μU : Measure (∀ i, U i)) [IsProbabilityMeasure μU]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 4) (u : Fin (k / 2) → Bool) (j : Fin (k / 2)) :
    let p₀ := paninskiDist hk hδ0 (by linarith) u
    let p₁ := paninskiDist hk hδ0 (by linarith) (hypercubeFlip u j)
    let C := 8 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2))
    let constStep := (n (t + 1) : ℝ) * (α (t + 1) : ℝ) ^ 2 *
      (1 + (chiSqSimplex Q₁ (watermarkMarginal (α (t + 1)) Q₀ Q₁)).toReal)
    (∫⁻ u', ∫⁻ h, klDiv
        (watermarkBatchMeasure (n (t + 1)) p₀ (α (t + 1)) Q₀ Q₁ (est t (prefixTrunc u') h))
        (watermarkBatchMeasure (n (t + 1)) p₁ (α (t + 1)) Q₀ Q₁ (est t (prefixTrunc u') h))
      ∂(watermarkDataKernel n α Q₀ Q₁ est hest t (p₀, prefixTrunc u'))
      ∂(μU.map (auxPrefix (t + 1)))) ≤
      ENNReal.ofReal (C * (constStep + (n (t + 1) : ℝ) * (α (t + 1) : ℝ) *
        watermarkMemTermG n α Q₀ Q₁ μU est hest (t + 1) (1 / (4 * (k : ℝ))))) := by
  intro p₀ p₁ C constStep
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hden_pos : 0 < 9 / 16 - δ ^ 2 := by nlinarith
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  have hconstStep_nn : 0 ≤ constStep := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    (add_nonneg zero_le_one ENNReal.toReal_nonneg)
  let memCoeff : ℝ := (n (t + 1) : ℝ) * (α (t + 1) : ℝ) / 2
  have hmemCoeff_nn : 0 ≤ memCoeff :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg _)) zero_le_two
  let κ₀ := (watermarkDataKernel n α Q₀ Q₁ est hest t).comap
    (Prod.mk p₀) measurable_prodMk_left
  let A : Fin k → Set (((r : Fin (t + 1)) → U r.1) × WDataHist n k kW t) := fun x ↦
    {uh | 1 / (4 * (k : ℝ)) ≤ |(est t uh.1 uh.2).1 x - p₀.1 x|}
  have hA : ∀ x, MeasurableSet (A x) := fun x ↦
    measurableSet_est_dev n est hest t p₀ x (1 / (4 * (k : ℝ)))
  let ind : Fin k → ((r : Fin (t + 1)) → U r.1) × WDataHist n k kW t → ℝ≥0∞ :=
    fun x ↦ (A x).indicator (fun _ ↦ 1)
  have hind_meas : ∀ x, Measurable (ind x) := fun x ↦ measurable_const.indicator (hA x)
  have hind_eq : ∀ x uh, ENNReal.ofReal (if 1 / (4 * (k : ℝ)) ≤ |(est t uh.1 uh.2).1 x - p₀.1 x|
      then (1 : ℝ) else 0) = ind x uh := fun x uh ↦ by
    by_cases hm : uh ∈ A x
    · simp only [ind, Set.indicator_of_mem hm]; split_ifs with h <;> [simp; exact False.elim (h hm)]
    · simp only [ind, Set.indicator_of_notMem hm]
      split_ifs with h <;> [exact False.elim (hm h); simp]
  have hpt : ∀ u_prev : (r : Fin (t + 1)) → U r.1,
      (∫⁻ h, klDiv (watermarkBatchMeasure (n (t + 1)) p₀ (α (t + 1)) Q₀ Q₁ (est t u_prev h))
          (watermarkBatchMeasure (n (t + 1)) p₁ (α (t + 1)) Q₀ Q₁ (est t u_prev h)) ∂(κ₀ u_prev)) ≤
        ENNReal.ofReal (C * constStep) + ENNReal.ofReal (C * memCoeff) *
          ((∫⁻ h, ind (paninskiLeft j) (u_prev, h) ∂(κ₀ u_prev)) +
            (∫⁻ h, ind (paninskiRight j) (u_prev, h) ∂(κ₀ u_prev))) := fun u_prev ↦ by
    have hstep : ∀ h : WDataHist n k kW t,
        klDiv (watermarkBatchMeasure (n (t + 1)) p₀ (α (t + 1)) Q₀ Q₁ (est t u_prev h))
            (watermarkBatchMeasure (n (t + 1)) p₁ (α (t + 1)) Q₀ Q₁ (est t u_prev h)) ≤
          ENNReal.ofReal (C * constStep) + ENNReal.ofReal (C * memCoeff) *
            (ind (paninskiLeft j) (u_prev, h) + ind (paninskiRight j) (u_prev, h)) := fun h ↦ by
      refine (klDiv_watermarkBatchMeasure_paninski_le hk hδ0 hδ1 u j (n (t + 1)) (α (t + 1)) Q₀ Q₁
        (est t u_prev h)).trans_eq ?_
      let dL : ℝ := if 1 / (4 * (k : ℝ)) ≤
        |(est t u_prev h).1 (paninskiLeft j) - p₀.1 (paninskiLeft j)| then 1 else 0
      let dR : ℝ := if 1 / (4 * (k : ℝ)) ≤
        |(est t u_prev h).1 (paninskiRight j) - p₀.1 (paninskiRight j)| then 1 else 0
      have hs0 : 0 ≤ dL := by dsimp only [dL]; split_ifs <;> norm_num
      have hs1 : 0 ≤ dR := by dsimp only [dR]; split_ifs <;> norm_num
      rw [Finset.sum_pair (paninskiLeft_ne_paninskiRight j j)]
      change ENNReal.ofReal (C * (constStep + memCoeff * (dL + dR))) = _
      rw [show C * (constStep + memCoeff * (dL + dR)) = C * constStep + C * memCoeff * (dL + dR)
          by ring, ENNReal.ofReal_add (mul_nonneg hC_nn hconstStep_nn)
          (mul_nonneg (mul_nonneg hC_nn hmemCoeff_nn) (add_nonneg hs0 hs1)),
        ENNReal.ofReal_mul (mul_nonneg hC_nn hmemCoeff_nn), ENNReal.ofReal_add hs0 hs1,
        hind_eq (paninskiLeft j) (u_prev, h), hind_eq (paninskiRight j) (u_prev, h)]
    have hm0 : Measurable (fun h ↦ ind (paninskiLeft j) (u_prev, h)) :=
      (hind_meas (paninskiLeft j)).comp measurable_prodMk_left
    have hm1 : Measurable (fun h ↦ ind (paninskiRight j) (u_prev, h)) :=
      (hind_meas (paninskiRight j)).comp measurable_prodMk_left
    have hm01 : Measurable (fun h ↦
        ind (paninskiLeft j) (u_prev, h) + ind (paninskiRight j) (u_prev, h)) := hm0.add hm1
    calc (∫⁻ h, klDiv _ _ ∂(κ₀ u_prev))
        ≤ ∫⁻ h, (ENNReal.ofReal (C * constStep) + ENNReal.ofReal (C * memCoeff) *
            (ind (paninskiLeft j) (u_prev, h) + ind (paninskiRight j) (u_prev, h))) ∂(κ₀ u_prev) :=
          lintegral_mono hstep
      _ = ENNReal.ofReal (C * constStep) + ENNReal.ofReal (C * memCoeff) *
            ((∫⁻ h, ind (paninskiLeft j) (u_prev, h) ∂(κ₀ u_prev)) +
              (∫⁻ h, ind (paninskiRight j) (u_prev, h) ∂(κ₀ u_prev))) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ hm01, lintegral_add_left hm0]
  have hmL : Measurable (fun u_prev ↦ ∫⁻ h, ind (paninskiLeft j) (u_prev, h) ∂(κ₀ u_prev)) := by
    have hunc : Measurable (Function.uncurry fun u_prev h ↦ ind (paninskiLeft j) (u_prev, h)) :=
      hind_meas (paninskiLeft j)
    exact hunc.lintegral_kernel_prod_right
  have hmR : Measurable (fun u_prev ↦ ∫⁻ h, ind (paninskiRight j) (u_prev, h) ∂(κ₀ u_prev)) := by
    have hunc : Measurable (Function.uncurry fun u_prev h ↦ ind (paninskiRight j) (u_prev, h)) :=
      hind_meas (paninskiRight j)
    exact hunc.lintegral_kernel_prod_right
  have hmLR : Measurable (fun u_prev ↦
      (∫⁻ h, ind (paninskiLeft j) (u_prev, h) ∂(κ₀ u_prev)) +
        (∫⁻ h, ind (paninskiRight j) (u_prev, h) ∂(κ₀ u_prev))) := hmL.add hmR
  have hmeas_sum : Measurable (fun u_prev ↦ ENNReal.ofReal (C * constStep) +
      ENNReal.ofReal (C * memCoeff) *
        ((∫⁻ h, ind (paninskiLeft j) (u_prev, h) ∂(κ₀ u_prev)) +
          (∫⁻ h, ind (paninskiRight j) (u_prev, h) ∂(κ₀ u_prev)))) :=
    measurable_const.add (measurable_const.mul hmLR)
  have hA_prob : ∀ x : Fin k,
      (∫⁻ u_prev, ∫⁻ h, ind x (u_prev, h) ∂(κ₀ u_prev) ∂(μU.map (auxPrefix t))) ≤
      ENNReal.ofReal (watermarkMemTermG n α Q₀ Q₁ μU est hest (t + 1) (1 / (4 * (k : ℝ)))) :=
    fun x ↦ by
    have hcomp : (∫⁻ u_prev, ∫⁻ h, ind x (u_prev, h) ∂(κ₀ u_prev) ∂(μU.map (auxPrefix t))) =
        ∫⁻ uh, ind x uh ∂(watermarkKernel n α Q₀ Q₁ μU est hest t p₀) := by
      rw [watermarkKernel_apply_eq_compProd]; exact (Measure.lintegral_compProd (hind_meas x)).symm
    rw [hcomp]; dsimp only [ind]
    rw [lintegral_indicator (hA x), setLIntegral_one, ← ofReal_measureReal (measure_ne_top _ (A x))]
    exact ENNReal.ofReal_le_ofReal
      (measureReal_le_watermarkMemTermG n α Q₀ Q₁ μU est hest t p₀ x (1 / (4 * (k : ℝ))))
  have hg_nn : 0 ≤ watermarkMemTermG n α Q₀ Q₁ μU est hest (t + 1) (1 / (4 * (k : ℝ))) :=
    watermarkMemTermG_nonneg n α Q₀ Q₁ μU est hest (t + 1) _
  calc (∫⁻ u', ∫⁻ h, klDiv _ _ ∂(κ₀ (prefixTrunc u')) ∂(μU.map (auxPrefix (t + 1))))
      ≤ ∫⁻ u', (ENNReal.ofReal (C * constStep) + ENNReal.ofReal (C * memCoeff) *
          ((∫⁻ h, ind (paninskiLeft j) (prefixTrunc u', h) ∂(κ₀ (prefixTrunc u'))) +
            (∫⁻ h, ind (paninskiRight j) (prefixTrunc u', h) ∂(κ₀ (prefixTrunc u')))))
          ∂(μU.map (auxPrefix (t + 1))) := lintegral_mono fun u' ↦ hpt (prefixTrunc u')
    _ = ∫⁻ u_prev, (ENNReal.ofReal (C * constStep) + ENNReal.ofReal (C * memCoeff) *
          ((∫⁻ h, ind (paninskiLeft j) (u_prev, h) ∂(κ₀ u_prev)) +
            (∫⁻ h, ind (paninskiRight j) (u_prev, h) ∂(κ₀ u_prev))))
          ∂(μU.map (auxPrefix t)) := by
        rw [← lintegral_map hmeas_sum (measurable_prefixTrunc t), map_auxPrefix_succ_trunc]
    _ = ENNReal.ofReal (C * constStep) + ENNReal.ofReal (C * memCoeff) *
          ((∫⁻ u_prev, ∫⁻ h, ind (paninskiLeft j) (u_prev, h) ∂(κ₀ u_prev)
              ∂(μU.map (auxPrefix t))) +
            (∫⁻ u_prev, ∫⁻ h, ind (paninskiRight j) (u_prev, h) ∂(κ₀ u_prev)
              ∂(μU.map (auxPrefix t)))) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ hmLR, lintegral_add_left hmL]
    _ ≤ ENNReal.ofReal (C * constStep) + ENNReal.ofReal (C * memCoeff) *
          (ENNReal.ofReal (watermarkMemTermG n α Q₀ Q₁ μU est hest (t + 1) (1 / (4 * (k : ℝ)))) +
            ENNReal.ofReal (watermarkMemTermG n α Q₀ Q₁ μU est hest (t + 1)
              (1 / (4 * (k : ℝ))))) := by gcongr <;> exact hA_prob _
    _ = ENNReal.ofReal (C * (constStep + (n (t + 1) : ℝ) * (α (t + 1) : ℝ) *
          watermarkMemTermG n α Q₀ Q₁ μU est hest (t + 1) (1 / (4 * (k : ℝ))))) := by
        rw [← ENNReal.ofReal_add hg_nn hg_nn, ← ENNReal.ofReal_mul (mul_nonneg hC_nn hmemCoeff_nn),
          ← ENNReal.ofReal_add (mul_nonneg hC_nn hconstStep_nn)
            (mul_nonneg (mul_nonneg hC_nn hmemCoeff_nn) (add_nonneg hg_nn hg_nn))]
        congr 1; dsimp only [memCoeff]; ring

/-- Multi-stage KL divergence upper bound along `watermarkKernel` on adjacent Paninski
distributions for `0 ≤ δ ≤ 1 / 4` and `(α 0 : ℝ) = 1`. -/
theorem klDiv_watermarkKernel_paninski_le {k kW : ℕ} (hk : 2 ≤ k) [NeZero kW] (n : ℕ → ℕ)
    (α : ℕ → unitInterval) (hα0 : (α 0 : ℝ) = 1) (Q₀ Q₁ : Simplex kW) {U : ℕ → Type*}
    [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i)) [IsProbabilityMeasure μU]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 4) (u : Fin (k / 2) → Bool) (j : Fin (k / 2)) :
    klDiv (watermarkKernel n α Q₀ Q₁ μU est hest t (paninskiDist hk hδ0 (by linarith) u))
        (watermarkKernel n α Q₀ Q₁ μU est hest t
          (paninskiDist hk hδ0 (by linarith) (hypercubeFlip u j))) ≤
      ENNReal.ofReal ((8 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2))) *
        ((∑ i ∈ Finset.range (t + 1), (n i : ℝ) * (α i : ℝ) ^ 2 *
          (1 + (chiSqSimplex Q₁ (watermarkMarginal (α i) Q₀ Q₁)).toReal)) +
          watermarkMemTermH n α Q₀ Q₁ μU est hest t (1 / (4 * (k : ℝ))))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hden_pos : 0 < 9 / 16 - δ ^ 2 := by nlinarith
  let p₀ := paninskiDist hk hδ0 (by linarith) u
  let p₁ := paninskiDist hk hδ0 (by linarith) (hypercubeFlip u j)
  let C : ℝ := 8 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2))
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  induction t with
  | zero =>
      have hm0 : watermarkMarginal (α 0) Q₀ Q₁ = Q₁ := Subtype.ext (funext fun w ↦ by
        rw [watermarkMarginal_apply, hα0]; ring)
      have hchi0 : chiSqSimplex Q₁ (watermarkMarginal (α 0) Q₀ Q₁) = 0 := by
        rw [hm0, chiSqSimplex_def, chiSqDiv_self]
      have hrhs : (∑ i ∈ Finset.range (0 + 1), (n i : ℝ) * (α i : ℝ) ^ 2 *
            (1 + (chiSqSimplex Q₁ (watermarkMarginal (α i) Q₀ Q₁)).toReal)) +
            watermarkMemTermH n α Q₀ Q₁ μU est hest 0 (1 / (4 * (k : ℝ))) = (n 0 : ℝ) := by
        simp [watermarkMemTermH_def, hchi0, hα0]
      rw [hrhs, watermarkKernel_apply_eq_compProd, watermarkKernel_apply_eq_compProd,
        TauCeti.klDiv_compProd_right]
      calc ∫⁻ u₀, klDiv (((watermarkDataKernel n α Q₀ Q₁ est hest 0).comap
                (Prod.mk p₀) measurable_prodMk_left) u₀)
              (((watermarkDataKernel n α Q₀ Q₁ est hest 0).comap
                (Prod.mk p₁) measurable_prodMk_left) u₀) ∂(μU.map (auxPrefix 0))
          ≤ ∫⁻ _u₀, ENNReal.ofReal (C * (n 0 : ℝ)) ∂(μU.map (auxPrefix 0)) := by
            refine lintegral_mono fun u₀ ↦ ?_
            simp only [Kernel.comap_apply, watermarkDataKernel_zero,
              klDiv_map_measurableEquiv (wHistZeroEquiv n k kW)]
            exact klDiv_watermarkStage0Measure_paninski_le hk hδ0 hδ1 u j (n 0)
        _ = ENNReal.ofReal (C * (n 0 : ℝ)) := by simp
  | succ t ih =>
      let κ₀ := (watermarkDataKernel n α Q₀ Q₁ est hest t).comap
        (Prod.mk p₀) measurable_prodMk_left
      let κ₁ := (watermarkDataKernel n α Q₀ Q₁ est hest t).comap
        (Prod.mk p₁) measurable_prodMk_left
      have hmeas_kl_prev : Measurable (fun u' ↦ klDiv (κ₀ u') (κ₁ u')) :=
        Kernel.measurable_klDiv κ₀ κ₁
      let S_prev : ℝ :=
        (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * (α i : ℝ) ^ 2 *
          (1 + (chiSqSimplex Q₁ (watermarkMarginal (α i) Q₀ Q₁)).toReal)) +
          watermarkMemTermH n α Q₀ Q₁ μU est hest t (1 / (4 * (k : ℝ)))
      let constStep : ℝ := (n (t + 1) : ℝ) * (α (t + 1) : ℝ) ^ 2 *
        (1 + (chiSqSimplex Q₁ (watermarkMarginal (α (t + 1)) Q₀ Q₁)).toReal)
      have hconstStep_nn : 0 ≤ constStep := by positivity
      have hS_nn : 0 ≤ S_prev := add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        (add_nonneg zero_le_one ENNReal.toReal_nonneg))
        (watermarkMemTermH_nonneg n α Q₀ Q₁ μU est hest t _)
      have hstep_nn : 0 ≤ constStep + (n (t + 1) : ℝ) * (α (t + 1) : ℝ) *
          watermarkMemTermG n α Q₀ Q₁ μU est hest (t + 1) (1 / (4 * (k : ℝ))) :=
        add_nonneg hconstStep_nn (mul_nonneg
          (mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg _))
          (watermarkMemTermG_nonneg n α Q₀ Q₁ μU est hest (t + 1) _))
      have hstep_split : ∀ u' : (r : Fin (t + 2)) → U r.1,
          klDiv (watermarkDataKernel n α Q₀ Q₁ est hest (t + 1) (p₀, u'))
              (watermarkDataKernel n α Q₀ Q₁ est hest (t + 1) (p₁, u')) =
            klDiv (κ₀ (prefixTrunc u')) (κ₁ (prefixTrunc u')) +
              ∫⁻ h, klDiv (watermarkBatchMeasure (n (t + 1)) p₀ (α (t + 1)) Q₀ Q₁
                    (est t (prefixTrunc u') h))
                  (watermarkBatchMeasure (n (t + 1)) p₁ (α (t + 1)) Q₀ Q₁
                    (est t (prefixTrunc u') h)) ∂(κ₀ (prefixTrunc u')) := fun u' ↦ by
        let mkStep := fun p ↦ Kernel.mk (fun h ↦ watermarkBatchMeasure (n (t + 1)) p (α (t + 1))
          Q₀ Q₁ (est t (prefixTrunc u') h)) (measurable_of_countable _)
        have hstep₀ : IsMarkovKernel (mkStep p₀) :=
          ⟨fun _ ↦ by simp only [mkStep, Kernel.coe_mk]; infer_instance⟩
        have hstep₁ : IsMarkovKernel (mkStep p₁) :=
          ⟨fun _ ↦ by simp only [mkStep, Kernel.coe_mk]; infer_instance⟩
        rw [watermarkDataKernel_succ, watermarkDataKernel_succ]
        change klDiv ((κ₀ (prefixTrunc u') ⊗ₘ mkStep p₀).map (wHistSuccEquiv n k kW t))
          ((κ₁ (prefixTrunc u') ⊗ₘ mkStep p₁).map (wHistSuccEquiv n k kW t)) = _
        rw [klDiv_map_measurableEquiv (wHistSuccEquiv n k kW t),
          TauCeti.klDiv_compProd_eq_add_lintegral]; rfl
      have hI1 : (∫⁻ u', klDiv (κ₀ (prefixTrunc u')) (κ₁ (prefixTrunc u'))
            ∂(μU.map (auxPrefix (t + 1)))) ≤ ENNReal.ofReal (C * S_prev) := by
        rw [← lintegral_map hmeas_kl_prev (measurable_prefixTrunc t), map_auxPrefix_succ_trunc]
        simpa only [watermarkKernel_apply_eq_compProd, TauCeti.klDiv_compProd_right] using ih
      rw [watermarkKernel_apply_eq_compProd, watermarkKernel_apply_eq_compProd,
        TauCeti.klDiv_compProd_right]
      calc ∫⁻ u', klDiv (((watermarkDataKernel n α Q₀ Q₁ est hest (t + 1)).comap
                (Prod.mk p₀) measurable_prodMk_left) u')
              (((watermarkDataKernel n α Q₀ Q₁ est hest (t + 1)).comap
                (Prod.mk p₁) measurable_prodMk_left) u') ∂(μU.map (auxPrefix (t + 1)))
          = (∫⁻ u', klDiv (κ₀ (prefixTrunc u')) (κ₁ (prefixTrunc u'))
                ∂(μU.map (auxPrefix (t + 1)))) +
              (∫⁻ u', ∫⁻ h, klDiv (watermarkBatchMeasure (n (t + 1)) p₀ (α (t + 1)) Q₀ Q₁
                    (est t (prefixTrunc u') h))
                  (watermarkBatchMeasure (n (t + 1)) p₁ (α (t + 1)) Q₀ Q₁
                    (est t (prefixTrunc u') h))
                ∂(κ₀ (prefixTrunc u')) ∂(μU.map (auxPrefix (t + 1)))) := by
            simp only [Kernel.comap_apply, hstep_split]
            exact lintegral_add_left (hmeas_kl_prev.comp (measurable_prefixTrunc t)) _
        _ ≤ ENNReal.ofReal (C * S_prev) + ENNReal.ofReal (C * (constStep +
              (n (t + 1) : ℝ) * (α (t + 1) : ℝ) *
                watermarkMemTermG n α Q₀ Q₁ μU est hest (t + 1) (1 / (4 * (k : ℝ))))) :=
            add_le_add hI1 (watermarkStep_lintegral_le hk n α Q₀ Q₁ μU est hest t hδ0 hδ1 u j)
        _ = ENNReal.ofReal (C * ((∑ i ∈ Finset.range (t + 1 + 1), (n i : ℝ) * (α i : ℝ) ^ 2 *
              (1 + (chiSqSimplex Q₁ (watermarkMarginal (α i) Q₀ Q₁)).toReal)) +
              watermarkMemTermH n α Q₀ Q₁ μU est hest (t + 1) (1 / (4 * (k : ℝ))))) := by
            rw [← ENNReal.ofReal_add (mul_nonneg hC_nn hS_nn) (mul_nonneg hC_nn hstep_nn)]
            congr 1
            rw [Finset.sum_range_succ, watermarkMemTermH_def,
              Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1)]
            dsimp only [S_prev, constStep]; rw [watermarkMemTermH_def]; ring

/-- Finiteness of the KL divergence along `watermarkKernel` on adjacent Paninski distributions
for `0 ≤ δ ≤ 1 / 4` and `(α 0 : ℝ) = 1`. -/
lemma klDiv_watermarkKernel_paninski_ne_top {k kW : ℕ} (hk : 2 ≤ k) [NeZero kW] (n : ℕ → ℕ)
    (α : ℕ → unitInterval) (hα0 : (α 0 : ℝ) = 1) (Q₀ Q₁ : Simplex kW) {U : ℕ → Type*}
    [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i)) [IsProbabilityMeasure μU]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 4) (u : Fin (k / 2) → Bool) (j : Fin (k / 2)) :
    klDiv (watermarkKernel n α Q₀ Q₁ μU est hest t (paninskiDist hk hδ0 (by linarith) u))
        (watermarkKernel n α Q₀ Q₁ μU est hest t
          (paninskiDist hk hδ0 (by linarith) (hypercubeFlip u j))) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (klDiv_watermarkKernel_paninski_le hk n α hα0 Q₀ Q₁ μU est hest t hδ0 hδ1 u j)

end WatermarkKLBound

/-! ### Theorem 1: Minimax lower bound with watermarking -/

section Theorem1

/-- Watermark-assisted minimax expected $\ell_2^2$ lower bound
$r_{t, k}^{(\mathrm{w})} \ge \frac{1}{512 \cdot S}$ whenever
$S = \sum_{i=0}^t n_i \alpha_i^2 (1 + \chi^2(Q_1 \Vert \bar{Q}_{\alpha_i})) +
h_t^{(\mathrm{w})}(1 / (4k)) \ge k / 4$ and $\alpha_0 = 1$, valid for all $k \ge 2$. -/
theorem watermark_minimaxRisk_lower_bound {k kW : ℕ} (hk : 2 ≤ k) [NeZero kW] (n : ℕ → ℕ)
    (α : ℕ → unitInterval) (hα0 : (α 0 : ℝ) = 1) (Q₀ Q₁ : Simplex kW) {U : ℕ → Type*}
    [∀ i, MeasurableSpace (U i)] (μU : Measure (∀ i, U i)) [IsProbabilityMeasure μU]
    (est : ∀ i, ((j : Fin (i + 1)) → U j.1) → WDataHist n k kW i → Simplex k)
    (hest : ∀ i h, Measurable (fun u ↦ est i u h)) (t : ℕ)
    (hS : (k : ℝ) / 4 ≤
      (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * (α i : ℝ) ^ 2 *
        (1 + (chiSqSimplex Q₁ (watermarkMarginal (α i) Q₀ Q₁)).toReal)) +
        watermarkMemTermH n α Q₀ Q₁ μU est hest t (1 / (4 * (k : ℝ)))) :
    ENNReal.ofReal ((1 / 512 : ℝ) /
        ((∑ i ∈ Finset.range (t + 1), (n i : ℝ) * (α i : ℝ) ^ 2 *
          (1 + (chiSqSimplex Q₁ (watermarkMarginal (α i) Q₀ Q₁)).toReal)) +
          watermarkMemTermH n α Q₀ Q₁ μU est hest t (1 / (4 * (k : ℝ))))) ≤
      watermarkMinimaxRisk n α Q₀ Q₁ μU est hest t := by
  let S : ℝ :=
    (∑ i ∈ Finset.range (t + 1), (n i : ℝ) * (α i : ℝ) ^ 2 *
      (1 + (chiSqSimplex Q₁ (watermarkMarginal (α i) Q₀ Q₁)).toReal)) +
      watermarkMemTermH n α Q₀ Q₁ μU est hest t (1 / (4 * (k : ℝ)))
  change ENNReal.ofReal ((1 / 512 : ℝ) / S) ≤ _
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < k := by linarith
  have hS_pos : 0 < S := by linarith
  let δ : ℝ := √((k : ℝ) / (64 * S))
  have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
  have hδ_sq : δ ^ 2 = (k : ℝ) / (64 * S) := Real.sq_sqrt (by positivity)
  have hδ1 : δ ≤ 1 / 4 := by
    have hsq : (k : ℝ) / (64 * S) ≤ (1 / 4) ^ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    calc δ = √((k : ℝ) / (64 * S)) := rfl
      _ ≤ √((1 / 4 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 1 / 4 := Real.sqrt_sq (by norm_num)
  have hkl_le : ∀ (j : Fin (k / 2)) (u : Fin (k / 2) → Bool), u j = false →
      klDiv (watermarkKernel n α Q₀ Q₁ μU est hest t (paninskiDist hk hδ0 (by linarith) u))
          (watermarkKernel n α Q₀ Q₁ μU est hest t
            (paninskiDist hk hδ0 (by linarith) (hypercubeFlip u j))) ≤
        ENNReal.ofReal (1 / 4) := fun j u _ ↦ by
    refine (klDiv_watermarkKernel_paninski_le hk n α hα0 Q₀ Q₁ μU est hest t hδ0 hδ1 u j).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hden_ge : 1 / 2 ≤ 9 / 16 - δ ^ 2 := by nlinarith
    calc (8 * δ ^ 2 / ((k : ℝ) * (9 / 16 - δ ^ 2))) * S
        ≤ (8 * δ ^ 2 / ((k : ℝ) * (1 / 2))) * S := by gcongr
      _ = 1 / 4 := by rw [hδ_sq]; field_simp [hk_pos.ne', hS_pos.ne']; ring
  have hlb := paninski_assouad_lower_bound_of_klDiv_le hk
    (watermarkKernel n α Q₀ Q₁ μU est hest t) hδ0 (by linarith) hkl_le
  rw [one_sub_div_two_rpow_half_eq_ofReal ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by norm_num), ← ENNReal.ofReal_mul (by positivity)] at hlb
  rw [watermarkMinimaxRisk_def]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hlb
  have hd_ge : (k : ℝ) / 3 ≤ ((k / 2 : ℕ) : ℝ) := by
    have : (k : ℝ) ≤ 3 * ((k / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ 3 * (k / 2))
    linarith
  have hsqrt_le : √((1 / 4 : ℝ) / 2) ≤ 1 / 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (1 / 4 : ℝ) / 2 ≤ (1 / 2) ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num))
  have hmax_ge : 1 / 2 ≤ max (1 - √((1 / 4 : ℝ) / 2)) 0 := le_trans (by linarith) (le_max_left _ _)
  calc (1 / 512 : ℝ) / S
      ≤ (1 / 384 : ℝ) / S := div_le_div_of_nonneg_right (by norm_num) hS_pos.le
    _ = ((k : ℝ) / 3 * (δ ^ 2 / (k : ℝ) ^ 2)) * (1 / 2) := by
        rw [hδ_sq]; field_simp [hk_pos.ne', hS_pos.ne']; ring
    _ ≤ (((k / 2 : ℕ) : ℝ) * (δ ^ 2 / (k : ℝ) ^ 2)) * max (1 - √((1 / 4 : ℝ) / 2)) 0 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hd_ge (by positivity)) hmax_ge
          (by norm_num) (by positivity)

/-- Non-vacuity witness for `watermark_minimaxRisk_lower_bound` on a genuine nontrivial
instance (`k = 2`, `kW = 2`, `n = 1`, `α 0 = 1`, `α 1 = 1/2`, distinct `Q₀, Q₁`), verifying that
the condition `k / 4 ≤ S` and the resulting strictly positive minimax risk lower bound are
simultaneously inhabited. -/
lemma exists_watermark_minimaxRisk_lower_bound_witness :
    let Q₀ : Simplex 2 :=
      ⟨binaryPrior (3 / 4 : ℝ), isProbDist_binaryPrior (by norm_num) (by norm_num)⟩
    let Q₁ : Simplex 2 :=
      ⟨binaryPrior (1 / 4 : ℝ), isProbDist_binaryPrior (by norm_num) (by norm_num)⟩
    let p₀ : Simplex 2 :=
      ⟨binaryPrior (1 / 2 : ℝ), isProbDist_binaryPrior (by norm_num) (by norm_num)⟩
    let α : ℕ → unitInterval := fun t ↦ if t = 0 then 1 else ⟨1 / 2, by norm_num, by norm_num⟩
    let n : ℕ → ℕ := fun _ ↦ 1
    let μU : Measure (∀ _ : ℕ, Unit) := Measure.dirac (fun _ ↦ ())
    let est : ∀ i, ((j : Fin (i + 1)) → Unit) → WDataHist n 2 2 i → Simplex 2 :=
      fun _ _ _ ↦ p₀
    let S : ℝ :=
      (∑ i ∈ Finset.range (1 + 1), (n i : ℝ) * (α i : ℝ) ^ 2 *
        (1 + (chiSqSimplex Q₁ (watermarkMarginal (α i) Q₀ Q₁)).toReal)) +
        watermarkMemTermH n α Q₀ Q₁ μU est (fun _ _ ↦ measurable_const) 1 (1 / (4 * (2 : ℝ)))
    0 < (1 / 512 : ℝ) / S ∧
      ENNReal.ofReal ((1 / 512 : ℝ) / S) ≤
        watermarkMinimaxRisk n α Q₀ Q₁ μU est (fun _ _ ↦ measurable_const) 1 := by
  intro Q₀ Q₁ p₀ α n μU est S
  have : IsProbabilityMeasure μU := by dsimp [μU]; infer_instance
  have hα0 : (α 0 : ℝ) = 1 := by simp [α]
  have hm0 : watermarkMarginal (α 0) Q₀ Q₁ = Q₁ :=
    Subtype.ext (funext fun w ↦ by rw [watermarkMarginal_apply, hα0]; ring)
  have hchi0 : (chiSqSimplex Q₁ (watermarkMarginal (α 0) Q₀ Q₁)).toReal = 0 := by
    rw [hm0, chiSqSimplex_def, chiSqDiv_self, ENNReal.toReal_zero]
  have hmem_nn := watermarkMemTermH_nonneg n α Q₀ Q₁ μU est (fun _ _ ↦ measurable_const) 1
    (1 / (4 * (2 : ℝ)))
  have hsum_ge : 1 ≤ ∑ i ∈ Finset.range (1 + 1), (n i : ℝ) * (α i : ℝ) ^ 2 *
      (1 + (chiSqSimplex Q₁ (watermarkMarginal (α i) Q₀ Q₁)).toReal) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have ht1 : 0 ≤ (n 1 : ℝ) * (α 1 : ℝ) ^ 2 *
        (1 + (chiSqSimplex Q₁ (watermarkMarginal (α 1) Q₀ Q₁)).toReal) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
        (add_nonneg zero_le_one ENNReal.toReal_nonneg)
    have h0 : (n 0 : ℝ) * (α 0 : ℝ) ^ 2 *
        (1 + (chiSqSimplex Q₁ (watermarkMarginal (α 0) Q₀ Q₁)).toReal) = 1 := by
      simp [n, hα0, hchi0]
    linarith
  have hS : (2 : ℝ) / 4 ≤ S := le_trans (by norm_num) (add_le_add hsum_ge hmem_nn)
  exact ⟨div_pos (by norm_num) (by linarith),
    watermark_minimaxRisk_lower_bound (by norm_num : 2 ≤ 2) n α hα0 Q₀ Q₁ μU est
      (fun _ _ ↦ measurable_const) 1 hS⟩

end Theorem1

end Papers.arxiv_2608_31091
