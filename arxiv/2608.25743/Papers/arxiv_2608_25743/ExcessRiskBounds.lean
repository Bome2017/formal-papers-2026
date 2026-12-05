module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, Vincent
   Molinero Römer, "Learning of deep neural network regression estimates using gradient descent
   with pruning", arXiv:2608.25743 (v1), https://arxiv.org/abs/2608.25743. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25743.Defs
public import Papers.arxiv_2608_25743.CoveringTheory
public import Papers.arxiv_2608_25743.CoveringNumbers
public import Papers.arxiv_2608_25743.RiskDecomposition
public import Papers.arxiv_2608_25743.RiskBounds
public import Papers.arxiv_2608_25743.ExcessRiskConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Papers.arxiv_2608_25743.PrunedDerivatives

/-!
# Joint Measurability of `truncatedEstimate` and Step 6 `E[T_{2,n}]` Risk Bounds

This module completes the excess-risk concentration pipeline for Kohler, Krzyżak, and
Molinero Römer (`arXiv:2608.25743v1`):

- Joint measurability of `innerBacktrack`, `gdIterate`, `alg2StopTime`, and `truncatedEstimate`
  (`continuous_gradient_prunedEmpiricalRisk`, `measurable_innerBacktrack`, `measurable_gdIterate`,
  `measurable_alg2StopTime`, `measurable_uncurry_truncatedEstimate`).
- Measurability of `deltaNeighborhood M δ` (`measurableSet_deltaNeighborhood`), uniform upper bound
  `riskTerm2 ≤ 12 * β^2` (`riskTerm2_le_twelve_mul_sq`), and layercake tail-integration bound
  (`integral_le_add_exp_of_tail_bound`).
- Step 6 bounds on `E[T_{2,n}]` for Theorem 1 (, `integral_riskTerm2_le_cube`) and
  Theorem 2 (, `integral_riskTerm2_le_manifold`) with explicit `n`-independent
  constants `cubeRiskTerm2Const`, `manifoldRiskTerm2Const` and thresholds `cubeRiskTerm2N0`,
  `manifoldRiskTerm2N0`.

## Source correspondence (`neurogradprun6.tex`, `arXiv:2608.25743v1`)

- Section 2: `measurable_uncurry_truncatedEstimate`.
- Section 5.4 (Step 6, lines 4350–4513): `integral_riskTerm2_le_cube`.
- Section 5.8 (Step 6, lines 5103–5317): `integral_riskTerm2_le_manifold`.

## Formalization Notes

None (uses the repaired `le15_of_sparse` from `CoveringNumbers.lean`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2608_25743

/-! ### Part 1: Joint Measurability of Algorithm 2 and `truncatedEstimate` -/

section JointMeasurability

private lemma measurable_natFind_dite {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (P : ℕ → α → Prop) (hP : ∀ k, MeasurableSet {x | P k x})
    (f : ℕ → α → γ) (hf : ∀ k, Measurable (f k))
    (g : α → γ) (hg : Measurable g) :
    Measurable fun x ↦ @dite _ (∃ k, P k x) (Classical.propDecidable _)
      (fun h ↦ f (@Nat.find _ (fun _ ↦ Classical.propDecidable _) h) x) (fun _ ↦ g x) := by
  intro s hs
  let φ : α → γ := fun x ↦ @dite _ (∃ k, P k x) (Classical.propDecidable _)
    (fun h ↦ f (@Nat.find _ (fun _ ↦ Classical.propDecidable _) h) x) (fun _ ↦ g x)
  let U : Set α := ⋃ k : ℕ, {x | P k x}
  let Q : ℕ → Set α := fun k ↦ {x | P k x} \ ⋃ j ∈ Finset.range k, {x | P j x}
  have hQ_meas : ∀ k, MeasurableSet (Q k) := fun k ↦
    (hP k).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hP j)
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hP
  have hpre : φ ⁻¹' s = (⋃ k : ℕ, Q k ∩ f k ⁻¹' s) ∪ (Uᶜ ∩ g ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro hxs
      by_cases hex : ∃ k, P k x
      · left
        let k := @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex
        refine ⟨k, ⟨@Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex, ?_⟩, ?_⟩
        · simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, not_exists]
          intro j hj hPj
          exact @Nat.find_min _ (fun _ ↦ Classical.propDecidable _) hex j hj hPj
        · simpa [φ, hex] using hxs
      · right
        refine ⟨by simpa [U] using hex, ?_⟩
        simpa [φ, hex] using hxs
    · rintro (⟨k, ⟨hxk, hxn⟩, hfs⟩ | ⟨hxU, hgs⟩)
      · have hex : ∃ m, P m x := ⟨k, hxk⟩
        let m := @Nat.find _ (fun _ ↦ Classical.propDecidable _) hex
        have hm_eq : m = k := by
          refine le_antisymm (@Nat.find_min' _ (fun _ ↦ Classical.propDecidable _) hex k hxk) ?_
          by_contra! hlt
          simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq, not_exists] at hxn
          exact hxn m hlt (@Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) hex)
        simpa [φ, hex, m, hm_eq] using hfs
      · have hnot : ¬ ∃ k, P k x := by simpa [U] using hxU
        simpa [φ, hnot] using hgs
  rw [hpre]
  exact (MeasurableSet.iUnion fun k ↦ (hQ_meas k).inter (hf k hs)).union
    (hU_meas.compl.inter (hg hs))

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have hf_i := hf i (Finset.mem_insert_self i s)
    have hf_s := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [show (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a from
      funext fun a ↦ Finset.sum_insert hi]
    exact hf_i.add hf_s

private lemma continuous_sigmoid : Continuous Real.sigmoid :=
  (NeuralNetwork.contDiff_sigmoid' (k := 0)).continuous

private lemma continuous_prunedEvalLayerNet {d L r_n : ℕ} (mask₀ : PruneMask L r_n)
    (l : ℕ) (i : Fin r_n) :
    Continuous (fun p : WeightVec d L r_n × EuclideanSpace ℝ (Fin d) ↦
      prunedEvalLayerNet mask₀ p.1 l i p.2) := by
  have hcont := (contDiff_evalLayerNet (d := d) (L := L) (r := r_n) l i).continuous
  exact hcont.comp ((pruneProjCLM mask₀).continuous.prodMap continuous_id)

private lemma continuous_prunedEvalNet {d L r_n : ℕ} (mask₀ : PruneMask L r_n) :
    Continuous (fun p : WeightVec d L r_n × EuclideanSpace ℝ (Fin d) ↦
      prunedEvalNet mask₀ p.1 p.2) := by
  have hcont := (contDiff_evalNet (d := d) (L := L) (r := r_n)).continuous
  exact hcont.comp ((pruneProjCLM mask₀).continuous.prodMap continuous_id)

private lemma continuous_prunedEmpiricalRisk {d L r_n n : ℕ} (mask₀ : PruneMask L r_n) :
    Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) × WeightVec d L r_n ↦
      prunedEmpiricalRisk mask₀ p.1 p.2.1 p.2.2) := by
  have heq : (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) × WeightVec d L r_n ↦
      prunedEmpiricalRisk mask₀ p.1 p.2.1 p.2.2) =
      fun p ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        (prunedEvalNet mask₀ p.2.2 (p.1 i) - p.2.1 i) ^ 2 := by
    ext p; exact prunedEmpiricalRisk_eq_sum mask₀ p.1 p.2.1 p.2.2
  rw [heq]
  refine continuous_const.mul (continuous_sum_finset Finset.univ _ fun i _ ↦ ?_)
  have h1 : Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ×
      WeightVec d L r_n ↦ prunedEvalNet mask₀ p.2.2 (p.1 i)) :=
    (continuous_prunedEvalNet mask₀).comp
      ((continuous_snd.comp continuous_snd).prodMk ((continuous_apply i).comp continuous_fst))
  exact (h1.sub ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).pow 2

private lemma continuous_weightCoord_prod {d L r_n : ℕ} (e : WeightIdx d L r_n) :
    Continuous (fun p : WeightVec d L r_n × EuclideanSpace ℝ (Fin d) ↦ p.1 e) :=
  (PiLp.continuous_apply 2 (fun _ : WeightIdx d L r_n ↦ ℝ) e).comp continuous_fst

private lemma continuous_spaceCoord_prod {d L r_n : ℕ} (j : Fin d) :
    Continuous (fun p : WeightVec d L r_n × EuclideanSpace ℝ (Fin d) ↦ p.2 j) :=
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_snd

private lemma continuous_deriv_sigmoid : Continuous (deriv Real.sigmoid) := by
  have heq : deriv Real.sigmoid = fun x ↦ x.sigmoid * (1 - x.sigmoid) := by
    ext x; exact Real.deriv_sigmoid_apply x
  rw [heq]
  exact continuous_sigmoid.mul (continuous_const.sub continuous_sigmoid)

private lemma continuous_layerPartial {d L r_n : ℕ} (mask₀ : PruneMask L r_n) :
    ∀ (l : ℕ), l ≤ L - 1 → ∀ (i : Fin r_n) (e : WeightIdx d L r_n),
      Continuous (fun p : WeightVec d L r_n × EuclideanSpace ℝ (Fin d) ↦
        layerPartial mask₀ p.1 p.2 l i e)
  | 0, _, i, e => by
    simp_rw [layerPartial_zero]
    have hpre : Continuous (fun p : WeightVec d L r_n × EuclideanSpace ℝ (Fin d) ↦
        preInput p.1 i p.2) :=
      (continuous_sum_finset Finset.univ _ fun j _ ↦
        (continuous_weightCoord_prod (.inputW i j)).mul (continuous_spaceCoord_prod j)).add
        (continuous_weightCoord_prod (.inputB i))
    refine (continuous_deriv_sigmoid.comp hpre).mul ?_
    cases e with
    | inputW i' j =>
      by_cases hi : i' = i
      · simpa [hi] using continuous_spaceCoord_prod (L := L) (r_n := r_n) j
      · simpa [hi] using continuous_const
    | inputB i' =>
      by_cases hi : i' = i <;> simpa [hi] using continuous_const
    | hiddenW _ _ _ | hiddenB _ _ | outputW _ => exact continuous_const
  | l + 1, hl_le, i, e => by
    have hl : l < L - 1 := by omega
    simp_rw [layerPartial_succ _ _ _ hl]
    have hpre : Continuous (fun p : WeightVec d L r_n × EuclideanSpace ℝ (Fin d) ↦
        preHidden mask₀ p.1 ⟨l, hl⟩ i p.2) :=
      (continuous_sum_finset (mask₀ ⟨l, hl⟩ i) _ fun k _ ↦
        (continuous_weightCoord_prod (.hiddenW ⟨l, hl⟩ i k)).mul
          (continuous_prunedEvalLayerNet mask₀ l k)).add
        (continuous_weightCoord_prod (.hiddenB ⟨l, hl⟩ i))
    have hdir : Continuous (fun p : WeightVec d L r_n × EuclideanSpace ℝ (Fin d) ↦
        layerDirectPartial mask₀ p.1 p.2 ⟨l, hl⟩ i e) := by
      cases e with
      | hiddenW l' i' k =>
        by_cases hcond : l' = ⟨l, hl⟩ ∧ i' = i ∧ k ∈ mask₀ ⟨l, hl⟩ i
        · refine (continuous_prunedEvalLayerNet mask₀ l k).congr fun p ↦ ?_
          change prunedEvalLayerNet mask₀ p.1 l k p.2 =
            if l' = ⟨l, hl⟩ ∧ i' = i ∧ k ∈ mask₀ ⟨l, hl⟩ i then
              prunedEvalLayerNet mask₀ p.1 l k p.2 else 0
          exact (ite_eq_left hcond).symm
        · refine (continuous_const (y := (0 : ℝ))).congr fun p ↦ ?_
          change (0 : ℝ) = if l' = ⟨l, hl⟩ ∧ i' = i ∧ k ∈ mask₀ ⟨l, hl⟩ i then
            prunedEvalLayerNet mask₀ p.1 l k p.2 else 0
          exact (ite_eq_right hcond).symm
      | hiddenB l' i' =>
        by_cases hcond : l' = ⟨l, hl⟩ ∧ i' = i
        · refine (continuous_const (y := (1 : ℝ))).congr fun p ↦ ?_
          change (1 : ℝ) = if l' = ⟨l, hl⟩ ∧ i' = i then 1 else 0
          exact (ite_eq_left hcond).symm
        · refine (continuous_const (y := (0 : ℝ))).congr fun p ↦ ?_
          change (0 : ℝ) = if l' = ⟨l, hl⟩ ∧ i' = i then 1 else 0
          exact (ite_eq_right hcond).symm
      | inputW _ _ | inputB _ | outputW _ => exact continuous_const
    have hsum : Continuous (fun p : WeightVec d L r_n × EuclideanSpace ℝ (Fin d) ↦
        ∑ k ∈ mask₀ ⟨l, hl⟩ i,
          p.1 (.hiddenW ⟨l, hl⟩ i k) * layerPartial mask₀ p.1 p.2 l k e) :=
      continuous_sum_finset (mask₀ ⟨l, hl⟩ i) _ fun k _ ↦
        (continuous_weightCoord_prod (.hiddenW ⟨l, hl⟩ i k)).mul
          (continuous_layerPartial mask₀ l (Nat.le_of_lt hl) k e)
    exact (continuous_deriv_sigmoid.comp hpre).mul (hdir.add hsum)

private lemma continuous_netPartial {d L r_n : ℕ} (hL : 1 ≤ L) (mask₀ : PruneMask L r_n)
    (e : WeightIdx d L r_n) :
    Continuous (fun p : WeightVec d L r_n × EuclideanSpace ℝ (Fin d) ↦
      netPartial mask₀ p.1 p.2 e) := by
  simp_rw [netPartial_eq_add hL]
  have h1 : Continuous (fun p : WeightVec d L r_n × EuclideanSpace ℝ (Fin d) ↦
      match e with
      | .outputW k => prunedEvalLayerNet mask₀ p.1 (L - 1) k p.2
      | _ => 0) := by
    cases e with
    | outputW k => exact continuous_prunedEvalLayerNet mask₀ (L - 1) k
    | inputW _ _ | inputB _ | hiddenW _ _ _ | hiddenB _ _ => exact continuous_const
  have h2 : Continuous (fun p : WeightVec d L r_n × EuclideanSpace ℝ (Fin d) ↦
      ∑ k : Fin r_n, p.1 (.outputW k) * layerPartial mask₀ p.1 p.2 (L - 1) k e) :=
    continuous_sum_finset Finset.univ _ fun k _ ↦
      (continuous_weightCoord_prod (.outputW k)).mul
        (continuous_layerPartial mask₀ (L - 1) le_rfl k e)
  exact h1.add h2

/-- Joint continuity of `(X, Y, w) ↦ gradient (prunedEmpiricalRisk mask₀ X Y) w` for fixed
`mask₀`. -/
theorem continuous_gradient_prunedEmpiricalRisk {d L r_n n : ℕ} (mask₀ : PruneMask L r_n) :
    Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) × WeightVec d L r_n ↦
      gradient (prunedEmpiricalRisk mask₀ p.1 p.2.1) p.2.2) := by
  by_cases hL : L = 0
  · have heq : (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) × WeightVec d L r_n ↦
        gradient (prunedEmpiricalRisk mask₀ p.1 p.2.1) p.2.2) = fun _ ↦ 0 := by
      ext p e
      have hconst : prunedEmpiricalRisk mask₀ p.1 p.2.1 =
          Function.const (WeightVec d L r_n) ((n : ℝ)⁻¹ * ∑ i : Fin n, (0 - p.2.1 i) ^ 2) := by
        ext w; simp [prunedEmpiricalRisk_eq_sum, prunedEvalNet_def, evalNet_def, hL]
      rw [hconst, gradient_const]
    rw [heq]; exact continuous_const
  · have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL
    have heq : (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) × WeightVec d L r_n ↦
        gradient (prunedEmpiricalRisk mask₀ p.1 p.2.1) p.2.2) =
        WithLp.toLp 2 ∘ fun p e ↦
          (n : ℝ)⁻¹ * ∑ s : Fin n,
            2 * (prunedEvalNet mask₀ p.2.2 (p.1 s) - p.2.1 s) *
              netPartial mask₀ p.2.2 (p.1 s) e := by
      ext p e
      exact gradient_prunedEmpiricalRisk_apply hL1 mask₀ p.1 p.2.1 p.2.2 e
    rw [heq]
    refine (PiLp.continuous_toLp 2 (fun _ : WeightIdx d L r_n ↦ ℝ)).comp
      (continuous_pi fun e ↦ continuous_const.mul
        (continuous_sum_finset Finset.univ _ fun s _ ↦ ?_))
    have hp_wx : Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ×
        WeightVec d L r_n ↦ (p.2.2, p.1 s)) :=
      (continuous_snd.comp continuous_snd).prodMk ((continuous_apply s).comp continuous_fst)
    have h1 : Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ×
        WeightVec d L r_n ↦ 2 * (prunedEvalNet mask₀ p.2.2 (p.1 s) - p.2.1 s)) :=
      continuous_const.mul (((continuous_prunedEvalNet mask₀).comp hp_wx).sub
        ((continuous_apply s).comp (continuous_fst.comp continuous_snd)))
    exact h1.mul ((continuous_netPartial hL1 mask₀ e).comp hp_wx)

private def innerCond {d L r_n n : ℕ} (mask₀ : PruneMask L r_n) (k : ℕ)
    (p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) × WeightVec d L r_n) : Prop :=
  armijoAccept mask₀ p.1 p.2.1 p.2.2 (dyadicStep n k) ∨ dyadicStep n k ≤ lambdaMin L r_n n

private lemma measurableSet_innerCond {d L r_n n : ℕ} (mask₀ : PruneMask L r_n) (k : ℕ) :
    MeasurableSet {p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) × WeightVec d L r_n |
      innerCond mask₀ k p} := by
  by_cases hc : dyadicStep n k ≤ lambdaMin L r_n n
  · have hset : {p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) × WeightVec d L r_n |
        innerCond mask₀ k p} = Set.univ := by
      ext p; simp [innerCond, hc]
    rw [hset]; exact MeasurableSet.univ
  · have hset : {p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) × WeightVec d L r_n |
        innerCond mask₀ k p} =
        {p | prunedEmpiricalRisk mask₀ p.1 p.2.1
            (p.2.2 - dyadicStep n k • gradient (prunedEmpiricalRisk mask₀ p.1 p.2.1) p.2.2) ≤
          prunedEmpiricalRisk mask₀ p.1 p.2.1 p.2.2 -
            (dyadicStep n k / 2) * ‖gradient (prunedEmpiricalRisk mask₀ p.1 p.2.1) p.2.2‖ ^ 2} := by
      ext p; simp [innerCond, armijoAccept_def, hc]
    rw [hset]
    have hgrad := continuous_gradient_prunedEmpiricalRisk (d := d) (L := L) (r_n := r_n) (n := n)
      mask₀
    have hrhs_cont : Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ×
        WeightVec d L r_n ↦ prunedEmpiricalRisk mask₀ p.1 p.2.1 p.2.2 -
          (dyadicStep n k / 2) * ‖gradient (prunedEmpiricalRisk mask₀ p.1 p.2.1) p.2.2‖ ^ 2) :=
      (continuous_prunedEmpiricalRisk mask₀).sub
        (Continuous.mul (continuous_const (y := dyadicStep n k / 2)) ((hgrad.norm).pow 2))
    have hstep : Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ×
        WeightVec d L r_n ↦ (p.1, p.2.1,
          p.2.2 - dyadicStep n k • gradient (prunedEmpiricalRisk mask₀ p.1 p.2.1) p.2.2)) :=
      continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).sub
          ((continuous_const (y := dyadicStep n k)).smul hgrad)))
    exact measurableSet_le ((continuous_prunedEmpiricalRisk mask₀).comp hstep).measurable
      hrhs_cont.measurable

private lemma measurable_innerBacktrack_fixed {d L r_n n : ℕ} (mask₀ : PruneMask L r_n) :
    Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) × WeightVec d L r_n ↦
      innerBacktrack mask₀ p.1 p.2.1 p.2.2) := by
  have heq : (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) × WeightVec d L r_n ↦
      innerBacktrack mask₀ p.1 p.2.1 p.2.2) =
      fun p ↦ @dite _ (∃ k : ℕ, innerCond mask₀ k p)
        (Classical.propDecidable _)
        (fun h ↦ dyadicStep n (@Nat.find _ (fun _ ↦ Classical.propDecidable _) h))
        (fun _ ↦ 0) := by
    ext p; exact innerBacktrack_def mask₀ p.1 p.2.1 p.2.2
  rw [heq]
  exact measurable_natFind_dite (innerCond mask₀) (measurableSet_innerCond mask₀)
    (fun k _ ↦ dyadicStep n k) (fun _ ↦ measurable_const) _ measurable_const

private lemma measurable_compose_pruneMask {Ω α γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace γ] {L r_n : ℕ}
    {mask : Ω → PruneMask L r_n} (hmask : Measurable mask)
    {g : Ω → α} (hg : Measurable g) (F : PruneMask L r_n → α → γ)
    (hF : ∀ m₀ : PruneMask L r_n, Measurable (F m₀)) :
    Measurable (fun ω ↦ F (mask ω) (g ω)) := by
  intro s hs
  have hpre : (fun ω ↦ F (mask ω) (g ω)) ⁻¹' s =
      ⋃ m₀ : PruneMask L r_n, (mask ⁻¹' {m₀}) ∩ (g ⁻¹' (F m₀ ⁻¹' s)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro hω; exact ⟨mask ω, rfl, hω⟩
    · rintro ⟨m₀, rfl, hω⟩; exact hω
  rw [hpre]
  exact MeasurableSet.iUnion fun m₀ ↦ (hmask (measurableSet_singleton m₀)).inter (hg (hF m₀ hs))

/-- Joint measurability of `innerBacktrack` when `mask`, `X`, `Y`, and `w` are measurable. -/
theorem measurable_innerBacktrack {Ω : Type*} [MeasurableSpace Ω] {d L r_n n : ℕ}
    {mask : Ω → PruneMask L r_n} (hmask : Measurable mask)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, Measurable (X i))
    {Y : Fin n → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    {w : Ω → WeightVec d L r_n} (hw : Measurable w) :
    Measurable (fun ω ↦ innerBacktrack (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω) (w ω)) :=
  measurable_compose_pruneMask hmask
    ((measurable_pi_iff.mpr hX).prodMk ((measurable_pi_iff.mpr hY).prodMk hw))
    (fun m₀ p ↦ innerBacktrack m₀ p.1 p.2.1 p.2.2) measurable_innerBacktrack_fixed

private lemma measurable_gdIterate_fixed {d L r_n n : ℕ} (mask₀ : PruneMask L r_n) :
    ∀ t : ℕ, Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ×
      WeightVec d L r_n ↦ gdIterate mask₀ p.1 p.2.1 p.2.2 t)
  | 0 => ((pruneProjCLM mask₀).continuous.comp (continuous_snd.comp continuous_snd)).measurable
  | t + 1 => by
    have heq : (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ×
        WeightVec d L r_n ↦ gdIterate mask₀ p.1 p.2.1 p.2.2 (t + 1)) =
        fun p ↦ gdIterate mask₀ p.1 p.2.1 p.2.2 t -
          innerBacktrack mask₀ p.1 p.2.1 (gdIterate mask₀ p.1 p.2.1 p.2.2 t) •
            gradient (prunedEmpiricalRisk mask₀ p.1 p.2.1)
              (gdIterate mask₀ p.1 p.2.1 p.2.2 t) :=
      funext fun p ↦ gdIterate_succ mask₀ p.1 p.2.1 p.2.2 t
    rw [heq]
    have hwt := measurable_gdIterate_fixed (d := d) (n := n) mask₀ t
    have htriple : Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ×
        WeightVec d L r_n ↦ (p.1, p.2.1, gdIterate mask₀ p.1 p.2.1 p.2.2 t)) :=
      measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk hwt)
    have hlam := (measurable_innerBacktrack_fixed (d := d) (n := n) mask₀).comp htriple
    have hgrad :=
      (continuous_gradient_prunedEmpiricalRisk (d := d) (n := n) mask₀).measurable.comp htriple
    have hres := hwt.sub (hlam.smul hgrad)
    exact hres

/-- Joint measurability of `gdIterate ... t` for each `t : ℕ`. -/
theorem measurable_gdIterate {Ω : Type*} [MeasurableSpace Ω] {d L r_n n : ℕ}
    {mask : Ω → PruneMask L r_n} (hmask : Measurable mask)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, Measurable (X i))
    {Y : Fin n → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    {w0 : Ω → WeightVec d L r_n} (hw0 : Measurable w0) (t : ℕ) :
    Measurable (fun ω ↦ gdIterate (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω) t) :=
  measurable_compose_pruneMask hmask
    ((measurable_pi_iff.mpr hX).prodMk ((measurable_pi_iff.mpr hY).prodMk hw0))
    (fun m₀ p ↦ gdIterate m₀ p.1 p.2.1 p.2.2 t)
    (fun m₀ ↦ measurable_gdIterate_fixed (d := d) (n := n) m₀ t)

private lemma measurable_alg2StepSize_fixed {d L r_n n : ℕ} (mask₀ : PruneMask L r_n) (s : ℕ) :
    Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) × WeightVec d L r_n ↦
      alg2StepSize mask₀ p.1 p.2.1 p.2.2 s) := by
  have heq : (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) × WeightVec d L r_n ↦
      alg2StepSize mask₀ p.1 p.2.1 p.2.2 s) =
      fun p ↦ innerBacktrack mask₀ p.1 p.2.1 (gdIterate mask₀ p.1 p.2.1 p.2.2 s) :=
    funext fun p ↦ alg2StepSize_def mask₀ p.1 p.2.1 p.2.2 s
  rw [heq]
  have hwt := measurable_gdIterate_fixed (d := d) (n := n) mask₀ s
  have htriple : Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ×
      WeightVec d L r_n ↦ (p.1, p.2.1, gdIterate mask₀ p.1 p.2.1 p.2.2 s)) :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk hwt)
  have hres := (measurable_innerBacktrack_fixed (d := d) (n := n) mask₀).comp htriple
  exact hres

private def stopCond {d L r_n n : ℕ} (mask₀ : PruneMask L r_n) (t : ℕ)
    (p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) × WeightVec d L r_n) : Prop :=
  1 ≤ t ∧ 1 ≤ ∑ s ∈ Finset.range t, alg2StepSize mask₀ p.1 p.2.1 p.2.2 s

private lemma measurableSet_stopCond {d L r_n n : ℕ} (mask₀ : PruneMask L r_n) (t : ℕ) :
    MeasurableSet {p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) × WeightVec d L r_n |
      stopCond mask₀ t p} := by
  by_cases ht : 1 ≤ t
  · have hsum_meas : Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ×
        WeightVec d L r_n ↦ ∑ s ∈ Finset.range t, alg2StepSize mask₀ p.1 p.2.1 p.2.2 s) :=
      Finset.measurable_sum (Finset.range t) fun s _ ↦ measurable_alg2StepSize_fixed mask₀ s
    have hset : {p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) × WeightVec d L r_n |
        stopCond mask₀ t p} =
        {p | 1 ≤ ∑ s ∈ Finset.range t, alg2StepSize mask₀ p.1 p.2.1 p.2.2 s} := by
      ext p; simp [stopCond, ht]
    rw [hset]
    exact measurableSet_le measurable_const hsum_meas
  · have hset : {p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) × WeightVec d L r_n |
        stopCond mask₀ t p} = ∅ := by
      ext p; simp [stopCond, ht]
    rw [hset]; exact MeasurableSet.empty

private lemma measurable_alg2StopTime_fixed {d L r_n n : ℕ} (mask₀ : PruneMask L r_n) :
    Measurable (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) × WeightVec d L r_n ↦
      alg2StopTime mask₀ p.1 p.2.1 p.2.2) := by
  have heq : (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) × WeightVec d L r_n ↦
      alg2StopTime mask₀ p.1 p.2.1 p.2.2) =
      fun p ↦ @dite _ (∃ t : ℕ, stopCond mask₀ t p)
        (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h)
        (fun _ ↦ 1) := by
    ext p; exact alg2StopTime_def mask₀ p.1 p.2.1 p.2.2
  rw [heq]
  exact measurable_natFind_dite (stopCond mask₀) (measurableSet_stopCond mask₀)
    (fun t _ ↦ t) (fun _ ↦ measurable_const) _ measurable_const

/-- Measurability of `alg2StopTime` when `mask`, `X`, `Y`, and `w0` are measurable. -/
theorem measurable_alg2StopTime {Ω : Type*} [MeasurableSpace Ω] {d L r_n n : ℕ}
    {mask : Ω → PruneMask L r_n} (hmask : Measurable mask)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, Measurable (X i))
    {Y : Fin n → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    {w0 : Ω → WeightVec d L r_n} (hw0 : Measurable w0) :
    Measurable (fun ω ↦ alg2StopTime (mask ω) (fun i ↦ X i ω) (fun i ↦ Y i ω) (w0 ω)) :=
  measurable_compose_pruneMask hmask
    ((measurable_pi_iff.mpr hX).prodMk ((measurable_pi_iff.mpr hY).prodMk hw0))
    (fun m₀ p ↦ alg2StopTime m₀ p.1 p.2.1 p.2.2) measurable_alg2StopTime_fixed

private lemma measurable_uncurry_truncatedEstimate_fixed {d L r_n n : ℕ} (β : ℝ)
    (mask₀ : PruneMask L r_n) :
    Measurable (fun q : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ×
        WeightVec d L r_n) × EuclideanSpace ℝ (Fin d) ↦
      truncatedEstimate β mask₀ q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  let wStop : (Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) × WeightVec d L r_n →
      WeightVec d L r_n :=
    fun p ↦ gdIterate mask₀ p.1 p.2.1 p.2.2 (alg2StopTime mask₀ p.1 p.2.1 p.2.2)
  have hwStop_meas : Measurable wStop := by
    intro s hs
    have hpre : wStop ⁻¹' s = ⋃ t : ℕ,
        ((fun p ↦ alg2StopTime mask₀ p.1 p.2.1 p.2.2) ⁻¹' {t}) ∩
          ((fun p ↦ gdIterate mask₀ p.1 p.2.1 p.2.2 t) ⁻¹' s) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · intro hp; exact ⟨alg2StopTime mask₀ p.1 p.2.1 p.2.2, rfl, hp⟩
      · rintro ⟨t, ht, hgd⟩; dsimp only [wStop]; rwa [ht]
    rw [hpre]
    exact MeasurableSet.iUnion fun t ↦
      ((measurable_alg2StopTime_fixed mask₀) (measurableSet_singleton t)).inter
        ((measurable_gdIterate_fixed mask₀ t) hs)
  have heval_cont : Continuous (fun r : WeightVec d L r_n × EuclideanSpace ℝ (Fin d) ↦
      trunc β (evalNet r.1 r.2)) :=
    (continuous_trunc β).comp (contDiff_evalNet (d := d) (L := L) (r := r_n)).continuous
  have heq : (fun q : ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → ℝ) ×
        WeightVec d L r_n) × EuclideanSpace ℝ (Fin d) ↦
      truncatedEstimate β mask₀ q.1.1 q.1.2.1 q.1.2.2 q.2) =
      (fun r : WeightVec d L r_n × EuclideanSpace ℝ (Fin d) ↦ trunc β (evalNet r.1 r.2)) ∘
        (fun q ↦ (wStop q.1, q.2)) := rfl
  rw [heq]
  exact heval_cont.measurable.comp ((hwStop_meas.comp measurable_fst).prodMk measurable_snd)

/-- Joint measurability `(ω, x) ↦ truncatedEstimate β (mask ω) (X · ω) (Y · ω) (w0 ω) x` when
`mask`, `X`, `Y`, and `w0` are measurable. -/
theorem measurable_uncurry_truncatedEstimate {Ω : Type*} [MeasurableSpace Ω] {d L r_n n : ℕ}
    (β : ℝ) {mask : Ω → PruneMask L r_n} (hmask : Measurable mask)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, Measurable (X i))
    {Y : Fin n → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    {w0 : Ω → WeightVec d L r_n} (hw0 : Measurable w0) :
    Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) ↦
      truncatedEstimate β (mask p.1) (fun i ↦ X i p.1) (fun i ↦ Y i p.1) (w0 p.1) p.2) :=
  measurable_compose_pruneMask (hmask.comp measurable_fst)
    ((((measurable_pi_iff.mpr hX).prodMk ((measurable_pi_iff.mpr hY).prodMk hw0)).comp
      measurable_fst).prodMk measurable_snd)
    (fun m₀ q ↦ truncatedEstimate β m₀ q.1.1 q.1.2.1 q.1.2.2 q.2)
    (measurable_uncurry_truncatedEstimate_fixed β)

end JointMeasurability

/-! ### Part 2: Layercake Tail Integration and Step 6 `E[riskTerm2]` Bounds -/

section RiskTerm2Bounds

/-- Measurability of `deltaNeighborhood M δ` when `M` is compact and nonempty. -/
theorem measurableSet_deltaNeighborhood {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    (hMc : IsCompact M) (hMne : M.Nonempty) (δ : ℝ) :
    MeasurableSet (deltaNeighborhood M δ) := by
  rw [deltaNeighborhood_eq_infDist hMc hMne δ]
  exact measurableSet_le (Metric.continuous_infDist_pt M).measurable measurable_const

private lemma deltaNeighborhood_mono {d : ℕ} {M : Set (EuclideanSpace ℝ (Fin d))}
    {δ₁ δ₂ : ℝ} (hδ : δ₁ ≤ δ₂) : deltaNeighborhood M δ₁ ⊆ deltaNeighborhood M δ₂ := by
  rintro x ⟨y, hyM, hxy⟩; exact ⟨y, hyM, hxy.trans hδ⟩

/-- Uniform pointwise bound `riskTerm2 ≤ 12 * β^2` whenever `|mn ω ·| ≤ β`. -/
theorem riskTerm2_le_twelve_mul_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d n : ℕ} {X0 : Ω → EuclideanSpace ℝ (Fin d)} (hX0 : Measurable X0)
    {Y0 : Ω → ℝ} {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    {β : ℝ} (hβ : 0 ≤ β) {mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ} {ω : Ω}
    (hmn_meas : Measurable (mn ω)) (hmn_bd : ∀ x, |mn ω x| ≤ β) :
    riskTerm2 μ X0 Y0 X Y β mn ω ≤ 12 * β ^ 2 := by
  rw [riskTerm2_def]
  have _ : IsProbabilityMeasure (μ.map X0) :=
    ⟨by rw [Measure.map_apply hX0 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hsq_bd : ∀ x, (mn ω x - mTrunc μ X0 Y0 β x) ^ 2 ≤ 4 * β ^ 2 := fun x ↦ by
    rw [← sq_abs]
    have hdiff : |mn ω x - mTrunc μ X0 Y0 β x| ≤ 2 * β :=
      (abs_sub _ _).trans (by linarith [hmn_bd x, abs_mTrunc_le μ X0 Y0 hβ x])
    exact (pow_le_pow_left₀ (abs_nonneg _) hdiff 2).trans_eq (by ring)
  have hmn_sq : Integrable (fun x ↦ (mn ω x - mTrunc μ X0 Y0 β x) ^ 2) (μ.map X0) :=
    Integrable.of_bound
      ((hmn_meas.sub (measurable_mTrunc μ X0 Y0 β)).pow_const 2).aestronglyMeasurable
      (4 * β ^ 2)
      (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_bd x)
  have hpop_le : ∫ x, (mn ω x - mTrunc μ X0 Y0 β x) ^ 2 ∂(μ.map X0) ≤ 4 * β ^ 2 :=
    (integral_mono hmn_sq (integrable_const _) hsq_bd).trans_eq (by simp)
  have hemp_ge : -8 * β ^ 2 ≤ 2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
      ((mn ω (X i ω) - trunc β (Y i ω)) ^ 2 -
        (mTrunc μ X0 Y0 β (X i ω) - trunc β (Y i ω)) ^ 2) := by
    have hterm : ∀ i : Fin n, -(4 * β ^ 2) ≤
        (mn ω (X i ω) - trunc β (Y i ω)) ^ 2 -
          (mTrunc μ X0 Y0 β (X i ω) - trunc β (Y i ω)) ^ 2 := fun i ↦ by
      have hdiff : |mTrunc μ X0 Y0 β (X i ω) - trunc β (Y i ω)| ≤ 2 * β :=
        (abs_sub _ _).trans
          (by linarith [abs_mTrunc_le μ X0 Y0 hβ (X i ω), abs_trunc_le hβ (Y i ω)])
      have h1 : (mTrunc μ X0 Y0 β (X i ω) - trunc β (Y i ω)) ^ 2 ≤ 4 * β ^ 2 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hdiff 2).trans_eq (by ring)
      linarith [sq_nonneg (mn ω (X i ω) - trunc β (Y i ω))]
    have hsum : -((n : ℝ) * (4 * β ^ 2)) ≤ ∑ i : Fin n,
        ((mn ω (X i ω) - trunc β (Y i ω)) ^ 2 -
          (mTrunc μ X0 Y0 β (X i ω) - trunc β (Y i ω)) ^ 2) :=
      (by simp : -((n : ℝ) * (4 * β ^ 2)) = ∑ _ : Fin n, -(4 * β ^ 2)).trans_le
        (Finset.sum_le_sum fun i _ ↦ hterm i)
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * (n : ℝ)⁻¹)
    cases n with
    | zero => simp at hmul ⊢; linarith [sq_nonneg β]
    | succ m =>
      have hn_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hleft : 2 * ((m + 1 : ℕ) : ℝ)⁻¹ * (-(((m + 1 : ℕ) : ℝ) * (4 * β ^ 2))) = -8 * β ^ 2 := by
        field_simp [hn_ne]; ring
      linarith
  have hbr : (∫ x, (mn ω x - mTrunc μ X0 Y0 β x) ^ 2 ∂(μ.map X0)) -
      2 * (n : ℝ)⁻¹ * ∑ i : Fin n, ((mn ω (X i ω) - trunc β (Y i ω)) ^ 2 -
        (mTrunc μ X0 Y0 β (X i ω) - trunc β (Y i ω)) ^ 2) ≤ 12 * β ^ 2 := by linarith
  have hind_nn : 0 ≤ (goodSampleEvent Y β).indicator (fun _ ↦ (1 : ℝ)) ω :=
    indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hind_le : (goodSampleEvent Y β).indicator (fun _ ↦ (1 : ℝ)) ω ≤ 1 := by
    by_cases hω : ω ∈ goodSampleEvent Y β <;> simp [hω]
  exact (mul_le_mul_of_nonneg_right hbr hind_nn).trans
    ((mul_le_mul_of_nonneg_left hind_le (by positivity)).trans_eq (mul_one _))

/-- Layercake expectation bound from an exponential tail bound above threshold `ε ≥ 0`. -/
theorem integral_le_add_exp_of_tail_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZ : Integrable Z μ) {ε A_tail c_tail : ℝ}
    (hε : 0 ≤ ε) (hA : 0 ≤ A_tail) (hc : 0 < c_tail)
    (htail : ∀ u, ε < u → μ.real {ω | u < Z ω} ≤ A_tail * Real.exp (-c_tail * u)) :
    ∫ ω, Z ω ∂μ ≤ ε + (A_tail / c_tail) * Real.exp (-c_tail * ε) := by
  let Zpos : Ω → ℝ := fun ω ↦ max (Z ω) 0
  have hZpos_int : Integrable Zpos μ := hZ.sup (integrable_const (0 : ℝ))
  have hle_pos := integral_mono hZ hZpos_int fun ω ↦ le_max_left (Z ω) 0
  have hlayer :=
    hZpos_int.integral_eq_integral_meas_lt (Eventually.of_forall fun ω ↦ le_max_right _ _)
  let g : ℝ → ℝ := fun t ↦ μ.real {ω | t < Z ω}
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), μ.real {ω | t < Zpos ω} =
      ∫ t in Set.Ioi (0 : ℝ), g t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    congr 1; ext ω; simp only [Set.mem_ofPred_eq, Zpos, lt_max_iff, Set.mem_Ioi.mp ht |>.not_gt,
      or_false]
  have hg_meas : Measurable g :=
    Antitone.measurable fun _ _ hst ↦
      measureReal_mono (fun _ hω ↦ hst.trans_lt hω) (measure_ne_top _ _)
  have hg_ioc : IntegrableOn g (Set.Ioc 0 ε) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq (by simp))
  let G : ℝ → ℝ := fun t ↦ (A_tail / c_tail) * Real.exp (-c_tail * t)
  have hG_deriv : ∀ t ∈ Set.Ici ε, HasDerivAt G (-A_tail * Real.exp (-c_tail * t)) t := fun t _ ↦ by
    have hm : HasDerivAt (fun s : ℝ ↦ -c_tail * s) (-c_tail) t := by
      simpa using (hasDerivAt_id t).const_mul (-c_tail)
    exact ((hm.exp).const_mul (A_tail / c_tail)).congr_deriv (by field_simp [hc.ne'])
  have hG_nonpos : ∀ t ∈ Set.Ioi ε, -A_tail * Real.exp (-c_tail * t) ≤ 0 := fun t _ ↦ by
    have := (Real.exp_pos (-c_tail * t)).le; nlinarith
  have hG_tend : Tendsto G atTop (𝓝 0) := by
    simpa [G] using (tendsto_const_nhds (x := A_tail / c_tail)).mul
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id))
  have hexp_int : IntegrableOn (fun t ↦ A_tail * Real.exp (-c_tail * t)) (Set.Ioi ε) := by
    simpa [neg_mul] using (integrableOn_Ioi_deriv_of_nonpos' hG_deriv hG_nonpos hG_tend).neg
  have hexp_val : ∫ t in Set.Ioi ε, A_tail * Real.exp (-c_tail * t) =
      (A_tail / c_tail) * Real.exp (-c_tail * ε) := by
    have hneg := integral_Ioi_of_hasDerivAt_of_nonpos' hG_deriv hG_nonpos hG_tend
    rw [show (fun t ↦ -A_tail * Real.exp (-c_tail * t)) =
      fun t ↦ -(A_tail * Real.exp (-c_tail * t)) from by ext t; ring, integral_neg] at hneg
    dsimp only [G] at hneg; linarith
  have hg_ioi : IntegrableOn g (Set.Ioi ε) := hexp_int.mono' hg_meas.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_of_nonneg measureReal_nonneg]; exact htail t ht)
  have hint_split : ∫ t in Set.Ioi (0 : ℝ), g t =
      (∫ t in Set.Ioc 0 ε, g t) + ∫ t in Set.Ioi ε, g t := by
    rw [(Set.Ioc_union_Ioi_eq_Ioi hε).symm]
    exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hg_ioc hg_ioi
  have hpart1 : ∫ t in Set.Ioc (0 : ℝ) ε, g t ≤ ε :=
    (integral_mono hg_ioc (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)) fun t ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq (by simp)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le hε, sub_zero])
  have hpart2 : ∫ t in Set.Ioi ε, g t ≤ (A_tail / c_tail) * Real.exp (-c_tail * ε) :=
    (integral_mono_ae hg_ioi hexp_int
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact htail t ht)).trans_eq
      hexp_val
  linarith [hle_pos, hlayer, hcongr, hint_split]

private lemma log_le_four_mul_rpow_quarter {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have hx4 : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx _
  have hlog : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hx4
  rw [Real.log_rpow hx] at hlog
  linarith

private lemma mul_log_sq_le_of_rpow_half_ge {K x : ℝ} (hx : 1 ≤ x) (hK : 0 ≤ K)
    (hge : 16 * K ≤ x ^ (1 / 2 : ℝ)) : K * (Real.log x) ^ 2 ≤ x := by
  have hx_pos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlog_le := log_le_four_mul_rpow_quarter hx_pos
  have hsq : (Real.log x) ^ 2 ≤ 16 * x ^ (1 / 2 : ℝ) := by
    calc (Real.log x) ^ 2 ≤ (4 * x ^ (1 / 4 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hlog_nn hlog_le 2
      _ = 16 * (x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) := by ring
      _ = 16 * x ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
  have hxx : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
    rw [← Real.rpow_add hx_pos]; norm_num
  calc K * (Real.log x) ^ 2
      ≤ K * (16 * x ^ (1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hsq hK
    _ = (16 * K) * x ^ (1 / 2 : ℝ) := by ring
    _ ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hge (Real.rpow_nonneg hx_pos.le _)
    _ = x := hxx

private lemma rpow_half_ge_of_nat_ge {M : ℝ} (hM : 0 ≤ M) {n : ℕ}
    (hn : Nat.ceil (M ^ 2) ≤ n) : M ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
  have hsq : M ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hr := Real.rpow_le_rpow (sq_nonneg M) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM] at hr
  simpa using hr

private lemma log_ge_of_nat_ge_ceil_exp {a : ℝ} {n : ℕ} (_ha : 0 ≤ a)
    (hn : max 1 (Nat.ceil (Real.exp a)) ≤ n) : a ≤ Real.log (n : ℝ) := by
  have h2 : Real.exp a ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 (Nat.ceil (Real.exp a))).trans hn)
  have hlog := Real.log_le_log (Real.exp_pos a) h2
  rwa [Real.log_exp] at hlog

private lemma one_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have hexp : Real.exp 1 ≤ (n : ℝ) := (Real.exp_one_lt_three.le).trans (by exact_mod_cast hn)
  have hlog := Real.log_le_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at hlog

private lemma delta_bounds_of_rpow_ge {n r_n : ℕ} {β u C_bd c1 C_C C_r c5 : ℝ}
    (hn1 : 1 ≤ n) (hβ1 : 1 ≤ β) (hβ_eq : β = c1 * Real.log (n : ℝ))
    (hc1 : 0 < c1) (_hc5 : 0 ≤ c5) (hu : (n : ℝ)⁻¹ ≤ u)
    (hC_le : C_bd ≤ C_C * (r_n : ℝ) * Real.log (n : ℝ))
    (hrn_le : (r_n : ℝ) ≤ C_r * (n : ℝ) ^ c5)
    (hhalf_CC : 16 * (80 * c1 * max C_C 1 * max C_r 1) ≤ (n : ℝ) ^ (1 / 2 : ℝ))
    (hhalf_base : 16 * (960 * Real.exp 1 * c1 ^ 2) ≤ (n : ℝ) ^ (1 / 2 : ℝ)) :
    let δ := min (u / (80 * β)) 1
    0 < δ ∧ δ ≤ 1 ∧ C_bd / δ ≤ (n : ℝ) ^ (c5 + 2) ∧ 12 * Real.exp 1 * β / δ ≤ (n : ℝ) ^ 2 := by
  intro δ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
  have h80_ge : (80 * β * (n : ℝ))⁻¹ ≤ u / (80 * β) := by
    rw [mul_inv, mul_comm (80 * β)⁻¹, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hu (by positivity)
  have h80_le1 : (80 * β * (n : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have hδ_lo : (80 * β * (n : ℝ))⁻¹ ≤ δ := le_min h80_ge h80_le1
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδ_inv : δ⁻¹ ≤ 80 * β * (n : ℝ) := by
    rwa [inv_le_comm₀ hδ_pos (by positivity)]
  have hC_div : C_bd / δ ≤ (n : ℝ) ^ (c5 + 2) := by
    have hrn' : (r_n : ℝ) ≤ max C_r 1 * (n : ℝ) ^ c5 :=
      hrn_le.trans (mul_le_mul_of_nonneg_right (le_max_left C_r 1) (Real.rpow_nonneg hn_pos.le _))
    have hC_bd' : C_bd ≤ max C_C 1 * (max C_r 1 * (n : ℝ) ^ c5) * Real.log (n : ℝ) :=
      hC_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left C_C 1) hrn'
        (Nat.cast_nonneg r_n) (by positivity)) hlog_nn)
    have hC_step : C_bd / δ ≤
        (80 * c1 * max C_C 1 * max C_r 1) * (Real.log (n : ℝ)) ^ 2 * (n : ℝ) ^ (c5 + 1) := by
      calc C_bd / δ = C_bd * δ⁻¹ := div_eq_mul_inv _ _
        _ ≤ (max C_C 1 * (max C_r 1 * (n : ℝ) ^ c5) * Real.log (n : ℝ)) *
              (80 * β * (n : ℝ)) := mul_le_mul hC_bd' hδ_inv (by positivity) (by positivity)
        _ = (80 * c1 * max C_C 1 * max C_r 1) * (Real.log (n : ℝ)) ^ 2 *
              (n : ℝ) ^ c5 * (n : ℝ) := by rw [hβ_eq]; ring
        _ = (80 * c1 * max C_C 1 * max C_r 1) * (Real.log (n : ℝ)) ^ 2 *
              (n : ℝ) ^ (c5 + 1) := by rw [Real.rpow_add hn_pos, Real.rpow_one]; ring
    have hlog_n := mul_log_sq_le_of_rpow_half_ge hn_ge1 (by positivity) hhalf_CC
    calc C_bd / δ
        ≤ ((80 * c1 * max C_C 1 * max C_r 1) * (Real.log (n : ℝ)) ^ 2) *
            (n : ℝ) ^ (c5 + 1) := by linarith
      _ ≤ (n : ℝ) * (n : ℝ) ^ (c5 + 1) :=
          mul_le_mul_of_nonneg_right hlog_n (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (c5 + 2) := by
          rw [mul_comm, ← Real.rpow_add_one hn_pos.ne']; ring_nf
  have hbase_le : 12 * Real.exp 1 * β / δ ≤ (n : ℝ) ^ 2 := by
    have hlog_n := mul_log_sq_le_of_rpow_half_ge hn_ge1 (by positivity) hhalf_base
    calc 12 * Real.exp 1 * β / δ = 12 * Real.exp 1 * β * δ⁻¹ := div_eq_mul_inv _ _
      _ ≤ 12 * Real.exp 1 * β * (80 * β * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hδ_inv (by positivity)
      _ = ((960 * Real.exp 1 * c1 ^ 2) * (Real.log (n : ℝ)) ^ 2) * (n : ℝ) := by
          rw [hβ_eq]; ring
      _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hlog_n hn_pos.le
      _ = (n : ℝ) ^ 2 := (sq (n : ℝ)).symm
  exact ⟨hδ_pos, hδ1, hC_div, hbase_le⟩

private lemma rpow_div_k_le_exp {n m k : ℕ} {C_bd δ c5 : ℝ} (hn1 : 1 ≤ n) (hk : 1 ≤ k)
    (hC_div : C_bd / δ ≤ (n : ℝ) ^ (c5 + 2)) (hδ : 0 < δ) (hC_nn : 0 ≤ C_bd)
    (hk_lo : (c5 + 2) * Real.log (n : ℝ) ≤ (k : ℝ)) :
    (C_bd / δ) ^ ((m : ℝ) / k) ≤ Real.exp (m : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 : (C_bd / δ) ^ ((m : ℝ) / k) ≤ ((n : ℝ) ^ (c5 + 2)) ^ ((m : ℝ) / k) :=
    Real.rpow_le_rpow (div_nonneg hC_nn hδ.le) hC_div (by positivity)
  have h2 : ((n : ℝ) ^ (c5 + 2)) ^ ((m : ℝ) / k) =
      Real.exp (((c5 + 2) * Real.log (n : ℝ)) * ((m : ℝ) / k)) := by
    rw [← Real.rpow_mul hn_pos.le, Real.rpow_def_of_pos hn_pos]; ring_nf
  have h3 : ((c5 + 2) * Real.log (n : ℝ)) * ((m : ℝ) / k) ≤ (m : ℝ) := by
    calc ((c5 + 2) * Real.log (n : ℝ)) * ((m : ℝ) / k)
        ≤ (k : ℝ) * ((m : ℝ) / k) := mul_le_mul_of_nonneg_right hk_lo (by positivity)
      _ = (m : ℝ) := by field_simp [hk_pos.ne']
  exact h1.trans (h2 ▸ Real.exp_le_exp.mpr h3)

private lemma rpow_A_bd_le {n dEff : ℕ} {A_bd C_A p : ℝ} (hn1 : 1 ≤ n) (hA1 : 1 ≤ A_bd)
    (hA_le : A_bd ≤ C_A * Real.log (n : ℝ) * (n : ℝ) ^ (1 / (2 * p + (dEff : ℝ)))) :
    A_bd ^ dEff ≤ max C_A 1 ^ dEff * (Real.log (n : ℝ)) ^ dEff *
      (n : ℝ) ^ ((dEff : ℝ) / (2 * p + (dEff : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hA' : A_bd ≤ max C_A 1 * Real.log (n : ℝ) * (n : ℝ) ^ (1 / (2 * p + (dEff : ℝ))) :=
    hA_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_nn)
      (Real.rpow_nonneg hn_pos.le _))
  calc A_bd ^ dEff
      ≤ (max C_A 1 * Real.log (n : ℝ) * (n : ℝ) ^ (1 / (2 * p + (dEff : ℝ)))) ^ dEff :=
        pow_le_pow_left₀ (by linarith) hA' dEff
    _ = max C_A 1 ^ dEff * (Real.log (n : ℝ)) ^ dEff *
          ((n : ℝ) ^ (1 / (2 * p + (dEff : ℝ)))) ^ dEff := by ring
    _ = max C_A 1 ^ dEff * (Real.log (n : ℝ)) ^ dEff *
          (n : ℝ) ^ ((dEff : ℝ) / (2 * p + (dEff : ℝ))) := by
        rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / (2 * p + (dEff : ℝ)))) dEff,
          ← Real.rpow_mul hn_pos.le]
        congr 2; ring

private lemma rpow_B_bd_le {n m : ℕ} {B_bd C_B : ℝ} (hn1 : 1 ≤ n) (hB1 : 1 ≤ B_bd)
    (hB_le : B_bd ≤ C_B * Real.log (n : ℝ)) :
    B_bd ^ m ≤ max C_B 1 ^ m * (Real.log (n : ℝ)) ^ m := by
  have hB' : B_bd ≤ max C_B 1 * Real.log (n : ℝ) :=
    hB_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.log_nonneg (by exact_mod_cast hn1)))
  exact (pow_le_pow_left₀ (by linarith) hB' m).trans_eq (mul_pow _ _ _)

private lemma rpow_base_le_n_sq {n : ℕ} {β δ E₁ E₂ : ℝ} (hn1 : 1 ≤ n) (hβ1 : 1 ≤ β)
    (hδ_pos : 0 < δ) (hδ1 : δ ≤ 1) (hbase_le : 12 * Real.exp 1 * β / δ ≤ (n : ℝ) ^ 2)
    (hE₁ : E₁ ≤ E₂) (hE₂_nn : 0 ≤ E₂) :
    (12 * Real.exp 1 * β / δ) ^ E₁ ≤ (n : ℝ) ^ (2 * E₂) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hbase_ge1 : 1 ≤ 12 * Real.exp 1 * β / δ :=
    (one_le_div hδ_pos).mpr (hδ1.trans (by nlinarith [Real.exp_one_gt_two]))
  calc (12 * Real.exp 1 * β / δ) ^ E₁ ≤ (12 * Real.exp 1 * β / δ) ^ E₂ :=
        Real.rpow_le_rpow_of_exponent_le hbase_ge1 hE₁
    _ ≤ ((n : ℝ) ^ 2) ^ E₂ := Real.rpow_le_rpow (by positivity) hbase_le hE₂_nn
    _ = (n : ℝ) ^ (2 * E₂) := by
        rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul hn_pos.le]; norm_num

private lemma log_pow_three_four {L dEff c : ℕ} (hL : 1 ≤ L) (x : ℝ) :
    x ^ (3 * L * dEff + c) * x ^ dEff * x ^ ((L - 1) * dEff) = x ^ (4 * dEff * L + c) := by
  have h1 : (L - 1) * dEff + dEff = L * dEff := by
    calc (L - 1) * dEff + dEff = (L - 1 + 1) * dEff := by ring
      _ = L * dEff := by rw [Nat.sub_add_cancel hL]
  rw [← pow_add, ← pow_add, show 3 * L * dEff + c + dEff + (L - 1) * dEff =
    3 * L * dEff + c + ((L - 1) * dEff + dEff) by ring, h1]; congr 1; ring

private lemma integral_riskTerm2_le_of_cover_schema {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d dEff L r r_n n logPow : ℕ}
    {p C c2 α A_init B_init c1 A_bd B_bd C_bd C_exp : ℝ}
    {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    {w0 : Ω → WeightVec d L r_n} {mask : Ω → PruneMask L r_n}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hreg : IsRegressionSetting μ p C c2 α A_init B_init r X0 Y0 X Y w0 mask m)
    (hc2 : 0 < c2) (hdEff : 1 ≤ dEff) (hp : 0 < p) (hc1 : 0 < c1) (hn3 : 3 ≤ n)
    (hc1_log : c1⁻¹ ≤ Real.log (n : ℝ)) (hC_exp : 1 ≤ C_exp)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_meas : MeasurableSet K) (hK : μ.map X0 K = 1)
    (hcov_schema : ∀ u : ℝ, (n : ℝ)⁻¹ ≤ u →
      ∀ x : Fin (2 * n) → EuclideanSpace ℝ (Fin d), (∀ i, x i ∈ K) →
        empL1CoveringNumber (u / (80 * (c1 * Real.log (n : ℝ))))
          (truncClass (c1 * Real.log (n : ℝ)) (boundedSparseNetClass d L r_n r A_bd B_bd C_bd))
          x ≠ ⊤ ∧
        ((empL1CoveringNumber (u / (80 * (c1 * Real.log (n : ℝ))))
          (truncClass (c1 * Real.log (n : ℝ)) (boundedSparseNetClass d L r_n r A_bd B_bd C_bd))
          x).toNat : ℝ) ≤
          3 * (n : ℝ) ^ (2 * (C_exp * (Real.log (n : ℝ)) ^ logPow *
            (n : ℝ) ^ ((dEff : ℝ) / (2 * p + (dEff : ℝ))))))
    {mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hmn_meas : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) ↦ mn p.1 p.2))
    (hmn_bd : ∀ ω x, |mn ω x| ≤ c1 * Real.log (n : ℝ))
    (hmem : ∀ᵐ ω ∂μ, ω ∈ goodSampleEvent Y (c1 * Real.log (n : ℝ)) →
      mn ω ∈ truncClass (c1 * Real.log (n : ℝ))
        (boundedSparseNetClass d L r_n r A_bd B_bd C_bd)) :
    ∫ ω, riskTerm2 μ X0 Y0 X Y (c1 * Real.log (n : ℝ)) mn ω ∂μ ≤
      5136 * c1 ^ 2 * (2 * C_exp + 42) * (Real.log (n : ℝ)) ^ (logPow + 3) *
        (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
  have ⟨_, hX0, hY0, hX, hY, hindep, hmap, _, _, _, _⟩ := hreg
  let β : ℝ := c1 * Real.log (n : ℝ)
  have hn1_nat : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1_nat
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1_nat
  have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn3
  have hβ1 : 1 ≤ β := by
    calc (1 : ℝ) = c1 * c1⁻¹ := (mul_inv_cancel₀ hc1.ne').symm
      _ ≤ c1 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hc1_log hc1.le
  have hβ_pos : 0 < β := by linarith
  have hβ_nn : 0 ≤ β := hβ_pos.le
  let E_bd : ℝ := C_exp * (Real.log (n : ℝ)) ^ logPow *
    (n : ℝ) ^ ((dEff : ℝ) / (2 * p + (dEff : ℝ)))
  have hE_bd_ge1 : 1 ≤ E_bd :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hC_exp (one_le_pow₀ hlog1))
      (Real.one_le_rpow hn1 (by positivity))
  let M_cov : ℝ := 3 * (n : ℝ) ^ (2 * E_bd)
  have hM_cov_ge1 : 1 ≤ M_cov := by
    have : 1 ≤ (n : ℝ) ^ (2 * E_bd) := Real.one_le_rpow hn1 (by linarith)
    linarith
  let ε_n : ℝ := (5136 * β ^ 2 / (n : ℝ)) * (2 * E_bd * Real.log (n : ℝ))
  have hε_ge_inv : (n : ℝ)⁻¹ ≤ ε_n := by
    have hfac1 : 1 ≤ 2 * E_bd * Real.log (n : ℝ) := by nlinarith
    have hfac2 : 1 ≤ 5136 * β ^ 2 := by nlinarith [one_le_pow₀ (n := 2) hβ1]
    have hfac : 1 ≤ 5136 * β ^ 2 * (2 * E_bd * Real.log (n : ℝ)) := by nlinarith
    rw [show ε_n = (5136 * β ^ 2 * (2 * E_bd * Real.log (n : ℝ))) * (n : ℝ)⁻¹ from by
      dsimp only [ε_n]; ring]
    exact le_mul_of_one_le_left (by positivity) hfac
  have hε_pos : 0 < ε_n := lt_of_lt_of_le (by positivity) hε_ge_inv
  let ℱ : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
    truncClass β (boundedSparseNetClass d L r_n r A_bd B_bd C_bd)
  have hY0' : Measurable fun ω ↦ trunc β (Y0 ω) := (measurable_trunc β).comp hY0
  have hY' : ∀ i, Measurable fun ω ↦ trunc β (Y i ω) := fun i ↦ (measurable_trunc β).comp (hY i)
  have hindep' : iIndepFun (fun i ω ↦ (X i ω, trunc β (Y i ω))) μ :=
    hindep.comp (fun _ q ↦ (q.1, trunc β q.2))
      (fun _ ↦ measurable_fst.prodMk ((measurable_trunc β).comp measurable_snd))
  have hmap' : ∀ i, μ.map (fun ω ↦ (X i ω, trunc β (Y i ω))) =
      μ.map (fun ω ↦ (X0 ω, trunc β (Y0 ω))) := fun i ↦ by
    let φ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ :=
      fun q ↦ (q.1, trunc β q.2)
    have hφ : Measurable φ := measurable_fst.prodMk ((measurable_trunc β).comp measurable_snd)
    rw [show (fun ω ↦ (X i ω, trunc β (Y i ω))) = φ ∘ (fun ω ↦ (X i ω, Y i ω)) from rfl,
      show (fun ω ↦ (X0 ω, trunc β (Y0 ω))) = φ ∘ (fun ω ↦ (X0 ω, Y0 ω)) from rfl,
      ← Measure.map_map hφ ((hX i).prodMk (hY i)), ← Measure.map_map hφ (hX0.prodMk hY0), hmap i]
  have hℱ_sep : HasCountablePointwiseDense ℱ :=
    hasCountablePointwiseDense_truncClass_boundedSparseNetClass d L r_n r A_bd B_bd C_bd β
  have hℱ_meas : ∀ f ∈ ℱ, Measurable f := by
    rintro _ ⟨f, ⟨w, _, _, rfl⟩, rfl⟩
    exact (measurable_trunc β).comp (contDiff_evalNet_x w).continuous.measurable
  have hℱ_bd : ∀ f ∈ ℱ, ∀ x, |f x| ≤ β := by
    rintro _ ⟨f, _, rfl⟩ x; exact abs_trunc_le hβ_nn (f x)
  have htail : ∀ u, ε_n < u →
      μ.real {ω | u < riskTerm2 μ X0 Y0 X Y β mn ω} ≤
        (14 * M_cov) * Real.exp (-((n : ℝ) / (5136 * β ^ 2)) * u) := by
    intro u hu
    have hu_inv : (n : ℝ)⁻¹ ≤ u := hε_ge_inv.trans hu.le
    have hgy := excess_risk_tail_bound_of_empL1Cover hn1_nat hX0 hY0' hX hY' hindep' hmap'
      hβ_pos (fun ω ↦ abs_trunc_le hβ_nn (Y0 ω)) hK_meas hK
      (measurable_mTrunc μ X0 Y0 β) (abs_mTrunc_le μ X0 Y0 hβ_nn)
      (integral_condKernel_trunc_ae_eq_mTrunc μ hX0 hY0 β)
      hℱ_sep hℱ_meas hℱ_bd (lt_of_lt_of_le (by positivity) hu_inv) hM_cov_ge1
      (fun x hx ↦ (hcov_schema u hu_inv x hx).1)
      (fun x hx ↦ (hcov_schema u hu_inv x hx).2)
    have hset_le : μ {ω | u < riskTerm2 μ X0 Y0 X Y β mn ω} ≤
        μ {ω | ∃ f ∈ ℱ, (∫ x, (f x - mTrunc μ X0 Y0 β x) ^ 2 ∂(μ.map X0)) -
          2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
            ((f (X i ω) - trunc β (Y i ω)) ^ 2 -
              (mTrunc μ X0 Y0 β (X i ω) - trunc β (Y i ω)) ^ 2) > u} := by
      refine measure_mono_ae ?_
      filter_upwards [hmem] with ω hωmem hgt
      by_cases hE : ω ∈ goodSampleEvent Y β
      · refine ⟨mn ω, hωmem hE, ?_⟩
        rw [riskTerm2_def] at hgt; simpa [hE] using hgt
      · exfalso; rw [riskTerm2_def] at hgt; simp [hE] at hgt; linarith
    have hreal_le := ENNReal.toReal_mono (measure_ne_top _ _) hset_le
    rw [← Measure.real_def, ← Measure.real_def] at hreal_le
    refine hreal_le.trans (hgy.trans_eq ?_)
    congr 2; ring
  have hint2 := (integrable_riskTerms hreg hc2 hβ_nn hmn_meas hmn_bd).2.2.1
  have hlayer := integral_le_add_exp_of_tail_bound hint2 hε_pos.le (by positivity)
    (by positivity : 0 < (n : ℝ) / (5136 * β ^ 2)) htail
  have hexp_cancel : M_cov * Real.exp (-((n : ℝ) / (5136 * β ^ 2)) * ε_n) = 3 := by
    have heq1 : -((n : ℝ) / (5136 * β ^ 2)) * ε_n = -(2 * E_bd * Real.log (n : ℝ)) := by
      dsimp only [ε_n]; field_simp [hn_pos.ne', hβ_pos.ne']
    have heq2 : (n : ℝ) ^ (2 * E_bd) = Real.exp (2 * E_bd * Real.log (n : ℝ)) := by
      rw [Real.rpow_def_of_pos hn_pos]; ring_nf
    dsimp only [M_cov]
    rw [heq1, heq2, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hterm2_val : 14 * M_cov / ((n : ℝ) / (5136 * β ^ 2)) *
      Real.exp (-((n : ℝ) / (5136 * β ^ 2)) * ε_n) = 42 * (5136 * β ^ 2 / (n : ℝ)) := by
    calc _ = 14 * (5136 * β ^ 2 / (n : ℝ)) *
          (M_cov * Real.exp (-((n : ℝ) / (5136 * β ^ 2)) * ε_n)) := by
          field_simp [hn_pos.ne', hβ_pos.ne']
      _ = 14 * (5136 * β ^ 2 / (n : ℝ)) * 3 := by rw [hexp_cancel]
      _ = 42 * (5136 * β ^ 2 / (n : ℝ)) := by ring
  have hrpow_sub : (n : ℝ) ^ ((dEff : ℝ) / (2 * p + (dEff : ℝ))) * (n : ℝ)⁻¹ =
      (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
    rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; congr 1; field_simp; ring
  have hε_eq : ε_n = 5136 * c1 ^ 2 * (2 * C_exp) * (Real.log (n : ℝ)) ^ (logPow + 3) *
      (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
    dsimp only [ε_n, E_bd, β]
    have hlog_pow : (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ logPow *
        Real.log (n : ℝ) = (Real.log (n : ℝ)) ^ (logPow + 3) := by
      calc (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ logPow * Real.log (n : ℝ)
          = (Real.log (n : ℝ)) ^ 2 * ((Real.log (n : ℝ)) ^ logPow * (Real.log (n : ℝ)) ^ 1) := by
            ring
        _ = (Real.log (n : ℝ)) ^ (logPow + 3) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
    calc _ = 5136 * c1 ^ 2 * (2 * C_exp) *
          ((Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ logPow * Real.log (n : ℝ)) *
          ((n : ℝ) ^ ((dEff : ℝ) / (2 * p + (dEff : ℝ))) * (n : ℝ)⁻¹) := by ring
      _ = _ := by rw [hlog_pow, hrpow_sub]
  have hrem_le : 42 * (5136 * β ^ 2 / (n : ℝ)) ≤
      5136 * c1 ^ 2 * 42 * (Real.log (n : ℝ)) ^ (logPow + 3) *
        (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
    have hlog_mono : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ (logPow + 3) :=
      pow_le_pow_right₀ hlog1 (by omega)
    have hn_mono : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(2 * p) / (2 * p + (dEff : ℝ))) := by
      rw [← Real.rpow_neg_one (n : ℝ)]
      refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
      rw [neg_div, neg_le_neg_iff, div_le_one (by positivity)]
      have hdEff_pos : (0 : ℝ) < dEff := Nat.cast_pos.mpr hdEff
      linarith
    rw [show 42 * (5136 * β ^ 2 / (n : ℝ)) =
      5136 * c1 ^ 2 * 42 * (Real.log (n : ℝ)) ^ 2 * (n : ℝ)⁻¹ from by dsimp only [β]; ring]
    gcongr
  rw [hterm2_val, hε_eq] at hlayer
  linarith [add_le_add hlayer hrem_le]

/-- Explicit `n`-independent constant `c_{T_2}` for Step 6 of Theorem 1. -/
noncomputable def cubeRiskTerm2Const (d L r : ℕ) (α c1 C_A C_B c5 : ℝ) : ℝ :=
  let α₁ := max α 1
  let C_A1 := max C_A 1
  let C_B1 := max C_B 1
  let C_exp := 2 * (4 * Real.exp 1 * (d : ℝ)) ^ d * (2 : ℝ) ^ (L * d) *
    ((r : ℝ) + c5 + 3) ^ (3 * d * L) * α₁ ^ d * C_A1 ^ d * C_B1 ^ ((L - 1) * d) *
    Real.exp (d : ℝ) + 2
  5136 * c1 ^ 2 * (2 * C_exp + 42)

theorem cubeRiskTerm2Const_pos (d L r : ℕ) (α c1 C_A C_B c5 : ℝ) (hc1 : 0 < c1)
    (hc5 : 0 ≤ c5) : 0 < cubeRiskTerm2Const d L r α c1 C_A C_B c5 := by
  dsimp only [cubeRiskTerm2Const]
  have h1 : 1 ≤ max α 1 := le_max_right _ _
  have h2 : 1 ≤ max C_A 1 := le_max_right _ _
  have h3 : 1 ≤ max C_B 1 := le_max_right _ _
  positivity

/-- Explicit sample-size threshold `N₀` for Step 6 of Theorem 1, independent of
`n, r_n, μ`. -/
noncomputable def cubeRiskTerm2N0 (c1 C_C C_r : ℝ) : ℕ :=
  let C_C1 := max C_C 1
  let C_r1 := max C_r 1
  max 3 (max (Nat.ceil (Real.exp c1⁻¹))
    (max (Nat.ceil ((1280 * c1 * C_C1 * C_r1) ^ 2))
      (Nat.ceil ((15360 * Real.exp 1 * c1 ^ 2) ^ 2))))

theorem three_le_cubeRiskTerm2N0 (c1 C_C C_r : ℝ) : 3 ≤ cubeRiskTerm2N0 c1 C_C C_r :=
  le_max_left _ _

/-- Step 6 bound on `E[T_{2,n}]` on `closedCube d α` for Theorem 1. -/
theorem integral_riskTerm2_le_cube {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d L r r_n n : ℕ} {p C c2 α A_init B_init c1 C_A C_B C_C C_r c5 : ℝ}
    {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    {w0 : Ω → WeightVec d L r_n} {mask : Ω → PruneMask L r_n}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hreg : IsRegressionSetting μ p C c2 α A_init B_init r X0 Y0 X Y w0 mask m)
    (hc2 : 0 < c2) (hd : 1 ≤ d) (hL : 1 ≤ L) (hr : 1 ≤ r) (hp : 0 < p) (hc1 : 0 < c1)
    (hc5 : 0 ≤ c5) {A_bd B_bd C_bd : ℝ}
    (hA1 : 1 ≤ A_bd) (hA_le : A_bd ≤ C_A * Real.log (n : ℝ) * (n : ℝ) ^ (1 / (2 * p + (d : ℝ))))
    (hB1 : 1 ≤ B_bd) (hB_le : B_bd ≤ C_B * Real.log (n : ℝ))
    (hC1 : 1 ≤ C_bd) (hC_le : C_bd ≤ C_C * (r_n : ℝ) * Real.log (n : ℝ))
    (hrn_le : (r_n : ℝ) ≤ C_r * (n : ℝ) ^ c5)
    (hn : cubeRiskTerm2N0 c1 C_C C_r ≤ n)
    {mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hmn_meas : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) ↦ mn p.1 p.2))
    (hmn_bd : ∀ ω x, |mn ω x| ≤ c1 * Real.log (n : ℝ))
    (hmem : ∀ᵐ ω ∂μ, ω ∈ goodSampleEvent Y (c1 * Real.log (n : ℝ)) →
      mn ω ∈ truncClass (c1 * Real.log (n : ℝ))
        (boundedSparseNetClass d L r_n r A_bd B_bd C_bd)) :
    ∫ ω, riskTerm2 μ X0 Y0 X Y (c1 * Real.log (n : ℝ)) mn ω ∂μ ≤
      cubeRiskTerm2Const d L r α c1 C_A C_B c5 * (Real.log (n : ℝ)) ^ (4 * d * L + 3) *
        (n : ℝ) ^ (-(2 * p) / (2 * p + (d : ℝ))) := by
  have ⟨hprob, hX0, _, _, _, _, _, hcube, _, _, _⟩ := hreg
  let β : ℝ := c1 * Real.log (n : ℝ)
  have hn3 : 3 ≤ n := (three_le_cubeRiskTerm2N0 c1 C_C C_r).trans hn
  have hn1_nat : 1 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1_nat
  have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn3
  have hc1_log : c1⁻¹ ≤ Real.log (n : ℝ) :=
    log_ge_of_nat_ge_ceil_exp (inv_nonneg.mpr hc1.le)
      (max_le (by omega) ((le_max_left _ _).trans ((le_max_right _ _).trans hn)))
  have hβ1 : 1 ≤ β := by
    calc (1 : ℝ) = c1 * c1⁻¹ := (mul_inv_cancel₀ hc1.ne').symm
      _ ≤ c1 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hc1_log hc1.le
  let α₁ := max α 1
  let C_A1 := max C_A 1
  let C_B1 := max C_B 1
  have hα1 : 1 ≤ α₁ := le_max_right _ _
  have hcube1 : μ.map X0 (closedCube d α₁) = 1 := by
    have hsub : closedCube d α ⊆ closedCube d α₁ := fun x hx i ↦
      ⟨(neg_le_neg (le_max_left α 1)).trans (hx i).1, (hx i).2.trans (le_max_left α 1)⟩
    have : IsProbabilityMeasure (μ.map X0) :=
      ⟨by rw [Measure.map_apply hX0 MeasurableSet.univ, Set.preimage_univ, hprob.measure_univ]⟩
    exact le_antisymm prob_le_one (hcube ▸ measure_mono hsub)
  let C_exp : ℝ := 2 * (4 * Real.exp 1 * (d : ℝ)) ^ d * (2 : ℝ) ^ (L * d) *
    ((r : ℝ) + c5 + 3) ^ (3 * d * L) * α₁ ^ d * C_A1 ^ d * C_B1 ^ ((L - 1) * d) *
    Real.exp (d : ℝ) + 2
  have hCA1 : 1 ≤ C_A1 := le_max_right _ _
  have hCB1 : 1 ≤ C_B1 := le_max_right _ _
  have hC_exp_ge1 : 1 ≤ C_exp := by
    have hnn : 0 ≤ 2 * (4 * Real.exp 1 * (d : ℝ)) ^ d * (2 : ℝ) ^ (L * d) *
        ((r : ℝ) + c5 + 3) ^ (3 * d * L) * α₁ ^ d * C_A1 ^ d * C_B1 ^ ((L - 1) * d) *
        Real.exp (d : ℝ) := by positivity
    linarith
  have hhalf_CC : 16 * (80 * c1 * max C_C 1 * max C_r 1) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show 16 * (80 * c1 * max C_C 1 * max C_r 1) = 1280 * c1 * max C_C 1 * max C_r 1 by ring]
    exact rpow_half_ge_of_nat_ge (by positivity)
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  have hhalf_base : 16 * (960 * Real.exp 1 * c1 ^ 2) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show 16 * (960 * Real.exp 1 * c1 ^ 2) = 15360 * Real.exp 1 * c1 ^ 2 by ring]
    exact rpow_half_ge_of_nat_ge (by positivity)
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
  refine integral_riskTerm2_le_of_cover_schema hreg hc2 hd hp hc1 hn3 hc1_log hC_exp_ge1
    (measurableSet_closedCube d α₁) hcube1 (fun u hu x hx ↦ ?_) hmn_meas hmn_bd hmem
  obtain ⟨hδ_pos, hδ1, hC_div, hbase_le⟩ := delta_bounds_of_rpow_ge hn1_nat hβ1 rfl hc1 hc5 hu
    hC_le hrn_le hhalf_CC hhalf_base
  set δ := min (u / (80 * β)) 1
  let k : ℕ := Nat.ceil ((c5 + 2) * Real.log (n : ℝ))
  have hk_ge : (c5 + 2) * Real.log (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < (c5 + 2) * Real.log (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk1 : 1 ≤ k := Nat.one_le_ceil_iff.mpr (by nlinarith)
  have hrk_le : (r + k : ℝ) ≤ ((r : ℝ) + c5 + 3) * Real.log (n : ℝ) := by
    have : (r : ℝ) ≤ (r : ℝ) * Real.log (n : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg r) hlog1
    linarith
  have hle4 := le4 (r_n := r_n) (k := k) hd hL hr hk1 hα1 hβ1 hA1 hB1 hC1 hδ_pos hδ1 x hx
  have hanti := empLpCoveringNumber_anti (1 : ℝ) (min_le_left (u / (80 * β)) 1)
    (truncClass β (boundedSparseNetClass d L r_n r A_bd B_bd C_bd)) x
  refine ⟨ne_top_of_le_ne_top hle4.1 hanti, ?_⟩
  have hCd_le : (C_bd / δ) ^ ((d : ℝ) / k) ≤ Real.exp (d : ℝ) :=
    rpow_div_k_le_exp hn1_nat hk1 hC_div hδ_pos (by linarith) hk_ge
  have hA_pow := rpow_A_bd_le hn1_nat hA1 hA_le
  have hB_pow := rpow_B_bd_le (m := (L - 1) * d) hn1_nat hB1 hB_le
  have hrk_pow : (r + k : ℝ) ^ (3 * d * L) ≤
      ((r : ℝ) + c5 + 3) ^ (3 * d * L) * (Real.log (n : ℝ)) ^ (3 * d * L) :=
    (pow_le_pow_left₀ (by positivity) hrk_le _).trans_eq (mul_pow _ _ _)
  have hlog_sum : (Real.log (n : ℝ)) ^ (3 * d * L) * (Real.log (n : ℝ)) ^ d *
      (Real.log (n : ℝ)) ^ ((L - 1) * d) = (Real.log (n : ℝ)) ^ (4 * d * L) := by
    have h := log_pow_three_four (dEff := d) (c := 0) hL (Real.log (n : ℝ))
    rwa [show 3 * L * d + 0 = 3 * d * L by ring, add_zero] at h
  let E_bd := C_exp * (Real.log (n : ℝ)) ^ (4 * d * L) *
    (n : ℝ) ^ ((d : ℝ) / (2 * p + (d : ℝ)))
  have hexp_le : 2 * (4 * Real.exp 1 * (d : ℝ)) ^ d * (2 : ℝ) ^ (L * d) *
        (r + k : ℝ) ^ (3 * d * L) * α₁ ^ d * A_bd ^ d * B_bd ^ ((L - 1) * d) *
        (C_bd / δ) ^ ((d : ℝ) / k) + 2 ≤ E_bd := by
    have hlog_ge1 : 1 ≤ (Real.log (n : ℝ)) ^ (4 * d * L) *
        (n : ℝ) ^ ((d : ℝ) / (2 * p + (d : ℝ))) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hlog1) (Real.one_le_rpow hn1 (by positivity))
    calc _ ≤ 2 * (4 * Real.exp 1 * (d : ℝ)) ^ d * (2 : ℝ) ^ (L * d) *
            (((r : ℝ) + c5 + 3) ^ (3 * d * L) * (Real.log (n : ℝ)) ^ (3 * d * L)) * α₁ ^ d *
            (C_A1 ^ d * (Real.log (n : ℝ)) ^ d * (n : ℝ) ^ ((d : ℝ) / (2 * p + (d : ℝ)))) *
            (C_B1 ^ ((L - 1) * d) * (Real.log (n : ℝ)) ^ ((L - 1) * d)) *
            Real.exp (d : ℝ) + 2 := add_le_add (by gcongr) le_rfl
      _ = (C_exp - 2) * ((Real.log (n : ℝ)) ^ (4 * d * L) *
            (n : ℝ) ^ ((d : ℝ) / (2 * p + (d : ℝ)))) + 2 := by
          dsimp only [C_exp]; linear_combination
            (2 * (4 * Real.exp 1 * (d : ℝ)) ^ d * (2 : ℝ) ^ (L * d) *
              ((r : ℝ) + c5 + 3) ^ (3 * d * L) * α₁ ^ d * C_A1 ^ d * C_B1 ^ ((L - 1) * d) *
              Real.exp (d : ℝ) * (n : ℝ) ^ ((d : ℝ) / (2 * p + (d : ℝ)))) * hlog_sum
      _ ≤ (C_exp - 2) * ((Real.log (n : ℝ)) ^ (4 * d * L) *
            (n : ℝ) ^ ((d : ℝ) / (2 * p + (d : ℝ)))) +
          2 * ((Real.log (n : ℝ)) ^ (4 * d * L) * (n : ℝ) ^ ((d : ℝ) / (2 * p + (d : ℝ)))) := by
          linarith
      _ = E_bd := by dsimp only [E_bd]; ring
  have hpow_le := rpow_base_le_n_sq hn1_nat hβ1 hδ_pos hδ1 hbase_le hexp_le (by positivity)
  exact (Nat.cast_le.mpr (ENat.toNat_le_toNat hanti hle4.1)).trans
    (hle4.2.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity)))

private noncomputable def manifoldStepConst (d L r : ℕ) (c5 C_A C_B : ℝ) : ℝ :=
  let C_A1 := max C_A 1
  let C_B1 := max C_B 1
  (c5 + 2) / (4 * (d : ℝ) * (Real.exp 1) ^ 2 * ((r : ℝ) + c5 + 3) ^ (3 * L) *
    (2 : ℝ) ^ L * C_B1 ^ (L - 1) * C_A1)

private lemma manifoldStepConst_pos {d L : ℕ} (hd : 1 ≤ d) (r : ℕ) {c5 : ℝ} (hc5 : 0 ≤ c5)
    (C_A C_B : ℝ) : 0 < manifoldStepConst d L r c5 C_A C_B := by
  dsimp only [manifoldStepConst]
  have h1 : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h2 : 1 ≤ max C_A 1 := le_max_right _ _
  have h3 : 1 ≤ max C_B 1 := le_max_right _ _
  positivity

private lemma stepLength_lower_bound {d L r k n : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (hk : 1 ≤ k)
    {p : ℝ} (_hp : 0 < p) {dStar : ℕ} (_hdStar : 1 ≤ dStar) (hn : 3 ≤ n)
    {A_bd B_bd C_bd δ c5 C_A C_B : ℝ} (_hc5 : 0 ≤ c5) (hδ : 0 < δ)
    (hA1 : 1 ≤ A_bd) (hA_le : A_bd ≤ max C_A 1 * Real.log (n : ℝ) *
      (n : ℝ) ^ (1 / (2 * p + (dStar : ℝ))))
    (hB1 : 1 ≤ B_bd) (hB_le : B_bd ≤ max C_B 1 * Real.log (n : ℝ))
    (hC1 : 1 ≤ C_bd) (hC_div : C_bd / δ ≤ (n : ℝ) ^ (c5 + 2))
    (hk_lo : (c5 + 2) * Real.log (n : ℝ) ≤ (k : ℝ))
    (hk_hi : (k : ℝ) ≤ (c5 + 3) * Real.log (n : ℝ)) :
    manifoldStepConst d L r c5 C_A C_B * ((Real.log (n : ℝ)) ^ (4 * L - 1))⁻¹ *
      (n : ℝ) ^ (-(1 / (2 * p + (dStar : ℝ)))) ≤ stepLength d L r k A_bd B_bd C_bd δ / 2 := by
  have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  let C_A1 := max C_A 1
  let C_B1 := max C_B 1
  have hCA1 : 1 ≤ C_A1 := le_max_right _ _
  have hCB1 : 1 ≤ C_B1 := le_max_right _ _
  have hfac_ge : (k : ℝ) / Real.exp 1 ≤ (Nat.factorial k : ℝ) ^ (1 / (k : ℝ)) := by
    rw [div_le_iff₀ (Real.exp_pos 1)]
    have hfb := factorial_lower_exp_bound hk
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hkfac_pos _)] at hfb
    linarith [mul_comm (Real.exp 1) ((Nat.factorial k : ℝ) ^ (1 / (k : ℝ)))]
  have h2d_le : (2 * (d : ℝ) ^ k) ^ (1 / (k : ℝ)) ≤ 2 * (d : ℝ) := by
    rw [Real.mul_rpow zero_le_two (pow_nonneg hd_pos.le k), ← Real.rpow_natCast (d : ℝ) k,
      ← Real.rpow_mul hd_pos.le, mul_one_div_cancel hk_pos.ne', Real.rpow_one]
    have h2r : (2 : ℝ) ^ (1 / (k : ℝ)) ≤ 2 := by
      conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two
        (div_le_one_of_le₀ (by exact_mod_cast hk) hk_pos.le)
    gcongr
  have hC_ge : (Real.exp 1)⁻¹ ≤ (δ / C_bd) ^ (1 / (k : ℝ)) := by
    have hinv : δ / C_bd = (C_bd / δ)⁻¹ := (inv_div C_bd δ).symm
    have hpow : (C_bd / δ) ^ (1 / (k : ℝ)) ≤ Real.exp 1 := by
      have h1 : (C_bd / δ) ^ (1 / (k : ℝ)) ≤ ((n : ℝ) ^ (c5 + 2)) ^ (1 / (k : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hC_div (by positivity)
      have h2 : ((n : ℝ) ^ (c5 + 2)) ^ (1 / (k : ℝ)) =
          Real.exp (((c5 + 2) * Real.log (n : ℝ)) / k) := by
        rw [← Real.rpow_mul hn_pos.le, Real.rpow_def_of_pos hn_pos]; ring_nf
      have h3 : ((c5 + 2) * Real.log (n : ℝ)) / k ≤ 1 := (div_le_one hk_pos).mpr hk_lo
      exact h1.trans (h2 ▸ Real.exp_le_exp.mpr h3)
    rw [hinv, Real.inv_rpow (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hpow
  have hnet_split : netDerivBound r L k A_bd B_bd C_bd =
      C_bd * ((r + k : ℝ) ^ (3 * k * L) * ((2 : ℝ) ^ (k - 1)) ^ L *
        B_bd ^ ((L - 1) * k) * A_bd ^ k) := by
    rw [netDerivBound_def]; ring
  have hrest_pow : ((r + k : ℝ) ^ (3 * k * L) * ((2 : ℝ) ^ (k - 1)) ^ L *
      B_bd ^ ((L - 1) * k) * A_bd ^ k) ^ (1 / (k : ℝ)) ≤
      (r + k : ℝ) ^ (3 * L) * (2 : ℝ) ^ L * B_bd ^ (L - 1) * A_bd := by
    have h2L : (((2 : ℝ) ^ (k - 1)) ^ L) ^ (1 / (k : ℝ)) ≤ (2 : ℝ) ^ L := by
      rw [← Real.rpow_natCast (2 : ℝ) (k - 1), ← Real.rpow_natCast _ L,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast (2 : ℝ) L]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      rw [mul_assoc, mul_comm (L : ℝ), ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right ((mul_one_div _ _).trans_le
        ((div_le_one hk_pos).mpr hle)) (Nat.cast_nonneg L)).trans_eq (one_mul _)
    have hrk_p : ((r + k : ℝ) ^ (3 * k * L)) ^ (1 / (k : ℝ)) = (r + k : ℝ) ^ (3 * L) := by
      rw [show 3 * k * L = (3 * L) * k by ring, pow_mul,
        ← Real.rpow_natCast ((r + k : ℝ) ^ (3 * L)) k,
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hk_pos.ne', Real.rpow_one]
    have hB_p : (B_bd ^ ((L - 1) * k)) ^ (1 / (k : ℝ)) = B_bd ^ (L - 1) := by
      rw [pow_mul, ← Real.rpow_natCast (B_bd ^ (L - 1)) k,
        ← Real.rpow_mul (by positivity), mul_one_div_cancel hk_pos.ne', Real.rpow_one]
    have hA_p : (A_bd ^ k) ^ (1 / (k : ℝ)) = A_bd := by
      rw [← Real.rpow_natCast A_bd k, ← Real.rpow_mul (by linarith),
        mul_one_div_cancel hk_pos.ne', Real.rpow_one]
    repeat rw [Real.mul_rpow (by positivity) (by positivity)]
    rw [hrk_p, hB_p, hA_p]; gcongr
  have hrk_le : (r + k : ℝ) ^ (3 * L) ≤
      ((r : ℝ) + c5 + 3) ^ (3 * L) * (Real.log (n : ℝ)) ^ (3 * L) := by
    have h1 : (r + k : ℝ) ≤ ((r : ℝ) + c5 + 3) * Real.log (n : ℝ) := by
      have : (r : ℝ) ≤ (r : ℝ) * Real.log (n : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg r)
        hlog1
      linarith
    exact (pow_le_pow_left₀ (by positivity) h1 _).trans_eq (mul_pow _ _ _)
  have hB_le' : B_bd ^ (L - 1) ≤ C_B1 ^ (L - 1) * (Real.log (n : ℝ)) ^ (L - 1) :=
    (pow_le_pow_left₀ (by linarith) hB_le _).trans_eq (mul_pow _ _ _)
  let Den : ℝ := (r + k : ℝ) ^ (3 * k * L) * ((2 : ℝ) ^ (k - 1)) ^ L *
    B_bd ^ ((L - 1) * k) * A_bd ^ k
  have hstep_eq : stepLength d L r k A_bd B_bd C_bd δ =
      ((Nat.factorial k : ℝ) ^ (1 / (k : ℝ)) / (2 * (d : ℝ) ^ k) ^ (1 / (k : ℝ))) *
        ((δ / C_bd) ^ (1 / (k : ℝ)) / Den ^ (1 / (k : ℝ))) := by
    rw [stepLength_def, hnet_split]
    have harg : (Nat.factorial k : ℝ) / (2 * (d : ℝ) ^ k) * (δ / (C_bd * Den)) =
        ((Nat.factorial k : ℝ) / (2 * (d : ℝ) ^ k)) * ((δ / C_bd) / Den) := by ring
    rw [harg, Real.mul_rpow (by positivity) (by positivity),
      Real.div_rpow hkfac_pos.le (by positivity),
      Real.div_rpow (by positivity) (by positivity)]
  have hstep_ge1 : (((c5 + 2) * Real.log (n : ℝ)) / Real.exp 1 / (2 * (d : ℝ))) *
        ((Real.exp 1)⁻¹ / ((r + k : ℝ) ^ (3 * L) * (2 : ℝ) ^ L * B_bd ^ (L - 1) * A_bd)) ≤
      stepLength d L r k A_bd B_bd C_bd δ := by
    rw [hstep_eq]
    have hp1 : ((c5 + 2) * Real.log (n : ℝ)) / Real.exp 1 ≤
        (Nat.factorial k : ℝ) ^ (1 / (k : ℝ)) :=
      (div_le_div_of_nonneg_right hk_lo (Real.exp_pos 1).le).trans hfac_ge
    have hp1_div : ((c5 + 2) * Real.log (n : ℝ)) / Real.exp 1 / (2 * (d : ℝ)) ≤
        (Nat.factorial k : ℝ) ^ (1 / (k : ℝ)) / (2 * (d : ℝ) ^ k) ^ (1 / (k : ℝ)) :=
      div_le_div₀ (by positivity) hp1 (by positivity) h2d_le
    have hp2_div : (Real.exp 1)⁻¹ /
          ((r + k : ℝ) ^ (3 * L) * (2 : ℝ) ^ L * B_bd ^ (L - 1) * A_bd) ≤
        (δ / C_bd) ^ (1 / (k : ℝ)) / Den ^ (1 / (k : ℝ)) :=
      div_le_div₀ (by positivity) hC_ge (Real.rpow_pos_of_pos (by positivity) _) hrest_pow
    exact mul_le_mul hp1_div hp2_div (by positivity) (by positivity)
  have hlog_tot : (Real.log (n : ℝ)) ^ (3 * L) * (Real.log (n : ℝ)) ^ (L - 1) *
      Real.log (n : ℝ) = Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (4 * L - 1) := by
    calc (Real.log (n : ℝ)) ^ (3 * L) * (Real.log (n : ℝ)) ^ (L - 1) * Real.log (n : ℝ)
        = Real.log (n : ℝ) * ((Real.log (n : ℝ)) ^ (3 * L) * (Real.log (n : ℝ)) ^ (L - 1)) := by
          ring
      _ = Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (4 * L - 1) := by
          rw [← pow_add]; congr 2; omega
  have hden_prod : (r + k : ℝ) ^ (3 * L) * (2 : ℝ) ^ L * B_bd ^ (L - 1) * A_bd ≤
      ((r : ℝ) + c5 + 3) ^ (3 * L) * (2 : ℝ) ^ L * C_B1 ^ (L - 1) * C_A1 *
        (Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (4 * L - 1)) *
        (n : ℝ) ^ (1 / (2 * p + (dStar : ℝ))) := by
    calc (r + k : ℝ) ^ (3 * L) * (2 : ℝ) ^ L * B_bd ^ (L - 1) * A_bd
        ≤ (((r : ℝ) + c5 + 3) ^ (3 * L) * (Real.log (n : ℝ)) ^ (3 * L)) * (2 : ℝ) ^ L *
            (C_B1 ^ (L - 1) * (Real.log (n : ℝ)) ^ (L - 1)) *
            (C_A1 * Real.log (n : ℝ) * (n : ℝ) ^ (1 / (2 * p + (dStar : ℝ)))) := by gcongr
      _ = ((r : ℝ) + c5 + 3) ^ (3 * L) * (2 : ℝ) ^ L * C_B1 ^ (L - 1) * C_A1 *
            ((Real.log (n : ℝ)) ^ (3 * L) * (Real.log (n : ℝ)) ^ (L - 1) * Real.log (n : ℝ)) *
            (n : ℝ) ^ (1 / (2 * p + (dStar : ℝ))) := by ring
      _ = _ := by rw [hlog_tot]
  have hinv_den : (((r : ℝ) + c5 + 3) ^ (3 * L) * (2 : ℝ) ^ L * C_B1 ^ (L - 1) * C_A1 *
        (Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (4 * L - 1)) *
        (n : ℝ) ^ (1 / (2 * p + (dStar : ℝ))))⁻¹ ≤
      ((r + k : ℝ) ^ (3 * L) * (2 : ℝ) ^ L * B_bd ^ (L - 1) * A_bd)⁻¹ :=
    inv_anti₀ (by positivity) hden_prod
  have hn_neg : (n : ℝ) ^ (-(1 / (2 * p + (dStar : ℝ)))) =
      ((n : ℝ) ^ (1 / (2 * p + (dStar : ℝ))))⁻¹ := Real.rpow_neg hn_pos.le _
  calc manifoldStepConst d L r c5 C_A C_B * ((Real.log (n : ℝ)) ^ (4 * L - 1))⁻¹ *
        (n : ℝ) ^ (-(1 / (2 * p + (dStar : ℝ))))
      = ((((c5 + 2) * Real.log (n : ℝ)) / Real.exp 1 / (2 * (d : ℝ))) *
          ((Real.exp 1)⁻¹ * (((r : ℝ) + c5 + 3) ^ (3 * L) * (2 : ℝ) ^ L *
            C_B1 ^ (L - 1) * C_A1 * (Real.log (n : ℝ) * (Real.log (n : ℝ)) ^ (4 * L - 1)) *
            (n : ℝ) ^ (1 / (2 * p + (dStar : ℝ))))⁻¹)) / 2 := by
        dsimp only [manifoldStepConst, C_A1, C_B1]
        rw [hn_neg]; field_simp [hlog_pos.ne', (Real.exp_pos 1).ne', hd_pos.ne']; norm_num
    _ ≤ ((((c5 + 2) * Real.log (n : ℝ)) / Real.exp 1 / (2 * (d : ℝ))) *
          ((Real.exp 1)⁻¹ / ((r + k : ℝ) ^ (3 * L) * (2 : ℝ) ^ L * B_bd ^ (L - 1) * A_bd))) /
          2 := by
        rw [div_eq_mul_inv (Real.exp 1)⁻¹]
        gcongr
    _ ≤ stepLength d L r k A_bd B_bd C_bd δ / 2 := by gcongr

/-- Explicit `n`-independent constant `c_{T_2}` for Step 6 of Theorem 2. -/
noncomputable def manifoldRiskTerm2Const (d dStar L r s : ℕ) (cHi c1 C_A C_B c5 : ℝ) : ℝ :=
  let C_A1 := max C_A 1
  let C_B1 := max C_B 1
  let C_exp := le15_const d r L (max cHi 0) s * (c5 + 3) ^ (3 * L * dStar + d) *
    C_A1 ^ dStar * C_B1 ^ ((L - 1) * dStar) * Real.exp (dStar : ℝ)
  5136 * c1 ^ 2 * (2 * C_exp + 42)

theorem manifoldRiskTerm2Const_pos (d dStar L r s : ℕ) (cHi c1 C_A C_B c5 : ℝ)
    (hc1 : 0 < c1) (hc5 : 0 ≤ c5) :
    0 < manifoldRiskTerm2Const d dStar L r s cHi c1 C_A C_B c5 := by
  dsimp only [manifoldRiskTerm2Const]
  have h1 : 0 < le15_const d r L (max cHi 0) s := le15_const_pos (le_max_right _ _) d r L s
  have h2 : 1 ≤ max C_A 1 := le_max_right _ _
  have h3 : 1 ≤ max C_B 1 := le_max_right _ _
  positivity

/-- Explicit sample-size threshold `N₀` for Step 6 of Theorem 2, independent of
`n, r_n, μ`. -/
noncomputable def manifoldRiskTerm2N0 (d L r : ℕ) (c1 C_A C_B C_C C_r c5 : ℝ) : ℕ :=
  let C_C1 := max C_C 1
  let C_r1 := max C_r 1
  max 3 (max (Nat.ceil (Real.exp c1⁻¹))
    (max (Nat.ceil (Real.exp (manifoldStepConst d L r c5 C_A C_B)⁻¹))
      (max (Nat.ceil ((1280 * c1 * C_C1 * C_r1) ^ 2))
        (Nat.ceil ((15360 * Real.exp 1 * c1 ^ 2) ^ 2)))))

theorem three_le_manifoldRiskTerm2N0 (d L r : ℕ) (c1 C_A C_B C_C C_r c5 : ℝ) :
    3 ≤ manifoldRiskTerm2N0 d L r c1 C_A C_B C_C C_r c5 :=
  le_max_left _ _

/-- Step 6 bound on `E[T_{2,n}]` on the `δ_n`-neighborhood of a `d*`-dimensional Lipschitz
manifold `M` for Theorem 2. -/
theorem integral_riskTerm2_le_manifold {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d dStar L r r_n s n : ℕ}
    {p C c2 α A_init B_init cLo cHi c1 C_A C_B C_C C_r c5 δ_n : ℝ}
    {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    {w0 : Ω → WeightVec d L r_n} {mask : Ω → PruneMask L r_n}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hreg : IsRegressionSetting μ p C c2 α A_init B_init r X0 Y0 X Y w0 mask m)
    (hc2 : 0 < c2) (hL : 1 ≤ L) (hr : 1 ≤ r) (hp : 0 < p) (hc1 : 0 < c1) (hc5 : 0 ≤ c5)
    {M : Set (EuclideanSpace ℝ (Fin d))} (hM : IsLipschitzManifold d dStar s cLo cHi M)
    (hδ_le : δ_n ≤ (n : ℝ) ^ (-(1 / (2 * p + (dStar : ℝ)))) *
      ((Real.log (n : ℝ)) ^ (4 * L + 1))⁻¹)
    (hsupp : μ.map X0 (deltaNeighborhood M δ_n) = 1)
    {A_bd B_bd C_bd : ℝ}
    (hA1 : 1 ≤ A_bd)
    (hA_le : A_bd ≤ C_A * Real.log (n : ℝ) * (n : ℝ) ^ (1 / (2 * p + (dStar : ℝ))))
    (hB1 : 1 ≤ B_bd) (hB_le : B_bd ≤ C_B * Real.log (n : ℝ))
    (hC1 : 1 ≤ C_bd) (hC_le : C_bd ≤ C_C * (r_n : ℝ) * Real.log (n : ℝ))
    (hrn_le : (r_n : ℝ) ≤ C_r * (n : ℝ) ^ c5)
    (hn : manifoldRiskTerm2N0 d L r c1 C_A C_B C_C C_r c5 ≤ n)
    {mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hmn_meas : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) ↦ mn p.1 p.2))
    (hmn_bd : ∀ ω x, |mn ω x| ≤ c1 * Real.log (n : ℝ))
    (hmem : ∀ᵐ ω ∂μ, ω ∈ goodSampleEvent Y (c1 * Real.log (n : ℝ)) →
      mn ω ∈ truncClass (c1 * Real.log (n : ℝ))
        (boundedSparseNetClass d L r_n r A_bd B_bd C_bd)) :
    ∫ ω, riskTerm2 μ X0 Y0 X Y (c1 * Real.log (n : ℝ)) mn ω ∂μ ≤
      manifoldRiskTerm2Const d dStar L r s cHi c1 C_A C_B c5 *
        (Real.log (n : ℝ)) ^ (4 * dStar * L + d + 3) *
        (n : ℝ) ^ (-(2 * p) / (2 * p + (dStar : ℝ))) := by
  have ⟨hdStar, hdStar_d, _, hMc, hcLo, hcLoHi, _⟩ := hM
  have hd : 1 ≤ d := hdStar.trans hdStar_d
  have hcHi_nn : 0 ≤ cHi := hcLo.le.trans hcLoHi
  let β : ℝ := c1 * Real.log (n : ℝ)
  have hn3 : 3 ≤ n := (three_le_manifoldRiskTerm2N0 d L r c1 C_A C_B C_C C_r c5).trans hn
  have hn1_nat : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1_nat
  have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_three_le hn3
  have hc1_log : c1⁻¹ ≤ Real.log (n : ℝ) :=
    log_ge_of_nat_ge_ceil_exp (inv_nonneg.mpr hc1.le)
      (max_le (by omega) ((le_max_left _ _).trans ((le_max_right _ _).trans hn)))
  have hstep_const_pos : 0 < manifoldStepConst d L r c5 C_A C_B :=
    manifoldStepConst_pos hd r hc5 C_A C_B
  have hKstep_log : (manifoldStepConst d L r c5 C_A C_B)⁻¹ ≤ Real.log (n : ℝ) :=
    log_ge_of_nat_ge_ceil_exp (inv_nonneg.mpr hstep_const_pos.le)
      (max_le (by omega) ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hn))))
  have hβ1 : 1 ≤ β := by
    calc (1 : ℝ) = c1 * c1⁻¹ := (mul_inv_cancel₀ hc1.ne').symm
      _ ≤ c1 * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hc1_log hc1.le
  let C_A1 := max C_A 1
  let C_B1 := max C_B 1
  have hCA1 : 1 ≤ C_A1 := le_max_right _ _
  have hCB1 : 1 ≤ C_B1 := le_max_right _ _
  let C_exp : ℝ := le15_const d r L (max cHi 0) s * (c5 + 3) ^ (3 * L * dStar + d) *
    C_A1 ^ dStar * C_B1 ^ ((L - 1) * dStar) * Real.exp (dStar : ℝ)
  have hC_exp_ge1 : 1 ≤ C_exp := by
    have hle15 : 2 ≤ le15_const d r L (max cHi 0) s := by
      rw [le15_const_def]
      have hpos : 0 ≤ (3 : ℝ) ^ d * (s : ℝ) *
          (2 * max cHi 0 * Real.sqrt (d : ℝ) + 4) ^ d * (2 : ℝ) ^ d * (d : ℝ) ^ d *
          ((r : ℝ) + 1) ^ (3 * L * d) * (2 : ℝ) ^ (L * d) := by positivity
      linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith)
        (one_le_pow₀ (by linarith))) (one_le_pow₀ hCA1)) (one_le_pow₀ hCB1))
      (Real.one_le_exp (Nat.cast_nonneg dStar))
  have hhalf_CC : 16 * (80 * c1 * max C_C 1 * max C_r 1) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show 16 * (80 * c1 * max C_C 1 * max C_r 1) = 1280 * c1 * max C_C 1 * max C_r 1 by ring]
    exact rpow_half_ge_of_nat_ge (by positivity)
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hn))))
  have hhalf_base : 16 * (960 * Real.exp 1 * c1 ^ 2) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show 16 * (960 * Real.exp 1 * c1 ^ 2) = 15360 * Real.exp 1 * c1 ^ 2 by ring]
    exact rpow_half_ge_of_nat_ge (by positivity)
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hn))))
  refine integral_riskTerm2_le_of_cover_schema hreg hc2 hdStar hp hc1 hn3 hc1_log hC_exp_ge1
    (measurableSet_deltaNeighborhood hMc hM.nonempty δ_n) hsupp
    (fun u hu x hx ↦ ?_) hmn_meas hmn_bd hmem
  obtain ⟨hδ_pos, hδ1, hC_div, hbase_le⟩ := delta_bounds_of_rpow_ge hn1_nat hβ1 rfl hc1 hc5 hu
    hC_le hrn_le hhalf_CC hhalf_base
  set δ := min (u / (80 * β)) 1
  let k : ℕ := Nat.ceil ((c5 + 2) * Real.log (n : ℝ))
  have hk_ge : (c5 + 2) * Real.log (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt : (k : ℝ) < (c5 + 2) * Real.log (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk1 : 1 ≤ k := Nat.one_le_ceil_iff.mpr (by nlinarith)
  have hk_le_log : (k : ℝ) ≤ (c5 + 3) * Real.log (n : ℝ) := by linarith
  have hA_bd' : A_bd ≤ C_A1 * Real.log (n : ℝ) * (n : ℝ) ^ (1 / (2 * p + (dStar : ℝ))) :=
    hA_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith)) (Real.rpow_nonneg hn_pos.le _))
  have hB_bd' : B_bd ≤ C_B1 * Real.log (n : ℝ) :=
    hB_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  have hδ_step : δ_n ≤ stepLength d L r k A_bd B_bd C_bd δ / 2 := by
    have hstep_lb := stepLength_lower_bound (r := r) hd hL hk1 hp hdStar hn3 hc5 hδ_pos
      hA1 hA_bd' hB1 hB_bd' hC1 hC_div hk_ge hk_le_log
    have hlog2 : 1 ≤ manifoldStepConst d L r c5 C_A C_B * (Real.log (n : ℝ)) ^ 2 := by
      have h1 : 1 ≤ manifoldStepConst d L r c5 C_A C_B * Real.log (n : ℝ) :=
        (mul_inv_cancel₀ hstep_const_pos.ne').symm.trans_le
          (mul_le_mul_of_nonneg_left hKstep_log hstep_const_pos.le)
      exact h1.trans (mul_le_mul_of_nonneg_left (by nlinarith) hstep_const_pos.le)
    have hpow_log : (Real.log (n : ℝ)) ^ (4 * L + 1) =
        (Real.log (n : ℝ)) ^ 2 * (Real.log (n : ℝ)) ^ (4 * L - 1) := by
      rw [← pow_add]; congr 1; omega
    have hlog_inv : ((Real.log (n : ℝ)) ^ (4 * L + 1))⁻¹ ≤
        manifoldStepConst d L r c5 C_A C_B * ((Real.log (n : ℝ)) ^ (4 * L - 1))⁻¹ := by
      rw [hpow_log, mul_inv]
      exact mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ (by positivity)).mpr hlog2)
        (by positivity)
    have hmid : (n : ℝ) ^ (-(1 / (2 * p + (dStar : ℝ)))) * ((Real.log (n : ℝ)) ^ (4 * L + 1))⁻¹ ≤
        manifoldStepConst d L r c5 C_A C_B * ((Real.log (n : ℝ)) ^ (4 * L - 1))⁻¹ *
          (n : ℝ) ^ (-(1 / (2 * p + (dStar : ℝ)))) :=
      (mul_le_mul_of_nonneg_left hlog_inv (Real.rpow_nonneg hn_pos.le _)).trans_eq (by ring)
    exact hδ_le.trans (hmid.trans hstep_lb)
  have hx_step : ∀ i, x i ∈ deltaNeighborhood M (stepLength d L r k A_bd B_bd C_bd δ / 2) :=
    fun i ↦ deltaNeighborhood_mono hδ_step (hx i)
  have hle15 := le15_of_sparse (r_n := r_n) (k := k) hd hL hr hk1 hβ1 hA1 hB1 hC1
    hδ_pos hδ1 hM x hx_step
  have hanti := empLpCoveringNumber_anti (1 : ℝ) (min_le_left (u / (80 * β)) 1)
    (truncClass β (boundedSparseNetClass d L r_n r A_bd B_bd C_bd)) x
  refine ⟨ne_top_of_le_ne_top hle15.1 hanti, ?_⟩
  have hCd_le : (C_bd / δ) ^ ((dStar : ℝ) / k) ≤ Real.exp (dStar : ℝ) :=
    rpow_div_k_le_exp hn1_nat hk1 hC_div hδ_pos (by linarith) hk_ge
  have hA_pow := rpow_A_bd_le hn1_nat hA1 hA_le
  have hB_pow := rpow_B_bd_le (m := (L - 1) * dStar) hn1_nat hB1 hB_le
  have hk_pow : (k : ℝ) ^ (3 * L * dStar + d) ≤
      (c5 + 3) ^ (3 * L * dStar + d) * (Real.log (n : ℝ)) ^ (3 * L * dStar + d) :=
    (pow_le_pow_left₀ (by positivity) hk_le_log _).trans_eq (mul_pow _ _ _)
  have hlog_sum : (Real.log (n : ℝ)) ^ (3 * L * dStar + d) * (Real.log (n : ℝ)) ^ dStar *
      (Real.log (n : ℝ)) ^ ((L - 1) * dStar) = (Real.log (n : ℝ)) ^ (4 * dStar * L + d) :=
    log_pow_three_four hL (Real.log (n : ℝ))
  let E_bd := C_exp * (Real.log (n : ℝ)) ^ (4 * dStar * L + d) *
    (n : ℝ) ^ ((dStar : ℝ) / (2 * p + (dStar : ℝ)))
  have hexp_le : le15_const d r L cHi s * (k : ℝ) ^ (3 * L * dStar + d) * A_bd ^ dStar *
        B_bd ^ ((L - 1) * dStar) * (C_bd / δ) ^ ((dStar : ℝ) / k) ≤ E_bd := by
    have hle15_cHi : le15_const d r L cHi s ≤ le15_const d r L (max cHi 0) s := by
      rw [le15_const_def, le15_const_def]; gcongr; exact le_max_left _ _
    have hle15_nn' : 0 ≤ le15_const d r L (max cHi 0) s :=
      (le15_const_pos (le_max_right _ _) d r L s).le
    have h1 : le15_const d r L cHi s * (k : ℝ) ^ (3 * L * dStar + d) * A_bd ^ dStar *
          B_bd ^ ((L - 1) * dStar) * (C_bd / δ) ^ ((dStar : ℝ) / k) ≤
        le15_const d r L (max cHi 0) s *
          ((c5 + 3) ^ (3 * L * dStar + d) * (Real.log (n : ℝ)) ^ (3 * L * dStar + d)) *
          (C_A1 ^ dStar * (Real.log (n : ℝ)) ^ dStar *
            (n : ℝ) ^ ((dStar : ℝ) / (2 * p + (dStar : ℝ)))) *
          (C_B1 ^ ((L - 1) * dStar) * (Real.log (n : ℝ)) ^ ((L - 1) * dStar)) *
          Real.exp (dStar : ℝ) :=
      mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul hle15_cHi hk_pow (by positivity) hle15_nn')
        hA_pow (by positivity) (by positivity)) hB_pow (by positivity) (by positivity))
        hCd_le (by positivity) (by positivity)
    refine h1.trans_eq ?_
    dsimp only [E_bd, C_exp]
    linear_combination
      (le15_const d r L (max cHi 0) s * (c5 + 3) ^ (3 * L * dStar + d) *
        C_A1 ^ dStar * C_B1 ^ ((L - 1) * dStar) * Real.exp (dStar : ℝ) *
        (n : ℝ) ^ ((dStar : ℝ) / (2 * p + (dStar : ℝ)))) * hlog_sum
  have hpow_le := rpow_base_le_n_sq hn1_nat hβ1 hδ_pos hδ1 hbase_le hexp_le (by positivity)
  exact (Nat.cast_le.mpr (ENat.toNat_le_toNat hanti hle15.1)).trans
    (hle15.2.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity)))

end RiskTerm2Bounds

end Papers.arxiv_2608_25743
