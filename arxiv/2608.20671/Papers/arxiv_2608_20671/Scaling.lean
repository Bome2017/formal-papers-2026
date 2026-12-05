module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuma Imamura, "Bootstrapping Mutual
   Attestation with Kleene's Second Recursion Theorem", arXiv:2608.20671 (v1),
   https://arxiv.org/abs/2608.20671v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Data.Fintype.BigOperators
public import Papers.arxiv_2608_20671.Transpiler

import Mathlib.Algebra.BigOperators.Fin

/-!
# Transpilation Byte-Size Scaling Bounds

This module formalizes Section 4.1 (`\label{sec:cost}`, lines 594–616) of Takuma Imamura,
*Bootstrapping Mutual Attestation with Kleene's Second Recursion Theorem* (`arXiv:2608.20671v1`):
both explicit linear inequalities and `Asymptotics.IsTheta` scaling laws for the embedded record
size $|d| = \Theta(T)$, per-node emitted size $|e_N| = \Theta(T)$, and total emitted family size
$\sum_{N \in \mathcal{N}} |e_N| = \Theta(k T)$, where $T$ is the total template byte size and $k$
is the number of nodes.

## Main declarations

- `Papers.arxiv_2608_20671.templateByteSize`,
  `Papers.arxiv_2608_20671.transpilerSizeUpperFactor`,
  `Papers.arxiv_2608_20671.card_le_templateByteSize`
- `Papers.arxiv_2608_20671.transpileData_length_bounds`,
  `Papers.arxiv_2608_20671.emittedNode_length_bounds`,
  `Papers.arxiv_2608_20671.total_emitted_length_bounds`
- `Papers.arxiv_2608_20671.transpileData_length_isTheta_top`,
  `Papers.arxiv_2608_20671.emittedNode_length_isTheta_top`,
  `Papers.arxiv_2608_20671.total_emitted_length_isTheta_top`,
  `Papers.arxiv_2608_20671.transpileData_length_isTheta`,
  `Papers.arxiv_2608_20671.emittedNode_length_isTheta`,
  `Papers.arxiv_2608_20671.total_emitted_length_isTheta`

## Source correspondence

- `main.tex` (`arXiv:2608.20671v1`):
  - `\label{sec:cost}` (Section 4.1, lines 594–616): `templateByteSize`,
    `transpileData_length_bounds`, `emittedNode_length_bounds`, `total_emitted_length_bounds`,
    `transpileData_length_isTheta_top`, `emittedNode_length_isTheta_top`,
    `total_emitted_length_isTheta_top`, `transpileData_length_isTheta`,
    `emittedNode_length_isTheta`, `total_emitted_length_isTheta`.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Finset

namespace Papers.arxiv_2608_20671

/-- Total byte size $T(\tau) := \sum_{i : \mathrm{Fin}\,k} (|\mathrm{id}(i)| + |P_i|)$ of a
`NodeTemplate` (Section 4.1, line 607). -/
def templateByteSize {k : ℕ} (τ : NodeTemplate (Fin k)) : ℕ :=
  ∑ i : Fin k, ((τ.nodeId i).length + (rawBody τ.nodeId (τ.body i)).length)

/-- Definitional unfolding of `templateByteSize`. -/
lemma templateByteSize_def {k : ℕ} (τ : NodeTemplate (Fin k)) :
    templateByteSize τ =
      ∑ i : Fin k, ((τ.nodeId i).length + (rawBody τ.nodeId (τ.body i)).length) := by
  rfl

/-- Constant linear upper-bound factor on transpilation blowup. -/
def transpilerSizeUpperFactor : ℕ :=
  4 * (sharedHeader.length + sharedFramework.length +
    selfAssignPrefix.length + selfAssignSuffix.length +
    dataAssignPrefix.length + dataAssignSuffix.length +
    (1 + renderCallPrefix.length + renderCallSuffix.length) + 32)

/-- For any template `τ : NodeTemplate (Fin k)`, `k ≤ templateByteSize τ` because each node
identifier has byte length `≥ 1`. -/
theorem card_le_templateByteSize {k : ℕ} (τ : NodeTemplate (Fin k)) :
    k ≤ templateByteSize τ := by
  calc k = ∑ _ : Fin k, 1 := by simp
    _ ≤ ∑ i : Fin k, ((τ.nodeId i).length + (rawBody τ.nodeId (τ.body i)).length) :=
      Finset.sum_le_sum fun i _ ↦ Nat.le_add_right_of_le (τ.nodeId_nonempty i)

private lemma list_finRange_map_sum :
    ∀ {k : ℕ} (g : Fin k → ℕ), ((List.finRange k).map g).sum = ∑ i : Fin k, g i
  | 0, g => by simp
  | k + 1, g => by
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map,
      list_finRange_map_sum (g ∘ Fin.succ), Fin.sum_univ_succ]
    rfl

/-- **Linear Byte-Size Bounds for Embedded Record `d`** (Section 4.1, eq. `|d| = Θ(T)`):
for every nonempty template `τ`, `templateByteSize τ ≤ (transpileData τ).length` and
`(transpileData τ).length ≤ transpilerSizeUpperFactor * templateByteSize τ`. -/
theorem transpileData_length_bounds {k : ℕ} (hk : 0 < k) (τ : NodeTemplate (Fin k)) :
    templateByteSize τ ≤ (transpileData τ).length ∧
      (transpileData τ).length ≤ transpilerSizeUpperFactor * templateByteSize τ := by
  obtain ⟨hH, hF, hRP, hRS, hSP, hSS, hDP, hDS⟩ := fixed_wrapper_lengths
  have hkT : k ≤ templateByteSize τ := card_le_templateByteSize τ
  have hT_pos : 1 ≤ templateByteSize τ := le_trans hk hkT
  have hsum_rw :
      ∑ i : Fin k, ((τ.nodeId i).length + (rewriteBody τ.nodeId (τ.body i)).length) ≤
        (1 + renderCallPrefix.length + renderCallSuffix.length) * templateByteSize τ := by
    calc ∑ i : Fin k, ((τ.nodeId i).length + (rewriteBody τ.nodeId (τ.body i)).length)
      _ ≤ ∑ i : Fin k, ((1 + renderCallPrefix.length + renderCallSuffix.length) *
            ((τ.nodeId i).length + (rawBody τ.nodeId (τ.body i)).length)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hb := (rewriteBody_length_bounds τ.nodeId_nonempty (τ.body i)).2
          have h1 : (τ.nodeId i).length ≤
              (1 + renderCallPrefix.length + renderCallSuffix.length) * (τ.nodeId i).length :=
            Nat.le_mul_of_pos_left _ (by omega)
          rw [Nat.mul_add]
          exact Nat.add_le_add h1 hb
      _ = (1 + renderCallPrefix.length + renderCallSuffix.length) * templateByteSize τ := by
          rw [← Finset.mul_sum, templateByteSize]
  have hsum_ge : templateByteSize τ ≤
      ∑ i : Fin k, ((τ.nodeId i).length + (rewriteBody τ.nodeId (τ.body i)).length) :=
    Finset.sum_le_sum fun i _ ↦
      Nat.add_le_add_left (rewriteBody_length_bounds τ.nodeId_nonempty (τ.body i)).1 _
  have hlist_sum :
      (((List.finRange k).map fun i ↦ (τ.nodeId i, rewriteBody τ.nodeId (τ.body i))).map
        fun p ↦ p.1.length + p.2.length).sum =
      ∑ i : Fin k, ((τ.nodeId i).length + (rewriteBody τ.nodeId (τ.body i)).length) := by
    rw [List.map_map]
    exact list_finRange_map_sum fun i ↦
      (τ.nodeId i).length + (rewriteBody τ.nodeId (τ.body i)).length
  have hbd := transpileData_length_entry_bounds τ
  dsimp only at hbd
  rw [hlist_sum] at hbd
  have hfac_val : transpilerSizeUpperFactor = 384 := by
    unfold transpilerSizeUpperFactor
    rw [hH, hF, hSP, hSS, hDP, hDS, hRP, hRS]
  refine ⟨le_trans hsum_ge hbd.1, ?_⟩
  rw [hH, hF] at hbd
  rw [hRP, hRS] at hsum_rw
  rw [hfac_val]
  omega

/-- **Linear Byte-Size Bounds for Each Emitted Node `e_N`** (Section 4.1, eq. `|e_N| = Θ(T)`):
for every nonempty template `τ` and every node `i : Fin k`,
`templateByteSize τ ≤ (emittedNode τ i).length` and
`(emittedNode τ i).length ≤ 2 * transpilerSizeUpperFactor * templateByteSize τ`. -/
theorem emittedNode_length_bounds {k : ℕ} (hk : 0 < k) (τ : NodeTemplate (Fin k)) (i : Fin k) :
    templateByteSize τ ≤ (emittedNode τ i).length ∧
      (emittedNode τ i).length ≤ 2 * transpilerSizeUpperFactor * templateByteSize τ := by
  obtain ⟨hH, hF, hRP, hRS, hSP, hSS, hDP, hDS⟩ := fixed_wrapper_lengths
  have hd := transpileData_length_bounds hk τ
  have he := emittedNode_length_entry_bounds τ i
  have hT_pos : 1 ≤ templateByteSize τ := le_trans hk (card_le_templateByteSize τ)
  have hid_le : (τ.nodeId i).length ≤ templateByteSize τ := by
    calc (τ.nodeId i).length
      _ ≤ (τ.nodeId i).length + (rawBody τ.nodeId (τ.body i)).length := Nat.le_add_right _ _
      _ ≤ templateByteSize τ :=
        Finset.single_le_sum
          (f := fun j ↦ (τ.nodeId j).length + (rawBody τ.nodeId (τ.body j)).length)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hbody_le : (rewriteBody τ.nodeId (τ.body i)).length ≤
      (1 + renderCallPrefix.length + renderCallSuffix.length) * templateByteSize τ := by
    calc (rewriteBody τ.nodeId (τ.body i)).length
      _ ≤ (1 + renderCallPrefix.length + renderCallSuffix.length) *
            (rawBody τ.nodeId (τ.body i)).length :=
        (rewriteBody_length_bounds τ.nodeId_nonempty (τ.body i)).2
      _ ≤ (1 + renderCallPrefix.length + renderCallSuffix.length) * templateByteSize τ := by
        refine Nat.mul_le_mul_left _ ?_
        calc (rawBody τ.nodeId (τ.body i)).length
          _ ≤ (τ.nodeId i).length + (rawBody τ.nodeId (τ.body i)).length := Nat.le_add_left _ _
          _ ≤ templateByteSize τ :=
            Finset.single_le_sum
              (f := fun j ↦ (τ.nodeId j).length + (rawBody τ.nodeId (τ.body j)).length)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hfac_val : transpilerSizeUpperFactor = 384 := by
    unfold transpilerSizeUpperFactor
    rw [hH, hF, hSP, hSS, hDP, hDS, hRP, hRS]
  refine ⟨le_trans hd.1 he.1, ?_⟩
  rw [hH, hF, hSP, hSS, hDP, hDS] at he
  rw [hRP, hRS] at hbody_le
  rw [hfac_val] at hd ⊢
  omega

/-- **Linear Byte-Size Bounds for Total Emitted Family `∑ |e_N|`** (Section 4.1,
eq. `∑ |e_N| = Θ(k T)`): for every nonempty template `τ`,
`k * templateByteSize τ ≤ ∑ i : Fin k, (emittedNode τ i).length` and
`∑ i : Fin k, (emittedNode τ i).length ≤ 2 * transpilerSizeUpperFactor * (k * templateByteSize τ)`.
-/
theorem total_emitted_length_bounds {k : ℕ} (hk : 0 < k) (τ : NodeTemplate (Fin k)) :
    k * templateByteSize τ ≤ ∑ i : Fin k, (emittedNode τ i).length ∧
      ∑ i : Fin k, (emittedNode τ i).length ≤
        2 * transpilerSizeUpperFactor * (k * templateByteSize τ) := by
  refine ⟨?_, ?_⟩
  · calc k * templateByteSize τ = ∑ _ : Fin k, templateByteSize τ := by simp
      _ ≤ ∑ i : Fin k, (emittedNode τ i).length :=
        Finset.sum_le_sum fun i _ ↦ (emittedNode_length_bounds hk τ i).1
  · calc ∑ i : Fin k, (emittedNode τ i).length
      _ ≤ ∑ _ : Fin k, 2 * transpilerSizeUpperFactor * templateByteSize τ :=
        Finset.sum_le_sum fun i _ ↦ (emittedNode_length_bounds hk τ i).2
      _ = 2 * transpilerSizeUpperFactor * (k * templateByteSize τ) := by
        simp [Nat.mul_left_comm, Nat.mul_assoc]

/-- **Uniform `Θ(T)` Scaling of Embedded Record Size `|d|`** over the space of all nonempty
templates `Σ k : {k : ℕ // 0 < k}, NodeTemplate (Fin k.1)` (`Asymptotics.IsTheta` on `⊤`,
Section 4.1, line 611). -/
theorem transpileData_length_isTheta_top :
    (fun p : Σ k : {k : ℕ // 0 < k}, NodeTemplate (Fin k.1) ↦
      ((transpileData p.2).length : ℝ)) =Θ[⊤]
    (fun p : Σ k : {k : ℕ // 0 < k}, NodeTemplate (Fin k.1) ↦
      (templateByteSize p.2 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · refine IsBigO.of_bound (transpilerSizeUpperFactor : ℝ)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have hb : ((transpileData p.2).length : ℝ) ≤
        (transpilerSizeUpperFactor : ℝ) * (templateByteSize p.2 : ℝ) := by
      exact_mod_cast (transpileData_length_bounds p.1.2 p.2).2
    simpa only [Real.norm_natCast] using hb
  · refine IsBigO.of_bound 1 (Filter.Eventually.of_forall fun p ↦ ?_)
    have hb : (templateByteSize p.2 : ℝ) ≤ ((transpileData p.2).length : ℝ) := by
      exact_mod_cast (transpileData_length_bounds p.1.2 p.2).1
    simpa only [Real.norm_natCast, one_mul] using hb

/-- **Uniform `Θ(T)` Scaling of Individual Emitted Node Size `|e_N|`** over the space of all
pointed nonempty templates (`Asymptotics.IsTheta` on `⊤`, Section 4.1, line 612). -/
theorem emittedNode_length_isTheta_top :
    (fun p : Σ k : {k : ℕ // 0 < k}, NodeTemplate (Fin k.1) × Fin k.1 ↦
      ((emittedNode p.2.1 p.2.2).length : ℝ)) =Θ[⊤]
    (fun p : Σ k : {k : ℕ // 0 < k}, NodeTemplate (Fin k.1) × Fin k.1 ↦
      (templateByteSize p.2.1 : ℝ)) := by
  refine ⟨?_, ?_⟩
  · refine IsBigO.of_bound (2 * transpilerSizeUpperFactor : ℝ)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have hb : ((emittedNode p.2.1 p.2.2).length : ℝ) ≤
        (2 * transpilerSizeUpperFactor : ℝ) * (templateByteSize p.2.1 : ℝ) := by
      exact_mod_cast (emittedNode_length_bounds p.1.2 p.2.1 p.2.2).2
    simpa only [Real.norm_natCast] using hb
  · refine IsBigO.of_bound 1 (Filter.Eventually.of_forall fun p ↦ ?_)
    have hb : (templateByteSize p.2.1 : ℝ) ≤ ((emittedNode p.2.1 p.2.2).length : ℝ) := by
      exact_mod_cast (emittedNode_length_bounds p.1.2 p.2.1 p.2.2).1
    simpa only [Real.norm_natCast, one_mul] using hb

/-- **Uniform `Θ(k T)` Scaling of Total Emitted Family Size `∑ |e_N|`** over the space of all
nonempty templates (`Asymptotics.IsTheta` on `⊤`, Section 4.1, line 613). -/
theorem total_emitted_length_isTheta_top :
    (fun p : Σ k : {k : ℕ // 0 < k}, NodeTemplate (Fin k.1) ↦
      ((∑ i : Fin p.1.1, (emittedNode p.2 i).length : ℕ) : ℝ)) =Θ[⊤]
    (fun p : Σ k : {k : ℕ // 0 < k}, NodeTemplate (Fin k.1) ↦
      ((p.1.1 : ℝ) * (templateByteSize p.2 : ℝ))) := by
  refine ⟨?_, ?_⟩
  · refine IsBigO.of_bound (2 * transpilerSizeUpperFactor : ℝ)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have hb : ((∑ i : Fin p.1.1, (emittedNode p.2 i).length : ℕ) : ℝ) ≤
        (2 * transpilerSizeUpperFactor : ℝ) * ((p.1.1 : ℝ) * (templateByteSize p.2 : ℝ)) := by
      exact_mod_cast (total_emitted_length_bounds p.1.2 p.2).2
    rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
    exact hb
  · refine IsBigO.of_bound 1 (Filter.Eventually.of_forall fun p ↦ ?_)
    have hb : ((p.1.1 : ℝ) * (templateByteSize p.2 : ℝ)) ≤
        ((∑ i : Fin p.1.1, (emittedNode p.2 i).length : ℕ) : ℝ) := by
      exact_mod_cast (total_emitted_length_bounds p.1.2 p.2).1
    rw [Real.norm_of_nonneg (by positivity), one_mul, Real.norm_natCast]
    exact hb

/-- **Sequential `Θ(T)` Scaling of Embedded Record Size `|d|`** (`Asymptotics.IsTheta` along
`atTop`, Section 4.1, line 611). -/
theorem transpileData_length_isTheta {k : ℕ → ℕ} (hk : ∀ m : ℕ, 0 < k m)
    (τ : ∀ m : ℕ, NodeTemplate (Fin (k m))) :
    (fun m : ℕ ↦ ((transpileData (τ m)).length : ℝ)) =Θ[atTop]
      (fun m : ℕ ↦ (templateByteSize (τ m) : ℝ)) :=
  IsTheta.comp_tendsto transpileData_length_isTheta_top
    (k := fun m : ℕ ↦ (⟨⟨k m, hk m⟩, τ m⟩ : Σ k : {k : ℕ // 0 < k}, NodeTemplate (Fin k.1)))
    le_top

/-- **Sequential `Θ(T)` Scaling of Individual Emitted Node Size `|e_N|`** (`Asymptotics.IsTheta`
along `atTop`, Section 4.1, line 612). -/
theorem emittedNode_length_isTheta {k : ℕ → ℕ} (hk : ∀ m : ℕ, 0 < k m)
    (τ : ∀ m : ℕ, NodeTemplate (Fin (k m))) (i : ∀ m : ℕ, Fin (k m)) :
    (fun m : ℕ ↦ ((emittedNode (τ m) (i m)).length : ℝ)) =Θ[atTop]
      (fun m : ℕ ↦ (templateByteSize (τ m) : ℝ)) :=
  IsTheta.comp_tendsto emittedNode_length_isTheta_top
    (k := fun m : ℕ ↦
      (⟨⟨k m, hk m⟩, (τ m, i m)⟩ : Σ k : {k : ℕ // 0 < k}, NodeTemplate (Fin k.1) × Fin k.1))
    le_top

/-- **Sequential `Θ(k T)` Scaling of Total Emitted Family Size `∑ |e_N|`** (`Asymptotics.IsTheta`
along `atTop`, Section 4.1, line 613). -/
theorem total_emitted_length_isTheta {k : ℕ → ℕ} (hk : ∀ m : ℕ, 0 < k m)
    (τ : ∀ m : ℕ, NodeTemplate (Fin (k m))) :
    (fun m : ℕ ↦ ((∑ i : Fin (k m), (emittedNode (τ m) i).length : ℕ) : ℝ)) =Θ[atTop]
      (fun m : ℕ ↦ ((k m : ℝ) * (templateByteSize (τ m) : ℝ))) :=
  IsTheta.comp_tendsto total_emitted_length_isTheta_top
    (k := fun m : ℕ ↦ (⟨⟨k m, hk m⟩, τ m⟩ : Σ k : {k : ℕ // 0 < k}, NodeTemplate (Fin k.1)))
    le_top

end Papers.arxiv_2608_20671
