module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasis Kratsios, Gregory Cousins, Haitz
   Sáez de Ocáriz Borde, Bum Jun Kim, Simone Brugiapaglia, "Every Feedforward Neural Network
   Definable in an o-Minimal Structure Has Finite Sample Complexity", arXiv:2605.07097 (v1),
   https://arxiv.org/abs/2605.07097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.AnalyticOMinimality.WilkieExponential
public import Papers.arxiv_2605_07097.Defs

/-!
# Definability of Multivariate Gating, Softmax, and Multi-Head Attention Layers

Formalizes the multivariate gating and attention building blocks in Section 4.1 and Appendix B.3
of Kratsios, Cousins, Sáez de Ocáriz Borde, Kim, and Brugiapaglia (`arXiv:2605.07097v1`):
multivariate piecewise-affine gating (maxout and polyhedral winner-take-all routing), softmax and
softmax aggregation, multi-head self-attention (in both column-vector and row-vector conventions),
multi-head cross-attention, and sliding-window self-attention.

## Main declarations

- **Piecewise-affine gating**: `maxoutMap`, `packMaxoutWeights`, `maxoutJointMap`,
  `isDefinableMap_maxoutJointMap_semialgebraic`, `isDefinableMap_maxoutJointMap`,
  `IsPolyhedralSet`, `IsPolyhedralPartition`, `piecewiseAffineMap`, `piecewiseAffineJointMap`,
  `isDefinableMap_piecewiseAffineMap`, `isDefinableMap_piecewiseAffineJointMap`,
  `winnerTakeAllCell`, `isPolyhedralPartition_winnerTakeAllCell`.
- **Softmax and attention layers**: `softmaxMap`, `softmaxAggMap`, `isDefinableMap_softmaxMap`,
  `isDefinableMap_softmaxAggMap`, `attnWeight`, `attnHead`, `multiHeadAttention`,
  `multiHeadAttentionFlat`, `isDefinableMap_multiHeadAttentionFlat`, `rowAttnWeight`,
  `rowAttnHead`, `rowMultiHeadAttention`, `isDefinableFun_rowMultiHeadAttention`,
  `crossAttnWeight`, `crossAttnHead`, `multiHeadCrossAttention`, `multiHeadCrossAttentionFlat`,
  `isDefinableMap_multiHeadCrossAttentionFlat`, `slidingWindowAttnWeight`,
  `slidingWindowAttnHead`, `slidingWindowMHA`, `slidingWindowMHAFlat`,
  `isDefinableMap_slidingWindowMHAFlat`.

## Source correspondence

- `00___arxiv.tex` (`arXiv:2605.07097v1`):
  - `\label{prop:piecewise_affine_gating}` (`L673-688`, proof `L2617-2653`): `maxoutMap`,
    `maxoutJointMap`, `isDefinableMap_maxoutJointMap_semialgebraic`,
    `isDefinableMap_maxoutJointMap`, `IsPolyhedralSet`, `IsPolyhedralPartition`,
    `piecewiseAffineMap`, `piecewiseAffineJointMap`, `isDefinableMap_piecewiseAffineMap`,
    `isDefinableMap_piecewiseAffineJointMap`.
  - `\label{prop:softmax_definable}` (`L2655-2691`): `softmaxMap`, `softmaxAggMap`,
    `isDefinableMap_softmaxMap`, `isDefinableMap_softmaxAggMap`.
  - `\label{prop:multihead_attention_definable}` (`L714-750`, proof `L2695-2735`, row-wise form
    `L1030-1054`): `attnWeight`, `attnHead`, `multiHeadAttention`, `multiHeadAttentionFlat`,
    `isDefinableMap_multiHeadAttentionFlat`, `rowAttnWeight`, `rowAttnHead`,
    `rowMultiHeadAttention`, `isDefinableFun_rowMultiHeadAttention`.
  - `\label{cor:multihead_cross_attention_definable}` (`L2748-2789`): `crossAttnWeight`,
    `crossAttnHead`, `multiHeadCrossAttention`, `multiHeadCrossAttentionFlat`,
    `isDefinableMap_multiHeadCrossAttentionFlat`.
  - `\label{cor:sliding_window_attention_definable}` (`L2791-2819`): `slidingWindowAttnWeight`,
    `slidingWindowAttnHead`, `slidingWindowMHA`, `slidingWindowMHAFlat`,
    `isDefinableMap_slidingWindowMHAFlat`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_07097

open Set Finset Function
open Real (OMinimalStructure)

/-! ### Internal Definability Combinators -/

private theorem isDefinableFun_finset_sup' {S : OMinimalStructure} {ι : Type*} {n : ℕ}
    (s : Finset ι) (hs : s.Nonempty) {U : Set (Fin n → ℝ)}
    {F : ι → (Fin n → ℝ) → ℝ} (hF : ∀ i ∈ s, S.IsDefinableFun U (F i)) :
    S.IsDefinableFun U (fun x ↦ s.sup' hs (fun i ↦ F i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    refine (hF a (Finset.mem_singleton_self a)).congr fun x _ ↦ ?_
    exact (Finset.sup'_singleton (f := fun i ↦ F i x)).symm
  | cons a t hat ht ih =>
    have ha : S.IsDefinableFun U (F a) := hF a (Finset.mem_cons_self a t)
    have hrest : S.IsDefinableFun U (fun x ↦ t.sup' ht (fun i ↦ F i x)) :=
      ih fun i hi ↦ hF i (Finset.mem_cons_of_mem hi)
    refine (ha.sup hrest).congr fun x _ ↦ ?_
    exact (Finset.sup'_cons ht (f := fun i ↦ F i x)).symm

private theorem isDefinableFun_exp_comp {S : OMinimalStructure}
    (hExp : Real.expOMinimalStructure ≤ S) {n : ℕ} {U : Set (Fin n → ℝ)}
    {g : (Fin n → ℝ) → ℝ} (hg : S.IsDefinableFun U g) :
    S.IsDefinableFun U (fun x ↦ Real.exp (g x)) := by
  have hexp : S.IsDefinableFun Set.univ (fun v : Fin 1 → ℝ ↦ Real.exp (v 0)) :=
    isDefinableFun_of_le hExp isDefinableFun_exp_expOMinimalStructure
  have hmap : S.IsDefinableMap U (fun x ↦ ![g x]) :=
    ⟨hg.definable_domain, fun i ↦ by fin_cases i; exact hg⟩
  exact (hexp.comp_map hmap (Set.mapsTo_univ _ _)).congr fun _ _ ↦ rfl

private theorem finset_sum_exp_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    0 < ∑ i ∈ s, Real.exp (f i) :=
  Finset.sum_pos (fun i _ ↦ Real.exp_pos (f i)) hs

private theorem isDefinableFun_finsetSoftmaxWeight {S : OMinimalStructure}
    (hExp : Real.expOMinimalStructure ≤ S) {ι : Type*} {n : ℕ} (s : Finset ι) (hs : s.Nonempty)
    {U : Set (Fin n → ℝ)} {score : ι → (Fin n → ℝ) → ℝ}
    (hscore : ∀ k ∈ s, S.IsDefinableFun U (score k)) {k : ι} (hk : k ∈ s) :
    S.IsDefinableFun U
      (fun x ↦ Real.exp (score k x) / ∑ j ∈ s, Real.exp (score j x)) := by
  have hU : S.IsDefinable U := (hscore k hk).definable_domain
  have hnum : S.IsDefinableFun U (fun x ↦ Real.exp (score k x)) :=
    isDefinableFun_exp_comp hExp (hscore k hk)
  have hden : S.IsDefinableFun U (fun x ↦ ∑ j ∈ s, Real.exp (score j x)) :=
    isDefinableFun_sum s hU fun j hj ↦ isDefinableFun_exp_comp hExp (hscore j hj)
  exact hnum.div hden fun x _ ↦ (finset_sum_exp_pos hs (fun j ↦ score j x)).ne'

/-! ### 1. Multivariate Piecewise-Affine Gating Layers (Maxout and Winner-Take-All) -/

/-- Multivariate maxout map `(x, a, b) ↦ max_{k ∈ Fin K} (∑_i a_{k, i} x_i + b_k)`. -/
def maxoutMap {d K : ℕ} (hK : 0 < K) (x : Fin d → ℝ) (a : Fin K → Fin d → ℝ)
    (b : Fin K → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun k ↦ ∑ i : Fin d, a k i * x i + b k)

lemma maxoutMap_def {d K : ℕ} (hK : 0 < K) (x : Fin d → ℝ) (a : Fin K → Fin d → ℝ)
    (b : Fin K → ℝ) :
    maxoutMap hK x a b =
      Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun k ↦ ∑ i : Fin d, a k i * x i + b k) := by
  rfl

@[simp] theorem maxoutMap_le_iff {d K : ℕ} (hK : 0 < K) {x : Fin d → ℝ}
    {a : Fin K → Fin d → ℝ} {b : Fin K → ℝ} {c : ℝ} :
    maxoutMap hK x a b ≤ c ↔ ∀ k : Fin K, ∑ i : Fin d, a k i * x i + b k ≤ c :=
  ⟨fun h k ↦ (Finset.le_sup' (f := fun j ↦ ∑ i : Fin d, a j i * x i + b j)
    (Finset.mem_univ k)).trans h, fun h ↦ Finset.sup'_le _ _ fun k _ ↦ h k⟩

/-- Every affine branch is bounded above by `maxoutMap`. -/
theorem le_maxoutMap {d K : ℕ} (hK : 0 < K) (x : Fin d → ℝ) (a : Fin K → Fin d → ℝ)
    (b : Fin K → ℝ) (k : Fin K) :
    ∑ i : Fin d, a k i * x i + b k ≤ maxoutMap hK x a b := by
  rw [maxoutMap_def]
  exact Finset.le_sup' (fun j ↦ ∑ i : Fin d, a j i * x i + b j) (Finset.mem_univ k)

/-- Pack maxout affine weights `(a, b) ∈ (ℝ^d × ℝ)^K` into `Fin (K * (d + 1)) → ℝ`. -/
def packMaxoutWeights {d K : ℕ} (a : Fin K → Fin d → ℝ) (b : Fin K → ℝ) :
    Fin (K * (d + 1)) → ℝ :=
  fun m ↦
    let p := finProdFinEquiv.symm m
    Fin.lastCases (b p.1) (a p.1) p.2

lemma packMaxoutWeights_def {d K : ℕ} (a : Fin K → Fin d → ℝ) (b : Fin K → ℝ)
    (m : Fin (K * (d + 1))) :
    packMaxoutWeights a b m =
      Fin.lastCases (b (finProdFinEquiv.symm m).1) (a (finProdFinEquiv.symm m).1)
        (finProdFinEquiv.symm m).2 := by rfl

@[simp] theorem packMaxoutWeights_castSucc {d K : ℕ} (a : Fin K → Fin d → ℝ) (b : Fin K → ℝ)
    (k : Fin K) (i : Fin d) :
    packMaxoutWeights a b (finProdFinEquiv (k, Fin.castSucc i)) = a k i := by
  simp [packMaxoutWeights]

@[simp] theorem packMaxoutWeights_last {d K : ℕ} (a : Fin K → Fin d → ℝ) (b : Fin K → ℝ)
    (k : Fin K) :
    packMaxoutWeights a b (finProdFinEquiv (k, Fin.last d)) = b k := by
  simp [packMaxoutWeights]

/-- Uncurried Euclidean maxout map `ℝ^{d + K(d + 1)} → ℝ^1` jointly in inputs and parameters. -/
def maxoutJointMap {d K : ℕ} (hK : 0 < K) (z : Fin (d + K * (d + 1)) → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ maxoutMap hK (OMinimalStructure.splitLeft z)
    (fun k i ↦ OMinimalStructure.splitRight z (finProdFinEquiv (k, Fin.castSucc i)))
    (fun k ↦ OMinimalStructure.splitRight z (finProdFinEquiv (k, Fin.last d)))

lemma maxoutJointMap_def {d K : ℕ} (hK : 0 < K) (z : Fin (d + K * (d + 1)) → ℝ) :
    maxoutJointMap hK z =
      fun _ ↦ maxoutMap hK (OMinimalStructure.splitLeft z)
        (fun k i ↦ OMinimalStructure.splitRight z (finProdFinEquiv (k, Fin.castSucc i)))
        (fun k ↦ OMinimalStructure.splitRight z (finProdFinEquiv (k, Fin.last d))) := by rfl

@[simp] theorem maxoutJointMap_apply {d K : ℕ} (hK : 0 < K) (z : Fin (d + K * (d + 1)) → ℝ)
    (j : Fin 1) :
    maxoutJointMap hK z j =
      maxoutMap hK (OMinimalStructure.splitLeft z)
        (fun k i ↦ OMinimalStructure.splitRight z (finProdFinEquiv (k, Fin.castSucc i)))
        (fun k ↦ OMinimalStructure.splitRight z (finProdFinEquiv (k, Fin.last d))) := by rfl

/-- Evaluating `maxoutJointMap` on `Fin.append x (packMaxoutWeights a b)` recovers `maxoutMap`. -/
theorem maxoutJointMap_append_pack {d K : ℕ} (hK : 0 < K) (x : Fin d → ℝ)
    (a : Fin K → Fin d → ℝ) (b : Fin K → ℝ) (j : Fin 1) :
    maxoutJointMap hK (Fin.append x (packMaxoutWeights a b)) j = maxoutMap hK x a b := by
  simp [maxoutJointMap_apply]

/-- Joint semialgebraic definability of `maxoutJointMap` on `ℝ^{d + K(d + 1)}`. -/
theorem isDefinableMap_maxoutJointMap_semialgebraic {d K : ℕ} (hK : 0 < K) :
    Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ (maxoutJointMap (d := d) hK) := by
  have hU := OMinimalStructure.IsDefinable.univ Real.semialgebraicOMinimalStructure
    (d + K * (d + 1))
  refine ⟨hU, fun _ ↦ isDefinableFun_finset_sup' Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    fun k _ ↦ ?_⟩
  have hlin : Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
      (fun z : Fin (d + K * (d + 1)) → ℝ ↦ ∑ i : Fin d,
        OMinimalStructure.splitRight z (finProdFinEquiv (k, Fin.castSucc i)) *
          OMinimalStructure.splitLeft z i) :=
    isDefinableFun_sum Finset.univ hU fun i _ ↦
      (OMinimalStructure.IsDefinableFun.proj hU
        (Fin.natAdd d (finProdFinEquiv (k, Fin.castSucc i)))).mul
        (OMinimalStructure.IsDefinableFun.proj hU (Fin.castAdd (K * (d + 1)) i))
  exact hlin.add (OMinimalStructure.IsDefinableFun.proj hU
    (Fin.natAdd d (finProdFinEquiv (k, Fin.last d))))

/-- Joint definability of `maxoutJointMap` in every o-minimal structure `S` expanding `ℝ`. -/
theorem isDefinableMap_maxoutJointMap (S : OMinimalStructure) {d K : ℕ} (hK : 0 < K) :
    S.IsDefinableMap Set.univ (maxoutJointMap (d := d) hK) :=
  isDefinableMap_of_semialgebraic S (isDefinableMap_maxoutJointMap_semialgebraic hK)

/-- Fixed-parameter semialgebraic definability of `x ↦ maxoutMap hK x a b` on `ℝ^d`. -/
theorem isDefinableFun_maxoutMap_semialgebraic {d K : ℕ} (hK : 0 < K)
    (a : Fin K → Fin d → ℝ) (b : Fin K → ℝ) :
    Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
      (fun x : Fin d → ℝ ↦ maxoutMap hK x a b) := by
  have hU := OMinimalStructure.IsDefinable.univ Real.semialgebraicOMinimalStructure d
  have hin := isDefinableMap_finAppend (isDefinableMap_id _ hU)
    (isDefinableMap_const _ hU (packMaxoutWeights a b))
  exact (((isDefinableMap_maxoutJointMap_semialgebraic hK).2 0).comp_map hin
    (Set.mapsTo_univ _ _)).congr fun x _ ↦ maxoutJointMap_append_pack hK x a b 0

/-- Fixed-parameter definability of `x ↦ maxoutMap hK x a b` in every o-minimal structure `S`. -/
theorem isDefinableFun_maxoutMap (S : OMinimalStructure) {d K : ℕ} (hK : 0 < K)
    (a : Fin K → Fin d → ℝ) (b : Fin K → ℝ) :
    S.IsDefinableFun Set.univ (fun x : Fin d → ℝ ↦ maxoutMap hK x a b) :=
  isDefinableFun_of_semialgebraic S (isDefinableFun_maxoutMap_semialgebraic hK a b)

/-- A subset `R ⊆ ℝ^d` is *polyhedral* if it is cut out by finitely many strict and non-strict
affine half-space inequalities `{x | ∑ i, c_i x_i < r}` and `{x | ∑ i, c_i x_i ≤ r}`. -/
def IsPolyhedralSet {d : ℕ} (R : Set (Fin d → ℝ)) : Prop :=
  ∃ (m n : ℕ) (cStrict : Fin m → Fin d → ℝ) (rStrict : Fin m → ℝ)
    (cWeak : Fin n → Fin d → ℝ) (rWeak : Fin n → ℝ),
    R = (⋂ j : Fin m, {x : Fin d → ℝ | ∑ i : Fin d, cStrict j i * x i < rStrict j}) ∩
      (⋂ k : Fin n, {x : Fin d → ℝ | ∑ i : Fin d, cWeak k i * x i ≤ rWeak k})

lemma isPolyhedralSet_def {d : ℕ} (R : Set (Fin d → ℝ)) :
    IsPolyhedralSet R =
      (∃ (m n : ℕ) (cStrict : Fin m → Fin d → ℝ) (rStrict : Fin m → ℝ)
        (cWeak : Fin n → Fin d → ℝ) (rWeak : Fin n → ℝ),
        R = (⋂ j : Fin m, {x : Fin d → ℝ | ∑ i : Fin d, cStrict j i * x i < rStrict j}) ∩
          (⋂ k : Fin n, {x : Fin d → ℝ | ∑ i : Fin d, cWeak k i * x i ≤ rWeak k})) := by rfl

@[simp] theorem isPolyhedralSet_iff {d : ℕ} {R : Set (Fin d → ℝ)} :
    IsPolyhedralSet R ↔
      ∃ (m n : ℕ) (cStrict : Fin m → Fin d → ℝ) (rStrict : Fin m → ℝ)
        (cWeak : Fin n → Fin d → ℝ) (rWeak : Fin n → ℝ),
        R = (⋂ j : Fin m, {x : Fin d → ℝ | ∑ i : Fin d, cStrict j i * x i < rStrict j}) ∩
          (⋂ k : Fin n, {x : Fin d → ℝ | ∑ i : Fin d, cWeak k i * x i ≤ rWeak k}) := by rfl

private theorem isDefinable_affine_le (S : OMinimalStructure) {d : ℕ} (c : Fin d → ℝ) (r : ℝ) :
    S.IsDefinable {x : Fin d → ℝ | ∑ i : Fin d, c i * x i ≤ r} := by
  have hU := OMinimalStructure.IsDefinable.univ S d
  have hlin : S.IsDefinableFun Set.univ (fun x : Fin d → ℝ ↦ ∑ i : Fin d, c i * x i) :=
    isDefinableFun_sum Finset.univ hU fun i _ ↦
      (OMinimalStructure.IsDefinableFun.const hU (c i)).mul
        (OMinimalStructure.IsDefinableFun.proj hU i)
  exact (OMinimalStructure.IsDefinable.le_fun hlin
    (OMinimalStructure.IsDefinableFun.const hU r)).of_eq (by ext x; simp)

private theorem isDefinable_affine_lt (S : OMinimalStructure) {d : ℕ} (c : Fin d → ℝ) (r : ℝ) :
    S.IsDefinable {x : Fin d → ℝ | ∑ i : Fin d, c i * x i < r} := by
  have hU := OMinimalStructure.IsDefinable.univ S d
  have hlin : S.IsDefinableFun Set.univ (fun x : Fin d → ℝ ↦ ∑ i : Fin d, c i * x i) :=
    isDefinableFun_sum Finset.univ hU fun i _ ↦
      (OMinimalStructure.IsDefinableFun.const hU (c i)).mul
        (OMinimalStructure.IsDefinableFun.proj hU i)
  exact (OMinimalStructure.IsDefinable.lt_fun hlin
    (OMinimalStructure.IsDefinableFun.const hU r)).of_eq (by ext x; simp)

/-- Every polyhedral subset of `ℝ^d` is definable in `Real.semialgebraicOMinimalStructure`. -/
theorem IsPolyhedralSet.isDefinable_semialgebraic {d : ℕ} {R : Set (Fin d → ℝ)}
    (hR : IsPolyhedralSet R) : Real.semialgebraicOMinimalStructure.IsDefinable R := by
  obtain ⟨m, n, cS, rS, cW, rW, rfl⟩ := isPolyhedralSet_iff.mp hR
  exact (OMinimalStructure.IsDefinable.iInter_fin fun j ↦
    isDefinable_affine_lt Real.semialgebraicOMinimalStructure (cS j) (rS j)).inter
    (OMinimalStructure.IsDefinable.iInter_fin fun k ↦
      isDefinable_affine_le Real.semialgebraicOMinimalStructure (cW k) (rW k))

/-- Every polyhedral subset of `ℝ^d` is semialgebraic (`TauCeti.IsSemialgebraic`). -/
theorem IsPolyhedralSet.isSemialgebraic {d : ℕ} {R : Set (Fin d → ℝ)} (hR : IsPolyhedralSet R) :
    TauCeti.IsSemialgebraic R :=
  Real.mem_semialgebraicOMinimalStructure_definableSets_iff.mp
    (OMinimalStructure.isDefinable_iff.mp hR.isDefinable_semialgebraic)

/-- Every polyhedral subset of `ℝ^d` is definable in every o-minimal structure `S` on `ℝ`. -/
theorem IsPolyhedralSet.isDefinable (S : OMinimalStructure) {d : ℕ} {R : Set (Fin d → ℝ)}
    (hR : IsPolyhedralSet R) : S.IsDefinable R :=
  isDefinable_of_le (semialgebraicOMinimalStructure_le S) hR.isDefinable_semialgebraic

/-- Finite polyhedral partition `R_1, ..., R_K` of `ℝ^d` into pairwise disjoint polyhedral cells
covering `ℝ^d`. -/
def IsPolyhedralPartition {d K : ℕ} (R : Fin K → Set (Fin d → ℝ)) : Prop :=
  (∀ k : Fin K, IsPolyhedralSet (R k)) ∧
    Pairwise (fun k₁ k₂ ↦ Disjoint (R k₁) (R k₂)) ∧ (⋃ k : Fin K, R k) = Set.univ

lemma isPolyhedralPartition_def {d K : ℕ} (R : Fin K → Set (Fin d → ℝ)) :
    IsPolyhedralPartition R =
      ((∀ k : Fin K, IsPolyhedralSet (R k)) ∧
        Pairwise (fun k₁ k₂ ↦ Disjoint (R k₁) (R k₂)) ∧ (⋃ k : Fin K, R k) = Set.univ) := by rfl

@[simp] theorem isPolyhedralPartition_iff {d K : ℕ} {R : Fin K → Set (Fin d → ℝ)} :
    IsPolyhedralPartition R ↔
      (∀ k : Fin K, IsPolyhedralSet (R k)) ∧
        Pairwise (fun k₁ k₂ ↦ Disjoint (R k₁) (R k₂)) ∧ (⋃ k : Fin K, R k) = Set.univ := by rfl

/-- Piecewise-affine gating map applying `x ↦ A_k x + b_k` (`ℝ^d → ℝ^m`) on cell `R_k`. -/
def piecewiseAffineMap {d m K : ℕ} (R : Fin K → Set (Fin d → ℝ))
    (A : Fin K → Fin m → Fin d → ℝ) (b : Fin K → Fin m → ℝ) (x : Fin d → ℝ) : Fin m → ℝ :=
  fun j ↦ ∑ k : Fin K, setIndicator (R k) x * (∑ i : Fin d, A k j i * x i + b k j)

lemma piecewiseAffineMap_def {d m K : ℕ} (R : Fin K → Set (Fin d → ℝ))
    (A : Fin K → Fin m → Fin d → ℝ) (b : Fin K → Fin m → ℝ) (x : Fin d → ℝ) :
    piecewiseAffineMap R A b x =
      fun j ↦ ∑ k : Fin K, setIndicator (R k) x * (∑ i : Fin d, A k j i * x i + b k j) := by rfl

@[simp] theorem piecewiseAffineMap_apply {d m K : ℕ} (R : Fin K → Set (Fin d → ℝ))
    (A : Fin K → Fin m → Fin d → ℝ) (b : Fin K → Fin m → ℝ) (x : Fin d → ℝ) (j : Fin m) :
    piecewiseAffineMap R A b x j =
      ∑ k : Fin K, setIndicator (R k) x * (∑ i : Fin d, A k j i * x i + b k j) := by rfl

/-- On cell `R k` of a pairwise-disjoint family `R`, `piecewiseAffineMap R A b` evaluates to the
`k`-th affine expert `x ↦ A_k x + b_k`. -/
theorem piecewiseAffineMap_of_mem {d m K : ℕ} {R : Fin K → Set (Fin d → ℝ)}
    (hdisj : Pairwise (fun k₁ k₂ ↦ Disjoint (R k₁) (R k₂)))
    (A : Fin K → Fin m → Fin d → ℝ) (b : Fin K → Fin m → ℝ) {k : Fin K} {x : Fin d → ℝ}
    (hx : x ∈ R k) :
    piecewiseAffineMap R A b x = fun j ↦ ∑ i : Fin d, A k j i * x i + b k j := by
  ext j
  rw [piecewiseAffineMap_apply, Finset.sum_eq_single k]
  · rw [setIndicator_of_mem hx, one_mul]
  · intro k' _ hk'
    have hnot : x ∉ R k' := Set.disjoint_left.mp (hdisj hk'.symm) hx
    rw [setIndicator_of_notMem hnot, zero_mul]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- Pack piecewise-affine expert parameters `(A_k, b_k)_{k=1}^K` into `Fin (K * (m * (d + 1))) → ℝ`.
-/
def packPiecewiseAffineWeights {d m K : ℕ} (A : Fin K → Fin m → Fin d → ℝ)
    (b : Fin K → Fin m → ℝ) : Fin (K * (m * (d + 1))) → ℝ :=
  fun idx ↦
    let p₁ := finProdFinEquiv.symm idx
    let p₂ := finProdFinEquiv.symm p₁.2
    Fin.lastCases (b p₁.1 p₂.1) (A p₁.1 p₂.1) p₂.2

lemma packPiecewiseAffineWeights_def {d m K : ℕ} (A : Fin K → Fin m → Fin d → ℝ)
    (b : Fin K → Fin m → ℝ) (idx : Fin (K * (m * (d + 1)))) :
    packPiecewiseAffineWeights A b idx =
      let p₁ := finProdFinEquiv.symm idx
      let p₂ := finProdFinEquiv.symm p₁.2
      Fin.lastCases (b p₁.1 p₂.1) (A p₁.1 p₂.1) p₂.2 := by rfl

/-- Joint Euclidean piecewise-affine gating map `ℝ^{d + K(m(d + 1))} → ℝ^m` over cells `R_k`. -/
def piecewiseAffineJointMap {d m K : ℕ} (R : Fin K → Set (Fin d → ℝ))
    (z : Fin (d + K * (m * (d + 1))) → ℝ) : Fin m → ℝ :=
  piecewiseAffineMap R
    (fun k j i ↦ OMinimalStructure.splitRight z
      (finProdFinEquiv (k, finProdFinEquiv (j, Fin.castSucc i))))
    (fun k j ↦ OMinimalStructure.splitRight z
      (finProdFinEquiv (k, finProdFinEquiv (j, Fin.last d))))
    (OMinimalStructure.splitLeft z)

lemma piecewiseAffineJointMap_def {d m K : ℕ} (R : Fin K → Set (Fin d → ℝ))
    (z : Fin (d + K * (m * (d + 1))) → ℝ) :
    piecewiseAffineJointMap R z =
      piecewiseAffineMap R
        (fun k j i ↦ OMinimalStructure.splitRight z
          (finProdFinEquiv (k, finProdFinEquiv (j, Fin.castSucc i))))
        (fun k j ↦ OMinimalStructure.splitRight z
          (finProdFinEquiv (k, finProdFinEquiv (j, Fin.last d))))
        (OMinimalStructure.splitLeft z) := by rfl

@[simp] theorem piecewiseAffineJointMap_apply {d m K : ℕ} (R : Fin K → Set (Fin d → ℝ))
    (z : Fin (d + K * (m * (d + 1))) → ℝ) (j : Fin m) :
    piecewiseAffineJointMap R z j =
      ∑ k : Fin K, setIndicator (R k) (OMinimalStructure.splitLeft z) *
        (∑ i : Fin d, OMinimalStructure.splitRight z
            (finProdFinEquiv (k, finProdFinEquiv (j, Fin.castSucc i))) *
            OMinimalStructure.splitLeft z i +
          OMinimalStructure.splitRight z
            (finProdFinEquiv (k, finProdFinEquiv (j, Fin.last d)))) := by rfl

/-- Evaluation of `piecewiseAffineJointMap` on `Fin.append x (packPiecewiseAffineWeights A b)`
recovers `piecewiseAffineMap R A b x`. -/
theorem piecewiseAffineJointMap_append_pack {d m K : ℕ} (R : Fin K → Set (Fin d → ℝ))
    (A : Fin K → Fin m → Fin d → ℝ) (b : Fin K → Fin m → ℝ) (x : Fin d → ℝ) :
    piecewiseAffineJointMap R (Fin.append x (packPiecewiseAffineWeights A b)) =
      piecewiseAffineMap R A b x := by
  ext j; simp [packPiecewiseAffineWeights]

/-- Joint semialgebraic definability of `piecewiseAffineJointMap R` for any polyhedral cell family
`R` (including every polyhedral partition `IsPolyhedralPartition R`). -/
theorem isDefinableMap_piecewiseAffineJointMap_semialgebraic {d m K : ℕ}
    {R : Fin K → Set (Fin d → ℝ)} (hR : ∀ k : Fin K, IsPolyhedralSet (R k)) :
    Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ
      (piecewiseAffineJointMap (m := m) R) := by
  let P := K * (m * (d + 1))
  have hU := OMinimalStructure.IsDefinable.univ Real.semialgebraicOMinimalStructure (d + P)
  have hUd := OMinimalStructure.IsDefinable.univ Real.semialgebraicOMinimalStructure d
  refine ⟨hU, fun j ↦ (isDefinableFun_sum Finset.univ hU fun k _ ↦ ?_).congr
      fun z _ ↦ (piecewiseAffineJointMap_apply R z j).symm⟩
  have hind : Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
      (fun z : Fin (d + P) → ℝ ↦ setIndicator (R k) (OMinimalStructure.splitLeft z)) :=
    (isDefinableFun_setIndicator hUd (hR k).isDefinable_semialgebraic).comp_map
      (isDefinableMap_splitLeft _ hU) (Set.mapsTo_univ _ _)
  have hlin : Real.semialgebraicOMinimalStructure.IsDefinableFun Set.univ
      (fun z : Fin (d + P) → ℝ ↦ ∑ i : Fin d,
        OMinimalStructure.splitRight z
          (finProdFinEquiv (k, finProdFinEquiv (j, Fin.castSucc i))) *
          OMinimalStructure.splitLeft z i) :=
    isDefinableFun_sum Finset.univ hU fun i _ ↦
      (OMinimalStructure.IsDefinableFun.proj hU
        (Fin.natAdd d (finProdFinEquiv (k, finProdFinEquiv (j, Fin.castSucc i))))).mul
        (OMinimalStructure.IsDefinableFun.proj hU (Fin.castAdd P i))
  have haff := hlin.add (OMinimalStructure.IsDefinableFun.proj hU
    (Fin.natAdd d (finProdFinEquiv (k, finProdFinEquiv (j, Fin.last d)))))
  exact hind.mul haff

/-- Joint definability of `piecewiseAffineJointMap R` in every o-minimal structure `S` on `ℝ` for
any polyhedral partition `IsPolyhedralPartition R`. -/
theorem isDefinableMap_piecewiseAffineJointMap (S : OMinimalStructure) {d m K : ℕ}
    {R : Fin K → Set (Fin d → ℝ)} (hR : IsPolyhedralPartition R) :
    S.IsDefinableMap Set.univ (piecewiseAffineJointMap (m := m) R) :=
  isDefinableMap_of_semialgebraic S
    (isDefinableMap_piecewiseAffineJointMap_semialgebraic hR.1)

/-- Semialgebraic definability of `piecewiseAffineMap R A b` on `ℝ^d` for any polyhedral partition
`R` and affine maps `(A_k, b_k)`. -/
theorem isDefinableMap_piecewiseAffineMap_semialgebraic {d m K : ℕ}
    {R : Fin K → Set (Fin d → ℝ)} (hR : IsPolyhedralPartition R)
    (A : Fin K → Fin m → Fin d → ℝ) (b : Fin K → Fin m → ℝ) :
    Real.semialgebraicOMinimalStructure.IsDefinableMap Set.univ (piecewiseAffineMap R A b) := by
  have hUd := OMinimalStructure.IsDefinable.univ Real.semialgebraicOMinimalStructure d
  have hin := isDefinableMap_finAppend (isDefinableMap_id _ hUd)
    (isDefinableMap_const _ hUd (packPiecewiseAffineWeights A b))
  exact isDefinableMap_congr
    ((isDefinableMap_piecewiseAffineJointMap_semialgebraic hR.1).comp hin (Set.mapsTo_univ _ _))
    fun x _ ↦ piecewiseAffineJointMap_append_pack R A b x

/-- Definability of `piecewiseAffineMap R A b` in every o-minimal structure `S` on `ℝ` for any
polyhedral partition `R` and affine maps `(A_k, b_k)`. -/
theorem isDefinableMap_piecewiseAffineMap (S : OMinimalStructure) {d m K : ℕ}
    {R : Fin K → Set (Fin d → ℝ)} (hR : IsPolyhedralPartition R)
    (A : Fin K → Fin m → Fin d → ℝ) (b : Fin K → Fin m → ℝ) :
    S.IsDefinableMap Set.univ (piecewiseAffineMap R A b) :=
  isDefinableMap_of_semialgebraic S (isDefinableMap_piecewiseAffineMap_semialgebraic hR A b)

/-- Lexicographically tie-broken argmax routing cell of affine router scores `a_k^⊤ x + b_k`. -/
def winnerTakeAllCell {d K : ℕ} (a : Fin K → Fin d → ℝ) (b : Fin K → ℝ) (k : Fin K) :
    Set (Fin d → ℝ) :=
  {x | (∀ j : Fin K, j < k → ∑ i : Fin d, a j i * x i + b j < ∑ i : Fin d, a k i * x i + b k) ∧
    (∀ j : Fin K, k ≤ j → ∑ i : Fin d, a j i * x i + b j ≤ ∑ i : Fin d, a k i * x i + b k)}

lemma winnerTakeAllCell_def {d K : ℕ} (a : Fin K → Fin d → ℝ) (b : Fin K → ℝ) (k : Fin K) :
    winnerTakeAllCell a b k =
      {x | (∀ j : Fin K, j < k → ∑ i : Fin d, a j i * x i + b j < ∑ i : Fin d, a k i * x i + b k) ∧
        (∀ j : Fin K, k ≤ j → ∑ i : Fin d, a j i * x i + b j ≤ ∑ i : Fin d, a k i * x i + b k)} :=
  by rfl

@[simp] theorem mem_winnerTakeAllCell_iff {d K : ℕ} {a : Fin K → Fin d → ℝ} {b : Fin K → ℝ}
    {k : Fin K} {x : Fin d → ℝ} :
    x ∈ winnerTakeAllCell a b k ↔
      (∀ j : Fin K, j < k → ∑ i : Fin d, a j i * x i + b j < ∑ i : Fin d, a k i * x i + b k) ∧
        (∀ j : Fin K, k ≤ j → ∑ i : Fin d, a j i * x i + b j ≤ ∑ i : Fin d, a k i * x i + b k) :=
  by rfl

/-- Winner-take-all routing cells of `K ≥ 1` affine gates form a polyhedral partition of `ℝ^d`. -/
theorem isPolyhedralPartition_winnerTakeAllCell {d K : ℕ} (hK : 0 < K)
    (a : Fin K → Fin d → ℝ) (b : Fin K → ℝ) :
    IsPolyhedralPartition (winnerTakeAllCell a b) := by
  refine isPolyhedralPartition_iff.mpr ⟨fun k ↦ ?_, fun k₁ k₂ hne ↦ ?_, ?_⟩
  · classical
    let sLt : Finset (Fin K) := Finset.univ.filter (· < k)
    let sGe : Finset (Fin K) := Finset.univ.filter (k ≤ ·)
    let eLt : Fin sLt.card ≃ ↥sLt := (sLt.equivFin).symm
    let eGe : Fin sGe.card ≃ ↥sGe := (sGe.equivFin).symm
    refine ⟨sLt.card, sGe.card,
      fun j i ↦ a (eLt j).1 i - a k i, fun j ↦ b k - b (eLt j).1,
      fun r i ↦ a (eGe r).1 i - a k i, fun r ↦ b k - b (eGe r).1, ?_⟩
    ext x
    simp only [mem_winnerTakeAllCell_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    have hsub : ∀ j : Fin K, ∑ i : Fin d, (a j i - a k i) * x i =
        (∑ i : Fin d, a j i * x i) - ∑ i : Fin d, a k i * x i := fun j ↦ by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    refine and_congr ?_ ?_
    · refine ⟨fun h j ↦ ?_, fun h j hj ↦ ?_⟩
      · have hj := h (eLt j).1 (Finset.mem_filter.mp (eLt j).2).2
        rw [hsub]; linarith
      · let idx := eLt.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        have hidx := h idx
        have heq : (eLt idx).1 = j := congrArg Subtype.val (eLt.apply_symm_apply _)
        rw [heq, hsub] at hidx; linarith
    · refine ⟨fun h r ↦ ?_, fun h j hj ↦ ?_⟩
      · have hj := h (eGe r).1 (Finset.mem_filter.mp (eGe r).2).2
        rw [hsub]; linarith
      · let idx := eGe.symm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        have hidx := h idx
        have heq : (eGe idx).1 = j := congrArg Subtype.val (eGe.apply_symm_apply _)
        rw [heq, hsub] at hidx; linarith
  · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [(mem_winnerTakeAllCell_iff.mp hx₂).1 k₁ hlt,
        (mem_winnerTakeAllCell_iff.mp hx₁).2 k₂ hlt.le]
    · linarith [(mem_winnerTakeAllCell_iff.mp hx₁).1 k₂ hgt,
        (mem_winnerTakeAllCell_iff.mp hx₂).2 k₁ hgt.le]
  · classical
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let score : Fin K → ℝ := fun k ↦ ∑ i : Fin d, a k i * x i + b k
    have hne_univ : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    obtain ⟨k_max, _, hk_max⟩ := Finset.exists_mem_eq_sup' hne_univ score
    let winners : Finset (Fin K) := Finset.univ.filter (fun k ↦ score k = maxoutMap hK x a b)
    have hwin_ne : winners.Nonempty :=
      ⟨k_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_max.symm⟩⟩
    let k₀ : Fin K := winners.min' hwin_ne
    have hk₀_eq : score k₀ = maxoutMap hK x a b :=
      (Finset.mem_filter.mp (Finset.min'_mem winners hwin_ne)).2
    refine ⟨k₀, mem_winnerTakeAllCell_iff.mpr ⟨fun j hj ↦ ?_, fun j _ ↦ ?_⟩⟩
    · have hj_le : score j ≤ score k₀ := hk₀_eq ▸ le_maxoutMap hK x a b j
      have hj_ne : score j ≠ score k₀ := fun heq ↦ by
        have hj_mem : j ∈ winners :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.trans hk₀_eq⟩
        exact not_le_of_gt hj (Finset.min'_le winners j hj_mem)
      exact lt_of_le_of_ne hj_le hj_ne
    · exact (le_maxoutMap hK x a b j).trans hk₀_eq.symm.le

/-! ### 2. Softmax, Multi-Head Self-Attention, Cross-Attention, and Sliding-Window Attention -/

/-- Softmax map `z ↦ (exp(z_k) / ∑_j exp(z_j))_{k=1}^K` on `ℝ^K`. -/
def softmaxMap {K : ℕ} (z : Fin K → ℝ) : Fin K → ℝ :=
  fun k ↦ Real.exp (z k) / ∑ j : Fin K, Real.exp (z j)

lemma softmaxMap_def {K : ℕ} (z : Fin K → ℝ) :
    softmaxMap z = fun k ↦ Real.exp (z k) / ∑ j : Fin K, Real.exp (z j) := by rfl

@[simp] theorem softmaxMap_apply {K : ℕ} (z : Fin K → ℝ) (k : Fin K) :
    softmaxMap z k = Real.exp (z k) / ∑ j : Fin K, Real.exp (z j) := by rfl

/-- For `0 < K`, the softmax coordinates are strictly positive and sum to `1`. -/
theorem sum_softmaxMap {K : ℕ} (hK : 0 < K) (z : Fin K → ℝ) :
    ∑ k : Fin K, softmaxMap z k = 1 := by
  have hpos : 0 < ∑ j : Fin K, Real.exp (z j) :=
    finset_sum_exp_pos ⟨⟨0, hK⟩, Finset.mem_univ _⟩ z
  simp_rw [softmaxMap_apply, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- Global definability of `softmaxMap` on `ℝ^K` (`0 < K`) in `Real.expOMinimalStructure`. -/
theorem isDefinableMap_softmaxMap {K : ℕ} (hK : 0 < K) :
    Real.expOMinimalStructure.IsDefinableMap Set.univ (softmaxMap (K := K)) := by
  have hU := OMinimalStructure.IsDefinable.univ Real.expOMinimalStructure K
  exact ⟨hU, fun k ↦ isDefinableFun_finsetSoftmaxWeight le_rfl Finset.univ
    ⟨⟨0, hK⟩, Finset.mem_univ _⟩ (fun j _ ↦ OMinimalStructure.IsDefinableFun.proj hU j)
    (Finset.mem_univ k)⟩

/-- Softmax-weighted aggregation `x ↦ ∑_k (exp(score_k(x)) / ∑_j exp(score_j(x))) • val_k(x)`. -/
def softmaxAggMap {K n m : ℕ} (score : Fin K → (Fin n → ℝ) → ℝ)
    (val : Fin K → (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) : Fin m → ℝ :=
  ∑ k : Fin K, (Real.exp (score k x) / ∑ j : Fin K, Real.exp (score j x)) • val k x

lemma softmaxAggMap_def {K n m : ℕ} (score : Fin K → (Fin n → ℝ) → ℝ)
    (val : Fin K → (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    softmaxAggMap score val x =
      ∑ k : Fin K, (Real.exp (score k x) / ∑ j : Fin K, Real.exp (score j x)) • val k x := by rfl

@[simp] theorem softmaxAggMap_apply {K n m : ℕ} (score : Fin K → (Fin n → ℝ) → ℝ)
    (val : Fin K → (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) (i : Fin m) :
    softmaxAggMap score val x i =
      ∑ k : Fin K, (Real.exp (score k x) / ∑ j : Fin K, Real.exp (score j x)) * val k x i := by
  simp [softmaxAggMap_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- Any finite softmax-weighted aggregation map (`0 < K`) with `ℝ_exp`-definable scores and values
on `U` is definable on `U` in `Real.expOMinimalStructure`. -/
theorem isDefinableMap_softmaxAggMap {K n m : ℕ} (hK : 0 < K) {U : Set (Fin n → ℝ)}
    (hU : Real.expOMinimalStructure.IsDefinable U)
    {score : Fin K → (Fin n → ℝ) → ℝ} {val : Fin K → (Fin n → ℝ) → (Fin m → ℝ)}
    (hscore : ∀ k : Fin K, Real.expOMinimalStructure.IsDefinableFun U (score k))
    (hval : ∀ k : Fin K, Real.expOMinimalStructure.IsDefinableMap U (val k)) :
    Real.expOMinimalStructure.IsDefinableMap U (softmaxAggMap score val) := by
  refine ⟨hU, fun i ↦ (isDefinableFun_sum Finset.univ hU fun k _ ↦ ?_).congr
    fun x _ ↦ (softmaxAggMap_apply score val x i).symm⟩
  exact (isDefinableFun_finsetSoftmaxWeight le_rfl Finset.univ ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    (fun j _ ↦ hscore j) (Finset.mem_univ k)).mul ((hval k).2 i)

/-- Scaled dot-product self-attention weight
`α_{n, m} = exp(λ ⟨W_Q X_n, W_K X_m⟩ / √d_k) / ∑_ℓ exp(λ ⟨W_Q X_n, W_K X_ℓ⟩ / √d_k)`. -/
def attnWeight {N d_in d_k : ℕ} (lam : ℝ) (W_Q W_K : Fin d_k → Fin d_in → ℝ)
    (X : Fin N → Fin d_in → ℝ) (n m : Fin N) : ℝ :=
  Real.exp (lam * (∑ r : Fin d_k,
      (∑ j : Fin d_in, W_Q r j * X n j) * (∑ j : Fin d_in, W_K r j * X m j)) /
    Real.sqrt (d_k : ℝ)) /
  ∑ l : Fin N, Real.exp (lam * (∑ r : Fin d_k,
      (∑ j : Fin d_in, W_Q r j * X n j) * (∑ j : Fin d_in, W_K r j * X l j)) /
    Real.sqrt (d_k : ℝ))

lemma attnWeight_def {N d_in d_k : ℕ} (lam : ℝ) (W_Q W_K : Fin d_k → Fin d_in → ℝ)
    (X : Fin N → Fin d_in → ℝ) (n m : Fin N) :
    attnWeight lam W_Q W_K X n m =
      Real.exp (lam * (∑ r : Fin d_k,
          (∑ j : Fin d_in, W_Q r j * X n j) * (∑ j : Fin d_in, W_K r j * X m j)) /
        Real.sqrt (d_k : ℝ)) /
      ∑ l : Fin N, Real.exp (lam * (∑ r : Fin d_k,
          (∑ j : Fin d_in, W_Q r j * X n j) * (∑ j : Fin d_in, W_K r j * X l j)) /
        Real.sqrt (d_k : ℝ)) := by rfl

/-- Single self-attention head `Attn_h(X)_n = ∑_{m=1}^N α^{(h)}_{n, m}(X) W_V^h X_m`. -/
def attnHead {N d_in d_k d_v : ℕ} (lam : ℝ) (W_Q W_K : Fin d_k → Fin d_in → ℝ)
    (W_V : Fin d_v → Fin d_in → ℝ) (X : Fin N → Fin d_in → ℝ) (n : Fin N) : Fin d_v → ℝ :=
  fun s ↦ ∑ m : Fin N, attnWeight lam W_Q W_K X n m * (∑ j : Fin d_in, W_V s j * X m j)

lemma attnHead_def {N d_in d_k d_v : ℕ} (lam : ℝ) (W_Q W_K : Fin d_k → Fin d_in → ℝ)
    (W_V : Fin d_v → Fin d_in → ℝ) (X : Fin N → Fin d_in → ℝ) (n : Fin N) :
    attnHead lam W_Q W_K W_V X n =
      fun s ↦ ∑ m : Fin N, attnWeight lam W_Q W_K X n m * (∑ j : Fin d_in, W_V s j * X m j) := by
  rfl

@[simp] theorem attnHead_apply {N d_in d_k d_v : ℕ} (lam : ℝ) (W_Q W_K : Fin d_k → Fin d_in → ℝ)
    (W_V : Fin d_v → Fin d_in → ℝ) (X : Fin N → Fin d_in → ℝ) (n : Fin N) (s : Fin d_v) :
    attnHead lam W_Q W_K W_V X n s =
      ∑ m : Fin N, attnWeight lam W_Q W_K X n m * (∑ j : Fin d_in, W_V s j * X m j) := by rfl

/-- Multi-head self-attention map `MHA(X)_n = W_O (Attn_1(X)_n, ..., Attn_H(X)_n)`. -/
def multiHeadAttention {N H d_in d_k d_v d_out : ℕ} (lam : ℝ)
    (X : Fin N → Fin d_in → ℝ)
    (W_Q W_K : Fin H → Fin d_k → Fin d_in → ℝ)
    (W_V : Fin H → Fin d_v → Fin d_in → ℝ)
    (W_O : Fin d_out → Fin (H * d_v) → ℝ) : Fin N → Fin d_out → ℝ :=
  fun n o ↦ ∑ idx : Fin (H * d_v),
    W_O o idx *
      attnHead lam (W_Q (finProdFinEquiv.symm idx).1) (W_K (finProdFinEquiv.symm idx).1)
        (W_V (finProdFinEquiv.symm idx).1) X n (finProdFinEquiv.symm idx).2

lemma multiHeadAttention_def {N H d_in d_k d_v d_out : ℕ} (lam : ℝ)
    (X : Fin N → Fin d_in → ℝ)
    (W_Q W_K : Fin H → Fin d_k → Fin d_in → ℝ)
    (W_V : Fin H → Fin d_v → Fin d_in → ℝ)
    (W_O : Fin d_out → Fin (H * d_v) → ℝ) :
    multiHeadAttention lam X W_Q W_K W_V W_O =
      fun n o ↦ ∑ idx : Fin (H * d_v),
        W_O o idx *
          attnHead lam (W_Q (finProdFinEquiv.symm idx).1) (W_K (finProdFinEquiv.symm idx).1)
            (W_V (finProdFinEquiv.symm idx).1) X n (finProdFinEquiv.symm idx).2 := by rfl

@[simp] theorem multiHeadAttention_apply {N H d_in d_k d_v d_out : ℕ} (lam : ℝ)
    (X : Fin N → Fin d_in → ℝ)
    (W_Q W_K : Fin H → Fin d_k → Fin d_in → ℝ)
    (W_V : Fin H → Fin d_v → Fin d_in → ℝ)
    (W_O : Fin d_out → Fin (H * d_v) → ℝ) (n : Fin N) (o : Fin d_out) :
    multiHeadAttention lam X W_Q W_K W_V W_O n o =
      ∑ idx : Fin (H * d_v),
        W_O o idx *
          attnHead lam (W_Q (finProdFinEquiv.symm idx).1) (W_K (finProdFinEquiv.symm idx).1)
            (W_V (finProdFinEquiv.symm idx).1) X n (finProdFinEquiv.symm idx).2 := by rfl

private theorem isDefinableFun_windowAttentionGen {S : OMinimalStructure}
    (hExp : Real.expOMinimalStructure ≤ S) {p N_Q N_C H d_Q d_C d_k d_v d_out : ℕ}
    (hd_k : 0 < d_k) (W : Fin N_Q → Finset (Fin N_C)) (hW : ∀ n : Fin N_Q, (W n).Nonempty)
    (lam : ℝ) {U : Set (Fin p → ℝ)} (hU : S.IsDefinable U)
    {X : (Fin p → ℝ) → Fin N_Q → Fin d_Q → ℝ}
    {Y : (Fin p → ℝ) → Fin N_C → Fin d_C → ℝ}
    {W_Q : (Fin p → ℝ) → Fin H → Fin d_k → Fin d_Q → ℝ}
    {W_K : (Fin p → ℝ) → Fin H → Fin d_k → Fin d_C → ℝ}
    {W_V : (Fin p → ℝ) → Fin H → Fin d_v → Fin d_C → ℝ}
    {W_O : (Fin p → ℝ) → Fin d_out → Fin (H * d_v) → ℝ}
    (hX : ∀ n j, S.IsDefinableFun U (fun z ↦ X z n j))
    (hY : ∀ m j, S.IsDefinableFun U (fun z ↦ Y z m j))
    (hWQ : ∀ h r j, S.IsDefinableFun U (fun z ↦ W_Q z h r j))
    (hWK : ∀ h r j, S.IsDefinableFun U (fun z ↦ W_K z h r j))
    (hWV : ∀ h s j, S.IsDefinableFun U (fun z ↦ W_V z h s j))
    (hWO : ∀ o idx, S.IsDefinableFun U (fun z ↦ W_O z o idx))
    (n : Fin N_Q) (o : Fin d_out) :
    S.IsDefinableFun U (fun z ↦ ∑ idx : Fin (H * d_v),
      let h := (finProdFinEquiv.symm idx).1
      let s := (finProdFinEquiv.symm idx).2
      W_O z o idx * ∑ m ∈ W n,
        (Real.exp (lam * (∑ r : Fin d_k,
            (∑ j : Fin d_Q, W_Q z h r j * X z n j) *
            (∑ j : Fin d_C, W_K z h r j * Y z m j)) / Real.sqrt (d_k : ℝ)) /
          ∑ l ∈ W n, Real.exp (lam * (∑ r : Fin d_k,
            (∑ j : Fin d_Q, W_Q z h r j * X z n j) *
            (∑ j : Fin d_C, W_K z h r j * Y z l j)) / Real.sqrt (d_k : ℝ))) *
        (∑ j : Fin d_C, W_V z h s j * Y z m j)) := by
  have hsqrt_ne : Real.sqrt (d_k : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_k)).ne'
  refine isDefinableFun_sum Finset.univ hU fun idx _ ↦ ?_
  let h := (finProdFinEquiv.symm idx).1
  let s := (finProdFinEquiv.symm idx).2
  have hscore : ∀ m ∈ W n, S.IsDefinableFun U (fun z ↦
      lam * (∑ r : Fin d_k,
        (∑ j : Fin d_Q, W_Q z h r j * X z n j) *
        (∑ j : Fin d_C, W_K z h r j * Y z m j)) / Real.sqrt (d_k : ℝ)) := fun m _ ↦ by
    have hinner : S.IsDefinableFun U (fun z ↦ ∑ r : Fin d_k,
        (∑ j : Fin d_Q, W_Q z h r j * X z n j) *
        (∑ j : Fin d_C, W_K z h r j * Y z m j)) :=
      isDefinableFun_sum Finset.univ hU fun r _ ↦
        (isDefinableFun_sum Finset.univ hU fun j _ ↦ (hWQ h r j).mul (hX n j)).mul
          (isDefinableFun_sum Finset.univ hU fun j _ ↦ (hWK h r j).mul (hY m j))
    exact ((OMinimalStructure.IsDefinableFun.const hU lam).mul hinner).div
      (OMinimalStructure.IsDefinableFun.const hU (Real.sqrt (d_k : ℝ)))
      fun _ _ ↦ hsqrt_ne
  have hhead : S.IsDefinableFun U (fun z ↦ ∑ m ∈ W n,
      (Real.exp (lam * (∑ r : Fin d_k,
          (∑ j : Fin d_Q, W_Q z h r j * X z n j) *
          (∑ j : Fin d_C, W_K z h r j * Y z m j)) / Real.sqrt (d_k : ℝ)) /
        ∑ l ∈ W n, Real.exp (lam * (∑ r : Fin d_k,
          (∑ j : Fin d_Q, W_Q z h r j * X z n j) *
          (∑ j : Fin d_C, W_K z h r j * Y z l j)) / Real.sqrt (d_k : ℝ))) *
      (∑ j : Fin d_C, W_V z h s j * Y z m j)) :=
    isDefinableFun_sum (W n) hU fun m hm ↦
      (isDefinableFun_finsetSoftmaxWeight hExp (W n) (hW n) hscore hm).mul
        (isDefinableFun_sum Finset.univ hU fun j _ ↦ (hWV h s j).mul (hY m j))
  exact (hWO o idx).mul hhead

/-- Pack multi-head self-attention parameters `((W_Q^h, W_K^h, W_V^h)_{h=1}^H, W_O)` into
`Fin (H * (2 * d_k * d_in + d_v * d_in) + d_out * (H * d_v)) → ℝ`. -/
def packMHAWeights {H d_in d_k d_v d_out : ℕ}
    (W_Q W_K : Fin H → Fin d_k → Fin d_in → ℝ)
    (W_V : Fin H → Fin d_v → Fin d_in → ℝ)
    (W_O : Fin d_out → Fin (H * d_v) → ℝ) :
    Fin (H * (2 * d_k * d_in + d_v * d_in) + d_out * (H * d_v)) → ℝ :=
  Fin.append
    (fun m ↦
      let ph := finProdFinEquiv.symm m
      Fin.addCases
        (fun mQK ↦
          let pq := finProdFinEquiv.symm mQK
          Fin.addCases (fun r ↦ W_Q ph.1 r pq.2) (fun r ↦ W_K ph.1 r pq.2)
            (Fin.cast (Nat.two_mul d_k) pq.1))
        (fun mV ↦
          let pv := finProdFinEquiv.symm mV
          W_V ph.1 pv.1 pv.2)
        ph.2)
    (fun mO ↦
      let po := finProdFinEquiv.symm mO
      W_O po.1 po.2)

lemma packMHAWeights_def {H d_in d_k d_v d_out : ℕ}
    (W_Q W_K : Fin H → Fin d_k → Fin d_in → ℝ)
    (W_V : Fin H → Fin d_v → Fin d_in → ℝ)
    (W_O : Fin d_out → Fin (H * d_v) → ℝ) :
    packMHAWeights W_Q W_K W_V W_O =
      Fin.append
        (fun m ↦
          let ph := finProdFinEquiv.symm m
          Fin.addCases
            (fun mQK ↦
              let pq := finProdFinEquiv.symm mQK
              Fin.addCases (fun r ↦ W_Q ph.1 r pq.2) (fun r ↦ W_K ph.1 r pq.2)
                (Fin.cast (Nat.two_mul d_k) pq.1))
            (fun mV ↦
              let pv := finProdFinEquiv.symm mV
              W_V ph.1 pv.1 pv.2)
            ph.2)
        (fun mO ↦
          let po := finProdFinEquiv.symm mO
          W_O po.1 po.2) := by rfl

/-- Flattened Euclidean multi-head self-attention map on
`Fin (N * d_in + (H * (2 * d_k * d_in + d_v * d_in) + d_out * (H * d_v))) → ℝ` into
`Fin (N * d_out) → ℝ`. -/
def multiHeadAttentionFlat {N H d_in d_k d_v d_out : ℕ} (lam : ℝ)
    (z : Fin (N * d_in + (H * (2 * d_k * d_in + d_v * d_in) + d_out * (H * d_v))) → ℝ) :
    Fin (N * d_out) → ℝ :=
  let zX := OMinimalStructure.splitLeft z
  let θ := OMinimalStructure.splitRight z
  let θH := OMinimalStructure.splitLeft θ
  let θO := OMinimalStructure.splitRight θ
  let X : Fin N → Fin d_in → ℝ := fun n j ↦ zX (finProdFinEquiv (n, j))
  let W_Q : Fin H → Fin d_k → Fin d_in → ℝ := fun h r j ↦
    θH (finProdFinEquiv (h, Fin.castAdd (d_v * d_in)
      (finProdFinEquiv (Fin.cast (Nat.two_mul d_k).symm (Fin.castAdd d_k r), j))))
  let W_K : Fin H → Fin d_k → Fin d_in → ℝ := fun h r j ↦
    θH (finProdFinEquiv (h, Fin.castAdd (d_v * d_in)
      (finProdFinEquiv (Fin.cast (Nat.two_mul d_k).symm (Fin.natAdd d_k r), j))))
  let W_V : Fin H → Fin d_v → Fin d_in → ℝ := fun h s j ↦
    θH (finProdFinEquiv (h, Fin.natAdd (2 * d_k * d_in) (finProdFinEquiv (s, j))))
  let W_O : Fin d_out → Fin (H * d_v) → ℝ := fun o idx ↦ θO (finProdFinEquiv (o, idx))
  fun m ↦
    let p := finProdFinEquiv.symm m
    multiHeadAttention lam X W_Q W_K W_V W_O p.1 p.2

lemma multiHeadAttentionFlat_def {N H d_in d_k d_v d_out : ℕ} (lam : ℝ)
    (z : Fin (N * d_in + (H * (2 * d_k * d_in + d_v * d_in) + d_out * (H * d_v))) → ℝ)
    (m : Fin (N * d_out)) :
    multiHeadAttentionFlat lam z m =
      multiHeadAttention lam
        (fun n j ↦ OMinimalStructure.splitLeft z (finProdFinEquiv (n, j)))
        (fun h r j ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitRight z)
          (finProdFinEquiv (h, Fin.castAdd (d_v * d_in)
            (finProdFinEquiv (Fin.cast (Nat.two_mul d_k).symm (Fin.castAdd d_k r), j)))))
        (fun h r j ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitRight z)
          (finProdFinEquiv (h, Fin.castAdd (d_v * d_in)
            (finProdFinEquiv (Fin.cast (Nat.two_mul d_k).symm (Fin.natAdd d_k r), j)))))
        (fun h s j ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitRight z)
          (finProdFinEquiv (h, Fin.natAdd (2 * d_k * d_in) (finProdFinEquiv (s, j)))))
        (fun o idx ↦ OMinimalStructure.splitRight (OMinimalStructure.splitRight z)
          (finProdFinEquiv (o, idx)))
        (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2 := by rfl

@[simp] theorem multiHeadAttentionFlat_apply_equiv {N H d_in d_k d_v d_out : ℕ} (lam : ℝ)
    (z : Fin (N * d_in + (H * (2 * d_k * d_in + d_v * d_in) + d_out * (H * d_v))) → ℝ)
    (n : Fin N) (o : Fin d_out) :
    multiHeadAttentionFlat lam z (finProdFinEquiv (n, o)) =
      multiHeadAttention lam
        (fun n' j ↦ OMinimalStructure.splitLeft z (finProdFinEquiv (n', j)))
        (fun h r j ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitRight z)
          (finProdFinEquiv (h, Fin.castAdd (d_v * d_in)
            (finProdFinEquiv (Fin.cast (Nat.two_mul d_k).symm (Fin.castAdd d_k r), j)))))
        (fun h r j ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitRight z)
          (finProdFinEquiv (h, Fin.castAdd (d_v * d_in)
            (finProdFinEquiv (Fin.cast (Nat.two_mul d_k).symm (Fin.natAdd d_k r), j)))))
        (fun h s j ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitRight z)
          (finProdFinEquiv (h, Fin.natAdd (2 * d_k * d_in) (finProdFinEquiv (s, j)))))
        (fun o' idx ↦ OMinimalStructure.splitRight (OMinimalStructure.splitRight z)
          (finProdFinEquiv (o', idx)))
        n o := by
  rw [multiHeadAttentionFlat_def, Equiv.symm_apply_apply]

/-- Evaluating `multiHeadAttentionFlat` on packed `(X, W_Q, W_K, W_V, W_O)` recovers
`multiHeadAttention`. -/
theorem multiHeadAttentionFlat_append_pack {N H d_in d_k d_v d_out : ℕ} (lam : ℝ)
    (X : Fin N → Fin d_in → ℝ)
    (W_Q W_K : Fin H → Fin d_k → Fin d_in → ℝ)
    (W_V : Fin H → Fin d_v → Fin d_in → ℝ)
    (W_O : Fin d_out → Fin (H * d_v) → ℝ) (n : Fin N) (o : Fin d_out) :
    multiHeadAttentionFlat lam
      (Fin.append (fun m ↦ X (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2)
        (packMHAWeights W_Q W_K W_V W_O))
      (finProdFinEquiv (n, o)) = multiHeadAttention lam X W_Q W_K W_V W_O n o := by
  rw [multiHeadAttentionFlat_apply_equiv]
  simp only [OMinimalStructure.splitLeft_append, OMinimalStructure.splitRight_append,
    packMHAWeights_def, Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right]
  have hcast1 : ∀ r : Fin d_k,
      Fin.cast (Nat.two_mul d_k) (Fin.cast (Nat.two_mul d_k).symm (Fin.castAdd d_k r)) =
        Fin.castAdd d_k r := fun r ↦ by ext; rfl
  have hcast2 : ∀ r : Fin d_k,
      Fin.cast (Nat.two_mul d_k) (Fin.cast (Nat.two_mul d_k).symm (Fin.natAdd d_k r)) =
        Fin.natAdd d_k r := fun r ↦ by ext; rfl
  simp only [hcast1, hcast2, Fin.addCases_left, Fin.addCases_right]

/-- Joint definability of multi-head self-attention `multiHeadAttentionFlat` (`0 < N`, `0 < d_k`)
in `Real.expOMinimalStructure`. -/
theorem isDefinableMap_multiHeadAttentionFlat {N H d_in d_k d_v d_out : ℕ}
    (hN : 0 < N) (hd_k : 0 < d_k) (lam : ℝ) :
    Real.expOMinimalStructure.IsDefinableMap Set.univ
      (multiHeadAttentionFlat (N := N) (H := H) (d_in := d_in) (d_k := d_k)
        (d_v := d_v) (d_out := d_out) lam) := by
  let P₁ := H * (2 * d_k * d_in + d_v * d_in)
  let P₂ := d_out * (H * d_v)
  have hU := OMinimalStructure.IsDefinable.univ Real.expOMinimalStructure (N * d_in + (P₁ + P₂))
  refine ⟨hU, fun m ↦ ?_⟩
  let p := finProdFinEquiv.symm m
  exact isDefinableFun_windowAttentionGen le_rfl hd_k (fun _ ↦ Finset.univ)
    (fun _ ↦ ⟨⟨0, hN⟩, Finset.mem_univ _⟩) lam hU
    (fun n j ↦ OMinimalStructure.IsDefinableFun.proj hU
      (Fin.castAdd (P₁ + P₂) (finProdFinEquiv (n, j))))
    (fun n j ↦ OMinimalStructure.IsDefinableFun.proj hU
      (Fin.castAdd (P₁ + P₂) (finProdFinEquiv (n, j))))
    (fun h r j ↦ OMinimalStructure.IsDefinableFun.proj hU
      (Fin.natAdd (N * d_in) (Fin.castAdd P₂ (finProdFinEquiv (h, Fin.castAdd (d_v * d_in)
        (finProdFinEquiv (Fin.cast (Nat.two_mul d_k).symm (Fin.castAdd d_k r), j)))))))
    (fun h r j ↦ OMinimalStructure.IsDefinableFun.proj hU
      (Fin.natAdd (N * d_in) (Fin.castAdd P₂ (finProdFinEquiv (h, Fin.castAdd (d_v * d_in)
        (finProdFinEquiv (Fin.cast (Nat.two_mul d_k).symm (Fin.natAdd d_k r), j)))))))
    (fun h s j ↦ OMinimalStructure.IsDefinableFun.proj hU
      (Fin.natAdd (N * d_in) (Fin.castAdd P₂ (finProdFinEquiv (h, Fin.natAdd (2 * d_k * d_in)
        (finProdFinEquiv (s, j)))))))
    (fun o idx ↦ OMinimalStructure.IsDefinableFun.proj hU
      (Fin.natAdd (N * d_in) (Fin.natAdd P₁ (finProdFinEquiv (o, idx)))))
    p.1 p.2

/-- Joint definability of `multiHeadAttentionFlat` in `Real.anExpOMinimalStructure`. -/
theorem isDefinableMap_multiHeadAttentionFlat_anExp {N H d_in d_k d_v d_out : ℕ}
    (hN : 0 < N) (hd_k : 0 < d_k) (lam : ℝ) :
    Real.anExpOMinimalStructure.IsDefinableMap Set.univ
      (multiHeadAttentionFlat (N := N) (H := H) (d_in := d_in) (d_k := d_k)
        (d_v := d_v) (d_out := d_out) lam) :=
  isDefinableMap_of_le Real.expOMinimalStructure_le_anExp
    (isDefinableMap_multiHeadAttentionFlat hN hd_k lam)

/-- Row-vector self-attention weight `α_{n, m}(Z)` where `Z_n ∈ ℝ^{d_in}` multiplies
`W^Q, W^K ∈ ℝ^{d_in × d_k}` on the right (`(Z_n W^Q)_r = ∑_j Z_{n, j} W^Q_{j, r}`). -/
def rowAttnWeight {T d_in d_k : ℕ} (lam : ℝ) (W_Q W_K : Fin d_in → Fin d_k → ℝ)
    (Z : Fin T → Fin d_in → ℝ) (n m : Fin T) : ℝ :=
  Real.exp (lam * (∑ r : Fin d_k,
      (∑ j : Fin d_in, Z n j * W_Q j r) * (∑ j : Fin d_in, Z m j * W_K j r)) /
    Real.sqrt (d_k : ℝ)) /
  ∑ l : Fin T, Real.exp (lam * (∑ r : Fin d_k,
      (∑ j : Fin d_in, Z n j * W_Q j r) * (∑ j : Fin d_in, Z l j * W_K j r)) /
    Real.sqrt (d_k : ℝ))

lemma rowAttnWeight_def {T d_in d_k : ℕ} (lam : ℝ) (W_Q W_K : Fin d_in → Fin d_k → ℝ)
    (Z : Fin T → Fin d_in → ℝ) (n m : Fin T) :
    rowAttnWeight lam W_Q W_K Z n m =
      Real.exp (lam * (∑ r : Fin d_k,
          (∑ j : Fin d_in, Z n j * W_Q j r) * (∑ j : Fin d_in, Z m j * W_K j r)) /
        Real.sqrt (d_k : ℝ)) /
      ∑ l : Fin T, Real.exp (lam * (∑ r : Fin d_k,
          (∑ j : Fin d_in, Z n j * W_Q j r) * (∑ j : Fin d_in, Z l j * W_K j r)) /
        Real.sqrt (d_k : ℝ)) := by rfl

/-- Row-vector single attention head `Attn_h(Z)_n = ∑_{m=1}^T α^{(h)}_{n, m}(Z) Z_m W^V_h`. -/
def rowAttnHead {T d_in d_k d_v : ℕ} (lam : ℝ) (W_Q W_K : Fin d_in → Fin d_k → ℝ)
    (W_V : Fin d_in → Fin d_v → ℝ) (Z : Fin T → Fin d_in → ℝ) (n : Fin T) : Fin d_v → ℝ :=
  fun s ↦ ∑ m : Fin T, rowAttnWeight lam W_Q W_K Z n m * (∑ j : Fin d_in, Z m j * W_V j s)

lemma rowAttnHead_def {T d_in d_k d_v : ℕ} (lam : ℝ) (W_Q W_K : Fin d_in → Fin d_k → ℝ)
    (W_V : Fin d_in → Fin d_v → ℝ) (Z : Fin T → Fin d_in → ℝ) (n : Fin T) :
    rowAttnHead lam W_Q W_K W_V Z n =
      fun s ↦ ∑ m : Fin T, rowAttnWeight lam W_Q W_K Z n m * (∑ j : Fin d_in, Z m j * W_V j s) :=
  by rfl

@[simp] theorem rowAttnHead_apply {T d_in d_k d_v : ℕ} (lam : ℝ)
    (W_Q W_K : Fin d_in → Fin d_k → ℝ) (W_V : Fin d_in → Fin d_v → ℝ)
    (Z : Fin T → Fin d_in → ℝ) (n : Fin T) (s : Fin d_v) :
    rowAttnHead lam W_Q W_K W_V Z n s =
      ∑ m : Fin T, rowAttnWeight lam W_Q W_K Z n m * (∑ j : Fin d_in, Z m j * W_V j s) := by rfl

/-- Row-vector multi-head self-attention `(⨁_{h=1}^H Attn_h(Z)) W^O` with right multiplication by
`W^O ∈ ℝ^{(H d_v) × d_out}`. -/
def rowMultiHeadAttention {T H d_in d_k d_v d_out : ℕ} (lam : ℝ)
    (Z : Fin T → Fin d_in → ℝ)
    (W_Q W_K : Fin H → Fin d_in → Fin d_k → ℝ)
    (W_V : Fin H → Fin d_in → Fin d_v → ℝ)
    (W_O : Fin (H * d_v) → Fin d_out → ℝ) : Fin T → Fin d_out → ℝ :=
  fun n o ↦ ∑ idx : Fin (H * d_v),
    rowAttnHead lam (W_Q (finProdFinEquiv.symm idx).1) (W_K (finProdFinEquiv.symm idx).1)
      (W_V (finProdFinEquiv.symm idx).1) Z n (finProdFinEquiv.symm idx).2 * W_O idx o

lemma rowMultiHeadAttention_def {T H d_in d_k d_v d_out : ℕ} (lam : ℝ)
    (Z : Fin T → Fin d_in → ℝ)
    (W_Q W_K : Fin H → Fin d_in → Fin d_k → ℝ)
    (W_V : Fin H → Fin d_in → Fin d_v → ℝ)
    (W_O : Fin (H * d_v) → Fin d_out → ℝ) :
    rowMultiHeadAttention lam Z W_Q W_K W_V W_O =
      fun n o ↦ ∑ idx : Fin (H * d_v),
        rowAttnHead lam (W_Q (finProdFinEquiv.symm idx).1) (W_K (finProdFinEquiv.symm idx).1)
          (W_V (finProdFinEquiv.symm idx).1) Z n (finProdFinEquiv.symm idx).2 * W_O idx o := by rfl

@[simp] theorem rowMultiHeadAttention_apply {T H d_in d_k d_v d_out : ℕ} (lam : ℝ)
    (Z : Fin T → Fin d_in → ℝ)
    (W_Q W_K : Fin H → Fin d_in → Fin d_k → ℝ)
    (W_V : Fin H → Fin d_in → Fin d_v → ℝ)
    (W_O : Fin (H * d_v) → Fin d_out → ℝ) (n : Fin T) (o : Fin d_out) :
    rowMultiHeadAttention lam Z W_Q W_K W_V W_O n o =
      ∑ idx : Fin (H * d_v),
        rowAttnHead lam (W_Q (finProdFinEquiv.symm idx).1) (W_K (finProdFinEquiv.symm idx).1)
          (W_V (finProdFinEquiv.symm idx).1) Z n (finProdFinEquiv.symm idx).2 * W_O idx o := by rfl

/-- Exact transpose equivalence between row-vector `rowMultiHeadAttention` and column-vector
`multiHeadAttention`. -/
theorem rowMultiHeadAttention_eq_multiHeadAttention_transpose {T H d_in d_k d_v d_out : ℕ}
    (lam : ℝ) (Z : Fin T → Fin d_in → ℝ)
    (W_Q W_K : Fin H → Fin d_in → Fin d_k → ℝ)
    (W_V : Fin H → Fin d_in → Fin d_v → ℝ)
    (W_O : Fin (H * d_v) → Fin d_out → ℝ) :
    rowMultiHeadAttention lam Z W_Q W_K W_V W_O =
      multiHeadAttention lam Z (fun h r j ↦ W_Q h j r) (fun h r j ↦ W_K h j r)
        (fun h s j ↦ W_V h j s) (fun o idx ↦ W_O idx o) := by
  ext n o
  simp only [rowMultiHeadAttention_apply, multiHeadAttention_apply, rowAttnHead_apply,
    attnHead_apply, rowAttnWeight_def, attnWeight_def]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [mul_comm (W_O idx o)]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp_rw [mul_comm (Z _ _)]

/-- Parameterized definability of `rowMultiHeadAttention` in any o-minimal expansion `S` of
`Real.expOMinimalStructure` (including `Real.expOMinimalStructure` and
`Real.anExpOMinimalStructure`). -/
theorem isDefinableFun_rowMultiHeadAttention {S : OMinimalStructure}
    (hExp : Real.expOMinimalStructure ≤ S) {p T H d_in d_k d_v d_out : ℕ}
    (hT : 0 < T) (hd_k : 0 < d_k) (lam : ℝ) {U : Set (Fin p → ℝ)} (hU : S.IsDefinable U)
    {Z : (Fin p → ℝ) → Fin T → Fin d_in → ℝ}
    {W_Q W_K : (Fin p → ℝ) → Fin H → Fin d_in → Fin d_k → ℝ}
    {W_V : (Fin p → ℝ) → Fin H → Fin d_in → Fin d_v → ℝ}
    {W_O : (Fin p → ℝ) → Fin (H * d_v) → Fin d_out → ℝ}
    (hZ : ∀ n j, S.IsDefinableFun U (fun z ↦ Z z n j))
    (hWQ : ∀ h j r, S.IsDefinableFun U (fun z ↦ W_Q z h j r))
    (hWK : ∀ h j r, S.IsDefinableFun U (fun z ↦ W_K z h j r))
    (hWV : ∀ h j s, S.IsDefinableFun U (fun z ↦ W_V z h j s))
    (hWO : ∀ idx o, S.IsDefinableFun U (fun z ↦ W_O z idx o))
    (n : Fin T) (o : Fin d_out) :
    S.IsDefinableFun U
      (fun z ↦ rowMultiHeadAttention lam (Z z) (W_Q z) (W_K z) (W_V z) (W_O z) n o) := by
  refine (isDefinableFun_windowAttentionGen hExp hd_k (fun _ ↦ Finset.univ)
    (fun _ ↦ ⟨⟨0, hT⟩, Finset.mem_univ _⟩) lam hU hZ hZ
    (fun h r j ↦ hWQ h j r) (fun h r j ↦ hWK h j r) (fun h s j ↦ hWV h j s)
    (fun o' idx ↦ hWO idx o') n o).congr fun z _ ↦ ?_
  exact congrFun (congrFun (rowMultiHeadAttention_eq_multiHeadAttention_transpose lam
    (Z z) (W_Q z) (W_K z) (W_V z) (W_O z)) n) o |>.symm

/-- Scaled dot-product cross-attention weight between query `X_n ∈ ℝ^{d_Q}` and context
`Y_m ∈ ℝ^{d_C}`. -/
def crossAttnWeight {N_Q N_C d_Q d_C d_k : ℕ} (lam : ℝ)
    (W_Q : Fin d_k → Fin d_Q → ℝ) (W_K : Fin d_k → Fin d_C → ℝ)
    (X : Fin N_Q → Fin d_Q → ℝ) (Y : Fin N_C → Fin d_C → ℝ) (n : Fin N_Q) (m : Fin N_C) : ℝ :=
  Real.exp (lam * (∑ r : Fin d_k,
      (∑ j : Fin d_Q, W_Q r j * X n j) * (∑ j : Fin d_C, W_K r j * Y m j)) /
    Real.sqrt (d_k : ℝ)) /
  ∑ l : Fin N_C, Real.exp (lam * (∑ r : Fin d_k,
      (∑ j : Fin d_Q, W_Q r j * X n j) * (∑ j : Fin d_C, W_K r j * Y l j)) /
    Real.sqrt (d_k : ℝ))

lemma crossAttnWeight_def {N_Q N_C d_Q d_C d_k : ℕ} (lam : ℝ)
    (W_Q : Fin d_k → Fin d_Q → ℝ) (W_K : Fin d_k → Fin d_C → ℝ)
    (X : Fin N_Q → Fin d_Q → ℝ) (Y : Fin N_C → Fin d_C → ℝ) (n : Fin N_Q) (m : Fin N_C) :
    crossAttnWeight lam W_Q W_K X Y n m =
      Real.exp (lam * (∑ r : Fin d_k,
          (∑ j : Fin d_Q, W_Q r j * X n j) * (∑ j : Fin d_C, W_K r j * Y m j)) /
        Real.sqrt (d_k : ℝ)) /
      ∑ l : Fin N_C, Real.exp (lam * (∑ r : Fin d_k,
          (∑ j : Fin d_Q, W_Q r j * X n j) * (∑ j : Fin d_C, W_K r j * Y l j)) /
        Real.sqrt (d_k : ℝ)) := by rfl

/-- Single cross-attention head
`CrossAttn_h(X, Y)_n = ∑_{m=1}^{N_C} α^{(h)}_{n, m}(X, Y) W_V^h Y_m`. -/
def crossAttnHead {N_Q N_C d_Q d_C d_k d_v : ℕ} (lam : ℝ)
    (W_Q : Fin d_k → Fin d_Q → ℝ) (W_K : Fin d_k → Fin d_C → ℝ) (W_V : Fin d_v → Fin d_C → ℝ)
    (X : Fin N_Q → Fin d_Q → ℝ) (Y : Fin N_C → Fin d_C → ℝ) (n : Fin N_Q) : Fin d_v → ℝ :=
  fun s ↦ ∑ m : Fin N_C, crossAttnWeight lam W_Q W_K X Y n m * (∑ j : Fin d_C, W_V s j * Y m j)

lemma crossAttnHead_def {N_Q N_C d_Q d_C d_k d_v : ℕ} (lam : ℝ)
    (W_Q : Fin d_k → Fin d_Q → ℝ) (W_K : Fin d_k → Fin d_C → ℝ) (W_V : Fin d_v → Fin d_C → ℝ)
    (X : Fin N_Q → Fin d_Q → ℝ) (Y : Fin N_C → Fin d_C → ℝ) (n : Fin N_Q) :
    crossAttnHead lam W_Q W_K W_V X Y n =
      fun s ↦ ∑ m : Fin N_C,
        crossAttnWeight lam W_Q W_K X Y n m * (∑ j : Fin d_C, W_V s j * Y m j) := by rfl

@[simp] theorem crossAttnHead_apply {N_Q N_C d_Q d_C d_k d_v : ℕ} (lam : ℝ)
    (W_Q : Fin d_k → Fin d_Q → ℝ) (W_K : Fin d_k → Fin d_C → ℝ) (W_V : Fin d_v → Fin d_C → ℝ)
    (X : Fin N_Q → Fin d_Q → ℝ) (Y : Fin N_C → Fin d_C → ℝ) (n : Fin N_Q) (s : Fin d_v) :
    crossAttnHead lam W_Q W_K W_V X Y n s =
      ∑ m : Fin N_C, crossAttnWeight lam W_Q W_K X Y n m * (∑ j : Fin d_C, W_V s j * Y m j) := by
  rfl

/-- Multi-head cross-attention map
`CrossMHA(X, Y)_n = W_O (CrossAttn_1(X, Y)_n, ..., CrossAttn_H(X, Y)_n)`. -/
def multiHeadCrossAttention {N_Q N_C H d_Q d_C d_k d_v d_out : ℕ} (lam : ℝ)
    (X : Fin N_Q → Fin d_Q → ℝ) (Y : Fin N_C → Fin d_C → ℝ)
    (W_Q : Fin H → Fin d_k → Fin d_Q → ℝ)
    (W_K : Fin H → Fin d_k → Fin d_C → ℝ)
    (W_V : Fin H → Fin d_v → Fin d_C → ℝ)
    (W_O : Fin d_out → Fin (H * d_v) → ℝ) : Fin N_Q → Fin d_out → ℝ :=
  fun n o ↦ ∑ idx : Fin (H * d_v),
    W_O o idx *
      crossAttnHead lam (W_Q (finProdFinEquiv.symm idx).1) (W_K (finProdFinEquiv.symm idx).1)
        (W_V (finProdFinEquiv.symm idx).1) X Y n (finProdFinEquiv.symm idx).2

lemma multiHeadCrossAttention_def {N_Q N_C H d_Q d_C d_k d_v d_out : ℕ} (lam : ℝ)
    (X : Fin N_Q → Fin d_Q → ℝ) (Y : Fin N_C → Fin d_C → ℝ)
    (W_Q : Fin H → Fin d_k → Fin d_Q → ℝ)
    (W_K : Fin H → Fin d_k → Fin d_C → ℝ)
    (W_V : Fin H → Fin d_v → Fin d_C → ℝ)
    (W_O : Fin d_out → Fin (H * d_v) → ℝ) :
    multiHeadCrossAttention lam X Y W_Q W_K W_V W_O =
      fun n o ↦ ∑ idx : Fin (H * d_v),
        W_O o idx *
          crossAttnHead lam (W_Q (finProdFinEquiv.symm idx).1) (W_K (finProdFinEquiv.symm idx).1)
            (W_V (finProdFinEquiv.symm idx).1) X Y n (finProdFinEquiv.symm idx).2 := by rfl

@[simp] theorem multiHeadCrossAttention_apply {N_Q N_C H d_Q d_C d_k d_v d_out : ℕ} (lam : ℝ)
    (X : Fin N_Q → Fin d_Q → ℝ) (Y : Fin N_C → Fin d_C → ℝ)
    (W_Q : Fin H → Fin d_k → Fin d_Q → ℝ)
    (W_K : Fin H → Fin d_k → Fin d_C → ℝ)
    (W_V : Fin H → Fin d_v → Fin d_C → ℝ)
    (W_O : Fin d_out → Fin (H * d_v) → ℝ) (n : Fin N_Q) (o : Fin d_out) :
    multiHeadCrossAttention lam X Y W_Q W_K W_V W_O n o =
      ∑ idx : Fin (H * d_v),
        W_O o idx *
          crossAttnHead lam (W_Q (finProdFinEquiv.symm idx).1) (W_K (finProdFinEquiv.symm idx).1)
            (W_V (finProdFinEquiv.symm idx).1) X Y n (finProdFinEquiv.symm idx).2 := by rfl

/-- Flattened Euclidean multi-head cross-attention map jointly in `(X, Y)` and
`((W_Q^h, W_K^h, W_V^h)_{h=1}^H, W_O)`. -/
def multiHeadCrossAttentionFlat {N_Q N_C H d_Q d_C d_k d_v d_out : ℕ} (lam : ℝ)
    (z : Fin ((N_Q * d_Q + N_C * d_C) +
      (H * ((d_k * d_Q + d_k * d_C) + d_v * d_C) + d_out * (H * d_v))) → ℝ) :
    Fin (N_Q * d_out) → ℝ :=
  let zXY := OMinimalStructure.splitLeft z
  let zX := OMinimalStructure.splitLeft zXY
  let zY := OMinimalStructure.splitRight zXY
  let θ := OMinimalStructure.splitRight z
  let θH := OMinimalStructure.splitLeft θ
  let θO := OMinimalStructure.splitRight θ
  let X : Fin N_Q → Fin d_Q → ℝ := fun n j ↦ zX (finProdFinEquiv (n, j))
  let Y : Fin N_C → Fin d_C → ℝ := fun m j ↦ zY (finProdFinEquiv (m, j))
  let W_Q : Fin H → Fin d_k → Fin d_Q → ℝ := fun h r j ↦
    θH (finProdFinEquiv (h, Fin.castAdd (d_v * d_C)
      (Fin.castAdd (d_k * d_C) (finProdFinEquiv (r, j)))))
  let W_K : Fin H → Fin d_k → Fin d_C → ℝ := fun h r j ↦
    θH (finProdFinEquiv (h, Fin.castAdd (d_v * d_C)
      (Fin.natAdd (d_k * d_Q) (finProdFinEquiv (r, j)))))
  let W_V : Fin H → Fin d_v → Fin d_C → ℝ := fun h s j ↦
    θH (finProdFinEquiv (h, Fin.natAdd (d_k * d_Q + d_k * d_C) (finProdFinEquiv (s, j))))
  let W_O : Fin d_out → Fin (H * d_v) → ℝ := fun o idx ↦ θO (finProdFinEquiv (o, idx))
  fun m ↦
    let p := finProdFinEquiv.symm m
    multiHeadCrossAttention lam X Y W_Q W_K W_V W_O p.1 p.2

lemma multiHeadCrossAttentionFlat_def {N_Q N_C H d_Q d_C d_k d_v d_out : ℕ} (lam : ℝ)
    (z : Fin ((N_Q * d_Q + N_C * d_C) +
      (H * ((d_k * d_Q + d_k * d_C) + d_v * d_C) + d_out * (H * d_v))) → ℝ)
    (m : Fin (N_Q * d_out)) :
    multiHeadCrossAttentionFlat lam z m =
      multiHeadCrossAttention lam
        (fun n j ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitLeft z)
          (finProdFinEquiv (n, j)))
        (fun c j ↦ OMinimalStructure.splitRight (OMinimalStructure.splitLeft z)
          (finProdFinEquiv (c, j)))
        (fun h r j ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitRight z)
          (finProdFinEquiv (h, Fin.castAdd (d_v * d_C)
            (Fin.castAdd (d_k * d_C) (finProdFinEquiv (r, j))))))
        (fun h r j ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitRight z)
          (finProdFinEquiv (h, Fin.castAdd (d_v * d_C)
            (Fin.natAdd (d_k * d_Q) (finProdFinEquiv (r, j))))))
        (fun h s j ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitRight z)
          (finProdFinEquiv (h, Fin.natAdd (d_k * d_Q + d_k * d_C) (finProdFinEquiv (s, j)))))
        (fun o idx ↦ OMinimalStructure.splitRight (OMinimalStructure.splitRight z)
          (finProdFinEquiv (o, idx)))
        (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2 := by rfl

@[simp] theorem multiHeadCrossAttentionFlat_apply_equiv {N_Q N_C H d_Q d_C d_k d_v d_out : ℕ}
    (lam : ℝ)
    (z : Fin ((N_Q * d_Q + N_C * d_C) +
      (H * ((d_k * d_Q + d_k * d_C) + d_v * d_C) + d_out * (H * d_v))) → ℝ)
    (n : Fin N_Q) (o : Fin d_out) :
    multiHeadCrossAttentionFlat lam z (finProdFinEquiv (n, o)) =
      multiHeadCrossAttention lam
        (fun n' j ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitLeft z)
          (finProdFinEquiv (n', j)))
        (fun c j ↦ OMinimalStructure.splitRight (OMinimalStructure.splitLeft z)
          (finProdFinEquiv (c, j)))
        (fun h r j ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitRight z)
          (finProdFinEquiv (h, Fin.castAdd (d_v * d_C)
            (Fin.castAdd (d_k * d_C) (finProdFinEquiv (r, j))))))
        (fun h r j ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitRight z)
          (finProdFinEquiv (h, Fin.castAdd (d_v * d_C)
            (Fin.natAdd (d_k * d_Q) (finProdFinEquiv (r, j))))))
        (fun h s j ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitRight z)
          (finProdFinEquiv (h, Fin.natAdd (d_k * d_Q + d_k * d_C) (finProdFinEquiv (s, j)))))
        (fun o' idx ↦ OMinimalStructure.splitRight (OMinimalStructure.splitRight z)
          (finProdFinEquiv (o', idx)))
        n o := by
  rw [multiHeadCrossAttentionFlat_def, Equiv.symm_apply_apply]

/-- Joint definability of multi-head cross-attention (`0 < N_C`, `0 < d_k`) in
`Real.expOMinimalStructure`. -/
theorem isDefinableMap_multiHeadCrossAttentionFlat {N_Q N_C H d_Q d_C d_k d_v d_out : ℕ}
    (hN_C : 0 < N_C) (hd_k : 0 < d_k) (lam : ℝ) :
    Real.expOMinimalStructure.IsDefinableMap Set.univ
      (multiHeadCrossAttentionFlat (N_Q := N_Q) (N_C := N_C) (H := H) (d_Q := d_Q)
        (d_C := d_C) (d_k := d_k) (d_v := d_v) (d_out := d_out) lam) := by
  let Din := N_Q * d_Q + N_C * d_C
  let P₁ := H * ((d_k * d_Q + d_k * d_C) + d_v * d_C)
  let P₂ := d_out * (H * d_v)
  have hU := OMinimalStructure.IsDefinable.univ Real.expOMinimalStructure (Din + (P₁ + P₂))
  refine ⟨hU, fun m ↦ ?_⟩
  let p := finProdFinEquiv.symm m
  exact isDefinableFun_windowAttentionGen le_rfl hd_k (fun _ ↦ Finset.univ)
    (fun _ ↦ ⟨⟨0, hN_C⟩, Finset.mem_univ _⟩) lam hU
    (fun n j ↦ OMinimalStructure.IsDefinableFun.proj hU
      (Fin.castAdd (P₁ + P₂) (Fin.castAdd (N_C * d_C) (finProdFinEquiv (n, j)))))
    (fun c j ↦ OMinimalStructure.IsDefinableFun.proj hU
      (Fin.castAdd (P₁ + P₂) (Fin.natAdd (N_Q * d_Q) (finProdFinEquiv (c, j)))))
    (fun h r j ↦ OMinimalStructure.IsDefinableFun.proj hU
      (Fin.natAdd Din (Fin.castAdd P₂ (finProdFinEquiv (h, Fin.castAdd (d_v * d_C)
        (Fin.castAdd (d_k * d_C) (finProdFinEquiv (r, j))))))))
    (fun h r j ↦ OMinimalStructure.IsDefinableFun.proj hU
      (Fin.natAdd Din (Fin.castAdd P₂ (finProdFinEquiv (h, Fin.castAdd (d_v * d_C)
        (Fin.natAdd (d_k * d_Q) (finProdFinEquiv (r, j))))))))
    (fun h s j ↦ OMinimalStructure.IsDefinableFun.proj hU
      (Fin.natAdd Din (Fin.castAdd P₂ (finProdFinEquiv (h, Fin.natAdd (d_k * d_Q + d_k * d_C)
        (finProdFinEquiv (s, j)))))))
    (fun o idx ↦ OMinimalStructure.IsDefinableFun.proj hU
      (Fin.natAdd Din (Fin.natAdd P₁ (finProdFinEquiv (o, idx)))))
    p.1 p.2

/-- Sliding-window self-attention weight restricted to window `W n ⊆ Fin N`. -/
def slidingWindowAttnWeight {N d_in d_k : ℕ} (W : Fin N → Finset (Fin N)) (lam : ℝ)
    (W_Q W_K : Fin d_k → Fin d_in → ℝ) (X : Fin N → Fin d_in → ℝ) (n m : Fin N) : ℝ :=
  Real.exp (lam * (∑ r : Fin d_k,
      (∑ j : Fin d_in, W_Q r j * X n j) * (∑ j : Fin d_in, W_K r j * X m j)) /
    Real.sqrt (d_k : ℝ)) /
  ∑ l ∈ W n, Real.exp (lam * (∑ r : Fin d_k,
      (∑ j : Fin d_in, W_Q r j * X n j) * (∑ j : Fin d_in, W_K r j * X l j)) /
    Real.sqrt (d_k : ℝ))

lemma slidingWindowAttnWeight_def {N d_in d_k : ℕ} (W : Fin N → Finset (Fin N)) (lam : ℝ)
    (W_Q W_K : Fin d_k → Fin d_in → ℝ) (X : Fin N → Fin d_in → ℝ) (n m : Fin N) :
    slidingWindowAttnWeight W lam W_Q W_K X n m =
      Real.exp (lam * (∑ r : Fin d_k,
          (∑ j : Fin d_in, W_Q r j * X n j) * (∑ j : Fin d_in, W_K r j * X m j)) /
        Real.sqrt (d_k : ℝ)) /
      ∑ l ∈ W n, Real.exp (lam * (∑ r : Fin d_k,
          (∑ j : Fin d_in, W_Q r j * X n j) * (∑ j : Fin d_in, W_K r j * X l j)) /
        Real.sqrt (d_k : ℝ)) := by rfl

/-- Single sliding-window self-attention head `SWAttn_h(X)_n = ∑_{m ∈ W(n)} α_{n, m} W_V^h X_m`. -/
def slidingWindowAttnHead {N d_in d_k d_v : ℕ} (W : Fin N → Finset (Fin N)) (lam : ℝ)
    (W_Q W_K : Fin d_k → Fin d_in → ℝ) (W_V : Fin d_v → Fin d_in → ℝ)
    (X : Fin N → Fin d_in → ℝ) (n : Fin N) : Fin d_v → ℝ :=
  fun s ↦ ∑ m ∈ W n,
    slidingWindowAttnWeight W lam W_Q W_K X n m * (∑ j : Fin d_in, W_V s j * X m j)

lemma slidingWindowAttnHead_def {N d_in d_k d_v : ℕ} (W : Fin N → Finset (Fin N)) (lam : ℝ)
    (W_Q W_K : Fin d_k → Fin d_in → ℝ) (W_V : Fin d_v → Fin d_in → ℝ)
    (X : Fin N → Fin d_in → ℝ) (n : Fin N) :
    slidingWindowAttnHead W lam W_Q W_K W_V X n =
      fun s ↦ ∑ m ∈ W n,
        slidingWindowAttnWeight W lam W_Q W_K X n m * (∑ j : Fin d_in, W_V s j * X m j) := by rfl

@[simp] theorem slidingWindowAttnHead_apply {N d_in d_k d_v : ℕ} (W : Fin N → Finset (Fin N))
    (lam : ℝ) (W_Q W_K : Fin d_k → Fin d_in → ℝ) (W_V : Fin d_v → Fin d_in → ℝ)
    (X : Fin N → Fin d_in → ℝ) (n : Fin N) (s : Fin d_v) :
    slidingWindowAttnHead W lam W_Q W_K W_V X n s =
      ∑ m ∈ W n,
        slidingWindowAttnWeight W lam W_Q W_K X n m * (∑ j : Fin d_in, W_V s j * X m j) := by rfl

/-- Multi-head sliding-window self-attention map over windows `W : Fin N → Finset (Fin N)`. -/
def slidingWindowMHA {N H d_in d_k d_v d_out : ℕ} (W : Fin N → Finset (Fin N)) (lam : ℝ)
    (X : Fin N → Fin d_in → ℝ)
    (W_Q W_K : Fin H → Fin d_k → Fin d_in → ℝ)
    (W_V : Fin H → Fin d_v → Fin d_in → ℝ)
    (W_O : Fin d_out → Fin (H * d_v) → ℝ) : Fin N → Fin d_out → ℝ :=
  fun n o ↦ ∑ idx : Fin (H * d_v),
    W_O o idx *
      slidingWindowAttnHead W lam (W_Q (finProdFinEquiv.symm idx).1)
        (W_K (finProdFinEquiv.symm idx).1) (W_V (finProdFinEquiv.symm idx).1) X n
        (finProdFinEquiv.symm idx).2

lemma slidingWindowMHA_def {N H d_in d_k d_v d_out : ℕ} (W : Fin N → Finset (Fin N)) (lam : ℝ)
    (X : Fin N → Fin d_in → ℝ)
    (W_Q W_K : Fin H → Fin d_k → Fin d_in → ℝ)
    (W_V : Fin H → Fin d_v → Fin d_in → ℝ)
    (W_O : Fin d_out → Fin (H * d_v) → ℝ) :
    slidingWindowMHA W lam X W_Q W_K W_V W_O =
      fun n o ↦ ∑ idx : Fin (H * d_v),
        W_O o idx *
          slidingWindowAttnHead W lam (W_Q (finProdFinEquiv.symm idx).1)
            (W_K (finProdFinEquiv.symm idx).1) (W_V (finProdFinEquiv.symm idx).1) X n
            (finProdFinEquiv.symm idx).2 := by rfl

@[simp] theorem slidingWindowMHA_apply {N H d_in d_k d_v d_out : ℕ}
    (W : Fin N → Finset (Fin N)) (lam : ℝ)
    (X : Fin N → Fin d_in → ℝ)
    (W_Q W_K : Fin H → Fin d_k → Fin d_in → ℝ)
    (W_V : Fin H → Fin d_v → Fin d_in → ℝ)
    (W_O : Fin d_out → Fin (H * d_v) → ℝ) (n : Fin N) (o : Fin d_out) :
    slidingWindowMHA W lam X W_Q W_K W_V W_O n o =
      ∑ idx : Fin (H * d_v),
        W_O o idx *
          slidingWindowAttnHead W lam (W_Q (finProdFinEquiv.symm idx).1)
            (W_K (finProdFinEquiv.symm idx).1) (W_V (finProdFinEquiv.symm idx).1) X n
            (finProdFinEquiv.symm idx).2 := by rfl

/-- Flattened Euclidean multi-head sliding-window self-attention map jointly in `X` and
`((W_Q^h, W_K^h, W_V^h)_{h=1}^H, W_O)`. -/
def slidingWindowMHAFlat {N H d_in d_k d_v d_out : ℕ} (W : Fin N → Finset (Fin N)) (lam : ℝ)
    (z : Fin (N * d_in + (H * (2 * d_k * d_in + d_v * d_in) + d_out * (H * d_v))) → ℝ) :
    Fin (N * d_out) → ℝ :=
  let zX := OMinimalStructure.splitLeft z
  let θ := OMinimalStructure.splitRight z
  let θH := OMinimalStructure.splitLeft θ
  let θO := OMinimalStructure.splitRight θ
  let X : Fin N → Fin d_in → ℝ := fun n j ↦ zX (finProdFinEquiv (n, j))
  let W_Q : Fin H → Fin d_k → Fin d_in → ℝ := fun h r j ↦
    θH (finProdFinEquiv (h, Fin.castAdd (d_v * d_in)
      (finProdFinEquiv (Fin.cast (Nat.two_mul d_k).symm (Fin.castAdd d_k r), j))))
  let W_K : Fin H → Fin d_k → Fin d_in → ℝ := fun h r j ↦
    θH (finProdFinEquiv (h, Fin.castAdd (d_v * d_in)
      (finProdFinEquiv (Fin.cast (Nat.two_mul d_k).symm (Fin.natAdd d_k r), j))))
  let W_V : Fin H → Fin d_v → Fin d_in → ℝ := fun h s j ↦
    θH (finProdFinEquiv (h, Fin.natAdd (2 * d_k * d_in) (finProdFinEquiv (s, j))))
  let W_O : Fin d_out → Fin (H * d_v) → ℝ := fun o idx ↦ θO (finProdFinEquiv (o, idx))
  fun m ↦
    let p := finProdFinEquiv.symm m
    slidingWindowMHA W lam X W_Q W_K W_V W_O p.1 p.2

lemma slidingWindowMHAFlat_def {N H d_in d_k d_v d_out : ℕ}
    (W : Fin N → Finset (Fin N)) (lam : ℝ)
    (z : Fin (N * d_in + (H * (2 * d_k * d_in + d_v * d_in) + d_out * (H * d_v))) → ℝ)
    (m : Fin (N * d_out)) :
    slidingWindowMHAFlat W lam z m =
      slidingWindowMHA W lam
        (fun n j ↦ OMinimalStructure.splitLeft z (finProdFinEquiv (n, j)))
        (fun h r j ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitRight z)
          (finProdFinEquiv (h, Fin.castAdd (d_v * d_in)
            (finProdFinEquiv (Fin.cast (Nat.two_mul d_k).symm (Fin.castAdd d_k r), j)))))
        (fun h r j ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitRight z)
          (finProdFinEquiv (h, Fin.castAdd (d_v * d_in)
            (finProdFinEquiv (Fin.cast (Nat.two_mul d_k).symm (Fin.natAdd d_k r), j)))))
        (fun h s j ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitRight z)
          (finProdFinEquiv (h, Fin.natAdd (2 * d_k * d_in) (finProdFinEquiv (s, j)))))
        (fun o idx ↦ OMinimalStructure.splitRight (OMinimalStructure.splitRight z)
          (finProdFinEquiv (o, idx)))
        (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2 := by rfl

@[simp] theorem slidingWindowMHAFlat_apply_equiv {N H d_in d_k d_v d_out : ℕ}
    (W : Fin N → Finset (Fin N)) (lam : ℝ)
    (z : Fin (N * d_in + (H * (2 * d_k * d_in + d_v * d_in) + d_out * (H * d_v))) → ℝ)
    (n : Fin N) (o : Fin d_out) :
    slidingWindowMHAFlat W lam z (finProdFinEquiv (n, o)) =
      slidingWindowMHA W lam
        (fun n' j ↦ OMinimalStructure.splitLeft z (finProdFinEquiv (n', j)))
        (fun h r j ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitRight z)
          (finProdFinEquiv (h, Fin.castAdd (d_v * d_in)
            (finProdFinEquiv (Fin.cast (Nat.two_mul d_k).symm (Fin.castAdd d_k r), j)))))
        (fun h r j ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitRight z)
          (finProdFinEquiv (h, Fin.castAdd (d_v * d_in)
            (finProdFinEquiv (Fin.cast (Nat.two_mul d_k).symm (Fin.natAdd d_k r), j)))))
        (fun h s j ↦ OMinimalStructure.splitLeft (OMinimalStructure.splitRight z)
          (finProdFinEquiv (h, Fin.natAdd (2 * d_k * d_in) (finProdFinEquiv (s, j)))))
        (fun o' idx ↦ OMinimalStructure.splitRight (OMinimalStructure.splitRight z)
          (finProdFinEquiv (o', idx)))
        n o := by
  rw [slidingWindowMHAFlat_def, Equiv.symm_apply_apply]

/-- Joint definability of multi-head sliding-window self-attention (`∀ n, (W n).Nonempty`,
`0 < d_k`) in `Real.expOMinimalStructure`. -/
theorem isDefinableMap_slidingWindowMHAFlat {N H d_in d_k d_v d_out : ℕ}
    {W : Fin N → Finset (Fin N)} (hW : ∀ n : Fin N, (W n).Nonempty) (hd_k : 0 < d_k) (lam : ℝ) :
    Real.expOMinimalStructure.IsDefinableMap Set.univ
      (slidingWindowMHAFlat (H := H) (d_in := d_in) (d_k := d_k) (d_v := d_v) (d_out := d_out)
        W lam) := by
  let P₁ := H * (2 * d_k * d_in + d_v * d_in)
  let P₂ := d_out * (H * d_v)
  have hU := OMinimalStructure.IsDefinable.univ Real.expOMinimalStructure (N * d_in + (P₁ + P₂))
  refine ⟨hU, fun m ↦ ?_⟩
  let p := finProdFinEquiv.symm m
  exact isDefinableFun_windowAttentionGen le_rfl hd_k W hW lam hU
    (fun n j ↦ OMinimalStructure.IsDefinableFun.proj hU
      (Fin.castAdd (P₁ + P₂) (finProdFinEquiv (n, j))))
    (fun n j ↦ OMinimalStructure.IsDefinableFun.proj hU
      (Fin.castAdd (P₁ + P₂) (finProdFinEquiv (n, j))))
    (fun h r j ↦ OMinimalStructure.IsDefinableFun.proj hU
      (Fin.natAdd (N * d_in) (Fin.castAdd P₂ (finProdFinEquiv (h, Fin.castAdd (d_v * d_in)
        (finProdFinEquiv (Fin.cast (Nat.two_mul d_k).symm (Fin.castAdd d_k r), j)))))))
    (fun h r j ↦ OMinimalStructure.IsDefinableFun.proj hU
      (Fin.natAdd (N * d_in) (Fin.castAdd P₂ (finProdFinEquiv (h, Fin.castAdd (d_v * d_in)
        (finProdFinEquiv (Fin.cast (Nat.two_mul d_k).symm (Fin.natAdd d_k r), j)))))))
    (fun h s j ↦ OMinimalStructure.IsDefinableFun.proj hU
      (Fin.natAdd (N * d_in) (Fin.castAdd P₂ (finProdFinEquiv (h, Fin.natAdd (2 * d_k * d_in)
        (finProdFinEquiv (s, j)))))))
    (fun o idx ↦ OMinimalStructure.IsDefinableFun.proj hU
      (Fin.natAdd (N * d_in) (Fin.natAdd P₁ (finProdFinEquiv (o, idx)))))
    p.1 p.2

end Papers.arxiv_2605_07097
