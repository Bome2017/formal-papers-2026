module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sebastian Bergmann, Christof Külske, and
Niklas Schubert, "Dynamical Gibbs-non-Gibbs transitions for finite-alphabet models on trees",
arXiv:2608.14802 (v1), https://arxiv.org/abs/2608.14802v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Papers.arxiv_2608_14802.TreeContraction

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Decay of Boundary Influence for Inhomogeneous Tree Contractions

This module formalizes exponential decay of boundary-data influence under depth-`n` inhomogeneous
compositions of `s`-tree contractions on bounded invariant sets (Appendix A of `arXiv:2608.14802v1`)
together with its transport to locally finite rooted trees `(G, o)` and concrete benchmarks on `ℝ`:

1. **Invariance across depth-`n` tree levels
   (`Papers.arxiv_2608_14802.treeCompLevel_mem_of_mapsTo`,
   `Papers.arxiv_2608_14802.treeCompLevel_mem`, `Papers.arxiv_2608_14802.treeCompOutput_mem`)**:
   if every map in a tree-indexed family maps `U₀^s` into `U₀`, all intermediate evaluations and the
   root output remain in `U₀` whenever the depth-`n` boundary data lies in `U₀`.
2. **Exponential decay of boundary influence
   (`Papers.arxiv_2608_14802.maxTupleDist_treeCompLevel_le_of_uniform`,
   `Papers.arxiv_2608_14802.dist_treeCompOutput_le`,
   `Papers.arxiv_2608_14802.dist_treeCompOutput_le_of_isTreeContractionWith`,
   `Papers.arxiv_2608_14802.tendsto_dist_treeCompOutput_atTop_zero`)**: for any `A`-indexed family
   of `s`-tree contractions on `U₀` with supremum contraction constant `λ = sSup (range lamFam) < 1`
   preserving a bounded set `U₀`, depth-`n` root outputs satisfy `d(x_n, y_n) ≤ λ^n diam(U₀)` and
   converge to `0` in distance as `n → ∞`.
3. **Rooted-tree sector contraction decay
   (`Papers.arxiv_2608_14802.dist_finsetTreeContraction_le`)**: finset-indexed version along
   `hTree.childrenFinset o w` inside `hTree.sector o v₀` on any locally finite tree `(G, hTree)`.
4. **Concrete positive and negative benchmarks on `ℝ`** verifying strict decay on `[0, 1]` and
   sharpness of `λ < 1`.

## Main declarations

- `Papers.arxiv_2608_14802.treeCompLevel_mem_of_mapsTo`,
  `Papers.arxiv_2608_14802.treeCompLevel_mem`, `Papers.arxiv_2608_14802.treeCompOutput_mem`
- `Papers.arxiv_2608_14802.maxTupleDist_treeCompLevel_le_of_uniform`
- `Papers.arxiv_2608_14802.dist_treeCompOutput_le`,
  `Papers.arxiv_2608_14802.dist_treeCompOutput_le_of_isTreeContractionWith`,
  `Papers.arxiv_2608_14802.tendsto_dist_treeCompOutput_atTop_zero`
- `Papers.arxiv_2608_14802.dist_finsetTreeContraction_le`
- `Papers.arxiv_2608_14802.dist_treeCompOutput_exampleTreeMapFam_le`,
  `Papers.arxiv_2608_14802.not_isTreeContraction_evalZero`

## Source correspondence

Corresponds to `arXiv:2608.14802v1`:
- `\label{lem: decay influence of inhomogeneous tree contractions}` (Appendix A):
  `Papers.arxiv_2608_14802.dist_treeCompOutput_le`,
  `Papers.arxiv_2608_14802.dist_treeCompOutput_le_of_isTreeContractionWith`,
  `Papers.arxiv_2608_14802.tendsto_dist_treeCompOutput_atTop_zero`,
  `Papers.arxiv_2608_14802.dist_finsetTreeContraction_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_14802

/-! ### Decay of Boundary Influence for Inhomogeneous Tree Contractions -/

section TreeContractionDecay

/-- If every map in `Gseq` preserves `U₀` on `s`-tuples and the depth-`n` boundary data `u` lies in
`U₀`, then all intermediate tree-composition values `treeCompLevel Gseq n u i hi j` belong to
`U₀`. -/
theorem treeCompLevel_mem_of_mapsTo {U : Type*} {s : ℕ} {U₀ : Set U}
    (Gseq : ∀ i : ℕ, Fin (s ^ i) → ((Fin s → U) → U))
    (hInv : ∀ (i : ℕ) (j : Fin (s ^ i)) (x : Fin s → U), (∀ r, x r ∈ U₀) → Gseq i j x ∈ U₀)
    (n : ℕ) {u : Fin (s ^ n) → U} (hu : ∀ j, u j ∈ U₀)
    (i : ℕ) (hi : i ≤ n) (j : Fin (s ^ i)) :
    treeCompLevel Gseq n u i hi j ∈ U₀ := by
  suffices ∀ (k i : ℕ) (hi : i ≤ n), n - i = k → ∀ j : Fin (s ^ i),
      treeCompLevel Gseq n u i hi j ∈ U₀ from this (n - i) i hi rfl j
  intro k
  induction k with
  | zero =>
    intro i hi hki j
    have hin : i = n := by omega
    subst hin
    simpa using hu j
  | succ k ih =>
    intro i hi hki j
    have hlt : i < n := by omega
    rw [show treeCompLevel Gseq n u i hi j = treeCompLevel Gseq n u i hlt.le j from rfl,
      treeCompLevel_of_lt Gseq n u hlt j]
    exact hInv i j _ fun r ↦ ih (i + 1) hlt (by omega) (treeCompChildIdx j r)

/-- All intermediate levels of a depth-`n` tree composition drawn from an `A`-indexed invariant
family `Gfam` remain in `U₀` whenever the boundary data `u` lies in `U₀`. -/
theorem treeCompLevel_mem {U A : Type*} {s : ℕ} {U₀ : Set U}
    (Gfam : A → ((Fin s → U) → U))
    (hInv : ∀ a (x : Fin s → U), (∀ r, x r ∈ U₀) → Gfam a x ∈ U₀)
    (a : ∀ i : ℕ, Fin (s ^ i) → A) (n : ℕ) {u : Fin (s ^ n) → U} (hu : ∀ j, u j ∈ U₀)
    (i : ℕ) (hi : i ≤ n) (j : Fin (s ^ i)) :
    treeCompLevel (fun i j ↦ Gfam (a i j)) n u i hi j ∈ U₀ :=
  treeCompLevel_mem_of_mapsTo (fun i j ↦ Gfam (a i j)) (fun i j ↦ hInv (a i j)) n hu i hi j

/-- The root output `treeCompOutput` of a depth-`n` tree composition drawn from an `A`-indexed
invariant family `Gfam` lies in `U₀` whenever the boundary data `u` lies in `U₀`. -/
theorem treeCompOutput_mem {U A : Type*} {s : ℕ} {U₀ : Set U}
    (Gfam : A → ((Fin s → U) → U))
    (hInv : ∀ a (x : Fin s → U), (∀ r, x r ∈ U₀) → Gfam a x ∈ U₀)
    (a : ∀ i : ℕ, Fin (s ^ i) → A) (n : ℕ) {u : Fin (s ^ n) → U} (hu : ∀ j, u j ∈ U₀) :
    treeCompOutput (fun i j ↦ Gfam (a i j)) n u ∈ U₀ :=
  treeCompLevel_mem Gfam hInv a n hu 0 (Nat.zero_le n) ⟨0, Nat.zero_lt_one⟩

/-- Levelwise contraction decay `maxTupleDist X^{(n, i)} Y^{(n, i)} ≤ lam ^ (n - i) * diam(U₀)` for
a tree-indexed sequence of `s`-tree contractions on a bounded invariant subset `U₀`. -/
theorem maxTupleDist_treeCompLevel_le_of_uniform {U : Type*} [MetricSpace U] {s : ℕ}
    {U₀ : Set U} (hBounded : Bornology.IsBounded U₀) {lam : ℝ}
    (Gseq : ∀ i : ℕ, Fin (s ^ i) → ((Fin s → U) → U))
    (hContr : ∀ (i : ℕ) (j : Fin (s ^ i)), IsTreeContractionOnWith s U₀ lam (Gseq i j))
    (hInv : ∀ (i : ℕ) (j : Fin (s ^ i)) (x : Fin s → U), (∀ r, x r ∈ U₀) → Gseq i j x ∈ U₀)
    (n : ℕ) {u v : Fin (s ^ n) → U} (hu : ∀ j, u j ∈ U₀) (hv : ∀ j, v j ∈ U₀)
    (i : ℕ) (hi : i ≤ n) :
    maxTupleDist (treeCompLevel Gseq n u i hi) (treeCompLevel Gseq n v i hi) ≤
      lam ^ (n - i) * Metric.diam U₀ := by
  have hlam₀ : 0 ≤ lam := (hContr 0 ⟨0, Nat.zero_lt_one⟩).nonneg
  suffices ∀ (k i : ℕ) (hi : i ≤ n), n - i = k →
      maxTupleDist (treeCompLevel Gseq n u i hi) (treeCompLevel Gseq n v i hi) ≤
        lam ^ k * Metric.diam U₀ from
    this (n - i) i hi rfl
  intro k
  induction k with
  | zero =>
    intro i hi hki
    have hin : i = n := by omega
    subst hin
    simp only [pow_zero, one_mul]
    rw [maxTupleDist_le_iff Metric.diam_nonneg]
    intro j
    simpa using Metric.dist_le_diam_of_mem hBounded (hu j) (hv j)
  | succ k ih =>
    intro i hi hki
    have hlt : i < n := by omega
    have hrhs_nonneg : 0 ≤ lam ^ (k + 1) * Metric.diam U₀ :=
      mul_nonneg (pow_nonneg hlam₀ (k + 1)) Metric.diam_nonneg
    rw [maxTupleDist_le_iff hrhs_nonneg]
    intro j
    have hu_mem : ∀ r : Fin s,
        treeCompLevel Gseq n u (i + 1) hlt (treeCompChildIdx j r) ∈ U₀ :=
      fun r ↦ treeCompLevel_mem_of_mapsTo Gseq hInv n hu (i + 1) hlt (treeCompChildIdx j r)
    have hv_mem : ∀ r : Fin s,
        treeCompLevel Gseq n v (i + 1) hlt (treeCompChildIdx j r) ∈ U₀ :=
      fun r ↦ treeCompLevel_mem_of_mapsTo Gseq hInv n hv (i + 1) hlt (treeCompChildIdx j r)
    have hstep :
        dist (treeCompLevel Gseq n u i hi j) (treeCompLevel Gseq n v i hi j) ≤
          lam * maxTupleDist
            (fun r ↦ treeCompLevel Gseq n u (i + 1) hlt (treeCompChildIdx j r))
            (fun r ↦ treeCompLevel Gseq n v (i + 1) hlt (treeCompChildIdx j r)) := by
      rw [show treeCompLevel Gseq n u i hi j = treeCompLevel Gseq n u i hlt.le j from rfl,
        show treeCompLevel Gseq n v i hi j = treeCompLevel Gseq n v i hlt.le j from rfl,
        treeCompLevel_of_lt Gseq n u hlt j, treeCompLevel_of_lt Gseq n v hlt j]
      exact (hContr i j).dist_le hu_mem hv_mem
    have hchild_le :
        maxTupleDist
          (fun r ↦ treeCompLevel Gseq n u (i + 1) hlt (treeCompChildIdx j r))
          (fun r ↦ treeCompLevel Gseq n v (i + 1) hlt (treeCompChildIdx j r)) ≤
          maxTupleDist
            (treeCompLevel Gseq n u (i + 1) hlt)
            (treeCompLevel Gseq n v (i + 1) hlt) := by
      rw [maxTupleDist_le_iff (maxTupleDist_nonneg _ _)]
      intro r
      exact dist_le_maxTupleDist
        (treeCompLevel Gseq n u (i + 1) hlt)
        (treeCompLevel Gseq n v (i + 1) hlt)
        (treeCompChildIdx j r)
    have hih := ih (i + 1) hlt (by omega)
    calc
      dist (treeCompLevel Gseq n u i hi j) (treeCompLevel Gseq n v i hi j)
        ≤ lam * maxTupleDist
            (treeCompLevel Gseq n u (i + 1) hlt)
            (treeCompLevel Gseq n v (i + 1) hlt) :=
          hstep.trans (mul_le_mul_of_nonneg_left hchild_le hlam₀)
      _ ≤ lam * (lam ^ k * Metric.diam U₀) := mul_le_mul_of_nonneg_left hih hlam₀
      _ = lam ^ (k + 1) * Metric.diam U₀ := by rw [← mul_assoc, ← pow_succ']

/-- Exponential decay of boundary-data influence for inhomogeneous depth-`n` compositions of a
family `Gfam` of subset-restricted `s`-tree contractions on a bounded invariant set `U₀` with
uniformly sub-unit contraction supremum `sSup (Set.range lamFam) < 1`. -/
theorem dist_treeCompOutput_le {U A : Type*} [MetricSpace U] {s : ℕ}
    (Gfam : A → ((Fin s → U) → U)) (lamFam : A → ℝ) {U₀ : Set U}
    (hBounded : Bornology.IsBounded U₀)
    (hContr : ∀ a, IsTreeContractionOnWith s U₀ (lamFam a) (Gfam a))
    (hSup : sSup (Set.range lamFam) < 1)
    (hInv : ∀ a (x : Fin s → U), (∀ r, x r ∈ U₀) → Gfam a x ∈ U₀)
    (a : ∀ i : ℕ, Fin (s ^ i) → A) (n : ℕ)
    {u v : Fin (s ^ n) → U} (hu : ∀ j, u j ∈ U₀) (hv : ∀ j, v j ∈ U₀) :
    dist (treeCompOutput (fun i j ↦ Gfam (a i j)) n u)
      (treeCompOutput (fun i j ↦ Gfam (a i j)) n v) ≤
      (sSup (Set.range lamFam)) ^ n * Metric.diam U₀ := by
  have hBdd : BddAbove (Set.range lamFam) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact (hContr b).lt_one.le
  have hUni : ∀ (i : ℕ) (j : Fin (s ^ i)),
      IsTreeContractionOnWith s U₀ (sSup (Set.range lamFam)) (Gfam (a i j)) :=
    fun i j ↦ (hContr (a i j)).mono (le_csSup hBdd ⟨a i j, rfl⟩) hSup
  have hroot :=
    maxTupleDist_treeCompLevel_le_of_uniform hBounded (fun i j ↦ Gfam (a i j)) hUni
      (fun i j ↦ hInv (a i j)) n hu hv 0 (Nat.zero_le n)
  rw [Nat.sub_zero] at hroot
  exact (dist_le_maxTupleDist _ _ ⟨0, Nat.zero_lt_one⟩).trans hroot

/-- Global `IsTreeContractionWith` specialization of `dist_treeCompOutput_le`: for any family `Gfam`
of global `s`-tree contractions preserving a bounded set `U₀` with `sSup (Set.range lamFam) < 1`,
the depth-`n` root outputs satisfy `dist x_n y_n ≤ (sSup (Set.range lamFam)) ^ n * Metric.diam U₀`.
-/
theorem dist_treeCompOutput_le_of_isTreeContractionWith {U A : Type*} [MetricSpace U] {s : ℕ}
    (Gfam : A → ((Fin s → U) → U)) (lamFam : A → ℝ) {U₀ : Set U}
    (hBounded : Bornology.IsBounded U₀)
    (hContr : ∀ a, IsTreeContractionWith s (lamFam a) (Gfam a))
    (hSup : sSup (Set.range lamFam) < 1)
    (hInv : ∀ a (x : Fin s → U), (∀ r, x r ∈ U₀) → Gfam a x ∈ U₀)
    (a : ∀ i : ℕ, Fin (s ^ i) → A) (n : ℕ)
    {u v : Fin (s ^ n) → U} (hu : ∀ j, u j ∈ U₀) (hv : ∀ j, v j ∈ U₀) :
    dist (treeCompOutput (fun i j ↦ Gfam (a i j)) n u)
      (treeCompOutput (fun i j ↦ Gfam (a i j)) n v) ≤
      (sSup (Set.range lamFam)) ^ n * Metric.diam U₀ :=
  dist_treeCompOutput_le Gfam lamFam hBounded
    (fun b ↦ (hContr b).isTreeContractionOnWith U₀) hSup hInv a n hu hv

/-- Asymptotic independence of depth-`n` boundary data in `U₀`: under the hypotheses of
`dist_treeCompOutput_le`, `dist x_n y_n → 0` as `n → ∞` for any sequences `u n, v n` in `U₀`. -/
theorem tendsto_dist_treeCompOutput_atTop_zero {U A : Type*} [MetricSpace U] {s : ℕ}
    (Gfam : A → ((Fin s → U) → U)) (lamFam : A → ℝ) {U₀ : Set U}
    (hBounded : Bornology.IsBounded U₀)
    (hContr : ∀ a, IsTreeContractionOnWith s U₀ (lamFam a) (Gfam a))
    (hSup : sSup (Set.range lamFam) < 1)
    (hInv : ∀ a (x : Fin s → U), (∀ r, x r ∈ U₀) → Gfam a x ∈ U₀)
    (a : ∀ i : ℕ, Fin (s ^ i) → A)
    {u v : ∀ n : ℕ, Fin (s ^ n) → U}
    (hu : ∀ n j, u n j ∈ U₀) (hv : ∀ n j, v n j ∈ U₀) :
    Filter.Tendsto
      (fun n ↦ dist (treeCompOutput (fun i j ↦ Gfam (a i j)) n (u n))
        (treeCompOutput (fun i j ↦ Gfam (a i j)) n (v n)))
      Filter.atTop (nhds 0) := by
  have hBdd : BddAbove (Set.range lamFam) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨b, rfl⟩
    exact (hContr b).lt_one.le
  let a₀ : A := a 0 ⟨0, Nat.zero_lt_one⟩
  have hSup_nonneg : 0 ≤ sSup (Set.range lamFam) :=
    (hContr a₀).nonneg.trans (le_csSup hBdd ⟨a₀, rfl⟩)
  have hpow :
      Filter.Tendsto (fun n : ℕ ↦ (sSup (Set.range lamFam)) ^ n * Metric.diam U₀)
        Filter.atTop (nhds 0) := by
    simpa [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hSup_nonneg hSup).mul_const (Metric.diam U₀)
  exact squeeze_zero (fun _ ↦ dist_nonneg)
    (fun n ↦ dist_treeCompOutput_le Gfam lamFam hBounded hContr hSup hInv a n (hu n) (hv n))
    hpow

/-- Finset-indexed rooted-tree contraction decay on a locally finite rooted tree `(G, o)` below a
base vertex `v₀`: if two vertex-indexed message families `m₁, m₂ : V → U` lie in a bounded set `U₀`
at distance `k` from `v₀` inside `hTree.sector o v₀` and contract by `lam ≥ 0` across
`hTree.childrenFinset o w` at every vertex `w ∈ hTree.sector o v₀` with `G.dist v₀ w < k`, then
`dist (m₁ v₀) (m₂ v₀) ≤ lam ^ k * Metric.diam U₀`. -/
theorem dist_finsetTreeContraction_le {V U : Type*} [PseudoMetricSpace U]
    {G : SimpleGraph V} [G.LocallyFinite] (hTree : G.IsTree) (o v₀ : V)
    {U₀ : Set U} (hBounded : Bornology.IsBounded U₀)
    {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) {m₁ m₂ : V → U}
    (hbdry₁ : ∀ v ∈ hTree.sector o v₀, G.dist v₀ v = k → m₁ v ∈ U₀)
    (hbdry₂ : ∀ v ∈ hTree.sector o v₀, G.dist v₀ v = k → m₂ v ∈ U₀)
    (hstep : ∀ w ∈ hTree.sector o v₀, G.dist v₀ w < k →
      dist (m₁ w) (m₂ w) ≤
        lam * (((hTree.childrenFinset o w).sup
          (fun c ↦ (⟨dist (m₁ c) (m₂ c), dist_nonneg⟩ : NNReal)) : NNReal) : ℝ)) :
    dist (m₁ v₀) (m₂ v₀) ≤ lam ^ k * Metric.diam U₀ := by
  suffices ∀ (d : ℕ) (w : V), w ∈ hTree.sector o v₀ → G.dist v₀ w ≤ k →
      k - G.dist v₀ w = d → dist (m₁ w) (m₂ w) ≤ lam ^ d * Metric.diam U₀ by
    have hv₀_le : G.dist v₀ v₀ ≤ k := by simp
    simpa [SimpleGraph.dist_self] using
      this k v₀ (hTree.self_mem_sector o v₀) hv₀_le (by simp)
  intro d
  induction d with
  | zero =>
    intro w hw hle hkd
    have hwk : G.dist v₀ w = k := by omega
    simp only [pow_zero, one_mul]
    exact Metric.dist_le_diam_of_mem hBounded (hbdry₁ w hw hwk) (hbdry₂ w hw hwk)
  | succ d ih =>
    intro w hw hle hkd
    have hlt : G.dist v₀ w < k := by omega
    have hsup_le :
        (((hTree.childrenFinset o w).sup
          (fun c ↦ (⟨dist (m₁ c) (m₂ c), dist_nonneg⟩ : NNReal)) : NNReal) : ℝ) ≤
          lam ^ d * Metric.diam U₀ := by
      have hB0 : 0 ≤ lam ^ d * Metric.diam U₀ :=
        mul_nonneg (pow_nonneg hlam d) Metric.diam_nonneg
      let B : NNReal := ⟨lam ^ d * Metric.diam U₀, hB0⟩
      let f : V → NNReal := fun c ↦ ⟨dist (m₁ c) (m₂ c), dist_nonneg⟩
      change (((hTree.childrenFinset o w).sup f : NNReal) : ℝ) ≤ (B : ℝ)
      rw [NNReal.coe_le_coe, Finset.sup_le_iff]
      intro c hc
      rw [← NNReal.coe_le_coe]
      have hchild : hTree.IsChild o w c := (hTree.mem_childrenFinset_iff).mp hc
      have hc_sec : c ∈ hTree.sector o v₀ :=
        hTree.isAncestor_trans hw hchild.isAncestor
      have hdist_w : G.dist o v₀ + G.dist v₀ w = G.dist o w :=
        hTree.isAncestor_iff_dist_add_dist_eq.mp hw
      have hdist_c : G.dist o v₀ + G.dist v₀ c = G.dist o c :=
        hTree.isAncestor_iff_dist_add_dist_eq.mp hc_sec
      have hdist_wc : G.dist o c = G.dist o w + 1 :=
        (hTree.isChild_iff_adj_and_dist_eq.mp hchild).2
      have hv₀c : G.dist v₀ c = G.dist v₀ w + 1 := by omega
      exact ih c hc_sec (by omega) (by omega)
    calc
      dist (m₁ w) (m₂ w)
        ≤ lam * (((hTree.childrenFinset o w).sup
            (fun c ↦ (⟨dist (m₁ c) (m₂ c), dist_nonneg⟩ : NNReal)) : NNReal) : ℝ) :=
          hstep w hw hlt
      _ ≤ lam * (lam ^ d * Metric.diam U₀) := mul_le_mul_of_nonneg_left hsup_le hlam
      _ = lam ^ (d + 1) * Metric.diam U₀ := by rw [← mul_assoc, ← pow_succ']

end TreeContractionDecay

/-! ### Concrete Benchmarks on `ℝ` -/

section Benchmarks

/-- Concrete inhomogeneous family of binary (`s = 2`) affine contractions on `ℝ` indexed by `Bool`,
mapping `[0, 1]²` into `[0, 1]` with distinct fixed points (`0` and `3 / 4`) and contraction
constants `1 / 2` and `1 / 3`. -/
noncomputable def exampleTreeMapFam (b : Bool) (x : Fin 2 → ℝ) : ℝ :=
  match b with
  | false => (x 0 + x 1) / 4
  | true => 1 / 2 + (x 0 + x 1) / 6

/-- Contraction constants `1 / 2` and `1 / 3` associated with `exampleTreeMapFam`. -/
noncomputable def exampleTreeLamFam (b : Bool) : ℝ :=
  match b with
  | false => 1 / 2
  | true => 1 / 3

/-- Defining formula for `exampleTreeMapFam`. -/
theorem exampleTreeMapFam_def (b : Bool) (x : Fin 2 → ℝ) :
    exampleTreeMapFam b x =
      match b with
      | false => (x 0 + x 1) / 4
      | true => 1 / 2 + (x 0 + x 1) / 6 :=
  rfl

/-- Defining formula for `exampleTreeLamFam`. -/
theorem exampleTreeLamFam_def (b : Bool) :
    exampleTreeLamFam b =
      match b with
      | false => 1 / 2
      | true => 1 / 3 :=
  rfl

/-- Both branches of `exampleTreeMapFam` are genuine global `2`-tree contractions on `ℝ`. -/
theorem isTreeContractionWith_exampleTreeMapFam (b : Bool) :
    IsTreeContractionWith 2 (exampleTreeLamFam b) (exampleTreeMapFam b) := by
  cases b
  · refine ⟨by norm_num [exampleTreeLamFam_def], by norm_num [exampleTreeLamFam_def], fun x y ↦ ?_⟩
    have h0 : |x 0 - y 0| ≤ maxTupleDist x y := by
      simpa [Real.dist_eq] using dist_le_maxTupleDist x y 0
    have h1 : |x 1 - y 1| ≤ maxTupleDist x y := by
      simpa [Real.dist_eq] using dist_le_maxTupleDist x y 1
    rw [exampleTreeMapFam_def, exampleTreeMapFam_def, exampleTreeLamFam_def, Real.dist_eq]
    have hsub :
        (x 0 + x 1) / 4 - (y 0 + y 1) / 4 = ((x 0 - y 0) + (x 1 - y 1)) / 4 := by ring
    rw [hsub, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have habs := abs_add_le (x 0 - y 0) (x 1 - y 1)
    linarith
  · refine ⟨by norm_num [exampleTreeLamFam_def], by norm_num [exampleTreeLamFam_def], fun x y ↦ ?_⟩
    have h0 : |x 0 - y 0| ≤ maxTupleDist x y := by
      simpa [Real.dist_eq] using dist_le_maxTupleDist x y 0
    have h1 : |x 1 - y 1| ≤ maxTupleDist x y := by
      simpa [Real.dist_eq] using dist_le_maxTupleDist x y 1
    rw [exampleTreeMapFam_def, exampleTreeMapFam_def, exampleTreeLamFam_def, Real.dist_eq]
    have hsub :
        1 / 2 + (x 0 + x 1) / 6 - (1 / 2 + (y 0 + y 1) / 6) =
          ((x 0 - y 0) + (x 1 - y 1)) / 6 := by ring
    rw [hsub, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    have habs := abs_add_le (x 0 - y 0) (x 1 - y 1)
    linarith

/-- Both branches of `exampleTreeMapFam` map `[0, 1]²` into `[0, 1]`. -/
theorem exampleTreeMapFam_mem_Icc (b : Bool) {x : Fin 2 → ℝ}
    (hx : ∀ r, x r ∈ Set.Icc (0 : ℝ) 1) :
    exampleTreeMapFam b x ∈ Set.Icc (0 : ℝ) 1 := by
  have hx0 := hx 0
  have hx1 := hx 1
  rcases hx0 with ⟨h0l, h0u⟩
  rcases hx1 with ⟨h1l, h1u⟩
  cases b <;> constructor <;> simp only [exampleTreeMapFam_def] <;> linarith

/-- The supremum contraction constant of `exampleTreeLamFam` over `Bool` equals `1 / 2`. -/
theorem sSup_range_exampleTreeLamFam : sSup (Set.range exampleTreeLamFam) = 1 / 2 := by
  have hrange : Set.range exampleTreeLamFam = {1 / 2, 1 / 3} := by
    ext r
    simp only [Set.mem_range, Bool.exists_bool, exampleTreeLamFam_def, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto
  rw [hrange, csSup_pair]
  norm_num

/-- Concrete non-vacuity benchmark on `ℝ`: for any `Bool`-indexed inhomogeneous binary tree
assignment `a` and any depth-`n` boundary configurations `u, v` in `[0, 1]`, the root outputs
satisfy `dist x_n y_n ≤ (1 / 2) ^ n` (and strictly `< 1` for every `n ≥ 1`). -/
theorem dist_treeCompOutput_exampleTreeMapFam_le
    (a : ∀ i : ℕ, Fin (2 ^ i) → Bool) (n : ℕ)
    {u v : Fin (2 ^ n) → ℝ}
    (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 1) :
    dist (treeCompOutput (fun i j ↦ exampleTreeMapFam (a i j)) n u)
      (treeCompOutput (fun i j ↦ exampleTreeMapFam (a i j)) n v) ≤ (1 / 2 : ℝ) ^ n := by
  have hSup : sSup (Set.range exampleTreeLamFam) < 1 := by
    rw [sSup_range_exampleTreeLamFam]
    norm_num
  have hbound :=
    dist_treeCompOutput_le_of_isTreeContractionWith exampleTreeMapFam exampleTreeLamFam
      (Metric.isBounded_Icc (0 : ℝ) 1) isTreeContractionWith_exampleTreeMapFam hSup
      (fun b _ hx ↦ exampleTreeMapFam_mem_Icc b hx) a n hu hv
  rw [sSup_range_exampleTreeLamFam, Real.diam_Icc (by norm_num : (0 : ℝ) ≤ 1)] at hbound
  linarith

/-- Strict contraction benchmark on `ℝ`: for every depth `n ≥ 1`, any two `[0, 1]`-valued boundary
configurations on the depth-`n` binary tree contract to root distance strictly less than `1`. -/
theorem dist_treeCompOutput_exampleTreeMapFam_lt_one
    (a : ∀ i : ℕ, Fin (2 ^ i) → Bool) {n : ℕ} (hn : 1 ≤ n)
    {u v : Fin (2 ^ n) → ℝ}
    (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 1) :
    dist (treeCompOutput (fun i j ↦ exampleTreeMapFam (a i j)) n u)
      (treeCompOutput (fun i j ↦ exampleTreeMapFam (a i j)) n v) < 1 := by
  have hle := dist_treeCompOutput_exampleTreeMapFam_le a n hu hv
  have hpow : (1 / 2 : ℝ) ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  exact hle.trans_lt hpow

/-- Negative benchmark: the non-contractive coordinate projection `(x : Fin 1 → ℝ) ↦ x 0` is not
a `1`-tree contraction on `ℝ`. -/
theorem not_isTreeContraction_evalZero :
    ¬IsTreeContraction 1 (fun x : Fin 1 → ℝ ↦ x 0) := by
  rintro ⟨lam, -, hlt, hbound⟩
  have h10 := hbound (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ))
  dsimp only at h10
  have hmax : maxTupleDist (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ (0 : ℝ)) = 1 := by
    rw [maxTupleDist_eq_sup']
    simp [Real.dist_eq]
  rw [hmax, mul_one, Real.dist_eq, sub_zero, abs_one] at h10
  linarith

end Benchmarks

end Papers.arxiv_2608_14802
