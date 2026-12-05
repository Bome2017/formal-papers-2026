module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kania, Jerzy Kąkol,
   "Pointwise function spaces over compacta are not weak Banach spaces", arXiv:2608.17549,
   https://arxiv.org/abs/2608.17549. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.PointwiseConvergence
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Analysis.NormedSpace.WeakTopology
import PaperLib.Topology.Hyperspace.FiniteSubset
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Data.Nat.Pairing
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.UrysohnsLemma
import Papers.arxiv_2608_17549.Arc
import Papers.arxiv_2608_17549.Cutoff
import Papers.arxiv_2608_17549.DeltaSystem
import Papers.arxiv_2608_17549.FiniteSupport
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

/-!
# Pointwise Function Spaces over Compacta Are Not Weak Banach Spaces

This module completes the proof of the main theorem and corollary of Kania and Kąkol,
*Pointwise function spaces over compacta are not weak Banach spaces* (`arXiv:2608.17549`),
under standard Lean axioms:

1. **Main Theorem (`theoremA`)**: for every compact Hausdorff space `K` and every
   infinite-dimensional real normed space `E` (hence in particular every infinite-dimensional
   real Banach space `E`, since `StrongDual ℝ E` is always complete), there is no continuous
   bijection `h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E` whose inverse is continuous at
   `h 0`.
2. **Homeomorphism consequence (`not_nonempty_homeomorph_weakSpace`)**: `C_p(K)` is never
   homeomorphic to `E_w` when `K` is compact Hausdorff and `E` is an infinite-dimensional real
   normed space.
3. **Two-space and one-space Krupski–Marciszewski corollary (`corollaryB`, `corollaryB_self`)**:
   if `K` is a compact Hausdorff space and `L` is an infinite compact Hausdorff space, then
   `C_p(K)` is not homeomorphic to `C_w(L) = WeakSpace ℝ C(L, ℝ)`; in particular, for any
   infinite compact Hausdorff space `K`, `C_p(K)` and `C_w(K)` are not homeomorphic.
4. **Intended-domain and sharpness witnesses**: concrete unconditional instantiations on
   `Set.Icc (0 : ℝ) 1` and `lp (fun _ : ℕ ↦ ℝ) 2`, alongside a finite-compactum witness
   `PointwiseContinuousMap (Fin n) ℝ ≃ₜ WeakSpace ℝ C(Fin n, ℝ)` demonstrating sharpness of the
   infinite-dimensionality and infiniteness hypotheses.

## Main declarations

* `Papers.arxiv_2608_17549.theoremA`
* `Papers.arxiv_2608_17549.not_nonempty_homeomorph_weakSpace`
* `Papers.arxiv_2608_17549.not_finiteDimensional_continuousMap_of_infinite`
* `Papers.arxiv_2608_17549.corollaryB`
* `Papers.arxiv_2608_17549.corollaryB_self`
* `Papers.arxiv_2608_17549.not_exists_continuous_bijection_unitInterval_lp_two`
* `Papers.arxiv_2608_17549.not_nonempty_homeomorph_unitInterval`
* `Papers.arxiv_2608_17549.nonempty_homeomorph_fin`

## Source correspondence

* `main.tex` (Theorem A, lines 118–126; proof, lines 237–247 and
  434–510): `theoremA` and `not_nonempty_homeomorph_weakSpace`.
* `main.tex` (Corollary B, lines 131–137; proof, lines 512–516):
  `not_finiteDimensional_continuousMap_of_infinite`, `corollaryB`, and `corollaryB_self`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17549

open Filter Set TopologicalSpace Topology
open scoped BigOperators Function

/-! ### 1. Baire Category Reduction, Convergent Arc Sequences, and Subsequence Helpers -/

section Helpers

/-- Baire category step on the compact Hausdorff arc `arcSet hE`: there exist `k, m ≥ 1` such
that `interior (D_{k,m}) \ D_{k-1,m}` is nonempty and open in `arcSet hE`, while
`interior (D_{k-1,m}) = ∅`. -/
private lemma exists_min_k_open_diff {K : Type*} [TopologicalSpace K] [CompactSpace K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : ¬ FiniteDimensional ℝ E)
    {h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E}
    (hcont : Continuous h) (hsurj : Function.Surjective h) (h0 : h 0 = 0) :
    ∃ k m : ℕ, 1 ≤ k ∧ 1 ≤ m ∧
      interior (supportProj hE h (k - 1) m) = ∅ ∧
      IsOpen (interior (supportProj hE h k m) \ supportProj hE h (k - 1) m) ∧
      (interior (supportProj hE h k m) \ supportProj hE h (k - 1) m).Nonempty := by
  classical
  have : CompactSpace (arcSet hE) := isCompact_iff_compactSpace.mp (isCompact_arcSet hE)
  have : Nonempty (arcSet hE) := (nonempty_arcSet hE).to_subtype
  obtain ⟨hprops, hcover⟩ := prop_closed_cover hE hcont hsurj h0
  have hex_pair : ∃ k m : ℕ, 1 ≤ k ∧ 1 ≤ m ∧ (interior (supportProj hE h k m)).Nonempty := by
    by_contra hall
    push Not at hall
    let f : ℕ → Set (arcSet hE) := fun n ↦
      supportProj hE h ((Nat.unpair n).1 + 1) ((Nat.unpair n).2 + 1)
    have hf_closed : ∀ n, IsClosed (f n) := fun n ↦ (hprops _ _).2.2.1
    have hf_nd : ∀ n, IsNowhereDense (f n) := by
      intro n
      rw [(hf_closed n).isNowhereDense_iff]
      exact hall ((Nat.unpair n).1 + 1) ((Nat.unpair n).2 + 1)
        (Nat.succ_le_succ (Nat.zero_le _)) (Nat.succ_le_succ (Nat.zero_le _))
    have hiU : ⋃ n : ℕ, f n = Set.univ := by
      rw [← hcover]
      ext μ
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, f]
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨(Nat.unpair n).1 + 1, Nat.succ_le_succ (Nat.zero_le _),
          (Nat.unpair n).2 + 1, Nat.succ_le_succ (Nat.zero_le _), hn⟩
      · rintro ⟨k, hk, m, hm, hkm⟩
        refine ⟨Nat.pair (k - 1) (m - 1), ?_⟩
        rw [Nat.unpair_pair]
        have hk1 : k - 1 + 1 = k := by omega
        have hm1 : m - 1 + 1 = m := by omega
        simpa [hk1, hm1] using hkm
    have hemp : interior (⋃ n : ℕ, f n) = ∅ :=
      baireSpace_iff_interior_iUnion_eq_empty.mp inferInstance f hf_closed hf_nd
    rw [hiU, interior_univ] at hemp
    exact Set.univ_nonempty.ne_empty hemp
  obtain ⟨k₀, m, hk₀, hm, hne₀⟩ := hex_pair
  have hex_k : ∃ k : ℕ, 1 ≤ k ∧ (interior (supportProj hE h k m)).Nonempty := ⟨k₀, hk₀, hne₀⟩
  let k : ℕ := Nat.find hex_k
  have hk_spec : 1 ≤ k ∧ (interior (supportProj hE h k m)).Nonempty := Nat.find_spec hex_k
  have hprev_emp : interior (supportProj hE h (k - 1) m) = ∅ := by
    by_cases hk1 : k = 1
    · simp [hk1]
    · have hk_prev_ge : 1 ≤ k - 1 := by omega
      have hk_prev_lt : k - 1 < k := by omega
      have hmin := Nat.find_min hex_k hk_prev_lt
      exact Set.not_nonempty_iff_eq_empty.mp fun hne ↦ hmin ⟨hk_prev_ge, hne⟩
  have hG_open : IsOpen (interior (supportProj hE h k m) \ supportProj hE h (k - 1) m) :=
    isOpen_interior.sdiff (hprops (k - 1) m).2.2.1
  have hG_ne : (interior (supportProj hE h k m) \ supportProj hE h (k - 1) m).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hG_emp
    have hsub : interior (supportProj hE h k m) ⊆ supportProj hE h (k - 1) m :=
      Set.sdiff_eq_empty.mp hG_emp
    have hsub_int : interior (supportProj hE h k m) ⊆ interior (supportProj hE h (k - 1) m) :=
      interior_maximal hsub isOpen_interior
    rw [hprev_emp, Set.subset_empty_iff] at hsub_int
    exact hk_spec.2.ne_empty hsub_int
  exact ⟨k, m, hk_spec.1, hm, hprev_emp, hG_open, hG_ne⟩

/-- In any nonempty open subset `G` of `arcSet hE`, there exist `μ_inf ∈ G` and a sequence of
pairwise distinct functionals `μ n ∈ G \ {μ_inf}` converging in norm to `μ_inf`. -/
private lemma exists_convergent_inj_seq_in_arc_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : ¬ FiniteDimensional ℝ E)
    {G : Set (arcSet hE)} (hG_open : IsOpen G) (hG_ne : G.Nonempty) :
    ∃ (μ_inf : arcSet hE) (μ : ℕ → arcSet hE),
      μ_inf ∈ G ∧ (∀ n, μ n ∈ G ∧ μ n ≠ μ_inf) ∧ Function.Injective μ ∧
        Tendsto (fun n ↦ (μ n : StrongDual ℝ E)) atTop (𝓝 (μ_inf : StrongDual ℝ E)) := by
  obtain ⟨μ_inf, hμ_inf⟩ := hG_ne
  let e := arcHomeomorph hE
  let t₀ : Set.Icc (0 : ℝ) 1 := e.symm μ_inf
  have ht₀_mem : t₀ ∈ e ⁻¹' G := by
    change e t₀ ∈ G
    simpa [t₀] using hμ_inf
  have hpre_open : IsOpen (e ⁻¹' G) := hG_open.preimage e.continuous
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hpre_open t₀ ht₀_mem
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
  by_cases ht_half : (t₀ : ℝ) ≤ 1 / 2
  · let s : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
      ⟨(t₀ : ℝ) + δ / ((n : ℝ) + 2), by
        have hpos : 0 < δ / ((n : ℝ) + 2) := div_pos hδ_pos (by positivity)
        have hle : δ / ((n : ℝ) + 2) ≤ δ :=
          div_le_self hδ_pos.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)
        exact ⟨by linarith [t₀.2.1], by linarith⟩⟩
    have hs_mem : ∀ n, s n ∈ e ⁻¹' G := by
      intro n
      refine hr_sub ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hpos : 0 < δ / ((n : ℝ) + 2) := div_pos hδ_pos (by positivity)
      have hle : δ / ((n : ℝ) + 2) ≤ δ :=
        div_le_self hδ_pos.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)
      have heq : (s n : ℝ) - (t₀ : ℝ) = δ / ((n : ℝ) + 2) := by simp [s]
      rw [heq, abs_of_pos hpos]
      exact hle.trans_lt hδ_lt_r
    have hs_ne : ∀ n, s n ≠ t₀ := by
      intro n hsn
      have hval : (s n : ℝ) = (t₀ : ℝ) := congrArg Subtype.val hsn
      have hpos : 0 < δ / ((n : ℝ) + 2) := div_pos hδ_pos (by positivity)
      dsimp [s] at hval
      linarith
    have hs_inj : Function.Injective s := by
      intro i j hij
      have hval : (t₀ : ℝ) + δ / ((i : ℝ) + 2) = (t₀ : ℝ) + δ / ((j : ℝ) + 2) :=
        congrArg Subtype.val hij
      have hdiv : δ / ((i : ℝ) + 2) = δ / ((j : ℝ) + 2) := by linarith
      have hi_pos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
      have hj_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
      have hmul : δ * ((j : ℝ) + 2) = δ * ((i : ℝ) + 2) :=
        (div_eq_div_iff hi_pos.ne' hj_pos.ne').mp hdiv
      have hreal : (i : ℝ) = (j : ℝ) := by
        have h1 := mul_left_cancel₀ hδ_pos.ne' hmul
        linarith
      exact Nat.cast_injective hreal
    have hs_tendsto : Tendsto s atTop (𝓝 t₀) := by
      rw [Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff]
      have hzero : Tendsto (fun n : ℕ ↦ δ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [Function.comp_def, s] using tendsto_const_nhds.add hzero
    refine ⟨μ_inf, fun n ↦ e (s n), hμ_inf, fun n ↦ ⟨hs_mem n, ?_⟩, e.injective.comp hs_inj, ?_⟩
    · intro heq
      apply hs_ne n
      exact e.injective (heq.trans (e.apply_symm_apply μ_inf).symm)
    · have het : Tendsto (fun n ↦ e (s n)) atTop (𝓝 μ_inf) := by
        have h1 := (e.continuous.tendsto t₀).comp hs_tendsto
        simpa [Function.comp_def, t₀] using h1
      simpa [Function.comp_def] using (continuous_subtype_val.tendsto μ_inf).comp het
  · have ht_gt : 1 / 2 < (t₀ : ℝ) := not_le.mp ht_half
    let s : ℕ → Set.Icc (0 : ℝ) 1 := fun n ↦
      ⟨(t₀ : ℝ) - δ / ((n : ℝ) + 2), by
        have hpos : 0 < δ / ((n : ℝ) + 2) := div_pos hδ_pos (by positivity)
        have hle : δ / ((n : ℝ) + 2) ≤ δ :=
          div_le_self hδ_pos.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)
        exact ⟨by linarith, by linarith [t₀.2.2]⟩⟩
    have hs_mem : ∀ n, s n ∈ e ⁻¹' G := by
      intro n
      refine hr_sub ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hpos : 0 < δ / ((n : ℝ) + 2) := div_pos hδ_pos (by positivity)
      have hle : δ / ((n : ℝ) + 2) ≤ δ :=
        div_le_self hδ_pos.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 2)
      have heq : (s n : ℝ) - (t₀ : ℝ) = -(δ / ((n : ℝ) + 2)) := by simp [s]
      rw [heq, abs_neg, abs_of_pos hpos]
      exact hle.trans_lt hδ_lt_r
    have hs_ne : ∀ n, s n ≠ t₀ := by
      intro n hsn
      have hval : (s n : ℝ) = (t₀ : ℝ) := congrArg Subtype.val hsn
      have hpos : 0 < δ / ((n : ℝ) + 2) := div_pos hδ_pos (by positivity)
      dsimp [s] at hval
      linarith
    have hs_inj : Function.Injective s := by
      intro i j hij
      have hval : (t₀ : ℝ) - δ / ((i : ℝ) + 2) = (t₀ : ℝ) - δ / ((j : ℝ) + 2) :=
        congrArg Subtype.val hij
      have hdiv : δ / ((i : ℝ) + 2) = δ / ((j : ℝ) + 2) := by linarith
      have hi_pos : (0 : ℝ) < (i : ℝ) + 2 := by positivity
      have hj_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
      have hmul : δ * ((j : ℝ) + 2) = δ * ((i : ℝ) + 2) :=
        (div_eq_div_iff hi_pos.ne' hj_pos.ne').mp hdiv
      have hreal : (i : ℝ) = (j : ℝ) := by
        have h1 := mul_left_cancel₀ hδ_pos.ne' hmul
        linarith
      exact Nat.cast_injective hreal
    have hs_tendsto : Tendsto s atTop (𝓝 t₀) := by
      rw [Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff]
      have hzero : Tendsto (fun n : ℕ ↦ δ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [Function.comp_def, s] using tendsto_const_nhds.sub hzero
    refine ⟨μ_inf, fun n ↦ e (s n), hμ_inf, fun n ↦ ⟨hs_mem n, ?_⟩, e.injective.comp hs_inj, ?_⟩
    · intro heq
      apply hs_ne n
      exact e.injective (heq.trans (e.apply_symm_apply μ_inf).symm)
    · have het : Tendsto (fun n ↦ e (s n)) atTop (𝓝 μ_inf) := by
        have h1 := (e.continuous.tendsto t₀).comp hs_tendsto
        simpa [Function.comp_def, t₀] using h1
      simpa [Function.comp_def] using (continuous_subtype_val.tendsto μ_inf).comp het

/-- Any sequence `F : ℕ → α` with finite fibers admits a strictly increasing subsequence `σ` on
which `F ∘ σ` is injective. -/
private lemma exists_injective_subseq_of_finite_fibers {α : Type*} {F : ℕ → α}
    (hfib : ∀ x : α, {n : ℕ | F n = x}.Finite) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Function.Injective (F ∘ σ) := by
  classical
  have hstep : ∀ l : List ℕ, ∃ n : ℕ, (∀ m ∈ l, m < n) ∧ ∀ m ∈ l, F n ≠ F m := by
    intro l
    let bad : Set ℕ :=
      (⋃ m ∈ {m : ℕ | m ∈ l}, Set.Iic m) ∪ ⋃ m ∈ {m : ℕ | m ∈ l}, {n : ℕ | F n = F m}
    have hbad : bad.Finite :=
      (l.finite_toSet.biUnion fun m _ ↦ Set.finite_Iic m).union
        (l.finite_toSet.biUnion fun m _ ↦ hfib (F m))
    obtain ⟨n, hn⟩ := hbad.exists_notMem
    refine ⟨n, fun m hm ↦ ?_, fun m hm hEq ↦ ?_⟩
    · by_contra hle
      exact hn (Or.inl (Set.mem_iUnion₂.mpr ⟨m, hm, not_lt.mp hle⟩))
    · exact hn (Or.inr (Set.mem_iUnion₂.mpr ⟨m, hm, hEq⟩))
  let next : List ℕ → ℕ := fun l ↦ Classical.choose (hstep l)
  let seq : ℕ → List ℕ := Nat.rec [] fun _ acc ↦ acc ++ [next acc]
  let σ : ℕ → ℕ := fun j ↦ next (seq j)
  have hmem_seq : ∀ j m, m ∈ seq j ↔ ∃ i < j, m = σ i := by
    intro j
    induction j with
    | zero => simp [seq]
    | succ j ih =>
      intro m
      change m ∈ seq j ++ [σ j] ↔ ∃ i < j + 1, m = σ i
      rw [List.mem_append, List.mem_singleton, ih]
      constructor
      · rintro (⟨i, hi, rfl⟩ | rfl)
        · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
        · exact ⟨j, Nat.lt_succ_self j, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact Or.inl ⟨i, hi, rfl⟩
        · exact Or.inr rfl
  have hσ_mono : StrictMono σ := fun i j hij ↦
    (Classical.choose_spec (hstep (seq j))).1 (σ i) ((hmem_seq j (σ i)).mpr ⟨i, hij, rfl⟩)
  have hσ_inj : Function.Injective (F ∘ σ) := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Classical.choose_spec (hstep (seq j))).2 (σ i)
        ((hmem_seq j (σ i)).mpr ⟨i, hlt, rfl⟩) hij.symm
    · exact (Classical.choose_spec (hstep (seq i))).2 (σ j)
        ((hmem_seq i (σ j)).mpr ⟨j, hgt, rfl⟩) hij
  exact ⟨σ, hσ_mono, hσ_inj⟩

/-- Uniform-boundedness and dual-norm pairing contradiction: if `w j → w₀` in `WeakSpace ℝ E`
and `ν j → ν₀` in norm in `StrongDual ℝ E` with `|ν₀ ((toWeakSpace ℝ E).symm w₀)| > 1`, then
`|ν j ((toWeakSpace ℝ E).symm (w j))| ≤ 1` cannot hold for all `j` (note that `StrongDual ℝ E`
is complete for any real normed space `E`, so weak convergence implies norm boundedness without
assuming completeness of `E`). -/
private lemma weak_and_dual_norm_contradiction
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℕ → WeakSpace ℝ E} {w₀ : WeakSpace ℝ E} (hw : Tendsto w atTop (𝓝 w₀))
    {ν : ℕ → StrongDual ℝ E} {ν₀ : StrongDual ℝ E} (hν : Tendsto ν atTop (𝓝 ν₀))
    (hgt : 1 < |ν₀ ((toWeakSpace ℝ E).symm w₀)|)
    (hle : ∀ j, |ν j ((toWeakSpace ℝ E).symm (w j))| ≤ 1) : False := by
  let y₀ : E := (toWeakSpace ℝ E).symm w₀
  let ε : ℝ := (|ν₀ y₀| - 1) / 2
  have hε_pos : 0 < ε := by dsimp [ε, y₀]; linarith
  have heval_tendsto : Tendsto (fun j ↦ |ν j y₀|) atTop (𝓝 |ν₀ y₀|) := by
    have hlin : Continuous (fun φ : StrongDual ℝ E ↦ |φ y₀|) :=
      continuous_abs.comp (ContinuousLinearMap.apply ℝ ℝ y₀).continuous
    simpa [Function.comp_def] using (hlin.tendsto ν₀).comp hν
  have hev_margin : ∀ᶠ j in atTop, 1 + ε < |ν j y₀| := by
    have hlt : 1 + ε < |ν₀ y₀| := by dsimp [ε, y₀]; linarith
    exact (tendsto_order.mp heval_tendsto).1 (1 + ε) hlt
  let z : ℕ → E := fun j ↦ (toWeakSpace ℝ E).symm (w j) - y₀
  have hz_weak : Tendsto (fun j ↦ toWeakSpace ℝ E (z j)) atTop (𝓝 (toWeakSpace ℝ E 0)) := by
    have hsub : Tendsto (fun j ↦ w j - w₀) atTop (𝓝 (w₀ - w₀)) :=
      hw.sub tendsto_const_nhds
    rw [sub_self] at hsub
    refine hsub.congr fun j ↦ ?_
    simp [z, y₀]
  have hz_bdd : Bornology.IsBounded (Set.range z) := hz_weak.isBounded_range_of_toWeakSpace
  obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall (0 : E) |>.mp hz_bdd
  let M' : ℝ := max M 0
  have hz_norm : ∀ j, ‖z j‖ ≤ M' := by
    intro j
    have hj : z j ∈ Metric.closedBall (0 : E) M := hM ⟨j, rfl⟩
    have hj_le : ‖z j‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hj
    exact hj_le.trans (le_max_left M 0)
  have hν₀_z : Tendsto (fun j ↦ |ν₀ (z j)|) atTop (𝓝 0) := by
    have hev : Continuous (fun u : WeakSpace ℝ E ↦ |ν₀ ((toWeakSpace ℝ E).symm u)|) :=
      continuous_abs.comp (WeakBilin.eval_continuous (topDualPairing ℝ E).flip ν₀)
    have h0_ev : |ν₀ ((toWeakSpace ℝ E).symm (toWeakSpace ℝ E 0))| = 0 := by simp
    have h1 := (hev.tendsto (toWeakSpace ℝ E 0)).comp hz_weak
    rw [h0_ev] at h1
    simpa [Function.comp_def] using h1
  have hν_diff_norm : Tendsto (fun j ↦ ‖ν j - ν₀‖ * M') atTop (𝓝 0) := by
    have hn : Tendsto (fun j ↦ ‖ν j - ν₀‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hν
    simpa using hn.mul_const M'
  have hdiff_zero : Tendsto
      (fun j ↦ |ν j ((toWeakSpace ℝ E).symm (w j)) - ν j y₀|) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun j ↦ |ν₀ (z j)| + ‖ν j - ν₀‖ * M') atTop (𝓝 0) := by
      simpa using hν₀_z.add hν_diff_norm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ abs_nonneg _) fun j ↦ ?_
    dsimp only
    have hlin : ν j ((toWeakSpace ℝ E).symm (w j)) - ν j y₀ =
        ν₀ (z j) + (ν j - ν₀) (z j) := by
      have h1 : ν j ((toWeakSpace ℝ E).symm (w j)) - ν j y₀ = ν j (z j) := by
        simp [z, map_sub]
      have h2 : (ν j - ν₀) (z j) = ν j (z j) - ν₀ (z j) := rfl
      linarith
    rw [hlin]
    calc |ν₀ (z j) + (ν j - ν₀) (z j)|
        ≤ |ν₀ (z j)| + |(ν j - ν₀) (z j)| := abs_add_le _ _
      _ ≤ |ν₀ (z j)| + ‖ν j - ν₀‖ * ‖z j‖ := by
          gcongr
          exact (ν j - ν₀).le_opNorm (z j)
      _ ≤ |ν₀ (z j)| + ‖ν j - ν₀‖ * M' := by
          gcongr
          exact hz_norm j
  have hev_close : ∀ᶠ j in atTop, |ν j ((toWeakSpace ℝ E).symm (w j)) - ν j y₀| < ε :=
    (tendsto_order.mp hdiff_zero).2 ε hε_pos
  obtain ⟨j, hj_margin, hj_close⟩ := (hev_margin.and hev_close).exists
  have hj_le := hle j
  have htri : |ν j y₀| ≤
      |ν j ((toWeakSpace ℝ E).symm (w j))| +
        |ν j ((toWeakSpace ℝ E).symm (w j)) - ν j y₀| := by
    have habs := abs_sub_abs_le_abs_sub (ν j y₀) (ν j ((toWeakSpace ℝ E).symm (w j)))
    rw [abs_sub_comm] at habs
    linarith [le_abs_self (|ν j y₀| - |ν j ((toWeakSpace ℝ E).symm (w j))|)]
  linarith

end Helpers

/-! ### 2. Proof of Theorem A and Corollary B -/

section MainResults

/-- Contradiction core when `h : C_p(K) → E_w` satisfies `h 0 = 0` and has inverse continuous at
`0`. -/
private lemma not_exists_origin_preserving_bijection
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : ¬ FiniteDimensional ℝ E)
    (h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E) (hcont : Continuous h)
    (hbij : Function.Bijective h) (h0 : h 0 = 0)
    (hinv : ContinuousAt (Equiv.ofBijective h hbij).symm 0) : False := by
  classical
  obtain ⟨k, m, hk, hm, -, hG_open, hG_ne⟩ := exists_min_k_open_diff hE hcont hbij.2 h0
  obtain ⟨μ_inf, μ₀, hμ_inf_G, hμ₀_G, hμ₀_inj, hμ₀_tendsto⟩ :=
    exists_convergent_inj_seq_in_arc_open hE hG_open hG_ne
  have hμ₀_proj : ∀ n, ∃ F : FiniteSubsets K k, (F, μ₀ n) ∈ supportRel hE h k m :=
    fun n ↦ mem_supportProj_iff.mp (interior_subset (hμ₀_G n).1.1)
  choose F₀ hF₀_rel using hμ₀_proj
  have hF₀_ncard : ∀ n, (F₀ n : Set K).ncard = k := by
    intro n
    have hle := (F₀ n).ncard_le
    by_contra hne
    have hlt : (F₀ n : Set K).ncard < k := lt_of_le_of_ne hle hne
    have hle_prev : (F₀ n : Set K).ncard ≤ k - 1 := by omega
    let F' : FiniteSubsets K (k - 1) := ⟨F₀ n, (F₀ n).finite, (F₀ n).nonempty, hle_prev⟩
    have hrel_prev : (F', μ₀ n) ∈ supportRel hE h (k - 1) m := by
      rw [mem_supportRel_iff]
      simpa [F', FiniteSubsets.coe_mk] using mem_supportRel_iff.mp (hF₀_rel n)
    exact (hμ₀_G n).1.2 (mem_supportProj_iff.mpr ⟨F', hrel_prev⟩)
  have hF₀_fib : ∀ S : Set K, {n : ℕ | (F₀ n : Set K) = S}.Finite := by
    intro S
    by_cases hex : ∃ n₀, (F₀ n₀ : Set K) = S
    · obtain ⟨n₀, rfl⟩ := hex
      have hfib_μ : {μ : arcSet hE | (F₀ n₀, μ) ∈ supportRel hE h k m}.Finite :=
        finite_fiber_supportRel hE hbij h0 hinv hm (F₀ n₀)
      refine (hfib_μ.preimage hμ₀_inj.injOn).subset fun n hn ↦ ?_
      have hFeq : F₀ n = F₀ n₀ := FiniteSubsets.coe_injective hn
      simpa [hFeq] using hF₀_rel n
    · have hemp : {n : ℕ | (F₀ n : Set K) = S} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun n hn ↦ hex ⟨n, hn⟩
      rw [hemp]
      exact Set.finite_empty
  obtain ⟨σ₁, hσ₁_mono, hF₁_inj⟩ := exists_injective_subseq_of_finite_fibers hF₀_fib
  let μ₁ : ℕ → arcSet hE := μ₀ ∘ σ₁
  let F₁ : ℕ → FiniteSubsets K k := F₀ ∘ σ₁
  obtain ⟨σ₂, A, P, hσ₂_mono, hA_fin, hA_card, hP_fin_ne, _, hP_disj, hFP_eq⟩ :=
    lem_delta_system k (fun n ↦ (F₁ n).finite) (fun n ↦ hF₀_ncard (σ₁ n)) hF₁_inj
  let μ₂ : ℕ → arcSet hE := μ₁ ∘ σ₂
  let F₂ : ℕ → FiniteSubsets K k := F₁ ∘ σ₂
  have hμ₂_tendsto : Tendsto (fun n ↦ (μ₂ n : StrongDual ℝ E)) atTop
      (𝓝 (μ_inf : StrongDual ℝ E)) :=
    hμ₀_tendsto.comp (hσ₁_mono.comp hσ₂_mono).tendsto_atTop
  have hP_card_le : ∀ j, (P j).ncard ≤ k := by
    intro j
    have hsub : P j ⊆ (F₂ j : Set K) := by
      change P j ⊆ (F₁ (σ₂ j) : Set K)
      rw [(hFP_eq j).1]
      exact Set.subset_union_right
    exact (Set.ncard_le_ncard hsub (F₂ j).finite).trans (F₂ j).ncard_le
  have hnot_slab : ¬ (h '' pointwiseCyl A m ⊆ dualSlab μ_inf.1) := by
    intro hsub
    by_cases hA_ne : A.Nonempty
    · have hA_le : A.ncard ≤ k - 1 := by omega
      let FA : FiniteSubsets K (k - 1) := ⟨A, hA_fin, hA_ne, hA_le⟩
      have hrel_A : (FA, μ_inf) ∈ supportRel hE h (k - 1) m := mem_supportRel_iff.mpr hsub
      exact hμ_inf_G.2 (mem_supportProj_iff.mpr ⟨FA, hrel_A⟩)
    · rw [Set.not_nonempty_iff_eq_empty] at hA_ne
      subst hA_ne
      have hμ_ne : μ_inf.1 ≠ 0 := fun hzero ↦ zero_notMem_arcSet hE (hzero ▸ μ_inf.2)
      have hex_y : ∃ y₀ : E, μ_inf.1 y₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hμ_ne (ContinuousLinearMap.ext hall)
      obtain ⟨y₀, hy₀⟩ := hex_y
      let y : E := (2 / μ_inf.1 y₀) • y₀
      obtain ⟨f, hf⟩ := hbij.2 (toWeakSpace ℝ E y)
      have hy_img : toWeakSpace ℝ E y ∈ h '' pointwiseCyl (∅ : Set K) m :=
        ⟨f, by simp, hf⟩
      have hle : |μ_inf.1 y| ≤ 1 := toWeakSpace_mem_dualSlab_iff.mp (hsub hy_img)
      have h2 : μ_inf.1 y = 2 := by
        simp [y, map_smul, smul_eq_mul, div_mul_cancel₀ 2 hy₀]
      rw [h2] at hle
      norm_num at hle
  rw [Set.not_subset] at hnot_slab
  obtain ⟨_, ⟨f₀, hf₀_cyl, rfl⟩, hf₀_not_slab⟩ := hnot_slab
  rw [mem_dualSlab_iff, not_le] at hf₀_not_slab
  obtain ⟨τ, u, hτ_mono, hu_Icc, hu_one, hu_tendsto⟩ :=
    lem_cutoff k hP_disj (fun j ↦ (hP_fin_ne j).2) (fun j ↦ (hP_fin_ne j).1) hP_card_le
  let g : ℕ → PointwiseContinuousMap K ℝ := fun j ↦
    PointwiseContinuousMap.ofContinuousMap ((1 - u j) * f₀.toContinuousMap)
  have hg_tendsto : Tendsto g atTop (𝓝 f₀) := by
    rw [PointwiseContinuousMap.tendsto_iff_forall_eval]
    intro x
    have h1 : Tendsto (fun j ↦ (1 - u j x) * f₀ x) atTop (𝓝 ((1 - 0) * f₀ x)) :=
      (tendsto_const_nhds.sub (hu_tendsto x)).mul tendsto_const_nhds
    simpa [g] using h1
  have hg_cyl : ∀ j, g j ∈ pointwiseCyl (F₂ (τ j) : Set K) m := by
    intro j
    rw [mem_pointwiseCyl_iff]
    intro x hx
    have hx_union : x ∈ A ∪ P (τ j) := by
      have heq := (hFP_eq (τ j)).1
      exact heq ▸ hx
    have hg_eval : g j x = (1 - u j x) * f₀ x := rfl
    rw [hg_eval]
    rcases hx_union with hxA | hxP
    · have hu0 : 0 ≤ u j x := (hu_Icc j x).1
      have hu1 : u j x ≤ 1 := (hu_Icc j x).2
      have h1u : |1 - u j x| ≤ 1 := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      calc |(1 - u j x) * f₀ x|
          = |1 - u j x| * |f₀ x| := abs_mul _ _
        _ ≤ 1 * |f₀ x| := mul_le_mul_of_nonneg_right h1u (abs_nonneg _)
        _ = |f₀ x| := one_mul _
        _ < 1 / (m : ℝ) := mem_pointwiseCyl_iff.mp hf₀_cyl x hxA
    · rw [hu_one j x hxP, sub_self, zero_mul, abs_zero]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      exact one_div_pos.mpr hm_pos
  have hg_upper : ∀ j, |(μ₂ (τ j)).1 ((toWeakSpace ℝ E).symm (h (g j)))| ≤ 1 := by
    intro j
    have hrel := mem_supportRel_iff.mp (hF₀_rel (σ₁ (σ₂ (τ j))))
    exact mem_dualSlab_iff.mp (hrel ⟨g j, hg_cyl j, rfl⟩)
  exact weak_and_dual_norm_contradiction
    ((hcont.tendsto f₀).comp hg_tendsto)
    (hμ₂_tendsto.comp hτ_mono.tendsto_atTop)
    hf₀_not_slab
    hg_upper

/-- **Pointwise function spaces over compacta are not weak Banach spaces**: for any compact
Hausdorff space `K` and any infinite-dimensional real normed space `E` (in particular, any
infinite-dimensional real Banach space `E`, since `StrongDual ℝ E` is always complete), there is
no continuous bijection `h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E` whose inverse is
continuous at `h 0`. -/
theorem theoremA (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : ¬ FiniteDimensional ℝ E) :
    ¬ ∃ (h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E) (hbij : Function.Bijective h),
      Continuous h ∧ ContinuousAt (Equiv.ofBijective h hbij).symm (h 0) := by
  rintro ⟨h₀, hbij₀, hcont₀, hinv₀⟩
  let h : PointwiseContinuousMap K ℝ → WeakSpace ℝ E := fun f ↦ h₀ f - h₀ 0
  have hcont : Continuous h := hcont₀.sub continuous_const
  have hbij : Function.Bijective h := (Equiv.subRight (h₀ 0)).bijective.comp hbij₀
  have h0 : h 0 = 0 := sub_self (h₀ 0)
  have hinv_eq : (Equiv.ofBijective h hbij).symm =
      fun w ↦ (Equiv.ofBijective h₀ hbij₀).symm (w + h₀ 0) := by
    ext1 w
    apply (Equiv.ofBijective h hbij).injective
    rw [(Equiv.ofBijective h hbij).apply_symm_apply, Equiv.ofBijective_apply]
    dsimp [h]
    rw [← Equiv.ofBijective_apply h₀ hbij₀,
      (Equiv.ofBijective h₀ hbij₀).apply_symm_apply, add_sub_cancel_right]
  have hinv : ContinuousAt (Equiv.ofBijective h hbij).symm 0 := by
    rw [hinv_eq]
    have hadd : ContinuousAt (fun w : WeakSpace ℝ E ↦ w + h₀ 0) 0 :=
      (continuous_id.add continuous_const).continuousAt
    have h0_add : (0 : WeakSpace ℝ E) + h₀ 0 = h₀ 0 := zero_add _
    exact ContinuousAt.comp (h0_add.symm ▸ hinv₀) hadd
  exact not_exists_origin_preserving_bijection hE h hcont hbij h0 hinv

/-- Immediate homeomorphism consequence of `theoremA`: `PointwiseContinuousMap K ℝ` and
`WeakSpace ℝ E` are not homeomorphic for any compact Hausdorff space `K` and any
infinite-dimensional real normed space `E`. -/
theorem not_nonempty_homeomorph_weakSpace
    (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : ¬ FiniteDimensional ℝ E) :
    ¬ Nonempty (PointwiseContinuousMap K ℝ ≃ₜ WeakSpace ℝ E) := by
  rintro ⟨e⟩
  refine theoremA K E hE ⟨e, e.bijective, e.continuous, ?_⟩
  have hsymm : (Equiv.ofBijective (⇑e) e.bijective).symm = ⇑e.symm := by
    ext1 w
    apply (Equiv.ofBijective (⇑e) e.bijective).injective
    rw [(Equiv.ofBijective (⇑e) e.bijective).apply_symm_apply, Equiv.ofBijective_apply,
      e.apply_symm_apply]
  rw [hsymm]
  exact e.continuous_symm.continuousAt

/-- For every infinite compact Hausdorff space `L`, the supremum-normed Banach space `C(L, ℝ)` is
infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_continuousMap_of_infinite
    (L : Type*) [TopologicalSpace L] [CompactSpace L] [T2Space L] [Infinite L] :
    ¬ FiniteDimensional ℝ C(L, ℝ) := by
  classical
  intro hfin
  have : FiniteDimensional ℝ C(L, ℝ) := hfin
  let n : ℕ := Module.finrank ℝ C(L, ℝ) + 1
  let pts : Fin n → L := fun i ↦ Infinite.natEmbedding L i.1
  have hpts_inj : Function.Injective pts :=
    (Infinite.natEmbedding L).injective.comp Fin.val_injective
  have hsep : ∀ i : Fin n, ∃ f : C(L, ℝ),
      f (pts i) = 1 ∧ ∀ j : Fin n, j ≠ i → f (pts j) = 0 := by
    intro i
    let C₀ : Set L := pts '' {j : Fin n | j ≠ i}
    have hC₀_closed : IsClosed C₀ := ((Set.toFinite _).image pts).isClosed
    have hdisj : Disjoint C₀ {pts i} := by
      rw [Set.disjoint_singleton_right]
      rintro ⟨j, hj_ne, hj_eq⟩
      exact hj_ne (hpts_inj hj_eq)
    obtain ⟨f, hf0, hf1, -⟩ :=
      exists_continuous_zero_one_of_isClosed hC₀_closed isClosed_singleton hdisj
    refine ⟨f, hf1 rfl, fun j hj ↦ hf0 ⟨j, hj, rfl⟩⟩
  choose f hf_one hf_zero using hsep
  have hf_li : LinearIndependent ℝ f := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
    have hev : (∑ j : Fin n, c j • f j) (pts i) = 0 := by
      rw [hc]
      rfl
    rw [ContinuousMap.coe_sum, Finset.sum_apply] at hev
    have hsingle : ∑ j : Fin n, (c j • f j) (pts i) = c i := by
      rw [Finset.sum_eq_single i]
      · simp [hf_one i]
      · intro j _ hji
        simp [hf_zero j i hji.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    linarith
  have hcard_le : Fintype.card (Fin n) ≤ Module.finrank ℝ C(L, ℝ) :=
    hf_li.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard_le
  omega

/-- **Two-space Krupski–Marciszewski corollary**: if `K` is a compact Hausdorff space and `L` is
an infinite compact Hausdorff space (in particular when both `K` and `L` are infinite compact
Hausdorff spaces), then `PointwiseContinuousMap K ℝ` (`C_p(K)`) and `WeakSpace ℝ C(L, ℝ)`
(`C_w(L)`) are not homeomorphic. -/
theorem corollaryB (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (L : Type*) [TopologicalSpace L] [CompactSpace L] [T2Space L] [Infinite L] :
    ¬ Nonempty (PointwiseContinuousMap K ℝ ≃ₜ WeakSpace ℝ C(L, ℝ)) := by
  exact not_nonempty_homeomorph_weakSpace K C(L, ℝ)
    (not_finiteDimensional_continuousMap_of_infinite L)

/-- **One-space Krupski corollary**: for every infinite compact Hausdorff space `K`,
`PointwiseContinuousMap K ℝ` (`C_p(K)`) and `WeakSpace ℝ C(K, ℝ)` (`C_w(K)`) are not
homeomorphic. -/
theorem corollaryB_self (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [Infinite K] :
    ¬ Nonempty (PointwiseContinuousMap K ℝ ≃ₜ WeakSpace ℝ C(K, ℝ)) := by
  exact corollaryB K K

end MainResults

/-! ### 3. Concrete Intended-Domain and Sharpness Witnesses -/

section Witnesses

/-- Concrete unconditional specialization to `K = [0, 1]` and `E = ℓ²(ℕ; ℝ)` (answering the
unit-interval weak-Banach question for `ℓ²(ℕ; ℝ)`): there is no continuous bijection from
`C_p([0, 1])` onto `WeakSpace ℝ (ℓ²(ℕ; ℝ))` whose inverse is continuous at the image of `0`. -/
theorem not_exists_continuous_bijection_unitInterval_lp_two :
    ¬ ∃ (h : PointwiseContinuousMap (Set.Icc (0 : ℝ) 1) ℝ →
          WeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
        (hbij : Function.Bijective h),
        Continuous h ∧ ContinuousAt (Equiv.ofBijective h hbij).symm (h 0) := by
  exact theoremA (Set.Icc (0 : ℝ) 1) (lp (fun _ : ℕ ↦ ℝ) 2)
    NormedSpace.not_finiteDimensional_lp_two_nat

/-- Concrete unconditional specialization of `corollaryB_self` to the unit interval `[0, 1]`:
`C_p([0, 1])` and `C_w([0, 1])` are not homeomorphic. -/
theorem not_nonempty_homeomorph_unitInterval :
    ¬ Nonempty
      (PointwiseContinuousMap (Set.Icc (0 : ℝ) 1) ℝ ≃ₜ WeakSpace ℝ C(Set.Icc (0 : ℝ) 1, ℝ)) := by
  have : Infinite (Set.Icc (0 : ℝ) 1) := (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).to_subtype
  exact corollaryB_self (Set.Icc (0 : ℝ) 1)

/-- Sharpness witness in finite cardinality: for every `n : ℕ`, `Fin n` is a finite compact
Hausdorff space and `C_p(Fin n)` is homeomorphic to `C_w(Fin n) = WeakSpace ℝ C(Fin n, ℝ)`,
confirming that `[Infinite L]` in `corollaryB` and `¬ FiniteDimensional ℝ E` in `theoremA`
cannot be omitted. -/
theorem nonempty_homeomorph_fin (n : ℕ) :
    Nonempty (PointwiseContinuousMap (Fin n) ℝ ≃ₜ WeakSpace ℝ C(Fin n, ℝ)) := by
  let eCp : PointwiseContinuousMap (Fin n) ℝ ≃ₜ (Fin n → ℝ) :=
    { toFun := fun f ↦ ⇑f
      invFun := fun g ↦ ⟨⟨g, continuous_of_discreteTopology⟩⟩
      left_inv := fun f ↦ by ext x; rfl
      right_inv := fun g ↦ by ext x; rfl
      continuous_toFun := PointwiseContinuousMap.continuous_coeFn
      continuous_invFun :=
        PointwiseContinuousMap.continuous_iff_forall_eval.mpr fun x ↦ continuous_apply x }
  let eCL : C(Fin n, ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun f ↦ ⇑f
      invFun := fun g ↦ ⟨g, continuous_of_discreteTopology⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ by ext x; rfl
      right_inv := fun g ↦ by ext x; rfl }
  have : FiniteDimensional ℝ C(Fin n, ℝ) := FiniteDimensional.of_injective eCL.toLinearMap
    eCL.injective
  let eNorm : C(Fin n, ℝ) ≃ₜ (Fin n → ℝ) := eCL.toContinuousLinearEquiv.toHomeomorph
  exact ⟨eCp.trans (eNorm.symm.trans (NormedSpace.toWeakSpaceHomeomorph C(Fin n, ℝ)))⟩

end Witnesses

end Papers.arxiv_2608_17549
