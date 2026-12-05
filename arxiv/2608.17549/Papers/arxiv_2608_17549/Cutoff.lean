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

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UniformSpace.Real

import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.UrysohnsLemma

/-!
# Pointwise-Null Cutoffs on Compact Hausdorff Spaces

This module formalizes Lemma `lem:cutoff` from `main.tex`
(`arXiv:2608.17549`), proving that any sequence of pairwise disjoint nonempty finite subsets of
uniformly bounded cardinality in a compact Hausdorff space admits a subsequence and continuous
`[0, 1]`-valued cutoffs equal to `1` on the retained sets and converging pointwise to `0`, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_17549.lem_cutoff`: Pointwise-null cutoff lemma on compact Hausdorff spaces.

## Source correspondence

* `main.tex` (`\label{lem:cutoff}`, lines 355–407):
  `lem_cutoff` (singleton base case via `ω`-accumulation points and Urysohn's lemma, and
  inductive step via pointwise maxima).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17549

open scoped Function Topology

/-- Singleton (`q = 1`) case of the pointwise-null cutoff lemma on a compact Hausdorff space. -/
private lemma lem_cutoff_singleton {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {x : ℕ → K} (hx : Function.Injective x) :
    ∃ (σ : ℕ → ℕ) (v : ℕ → C(K, ℝ)),
      StrictMono σ ∧ (∀ j z, v j z ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ j, v j (x (σ j)) = 1) ∧
        ∀ z : K, Filter.Tendsto (fun j ↦ v j z) Filter.atTop (𝓝 0) := by
  obtain ⟨x₀, hx₀⟩ := exists_clusterPt_of_compactSpace (Filter.map x Filter.atTop)
  have hfreq : ∀ {W : Set K}, IsOpen W → x₀ ∈ W → ∀ N : ℕ, ∃ n ≥ N, x n ∈ W := by
    intro W hW hx0W N
    have h1 : ∃ᶠ y in Filter.map x Filter.atTop, y ∈ W :=
      clusterPt_iff_frequently.mp hx₀ W (hW.mem_nhds hx0W)
    rw [Filter.frequently_map, Filter.frequently_atTop] at h1
    exact h1 N
  have hpick : ∀ (k : ℕ) {W : Set K}, IsOpen W → x₀ ∈ W →
      ∃ n ≥ k, x n ∈ W ∧ x n ≠ x₀ := by
    intro k W hW hx0W
    obtain ⟨m₁, hm₁, hxm₁⟩ := hfreq hW hx0W k
    by_cases hne : x m₁ = x₀
    · obtain ⟨m₂, hm₂, hxm₂⟩ := hfreq hW hx0W (m₁ + 1)
      refine ⟨m₂, by omega, hxm₂, ?_⟩
      intro heq
      have h12 : m₁ = m₂ := hx (hne.trans heq.symm)
      omega
    · exact ⟨m₁, hm₁, hxm₁, hne⟩
  have hstep : ∀ (k : ℕ) (W : {W : Set K // IsOpen W ∧ x₀ ∈ W}),
      ∃ d : ℕ × Set K × {W' : Set K // IsOpen W' ∧ x₀ ∈ W'},
        k ≤ d.1 ∧ IsOpen d.2.1 ∧ x d.1 ∈ d.2.1 ∧ d.2.1 ⊆ W.1 ∧
          d.2.2.1 ⊆ W.1 ∧ Disjoint d.2.1 d.2.2.1 := by
    rintro k ⟨W, hW, hx0W⟩
    obtain ⟨n, hkn, hxnW, hxn_ne⟩ := hpick k hW hx0W
    have hWo : IsOpen (W \ {x₀}) := hW.sdiff isClosed_singleton
    obtain ⟨V, hVo, hxnV, hVcl⟩ := normal_exists_closure_subset
      isClosed_singleton hWo (Set.singleton_subset_iff.mpr ⟨hxnW, hxn_ne⟩)
    have hW'o : IsOpen (W \ closure V) := hW.sdiff isClosed_closure
    have hx0W' : x₀ ∈ W \ closure V := ⟨hx0W, fun h ↦ (hVcl h).2 rfl⟩
    refine ⟨(n, V, ⟨W \ closure V, hW'o, hx0W'⟩), hkn, hVo,
      Set.singleton_subset_iff.mp hxnV, ?_, Set.sdiff_subset, ?_⟩
    · exact subset_closure.trans (hVcl.trans Set.sdiff_subset)
    · rw [Set.disjoint_left]
      intro z hzV hzW'
      exact hzW'.2 (subset_closure hzV)
  let step : ℕ × {W : Set K // IsOpen W ∧ x₀ ∈ W} →
      ℕ × Set K × {W' : Set K // IsOpen W' ∧ x₀ ∈ W'} :=
    fun s ↦ Classical.choose (hstep s.1 s.2)
  have step_spec : ∀ s,
      s.1 ≤ (step s).1 ∧ IsOpen (step s).2.1 ∧ x (step s).1 ∈ (step s).2.1 ∧
        (step s).2.1 ⊆ s.2.1 ∧ (step s).2.2.1 ⊆ s.2.1 ∧
        Disjoint (step s).2.1 (step s).2.2.1 :=
    fun s ↦ Classical.choose_spec (hstep s.1 s.2)
  let seq : ℕ → ℕ × {W : Set K // IsOpen W ∧ x₀ ∈ W} :=
    Nat.rec (0, ⟨Set.univ, isOpen_univ, Set.mem_univ x₀⟩)
      fun _ s ↦ ((step s).1 + 1, (step s).2.2)
  let n : ℕ → ℕ := fun j ↦ (step (seq j)).1
  let V : ℕ → Set K := fun j ↦ (step (seq j)).2.1
  let W : ℕ → Set K := fun j ↦ (seq j).2.1
  have hn_mono : StrictMono n := by
    refine strictMono_nat_of_lt_succ fun j ↦ ?_
    have h1 := (step_spec (seq (j + 1))).1
    change (step (seq j)).1 + 1 ≤ n (j + 1) at h1
    exact Nat.lt_of_succ_le h1
  have hVo : ∀ j, IsOpen (V j) := fun j ↦ (step_spec (seq j)).2.1
  have hxnV : ∀ j, x (n j) ∈ V j := fun j ↦ (step_spec (seq j)).2.2.1
  have hVW : ∀ j, V j ⊆ W j := fun j ↦ (step_spec (seq j)).2.2.2.1
  have hW_succ : ∀ j, W (j + 1) ⊆ W j := fun j ↦ (step_spec (seq j)).2.2.2.2.1
  have hVW_disj : ∀ j, Disjoint (V j) (W (j + 1)) := fun j ↦ (step_spec (seq j)).2.2.2.2.2
  have hW_anti : Antitone W := antitone_nat_of_succ_le hW_succ
  have hV_disj : Pairwise (Disjoint on V) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    exact (hVW_disj i).mono_right ((hVW j).trans (hW_anti hlt))
  have hUry : ∀ j, ∃ v : C(K, ℝ),
      (∀ z, z ∉ V j → v z = 0) ∧ v (x (n j)) = 1 ∧ ∀ z, v z ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    obtain ⟨O, hOo, hxnO, hOV⟩ := normal_exists_closure_subset
      isClosed_singleton (hVo j) (Set.singleton_subset_iff.mpr (hxnV j))
    obtain ⟨v, hv0, hv1, hvIcc⟩ := exists_continuous_zero_one_of_isClosed
      hOo.isClosed_compl isClosed_singleton
      (Set.disjoint_compl_left_iff_subset.mpr hxnO)
    refine ⟨v, fun z hzV ↦ hv0 ?_, hv1 rfl, hvIcc⟩
    exact fun hzO ↦ hzV (hOV (subset_closure hzO))
  choose v hv0 hv1 hvIcc using hUry
  refine ⟨n, v, hn_mono, hvIcc, hv1, fun z ↦ ?_⟩
  have hev : ∀ᶠ j in Filter.atTop, v j z = 0 := by
    by_cases hex : ∃ j₀, z ∈ V j₀
    · obtain ⟨j₀, hj₀⟩ := hex
      refine Filter.eventually_atTop.mpr ⟨j₀ + 1, fun j hj ↦ hv0 j z fun hzVj ↦ ?_⟩
      exact Set.disjoint_left.mp (hV_disj (by omega : j₀ ≠ j)) hj₀ hzVj
    · exact Filter.Eventually.of_forall fun j ↦ hv0 j z fun hzVj ↦ hex ⟨j, hzVj⟩
  exact tendsto_const_nhds.congr' (hev.mono fun j hj ↦ hj.symm)

/-- **Pointwise-null cutoff lemma**: given a sequence `(A n)` of pairwise disjoint nonempty finite
subsets of a compact Hausdorff space `K` of cardinality at most `q`, there exist a strictly
increasing subsequence `σ` and continuous functions `u j ∈ C(K, [0, 1])` such that `u j = 1` on
`A (σ j)` and `u j z → 0` as `j → ∞` for every `z : K`. -/
theorem lem_cutoff {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (q : ℕ) {A : ℕ → Set K} (hdisj : Pairwise (Disjoint on A))
    (hne : ∀ n, (A n).Nonempty) (hfin : ∀ n, (A n).Finite) (hcard : ∀ n, (A n).ncard ≤ q) :
    ∃ (σ : ℕ → ℕ) (u : ℕ → C(K, ℝ)),
      StrictMono σ ∧ (∀ j z, u j z ∈ Set.Icc (0 : ℝ) 1) ∧
        (∀ j, ∀ z ∈ A (σ j), u j z = 1) ∧
        ∀ z : K, Filter.Tendsto (fun j ↦ u j z) Filter.atTop (𝓝 0) := by
  induction q generalizing A with
  | zero =>
    exfalso
    have hpos : 0 < (A 0).ncard := (hne 0).ncard_pos (hfin 0)
    have hle := hcard 0
    omega
  | succ q ih =>
    choose x hx using hne
    have hx_inj : Function.Injective x := by
      intro m n hmn
      by_contra hne_mn
      exact Set.disjoint_left.mp (hdisj hne_mn) (hx m) (hmn ▸ hx n)
    obtain ⟨σ₁, v, hσ₁, hv_Icc, hv_one, hv_tendsto⟩ := lem_cutoff_singleton hx_inj
    let B : ℕ → Set K := fun j ↦ A (σ₁ j) \ {x (σ₁ j)}
    have hB_disj : Pairwise (Disjoint on B) := by
      intro i j hij
      exact (hdisj (hσ₁.injective.ne hij)).mono Set.sdiff_subset Set.sdiff_subset
    have hB_fin : ∀ j, (B j).Finite := fun j ↦ (hfin (σ₁ j)).sdiff
    have hB_card : ∀ j, (B j).ncard ≤ q := by
      intro j
      have hadd := Set.ncard_sdiff_singleton_add_one (hx (σ₁ j)) (hfin (σ₁ j))
      have hle := hcard (σ₁ j)
      change (B j).ncard + 1 = (A (σ₁ j)).ncard at hadd
      omega
    by_cases hInf : {j : ℕ | B j = ∅}.Infinite
    · let τ : ℕ → ℕ := Nat.nth (fun j ↦ B j = ∅)
      have hτ : StrictMono τ := Nat.nth_strictMono hInf
      have hB_empty : ∀ j, B (τ j) = ∅ := Nat.nth_mem_of_infinite hInf
      refine ⟨σ₁ ∘ τ, fun j ↦ v (τ j), hσ₁.comp hτ, fun j z ↦ hv_Icc (τ j) z, ?_, ?_⟩
      · intro j z hz
        have hzx : z = x (σ₁ (τ j)) := by
          by_contra hne_zx
          have hzB : z ∈ B (τ j) := ⟨hz, hne_zx⟩
          rw [hB_empty j] at hzB
          exact hzB
        exact hzx ▸ hv_one (τ j)
      · intro z
        have hτ_top : Filter.Tendsto τ Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun j hj ↦ hj.trans (hτ.id_le j)⟩
        exact (hv_tendsto z).comp hτ_top
    · have hFin : {j : ℕ | B j = ∅}.Finite := Set.not_infinite.mp hInf
      obtain ⟨M, hM⟩ := hFin.bddAbove
      let J₀ : ℕ := M + 1
      have hB_ne : ∀ m, (B (J₀ + m)).Nonempty := by
        intro m
        rw [Set.nonempty_iff_ne_empty]
        intro hemp
        have hle : J₀ + m ≤ M := hM hemp
        omega
      obtain ⟨τ, w, hτ, hw_Icc, hw_one, hw_tendsto⟩ :=
        ih (A := fun m ↦ B (J₀ + m)) (fun i j hij ↦ hB_disj (by omega)) hB_ne
          (fun m ↦ hB_fin (J₀ + m)) (fun m ↦ hB_card (J₀ + m))
      refine ⟨fun j ↦ σ₁ (J₀ + τ j), fun j ↦ v (J₀ + τ j) ⊔ w j, ?_, ?_, ?_, ?_⟩
      · intro a b hab
        exact hσ₁ (Nat.add_lt_add_left (hτ hab) J₀)
      · intro j z
        rw [ContinuousMap.sup_apply]
        exact ⟨le_sup_of_le_left (hv_Icc (J₀ + τ j) z).1,
          sup_le (hv_Icc (J₀ + τ j) z).2 (hw_Icc j z).2⟩
      · intro j z hz
        rw [ContinuousMap.sup_apply]
        by_cases hzx : z = x (σ₁ (J₀ + τ j))
        · have hv1 : v (J₀ + τ j) z = 1 := hzx ▸ hv_one (J₀ + τ j)
          rw [hv1]
          exact sup_eq_left.mpr (hw_Icc j z).2
        · have hw1 : w j z = 1 := hw_one j z ⟨hz, hzx⟩
          rw [hw1]
          exact sup_eq_right.mpr (hv_Icc (J₀ + τ j) z).2
      · intro z
        have h_top : Filter.Tendsto (fun j ↦ J₀ + τ j) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_atTop.mpr fun N ↦
            ⟨N, fun j hj ↦ hj.trans ((hτ.id_le j).trans (Nat.le_add_left (τ j) J₀))⟩
        have hv_sub : Filter.Tendsto (fun j ↦ v (J₀ + τ j) z) Filter.atTop (𝓝 0) :=
          (hv_tendsto z).comp h_top
        have hsum : Filter.Tendsto (fun j ↦ v (J₀ + τ j) z + w j z) Filter.atTop (𝓝 0) :=
          (add_zero (0 : ℝ)).symm ▸ hv_sub.add (hw_tendsto z)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum ?_ ?_
        · intro j
          dsimp only
          rw [ContinuousMap.sup_apply]
          exact le_sup_of_le_left (hv_Icc (J₀ + τ j) z).1
        · intro j
          dsimp only
          rw [ContinuousMap.sup_apply]
          exact sup_le (le_add_of_nonneg_right (hw_Icc j z).1)
            (le_add_of_nonneg_left (hv_Icc (J₀ + τ j) z).1)

end Papers.arxiv_2608_17549
