module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Nir Petruschka,
   "Towards Lower Bounds for Geometric Spanners in High Dimension", arXiv:2608.08706,
   https://arxiv.org/abs/2608.08706. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08706.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2608_08706.TreeShortcutting

/-!
# Hop Reduction for Geometric Spanners (`arXiv:2608.08706`, §1.1 & §4)

This module formalizes Theorems 4.1 and 1.3 of Krauthgamer–Petruschka (`arXiv:2608.08706`):

* **Theorem 4.1** (`hop_reduction_aspect_ratio`):
  Reducing general `t`-spanners on subsets to `(⌊4 t⌋₊ + 2)`-hop `(4 t + 2)`-spanners with
  `O(μ n (1 + log Φ))` edges via multi-scale `2^i`-nets.
* **Theorem 1.3** (`hop_reduction`, `hop_reduction_ten`):
  Removing the aspect-ratio dependence via hierarchical nets, Claim 4.2
  (`sum_active_card_le_ten_mul`), and Alon–Schieber centroid tree shortcutting
  (`exists_tree_shortcutting`) to obtain a `(⌊6 t⌋₊ + 4)`-hop `(6 t + 4)`-spanner (hence
  `⌊10 t⌋₊`-hop `10 t`-spanner) with `O(n (μ + log n))` edges.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2608_08706

/-! ### 1. Theorem 4.1: Hop Reduction with Aspect-Ratio Dependence -/

section AspectRatioHopReduction

/-- **Theorem 4.1** (`main.tex:477-493`):
If every subset `Y ⊆ X` of an `n`-point metric space `(X, d)` (`n ≥ 2`) with aspect ratio `Φ`
admits a `t`-spanner with at most `μ |Y|` edges (`t, μ ≥ 1`), then `X` admits a
`(⌊4 t⌋₊ + 2)`-hop `(4 t + 2)`-spanner with at most `8 μ n (1 + log Φ)` edges. -/
theorem hop_reduction_aspect_ratio {X : Type*} [MetricSpace X] [Fintype X]
    (hX : 2 ≤ Fintype.card X) {t μ : ℝ} (ht : 1 ≤ t) (hμ : 1 ≤ μ)
    (hsub : ∀ Y : Finset X, ∃ G : SimpleGraph Y,
      IsGeometricSpanner G t ∧ (G.edgeSet.ncard : ℝ) ≤ μ * (Y.card : ℝ)) :
    ∃ G : SimpleGraph X,
      IsHopGeometricSpanner G (⌊4 * t⌋₊ + 2) (4 * t + 2) ∧
      (G.edgeSet.ncard : ℝ) ≤
        8 * μ * (Fintype.card X : ℝ) * (1 + Real.log (aspectRatio hX)) := by
  classical
  let d₀ : ℝ := minPosDist hX
  have hd₀ : 0 < d₀ := minPosDist_pos hX
  let Φ : ℝ := aspectRatio hX
  have hΦ1 : 1 ≤ Φ := one_le_aspectRatio hX
  let K : ℕ := ⌈Real.logb 2 Φ⌉₊
  have hlogΦ_nonneg : 0 ≤ Real.logb 2 Φ := Real.logb_nonneg (by norm_num) hΦ1
  have hΦ_le_pow : Φ ≤ (2 : ℝ) ^ K := by
    have h1 : Real.logb 2 Φ ≤ (K : ℝ) := Nat.le_ceil _
    have h2 : (2 : ℝ) ^ (Real.logb 2 Φ) ≤ (2 : ℝ) ^ (K : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast] at h2
    exact h2
  let netExists : ∀ i : ℕ, ∃ N : Finset X,
      IsMetricNetIn ((Finset.univ : Finset X) : Set X) (N : Set X) ((2 : ℝ) ^ i * d₀) :=
    fun i ↦ exists_isMetricNetIn_finset (Finset.univ : Finset X) (r := (2 : ℝ) ^ i * d₀)
      (by positivity)
  let N : ℕ → Finset X := fun i ↦ if i = 0 then Finset.univ else (netExists i).choose
  have hN_cover : ∀ i ≥ 1, ∀ x : X, ∃ y ∈ N i, dist x y ≤ (2 : ℝ) ^ i * d₀ := by
    intro i hi x
    have hi0 : i ≠ 0 := by omega
    have hspec := isMetricNetIn_iff.mp (netExists i).choose_spec
    simpa [N, hi0] using hspec.2.1 x (Finset.mem_coe.mpr (Finset.mem_univ x))
  have hN_sep : ∀ i ≥ 1, ∀ u ∈ N i, ∀ v ∈ N i, u ≠ v → (2 : ℝ) ^ i * d₀ < dist u v := by
    intro i hi u hu v hv huv
    have hi0 : i ≠ 0 := by omega
    have hspec := isMetricNetIn_iff.mp (netExists i).choose_spec
    simp only [N, hi0, ↓reduceIte] at hu hv
    exact hspec.2.2 hu hv huv
  let π : ℕ → X → X := fun i x ↦
    if h : 1 ≤ i then (hN_cover i h x).choose else x
  have hπ_mem : ∀ i x, π i x ∈ N i := by
    intro i x
    by_cases h : 1 ≤ i
    · simpa [π, h] using (hN_cover i h x).choose_spec.1
    · have hi0 : i = 0 := by omega
      simp [π, N, hi0]
  have hπ_dist : ∀ i ≥ 1, ∀ x : X, dist x (π i x) ≤ (2 : ℝ) ^ i * d₀ := by
    intro i hi x
    simpa [π, hi] using (hN_cover i hi x).choose_spec.2
  let sp : ∀ i : ℕ, SimpleGraph (N i) := fun i ↦ (hsub (N i)).choose
  have hsp_span : ∀ i : ℕ, IsGeometricSpanner (sp i) t := fun i ↦ (hsub (N i)).choose_spec.1
  have hsp_edges : ∀ i : ℕ, ((sp i).edgeSet.ncard : ℝ) ≤ μ * ((N i).card : ℝ) :=
    fun i ↦ (hsub (N i)).choose_spec.2
  let layer : ℕ → SimpleGraph X := fun i ↦
    liftGraph (N i) (sp i) ⊔ funGraph Finset.univ (π i)
  let G : SimpleGraph X := (Finset.range (K + 1)).sup layer
  refine ⟨G, ?_, ?_⟩
  · rw [isHopGeometricSpanner_iff_walk]
    intro x y
    by_cases hxy : x = y
    · subst hxy
      exact ⟨SimpleGraph.Walk.nil, by simp, by simp⟩
    · let D : ℝ := dist x y
      have hD_ge : d₀ ≤ D := minPosDist_le_dist hX hxy
      have hD_le : D ≤ Φ * d₀ := dist_le_aspectRatio_mul_minPosDist hX x y
      have hratio_ge1 : 1 ≤ D / d₀ := (one_le_div hd₀).mpr hD_ge
      let i : ℕ := ⌊Real.logb 2 (D / d₀)⌋₊
      have hlog_nonneg : 0 ≤ Real.logb 2 (D / d₀) := Real.logb_nonneg (by norm_num) hratio_ge1
      have hi_le_K : i ≤ K := by
        have h1 : Real.logb 2 (D / d₀) ≤ Real.logb 2 Φ :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) ((div_le_iff₀ hd₀).mpr hD_le)
        exact Nat.floor_le_of_le (h1.trans (Nat.le_ceil _))
      have hi_mem : i ∈ Finset.range (K + 1) := Finset.mem_range.mpr (by omega)
      have hpow_le_D : (2 : ℝ) ^ i * d₀ ≤ D := by
        have h1 : (i : ℝ) ≤ Real.logb 2 (D / d₀) := Nat.floor_le hlog_nonneg
        have h2 : (2 : ℝ) ^ (i : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (D / d₀)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at h2
        exact (le_div_iff₀ hd₀).mp h2
      have hD_lt_pow : D < (2 : ℝ) ^ (i + 1) * d₀ := by
        have h1 : Real.logb 2 (D / d₀) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (2 : ℝ) ^ (Real.logb 2 (D / d₀)) < (2 : ℝ) ^ ((i : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
        rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
          show ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h2
        exact (div_lt_iff₀ hd₀).mp h2
      have hlayer_le : layer i ≤ G := Finset.le_sup (f := layer) hi_mem
      have hlift_le : liftGraph (N i) (sp i) ≤ G := le_sup_left.trans hlayer_le
      have hfun_le : funGraph Finset.univ (π i) ≤ G := le_sup_right.trans hlayer_le
      by_cases hi0 : i = 0
      · have hN0 : N i = Finset.univ := by simp [N, hi0]
        have hx0 : x ∈ N i := by rw [hN0]; exact Finset.mem_univ x
        have hy0 : y ∈ N i := by rw [hN0]; exact Finset.mem_univ y
        obtain ⟨p, hpw⟩ := isGeometricSpanner_iff_walk.mp (hsp_span i) ⟨x, hx0⟩ ⟨y, hy0⟩
        have hplen : (p.length : ℝ) < 2 * t := by
          have hlb : (p.length : ℝ) * d₀ ≤ walkWeight dist p :=
            length_mul_le_walkWeight (fun a b hab ↦
              minPosDist_le_dist hX (fun h ↦ (sp i).ne_of_adj hab (Subtype.ext h))) p
          have hD_lt2 : D < 2 * d₀ := by simpa [hi0] using hD_lt_pow
          have hpw' : walkWeight dist p < 2 * t * d₀ := by
            calc
              walkWeight dist p ≤ t * D := hpw
              _ < t * (2 * d₀) := mul_lt_mul_of_pos_left hD_lt2 (by linarith)
              _ = 2 * t * d₀ := by ring
          nlinarith
        have hplen_nat : p.length ≤ ⌊4 * t⌋₊ + 2 :=
          (nat_le_floor_of_lt (by linarith : (p.length : ℝ) < 4 * t)).trans (Nat.le_add_right _ 2)
        obtain ⟨q, hqlen, hqw⟩ := liftGraph_walk_of_le hlift_le hx0 hy0 p
        refine ⟨q, hqlen ▸ hplen_nat, ?_⟩
        rw [hqw]
        change walkWeight dist p ≤ t * dist x y at hpw
        have hD_nonneg : 0 ≤ dist x y := dist_nonneg
        nlinarith only [hpw, ht, hD_nonneg]
      · have hi1 : 1 ≤ i := by omega
        let x' : X := π i x
        let y' : X := π i y
        have hx'N : x' ∈ N i := hπ_mem i x
        have hy'N : y' ∈ N i := hπ_mem i y
        have hdx : dist x x' ≤ (2 : ℝ) ^ i * d₀ := hπ_dist i hi1 x
        have hdy : dist y y' ≤ (2 : ℝ) ^ i * d₀ := hπ_dist i hi1 y
        have hdxy' : dist x' y' < 4 * ((2 : ℝ) ^ i * d₀) := by
          have h1 : dist x' y' ≤ dist x' x + dist x y + dist y y' := by
            linarith [dist_triangle x' x y, dist_triangle x' y y']
          rw [dist_comm x' x] at h1
          have hpow2 : (2 : ℝ) ^ (i + 1) * d₀ = 2 * ((2 : ℝ) ^ i * d₀) := by
            rw [pow_succ]; ring
          linarith
        obtain ⟨p₂, hp₂w⟩ := isGeometricSpanner_iff_walk.mp (hsp_span i) ⟨x', hx'N⟩ ⟨y', hy'N⟩
        have hrad_pos : 0 < (2 : ℝ) ^ i * d₀ := by positivity
        have hp₂_lt : walkWeight dist p₂ < 4 * t * ((2 : ℝ) ^ i * d₀) := by
          calc
            walkWeight dist p₂ ≤ t * dist x' y' := hp₂w
            _ < t * (4 * ((2 : ℝ) ^ i * d₀)) := mul_lt_mul_of_pos_left hdxy' (by linarith)
            _ = 4 * t * ((2 : ℝ) ^ i * d₀) := by ring
        have hp₂_len : p₂.length ≤ ⌊4 * t⌋₊ := by
          have hlb : (p₂.length : ℝ) * ((2 : ℝ) ^ i * d₀) ≤ walkWeight dist p₂ :=
            length_mul_le_walkWeight (fun a b hab ↦
              (hN_sep i hi1 a.val a.property b.val b.property
                (fun h ↦ (sp i).ne_of_adj hab (Subtype.ext h))).le) p₂
          have hlt : (p₂.length : ℝ) < 4 * t := by nlinarith
          exact nat_le_floor_of_lt hlt
        obtain ⟨p₁, hp₁_len, hp₁_w⟩ := walk_of_adj_or_eq (G := G) (x := x) (y := x') (by
          by_cases h : x = x'
          · exact Or.inl h
          · exact Or.inr (hfun_le ⟨h, Or.inl ⟨Finset.mem_univ x, rfl⟩⟩))
        obtain ⟨p₃, hp₃_len, hp₃_w⟩ := walk_of_adj_or_eq (G := G) (x := y') (y := y) (by
          by_cases h : y' = y
          · exact Or.inl h
          · exact Or.inr (hfun_le ⟨h, Or.inr ⟨Finset.mem_univ y, rfl⟩⟩))
        obtain ⟨q₂, hq₂_len, hq₂_w⟩ := liftGraph_walk_of_le hlift_le hx'N hy'N p₂
        refine ⟨(p₁.append q₂).append p₃, ?_, ?_⟩
        · simp only [SimpleGraph.Walk.length_append, hq₂_len]
          omega
        · simp only [walkWeight_append, hp₁_w, hp₃_w, hq₂_w]
          rw [dist_comm y' y]
          nlinarith
  · have hsum_nat : G.edgeSet.ncard ≤ ∑ i ∈ Finset.range (K + 1), (layer i).edgeSet.ncard :=
      finset_sup_edgeSet_ncard_le _ _
    have hlayer_bound : ∀ i ∈ Finset.range (K + 1),
        ((layer i).edgeSet.ncard : ℝ) ≤ (μ + 1) * (Fintype.card X : ℝ) := by
      intro i _
      have h1 : (layer i).edgeSet.ncard ≤
          (liftGraph (N i) (sp i)).edgeSet.ncard + (funGraph Finset.univ (π i)).edgeSet.ncard :=
        sup_edgeSet_ncard_le _ _
      have h2 : (liftGraph (N i) (sp i)).edgeSet.ncard ≤ (sp i).edgeSet.ncard :=
        liftGraph_edgeSet_ncard_le _ _
      have h3 : (funGraph Finset.univ (π i)).edgeSet.ncard ≤ Fintype.card X := by
        simpa using funGraph_edgeSet_ncard_le (Finset.univ : Finset X) (π i)
      have h4 : ((N i).card : ℝ) ≤ (Fintype.card X : ℝ) := by
        exact_mod_cast Finset.card_le_univ (N i)
      have h1r : ((layer i).edgeSet.ncard : ℝ) ≤
          ((sp i).edgeSet.ncard : ℝ) + (Fintype.card X : ℝ) := by
        have hnat : (layer i).edgeSet.ncard ≤ (sp i).edgeSet.ncard + Fintype.card X := by omega
        exact_mod_cast hnat
      have h5 := hsp_edges i
      nlinarith
    have hK_lt : (K : ℝ) < Real.logb 2 Φ + 1 := Nat.ceil_lt_add_one hlogΦ_nonneg
    have hlog_le : Real.logb 2 Φ ≤ 2 * Real.log Φ := logb_two_le_two_mul_log hΦ1
    have hlog_nonneg : 0 ≤ Real.log Φ := Real.log_nonneg hΦ1
    have hsum_r : (G.edgeSet.ncard : ℝ) ≤
        ((K : ℝ) + 1) * ((μ + 1) * (Fintype.card X : ℝ)) := by
      calc
        (G.edgeSet.ncard : ℝ) ≤ ∑ i ∈ Finset.range (K + 1), ((layer i).edgeSet.ncard : ℝ) := by
          exact_mod_cast hsum_nat
        _ ≤ ∑ _i ∈ Finset.range (K + 1), ((μ + 1) * (Fintype.card X : ℝ)) :=
          Finset.sum_le_sum hlayer_bound
        _ = ((K : ℝ) + 1) * ((μ + 1) * (Fintype.card X : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
    have hK1_le : (K : ℝ) + 1 ≤ 4 * (1 + Real.log Φ) := by linarith
    have hμ1_le : μ + 1 ≤ 2 * μ := by linarith
    have hn_nonneg : (0 : ℝ) ≤ (Fintype.card X : ℝ) := Nat.cast_nonneg _
    calc
      (G.edgeSet.ncard : ℝ) ≤ ((K : ℝ) + 1) * ((μ + 1) * (Fintype.card X : ℝ)) := hsum_r
      _ ≤ (4 * (1 + Real.log Φ)) * ((2 * μ) * (Fintype.card X : ℝ)) := by gcongr
      _ = 8 * μ * (Fintype.card X : ℝ) * (1 + Real.log Φ) := by ring

end AspectRatioHopReduction

/-! ### 2. Theorem 1.3: Aspect-Ratio-Free Hop Reduction -/

section MainHopReduction

private lemma sum_two_pow_Ioc_le (i j : ℕ) (hij : i ≤ j) :
    ∑ k ∈ Finset.Ioc i j, (2 : ℝ) ^ k = (2 : ℝ) ^ (j + 1) - (2 : ℝ) ^ (i + 1) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIoc : Finset.Ioc i (m + 1) = insert (m + 1) (Finset.Ioc i m) := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnot : m + 1 ∉ Finset.Ioc i m := by simp
    rw [hIoc, Finset.sum_insert hnot, ih, pow_succ]
    ring

/-- Prune a monotone finite rooted tree `(V, parV, lvlV, rootV)` to a subset `K` containing `rootV`,
apply Alon–Schieber shortcutting, and project the resulting `≤ |K| ⌊log₂ |K|⌋` shortcut edges to
`X` along `lbl`. -/
private theorem exists_pruned_shortcut_graph {V X : Type*} [MetricSpace X]
    (parV : V → V) (lvlV : V → ℕ) (rootV : V) (H : ℕ)
    (hparV_root : parV rootV = rootV)
    (hparV_inc : ∀ v : V, v ≠ rootV → lvlV v < lvlV (parV v))
    (hlvl_le : ∀ v : V, lvlV v ≤ H)
    (hroot_lvl : lvlV rootV = H)
    (K : Finset V) (hroot_K : rootV ∈ K)
    (lbl : V → X) (d₀ : ℝ)
    (hanc_dist : ∀ u v : V, IsAnc parV u v →
      dist (lbl v) (lbl u) ≤ ∑ k ∈ Finset.Ioc (lvlV v) (lvlV u), (2 : ℝ) ^ k * d₀) :
    ∃ Gsc : SimpleGraph X,
      Gsc.edgeSet.ncard ≤ K.card * Nat.log 2 K.card ∧
      ∀ u ∈ K, ∀ v ∈ K, IsAnc parV u v →
        ∃ p : Gsc.Walk (lbl v) (lbl u),
          p.length ≤ 2 ∧
          walkWeight dist p ≤ ∑ k ∈ Finset.Ioc (lvlV v) (lvlV u), (2 : ℝ) ^ k * d₀ := by
  classical
  have hex_ancK : ∀ v : V, ∃ k : ℕ, parV^[k] v ∈ K := fun v ↦ by
    have hrec : ∀ d : ℕ, ∀ w : V, H - lvlV w = d → ∃ k, parV^[k] w ∈ K := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro w hd
        by_cases hwr : w = rootV
        · rw [hwr]; exact ⟨0, hroot_K⟩
        · have hinc := hparV_inc w hwr
          have hleH := hlvl_le (parV w)
          have hd' : H - lvlV (parV w) < d := by omega
          obtain ⟨k, hk⟩ := ih _ hd' (parV w) rfl
          exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
    exact hrec _ v rfl
  let firstInK : V → V := fun v ↦ parV^[Nat.find (hex_ancK v)] v
  have hfirst_mem : ∀ v : V, firstInK v ∈ K := fun v ↦ Nat.find_spec (hex_ancK v)
  have hfirst_anc : ∀ v : V, IsAnc parV (firstInK v) v := fun v ↦
    isAnc_iff.mpr ⟨Nat.find (hex_ancK v), rfl⟩
  have hfirst_min : ∀ v w : V, w ∈ K → IsAnc parV w v → IsAnc parV w (firstInK v) := by
    intro v w hwK hanc
    rcases isAnc_iff.mp hanc with ⟨k, hk⟩
    have hle : Nat.find (hex_ancK v) ≤ k := Nat.find_min' (hex_ancK v) (hk.symm ▸ hwK)
    refine isAnc_iff.mpr ⟨k - Nat.find (hex_ancK v), ?_⟩
    dsimp only [firstInK]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hk]
  let parK : V → V := fun v ↦ if v = rootV then rootV else firstInK (parV v)
  have hparK_root : parK rootV = rootV := by simp [parK]
  have hparK_inc : ∀ v : V, v ≠ rootV → lvlV v < lvlV (parK v) := by
    intro v hv
    simp only [parK, hv, ↓reduceIte]
    exact (hparV_inc v hv).trans_le (level_le_of_isAnc hparV_root hparV_inc (hfirst_anc _))
  have hparK_sub : IsSubtree parK lvlV K rootV := by
    refine isSubtree_iff.mpr ⟨hroot_K, fun v _ hv ↦ ?_⟩
    refine ⟨?_, hparK_inc v hv⟩
    simp only [parK, hv, ↓reduceIte]
    exact hfirst_mem _
  have hancK_iff : ∀ a ∈ K, ∀ b ∈ K, IsAnc parK a b ↔ IsAnc parV a b := by
    intro a ha b hb
    constructor
    · intro hab
      rcases isAnc_iff.mp hab with ⟨k, hk⟩
      clear hab
      induction k generalizing b with
      | zero => exact hk ▸ isAnc_refl parV b
      | succ k ih =>
        rw [Function.iterate_succ_apply] at hk
        by_cases hbr : b = rootV
        · rw [hbr, hparK_root] at hk
          rw [hbr]
          exact ih rootV hroot_K hk
        · have hpbK : parK b ∈ K := ((isSubtree_iff.mp hparK_sub).2 b hb hbr).1
          have hanc_step : IsAnc parV (parK b) b := by
            simp only [parK, hbr, ↓reduceIte]
            exact isAnc_trans (hfirst_anc (parV b)) (isAnc_par_self parV b)
          exact isAnc_trans (ih (parK b) hpbK hk) hanc_step
    · intro hab
      have hrec : ∀ d : ℕ, ∀ w ∈ K, IsAnc parV a w → lvlV a - lvlV w = d → IsAnc parK a w := by
        intro d
        induction d using Nat.strong_induction_on with
        | _ d ih =>
          intro w hw haw hd
          by_cases haw_eq : a = w
          · rw [haw_eq]; exact isAnc_refl parK w
          · have hwr : w ≠ rootV := by
              intro hEq
              rw [hEq] at haw haw_eq
              have hlt := level_lt_of_isAnc_ne hparV_root hparV_inc haw haw_eq
              have hle := hlvl_le a
              omega
            have hapw : IsAnc parV a (parV w) := isAnc_par_of_isAnc_ne haw haw_eq
            have hapK : IsAnc parV a (parK w) := by
              simp only [parK, hwr, ↓reduceIte]
              exact hfirst_min (parV w) a ha hapw
            have hlt_lvl := hparK_inc w hwr
            have hle_a : lvlV (parK w) ≤ lvlV a := level_le_of_isAnc hparV_root hparV_inc hapK
            have hd' : lvlV a - lvlV (parK w) < d := by omega
            exact isAnc_trans
              (ih _ hd' (parK w) ((isSubtree_iff.mp hparK_sub).2 w hw hwr).1 hapK rfl)
              (isAnc_par_self parK w)
      exact hrec _ b hb hab rfl
  obtain ⟨Esc, hEsc_card, _, hEsc_hop⟩ :=
    exists_tree_shortcutting parK lvlV rootV hparK_root hparK_inc K.card K rootV le_rfl hparK_sub
  let Gsc : SimpleGraph X := projGraph Esc lbl
  refine ⟨Gsc, (projGraph_edgeSet_ncard_le Esc lbl).trans hEsc_card, ?_⟩
  intro u hu v hv huv
  have huvK : IsAnc parK u v := (hancK_iff u hu v hv).mpr huv
  rcases hEsc_hop u hu v hv huvK with rfl | hmem | ⟨m, hmK, humK, hmvK, h1, h2⟩
  · exact ⟨SimpleGraph.Walk.nil, by simp, by simp⟩
  · obtain ⟨p, hlen, hw⟩ := walk_of_adj_or_eq (G := Gsc) (x := lbl v) (y := lbl u) (by
      by_cases hEq : lbl v = lbl u
      · exact Or.inl hEq
      · exact Or.inr ⟨hEq, v, u, by rwa [Sym2.eq_swap], rfl, rfl⟩)
    exact ⟨p, hlen.trans (by omega), hw.trans_le (hanc_dist u v huv)⟩
  · have hum : IsAnc parV u m := (hancK_iff u hu m hmK).mp humK
    have hmv : IsAnc parV m v := (hancK_iff m hmK v hv).mp hmvK
    obtain ⟨p₁, hlen₁, hw₁⟩ := walk_of_adj_or_eq (G := Gsc) (x := lbl v) (y := lbl m) (by
      by_cases hEq : lbl v = lbl m
      · exact Or.inl hEq
      · exact Or.inr ⟨hEq, v, m, by rwa [Sym2.eq_swap], rfl, rfl⟩)
    obtain ⟨p₂, hlen₂, hw₂⟩ := walk_of_adj_or_eq (G := Gsc) (x := lbl m) (y := lbl u) (by
      by_cases hEq : lbl m = lbl u
      · exact Or.inl hEq
      · exact Or.inr ⟨hEq, m, u, by rwa [Sym2.eq_swap], rfl, rfl⟩)
    refine ⟨p₁.append p₂, by simp only [SimpleGraph.Walk.length_append]; omega, ?_⟩
    rw [walkWeight_append, hw₁, hw₂]
    have hle1 : lvlV v ≤ lvlV m := level_le_of_isAnc hparV_root hparV_inc hmv
    have hle2 : lvlV m ≤ lvlV u := level_le_of_isAnc hparV_root hparV_inc hum
    have hIoc_union : Finset.Ioc (lvlV v) (lvlV m) ∪ Finset.Ioc (lvlV m) (lvlV u) =
        Finset.Ioc (lvlV v) (lvlV u) := by
      ext k; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
    have hIoc_disj :
        Disjoint (Finset.Ioc (lvlV v) (lvlV m)) (Finset.Ioc (lvlV m) (lvlV u)) := by
      refine Finset.disjoint_left.mpr fun k hk1 hk2 ↦ ?_
      simp only [Finset.mem_Ioc] at hk1 hk2; omega
    calc
      dist (lbl v) (lbl m) + dist (lbl m) (lbl u)
          ≤ (∑ k ∈ Finset.Ioc (lvlV v) (lvlV m), (2 : ℝ) ^ k * d₀) +
            (∑ k ∈ Finset.Ioc (lvlV m) (lvlV u), (2 : ℝ) ^ k * d₀) :=
        add_le_add (hanc_dist m v hmv) (hanc_dist u m hum)
      _ = ∑ k ∈ Finset.Ioc (lvlV v) (lvlV u), (2 : ℝ) ^ k * d₀ := by
        rw [← Finset.sum_union hIoc_disj, hIoc_union]

/-- Counting bound for branching vertices in a finite rooted tree: if every vertex outside `L0`
has at least one child (under `parV`), then the number of vertices with at least two children
satisfies `Branch.card + 1 ≤ L0.card`. -/
private lemma card_branch_add_one_le {V : Type*} [Fintype V] [DecidableEq V]
    (parV : V → V) (rootV : V) (L0 : Finset V)
    (hdeg_pos : ∀ v : V, v ∉ L0 →
      1 ≤ (Finset.univ.filter fun u : V ↦ u ≠ rootV ∧ parV u = v).card) :
    (Finset.univ.filter fun v : V ↦
        2 ≤ (Finset.univ.filter fun u : V ↦ u ≠ rootV ∧ parV u = v).card).card + 1 ≤ L0.card := by
  let degDown : V → ℕ := fun v ↦ (Finset.univ.filter fun u : V ↦ u ≠ rootV ∧ parV u = v).card
  let Branch : Finset V := Finset.univ.filter fun v ↦ 2 ≤ degDown v
  have hsum_deg : ∑ v : V, degDown v = Fintype.card V - 1 := by
    have h1 : ∑ v : V, degDown v =
        ((Finset.univ : Finset V).filter fun u ↦ u ≠ rootV).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset V).filter fun u ↦ u ≠ rootV)
        (t := (Finset.univ : Finset V)) (f := parV) (fun _ _ ↦ Finset.mem_univ _)
      rw [hfib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [degDown]
      congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [h1]
    have hfilt : ((Finset.univ : Finset V).filter fun u ↦ u ≠ rootV) =
        Finset.univ.erase rootV := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hsum_int : ∑ v : V, ((degDown v : ℤ) - 1) = -1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.cast_sum, hsum_deg]
    have hVpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨rootV⟩
    omega
  have hbound_int : ∀ v : V,
      (if v ∈ Branch then (1 : ℤ) else 0) - (if v ∈ L0 then (1 : ℤ) else 0) ≤
        (degDown v : ℤ) - 1 := by
    intro v
    by_cases hB : v ∈ Branch <;> by_cases hL : v ∈ L0
    · have h2 : 2 ≤ degDown v := (Finset.mem_filter.mp hB).2
      simp only [hB, hL, ↓reduceIte]; omega
    · have h2 : 2 ≤ degDown v := (Finset.mem_filter.mp hB).2
      simp only [hB, hL, ↓reduceIte]; omega
    · simp only [hB, hL, ↓reduceIte]; omega
    · have h1 : 1 ≤ degDown v := hdeg_pos v hL
      simp only [hB, hL, ↓reduceIte]; omega
  have hsum_le := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hbound_int v
  rw [Finset.sum_sub_distrib, hsum_int] at hsum_le
  simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter] at hsum_le
  dsimp only [Branch, degDown] at hsum_le
  omega

/-- **Theorem 1.3** (`main.tex:286-292, 499-539`):
Let `(X, d)` be an `n`-point metric space (`n ≥ 2`) and `t, μ ≥ 1`. If every subset `Y ⊆ X`
admits a `t`-spanner with at most `μ |Y|` edges, then `X` admits a `(⌊6 t⌋₊ + 4)`-hop
`(6 t + 4)`-spanner with at most `120 n (μ + log n)` edges. -/
theorem hop_reduction {X : Type*} [MetricSpace X] [Fintype X]
    (hX : 2 ≤ Fintype.card X) {t μ : ℝ} (ht : 1 ≤ t) (hμ : 1 ≤ μ)
    (hsub : ∀ Y : Finset X, ∃ G : SimpleGraph Y,
      IsGeometricSpanner G t ∧ (G.edgeSet.ncard : ℝ) ≤ μ * (Y.card : ℝ)) :
    ∃ G : SimpleGraph X,
      IsHopGeometricSpanner G (⌊6 * t⌋₊ + 4) (6 * t + 4) ∧
      (G.edgeSet.ncard : ℝ) ≤
        120 * (Fintype.card X : ℝ) * (μ + Real.log (Fintype.card X : ℝ)) := by
  classical
  have : DecidableEq X := Classical.decEq X
  let n : ℕ := Fintype.card X
  let d₀ : ℝ := minPosDist hX
  have hd₀ : 0 < d₀ := minPosDist_pos hX
  let Φ : ℝ := aspectRatio hX
  have hΦ1 : 1 ≤ Φ := one_le_aspectRatio hX
  let H : ℕ := ⌈Real.logb 2 Φ⌉₊ + 1
  have hH_pos : 1 ≤ H := by omega
  have hΦ_lt_powH : Φ < (2 : ℝ) ^ H := by
    have h1 : Real.logb 2 Φ < (H : ℝ) := by
      have := Nat.le_ceil (Real.logb 2 Φ)
      have hHcast : (H : ℝ) = (⌈Real.logb 2 Φ⌉₊ : ℝ) + 1 := by exact_mod_cast (rfl : H = _ + 1)
      linarith
    have h2 : (2 : ℝ) ^ (Real.logb 2 Φ) < (2 : ℝ) ^ (H : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast] at h2
    exact h2
  let recNet : ℕ → Finset X := Nat.rec Finset.univ fun i Ni ↦
    if i < H then (exists_isMetricNetIn_finset Ni (r := (2 : ℝ) ^ (i + 1) * d₀)
      (by positivity)).choose
    else Ni
  have hN0 : recNet 0 = Finset.univ := rfl
  have hN_step : ∀ i < H,
      (recNet (i + 1) ⊆ recNet i) ∧
      (∀ x ∈ recNet i, ∃ y ∈ recNet (i + 1), dist x y ≤ (2 : ℝ) ^ (i + 1) * d₀) ∧
      (∀ u ∈ recNet (i + 1), ∀ v ∈ recNet (i + 1), u ≠ v → (2 : ℝ) ^ (i + 1) * d₀ < dist u v) := by
    intro i hi
    have hspec := isMetricNetIn_iff.mp
      (exists_isMetricNetIn_finset (recNet i) (r := (2 : ℝ) ^ (i + 1) * d₀)
        (by positivity)).choose_spec
    have hstep_eq : recNet (i + 1) =
        (exists_isMetricNetIn_finset (recNet i) (r := (2 : ℝ) ^ (i + 1) * d₀)
          (by positivity)).choose := by
      change (if i < H then _ else recNet i) = _
      simp only [hi, ↓reduceIte]
    rw [hstep_eq]
    refine ⟨fun x hx ↦ Finset.mem_coe.mp (hspec.1 (Finset.mem_coe.mpr hx)),
      fun x hx ↦ ?_, fun u hu v hv huv ↦ hspec.2.2 (Finset.mem_coe.mpr hu)
        (Finset.mem_coe.mpr hv) huv⟩
    obtain ⟨y, hy, hdy⟩ := hspec.2.1 x (Finset.mem_coe.mpr hx)
    exact ⟨y, Finset.mem_coe.mp hy, hdy⟩
  have hN_const : ∀ i ≥ H, recNet i = recNet H := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have hnot : ¬ m < H := by omega
      change (if m < H then _ else recNet m) = recNet H
      simp only [hnot, ↓reduceIte]
      exact ih
  have hN_mono : ∀ i : ℕ, recNet (i + 1) ⊆ recNet i := by
    intro i
    by_cases hi : i < H
    · exact (hN_step i hi).1
    · rw [hN_const (i + 1) (by omega), hN_const i (by omega)]
  have hN_nonempty : ∀ i : ℕ, (recNet i).Nonempty := by
    intro i
    induction i with
    | zero =>
      have : Nonempty X := Fintype.card_pos_iff.mp (by omega)
      exact Finset.univ_nonempty
    | succ i ih =>
      by_cases hi : i < H
      · obtain ⟨x, hx⟩ := ih
        obtain ⟨y, hy, -⟩ := (hN_step i hi).2.1 x hx
        exact ⟨y, hy⟩
      · rwa [hN_const (i + 1) (by omega), ← hN_const i (by omega)]
  have hNH_card : (recNet H).card = 1 := by
    have hH1 : H - 1 < H := by omega
    have hsepH := (hN_step (H - 1) hH1).2.2
    have hHeq : H - 1 + 1 = H := by omega
    rw [hHeq] at hsepH
    have hle1 : (recNet H).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
      by_contra huv
      have hgt := hsepH u hu v hv huv
      have hle : dist u v ≤ Φ * d₀ := dist_le_aspectRatio_mul_minPosDist hX u v
      have : Φ * d₀ < (2 : ℝ) ^ H * d₀ := mul_lt_mul_of_pos_right hΦ_lt_powH hd₀
      linarith only [hgt, hle, this]
    have hpos1 : 1 ≤ (recNet H).card := Finset.card_pos.mpr (hN_nonempty H)
    omega
  have hN_sep : ∀ i ≥ 1, ∀ u ∈ recNet i, ∀ v ∈ recNet i, u ≠ v →
      (2 : ℝ) ^ i * d₀ < dist u v := by
    intro i hi u hu v hv huv
    by_cases hiH : i ≤ H
    · have hi1 : i - 1 < H := by omega
      have hspec := (hN_step (i - 1) hi1).2.2
      have heq : i - 1 + 1 = i := by omega
      rw [heq] at hspec
      exact hspec u hu v hv huv
    · rw [hN_const i (by omega)] at hu hv
      exact (huv (Finset.card_le_one.mp hNH_card.le u hu v hv)).elim
  let A : ℕ → Finset X := fun i ↦ activeNetPoints recNet d₀ i
  have hclaim41 : ∑ i ∈ Finset.range H, (A i).card ≤ 10 * n :=
    sum_active_card_le_ten_mul recNet hd₀ n H hN_mono hN_sep (by simp [hN0, n])
  let V : Finset (Σ _ : ℕ, X) := (Finset.range (H + 1)).sigma recNet
  let r₀ : X := (hN_nonempty H).choose
  have hr₀_mem : r₀ ∈ recNet H := (hN_nonempty H).choose_spec
  let root : Σ _ : ℕ, X := ⟨H, r₀⟩
  have hroot_mem : root ∈ V :=
    Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only [root]; omega), hr₀_mem⟩
  let par : (Σ _ : ℕ, X) → (Σ _ : ℕ, X) := fun v ↦
    @dite _ (v.1 < H ∧ v.2 ∈ recNet v.1) (Classical.propDecidable _)
      (fun h ↦
        @ite _ (v.2 ∈ recNet (v.1 + 1)) (Classical.propDecidable _)
          ⟨v.1 + 1, v.2⟩ ⟨v.1 + 1, ((hN_step v.1 h.1).2.1 v.2 h.2).choose⟩)
      (fun _ ↦ root)
  have hpar_root : par root = root := by
    have hnot : ¬ (root.1 < H ∧ root.2 ∈ recNet root.1) := by simp [root]
    dsimp only [par]
    simp only [hnot, ↓reduceDIte]
  have hpar_mem : ∀ v ∈ V, par v ∈ V := by
    intro v hv
    rcases Finset.mem_sigma.mp hv with ⟨hi, hz⟩
    rw [Finset.mem_range] at hi
    by_cases hlt : v.1 < H
    · have hcond : v.1 < H ∧ v.2 ∈ recNet v.1 := ⟨hlt, hz⟩
      dsimp only [par]
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      split_ifs with hnext
      · exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), hnext⟩
      · exact Finset.mem_sigma.mpr
          ⟨Finset.mem_range.mpr (by dsimp only; omega),
            ((hN_step v.1 hlt).2.1 v.2 hz).choose_spec.1⟩
    · simp only [par, hlt, false_and, ↓reduceDIte]
      exact hroot_mem
  have hpar_lvl : ∀ v ∈ V, v ≠ root → (par v).1 = v.1 + 1 := by
    intro v hv hne
    rcases Finset.mem_sigma.mp hv with ⟨hi, hz⟩
    rw [Finset.mem_range] at hi
    by_cases hlt : v.1 < H
    · have hcond : v.1 < H ∧ v.2 ∈ recNet v.1 := ⟨hlt, hz⟩
      dsimp only [par]
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      split_ifs <;> rfl
    · have hEq : v.1 = H := by omega
      exfalso
      apply hne
      rcases v with ⟨i, z⟩
      dsimp only at hEq hz
      subst hEq
      have hz_eq : z = r₀ := Finset.card_le_one.mp hNH_card.le z hz r₀ hr₀_mem
      subst hz_eq
      rfl
  have hpar_dist : ∀ v ∈ V, v ≠ root → dist v.2 (par v).2 ≤ (2 : ℝ) ^ (v.1 + 1) * d₀ := by
    intro v hv hne
    rcases Finset.mem_sigma.mp hv with ⟨hi, hz⟩
    rw [Finset.mem_range] at hi
    have hlt : v.1 < H := by
      by_contra hge
      have hEq : v.1 = H := by omega
      apply hne
      rcases v with ⟨i, z⟩
      dsimp only at hEq hz
      subst hEq
      have hz_eq : z = r₀ := Finset.card_le_one.mp hNH_card.le z hz r₀ hr₀_mem
      subst hz_eq
      rfl
    have hcond : v.1 < H ∧ v.2 ∈ recNet v.1 := ⟨hlt, hz⟩
    dsimp only [par]
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    split_ifs with hnext
    · simp only [dist_self]; positivity
    · exact ((hN_step v.1 hlt).2.1 v.2 hz).choose_spec.2
  let parV : V → V := fun v ↦ ⟨par v.val, hpar_mem v.val v.property⟩
  let rootV : V := ⟨root, hroot_mem⟩
  let lvlV : V → ℕ := fun v ↦ v.val.1
  have hparV_root : parV rootV = rootV := Subtype.ext hpar_root
  have hparV_inc : ∀ v : V, v ≠ rootV → lvlV v < lvlV (parV v) := by
    intro v hv
    have hne : v.val ≠ root := fun h ↦ hv (Subtype.ext h)
    have h1 := hpar_lvl v.val v.property hne
    dsimp only [lvlV, parV]
    omega
  have hparV_lvl_succ : ∀ v : V, v ≠ rootV → lvlV (parV v) = lvlV v + 1 := by
    intro v hv
    exact hpar_lvl v.val v.property (fun h ↦ hv (Subtype.ext h))
  have hanc_dist : ∀ u v : V, IsAnc parV u v →
      dist v.val.2 u.val.2 ≤ ∑ k ∈ Finset.Ioc (lvlV v) (lvlV u), (2 : ℝ) ^ k * d₀ := by
    intro u v hanc
    rcases isAnc_iff.mp hanc with ⟨k, hk⟩
    clear hanc
    induction k generalizing v with
    | zero =>
      subst hk
      simp
    | succ k ih =>
      rw [Function.iterate_succ_apply] at hk
      by_cases hvr : v = rootV
      · have hfix : ∀ m, parV^[m] rootV = rootV := fun m ↦ by
          induction m with
          | zero => rfl
          | succ m ihm => rw [Function.iterate_succ_apply', ihm, hparV_root]
        rw [hvr, hparV_root, hfix] at hk
        rw [hvr, ← hk]
        simp
      · have hstep : dist v.val.2 (parV v).val.2 ≤ (2 : ℝ) ^ (lvlV v + 1) * d₀ :=
          hpar_dist v.val v.property (fun h ↦ hvr (Subtype.ext h))
        have hih := ih (parV v) hk
        have hlvl_succ : lvlV (parV v) = lvlV v + 1 := hparV_lvl_succ v hvr
        have hle_u : lvlV (parV v) ≤ lvlV u :=
          level_le_of_isAnc hparV_root hparV_inc (isAnc_iff.mpr ⟨k, hk⟩)
        have hIoc : Finset.Ioc (lvlV v) (lvlV u) =
            insert (lvlV v + 1) (Finset.Ioc (lvlV (parV v)) (lvlV u)) := by
          ext m
          simp only [Finset.mem_Ioc, Finset.mem_insert, hlvl_succ]
          omega
        have hnot : lvlV v + 1 ∉ Finset.Ioc (lvlV (parV v)) (lvlV u) := by
          simp [hlvl_succ]
        rw [hIoc, Finset.sum_insert hnot]
        exact (dist_triangle v.val.2 (parV v).val.2 u.val.2).trans (add_le_add hstep hih)
  let L0 : Finset V := Finset.univ.filter fun v ↦ lvlV v = 0
  let ActV : Finset V := Finset.univ.filter fun v ↦ v.val.1 < H ∧ v.val.2 ∈ A v.val.1
  let degDown : V → ℕ := fun v ↦ (Finset.univ.filter fun u : V ↦ u ≠ rootV ∧ parV u = v).card
  let Branch : Finset V := Finset.univ.filter fun v ↦ 2 ≤ degDown v
  let K : Finset V := L0 ∪ ActV ∪ {rootV} ∪ Branch
  have hL0_card : L0.card = n := by
    let e : X ↪ V :=
      ⟨fun x ↦ ⟨⟨0, x⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
        by simp [hN0]⟩⟩,
       fun x y h ↦ by simpa using congrArg (fun v : V ↦ v.val.2) h⟩
    have hEq : L0 = Finset.univ.map e := by
      ext ⟨⟨i, z⟩, hmem⟩
      simp only [L0, Finset.mem_filter, Finset.mem_univ, true_and, lvlV, Finset.mem_map, e]
      constructor
      · intro hi0; exact ⟨z, by subst hi0; rfl⟩
      · rintro ⟨x, hx⟩; exact (congrArg (fun v : V ↦ v.val.1) hx).symm
    rw [hEq, Finset.card_map, Finset.card_univ]
  have hActV_card : ActV.card ≤ 10 * n := by
    let actSigma : Finset (Σ _ : ℕ, X) := (Finset.range H).sigma A
    have hcard_act : actSigma.card = ∑ i ∈ Finset.range H, (A i).card := Finset.card_sigma _ _
    have hinj : ActV.card ≤ actSigma.card := by
      have himg : ActV.image Subtype.val ⊆ actSigma := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        have hv' := (Finset.mem_filter.mp hv).2
        exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hv'.1, hv'.2⟩
      calc
        ActV.card = (ActV.image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ actSigma.card := Finset.card_le_card himg
    omega
  have hBranch_card : Branch.card + 1 ≤ n := by
    have hdeg_pos : ∀ v : V, lvlV v ≠ 0 → 1 ≤ degDown v := by
      intro v hne0
      have hi1 : 1 ≤ v.val.1 := by dsimp only [lvlV] at hne0; omega
      have hmem_prev : v.val.2 ∈ recNet (v.val.1 - 1) := by
        have hv := (Finset.mem_sigma.mp v.property).2
        have hsub' := hN_mono (v.val.1 - 1)
        have heq : v.val.1 - 1 + 1 = v.val.1 := by omega
        rw [heq] at hsub'
        exact hsub' hv
      have hi_prev : v.val.1 - 1 < H + 1 := by
        have := Finset.mem_range.mp (Finset.mem_sigma.mp v.property).1; omega
      let u : V := ⟨⟨v.val.1 - 1, v.val.2⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hi_prev, hmem_prev⟩⟩
      have hu_ne_root : u ≠ rootV := by
        intro hEq
        have := congrArg lvlV hEq
        dsimp only [lvlV, u, rootV, root] at this
        have := Finset.mem_range.mp (Finset.mem_sigma.mp v.property).1
        omega
      have hu_par : parV u = v := by
        apply Subtype.ext
        have hlt : u.val.1 < H := by
          have := Finset.mem_range.mp (Finset.mem_sigma.mp v.property).1
          dsimp only [u]; omega
        have hcond : u.val.1 < H ∧ u.val.2 ∈ recNet u.val.1 := ⟨hlt, hmem_prev⟩
        have hnext : u.val.2 ∈ recNet (u.val.1 + 1) := by
          have heq : v.val.1 - 1 + 1 = v.val.1 := by omega
          simpa [u, heq] using (Finset.mem_sigma.mp v.property).2
        dsimp only [parV, par]
        rw [dite_eq_left_of_eq_true (eq_true hcond)]
        simp only [hnext, ↓reduceIte]
        rcases v with ⟨⟨i, z⟩, _⟩
        dsimp only [u, lvlV] at hi1 ⊢
        exact congrArg (fun k : ℕ ↦ (⟨k, z⟩ : Σ _ : ℕ, X)) (by omega)
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_ne_root, hu_par⟩⟩
    have hle :=
      card_branch_add_one_le parV rootV L0 (fun v hv ↦ hdeg_pos v (by simpa [L0] using hv))
    rw [hL0_card] at hle
    exact hle
  have hK_card : K.card ≤ 12 * n := by
    have h1 : K.card ≤ L0.card + ActV.card + ({rootV} : Finset V).card + Branch.card := by
      refine (Finset.card_union_le _ _).trans ?_
      refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans ?_) _
      exact Nat.add_le_add_right (Finset.card_union_le _ _) _
    simp only [Finset.card_singleton] at h1
    omega
  have hroot_K : rootV ∈ K :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
  let lbl : V → X := fun v ↦ v.val.2
  have hlvl_le : ∀ v : V, lvlV v ≤ H := fun v ↦ by
    have := Finset.mem_range.mp (Finset.mem_sigma.mp v.property).1
    dsimp only [lvlV]; omega
  obtain ⟨Gsc, hGsc_edges, hsc_walk⟩ :=
    exists_pruned_shortcut_graph parV lvlV rootV H hparV_root hparV_inc hlvl_le rfl K hroot_K
      lbl d₀ hanc_dist
  let sp : ∀ i : ℕ, SimpleGraph (A i) := fun i ↦ (hsub (A i)).choose
  have hsp_span : ∀ i : ℕ, IsGeometricSpanner (sp i) t := fun i ↦ (hsub (A i)).choose_spec.1
  have hsp_edges : ∀ i : ℕ, ((sp i).edgeSet.ncard : ℝ) ≤ μ * ((A i).card : ℝ) :=
    fun i ↦ (hsub (A i)).choose_spec.2
  let Gact : SimpleGraph X := (Finset.range H).sup fun i ↦ liftGraph (A i) (sp i)
  let G : SimpleGraph X := Gsc ⊔ Gact
  have hGsc_le : Gsc ≤ G := le_sup_left
  have hGact_le : ∀ i < H, liftGraph (A i) (sp i) ≤ G := fun i hi ↦
    (Finset.le_sup (f := fun j ↦ liftGraph (A j) (sp j)) (Finset.mem_range.mpr hi)).trans
      le_sup_right
  let leaf : X → V := fun x ↦
    ⟨⟨0, x⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), by simp [hN0]⟩⟩
  have hleaf_K : ∀ x : X, leaf x ∈ K := fun x ↦
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)))
  have hiter_lvl : ∀ (x : X) (i : ℕ), i ≤ H → lvlV (parV^[i] (leaf x)) = i := by
    intro x i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have hne : parV^[i] (leaf x) ≠ rootV := by
        intro hEq
        have h1 := congrArg lvlV hEq
        rw [ih (by omega)] at h1
        dsimp only [lvlV, rootV, root] at h1
        omega
      rw [hparV_lvl_succ _ hne, ih (by omega)]
  refine ⟨G, ?_, ?_⟩
  · rw [isHopGeometricSpanner_iff_walk]
    intro x y
    by_cases hxy : x = y
    · subst hxy
      exact ⟨SimpleGraph.Walk.nil, by simp, by simp⟩
    · let D : ℝ := dist x y
      have hD_ge : d₀ ≤ D := minPosDist_le_dist hX hxy
      have hD_le : D ≤ Φ * d₀ := dist_le_aspectRatio_mul_minPosDist hX x y
      have hratio_ge1 : 1 ≤ D / d₀ := (one_le_div hd₀).mpr hD_ge
      let i : ℕ := ⌊Real.logb 2 (D / d₀)⌋₊
      have hlog_nonneg : 0 ≤ Real.logb 2 (D / d₀) := Real.logb_nonneg (by norm_num) hratio_ge1
      have hi_lt_H : i < H := by
        have h1 : Real.logb 2 (D / d₀) ≤ Real.logb 2 Φ :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) ((div_le_iff₀ hd₀).mpr hD_le)
        have hle : i ≤ ⌈Real.logb 2 Φ⌉₊ := Nat.floor_le_of_le (h1.trans (Nat.le_ceil _))
        omega
      have hpow_le_D : (2 : ℝ) ^ i * d₀ ≤ D := by
        have h1 : (i : ℝ) ≤ Real.logb 2 (D / d₀) := Nat.floor_le hlog_nonneg
        have h2 : (2 : ℝ) ^ (i : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (D / d₀)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at h2
        exact (le_div_iff₀ hd₀).mp h2
      have hD_lt_pow : D < (2 : ℝ) ^ (i + 1) * d₀ := by
        have h1 : Real.logb 2 (D / d₀) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (2 : ℝ) ^ (Real.logb 2 (D / d₀)) < (2 : ℝ) ^ ((i : ℝ) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
        rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
          show ((i : ℝ) + 1) = ((i + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h2
        exact (div_lt_iff₀ hd₀).mp h2
      let u_i : V := parV^[i] (leaf x)
      let v_i : V := parV^[i] (leaf y)
      have hu_lvl : lvlV u_i = i := hiter_lvl x i (by omega)
      have hv_lvl : lvlV v_i = i := hiter_lvl y i (by omega)
      have hsum_bound : ∀ m : ℕ,
          ∑ k ∈ Finset.Ioc 0 m, (2 : ℝ) ^ k * d₀ < (2 : ℝ) ^ (m + 1) * d₀ := by
        intro m
        rw [← Finset.sum_mul, sum_two_pow_Ioc_le 0 m (Nat.zero_le m)]
        have h2 : (2 : ℝ) ^ (0 + 1) = 2 := by norm_num
        rw [h2]
        nlinarith
      by_cases huv_eq : u_i = v_i
      · have hex_ca : ∃ k : ℕ, parV^[k] (leaf x) = parV^[k] (leaf y) := ⟨i, huv_eq⟩
        let k₀ : ℕ := Nat.find hex_ca
        have hk₀_le : k₀ ≤ i := Nat.find_min' hex_ca huv_eq
        have hk₀_pos : 1 ≤ k₀ := by
          by_contra h0
          have hk0 : k₀ = 0 := by omega
          have hspec : parV^[k₀] (leaf x) = parV^[k₀] (leaf y) := Nat.find_spec hex_ca
          rw [hk0] at hspec
          exact hxy (congrArg lbl hspec)
        let z : V := parV^[k₀] (leaf x)
        have hz_eq_y : z = parV^[k₀] (leaf y) := Nat.find_spec hex_ca
        let cx : V := parV^[k₀ - 1] (leaf x)
        let cy : V := parV^[k₀ - 1] (leaf y)
        have hcx_ne_cy : cx ≠ cy := Nat.find_min hex_ca (by omega : k₀ - 1 < k₀)
        have hcx_par : parV cx = z := by
          have hksucc : (k₀ - 1).succ = k₀ := by omega
          dsimp only [cx, z]
          rw [← Function.iterate_succ_apply' parV (k₀ - 1), hksucc]
        have hcy_par : parV cy = z := by
          have hksucc : (k₀ - 1).succ = k₀ := by omega
          rw [hz_eq_y]
          dsimp only [cy]
          rw [← Function.iterate_succ_apply' parV (k₀ - 1), hksucc]
        have hcx_ne_root : cx ≠ rootV := by
          intro hEq
          have h1 := congrArg lvlV hEq
          rw [hiter_lvl x (k₀ - 1) (by omega)] at h1
          dsimp only [lvlV, rootV, root] at h1
          omega
        have hcy_ne_root : cy ≠ rootV := by
          intro hEq
          have h1 := congrArg lvlV hEq
          rw [hiter_lvl y (k₀ - 1) (by omega)] at h1
          dsimp only [lvlV, rootV, root] at h1
          omega
        have hz_branch : z ∈ Branch := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hpair : ({cx, cy} : Finset V) ⊆
              Finset.univ.filter (fun u : V ↦ u ≠ rootV ∧ parV u = z) := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcx_ne_root, hcx_par⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy_ne_root, hcy_par⟩
          have h2 : 2 = ({cx, cy} : Finset V).card := (Finset.card_pair hcx_ne_cy).symm
          rw [h2]
          exact Finset.card_le_card hpair
        have hz_K : z ∈ K := Finset.mem_union_right _ hz_branch
        have hz_lvl : lvlV z = k₀ := hiter_lvl x k₀ (by omega)
        obtain ⟨p₁, hp₁_len, hp₁_w⟩ :=
          hsc_walk z hz_K (leaf x) (hleaf_K x) (isAnc_iff.mpr ⟨k₀, rfl⟩)
        obtain ⟨p₂, hp₂_len, hp₂_w⟩ :=
          hsc_walk z hz_K (leaf y) (hleaf_K y) (isAnc_iff.mpr ⟨k₀, hz_eq_y.symm⟩)
        refine ⟨(p₁.mapLe hGsc_le).append (p₂.reverse.mapLe hGsc_le), ?_, ?_⟩
        · simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_mapLe,
            SimpleGraph.Walk.length_reverse]
          omega
        · rw [walkWeight_append, walkWeight_mapLe, walkWeight_mapLe,
            walkWeight_reverse (fun _ _ ↦ dist_comm _ _)]
          have hpow_le : (2 : ℝ) ^ (k₀ + 1) * d₀ ≤ (2 : ℝ) ^ (i + 1) * d₀ := by
            have : (2 : ℝ) ^ (k₀ + 1) ≤ (2 : ℝ) ^ (i + 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            exact mul_le_mul_of_nonneg_right this hd₀.le
          have hw1 : walkWeight dist p₁ < (2 : ℝ) ^ (i + 1) * d₀ := by
            have hsb := hsum_bound k₀
            have h0 : lvlV (leaf x) = 0 := rfl
            rw [h0, hz_lvl] at hp₁_w
            linarith only [hp₁_w, hsb, hpow_le]
          have hw2 : walkWeight dist p₂ < (2 : ℝ) ^ (i + 1) * d₀ := by
            have hsb := hsum_bound k₀
            have h0 : lvlV (leaf y) = 0 := rfl
            rw [h0, hz_lvl] at hp₂_w
            linarith only [hp₂_w, hsb, hpow_le]
          have hpow2 : (2 : ℝ) ^ (i + 1) * d₀ = 2 * ((2 : ℝ) ^ i * d₀) := by
            rw [pow_succ]; ring
          have hD_nn : 0 ≤ D := dist_nonneg
          have h4D : 4 * D ≤ (6 * t + 4) * D := by nlinarith only [ht, hD_nn]
          change walkWeight dist p₁ + walkWeight dist p₂ ≤ (6 * t + 4) * D
          linarith only [hw1, hw2, hpow2, hpow_le_D, h4D]
      · let x' : X := lbl u_i
        let y' : X := lbl v_i
        have hx'N : x' ∈ recNet i := by
          have := (Finset.mem_sigma.mp u_i.property).2
          rwa [show u_i.val.1 = i from hu_lvl] at this
        have hy'N : y' ∈ recNet i := by
          have := (Finset.mem_sigma.mp v_i.property).2
          rwa [show v_i.val.1 = i from hv_lvl] at this
        have hx'y'_ne : x' ≠ y' := by
          intro hEq
          apply huv_eq
          apply Subtype.ext
          rcases u_i with ⟨⟨iu, xu⟩, _⟩
          rcases v_i with ⟨⟨iv, xv⟩, _⟩
          dsimp only [lvlV, lbl] at hu_lvl hv_lvl hEq
          subst hu_lvl hv_lvl hEq
          rfl
        have hdx : dist x x' < (2 : ℝ) ^ (i + 1) * d₀ := by
          have h1 := hanc_dist u_i (leaf x) (isAnc_iff.mpr ⟨i, rfl⟩)
          have h0 : lvlV (leaf x) = 0 := rfl
          rw [h0, hu_lvl] at h1
          exact h1.trans_lt (hsum_bound i)
        have hdy : dist y y' < (2 : ℝ) ^ (i + 1) * d₀ := by
          have h1 := hanc_dist v_i (leaf y) (isAnc_iff.mpr ⟨i, rfl⟩)
          have h0 : lvlV (leaf y) = 0 := rfl
          rw [h0, hv_lvl] at h1
          exact h1.trans_lt (hsum_bound i)
        have hdxy' : dist x' y' < 6 * ((2 : ℝ) ^ i * d₀) := by
          have htri1 := dist_triangle x' x y
          have htri2 := dist_triangle x' y y'
          rw [dist_comm x' x] at htri1
          have hpow2 : (2 : ℝ) ^ (i + 1) * d₀ = 2 * ((2 : ℝ) ^ i * d₀) := by
            rw [pow_succ]; ring
          linarith only [htri1, htri2, hdx, hdy, hD_lt_pow, hpow2]
        have hrad_pos : 0 < (2 : ℝ) ^ i * d₀ := by positivity
        have hx'A : x' ∈ A i := by
          rw [show A i = activeNetPoints recNet d₀ i from rfl, mem_activeNetPoints_iff]
          exact ⟨hx'N, y', hy'N, hx'y'_ne.symm, by linarith only [hdxy', hrad_pos]⟩
        have hy'A : y' ∈ A i := by
          rw [show A i = activeNetPoints recNet d₀ i from rfl, mem_activeNetPoints_iff]
          exact ⟨hy'N, x', hx'N, hx'y'_ne, by rw [dist_comm]; linarith only [hdxy', hrad_pos]⟩
        have hu_K : u_i ∈ K := by
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · exact show lvlV u_i < H from hu_lvl ▸ hi_lt_H
          · simpa [show u_i.val.1 = i from hu_lvl] using hx'A
        have hv_K : v_i ∈ K := by
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · exact show lvlV v_i < H from hv_lvl ▸ hi_lt_H
          · simpa [show v_i.val.1 = i from hv_lvl] using hy'A
        obtain ⟨p₁, hp₁_len, hp₁_w⟩ :=
          hsc_walk u_i hu_K (leaf x) (hleaf_K x) (isAnc_iff.mpr ⟨i, rfl⟩)
        obtain ⟨p₃, hp₃_len, hp₃_w⟩ :=
          hsc_walk v_i hv_K (leaf y) (hleaf_K y) (isAnc_iff.mpr ⟨i, rfl⟩)
        obtain ⟨p₂, hp₂_w⟩ := isGeometricSpanner_iff_walk.mp (hsp_span i) ⟨x', hx'A⟩ ⟨y', hy'A⟩
        have hp₂_lt : walkWeight dist p₂ < 6 * t * ((2 : ℝ) ^ i * d₀) := by
          calc
            walkWeight dist p₂ ≤ t * dist x' y' := hp₂_w
            _ < t * (6 * ((2 : ℝ) ^ i * d₀)) := mul_lt_mul_of_pos_left hdxy' (by linarith only [ht])
            _ = 6 * t * ((2 : ℝ) ^ i * d₀) := by ring
        have hp₂_len : p₂.length ≤ ⌊6 * t⌋₊ := by
          have hlb : (p₂.length : ℝ) * ((2 : ℝ) ^ i * d₀) ≤ walkWeight dist p₂ := by
            refine length_mul_le_walkWeight (fun a b hab ↦ ?_) p₂
            have hne : a.val ≠ b.val := fun h ↦ (sp i).ne_of_adj hab (Subtype.ext h)
            by_cases hi0 : i = 0
            · conv_lhs => rw [hi0, pow_zero, one_mul]
              exact minPosDist_le_dist hX hne
            · have haN : a.val ∈ recNet i := (mem_activeNetPoints_iff.mp a.property).1
              have hbN : b.val ∈ recNet i := (mem_activeNetPoints_iff.mp b.property).1
              exact (hN_sep i (by omega) a.val haN b.val hbN hne).le
          have hlt : (p₂.length : ℝ) < 6 * t := by nlinarith only [hlb, hp₂_lt, hrad_pos]
          exact nat_le_floor_of_lt hlt
        obtain ⟨q₂, hq₂_len, hq₂_w⟩ := liftGraph_walk_of_le (hGact_le i hi_lt_H) hx'A hy'A p₂
        let q₁ : G.Walk x x' := p₁.mapLe hGsc_le
        let q₃ : G.Walk y' y := p₃.reverse.mapLe hGsc_le
        refine ⟨(q₁.append q₂).append q₃, ?_, ?_⟩
        · simp only [SimpleGraph.Walk.length_append, q₁, q₃, SimpleGraph.Walk.length_mapLe,
            SimpleGraph.Walk.length_reverse, hq₂_len]
          omega
        · simp only [walkWeight_append, q₁, q₃, walkWeight_mapLe,
            walkWeight_reverse (fun _ _ ↦ dist_comm _ _), hq₂_w]
          have hw1 : walkWeight dist p₁ < (2 : ℝ) ^ (i + 1) * d₀ := by
            have h0 : lvlV (leaf x) = 0 := rfl
            rw [h0, hu_lvl] at hp₁_w
            exact hp₁_w.trans_lt (hsum_bound i)
          have hw3 : walkWeight dist p₃ < (2 : ℝ) ^ (i + 1) * d₀ := by
            have h0 : lvlV (leaf y) = 0 := rfl
            rw [h0, hv_lvl] at hp₃_w
            exact hp₃_w.trans_lt (hsum_bound i)
          have hpow2 : (2 : ℝ) ^ (i + 1) * d₀ = 2 * ((2 : ℝ) ^ i * d₀) := by
            rw [pow_succ]; ring
          have hmul_le : (6 * t + 4) * ((2 : ℝ) ^ i * d₀) ≤ (6 * t + 4) * D :=
            mul_le_mul_of_nonneg_left hpow_le_D (by linarith only [ht])
          change walkWeight dist p₁ + walkWeight dist p₂ + walkWeight dist p₃ ≤ (6 * t + 4) * D
          linarith only [hw1, hw3, hp₂_lt, hpow2, hmul_le]
  · have hG_edges : G.edgeSet.ncard ≤ Gsc.edgeSet.ncard + Gact.edgeSet.ncard :=
      sup_edgeSet_ncard_le Gsc Gact
    have hGact_nat : Gact.edgeSet.ncard ≤ ∑ i ∈ Finset.range H, (sp i).edgeSet.ncard := by
      calc
        Gact.edgeSet.ncard ≤ ∑ i ∈ Finset.range H, (liftGraph (A i) (sp i)).edgeSet.ncard :=
          finset_sup_edgeSet_ncard_le _ _
        _ ≤ ∑ i ∈ Finset.range H, (sp i).edgeSet.ncard :=
          Finset.sum_le_sum fun i _ ↦ liftGraph_edgeSet_ncard_le _ _
    have hGact_r : (Gact.edgeSet.ncard : ℝ) ≤ 10 * μ * (n : ℝ) := by
      calc
        (Gact.edgeSet.ncard : ℝ) ≤ ∑ i ∈ Finset.range H, ((sp i).edgeSet.ncard : ℝ) := by
          exact_mod_cast hGact_nat
        _ ≤ ∑ i ∈ Finset.range H, μ * ((A i).card : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ hsp_edges i
        _ = μ * ∑ i ∈ Finset.range H, ((A i).card : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ μ * (10 * (n : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith only [hμ])
          exact_mod_cast hclaim41
        _ = 10 * μ * (n : ℝ) := by ring
    have hGsc_r : (Gsc.edgeSet.ncard : ℝ) ≤ 120 * (n : ℝ) * Real.log (n : ℝ) := by
      have hK_le_12n : (K.card : ℝ) ≤ 12 * (n : ℝ) := by exact_mod_cast hK_card
      have hlogK_le : (Nat.log 2 K.card : ℝ) ≤ 10 * Real.log (n : ℝ) := by
        have h1 : Nat.log 2 K.card ≤ Nat.log 2 (12 * n) := Nat.log_mono_right hK_card
        have h2 : (2 : ℝ) ^ Nat.log 2 (12 * n) ≤ (12 * n : ℝ) := by
          have : 2 ^ Nat.log 2 (12 * n) ≤ 12 * n := Nat.pow_log_le_self 2 (by omega)
          exact_mod_cast this
        have h3 : (Nat.log 2 (12 * n) : ℝ) * Real.log 2 ≤ Real.log (12 * (n : ℝ)) := by
          have hpos : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 (12 * n) := by positivity
          have hlog := Real.log_le_log hpos h2
          simpa [Real.log_pow] using hlog
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hX
        have h12n : Real.log (12 * (n : ℝ)) ≤ 5 * Real.log (n : ℝ) := by
          rw [Real.log_mul (by norm_num) (by linarith only [hn2])]
          have h12_le : (12 : ℝ) ≤ (n : ℝ) ^ (4 : ℕ) := by
            have h24 : (2 : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) ^ (4 : ℕ) :=
              pow_le_pow_left₀ (by norm_num) hn2 4
            linarith only [h24]
          have hlog12 : Real.log 12 ≤ 4 * Real.log (n : ℝ) := by
            have := Real.log_le_log (by norm_num) h12_le
            simpa [Real.log_pow] using this
          linarith only [hlog12]
        have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        have h1r : (Nat.log 2 K.card : ℝ) ≤ (Nat.log 2 (12 * n) : ℝ) := by exact_mod_cast h1
        have hlogn_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith only [hn2])
        have hnat_nn : (0 : ℝ) ≤ (Nat.log 2 (12 * n) : ℝ) := Nat.cast_nonneg _
        nlinarith only [h1r, h3, h12n, hlog2_gt, hlogn_nonneg, hnat_nn]
      calc
        (Gsc.edgeSet.ncard : ℝ) ≤ (K.card : ℝ) * (Nat.log 2 K.card : ℝ) := by
          exact_mod_cast hGsc_edges
        _ ≤ (12 * (n : ℝ)) * (10 * Real.log (n : ℝ)) := by gcongr
        _ = 120 * (n : ℝ) * Real.log (n : ℝ) := by ring
    have hG_r : (G.edgeSet.ncard : ℝ) ≤ (Gsc.edgeSet.ncard : ℝ) + (Gact.edgeSet.ncard : ℝ) := by
      exact_mod_cast hG_edges
    have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    have hμ_nn : 0 ≤ μ := by linarith only [hμ]
    nlinarith only [hG_r, hGsc_r, hGact_r, hn_nonneg, hμ_nn]

/-- Clean `10 t`-hop `10 t`-spanner corollary of **Theorem 1.3** (`main.tex:286-292, 536`). -/
theorem hop_reduction_ten {X : Type*} [MetricSpace X] [Fintype X]
    (hX : 2 ≤ Fintype.card X) {t μ : ℝ} (ht : 1 ≤ t) (hμ : 1 ≤ μ)
    (hsub : ∀ Y : Finset X, ∃ G : SimpleGraph Y,
      IsGeometricSpanner G t ∧ (G.edgeSet.ncard : ℝ) ≤ μ * (Y.card : ℝ)) :
    ∃ G : SimpleGraph X,
      IsHopGeometricSpanner G ⌊10 * t⌋₊ (10 * t) ∧
      (G.edgeSet.ncard : ℝ) ≤
        120 * (Fintype.card X : ℝ) * (μ + Real.log (Fintype.card X : ℝ)) := by
  obtain ⟨G, hsp, hedges⟩ := hop_reduction hX ht hμ hsub
  refine ⟨G, hsp.mono ?_ (by linarith), hedges⟩
  have h1 : (⌊6 * t⌋₊ + 4 : ℝ) ≤ 10 * t := by
    have := Nat.floor_le (by linarith : (0 : ℝ) ≤ 6 * t)
    linarith
  exact Nat.le_floor (by exact_mod_cast h1)

/-- Non-vacuity witness for Theorems 1.3 and 4.1 on the non-degenerate `4`-point Euclidean line
subset `{0, 1, 2, 3} ⊂ ℝ` (`t = 1`, `μ = 4`). -/
theorem nonvacuity_hop_reduction :
    let P : Finset ℝ := {0, 1, 2, 3}
    ∃ (G : SimpleGraph P),
      IsHopGeometricSpanner G (⌊6 * (1 : ℝ)⌋₊ + 4) (6 * (1 : ℝ) + 4) ∧
      (G.edgeSet.ncard : ℝ) ≤
        120 * (Fintype.card P : ℝ) * ((4 : ℝ) + Real.log (Fintype.card P : ℝ)) := by
  intro P
  have hPcard : Fintype.card P = 4 := by
    rw [Fintype.card_coe]
    norm_num [P]
  have hsub : ∀ Y : Finset P, ∃ G : SimpleGraph Y,
      IsGeometricSpanner G 1 ∧ (G.edgeSet.ncard : ℝ) ≤ 4 * (Y.card : ℝ) := by
    intro Y
    refine ⟨⊤, ?_, ?_⟩
    · rw [isGeometricSpanner_iff_walk]
      intro u v
      by_cases huv : u = v
      · subst huv; exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · exact ⟨SimpleGraph.Walk.cons huv .nil, by simp⟩
    · classical
      have hcard : (⊤ : SimpleGraph Y).edgeSet.ncard ≤ Y.card * Y.card := by
        have hsub' : (⊤ : SimpleGraph Y).edgeSet ⊆
            ((Y.attach.product Y.attach).image (fun p ↦ s(p.1, p.2)) : Set (Sym2 Y)) := by
          intro e _
          induction e using Sym2.ind with
          | _ a b =>
            simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
            exact ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩,
              rfl⟩
        calc
          (⊤ : SimpleGraph Y).edgeSet.ncard
              ≤ (((Y.attach.product Y.attach).image (fun p ↦ s(p.1, p.2)) : Finset (Sym2 Y)) :
                  Set _).ncard :=
            Set.ncard_le_ncard hsub' (Finset.finite_toSet _)
          _ = ((Y.attach.product Y.attach).image (fun p ↦ s(p.1, p.2))).card :=
            Set.ncard_coe_finset _
          _ ≤ (Y.attach.product Y.attach).card := Finset.card_image_le
          _ = Y.card * Y.card := by simp [Finset.card_product]
      have hY4 : Y.card ≤ 4 := by
        calc
          Y.card ≤ Fintype.card P := Finset.card_le_univ Y
          _ = 4 := hPcard
      have hle4 : (⊤ : SimpleGraph Y).edgeSet.ncard ≤ 4 * Y.card := by nlinarith
      exact_mod_cast hle4
  exact hop_reduction (X := P) (by omega) le_rfl (by norm_num) hsub

end MainHopReduction

end Papers.arxiv_2608_08706
