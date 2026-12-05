module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Levente Bodnár, Jun Gao, Oleg Pikhurko,
   Mingyuan Rong, Shumin Sun, "Strong non-principality of positive codegree Turán density",
   arXiv:2606.20494, https://arxiv.org/abs/2606.20494. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.CodegreeTuranLimit

/-!
# Core Extension and the Keevash–Zhao Colorability Bound (`arXiv:2606.20494`)

This module formalizes Section 2's Keevash–Zhao colorability lower bound (`Proposition ob:KZ`) and
the core-extension operation `F(R, H)` (`Claim claim:key` and `Theorem thm: F(R,H)`) from
Bodnár–Gao–Pikhurko–Rong–Sun, *"Strong non-principality of positive codegree Turán density"*
(`arXiv:2606.20494`).

## Main declarations

- `Papers.arxiv_2606_20494.ob_kz`, `ob_kz_pos`: `Proposition ob:KZ`.
- `Papers.arxiv_2606_20494.coreExtension`: the `k`-uniform hypergraph `F(R, H)`.
- `Papers.arxiv_2606_20494.coreExtension_not_isColorable`: non-`r`-colorability of `F(R, H)`.
- `Papers.arxiv_2606_20494.claim_key`: `Claim claim:key`.
- `Papers.arxiv_2606_20494.coreExtension_gammaPlus_eq`: `Theorem thm: F(R,H)`.
-/

public section

open Finset Filter TauCeti TauCeti.UniformHypergraph
open scoped Topology

namespace Papers.arxiv_2606_20494

/-! ### Keevash–Zhao colorability lower bound (`Proposition ob:KZ`) -/

/-- **Keevash–Zhao lower bound (`Proposition ob:KZ`)**: if a `k`-uniform hypergraph `F`
(`2 ≤ k`) is not properly `r`-colorable (`1 ≤ r`), then `γ(F) ≥ (r - 1) / r`. -/
theorem ob_kz {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) {V : Type*} [Fintype V]
    {F : UniformHypergraph k V} (hnot : ¬ F.IsColorable r) :
    ((r : ℝ) - 1) / (r : ℝ) ≤ singleMinCodegreeTuranDensity F := by
  rw [singleMinCodegreeTuranDensity_def]
  refine le_minCodegreeTuranDensity_of_seq fun ε hε ↦ ?_
  let n₀ : ℕ := max k (Nat.ceil (((k : ℝ) + 1) / ε))
  have hn₀ : (k : ℝ) + 1 ≤ (n₀ : ℝ) * ε := (div_le_iff₀ hε).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right k _)))
  refine (eventually_atTop.mpr ⟨n₀, fun n hn ↦ ?_⟩).frequently
  refine ⟨nonMonoPartite k r n, isFree_singletonFamily_iff.mpr fun hemb ↦ ?_, ?_⟩
  · rcases embeds_iff.mp hemb with ⟨f, hf⟩
    rcases isEmbed_iff.mp hf with ⟨_, hfhom⟩
    let c : V → Fin r := fun v ↦ ⟨(f v).val % r, Nat.mod_lt _ (by omega)⟩
    have hnot_c : ¬ ∀ e ∈ F.edges, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v := by
      intro hc
      exact hnot (isColorable_iff.mpr ⟨c, hc⟩)
    push Not at hnot_c
    rcases hnot_c with ⟨e, heF, hmono⟩
    have heG : e.image f ∈ (nonMonoPartite k r n).edges := (isHom_iff.mp hfhom) e heF
    rcases (mem_edges_nonMonoPartite_iff.mp heG).2 with ⟨x, hx, y, hy, hne⟩
    rcases mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases mem_image.mp hy with ⟨v, hv, rfl⟩
    exact hne (congrArg Fin.val (hmono u hu v hv))
  · have hk_le_n : k ≤ n := (le_max_left k _).trans hn
    have hcodeg : ∀ S : Finset (Fin n), #S = k - 1 →
        n - (n / r + k) ≤ (nonMonoPartite k r n).codegree S := fun S hS ↦ by
      have hS_pos : 0 < #S := by omega
      rcases card_pos.mp hS_pos with ⟨x₀, hx₀⟩
      let sameMod := (univ : Finset (Fin n)).filter fun y ↦ y.val % r = x₀.val % r
      have hsame_le : #sameMod ≤ n / r + 1 := by
        have hinj : ∀ y ∈ sameMod, y.val / r < n / r + 1 := fun y _ ↦ by
          have h1 : y.val / r * r ≤ y.val := Nat.div_mul_le_self y.val r
          have h2 : y.val / r * r < (n / r + 1) * r := by
            have := Nat.lt_mul_div_succ n hr; have := y.isLt; linarith
          exact Nat.lt_of_mul_lt_mul_right h2
        calc #sameMod ≤ #(range (n / r + 1)) := by
              refine card_le_card_of_injOn (fun y ↦ y.val / r)
                (fun y hy ↦ mem_coe.mpr (mem_range.mpr (hinj y hy)))
                fun y₁ hy₁ y₂ hy₂ hEq ↦ Fin.ext ?_
              have hm1 := (mem_filter.mp (mem_coe.mp hy₁)).2
              have hm2 := (mem_filter.mp (mem_coe.mp hy₂)).2
              have hq : y₁.val / r = y₂.val / r := hEq
              rw [← Nat.div_add_mod y₁.val r, ← Nat.div_add_mod y₂.val r, hq, hm1, hm2]
          _ = n / r + 1 := card_range _
      have hunion_le : #(sameMod ∪ S) ≤ n / r + k := by
        calc #(sameMod ∪ S) ≤ #sameMod + #S := card_union_le _ _
          _ ≤ (n / r + 1) + (k - 1) := Nat.add_le_add hsame_le hS.le
          _ = n / r + k := by omega
      have hsub : (univ : Finset (Fin n)) \ (sameMod ∪ S) ⊆
          (nonMonoPartite k r n).neighborhood S := fun y hy ↦ by
        rcases mem_sdiff.mp hy with ⟨_, hnot_in⟩
        have hy_not_same : y ∉ sameMod := fun h ↦ hnot_in (mem_union_left S h)
        have hyS : y ∉ S := fun h ↦ hnot_in (mem_union_right sameMod h)
        have hmod_ne : y.val % r ≠ x₀.val % r := by
          simpa [sameMod] using hy_not_same
        refine ((nonMonoPartite k r n).mem_neighborhood_iff_insert (by omega) hS).mpr ⟨hyS, ?_⟩
        refine mem_edges_nonMonoPartite_iff.mpr ⟨by rw [card_insert_of_notMem hyS, hS]; omega,
          y, mem_insert_self y S, x₀, mem_insert_of_mem hx₀, hmod_ne⟩
      calc n - (n / r + k) ≤ #((univ : Finset (Fin n)) \ (sameMod ∪ S)) := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
            exact Nat.sub_le_sub_left hunion_le n
        _ ≤ #((nonMonoPartite k r n).neighborhood S) := card_le_card hsub
        _ = (nonMonoPartite k r n).codegree S :=
            (nonMonoPartite k r n).card_neighborhood_eq_codegree (by omega) hS
    have hmin_ge : n - (n / r + k) ≤ (nonMonoPartite k r n).minCodegree :=
      (le_minCodegree_iff (by simpa using (by omega : k - 1 ≤ n))).mpr hcodeg
    have hn_ge : ((k : ℝ) + 1) ≤ (n : ℝ) * ε :=
      hn₀.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hε.le)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hdiv_le : ((n / r : ℕ) : ℝ) ≤ (n : ℝ) / (r : ℝ) :=
      (le_div_iff₀ hr_pos).mpr (by exact_mod_cast Nat.div_mul_le_self n r)
    have hr_sub : (((r : ℝ) - 1) / (r : ℝ)) * (n : ℝ) = (n : ℝ) - (n : ℝ) / (r : ℝ) := by
      field_simp [hr_pos.ne']
    by_cases hle : n / r + k ≤ n
    · have hmin_real : (n : ℝ) - ((n / r : ℕ) : ℝ) - (k : ℝ) ≤
          ((nonMonoPartite k r n).minCodegree : ℝ) := by
        have := (by exact_mod_cast hmin_ge :
          ((n - (n / r + k) : ℕ) : ℝ) ≤ ((nonMonoPartite k r n).minCodegree : ℝ))
        rw [Nat.cast_sub hle, Nat.cast_add] at this; linarith
      nlinarith
    · have hzero : (n : ℝ) - (n : ℝ) / (r : ℝ) - (k : ℝ) ≤ 0 := by
        have : (n : ℝ) ≤ ((n / r : ℕ) : ℝ) + (k : ℝ) := by
          exact_mod_cast (by omega : n ≤ n / r + k)
        linarith
      have hpos_m : (0 : ℝ) ≤ ((nonMonoPartite k r n).minCodegree : ℝ) := by positivity
      nlinarith

/-- **Positive codegree Keevash–Zhao bound (`Proposition ob:KZ`)**: if `F` (`2 ≤ k`) is not
properly `r`-colorable (`1 ≤ r`), then `γ^+(F) ≥ (r - 1) / r`. -/
theorem ob_kz_pos {k r : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) {V : Type*} [Fintype V]
    {F : UniformHypergraph k V} (hnot : ¬ F.IsColorable r) :
    ((r : ℝ) - 1) / (r : ℝ) ≤ singleMinPosCodegreeTuranDensity F :=
  (ob_kz hk hr hnot).trans (singleMinCodegreeTuranDensity_le_singleMinPosCodegreeTuranDensity F)

/-! ### Core extension `F(R, H)` (`Theorem thm: F(R,H)`) -/

/-- The **core extension** `F(R, H)`: given a `(k - 1)`-uniform hypergraph `R` on `U` and a
`k`-uniform hypergraph `H` on `W` (`1 ≤ k`), we form a `k`-graph on `U ⊕ (↥R.edges × W)` by
placing a copy `X` of `R` on `U`, disjoint copies `H_S` of `H` indexed by `S : ↥R.edges`, and
joining every vertex of `H_S` to `S`. -/
def coreExtension {k : ℕ} (hk : 1 ≤ k) {U W : Type*} [DecidableEq U] [DecidableEq W]
    [Fintype W] (R : UniformHypergraph (k - 1) U) (H : UniformHypergraph k W) :
    UniformHypergraph k (U ⊕ (↥R.edges × W)) where
  edges :=
    ((univ : Finset ↥R.edges).biUnion fun S ↦
      (univ : Finset W).image fun w ↦ insert (Sum.inr (S, w)) (S.1.image Sum.inl)) ∪
    ((univ : Finset ↥R.edges).biUnion fun S ↦
      H.edges.image fun e ↦ e.image fun w ↦ Sum.inr (S, w))
  edge_card f hf := by
    rcases mem_union.mp hf with hcone | hcopy
    · rcases mem_biUnion.mp hcone with ⟨S, _, hfS⟩
      rcases mem_image.mp hfS with ⟨w, _, rfl⟩
      have hnot : Sum.inr (S, w) ∉ S.1.image Sum.inl := by simp
      rw [card_insert_of_notMem hnot, card_image_of_injective _ Sum.inl_injective,
        R.edge_card S.1 S.2]
      omega
    · rcases mem_biUnion.mp hcopy with ⟨S, _, hfS⟩
      rcases mem_image.mp hfS with ⟨e, heH, rfl⟩
      rw [card_image_of_injective _ fun _ _ h ↦ (Sum.inr.inj h |> Prod.ext_iff.mp).2,
        H.edge_card e heH]

/-- Definitional unfolding of the edge set of `coreExtension`. -/
lemma coreExtension_def {k : ℕ} (hk : 1 ≤ k) {U W : Type*} [DecidableEq U] [DecidableEq W]
    [Fintype W] (R : UniformHypergraph (k - 1) U) (H : UniformHypergraph k W) :
    (coreExtension hk R H).edges =
      ((univ : Finset ↥R.edges).biUnion fun S ↦
        (univ : Finset W).image fun w ↦ insert (Sum.inr (S, w)) (S.1.image Sum.inl)) ∪
      ((univ : Finset ↥R.edges).biUnion fun S ↦
        H.edges.image fun e ↦ e.image fun w ↦ Sum.inr (S, w)) := by rfl

/-- Characterization of edges in `coreExtension hk R H`. -/
lemma mem_edges_coreExtension_iff {k : ℕ} (hk : 1 ≤ k) {U W : Type*} [DecidableEq U]
    [DecidableEq W] [Fintype W] {R : UniformHypergraph (k - 1) U}
    {H : UniformHypergraph k W} {f : Finset (U ⊕ (↥R.edges × W))} :
    f ∈ (coreExtension hk R H).edges ↔
      (∃ (S : ↥R.edges) (w : W), f = insert (Sum.inr (S, w)) (S.1.image Sum.inl)) ∨
      (∃ (S : ↥R.edges) (e : Finset W), e ∈ H.edges ∧
        f = e.image fun w ↦ Sum.inr (S, w)) := by
  simp only [coreExtension, mem_union, mem_biUnion, mem_univ, true_and, mem_image]
  constructor
  · rintro (⟨S, w, h⟩ | ⟨S, e, he, h⟩)
    · exact Or.inl ⟨S, w, h.symm⟩
    · exact Or.inr ⟨S, e, he, h.symm⟩
  · rintro (⟨S, w, rfl⟩ | ⟨S, e, he, rfl⟩)
    · exact Or.inl ⟨S, w, rfl⟩
    · exact Or.inr ⟨S, e, he, rfl⟩

/-- Every cone edge `S ∪ {w}` lies in `coreExtension hk R H`. -/
lemma coreExtension_cone_edge_mem {k : ℕ} (hk : 1 ≤ k) {U W : Type*} [DecidableEq U]
    [DecidableEq W] [Fintype W] (R : UniformHypergraph (k - 1) U) (H : UniformHypergraph k W)
    (S : ↥R.edges) (w : W) :
    insert (Sum.inr (S, w)) (S.1.image Sum.inl) ∈ (coreExtension hk R H).edges :=
  (mem_edges_coreExtension_iff hk).mpr (Or.inl ⟨S, w, rfl⟩)

/-- Every copy edge of `H` over `S : ↥R.edges` lies in `coreExtension hk R H`. -/
lemma coreExtension_copy_edge_mem {k : ℕ} (hk : 1 ≤ k) {U W : Type*} [DecidableEq U]
    [DecidableEq W] [Fintype W] (R : UniformHypergraph (k - 1) U) (H : UniformHypergraph k W)
    (S : ↥R.edges) {e : Finset W} (he : e ∈ H.edges) :
    (e.image fun w ↦ Sum.inr (S, w)) ∈ (coreExtension hk R H).edges :=
  (mem_edges_coreExtension_iff hk).mpr (Or.inr ⟨S, e, he, rfl⟩)

/-- **Colorability part of `Theorem thm: F(R,H)`**: if `2 ≤ k`, `2 ≤ r`, `R` is not `r`-colorable,
and `H` is not `(r - 1)`-colorable, then `coreExtension hk R H` is not `r`-colorable. -/
theorem coreExtension_not_isColorable {k r : ℕ} (hk : 2 ≤ k) (hr : 2 ≤ r) {U W : Type*}
    [DecidableEq U] [DecidableEq W] [Fintype W] {R : UniformHypergraph (k - 1) U}
    {H : UniformHypergraph k W} (hR : ¬ R.IsColorable r) (hH : ¬ H.IsColorable (r - 1)) :
    ¬ (coreExtension (by omega : 1 ≤ k) R H).IsColorable r := by
  intro hcol
  rcases isColorable_iff.mp hcol with ⟨c, hc⟩
  have hnot_core : ¬ ∀ S ∈ R.edges, ∃ u ∈ S, ∃ v ∈ S, c (Sum.inl u) ≠ c (Sum.inl v) := by
    intro hprop
    exact hR (isColorable_iff.mpr ⟨fun u ↦ c (Sum.inl u), hprop⟩)
  push Not at hnot_core
  rcases hnot_core with ⟨S, hSR, hmono⟩
  have hS_pos : 0 < #S := by rw [R.edge_card S hSR]; omega
  rcases card_pos.mp hS_pos with ⟨u₀, hu₀⟩
  let col₀ : Fin r := c (Sum.inl u₀)
  have hcone_ne : ∀ w : W, c (Sum.inr (⟨S, hSR⟩, w)) ≠ col₀ := by
    intro w hw
    rcases hc _ (coreExtension_cone_edge_mem (by omega : 1 ≤ k) R H ⟨S, hSR⟩ w) with
      ⟨x, hx, y, hy, hxy⟩
    have hx_eq : c x = col₀ := by
      rcases mem_insert.mp hx with rfl | hxS
      · exact hw
      · rcases mem_image.mp hxS with ⟨u, hu, rfl⟩
        exact hmono u hu u₀ hu₀
    have hy_eq : c y = col₀ := by
      rcases mem_insert.mp hy with rfl | hyS
      · exact hw
      · rcases mem_image.mp hyS with ⟨v, hv, rfl⟩
        exact hmono v hv u₀ hu₀
    exact hxy (hx_eq.trans hy_eq.symm)
  let dropCol₀ : Fin r → Fin (r - 1) := fun a ↦
    if h : a.val < col₀.val then ⟨a.val, by omega⟩ else ⟨a.val - 1, by omega⟩
  have hdrop_inj : ∀ {a b : Fin r}, a ≠ col₀ → b ≠ col₀ → dropCol₀ a = dropCol₀ b → a = b := by
    intro a b ha hb hEq
    dsimp only [dropCol₀] at hEq
    split_ifs at hEq with h1 h2 h2
    · exact Fin.ext (congrArg (Fin.val : Fin (r - 1) → ℕ) hEq)
    · have : a.val = b.val - 1 := congrArg (Fin.val : Fin (r - 1) → ℕ) hEq
      have : b.val ≠ col₀.val := fun h ↦ hb (Fin.ext h)
      omega
    · have : a.val - 1 = b.val := congrArg (Fin.val : Fin (r - 1) → ℕ) hEq
      have : a.val ≠ col₀.val := fun h ↦ ha (Fin.ext h)
      omega
    · have : a.val - 1 = b.val - 1 := congrArg (Fin.val : Fin (r - 1) → ℕ) hEq
      have : a.val ≠ col₀.val := fun h ↦ ha (Fin.ext h)
      have : b.val ≠ col₀.val := fun h ↦ hb (Fin.ext h)
      exact Fin.ext (by omega)
  refine hH (isColorable_iff.mpr ⟨fun w ↦ dropCol₀ (c (Sum.inr (⟨S, hSR⟩, w))), fun e heH ↦ ?_⟩)
  rcases hc _ (coreExtension_copy_edge_mem (by omega : 1 ≤ k) R H ⟨S, hSR⟩ heH) with
    ⟨x, hx, y, hy, hxy⟩
  rcases mem_image.mp hx with ⟨u, hu, rfl⟩
  rcases mem_image.mp hy with ⟨v, hv, rfl⟩
  refine ⟨u, hu, v, hv, fun hEq ↦ ?_⟩
  exact hxy (hdrop_inj (hcone_ne u) (hcone_ne v) hEq)

private def subHypergraph {k : ℕ} {V : Type*} [DecidableEq V] (G : UniformHypergraph k V)
    (A : Finset V) : UniformHypergraph k ↥A where
  edges := (G.induce A).edges.image (Finset.subtype (· ∈ A))
  edge_card _ he := by
    rcases mem_image.mp he with ⟨f, hf, rfl⟩
    rcases mem_induce_edges_iff.mp hf with ⟨hfG, hfA⟩
    have himg : (f.subtype (· ∈ A)).image Subtype.val = f := by
      ext x; simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hfA hx, hx⟩⟩
    rw [← card_image_of_injective _ Subtype.val_injective, himg]
    exact G.edge_card f hfG

private lemma mem_subHypergraph_edges_iff {k : ℕ} {V : Type*} [DecidableEq V]
    {G : UniformHypergraph k V} {A : Finset V} {e : Finset ↥A} :
    e ∈ (subHypergraph G A).edges ↔ e.image Subtype.val ∈ G.edges := by
  simp only [subHypergraph, mem_image, mem_induce_edges_iff]
  constructor
  · rintro ⟨f, ⟨hfG, hfA⟩, rfl⟩
    have himg : (f.subtype (· ∈ A)).image Subtype.val = f := by
      ext x; simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hfA hx, hx⟩⟩
    rwa [himg]
  · intro he
    refine ⟨e.image Subtype.val, ⟨he, fun v hv ↦ by
      rcases mem_image.mp hv with ⟨x, _, rfl⟩; exact x.2⟩, ?_⟩
    ext x; simp [mem_subtype, Subtype.val_injective.eq_iff]

private lemma codegree_subHypergraph {k : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph k V) (A : Finset V) (T : Finset ↥A) :
    (subHypergraph G A).codegree T = (G.induce A).codegree (T.image Subtype.val) := by
  rw [codegree_def, codegree_def]
  refine card_bij (fun e _ ↦ e.image Subtype.val) (fun e he ↦ ?_)
    (fun _ _ _ _ hEq ↦ image_injective Subtype.val_injective hEq) (fun f hf ↦ ?_)
  · rcases mem_filter.mp he with ⟨heS, hTe⟩
    refine mem_filter.mpr ⟨mem_induce_edges_iff.mpr ⟨mem_subHypergraph_edges_iff.mp heS, ?_⟩,
      image_subset_image hTe⟩
    intro v hv; rcases mem_image.mp hv with ⟨x, _, rfl⟩; exact x.2
  · rcases mem_filter.mp hf with ⟨hfI, hTf⟩
    rcases mem_induce_edges_iff.mp hfI with ⟨hfG, hfA⟩
    have himg : (f.subtype (· ∈ A)).image Subtype.val = f := by
      ext x; simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hfA hx, hx⟩⟩
    refine ⟨f.subtype (· ∈ A), mem_filter.mpr ⟨?_, ?_⟩, himg⟩
    · rw [mem_subHypergraph_edges_iff, himg]; exact hfG
    · intro x hx; rw [mem_subtype]; exact hTf (mem_image_of_mem Subtype.val hx)

/-- **Key neighborhood-embedding claim (`Claim claim:key`)**: if `r ≥ 2`, `k ≥ 3`,
`γ^+(H) = (r - 2)/(r - 1)`, and `G` is a sufficiently large `k`-graph with
`δ^+_{k-1}(G) ≥ ((r - 1)/r + ε)|V(G)|`, then for every `(k - 1)`-set `S` with positive
codegree in `G` and every `U` with `|U| ≤ (ε / 2)|V(G)|`, the induced subgraph `G[N_G(S) \ U]`
contains a copy of `H`. -/
lemma claim_key {r k : ℕ} (hr : 2 ≤ r) (hk : 3 ≤ k) {W : Type*} [Fintype W]
    {H : UniformHypergraph k W}
    (hH_dens : singleMinPosCodegreeTuranDensity H = ((r : ℝ) - 2) / ((r : ℝ) - 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : UniformHypergraph k V),
      n₀ ≤ Fintype.card V →
      (((r : ℝ) - 1) / (r : ℝ) + ε) * (Fintype.card V : ℝ) ≤ (G.minPosCodegree : ℝ) →
      ∀ (S U : Finset V), #S = k - 1 → 1 ≤ G.codegree S →
      (#U : ℝ) ≤ (ε / 2) * (Fintype.card V : ℝ) →
      ∃ f : W → V, H.IsEmbed G f ∧ ∀ w : W, f w ∈ G.neighborhood S \ U := by
  obtain ⟨n₁, hn₁⟩ := eventually_embeds_of_minPosCodegree_ge H (by positivity : 0 < ε / 2)
  refine ⟨max 1 (2 * n₁), fun {V} _ _ G hnV hGmin S U hScard hSpos hUle ↦ ?_⟩
  let N : ℝ := (Fintype.card V : ℝ)
  have hN_pos : 0 < N := by dsimp only [N]; exact_mod_cast (by omega : 0 < Fintype.card V)
  have hGpos : 0 < G.minPosCodegree := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hcoeff : 0 < ((r : ℝ) - 1) / (r : ℝ) + ε := by positivity
    have : 0 < (G.minPosCodegree : ℝ) := (mul_pos hcoeff hN_pos).trans_le hGmin
    exact_mod_cast this
  have hGne : G.edges.Nonempty := minPosCodegree_pos_iff.mp hGpos
  have hG_lt_N : (G.minPosCodegree : ℝ) < N := by
    have hle := G.minPosCodegree_le_card (by omega : 1 ≤ k)
    have hle_real : (G.minPosCodegree : ℝ) ≤ ((Fintype.card V - (k - 1) : ℕ) : ℝ) := by
      exact_mod_cast hle
    have hk_le : k - 1 ≤ Fintype.card V := by
      rcases hGne with ⟨e, he⟩
      have : #e ≤ Fintype.card V := card_le_univ e
      rw [G.edge_card e he] at this; omega
    rw [Nat.cast_sub hk_le] at hle_real
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    dsimp only [N]; linarith
  have hε_lt : ε < 1 / (r : ℝ) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have h1 : ((r : ℝ) - 1) / (r : ℝ) + ε < 1 := by
      nlinarith [hGmin.trans_lt hG_lt_N]
    have h2 : ((r : ℝ) - 1) / (r : ℝ) + 1 / (r : ℝ) = 1 := by field_simp [hr_pos.ne']; ring
    linarith
  let A : Finset V := G.neighborhood S \ U
  let G' := subHypergraph G A
  have hNS_ge : (((r : ℝ) - 1) / (r : ℝ) + ε) * N ≤ (#(G.neighborhood S) : ℝ) := by
    rw [G.card_neighborhood_eq_codegree (by omega) hScard]
    exact hGmin.trans (by exact_mod_cast G.minPosCodegree_le_codegree hScard hSpos)
  have hA_ge : (((r : ℝ) - 1) / (r : ℝ) + ε / 2) * N ≤ (#A : ℝ) := by
    have h1 : #(G.neighborhood S) ≤ #A + #U := by
      have : G.neighborhood S ⊆ A ∪ U := by
        dsimp only [A]
        rw [sdiff_union_self_eq_union]
        exact subset_union_left
      exact (card_le_card this).trans (card_union_le _ _)
    have h1_real : (#(G.neighborhood S) : ℝ) ≤ (#A : ℝ) + (#U : ℝ) := by exact_mod_cast h1
    linarith
  have hA_le_N : (#A : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast card_le_univ A
  have hG'ne : G'.edges.Nonempty := by
    by_contra hnot_ne
    have hnot_ex : ¬ ∃ e ∈ G.edges, e ⊆ A := by
      rintro ⟨e, heG, heA⟩
      refine hnot_ne ⟨e.subtype (· ∈ A), ?_⟩
      rw [mem_subHypergraph_edges_iff]
      have himg : (e.subtype (· ∈ A)).image Subtype.val = e := by
        ext x; simp only [mem_image, mem_subtype, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨heA hx, hx⟩⟩
      rwa [himg]
    rcases Finset.exists_mem_eq_sup' hGne (fun e : Finset V ↦ #(e ∩ A)) with ⟨e₀, he₀G, he₀sup⟩
    have he₀max : ∀ e ∈ G.edges, #(e ∩ A) ≤ #(e₀ ∩ A) := fun e he ↦
      he₀sup ▸ Finset.le_sup' (fun e ↦ #(e ∩ A)) he
    have he₀_not_sub : ¬ e₀ ⊆ A := fun hsub ↦ hnot_ex ⟨e₀, he₀G, hsub⟩
    rcases Finset.not_subset.mp he₀_not_sub with ⟨x, hxe₀, hxA⟩
    let T := e₀.erase x
    have hT_card : #T = k - 1 := by rw [card_erase_of_mem hxe₀, G.edge_card e₀ he₀G]
    have hT_pos : 1 ≤ G.codegree T := by
      rw [codegree_def]
      exact card_pos.mpr ⟨e₀, mem_filter.mpr ⟨he₀G, erase_subset x e₀⟩⟩
    have hNT_ge : (((r : ℝ) - 1) / (r : ℝ) + ε) * N ≤ (#(G.neighborhood T) : ℝ) := by
      rw [G.card_neighborhood_eq_codegree (by omega) hT_card]
      exact hGmin.trans (by exact_mod_cast G.minPosCodegree_le_codegree hT_card hT_pos)
    have hN_sub_A : (#(univ \ A : Finset V) : ℝ) < (#(G.neighborhood T) : ℝ) := by
      have hcard_sdiff : (#(univ \ A : Finset V) : ℝ) = N - (#A : ℝ) := by
        dsimp only [N]
        rw [card_sdiff_of_subset (subset_univ A), card_univ,
          Nat.cast_sub (by exact_mod_cast card_le_univ A)]
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      have hhalf : 1 / 2 ≤ ((r : ℝ) - 1) / (r : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hr_pos]; linarith
      nlinarith
    have hcard_lt : #(univ \ A : Finset V) < #(G.neighborhood T) := by exact_mod_cast hN_sub_A
    have hnot_sub : ¬ G.neighborhood T ⊆ univ \ A := fun hsub ↦
      Nat.not_lt.mpr (card_le_card hsub) hcard_lt
    rcases Finset.not_subset.mp hnot_sub with ⟨v, hvN, hv_not⟩
    have hvA : v ∈ A := by
      by_contra hv_nA
      exact hv_not (mem_sdiff.mpr ⟨mem_univ v, hv_nA⟩)
    have hv_mem := (G.mem_neighborhood_iff_insert (by omega) hT_card).mp hvN
    have hvT : v ∉ T := hv_mem.1
    have hv_edge : insert v T ∈ G.edges := hv_mem.2
    have hTA : T ∩ A = e₀ ∩ A := by
      ext y
      simp only [T, mem_inter, mem_erase]
      refine ⟨fun ⟨hy, hyA⟩ ↦ ⟨hy.2, hyA⟩, fun ⟨hy, hyA⟩ ↦ ⟨⟨fun hEq ↦ hxA (hEq ▸ hyA), hy⟩, hyA⟩⟩
    have hv_not_eA : v ∉ e₀ ∩ A := fun hv_in ↦ hvT (mem_inter.mp (hTA.symm ▸ hv_in)).1
    have hinter_gt : #(e₀ ∩ A) < #((insert v T) ∩ A) := by
      have hins : (insert v T) ∩ A = insert v (T ∩ A) := by
        ext y; simp only [mem_inter, mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl fun hT ↦ Or.inr ⟨hT, h2⟩,
          fun h ↦ h.elim (fun hy ↦ ⟨Or.inl hy, hy ▸ hvA⟩) fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
      rw [hins, hTA, card_insert_of_notMem hv_not_eA]
      omega
    have hcontr := he₀max (insert v T) hv_edge
    omega
  have hG'min : (((r : ℝ) - 2) / ((r : ℝ) - 1) + ε / 2) * (Fintype.card ↥A : ℝ) ≤
      (G'.minPosCodegree : ℝ) := by
    have hcardA_eq : (Fintype.card ↥A : ℝ) = (#A : ℝ) := by rw [Fintype.card_coe]
    rw [hcardA_eq]
    have hnat : Nat.ceil ((((r : ℝ) - 2) / ((r : ℝ) - 1) + ε / 2) * (#A : ℝ)) ≤
        G'.minPosCodegree :=
      (le_minPosCodegree_iff_of_nonempty hG'ne).mpr fun T hT hTpos ↦ by
        have hTcard' : #(T.image Subtype.val) = k - 1 :=
          (card_image_of_injective _ Subtype.val_injective).trans hT
        have hTA : T.image Subtype.val ⊆ A := fun v hv ↦ by
          rcases mem_image.mp hv with ⟨x, _, rfl⟩; exact x.2
        have hGTpos : 1 ≤ G.codegree (T.image Subtype.val) := by
          rw [codegree_subHypergraph, codegree_def] at hTpos
          rw [codegree_def]
          exact hTpos.trans (card_le_card (filter_subset_filter _
            fun e he ↦ (mem_induce_edges_iff.mp he).1))
        have hNG_ge : (((r : ℝ) - 1) / (r : ℝ) + ε) * N ≤
            (#(G.neighborhood (T.image Subtype.val)) : ℝ) := by
          rw [G.card_neighborhood_eq_codegree (by omega) hTcard']
          exact hGmin.trans (by exact_mod_cast G.minPosCodegree_le_codegree hTcard' hGTpos)
        have hcodeg_eq : G'.codegree T = #((G.neighborhood (T.image Subtype.val)) ∩ A) := by
          rw [codegree_subHypergraph,
            ← (G.induce A).card_neighborhood_eq_codegree (by omega) hTcard',
            G.neighborhood_induce (by omega) hTcard' hTA]
        have hinter_lb : (#(G.neighborhood (T.image Subtype.val)) : ℝ) - N + (#A : ℝ) ≤
            (#((G.neighborhood (T.image Subtype.val)) ∩ A) : ℝ) := by
          have hsub_u : (G.neighborhood (T.image Subtype.val)) ∪ A ⊆ univ := subset_univ _
          have hcard_u := card_union_add_card_inter (G.neighborhood (T.image Subtype.val)) A
          have hle_N : #((G.neighborhood (T.image Subtype.val)) ∪ A) ≤ Fintype.card V :=
            (card_le_card hsub_u).trans_eq (card_univ)
          have h1 : (#((G.neighborhood (T.image Subtype.val)) ∪ A) : ℝ) ≤ N := by
            dsimp only [N]; exact_mod_cast hle_N
          have h2 : (#((G.neighborhood (T.image Subtype.val)) ∪ A) : ℝ) +
              (#((G.neighborhood (T.image Subtype.val)) ∩ A) : ℝ) =
              (#(G.neighborhood (T.image Subtype.val)) : ℝ) + (#A : ℝ) := by exact_mod_cast hcard_u
          linarith
        have hr_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have hrm1_pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
        have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
        have hpoly : (1 / (r : ℝ) - ε) * N ≤ (1 / ((r : ℝ) - 1) - ε / 2) * (#A : ℝ) := by
          have hc1 : 0 < 1 / ((r : ℝ) - 1) - ε / 2 := by
            have hhalf_eq : (1 / (r : ℝ)) / 2 = 1 / (2 * (r : ℝ)) := by ring
            have : ε / 2 < 1 / (2 * (r : ℝ)) := by linarith
            have : 1 / (2 * (r : ℝ)) < 1 / ((r : ℝ) - 1) := by
              rw [div_lt_div_iff₀ (by positivity) hrm1_pos]; nlinarith
            linarith
          have hstep1 : (1 / (r : ℝ) - ε) * N ≤
              (1 / ((r : ℝ) - 1) - ε / 2) * ((((r : ℝ) - 1) / (r : ℝ) + ε / 2) * N) := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ hN_pos.le
            rw [← sub_nonneg]
            have heq : (1 / ((r : ℝ) - 1) - ε / 2) * (((r : ℝ) - 1) / (r : ℝ) + ε / 2) -
                (1 / (r : ℝ) - ε) =
                ε * (2 * (r : ℝ) ^ 2 + 2 * (r : ℝ) - 2 - ε * (r : ℝ) ^ 2 + ε * (r : ℝ)) /
                  (4 * (r : ℝ) * ((r : ℝ) - 1)) := by
              field_simp [hr_pos.ne', hrm1_pos.ne']; ring
            rw [heq]
            have hεr2 : ε * (r : ℝ) ^ 2 < (r : ℝ) := by
              calc ε * (r : ℝ) ^ 2 < (1 / (r : ℝ)) * (r : ℝ) ^ 2 :=
                    mul_lt_mul_of_pos_right hε_lt (by positivity)
                _ = (r : ℝ) := by field_simp [hr_pos.ne']
            have hnum : 0 ≤ ε * (2 * (r : ℝ) ^ 2 + 2 * (r : ℝ) - 2 - ε * (r : ℝ) ^ 2 +
                ε * (r : ℝ)) := by
              refine mul_nonneg hε.le ?_
              have hεr : 0 < ε * (r : ℝ) := mul_pos hε hr_pos
              nlinarith
            exact div_nonneg hnum (by positivity)
          exact hstep1.trans (mul_le_mul_of_nonneg_left hA_ge hc1.le)
        have harith : (((r : ℝ) - 2) / ((r : ℝ) - 1) + ε / 2) * (#A : ℝ) ≤
            (((r : ℝ) - 1) / (r : ℝ) + ε) * N - N + (#A : ℝ) := by
          have hid1 : 1 - ((r : ℝ) - 2) / ((r : ℝ) - 1) = 1 / ((r : ℝ) - 1) := by
            field_simp [hrm1_pos.ne']; ring
          have hid2 : 1 - ((r : ℝ) - 1) / (r : ℝ) = 1 / (r : ℝ) := by
            field_simp [hr_pos.ne']; ring
          nlinarith
        rw [hcodeg_eq]
        exact Nat.ceil_le.mpr (harith.trans (by linarith))
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  have hA_card_ge : n₁ ≤ Fintype.card ↥A := by
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hhalf : (1 / 2 : ℝ) * N ≤ (#A : ℝ) := by
      have : 1 / 2 ≤ ((r : ℝ) - 1) / (r : ℝ) + ε / 2 := by
        have : 1 / 2 ≤ ((r : ℝ) - 1) / (r : ℝ) := by
          rw [div_le_div_iff₀ (by norm_num) hr_pos]; linarith
        linarith
      exact (mul_le_mul_of_nonneg_right this hN_pos.le).trans hA_ge
    have hn₁_le : (n₁ : ℝ) ≤ (1 / 2 : ℝ) * N := by
      have h2n : 2 * n₁ ≤ Fintype.card V := (le_max_right 1 (2 * n₁)).trans hnV
      have : 2 * (n₁ : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast h2n
      linarith
    have : (n₁ : ℝ) ≤ (Fintype.card ↥A : ℝ) := by rw [Fintype.card_coe]; exact hn₁_le.trans hhalf
    exact_mod_cast this
  rw [hH_dens] at hn₁
  obtain ⟨g, hg⟩ := embeds_iff.mp (hn₁ G' hA_card_ge hG'min)
  rcases isEmbed_iff.mp hg with ⟨hginj, hghom⟩
  refine ⟨fun w ↦ (g w).1, isEmbed_iff.mpr ⟨Subtype.val_injective.comp hginj,
    isHom_iff.mpr fun e heH ↦ ?_⟩, fun w ↦ (g w).2⟩
  have himg_eq : e.image (fun w ↦ (g w).1) = (e.image g).image Subtype.val := by
    ext x; simp
  rw [himg_eq, ← mem_subHypergraph_edges_iff]
  exact (isHom_iff.mp hghom) e heH

/-- **Core-extension positive codegree theorem (`Theorem thm: F(R,H)`)**: for `r ≥ 2` and
`k ≥ 3`, if `R` is a `(k - 1)`-graph not `r`-colorable with `γ^+(R) = (r - 1)/r` and `H` is a
`k`-graph not `(r - 1)`-colorable with `γ^+(H) = (r - 2)/(r - 1)`, then `F(R, H)` is not
`r`-colorable and satisfies `γ^+(F(R, H)) = (r - 1) / r`. -/
theorem coreExtension_gammaPlus_eq {r k : ℕ} (hr : 2 ≤ r) (hk : 3 ≤ k) {U W : Type*}
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {R : UniformHypergraph (k - 1) U} {H : UniformHypergraph k W}
    (hR_col : ¬ R.IsColorable r) (hH_col : ¬ H.IsColorable (r - 1))
    (hR_dens : singleMinPosCodegreeTuranDensity R = ((r : ℝ) - 1) / (r : ℝ))
    (hH_dens : singleMinPosCodegreeTuranDensity H = ((r : ℝ) - 2) / ((r : ℝ) - 1)) :
    ¬ (coreExtension (by omega : 1 ≤ k) R H).IsColorable r ∧
      singleMinPosCodegreeTuranDensity (coreExtension (by omega : 1 ≤ k) R H) =
        ((r : ℝ) - 1) / (r : ℝ) := by
  have hnot_col := coreExtension_not_isColorable (by omega : 2 ≤ k) hr hR_col hH_col
  refine ⟨hnot_col, le_antisymm ?_ (ob_kz_pos (by omega : 2 ≤ k) (by omega : 1 ≤ r) hnot_col)⟩
  let F := coreExtension (by omega : 1 ≤ k) R H
  rw [singleMinPosCodegreeTuranDensity_def]
  refine minPosCodegreeTuranDensity_le_of_threshold (by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    exact div_nonneg (by linarith) (by positivity)) fun ε hε ↦ ?_
  obtain ⟨n₀_key, hn₀_key⟩ := claim_key hr hk hH_dens hε
  obtain ⟨n₀_R, hn₀_R⟩ := eventually_embeds_of_minPosCodegree_ge R hε
  let M : ℕ := Fintype.card U + #R.edges * Fintype.card W
  let n₀_avoid : ℕ := Nat.ceil ((2 * (M : ℝ)) / ε) + 1
  filter_upwards [eventually_ge_atTop (max (max n₀_key n₀_R) n₀_avoid)] with n hn G hGfree
  have hnot_emb : ¬ F.Embeds G := isFree_singletonFamily_iff.mp hGfree
  by_contra hnot_lt
  have hGmin : (((r : ℝ) - 1) / (r : ℝ) + ε) * (Fintype.card (Fin n) : ℝ) ≤
      (G.minPosCodegree : ℝ) := by
    simpa [Fintype.card_fin] using not_lt.mp hnot_lt
  have hsh_min : (((r : ℝ) - 1) / (r : ℝ) + ε) * (Fintype.card (Fin n) : ℝ) ≤
      (G.shadowHypergraph.minPosCodegree : ℝ) :=
    hGmin.trans (by exact_mod_cast G.minPosCodegree_le_minPosCodegree_shadowHypergraph (by omega))
  have hn_R : n₀_R ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hn_key : n₀_key ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin]; exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  rw [hR_dens] at hn₀_R
  obtain ⟨φ, hφ⟩ := embeds_iff.mp (hn₀_R G.shadowHypergraph hn_R hsh_min)
  rcases isEmbed_iff.mp hφ with ⟨hφ_inj, hφ_hom⟩
  have hbuild : ∀ s : Finset ↥R.edges, ∃ ψ : ∀ S ∈ s, W → Fin n,
      (∀ (S : ↥R.edges) (hS : S ∈ s),
        H.IsEmbed G (ψ S hS) ∧ ∀ w : W, ψ S hS w ∈ G.neighborhood (S.1.image φ)) ∧
      (∀ (S : ↥R.edges) (hS : S ∈ s) (w : W) (u : U), ψ S hS w ≠ φ u) ∧
      (∀ (S₁ : ↥R.edges) (hS₁ : S₁ ∈ s) (S₂ : ↥R.edges) (hS₂ : S₂ ∈ s) (w₁ w₂ : W),
        ψ S₁ hS₁ w₁ = ψ S₂ hS₂ w₂ → S₁ = S₂ ∧ w₁ = w₂) := by
    intro s
    induction s using Finset.induction with
    | empty =>
        refine ⟨fun _ h ↦ False.elim (notMem_empty _ h), fun _ h ↦ False.elim (notMem_empty _ h),
          fun _ h ↦ False.elim (notMem_empty _ h), fun _ h ↦ False.elim (notMem_empty _ h)⟩
    | @insert S s hS_not ih =>
        rcases ih with ⟨ψ, hψ_emb, hψ_U, hψ_disj⟩
        let U_avoid : Finset (Fin n) :=
          (univ : Finset U).image φ ∪ s.attach.biUnion fun T ↦ (univ : Finset W).image (ψ T.1 T.2)
        have hU_card : #U_avoid ≤ M := by
          calc #U_avoid
              ≤ #((univ : Finset U).image φ) +
                  #(s.attach.biUnion fun T ↦ (univ : Finset W).image (ψ T.1 T.2)) :=
                  card_union_le _ _
            _ ≤ Fintype.card U +
                  ∑ _T ∈ s.attach, Fintype.card W := Nat.add_le_add
                    ((card_image_le).trans_eq (card_univ))
                    (card_biUnion_le.trans (sum_le_sum fun _ _ ↦
                      (card_image_le).trans_eq card_univ))
            _ = Fintype.card U + #s * Fintype.card W := by
                  rw [sum_const, card_attach, smul_eq_mul]
            _ ≤ Fintype.card U + #R.edges * Fintype.card W := by
                  refine Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _
                  have := card_le_univ s
                  simpa using this
        have hU_real : (#U_avoid : ℝ) ≤ (ε / 2) * (Fintype.card (Fin n) : ℝ) := by
          have h1 : (n₀_avoid : ℝ) ≤ (Fintype.card (Fin n) : ℝ) := by
            rw [Fintype.card_fin]; exact_mod_cast (le_max_right _ _).trans hn
          have h2 : (2 * (M : ℝ)) / ε ≤ (n₀_avoid : ℝ) := by
            dsimp only [n₀_avoid]
            exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
          have h3 : (M : ℝ) ≤ (ε / 2) * (Fintype.card (Fin n) : ℝ) := by
            have := (div_le_iff₀ hε).mp (h2.trans h1)
            linarith
          exact (by exact_mod_cast hU_card : (#U_avoid : ℝ) ≤ (M : ℝ)).trans h3
        have hS_img_card : #(S.1.image φ) = k - 1 := by
          rw [card_image_of_injective _ hφ_inj, R.edge_card S.1 S.2]
        have hS_img_pos : 1 ≤ G.codegree (S.1.image φ) := by
          have hedge_sh : S.1.image φ ∈ G.shadowHypergraph.edges := (isHom_iff.mp hφ_hom) S.1 S.2
          rcases (mem_shadowHypergraph_edges_iff (by omega : 1 ≤ k)).mp hedge_sh with
            ⟨_, e, heG, hSe⟩
          rw [codegree_def]
          exact card_pos.mpr ⟨e, mem_filter.mpr ⟨heG, hSe⟩⟩
        obtain ⟨g, hg_emb, hg_mem⟩ :=
          hn₀_key G hn_key hGmin (S.1.image φ) U_avoid hS_img_card hS_img_pos hU_real
        let ψ' : ∀ T ∈ insert S s, W → Fin n := fun T hT ↦
          if hEq : T = S then g else ψ T ((mem_insert.mp hT).resolve_left hEq)
        have hψ'_S : ∀ w : W, ψ' S (mem_insert_self S s) w = g w := fun w ↦ by
          simp only [ψ', ↓reduceDIte]
        have hψ'_s : ∀ (T : ↥R.edges) (hT : T ∈ s) (w : W),
            ψ' T (mem_insert_of_mem hT) w = ψ T hT w := fun T hT w ↦ by
          have hne : T ≠ S := fun hEq ↦ hS_not (hEq ▸ hT)
          simp only [ψ', hne, ↓reduceDIte]
        refine ⟨ψ', fun T hT ↦ ?_, fun T hT w u ↦ ?_, fun T₁ hT₁ T₂ hT₂ w₁ w₂ hEq ↦ ?_⟩
        · by_cases hTS : T = S
          · subst hTS; simp only [ψ', ↓reduceDIte]
            exact ⟨hg_emb, fun w ↦ (mem_sdiff.mp (hg_mem w)).1⟩
          · have hTs := (mem_insert.mp hT).resolve_left hTS
            simpa only [ψ', hTS, ↓reduceDIte] using hψ_emb T hTs
        · by_cases hTS : T = S
          · subst hTS; simp only [ψ', ↓reduceDIte]
            intro hcontr
            exact (mem_sdiff.mp (hg_mem w)).2
              (mem_union_left _ (mem_image.mpr ⟨u, mem_univ u, hcontr.symm⟩))
          · have hTs := (mem_insert.mp hT).resolve_left hTS
            simpa only [ψ', hTS, ↓reduceDIte] using hψ_U T hTs w u
        · by_cases h1 : T₁ = S <;> by_cases h2 : T₂ = S
          · subst h1; subst h2; simp only [ψ', ↓reduceDIte] at hEq
            exact ⟨rfl, (isEmbed_iff.mp hg_emb).1 hEq⟩
          · subst h1
            have hT₂s := (mem_insert.mp hT₂).resolve_left h2
            simp only [ψ', h2, ↓reduceDIte] at hEq
            exact False.elim ((mem_sdiff.mp (hg_mem w₁)).2 (mem_union_right _
              (mem_biUnion.mpr ⟨⟨T₂, hT₂s⟩, mem_attach _ _,
                mem_image.mpr ⟨w₂, mem_univ w₂, hEq.symm⟩⟩)))
          · subst h2
            have hT₁s := (mem_insert.mp hT₁).resolve_left h1
            simp only [ψ', h1, ↓reduceDIte] at hEq
            exact False.elim ((mem_sdiff.mp (hg_mem w₂)).2 (mem_union_right _
              (mem_biUnion.mpr ⟨⟨T₁, hT₁s⟩, mem_attach _ _,
                mem_image.mpr ⟨w₁, mem_univ w₁, hEq⟩⟩)))
          · have hT₁s := (mem_insert.mp hT₁).resolve_left h1
            have hT₂s := (mem_insert.mp hT₂).resolve_left h2
            simp only [ψ', h1, h2, ↓reduceDIte] at hEq
            exact hψ_disj T₁ hT₁s T₂ hT₂s w₁ w₂ hEq
  rcases hbuild univ with ⟨ψ, hψ_emb, hψ_U, hψ_disj⟩
  let f : U ⊕ (↥R.edges × W) → Fin n := Sum.elim φ fun p ↦ ψ p.1 (mem_univ p.1) p.2
  refine hnot_emb (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨?_, isHom_iff.mpr fun e he ↦ ?_⟩⟩)
  · rintro (u₁ | ⟨S₁, w₁⟩) (u₂ | ⟨S₂, w₂⟩) hEq
    · exact congrArg Sum.inl (hφ_inj hEq)
    · exact False.elim (hψ_U S₂ (mem_univ S₂) w₂ u₁ hEq.symm)
    · exact False.elim (hψ_U S₁ (mem_univ S₁) w₁ u₂ hEq)
    · rcases hψ_disj S₁ (mem_univ S₁) S₂ (mem_univ S₂) w₁ w₂ hEq with ⟨rfl, rfl⟩
      rfl
  · rcases (mem_edges_coreExtension_iff (by omega : 1 ≤ k)).mp he with
      ⟨S, w, rfl⟩ | ⟨S, e', he', rfl⟩
    · have himg : (insert (Sum.inr (S, w)) (S.1.image Sum.inl)).image f =
          insert (ψ S (mem_univ S) w) (S.1.image φ) := by
        ext v; simp [f]
      rw [himg]
      have hScard : #(S.1.image φ) = k - 1 := by
        rw [card_image_of_injective _ hφ_inj, R.edge_card S.1 S.2]
      exact ((G.mem_neighborhood_iff_insert (by omega) hScard).mp
        ((hψ_emb S (mem_univ S)).2 w)).2
    · have himg : (e'.image fun w ↦ Sum.inr (S, w)).image f =
          e'.image (ψ S (mem_univ S)) := by
        ext v; simp [f]
      rw [himg]
      exact (isHom_iff.mp (isEmbed_iff.mp (hψ_emb S (mem_univ S)).1).2) e' he'

end Papers.arxiv_2606_20494
