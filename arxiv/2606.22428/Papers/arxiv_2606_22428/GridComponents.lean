module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandra Tepeh, "On $k$-limited
   domination: complexity and Cartesian products", arXiv:2606.22428 (v2),
   https://arxiv.org/abs/2606.22428v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Limited
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Subgrid Structure of Outside Components in Grid Graphs

Formalization under standard Lean axioms of Lemma 8 of Aleksandra
Tepeh, *On $k$-limited domination: complexity and Cartesian products*
(`k-limited-CP-1102026.tex`, `arXiv:2606.22428v2`):
for every $1$-limited dominating set $D$ of the grid graph $G_{m,n} = P_m \square P_n$, every
connected component $Q$ of the subgraph $H$ induced by $V(G_{m,n}) \setminus D$ is a subgrid
$I \times J$ whose shorter side satisfies $\min\{|I|, |J|\} \le 2$.

## Main declarations

- `Papers.arxiv_2606_22428.mem_of_mem_induce_component_adj_notMem`: any vertex outside a
  connected component `Q` of `G.induce Dᶜ` that is adjacent in `G` to a vertex of `Q` lies in `D`.
- `Papers.arxiv_2606_22428.lemma_grid_components`: every connected component `Q` of
  `(pathGraph m □ pathGraph n).induce Dᶜ` has vertex set `Icc a₁ b₁ ×ˢ Icc a₂ b₂` with
  `a₁ ≤ b₁`, `a₂ ≤ b₂`, and `min (Finset.Icc a₁ b₁).card (Finset.Icc a₂ b₂).card ≤ 2`.

## Source correspondence

`k-limited-CP-1102026.tex` (`arXiv:2606.22428v2`, Section 4.3,
lines 780–844):
- Lemma 8 (`\label{grid-components}`, lines 799–844):
  `Papers.arxiv_2606_22428.lemma_grid_components` (with component boundary helper
  `Papers.arxiv_2606_22428.mem_of_mem_induce_component_adj_notMem`).
-/

public section

namespace Papers.arxiv_2606_22428

open SimpleGraph

/-! ### 1. Component Boundary and Interval Helpers -/

section Helpers

/-- Any vertex outside a connected component `Q` of `G.induce Dᶜ` that is adjacent in `G` to a
vertex of `Q` belongs to `D`. -/
theorem mem_of_mem_induce_component_adj_notMem {V : Type*} {G : SimpleGraph V} {D : Set V}
    {Q : (G.induce Dᶜ).ConnectedComponent} {x y : V}
    (hx : x ∈ Subtype.val '' Q.supp) (hy : y ∉ Subtype.val '' Q.supp) (hadj : G.Adj x y) :
    y ∈ D := by
  by_contra hyD
  obtain ⟨qx, hqx, rfl⟩ := hx
  have hadj_ind : (G.induce Dᶜ).Adj qx ⟨y, hyD⟩ := hadj
  have hqy : ⟨y, hyD⟩ ∈ Q.supp :=
    (ConnectedComponent.mem_supp_congr_adj Q hadj_ind).mp hqx
  exact hy ⟨⟨y, hyD⟩, hqy, rfl⟩

private lemma exists_boundary_adj_of_component {V : Type*} {G : SimpleGraph V} {D : Set V}
    {Q : (G.induce Dᶜ).ConnectedComponent} {A : Set V}
    {x₀ y₀ : V} (hx₀ : x₀ ∈ Subtype.val '' Q.supp ∩ A)
    (hy₀ : y₀ ∈ Subtype.val '' Q.supp \ A) :
    ∃ x ∈ Subtype.val '' Q.supp ∩ A, ∃ y ∈ Subtype.val '' Q.supp \ A, G.Adj x y := by
  obtain ⟨qx, hqx, rfl⟩ := hx₀.1
  obtain ⟨qy, hqy, rfl⟩ := hy₀.1
  have hreach : (G.induce Dᶜ).Reachable qx qy := by
    rw [← ConnectedComponent.eq]
    rw [ConnectedComponent.mem_supp_iff] at hqx hqy
    exact hqx.trans hqy.symm
  obtain ⟨w⟩ := hreach
  obtain ⟨d, hd, hd1, hd2⟩ := w.exists_boundary_dart {z : ↥Dᶜ | z.1 ∈ A} hx₀.2 hy₀.2
  have hfst : d.fst ∈ Q.supp := by
    rw [ConnectedComponent.mem_supp_iff] at hqx ⊢
    have hr : (G.induce Dᶜ).Reachable qx d.fst :=
      Walk.reachable_of_mem_support w.start_mem_support (w.dart_fst_mem_support_of_mem_darts hd)
    exact (ConnectedComponent.sound hr).symm.trans hqx
  have hsnd : d.snd ∈ Q.supp := by
    rw [ConnectedComponent.mem_supp_iff] at hqx ⊢
    have hr : (G.induce Dᶜ).Reachable qx d.snd :=
      Walk.reachable_of_mem_support w.start_mem_support (w.dart_snd_mem_support_of_mem_darts hd)
    exact (ConnectedComponent.sound hr).symm.trans hqx
  exact ⟨d.fst.1, ⟨⟨d.fst, hfst, rfl⟩, hd1⟩, d.snd.1, ⟨⟨d.snd, hsnd, rfl⟩, hd2⟩, d.adj⟩

private lemma not_two_nonMem_neighbors_set {V : Type*} {G : SimpleGraph V} {D : Set V}
    (hD : G.IsKLimitedDominatingSet 1 D) {u v₁ v₂ : V} (hu : u ∈ D)
    (hv₁ : v₁ ∉ D) (hv₂ : v₂ ∉ D) (hadj₁ : G.Adj u v₁) (hadj₂ : G.Adj u v₂) :
    v₁ = v₂ := by
  have hlim : (G.neighborSet u \ D).encard ≤ 1 := by
    simpa using ((isKLimitedDominatingSet_iff G 1 D).mp hD).2 u hu
  exact Set.encard_le_one_iff.mp hlim v₁ v₂ ⟨hadj₁, hv₁⟩ ⟨hadj₂, hv₂⟩

private lemma exists_adj_boundary_in_Icc {n : ℕ} {a b j₀ l : Fin n}
    (hj₀ : j₀ ∈ Finset.Icc a b) (hl : l ∈ Finset.Icc a b)
    (P : Fin n → Prop) (hPj₀ : P j₀) (hPl : ¬ P l) :
    ∃ k l' : Fin n,
      k ∈ Finset.Icc a b ∧ l' ∈ Finset.Icc a b ∧ (pathGraph n).Adj k l' ∧ P k ∧ ¬ P l' := by
  classical
  have ha_j₀ : a ≤ j₀ := (Finset.mem_Icc.mp hj₀).1
  have hj₀_b : j₀ ≤ b := (Finset.mem_Icc.mp hj₀).2
  have ha_l : a ≤ l := (Finset.mem_Icc.mp hl).1
  have hl_b : l ≤ b := (Finset.mem_Icc.mp hl).2
  rcases le_or_gt j₀ l with hjl | hlj
  · let T : Finset (Fin n) := (Finset.Icc j₀ l).filter fun r ↦ ¬ P r
    have hlT : l ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hjl, le_rfl⟩, hPl⟩
    let l' := T.min' ⟨l, hlT⟩
    have hl'T : l' ∈ T := Finset.min'_mem T ⟨l, hlT⟩
    have hl'Icc : l' ∈ Finset.Icc j₀ l := (Finset.mem_filter.mp hl'T).1
    have hPl' : ¬ P l' := (Finset.mem_filter.mp hl'T).2
    have hj₀_l' : j₀ ≤ l' := (Finset.mem_Icc.mp hl'Icc).1
    have hl'_l : l' ≤ l := (Finset.mem_Icc.mp hl'Icc).2
    have hlt : j₀.1 < l'.1 := by
      have hne : j₀ ≠ l' := fun heq ↦ hPl' (heq ▸ hPj₀)
      exact lt_of_le_of_ne (Fin.le_def.mp hj₀_l') (fun h ↦ hne (Fin.ext h))
    let k : Fin n := ⟨l'.1 - 1, by omega⟩
    have hk_Icc_jl : k ∈ Finset.Icc j₀ l := by
      rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]
      dsimp [k]
      have := Fin.le_def.mp hl'_l
      omega
    have hk_not_T : k ∉ T := fun hkT ↦ by
      have hmin : l' ≤ k := Finset.min'_le T k hkT
      have := Fin.le_def.mp hmin
      dsimp [k] at this
      omega
    have hPk : P k := by
      by_contra hnPk
      exact hk_not_T (Finset.mem_filter.mpr ⟨hk_Icc_jl, hnPk⟩)
    refine ⟨k, l', ?_, ?_, pathGraph_adj.mpr (Or.inl (by dsimp [k]; omega)), hPk, hPl'⟩
    · rw [Finset.mem_Icc]
      exact ⟨ha_j₀.trans (Finset.mem_Icc.mp hk_Icc_jl).1,
        (Finset.mem_Icc.mp hk_Icc_jl).2.trans hl_b⟩
    · rw [Finset.mem_Icc]
      exact ⟨ha_j₀.trans hj₀_l', hl'_l.trans hl_b⟩
  · let T : Finset (Fin n) := (Finset.Icc l j₀).filter fun r ↦ ¬ P r
    have hlT : l ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hlj.le⟩, hPl⟩
    let l' := T.max' ⟨l, hlT⟩
    have hl'T : l' ∈ T := Finset.max'_mem T ⟨l, hlT⟩
    have hl'Icc : l' ∈ Finset.Icc l j₀ := (Finset.mem_filter.mp hl'T).1
    have hPl' : ¬ P l' := (Finset.mem_filter.mp hl'T).2
    have hl_l' : l ≤ l' := (Finset.mem_Icc.mp hl'Icc).1
    have hl'_j₀ : l' ≤ j₀ := (Finset.mem_Icc.mp hl'Icc).2
    have hlt : l'.1 < j₀.1 := by
      have hne : l' ≠ j₀ := fun heq ↦ hPl' (heq.symm ▸ hPj₀)
      exact lt_of_le_of_ne (Fin.le_def.mp hl'_j₀) (fun h ↦ hne (Fin.ext h))
    let k : Fin n := ⟨l'.1 + 1, by omega⟩
    have hk_Icc_lj : k ∈ Finset.Icc l j₀ := by
      rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]
      dsimp [k]
      have := Fin.le_def.mp hl_l'
      omega
    have hk_not_T : k ∉ T := fun hkT ↦ by
      have hmax : k ≤ l' := Finset.le_max' T k hkT
      have := Fin.le_def.mp hmax
      dsimp [k] at this
      omega
    have hPk : P k := by
      by_contra hnPk
      exact hk_not_T (Finset.mem_filter.mpr ⟨hk_Icc_lj, hnPk⟩)
    refine ⟨k, l', ?_, ?_, pathGraph_adj.mpr (Or.inr rfl), hPk, hPl'⟩
    · rw [Finset.mem_Icc]
      exact ⟨ha_l.trans (Finset.mem_Icc.mp hk_Icc_lj).1,
        (Finset.mem_Icc.mp hk_Icc_lj).2.trans hj₀_b⟩
    · rw [Finset.mem_Icc]
      exact ⟨ha_l.trans hl_l', hl'_j₀.trans hj₀_b⟩

private lemma Icc_min_max_eq_insert {m : ℕ} {a b i₀ i' : Fin m}
    (hab : a ≤ b) (hi₀ : i₀ ∈ Finset.Icc a b) (hi' : i' ∉ Finset.Icc a b)
    (hadj : (pathGraph m).Adj i₀ i') :
    min a i' ≤ max b i' ∧ Finset.Icc (min a i') (max b i') = insert i' (Finset.Icc a b) := by
  refine ⟨le_trans (min_le_left a i') (le_trans hab (le_max_left b i')), ?_⟩
  have h1 : a.1 ≤ i₀.1 ∧ i₀.1 ≤ b.1 := by
    rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at hi₀
    exact hi₀
  have h2 : ¬ (a.1 ≤ i'.1 ∧ i'.1 ≤ b.1) := by
    rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at hi'
    exact hi'
  have hadj' : i₀.1 + 1 = i'.1 ∨ i'.1 + 1 = i₀.1 := pathGraph_adj.mp hadj
  ext x
  rw [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Icc, Fin.le_def, Fin.le_def,
    Fin.le_def, Fin.le_def, Fin.ext_iff]
  change min a.1 i'.1 ≤ x.1 ∧ x.1 ≤ max b.1 i'.1 ↔ x.1 = i'.1 ∨ a.1 ≤ x.1 ∧ x.1 ≤ b.1
  omega

private lemma no_col_extension {m n : ℕ} {D S : Set (Fin m × Fin n)}
    (hD : (pathGraph m □ pathGraph n).IsKLimitedDominatingSet 1 D)
    (hSD : S ⊆ Dᶜ)
    (hS_adj : ∀ u v : Fin m × Fin n, u ∈ S → v ∉ D → (pathGraph m □ pathGraph n).Adj u v → v ∈ S)
    {a₁ b₁ : Fin m} {a₂ b₂ : Fin n} (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂)
    (hsub : ((Finset.Icc a₁ b₁ : Finset (Fin m)) : Set (Fin m)) ×ˢ
      ((Finset.Icc a₂ b₂ : Finset (Fin n)) : Set (Fin n)) ⊆ S)
    (hmax : ∀ (a₁' b₁' : Fin m) (a₂' b₂' : Fin n), a₁' ≤ b₁' → a₂' ≤ b₂' →
      ((Finset.Icc a₁' b₁' : Finset (Fin m)) : Set (Fin m)) ×ˢ
        ((Finset.Icc a₂' b₂' : Finset (Fin n)) : Set (Fin n)) ⊆ S →
      (Finset.Icc a₁' b₁').card * (Finset.Icc a₂' b₂').card ≤
        (Finset.Icc a₁ b₁).card * (Finset.Icc a₂ b₂).card)
    {i₀ i' : Fin m} {j₀ : Fin n} (hi₀ : i₀ ∈ Finset.Icc a₁ b₁)
    (hi' : i' ∉ Finset.Icc a₁ b₁) (hj₀ : j₀ ∈ Finset.Icc a₂ b₂)
    (hadj : (pathGraph m).Adj i₀ i') (hmem : (i', j₀) ∈ S) : False := by
  obtain ⟨ha₁'b₁', hIcc⟩ := Icc_min_max_eq_insert ha₁b₁ hi₀ hi' hadj
  have hex_notMem : ∃ l ∈ Finset.Icc a₂ b₂, (i', l) ∉ S := by
    by_contra hall
    push Not at hall
    have hsub' : ((Finset.Icc (min a₁ i') (max b₁ i') : Finset (Fin m)) : Set (Fin m)) ×ˢ
        ((Finset.Icc a₂ b₂ : Finset (Fin n)) : Set (Fin n)) ⊆ S := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hx' : x ∈ Finset.Icc (min a₁ i') (max b₁ i') := Finset.mem_coe.mp hx
      have hy' : y ∈ Finset.Icc a₂ b₂ := Finset.mem_coe.mp hy
      rw [hIcc, Finset.mem_insert] at hx'
      rcases hx' with rfl | hx_old
      · exact hall y hy'
      · exact hsub ⟨Finset.mem_coe.mpr hx_old, hy⟩
    have hle := hmax (min a₁ i') (max b₁ i') a₂ b₂ ha₁'b₁' ha₂b₂ hsub'
    have hcard_lt : (Finset.Icc a₁ b₁).card < (Finset.Icc (min a₁ i') (max b₁ i')).card := by
      rw [hIcc, Finset.card_insert_of_notMem hi']
      omega
    have hJ_pos : 0 < (Finset.Icc a₂ b₂).card :=
      Finset.card_pos.mpr ⟨a₂, Finset.mem_Icc.mpr ⟨le_rfl, ha₂b₂⟩⟩
    nlinarith
  obtain ⟨l, hl, hlS⟩ := hex_notMem
  obtain ⟨k, l', _, hl', hadj_kl', hkS, hl'S⟩ :=
    exists_adj_boundary_in_Icc hj₀ hl (fun r ↦ (i', r) ∈ S) hmem hlS
  have hl'D : (i', l') ∈ D := by
    by_contra hl'nD
    exact hl'S (hS_adj (i', k) (i', l') hkS hl'nD (boxProd_adj_right.mpr hadj_kl'))
  have hknD : (i', k) ∉ D := hSD hkS
  have hi₀l'nD : (i₀, l') ∉ D :=
    hSD (hsub ⟨Finset.mem_coe.mpr hi₀, Finset.mem_coe.mpr hl'⟩)
  have heq := not_two_nonMem_neighbors_set hD hl'D hknD hi₀l'nD
    (boxProd_adj_right.mpr hadj_kl'.symm) (boxProd_adj_left.mpr hadj.symm)
  have hi_eq : i' = i₀ := congrArg Prod.fst heq
  exact hi' (hi_eq ▸ hi₀)

private lemma no_row_extension {m n : ℕ} {D S : Set (Fin m × Fin n)}
    (hD : (pathGraph m □ pathGraph n).IsKLimitedDominatingSet 1 D)
    (hSD : S ⊆ Dᶜ)
    (hS_adj : ∀ u v : Fin m × Fin n, u ∈ S → v ∉ D → (pathGraph m □ pathGraph n).Adj u v → v ∈ S)
    {a₁ b₁ : Fin m} {a₂ b₂ : Fin n} (ha₁b₁ : a₁ ≤ b₁) (ha₂b₂ : a₂ ≤ b₂)
    (hsub : ((Finset.Icc a₁ b₁ : Finset (Fin m)) : Set (Fin m)) ×ˢ
      ((Finset.Icc a₂ b₂ : Finset (Fin n)) : Set (Fin n)) ⊆ S)
    (hmax : ∀ (a₁' b₁' : Fin m) (a₂' b₂' : Fin n), a₁' ≤ b₁' → a₂' ≤ b₂' →
      ((Finset.Icc a₁' b₁' : Finset (Fin m)) : Set (Fin m)) ×ˢ
        ((Finset.Icc a₂' b₂' : Finset (Fin n)) : Set (Fin n)) ⊆ S →
      (Finset.Icc a₁' b₁').card * (Finset.Icc a₂' b₂').card ≤
        (Finset.Icc a₁ b₁).card * (Finset.Icc a₂ b₂).card)
    {i₀ : Fin m} {j₀ j' : Fin n} (hi₀ : i₀ ∈ Finset.Icc a₁ b₁)
    (hj₀ : j₀ ∈ Finset.Icc a₂ b₂) (hj' : j' ∉ Finset.Icc a₂ b₂)
    (hadj : (pathGraph n).Adj j₀ j') (hmem : (i₀, j') ∈ S) : False := by
  let e := boxProdComm (pathGraph m) (pathGraph n)
  have hD' : (pathGraph n □ pathGraph m).IsKLimitedDominatingSet 1 (e '' D) :=
    (e.isKLimitedDominatingSet_image_iff 1 D).mpr hD
  have hSD' : e '' S ⊆ (e '' D)ᶜ := by
    rintro ⟨y, x⟩ ⟨⟨x', y'⟩, hS, hxy⟩ ⟨⟨a, b⟩, haD, hab⟩
    have hxy' : y' = y ∧ x' = x := by simpa [e] using Prod.ext_iff.mp hxy
    have hab' : b = y ∧ a = x := by simpa [e] using Prod.ext_iff.mp hab
    rw [← hxy'.1, ← hxy'.2] at hab'
    rw [hab'.1, hab'.2] at haD
    exact hSD hS haD
  have hS_adj' : ∀ u v : Fin n × Fin m,
      u ∈ e '' S → v ∉ e '' D → (pathGraph n □ pathGraph m).Adj u v → v ∈ e '' S := by
    intro u v hu hv huv
    obtain ⟨u₀, hu₀, rfl⟩ := hu
    have hvnD : e.symm v ∉ D := fun hmemD ↦ hv ⟨e.symm v, hmemD, e.apply_symm_apply v⟩
    have huv₀ : (pathGraph m □ pathGraph n).Adj u₀ (e.symm v) := by
      rw [← e.map_rel_iff, e.apply_symm_apply]
      exact huv
    exact ⟨e.symm v, hS_adj u₀ (e.symm v) hu₀ hvnD huv₀, e.apply_symm_apply v⟩
  have hsub' : ((Finset.Icc a₂ b₂ : Finset (Fin n)) : Set (Fin n)) ×ˢ
      ((Finset.Icc a₁ b₁ : Finset (Fin m)) : Set (Fin m)) ⊆ e '' S := by
    rintro ⟨y, x⟩ ⟨hy, hx⟩
    exact ⟨(x, y), hsub ⟨hx, hy⟩, rfl⟩
  have hmax' : ∀ (c₁ d₁ : Fin n) (c₂ d₂ : Fin m), c₁ ≤ d₁ → c₂ ≤ d₂ →
      ((Finset.Icc c₁ d₁ : Finset (Fin n)) : Set (Fin n)) ×ˢ
        ((Finset.Icc c₂ d₂ : Finset (Fin m)) : Set (Fin m)) ⊆ e '' S →
      (Finset.Icc c₁ d₁).card * (Finset.Icc c₂ d₂).card ≤
        (Finset.Icc a₂ b₂).card * (Finset.Icc a₁ b₁).card := by
    intro c₁ d₁ c₂ d₂ hc₁d₁ hc₂d₂ hsubc
    have hsubc' : ((Finset.Icc c₂ d₂ : Finset (Fin m)) : Set (Fin m)) ×ˢ
        ((Finset.Icc c₁ d₁ : Finset (Fin n)) : Set (Fin n)) ⊆ S := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have hyx : (y, x) ∈
          ((Finset.Icc c₁ d₁ : Finset (Fin n)) : Set (Fin n)) ×ˢ
            ((Finset.Icc c₂ d₂ : Finset (Fin m)) : Set (Fin m)) := ⟨hy, hx⟩
      obtain ⟨⟨a, b⟩, haS, hab⟩ := hsubc hyx
      obtain ⟨rfl, rfl⟩ : b = y ∧ a = x := by simpa [e] using Prod.ext_iff.mp hab
      exact haS
    have hle := hmax c₂ d₂ c₁ d₁ hc₂d₂ hc₁d₁ hsubc'
    simpa [mul_comm] using hle
  exact no_col_extension hD' hSD' hS_adj' ha₂b₂ ha₁b₁ hsub' hmax' hj₀ hj' hi₀ hadj
    ⟨(i₀, j'), hmem, rfl⟩

end Helpers

/-! ### 2. Subgrid Structure of Outside Components -/

section GridComponents

/-- Every connected component `Q` of `(pathGraph m □ pathGraph n).induce Dᶜ`, where `D` is a
`1`-limited dominating set of `pathGraph m □ pathGraph n`, has vertex set equal to a subgrid
`Icc a₁ b₁ ×ˢ Icc a₂ b₂` with `a₁ ≤ b₁`, `a₂ ≤ b₂`, and
`min (Finset.Icc a₁ b₁).card (Finset.Icc a₂ b₂).card ≤ 2`. -/
theorem lemma_grid_components {m n : ℕ} {D : Set (Fin m × Fin n)}
    (hD : (pathGraph m □ pathGraph n).IsKLimitedDominatingSet 1 D)
    (Q : ((pathGraph m □ pathGraph n).induce Dᶜ).ConnectedComponent) :
    ∃ (a₁ b₁ : Fin m) (a₂ b₂ : Fin n),
      a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧
      Subtype.val '' Q.supp =
        ((Finset.Icc a₁ b₁ : Finset (Fin m)) : Set (Fin m)) ×ˢ
        ((Finset.Icc a₂ b₂ : Finset (Fin n)) : Set (Fin n)) ∧
      min (Finset.Icc a₁ b₁).card (Finset.Icc a₂ b₂).card ≤ 2 := by
  classical
  let S : Set (Fin m × Fin n) := Subtype.val '' Q.supp
  have hSD : S ⊆ Dᶜ := by
    rintro x ⟨qx, _, rfl⟩
    exact qx.2
  have hS_adj : ∀ u v : Fin m × Fin n,
      u ∈ S → v ∉ D → (pathGraph m □ pathGraph n).Adj u v → v ∈ S := by
    intro u v hu hv hadj
    by_contra hvS
    exact hv (mem_of_mem_induce_component_adj_notMem hu hvS hadj)
  let Rect := Fin m × Fin m × Fin n × Fin n
  let isSubgrid : Rect → Prop := fun r ↦
    r.1 ≤ r.2.1 ∧ r.2.2.1 ≤ r.2.2.2 ∧
      ((Finset.Icc r.1 r.2.1 : Finset (Fin m)) : Set (Fin m)) ×ˢ
        ((Finset.Icc r.2.2.1 r.2.2.2 : Finset (Fin n)) : Set (Fin n)) ⊆ S
  let R : Finset Rect := Finset.univ.filter isSubgrid
  let area : Rect → ℕ := fun r ↦
    (Finset.Icc r.1 r.2.1).card * (Finset.Icc r.2.2.1 r.2.2.2).card
  obtain ⟨q₀, hq₀⟩ := Q.nonempty_supp
  have hq₀S : q₀.1 ∈ S := ⟨q₀, hq₀, rfl⟩
  have hR_ne : R.Nonempty := by
    refine ⟨(q₀.1.1, q₀.1.1, q₀.1.2, q₀.1.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    refine ⟨le_rfl, le_rfl, ?_⟩
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hx' : x = q₀.1.1 := le_antisymm (Finset.mem_Icc.mp hx).2 (Finset.mem_Icc.mp hx).1
    have hy' : y = q₀.1.2 := le_antisymm (Finset.mem_Icc.mp hy).2 (Finset.mem_Icc.mp hy).1
    simpa [hx', hy'] using hq₀S
  obtain ⟨r, hrR, hmax_r⟩ := R.exists_max_image area hR_ne
  obtain ⟨ha₁b₁, ha₂b₂, hsub⟩ := (Finset.mem_filter.mp hrR).2
  rcases r with ⟨a₁, b₁, a₂, b₂⟩
  dsimp only at ha₁b₁ ha₂b₂ hsub
  have hmax : ∀ (a₁' b₁' : Fin m) (a₂' b₂' : Fin n), a₁' ≤ b₁' → a₂' ≤ b₂' →
      ((Finset.Icc a₁' b₁' : Finset (Fin m)) : Set (Fin m)) ×ˢ
        ((Finset.Icc a₂' b₂' : Finset (Fin n)) : Set (Fin n)) ⊆ S →
      (Finset.Icc a₁' b₁').card * (Finset.Icc a₂' b₂').card ≤
        (Finset.Icc a₁ b₁).card * (Finset.Icc a₂ b₂).card := by
    intro a₁' b₁' a₂' b₂' h1 h2 hs
    exact hmax_r (a₁', b₁', a₂', b₂') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, hs⟩)
  have hS_eq : S =
      ((Finset.Icc a₁ b₁ : Finset (Fin m)) : Set (Fin m)) ×ˢ
        ((Finset.Icc a₂ b₂ : Finset (Fin n)) : Set (Fin n)) := by
    refine Set.Subset.antisymm ?_ hsub
    by_contra hnot
    obtain ⟨z, hzS, hz_not⟩ := Set.not_subset.mp hnot
    let A : Set (Fin m × Fin n) :=
      ((Finset.Icc a₁ b₁ : Finset (Fin m)) : Set (Fin m)) ×ˢ
        ((Finset.Icc a₂ b₂ : Finset (Fin n)) : Set (Fin n))
    have hx₀A : (a₁, a₂) ∈ A :=
      ⟨Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨le_rfl, ha₁b₁⟩),
        Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨le_rfl, ha₂b₂⟩)⟩
    obtain ⟨⟨i₀, j₀⟩, ⟨hi₀S, hi₀A⟩, ⟨i', j'⟩, ⟨hyS, hyA⟩, hadj⟩ :=
      exists_boundary_adj_of_component (x₀ := (a₁, a₂)) ⟨hsub hx₀A, hx₀A⟩ ⟨hzS, hz_not⟩
    rw [boxProd_adj] at hadj
    rcases hadj with ⟨hadj_i, hj_eq⟩ | ⟨hadj_j, hi_eq⟩
    · have hj_eq' : j' = j₀ := hj_eq.symm
      have hi' : i' ∉ Finset.Icc a₁ b₁ := fun hi' ↦
        hyA ⟨Finset.mem_coe.mpr hi', hj_eq' ▸ hi₀A.2⟩
      exact no_col_extension hD hSD hS_adj ha₁b₁ ha₂b₂ hsub hmax
        (Finset.mem_coe.mp hi₀A.1) hi' (Finset.mem_coe.mp hi₀A.2) hadj_i (hj_eq' ▸ hyS)
    · have hi_eq' : i' = i₀ := hi_eq.symm
      have hj' : j' ∉ Finset.Icc a₂ b₂ := fun hj' ↦
        hyA ⟨hi_eq' ▸ hi₀A.1, Finset.mem_coe.mpr hj'⟩
      exact no_row_extension hD hSD hS_adj ha₁b₁ ha₂b₂ hsub hmax
        (Finset.mem_coe.mp hi₀A.1) (Finset.mem_coe.mp hi₀A.2) hj' hadj_j (hi_eq' ▸ hyS)
  refine ⟨a₁, b₁, a₂, b₂, ha₁b₁, ha₂b₂, hS_eq, ?_⟩
  by_contra hmin
  have hI3 : 3 ≤ (Finset.Icc a₁ b₁).card := by omega
  have hJ3 : 3 ≤ (Finset.Icc a₂ b₂).card := by omega
  rw [Fin.card_Icc] at hI3 hJ3
  have ha₁_lt : a₁.1 + 1 < m := by have := b₁.2; omega
  have ha₂_lt : a₂.1 + 1 < n := by have := b₂.2; omega
  let z : Fin m × Fin n := (⟨a₁.1 + 1, ha₁_lt⟩, ⟨a₂.1 + 1, ha₂_lt⟩)
  have hzS : z ∈ S := by
    rw [hS_eq]
    refine ⟨Finset.mem_coe.mpr ?_, Finset.mem_coe.mpr ?_⟩
    · rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]
      dsimp [z]
      omega
    · rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]
      dsimp [z]
      omega
  obtain ⟨w, hwD, hzw⟩ := (isDominatingSet_iff _ _).mp hD.isDominatingSet z (hSD hzS)
  have hwS : w ∈ S := by
    rw [hS_eq]
    rw [boxProd_adj] at hzw
    have hz1 : z.1.1 = a₁.1 + 1 := rfl
    have hz2 : z.2.1 = a₂.1 + 1 := rfl
    refine ⟨Finset.mem_coe.mpr ?_, Finset.mem_coe.mpr ?_⟩ <;>
    · rw [Finset.mem_Icc, Fin.le_def, Fin.le_def]
      rcases hzw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [pathGraph_adj] at h1
        omega
      · rw [pathGraph_adj] at h1
        omega
  exact hSD hwS hwD

/- Non-vacuity witness on `P_3 □ P_3`: taking the two outer columns `D = {0, 2} × Fin 3` leaves
a single connected component `{1} × Fin 3` of `Dᶜ` (`1 × 3` subgrid with `min 1 3 = 1 ≤ 2`). -/
example :
    let D : Set (Fin 3 × Fin 3) := {p | p.1 = 0 ∨ p.1 = 2}
    (pathGraph 3 □ pathGraph 3).IsKLimitedDominatingSet 1 D ∧
      ∃ Q : ((pathGraph 3 □ pathGraph 3).induce Dᶜ).ConnectedComponent,
        ∃ (a₁ b₁ : Fin 3) (a₂ b₂ : Fin 3),
          a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧
          Subtype.val '' Q.supp =
            ((Finset.Icc a₁ b₁ : Finset (Fin 3)) : Set (Fin 3)) ×ˢ
            ((Finset.Icc a₂ b₂ : Finset (Fin 3)) : Set (Fin 3)) ∧
          min (Finset.Icc a₁ b₁).card (Finset.Icc a₂ b₂).card ≤ 2 := by
  classical
  let D : Set (Fin 3 × Fin 3) := {p | p.1 = 0 ∨ p.1 = 2}
  have hD : (pathGraph 3 □ pathGraph 3).IsKLimitedDominatingSet 1 D := by
    rw [isKLimitedDominatingSet_iff, isDominatingSet_iff]
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · fin_cases u <;> simp [D] at hu
      all_goals
        refine ⟨(0, _), by simp [D], boxProd_adj_left.mpr (pathGraph_adj.mpr (Or.inr rfl))⟩
    · have hsub : (pathGraph 3 □ pathGraph 3).neighborSet u \ D ⊆ {(1, u.2)} := by
        intro v hv
        rcases hv with ⟨hadj, _⟩
        have hv1 : v.1 = 1 := by
          fin_cases v <;> simp_all [D]
        rw [Set.mem_singleton_iff]
        rw [mem_neighborSet, boxProd_adj] at hadj
        rcases hadj with ⟨_, h2⟩ | ⟨_, h1⟩
        · exact Prod.ext hv1 h2.symm
        · exfalso
          have hu1 : u.1 = 1 := h1.trans hv1
          rcases hu with hu0 | hu0 <;> simp [hu1] at hu0
      exact (Set.encard_le_encard hsub).trans_eq (Set.encard_singleton _)
  refine ⟨hD, ((pathGraph 3 □ pathGraph 3).induce Dᶜ).connectedComponentMk ⟨(1, 0), by simp [D]⟩,
    lemma_grid_components hD _⟩

end GridComponents

end Papers.arxiv_2606_22428
