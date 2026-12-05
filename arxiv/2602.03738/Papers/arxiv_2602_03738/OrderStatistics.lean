module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Carmen Calatayud Fernandez,
   Susana N. Gomes, "Emergent structures in coupled opinion and network dynamics",
   arXiv:2602.03738 (v1), https://arxiv.org/abs/2602.03738v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03738.Model
public import PaperLib.Data.Fintype.OrderStatistic

/-!
# Order-Statistic Helper Lemmas on Finite Agent Subsets

Derives `Finset`-subset helper lemmas for the canonical `Fintype.orderStatistic` on a nonempty
agent subset $V \subseteq \{1, \dots, N\}$, including endpoint identifications with `Finset.inf'`
and `Finset.sup'`, uniform $1$-Lipschitz perturbation stability, continuity along trajectories,
threshold sub-collections, and identification with the upper-cluster minimum across a spectral
gap.

## Main declarations

- `orderStatistic_zero_eq_inf'`, `orderStatistic_last_eq_sup'`: endpoint identifications on $V$.
- `abs_orderStatistic_sub_le`: uniform $L^\infty$ stability on $V$.
- `continuousOn_orderStatistic`: continuity on $[0, \infty)$ along continuous opinion paths.
- `exists_subset_card_le_orderStatistic`, `exists_subset_card_ge_orderStatistic`: threshold subsets.
- `orderStatistic_eq_sdiff_inf'`: equality with `(V \ B).inf'` when $B$ lies strictly below
  $V \setminus B$.
-/

open Filter Topology

namespace Papers.arxiv_2602_03738

public section

theorem orderStatistic_zero_eq_inf' {N : ℕ} {V : Finset (Fin N)} (hV : V.Nonempty)
    (f : Fin N → ℝ) :
    Fintype.orderStatistic ⟨0, by rw [Fintype.card_coe]; exact hV.card_pos⟩
      (fun u : V ↦ f u.1) = V.inf' hV f := by
  have : Nonempty V := hV.to_subtype
  change Fintype.orderStatistic (0 : Fin (Fintype.card V)) (fun u : V ↦ f u.1) = V.inf' hV f
  rw [Fintype.orderStatistic_zero]
  refine le_antisymm ?_ ?_
  · obtain ⟨j, hjV, hfj⟩ := Finset.exists_mem_eq_inf' hV f
    rw [hfj]
    exact Finset.inf'_le (fun u : V ↦ f u.1) (Finset.mem_univ (⟨j, hjV⟩ : V))
  · obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun u : V ↦ f u.1)
    rw [hu]
    exact Finset.inf'_le f u.2

theorem orderStatistic_last_eq_sup' {N : ℕ} {V : Finset (Fin N)} (hV : V.Nonempty)
    (f : Fin N → ℝ) :
    Fintype.orderStatistic
      ⟨Fintype.card V - 1, Nat.pred_lt (by rw [Fintype.card_coe]; exact hV.card_pos.ne')⟩
      (fun u : V ↦ f u.1) = V.sup' hV f := by
  have : Nonempty V := hV.to_subtype
  rw [Fintype.orderStatistic_last]
  refine le_antisymm ?_ ?_
  · obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun u : V ↦ f u.1)
    rw [hu]
    exact Finset.le_sup' f u.2
  · obtain ⟨j, hjV, hfj⟩ := Finset.exists_mem_eq_sup' hV f
    rw [hfj]
    exact Finset.le_sup' (fun u : V ↦ f u.1) (Finset.mem_univ (⟨j, hjV⟩ : V))

private lemma orderStatistic_sub_le_sup' {N : ℕ} {V : Finset (Fin N)} (hV : V.Nonempty)
    (f g : Fin N → ℝ) (k : Fin (Fintype.card V)) :
    Fintype.orderStatistic k (fun u : V ↦ f u.1) -
      Fintype.orderStatistic k (fun u : V ↦ g u.1) ≤ V.sup' hV (fun j ↦ |f j - g j|) := by
  classical
  set M := V.sup' hV (fun j ↦ |f j - g j|)
  have hle : Fintype.orderStatistic k (fun u : V ↦ f u.1) ≤
      Fintype.orderStatistic k (fun u : V ↦ g u.1) + M := by
    rw [Fintype.orderStatistic_le_iff]
    have hcard_g := Fintype.card_filter_le_orderStatistic k (fun u : V ↦ g u.1)
    have hsub : (Finset.univ.filter fun u : V ↦ g u.1 ≤
          Fintype.orderStatistic k (fun u : V ↦ g u.1)) ⊆
        (Finset.univ.filter fun u : V ↦ f u.1 ≤
          Fintype.orderStatistic k (fun u : V ↦ g u.1) + M) := by
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      have hdiff : f u.1 - g u.1 ≤ M :=
        (le_abs_self _).trans (Finset.le_sup' (fun j ↦ |f j - g j|) u.2)
      linarith
    have hcard_le := Finset.card_le_card hsub
    omega
  linarith

theorem abs_orderStatistic_sub_le {N : ℕ} {V : Finset (Fin N)} (hV : V.Nonempty)
    (f g : Fin N → ℝ) (k : Fin (Fintype.card V)) :
    |Fintype.orderStatistic k (fun u : V ↦ f u.1) -
      Fintype.orderStatistic k (fun u : V ↦ g u.1)| ≤ V.sup' hV (fun j ↦ |f j - g j|) := by
  rw [abs_le]
  constructor
  · have h := orderStatistic_sub_le_sup' hV g f k
    have heq : V.sup' hV (fun j ↦ |g j - f j|) = V.sup' hV (fun j ↦ |f j - g j|) :=
      Finset.sup'_congr hV rfl fun j _ ↦ abs_sub_comm (g j) (f j)
    linarith
  · exact orderStatistic_sub_le_sup' hV f g k

theorem continuousOn_orderStatistic {N : ℕ} {V : Finset (Fin N)} (hV : V.Nonempty)
    {x : ℝ → Fin N → ℝ} (hx : ∀ i ∈ V, ContinuousOn (fun t ↦ x t i) (Set.Ici 0))
    (k : Fin (Fintype.card V)) :
    ContinuousOn (fun t ↦ Fintype.orderStatistic k (fun u : V ↦ x t u.1)) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  have hδ : ∀ i ∈ V, ∃ δ > 0, ∀ s ∈ Set.Ici 0, dist s t < δ → |x s i - x t i| < ε := by
    intro i hi
    simpa [Real.dist_eq] using Metric.continuousOn_iff.mp (hx i hi) t ht ε hε
  choose δ hδ_pos hδ_bd using fun i (hi : i ∈ V) ↦ hδ i hi
  let δ₀ : ℝ := V.inf' hV (fun i ↦ if h : i ∈ V then δ i h else 1)
  have hδ₀_pos : 0 < δ₀ := by
    rw [Finset.lt_inf'_iff]
    intro i hi
    simp only [hi, ↓reduceDIte]
    exact hδ_pos i hi
  refine ⟨δ₀, hδ₀_pos, fun s hs hst ↦ ?_⟩
  rw [Real.dist_eq]
  refine (abs_orderStatistic_sub_le hV (x s) (x t) k).trans_lt ?_
  rw [Finset.sup'_lt_iff]
  intro i hi
  have hst_i : dist s t < δ i hi := lt_of_lt_of_le hst <| by
    have hle := Finset.inf'_le (fun j ↦ if h : j ∈ V then δ j h else 1) hi
    simpa [hi] using hle
  exact hδ_bd i hi s hs hst_i

theorem exists_subset_card_le_orderStatistic {N : ℕ} (V : Finset (Fin N))
    (f : Fin N → ℝ) (k : Fin (Fintype.card V)) :
    ∃ A : Finset (Fin N), A ⊆ V ∧ A.card = k.1 + 1 ∧
      ∀ j ∈ A, f j ≤ Fintype.orderStatistic k (fun u : V ↦ f u.1) := by
  classical
  let S₀ : Finset V :=
    Finset.univ.filter fun u : V ↦ f u.1 ≤ Fintype.orderStatistic k (fun u : V ↦ f u.1)
  have hcard : k.1 + 1 ≤ S₀.card := Fintype.card_filter_le_orderStatistic k (fun u : V ↦ f u.1)
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨T.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hj
    exact u.2
  · rw [Finset.card_map, hTcard]
  · intro j hj
    obtain ⟨u, huT, rfl⟩ := Finset.mem_map.mp hj
    exact (Finset.mem_filter.mp (hTS huT)).2

theorem exists_subset_card_ge_orderStatistic {N : ℕ} (V : Finset (Fin N))
    (f : Fin N → ℝ) (k : Fin (Fintype.card V)) :
    ∃ C : Finset (Fin N), C ⊆ V ∧ C.card = V.card - k.1 ∧
      ∀ j ∈ C, Fintype.orderStatistic k (fun u : V ↦ f u.1) ≤ f j := by
  classical
  let S₀ : Finset V :=
    Finset.univ.filter fun u : V ↦ Fintype.orderStatistic k (fun u : V ↦ f u.1) ≤ f u.1
  have hcard : V.card - k.1 ≤ S₀.card := by
    rw [← Fintype.card_coe V]
    exact Fintype.card_filter_orderStatistic_le k (fun u : V ↦ f u.1)
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨T.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hj
    exact u.2
  · rw [Finset.card_map, hTcard]
  · intro j hj
    obtain ⟨u, huT, rfl⟩ := Finset.mem_map.mp hj
    exact (Finset.mem_filter.mp (hTS huT)).2

theorem orderStatistic_eq_sdiff_inf' {N : ℕ} {V B : Finset (Fin N)} (f : Fin N → ℝ)
    (k : Fin (Fintype.card V)) (hBV : B ⊆ V) (hB_card : B.card = k.1)
    {C₁ C₂ : ℝ} (hC : C₁ < C₂)
    (hB_le : ∀ j ∈ B, f j ≤ C₁) (hVB_ge : ∀ j ∈ V \ B, C₂ ≤ f j) :
    ∃ hVB : (V \ B).Nonempty,
      Fintype.orderStatistic k (fun u : V ↦ f u.1) = (V \ B).inf' hVB f := by
  classical
  have hVcard : Fintype.card V = V.card := Fintype.card_coe V
  have hVB : (V \ B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hV_sub : V ⊆ B := Finset.sdiff_eq_empty_iff_subset.mp he
    have hcard := Finset.card_le_card hV_sub
    have hk := k.2
    omega
  refine ⟨hVB, le_antisymm ?_ ?_⟩
  · obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hVB f
    have hj₀_notB : j₀ ∉ B := (Finset.mem_sdiff.mp hj₀_mem).2
    let A : Finset (Fin N) := insert j₀ B
    have hA_sub : A ⊆ V :=
      Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hj₀_mem).1, hBV⟩
    have hA_card : A.card = k.1 + 1 := by
      rw [Finset.card_insert_of_notMem hj₀_notB, hB_card]
    let A₀ : Finset V := Finset.univ.filter fun u : V ↦ u.1 ∈ A
    have hA₀_card : A₀.card = k.1 + 1 := by
      have heq : A₀.map ⟨Subtype.val, Subtype.val_injective⟩ = A := by
        ext j
        simp only [A₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨u, hu, he⟩ ↦ he ▸ hu, fun hj ↦ ⟨⟨j, hA_sub hj⟩, hj, rfl⟩⟩
      rw [← hA_card, ← heq, Finset.card_map]
    have hA₀_sub : A₀ ⊆ Finset.univ.filter fun u : V ↦ f u.1 ≤ (V \ B).inf' hVB f := by
      intro u hu
      simp only [A₀, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      rcases Finset.mem_insert.mp hu with h_eq | huB
      · rw [h_eq]; exact hj₀_eq.symm.le
      · have h1 := hB_le u.1 huB
        have h2 := hVB_ge j₀ hj₀_mem
        linarith
    rw [Fintype.orderStatistic_le_iff]
    have := Finset.card_le_card hA₀_sub
    omega
  · let S₀ : Finset V := Finset.univ.filter fun u : V ↦ u.1 ∈ V \ B
    have hS₀_card : Fintype.card V - k.1 ≤ S₀.card := by
      have heq : S₀.map ⟨Subtype.val, Subtype.val_injective⟩ = V \ B := by
        ext j
        simp only [S₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨u, hu, he⟩ ↦ he ▸ hu,
          fun hj ↦ ⟨⟨j, (Finset.mem_sdiff.mp hj).1⟩, hj, rfl⟩⟩
      have hcard_map := congrArg Finset.card heq
      rw [Finset.card_map, Finset.card_sdiff_of_subset hBV] at hcard_map
      omega
    obtain ⟨u, huS₀, hu_le⟩ :=
      Fintype.exists_mem_le_orderStatistic_of_card_ge k (fun u : V ↦ f u.1) hS₀_card
    have hu_sdiff : u.1 ∈ V \ B := (Finset.mem_filter.mp huS₀).2
    exact (Finset.inf'_le f hu_sdiff).trans hu_le

end

end Papers.arxiv_2602_03738
