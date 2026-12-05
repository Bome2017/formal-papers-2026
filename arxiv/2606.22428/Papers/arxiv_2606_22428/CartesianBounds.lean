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
public import PaperLib.Combinatorics.FailedZeroForcing.Products

/-!
# `k`-Limited Domination in Cartesian Products: General Bounds, Rook Graphs, and `k`-Coronas

Formalization under standard Lean axioms of the general Cartesian product bounds, rook-graph
evaluations, and `k`-corona constructions for `k`-limited domination.

For finite simple graphs $G$ and $H$ and every integer $k \ge 1$, we establish the general lower
and upper bounds
$$\left\lceil \frac{|V(G)|\,|V(H)|}{k + 1} \right\rceil \le \gamma_k^{\mathrm{L}}(G \square H)
  \le \min\bigl\{\gamma_k^{\mathrm{L}}(G)\,|V(H)|,\; \gamma_k^{\mathrm{L}}(H)\,|V(G)|\bigr\},$$
evaluate $\gamma_k^{\mathrm{L}}(K_{k+2} \square K_{k+2}) = 2(k + 2)$ alongside the two-row rook
upper bound on $K_{k+2} \square H$ and the strict inequality on $K_{k+2} \square K_{k+1}$, and
evaluate $\gamma_k^{\mathrm{L}}(F \circ \overline{K}_k) = |V(F \circ \overline{K}_k)| / (k + 1)$
and $\gamma_k^{\mathrm{L}}((F \circ \overline{K}_k) \square (F' \circ \overline{K}_k))$ to prove
that both bounds are attained on nontrivial connected graphs for every $k \ge 1$.

## Main declarations

- **General Cartesian product bounds**:
  `Papers.arxiv_2606_22428.isKLimitedDominatingSet_prod_univ`,
  `Papers.arxiv_2606_22428.isKLimitedDominatingSet_univ_prod`,
  `Papers.arxiv_2606_22428.card_mul_le_mul_kLimitedDominationNumber_boxProd`,
  `Papers.arxiv_2606_22428.ceil_card_mul_le_kLimitedDominationNumber_boxProd`,
  `Papers.arxiv_2606_22428.kLimitedDominationNumber_boxProd_le_left`,
  `Papers.arxiv_2606_22428.kLimitedDominationNumber_boxProd_le_right`,
  `Papers.arxiv_2606_22428.kLimitedDominationNumber_boxProd_le_min`,
  `Papers.arxiv_2606_22428.theorem_cp_bounds`.
- **Rook graphs and sharpness of the upper bound**:
  `Papers.arxiv_2606_22428.isKLimitedDominatingSet_pair_prod_univ_rook`,
  `Papers.arxiv_2606_22428.remark_rook_k_add_two_boxProd`,
  `Papers.arxiv_2606_22428.remark_rook_k_add_two_boxProd_k_add_one`,
  `Papers.arxiv_2606_22428.proposition_rook`,
  `Papers.arxiv_2606_22428.corollary_cp_upper_bound_attained`.
- **`k`-Coronas and sharpness of the lower bound**:
  `Papers.arxiv_2606_22428.kLimitedDominationNumber_corona_bot`,
  `Papers.arxiv_2606_22428.lemma_k_corona`,
  `Papers.arxiv_2606_22428.proposition_k_corona_boxProd`,
  `Papers.arxiv_2606_22428.corollary_cp_lower_bound_attained`.

## Source correspondence

`k-limited-CP-1102026.tex` (`arXiv:2606.22428v2`,
Section 4):
- `\label{rook}` (lines 646–649) and auxiliary rook lemmas:
  `Papers.arxiv_2606_22428.proposition_rook`,
  `Papers.arxiv_2606_22428.isKLimitedDominatingSet_pair_prod_univ_rook`,
  `Papers.arxiv_2606_22428.remark_rook_k_add_two_boxProd`,
  `Papers.arxiv_2606_22428.remark_rook_k_add_two_boxProd_k_add_one`.
- `\label{CP-bounds}` (lines 685–769):
  `Papers.arxiv_2606_22428.theorem_cp_bounds` (with fiber-lifting and counting components
  `isKLimitedDominatingSet_prod_univ`, `isKLimitedDominatingSet_univ_prod`,
  `card_mul_le_mul_kLimitedDominationNumber_boxProd`,
  `ceil_card_mul_le_kLimitedDominationNumber_boxProd`, `kLimitedDominationNumber_boxProd_le_left`,
  `kLimitedDominationNumber_boxProd_le_right`, and `kLimitedDominationNumber_boxProd_le_min`),
  `Papers.arxiv_2606_22428.corollary_cp_upper_bound_attained`,
  `Papers.arxiv_2606_22428.kLimitedDominationNumber_corona_bot`,
  `Papers.arxiv_2606_22428.lemma_k_corona`,
  `Papers.arxiv_2606_22428.proposition_k_corona_boxProd`,
  `Papers.arxiv_2606_22428.corollary_cp_lower_bound_attained` (lines 760–768).
-/

public section

namespace Papers.arxiv_2606_22428

open SimpleGraph

/-! ### 1. General Lower and Upper Bounds on Cartesian Products -/

section GeneralBounds

variable {V W : Type*}

/-- Lifting a `k`-limited dominating set `D` of `G` across all fibers of `W` produces a
`k`-limited dominating set `D ×ˢ Set.univ` of the Cartesian product `G □ H`. -/
theorem isKLimitedDominatingSet_prod_univ {G : SimpleGraph V} (H : SimpleGraph W) {k : ℕ}
    {D : Set V} (hD : G.IsKLimitedDominatingSet k D) :
    (G □ H).IsKLimitedDominatingSet k (D ×ˢ (Set.univ : Set W)) := by
  rw [isKLimitedDominatingSet_iff] at hD ⊢
  rw [isDominatingSet_iff] at hD ⊢
  refine ⟨fun ⟨u, w⟩ huw ↦ ?_, fun ⟨u, w⟩ huw ↦ ?_⟩
  · have hu : u ∉ D := fun hu ↦ huw ⟨hu, trivial⟩
    obtain ⟨v, hv, hadj⟩ := hD.1 u hu
    exact ⟨(v, w), ⟨hv, trivial⟩, boxProd_adj_left.mpr hadj⟩
  · have hu : u ∈ D := huw.1
    have heq : (G □ H).neighborSet (u, w) \ (D ×ˢ (Set.univ : Set W)) =
        (fun u' : V ↦ (u', w)) '' (G.neighborSet u \ D) := by
      ext ⟨u', w'⟩
      simp only [Set.mem_sdiff, mem_neighborSet, boxProd_adj, Set.mem_prod, Set.mem_univ,
        and_true, Set.mem_image, Prod.mk.injEq]
      refine ⟨fun ⟨hadj, hu'⟩ ↦ ?_, ?_⟩
      · rcases hadj with ⟨hG, hw'⟩ | ⟨_, huu'⟩
        · exact ⟨u', ⟨hG, hu'⟩, rfl, hw'⟩
        · exact absurd (huu' ▸ hu) hu'
      · rintro ⟨v, ⟨hadj, hv⟩, rfl, rfl⟩
        exact ⟨Or.inl ⟨hadj, rfl⟩, hv⟩
    have hinj : Function.Injective (fun u' : V ↦ (u', w)) := fun _ _ h ↦ congrArg Prod.fst h
    rw [heq, hinj.encard_image]
    exact hD.2 u hu

/-- Lifting a `k`-limited dominating set `D` of `H` across all fibers of `V` produces a
`k`-limited dominating set `Set.univ ×ˢ D` of `G □ H`. -/
theorem isKLimitedDominatingSet_univ_prod (G : SimpleGraph V) {H : SimpleGraph W} {k : ℕ}
    {D : Set W} (hD : H.IsKLimitedDominatingSet k D) :
    (G □ H).IsKLimitedDominatingSet k ((Set.univ : Set V) ×ˢ D) := by
  have himg : (boxProdComm H G) '' (D ×ˢ (Set.univ : Set V)) = (Set.univ : Set V) ×ˢ D := by
    ext ⟨u, w⟩
    refine ⟨?_, fun ⟨_, hw⟩ ↦ ⟨(w, u), ⟨hw, trivial⟩, rfl⟩⟩
    rintro ⟨⟨z, x⟩, ⟨hz, _⟩, h⟩
    cases h
    exact ⟨trivial, hz⟩
  rw [← himg]
  exact ((boxProdComm H G).isKLimitedDominatingSet_image_iff k _).mpr
    (isKLimitedDominatingSet_prod_univ G hD)

/-- Counting lower bound on the Cartesian product:
`|V| * |W| ≤ (k + 1) * γ_k^L(G □ H)`. -/
theorem card_mul_le_mul_kLimitedDominationNumber_boxProd [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    Fintype.card V * Fintype.card W ≤ (k + 1) * (G □ H).kLimitedDominationNumber k := by
  simpa [Fintype.card_prod] using (G □ H).card_le_mul_kLimitedDominationNumber k

/-- Ceiling lower bound on the Cartesian product:
`⌈(|V| * |W|) / (k + 1)⌉₊ ≤ γ_k^L(G □ H)`. -/
theorem ceil_card_mul_le_kLimitedDominationNumber_boxProd [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    ⌈((Fintype.card V * Fintype.card W : ℕ) : ℝ) / (k + 1)⌉₊ ≤
      (G □ H).kLimitedDominationNumber k := by
  simpa [Fintype.card_prod] using (G □ H).ceil_div_le_kLimitedDominationNumber k

/-- Left fiber-replication upper bound on the Cartesian product:
`γ_k^L(G □ H) ≤ γ_k^L(G) * |W|`. -/
theorem kLimitedDominationNumber_boxProd_le_left [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (k : ℕ) :
    (G □ H).kLimitedDominationNumber k ≤ G.kLimitedDominationNumber k * Fintype.card W := by
  obtain ⟨D, hD, hcard⟩ := G.exists_isKLimitedDominatingSet_card_eq_kLimitedDominationNumber k
  have hprod : (G □ H).IsKLimitedDominatingSet k
      ((D ×ˢ (Finset.univ : Finset W) : Finset (V × W)) : Set (V × W)) := by
    simpa [Finset.coe_product] using isKLimitedDominatingSet_prod_univ H hD
  exact ((G □ H).kLimitedDominationNumber_le_of_isKLimitedDominatingSet hprod).trans_eq
    (by rw [Finset.card_product, hcard, Finset.card_univ])

/-- Right fiber-replication upper bound on the Cartesian product:
`γ_k^L(G □ H) ≤ γ_k^L(H) * |V|`. -/
theorem kLimitedDominationNumber_boxProd_le_right [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (k : ℕ) :
    (G □ H).kLimitedDominationNumber k ≤ H.kLimitedDominationNumber k * Fintype.card V := by
  rw [(boxProdComm G H).kLimitedDominationNumber_eq k]
  exact kLimitedDominationNumber_boxProd_le_left H G k

/-- Combined fiber-replication upper bound on the Cartesian product:
`γ_k^L(G □ H) ≤ min (γ_k^L(G) * |W|) (γ_k^L(H) * |V|)`. -/
theorem kLimitedDominationNumber_boxProd_le_min [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (k : ℕ) :
    (G □ H).kLimitedDominationNumber k ≤
      min (G.kLimitedDominationNumber k * Fintype.card W)
        (H.kLimitedDominationNumber k * Fintype.card V) :=
  le_min (kLimitedDominationNumber_boxProd_le_left G H k)
    (kLimitedDominationNumber_boxProd_le_right G H k)

/-- For finite simple graphs `G` on `V` and `H` on `W` and any integer `k ≥ 1`, the `k`-limited
domination number of the Cartesian product `G □ H` is bounded below by the counting bound
`⌈(|V| * |W|) / (k + 1)⌉₊` and bounded above by the fiber-replication minimum
`min (γ_k^L(G) * |W|) (γ_k^L(H) * |V|)`. -/
theorem theorem_cp_bounds [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    {k : ℕ} (hk : 1 ≤ k) :
    ⌈((Fintype.card V * Fintype.card W : ℕ) : ℝ) / (k + 1)⌉₊ ≤
      (G □ H).kLimitedDominationNumber k ∧
    (G □ H).kLimitedDominationNumber k ≤
      min (G.kLimitedDominationNumber k * Fintype.card W)
        (H.kLimitedDominationNumber k * Fintype.card V) := by
  refine ⟨Nat.ceil_le.mpr ?_, kLimitedDominationNumber_boxProd_le_min G H k⟩
  have hk2 : (2 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := lt_of_lt_of_le zero_lt_two hk2
  rw [div_le_iff₀ hkpos]
  have hmul :
      ((Fintype.card V * Fintype.card W : ℕ) : ℝ) ≤
        ((k : ℝ) + 1) * ((G □ H).kLimitedDominationNumber k : ℝ) := by
    exact_mod_cast card_mul_le_mul_kLimitedDominationNumber_boxProd G H k
  linarith

end GeneralBounds

/-! ### 2. Rook Graphs and Attainment of the Upper Bound -/

section RookGraphs

universe u

/-- For any two distinct vertices `x₁ ≠ x₂` of `K_{k + 2}` and any graph `H` on `W`, the
two-layer product `{x₁, x₂} ×ˢ Set.univ` is a `k`-limited dominating set of `K_{k + 2} □ H`. -/
theorem isKLimitedDominatingSet_pair_prod_univ_rook {W : Type*} (H : SimpleGraph W) {k : ℕ}
    {x₁ x₂ : Fin (k + 2)} (hne : x₁ ≠ x₂) :
    ((⊤ : SimpleGraph (Fin (k + 2))) □ H).IsKLimitedDominatingSet k
      (({x₁, x₂} : Set (Fin (k + 2))) ×ˢ (Set.univ : Set W)) := by
  refine isKLimitedDominatingSet_prod_univ H ?_
  have hpair : ({x₁, x₂} : Set (Fin (k + 2))) = (({x₁, x₂} : Finset (Fin (k + 2))) : Set _) := by
    simp
  rw [hpair, isKLimitedDominatingSet_coe_iff, isDominatingSet_iff]
  refine ⟨fun y hy ↦ ?_, fun y _ ↦ ?_⟩
  · have hy1 : y ≠ x₁ := fun h ↦ hy (by simp [h])
    exact ⟨x₁, by simp, by simp [hy1]⟩
  · have hsub : (⊤ : SimpleGraph (Fin (k + 2))).neighborFinset y \ {x₁, x₂} ⊆
        Finset.univ \ {x₁, x₂} := by
      intro z hz
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, (Finset.mem_sdiff.mp hz).2⟩
    have hcard : (Finset.univ \ ({x₁, x₂} : Finset (Fin (k + 2)))).card = k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hne, Nat.add_sub_cancel]
    exact (Finset.card_le_card hsub).trans_eq hcard

/-- For `k ≥ 1` and any finite graph `H` on `W`, the Cartesian product `K_{k + 2} □ H` satisfies
`γ_k^L(K_{k + 2} □ H) ≤ 2 * |W|`. -/
theorem remark_rook_k_add_two_boxProd {W : Type*} [Fintype W] (H : SimpleGraph W) {k : ℕ}
    (hk : 1 ≤ k) :
    ((⊤ : SimpleGraph (Fin (k + 2))) □ H).kLimitedDominationNumber k ≤ 2 * Fintype.card W := by
  have hub := (theorem_cp_bounds (⊤ : SimpleGraph (Fin (k + 2))) H hk).2
  have hle :
      ((⊤ : SimpleGraph (Fin (k + 2))) □ H).kLimitedDominationNumber k ≤
        (⊤ : SimpleGraph (Fin (k + 2))).kLimitedDominationNumber k * Fintype.card W :=
    hub.trans (min_le_left _ _)
  have htop : (⊤ : SimpleGraph (Fin (k + 2))).kLimitedDominationNumber k = 2 := by
    rw [kLimitedDominationNumber_top (by simp)]
    simp
  rwa [htop] at hle

/-- For `k ≥ 1`, the rectangular rook graph `K_{k + 2} □ K_{k + 1}` has `k`-limited domination
number at most `k + 2`, which is strictly smaller than `2 * (k + 1)`. -/
theorem remark_rook_k_add_two_boxProd_k_add_one {k : ℕ} (hk : 1 ≤ k) :
    ((⊤ : SimpleGraph (Fin (k + 2))) □
      (⊤ : SimpleGraph (Fin (k + 1)))).kLimitedDominationNumber k ≤ k + 2 ∧
    k + 2 < 2 * (k + 1) := by
  refine ⟨?_, by omega⟩
  have hub :=
    (theorem_cp_bounds (⊤ : SimpleGraph (Fin (k + 2))) (⊤ : SimpleGraph (Fin (k + 1))) hk).2
  have hle :
      ((⊤ : SimpleGraph (Fin (k + 2))) □
        (⊤ : SimpleGraph (Fin (k + 1)))).kLimitedDominationNumber k ≤
        (⊤ : SimpleGraph (Fin (k + 1))).kLimitedDominationNumber k *
          Fintype.card (Fin (k + 2)) :=
    hub.trans (min_le_right _ _)
  have htop : (⊤ : SimpleGraph (Fin (k + 1))).kLimitedDominationNumber k = 1 := by
    rw [kLimitedDominationNumber_top (by simp)]
    simp
  simpa [htop] using hle

private lemma rook_snd_fiber_card_ne_one {k : ℕ}
    {D : Finset (Fin (k + 2) × Fin (k + 2))}
    (hD : ((⊤ : SimpleGraph (Fin (k + 2))) □
      (⊤ : SimpleGraph (Fin (k + 2)))).IsKLimitedDominatingSet k
      (D : Set (Fin (k + 2) × Fin (k + 2))))
    (j : Fin (k + 2)) :
    (D.filter fun p ↦ p.2 = j).card ≠ 1 := by
  intro h1
  obtain ⟨⟨i₀, j'⟩, hsing⟩ := Finset.card_eq_one.mp h1
  have hmem : (i₀, j') ∈ D.filter fun p ↦ p.2 = j :=
    hsing ▸ Finset.mem_singleton_self (i₀, j')
  obtain ⟨hi₀D, rfl⟩ := Finset.mem_filter.mp hmem
  rw [isKLimitedDominatingSet_iff] at hD
  let T : Finset (Fin (k + 2) × Fin (k + 2)) :=
    (Finset.univ.erase i₀).map ⟨fun i ↦ (i, j'), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hsub : (T : Set (Fin (k + 2) × Fin (k + 2))) ⊆
      ((⊤ : SimpleGraph (Fin (k + 2))) □
        (⊤ : SimpleGraph (Fin (k + 2)))).neighborSet (i₀, j') \
        (D : Set (Fin (k + 2) × Fin (k + 2))) := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    refine ⟨boxProd_adj_left.mpr (by simp [hne.symm]), fun hiD ↦ ?_⟩
    have hf : (i, j') ∈ D.filter fun q ↦ q.2 = j' := Finset.mem_filter.mpr ⟨hiD, rfl⟩
    rw [hsing, Finset.mem_singleton, Prod.mk.injEq] at hf
    exact hne hf.1
  have hTcard : T.card = k + 1 := by
    simp [T, Finset.card_erase_of_mem]
  have hleE : (T.card : ℕ∞) ≤ k := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact (Set.encard_le_encard hsub).trans (hD.2 (i₀, j') hi₀D)
  have hle : T.card ≤ k := Nat.cast_le.mp hleE
  omega

private lemma rook_exists_empty_snd_fiber_of_card_lt {k : ℕ}
    {D : Finset (Fin (k + 2) × Fin (k + 2))}
    (hD : ((⊤ : SimpleGraph (Fin (k + 2))) □
      (⊤ : SimpleGraph (Fin (k + 2)))).IsKLimitedDominatingSet k
      (D : Set (Fin (k + 2) × Fin (k + 2))))
    (hcard : D.card < 2 * (k + 2)) :
    ∃ j₀ : Fin (k + 2), ∀ i : Fin (k + 2), (i, j₀) ∉ D := by
  have hsum : ∑ j : Fin (k + 2), (D.filter fun p ↦ p.2 = j).card = D.card := by
    simpa using
      (Finset.card_eq_sum_card_fiberwise (s := D) (t := Finset.univ) (f := Prod.snd)
        fun p _ ↦ Finset.mem_univ p.2).symm
  have hex : ∃ j₀ : Fin (k + 2), (D.filter fun p ↦ p.2 = j₀).card < 2 := by
    by_contra! hall
    have hge : ∑ _j : Fin (k + 2), 2 ≤ ∑ j : Fin (k + 2), (D.filter fun p ↦ p.2 = j).card :=
      Finset.sum_le_sum fun j _ ↦ hall j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsum] at hge
    omega
  obtain ⟨j₀, hj₀lt⟩ := hex
  have hne1 := rook_snd_fiber_card_ne_one hD j₀
  have hzero : (D.filter fun p ↦ p.2 = j₀).card = 0 := by omega
  have hemp : (D.filter fun p ↦ p.2 = j₀) = ∅ := Finset.card_eq_zero.mp hzero
  refine ⟨j₀, fun i hiD ↦ ?_⟩
  have hmem : (i, j₀) ∈ D.filter fun p ↦ p.2 = j₀ := Finset.mem_filter.mpr ⟨hiD, rfl⟩
  rw [hemp] at hmem
  exact Finset.notMem_empty _ hmem

/-- For every integer `k ≥ 1`, the `k`-limited domination number of the square rook graph
`K_{k + 2} □ K_{k + 2}` equals `2 * (k + 2)`. -/
theorem proposition_rook {k : ℕ} (hk : 1 ≤ k) :
    ((⊤ : SimpleGraph (Fin (k + 2))) □
      (⊤ : SimpleGraph (Fin (k + 2)))).kLimitedDominationNumber k = 2 * (k + 2) := by
  refine le_antisymm ?_ ?_
  · simpa using remark_rook_k_add_two_boxProd (⊤ : SimpleGraph (Fin (k + 2))) hk
  · let G : SimpleGraph (Fin (k + 2)) := ⊤
    obtain ⟨D, hD, hDcard⟩ :=
      (G □ G).exists_isKLimitedDominatingSet_card_eq_kLimitedDominationNumber k
    rw [← hDcard]
    by_contra! hlt
    obtain ⟨j₀, hj₀⟩ := rook_exists_empty_snd_fiber_of_card_lt hD hlt
    let Dswap : Finset (Fin (k + 2) × Fin (k + 2)) :=
      D.map (boxProdComm G G).toEquiv.toEmbedding
    have hDswap : (G □ G).IsKLimitedDominatingSet k
        (Dswap : Set (Fin (k + 2) × Fin (k + 2))) := by
      simpa [Dswap, Finset.coe_map] using
        ((boxProdComm G G).isKLimitedDominatingSet_image_iff k
          (D : Set (Fin (k + 2) × Fin (k + 2)))).mpr hD
    have hDswap_card : Dswap.card < 2 * (k + 2) := by simpa [Dswap] using hlt
    obtain ⟨i₀, hi₀swap⟩ := rook_exists_empty_snd_fiber_of_card_lt hDswap hDswap_card
    have hi₀ : ∀ j : Fin (k + 2), (i₀, j) ∉ D := by
      intro j hj
      exact hi₀swap j (Finset.mem_map.mpr ⟨(i₀, j), hj, rfl⟩)
    have hnotD : (i₀, j₀) ∉ (D : Set (Fin (k + 2) × Fin (k + 2))) := hj₀ i₀
    have hdom := (isDominatingSet_iff _ _).mp hD.isDominatingSet
    obtain ⟨⟨i, j⟩, hijD, hadj⟩ := hdom (i₀, j₀) hnotD
    rcases boxProd_adj.mp hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hj₀ i hijD
    · exact hi₀ j hijD

private lemma connected_top_of_nonempty {α : Type*} [Nonempty α] :
    (⊤ : SimpleGraph α).Connected where
  preconnected u v := by
    by_cases h : u = v
    · subst h
      exact Reachable.refl u
    · exact Adj.reachable (by simp [h])

/-- For every integer `k ≥ 1`, there exist nontrivial connected finite graphs `G` and `H`
achieving equality in the general fiber-replication upper bound
`γ_k^L(G □ H) = min (γ_k^L(G) * |W|) (γ_k^L(H) * |V|)`. -/
theorem corollary_cp_upper_bound_attained :
    ∀ k ≥ 1, ∃ (V W : Type u) (_ : Fintype V) (_ : Fintype W) (G : SimpleGraph V)
      (H : SimpleGraph W), G.Connected ∧ H.Connected ∧ Nontrivial V ∧ Nontrivial W ∧
      (G □ H).kLimitedDominationNumber k =
        min (G.kLimitedDominationNumber k * Fintype.card W)
          (H.kLimitedDominationNumber k * Fintype.card V) := by
  intro k hk
  let U := ULift.{u} (Fin (k + 2))
  let G : SimpleGraph U := ⊤
  have hnt : Nontrivial U :=
    ⟨ULift.up ⟨0, by omega⟩, ULift.up ⟨1, by omega⟩, fun h ↦ by
      have := congrArg (Fin.val ∘ ULift.down) h
      simp at this⟩
  have hconn : G.Connected := connected_top_of_nonempty
  let eTop : G ≃g (⊤ : SimpleGraph (Fin (k + 2))) :=
    { toEquiv := Equiv.ulift
      map_rel_iff' := by simp [G] }
  let eProd : (G □ G) ≃g
      ((⊤ : SimpleGraph (Fin (k + 2))) □ (⊤ : SimpleGraph (Fin (k + 2)))) :=
    { toEquiv := Equiv.prodCongr Equiv.ulift Equiv.ulift
      map_rel_iff' := by simp [G, boxProd_adj] }
  refine ⟨U, U, inferInstance, inferInstance, G, G, hconn, hconn, hnt, hnt, ?_⟩
  have hG : G.kLimitedDominationNumber k = 2 := by
    rw [eTop.kLimitedDominationNumber_eq k, kLimitedDominationNumber_top (by simp)]
    simp
  have hcardU : Fintype.card U = k + 2 := by
    simp [U]
  rw [eProd.kLimitedDominationNumber_eq k, proposition_rook hk, hG, hcardU, min_self]

end RookGraphs

/-! ### 3. Cartesian Products of `k`-Coronas and Attainment of the Lower Bound -/

section KCoronas

universe u
variable {V W : Type*}

/-- Exact `k`-limited domination number of the `k`-corona `F ∘ K̄_k`:
`γ_k^L(F.corona (⊥ : SimpleGraph (Fin k))) = |V|`. -/
theorem kLimitedDominationNumber_corona_bot [Fintype V] (F : SimpleGraph V) (k : ℕ) :
    (F.corona (⊥ : SimpleGraph (Fin k))).kLimitedDominationNumber k = Fintype.card V := by
  refine le_antisymm ?_ ?_
  · let D : Finset (V ⊕ (V × Fin k)) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    have hlim : (F.corona (⊥ : SimpleGraph (Fin k))).IsKLimitedDominatingSet k
        (D : Set (V ⊕ (V × Fin k))) := by
      rw [isKLimitedDominatingSet_iff, isDominatingSet_iff]
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rcases x with u | ⟨u, i⟩
        · exact absurd (by simp [D] : Sum.inl u ∈ (D : Set (V ⊕ (V × Fin k)))) hx
        · exact ⟨Sum.inl u, by simp [D], corona_adj_inr_inl.mpr rfl⟩
      · rcases x with u | ⟨u, i⟩
        · have heq : (F.corona (⊥ : SimpleGraph (Fin k))).neighborSet (Sum.inl u) \
              (D : Set (V ⊕ (V × Fin k))) =
              (fun j : Fin k ↦ (Sum.inr (u, j) : V ⊕ (V × Fin k))) '' Set.univ := by
            ext y
            rcases y with v | ⟨v, j⟩ <;> simp [D, eq_comm]
          have hinj : Function.Injective
              (fun j : Fin k ↦ (Sum.inr (u, j) : V ⊕ (V × Fin k))) :=
            Sum.inr_injective.comp (Prod.mk_right_injective u)
          rw [heq, hinj.encard_image, ← Finset.coe_univ, Set.encard_coe_eq_coe_finsetCard,
            Finset.card_univ, Fintype.card_fin]
        · simp [D] at hx
    have hDcard : D.card = Fintype.card V := by simp [D]
    exact
      ((F.corona (⊥ : SimpleGraph (Fin k))).kLimitedDominationNumber_le_of_isKLimitedDominatingSet
        hlim).trans_eq hDcard
  · have hmul := (F.corona (⊥ : SimpleGraph (Fin k))).card_le_mul_kLimitedDominationNumber k
    have hcard : Fintype.card (V ⊕ (V × Fin k)) = (k + 1) * Fintype.card V := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring
    rw [hcard] at hmul
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)

/-- For any finite graph `F` on `V` and integer `k ≥ 1`, the `k`-corona `F ∘ K̄_k` has `k`-limited
domination number equal to `|V(F ∘ K̄_k)| / (k + 1)`. -/
theorem lemma_k_corona [Fintype V] (F : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    (F.corona (⊥ : SimpleGraph (Fin k))).kLimitedDominationNumber k =
      Fintype.card (V ⊕ (V × Fin k)) / (k + 1) := by
  rw [kLimitedDominationNumber_corona_bot]
  have hcard : Fintype.card (V ⊕ (V × Fin k)) = Fintype.card V * (k + 1) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [hcard, Nat.mul_div_cancel _ (Nat.lt_add_right 1 hk)]

/-- For finite graphs `F` on `V` and `F'` on `W` and any integer `k ≥ 1`, the Cartesian product of
their `k`-coronas `G = F ∘ K̄_k` and `H = F' ∘ K̄_k` satisfies
`γ_k^L(G □ H) = (|V(G)| * |V(H)|) / (k + 1)`. -/
theorem proposition_k_corona_boxProd [Fintype V] [Fintype W] (F : SimpleGraph V)
    (F' : SimpleGraph W) {k : ℕ} (hk : 1 ≤ k) :
    ((F.corona (⊥ : SimpleGraph (Fin k))) □
      (F'.corona (⊥ : SimpleGraph (Fin k)))).kLimitedDominationNumber k =
      (Fintype.card (V ⊕ (V × Fin k)) * Fintype.card (W ⊕ (W × Fin k))) / (k + 1) := by
  let G := F.corona (⊥ : SimpleGraph (Fin k))
  let H := F'.corona (⊥ : SimpleGraph (Fin k))
  have hbounds := theorem_cp_bounds G H hk
  have hcardG : Fintype.card (V ⊕ (V × Fin k)) = Fintype.card V * (k + 1) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  have hkpos : 0 < k + 1 := Nat.lt_add_right 1 hk
  have hquot :
      (Fintype.card (V ⊕ (V × Fin k)) * Fintype.card (W ⊕ (W × Fin k))) / (k + 1) =
        Fintype.card V * Fintype.card (W ⊕ (W × Fin k)) := by
    rw [hcardG, mul_right_comm, Nat.mul_div_cancel _ hkpos]
  rw [hquot]
  refine le_antisymm ?_ ?_
  · have hle : (G □ H).kLimitedDominationNumber k ≤
        G.kLimitedDominationNumber k * Fintype.card (W ⊕ (W × Fin k)) :=
      hbounds.2.trans (min_le_left _ _)
    have hG : G.kLimitedDominationNumber k = Fintype.card V := by
      rw [lemma_k_corona F hk, hcardG, Nat.mul_div_cancel _ hkpos]
    rwa [hG] at hle
  · have hdivR :
        ((Fintype.card (V ⊕ (V × Fin k)) * Fintype.card (W ⊕ (W × Fin k)) : ℕ) : ℝ) /
          (k + 1) = ((Fintype.card V * Fintype.card (W ⊕ (W × Fin k)) : ℕ) : ℝ) := by
      have hkR : ((k : ℝ) + 1) ≠ 0 := by positivity
      rw [hcardG]
      push_cast
      field_simp
    have hceil :
        ⌈((Fintype.card (V ⊕ (V × Fin k)) * Fintype.card (W ⊕ (W × Fin k)) : ℕ) : ℝ) /
          (k + 1)⌉₊ = Fintype.card V * Fintype.card (W ⊕ (W × Fin k)) := by
      rw [hdivR, Nat.ceil_natCast]
    exact hceil ▸ hbounds.1

/-- For every integer `k ≥ 1`, there exist nontrivial connected finite graphs `G` and `H`
achieving equality in the general counting lower bound
`γ_k^L(G □ H) = ⌈(|V| * |W|) / (k + 1)⌉₊`. -/
theorem corollary_cp_lower_bound_attained :
    ∀ k ≥ 1, ∃ (V W : Type u) (_ : Fintype V) (_ : Fintype W) (G : SimpleGraph V)
      (H : SimpleGraph W), G.Connected ∧ H.Connected ∧ Nontrivial V ∧ Nontrivial W ∧
      (G □ H).kLimitedDominationNumber k =
        ⌈((Fintype.card V * Fintype.card W : ℕ) : ℝ) / (k + 1)⌉₊ := by
  intro k hk
  let B := ULift.{u} (Fin 2)
  let F : SimpleGraph B := ⊤
  let U := B ⊕ (B × Fin k)
  let G : SimpleGraph U := F.corona (⊥ : SimpleGraph (Fin k))
  have hFconn : F.Connected := connected_top_of_nonempty
  have hGconn : G.Connected := hFconn.corona (⊥ : SimpleGraph (Fin k))
  have hnt : Nontrivial U :=
    ⟨Sum.inl (ULift.up 0), Sum.inl (ULift.up 1), fun h ↦ by
      have := congrArg ULift.down (Sum.inl.inj h)
      simp at this⟩
  refine ⟨U, U, inferInstance, inferInstance, G, G, hGconn, hGconn, hnt, hnt, ?_⟩
  rw [proposition_k_corona_boxProd F F hk]
  have hcardU : Fintype.card U = 2 * (k + 1) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_ulift,
      Fintype.card_fin, Fintype.card_fin]
    ring
  have hkpos : 0 < k + 1 := Nat.lt_add_right 1 hk
  have hquot : (Fintype.card U * Fintype.card U) / (k + 1) = 2 * (2 * (k + 1)) := by
    rw [hcardU]
    have hmul : (2 * (k + 1)) * (2 * (k + 1)) = (2 * (2 * (k + 1))) * (k + 1) := by ring
    rw [hmul, Nat.mul_div_cancel _ hkpos]
  rw [hquot]
  have hdivR :
      ((Fintype.card U * Fintype.card U : ℕ) : ℝ) / (k + 1) = ((2 * (2 * (k + 1)) : ℕ) : ℝ) := by
    have hkR : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [hcardU]
    push_cast
    field_simp
  rw [hdivR, Nat.ceil_natCast]

end KCoronas

end Papers.arxiv_2606_22428
