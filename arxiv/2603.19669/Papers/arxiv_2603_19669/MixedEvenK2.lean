module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapa Manna, Supriyo Dutta, Baby
   Bhattacharya, "Structural and Spectral Properties of Prime Order Element Graph of Finite
   Abelian Groups", arXiv:2603.19669, https://arxiv.org/abs/2603.19669v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19669.MixedEvenStructure

/-!
# Mixed Even Groups $\Gamma(\mathbb{Z}_{2^{n_1} p_2^{n_2}})$: $k = 2$ Structure Theorems & Figure 5

Formalization of the Section 7 ($k = 2$) structure theorems of `arXiv:2603.19669v1` (*Structural
and Spectral Properties of Prime Order Element Graph of Finite Abelian Groups*) for
`poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))` and `poeAddGraph (ZMod (2 ^ n₁ * p₂ ^ n₂))`:

1. **Product and cyclic $k = 2$ Structure Theorem (`2 ≤ n₁, 1 ≤ n₂`)** (`POE_GROUP_WISE.tex`,
   lines 1582–1598): full connected-component decomposition into the `2 * p₂`-vertex `0`-component
   isomorphic to `poeAddGraph (ZMod (2 * p₂))`, the unique `2 * p₂`-vertex component of elements
   of orders `4` and `4 * p₂`, and `2 ^ (n₁ - 2) * p₂ ^ (n₂ - 1) - 1` `p₂`-regular components
   of cardinality `4 * p₂`.
2. **Companion structure theorem for `n₁ = 1, 2 ≤ n₂`** (`poeAddGraph (ZMod 2 × ZMod (p₂ ^ n₂))`
   and `poeAddGraph (ZMod (2 * p₂ ^ n₂))`): `(p₂ ^ (n₂ - 1) - 1) / 2` regular components of
   cardinality `4 * p₂` beyond `C^{(0)}`.
3. **Concrete check (Figure 5)**: verification of all four
   connected components, cardinalities, degrees, and sample edges of $\Gamma(\mathbb{Z}_{36})$.

## Source correspondence

- `POE_GROUP_WISE.tex`, Section 7, lines 1252–1389 (Figure 5 `\label{Z_2_2_3_2_POE_Graph}`),
  lines 1582–1598 ($k = 2$ Structure Theorem).
-/

public section

namespace Papers.arxiv_2603_19669

open SimpleGraph
open scoped Papers.arxiv_2603_19669

/-! ### 1. Component Transfer Across Graph Isomorphisms -/

section IsoTransfer

private def compEquivOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.ConnectedComponent ≃ H.ConnectedComponent where
  toFun := ConnectedComponent.map e.toHom
  invFun := ConnectedComponent.map e.symm.toHom
  left_inv c := c.ind fun u ↦ by
    change G.connectedComponentMk (e.symm (e u)) = G.connectedComponentMk u
    rw [e.symm_apply_apply]
  right_inv c := c.ind fun v ↦ by
    change H.connectedComponentMk (e (e.symm v)) = H.connectedComponentMk v
    rw [e.apply_symm_apply]

private lemma compEquivOfIso_supp {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : G.ConnectedComponent) :
    (compEquivOfIso e c).supp = e '' c.supp := by
  refine c.ind fun u ↦ ?_
  ext v
  change H.connectedComponentMk v = ConnectedComponent.map e.toHom (G.connectedComponentMk u) ↔
    ∃ w, G.connectedComponentMk w = G.connectedComponentMk u ∧ e w = v
  simp only [ConnectedComponent.map_mk, ConnectedComponent.eq]
  constructor
  · intro hr
    refine ⟨e.symm v, ?_, e.apply_symm_apply v⟩
    simpa using hr.map e.symm.toHom
  · rintro ⟨w, hw, rfl⟩
    exact hw.map e.toHom

private lemma compEquivOfIso_card {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : G.ConnectedComponent) :
    Nat.card c = Nat.card (compEquivOfIso e c) := by
  obtain ⟨u, rfl⟩ := c.exists_rep
  refine Nat.card_congr
    { toFun := fun ⟨z, hz⟩ ↦ ⟨e z, by
        change z ∈ (G.connectedComponentMk u).supp at hz
        change e z ∈ (compEquivOfIso e (G.connectedComponentMk u)).supp
        rw [compEquivOfIso_supp]; exact ⟨z, hz, rfl⟩⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, by
        change w ∈ (compEquivOfIso e (G.connectedComponentMk u)).supp at hw
        rw [compEquivOfIso_supp] at hw
        obtain ⟨z, hz, hzw⟩ := hw
        have : e.symm w = z := by rw [← hzw, e.symm_apply_apply]
        rwa [this]⟩
      left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (e.symm_apply_apply z)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w) }

private def isoZeroComponentOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v₀ : V} {w₀ : W} (e : G ≃g H) (he0 : e v₀ = w₀) :
    (G.connectedComponentMk v₀).toSimpleGraph ≃g (H.connectedComponentMk w₀).toSimpleGraph where
  toEquiv :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨e u, by
        change u ∈ (G.connectedComponentMk v₀).supp at hu
        change e u ∈ (H.connectedComponentMk w₀).supp
        rw [ConnectedComponent.mem_supp_iff] at hu ⊢
        have hu' := congrArg (ConnectedComponent.map e.toHom) hu
        rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk] at hu'
        exact hu'.trans (congrArg H.connectedComponentMk he0)⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨e.symm v, by
        change v ∈ (H.connectedComponentMk w₀).supp at hv
        change e.symm v ∈ (G.connectedComponentMk v₀).supp
        rw [ConnectedComponent.mem_supp_iff] at hv ⊢
        have hv' := congrArg (ConnectedComponent.map e.symm.toHom) hv
        rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk] at hv'
        have hs0 : e.symm w₀ = v₀ := by rw [← he0, e.symm_apply_apply]
        exact hv'.trans (congrArg G.connectedComponentMk hs0)⟩
      left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (e.left_inv u)
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.right_inv v) }
  map_rel_iff' := fun {u v} ↦ by
    change H.Adj (e u.1) (e v.1) ↔ G.Adj u.1 v.1
    exact e.map_rel_iff

end IsoTransfer

/-! ### 2. Section 7 ($k = 2$) Structure Theorems and Figure 5 ($\Gamma(\mathbb{Z}_{36})$) -/

section StructureTheoremsAndFig5

private lemma card_higher_filter_two_pow_prod_prime_pow {p₂ n₁ n₂ : ℕ}
    (hp₂ : p₂.Prime) [NeZero p₂] (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    (Finset.univ.filter fun u : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂) ↦
        ¬ (2 • u.1 = 0 ∧ p₂ • u.2 = 0) ∧ ¬ (addOrderOf u.1 = 4 ∧ p₂ • u.2 = 0)).card =
      if 2 ≤ n₁ then 4 * p₂ * (2 ^ (n₁ - 2) * p₂ ^ (n₂ - 1) - 1)
      else 2 * p₂ * (p₂ ^ (n₂ - 1) - 1) := by
  classical
  let P : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂) → Prop :=
    fun u ↦ ¬ (2 • u.1 = 0 ∧ p₂ • u.2 = 0) ∧ ¬ (addOrderOf u.1 = 4 ∧ p₂ • u.2 = 0)
  change (Finset.univ.filter P).card = _
  let C : ℕ := (Finset.univ.filter P).card
  let A₀ : Finset (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)) :=
    Finset.univ.filter fun u ↦ 2 • u.1 = 0 ∧ p₂ • u.2 = 0
  let A₁ : Finset (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)) :=
    Finset.univ.filter fun u ↦ addOrderOf u.1 = 4 ∧ p₂ • u.2 = 0
  have hdisj : Disjoint A₀ A₁ := by
    rw [Finset.disjoint_left]
    intro u h0 h1
    simp only [A₀, A₁, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    have := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0.1
    rw [h1.1] at this
    omega
  have hC_add : C + (A₀ ∪ A₁).card = 2 ^ n₁ * p₂ ^ n₂ := by
    have huniv : Finset.univ.filter P = (A₀ ∪ A₁)ᶜ := by
      ext u; simp [P, A₀, A₁]
    dsimp [C]
    rw [huniv, Finset.card_compl_add_card, Fintype.card_prod, ZMod.card, ZMod.card]
  have h2_card : (Finset.univ.filter fun a : ZMod (2 ^ n₁) ↦ 2 • a = 0).card = 2 := by
    have _hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    simpa using card_filter_prime_pow_nsmul_eq_zero_zmod (p := 2) (n := n₁) (k := 1) hn₁
  have hp_card : (Finset.univ.filter fun b : ZMod (p₂ ^ n₂) ↦ p₂ • b = 0).card = p₂ := by
    have _hpp : Fact p₂.Prime := ⟨hp₂⟩
    simpa using card_filter_prime_pow_nsmul_eq_zero_zmod (p := p₂) (n := n₂) (k := 1) hn₂
  have hA0 : A₀.card = 2 * p₂ := by
    have hpi : A₀ = (Finset.univ.filter fun a : ZMod (2 ^ n₁) ↦ 2 • a = 0) ×ˢ
        (Finset.univ.filter fun b : ZMod (p₂ ^ n₂) ↦ p₂ • b = 0) := by
      ext ⟨a, b⟩; simp [A₀]
    rw [hpi, Finset.card_product, h2_card, hp_card]
  split_ifs with hn2
  · have hA1 : A₁.card = 2 * p₂ := by
      have hpi : A₁ = (Finset.univ.filter fun a : ZMod (2 ^ n₁) ↦ addOrderOf a = 4) ×ˢ
          (Finset.univ.filter fun b : ZMod (p₂ ^ n₂) ↦ p₂ • b = 0) := by
        ext ⟨a, b⟩; simp [A₁]
      have hdvd4 : 4 ∣ 2 ^ n₁ := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.pow_dvd_pow 2 hn2
      rw [hpi, Finset.card_product, card_filter_addOrderOf_zmod_eq_totient hdvd4,
        show Nat.totient 4 = 2 by decide, hp_card]
    have hpow1 : 2 ^ n₁ = 4 * 2 ^ (n₁ - 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.add_sub_of_le hn2]
    have hpow2 : p₂ ^ n₂ = p₂ * p₂ ^ (n₂ - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn₂]
    rw [Finset.card_union_of_disjoint hdisj, hA0, hA1] at hC_add
    have hpos : 1 ≤ 2 ^ (n₁ - 2) * p₂ ^ (n₂ - 1) :=
      Nat.mul_pos (pow_pos two_pos _) (pow_pos hp₂.pos _)
    change C = 4 * p₂ * (2 ^ (n₁ - 2) * p₂ ^ (n₂ - 1) - 1)
    rw [hpow1, hpow2] at hC_add
    zify [hpos] at hC_add ⊢
    linarith
  · have hA1_empty : A₁ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      have hn1_eq : n₁ = 1 := by omega
      dsimp only [A₁] at hu
      rw [Finset.mem_filter] at hu
      have hd : 4 ∣ 2 ^ n₁ := hu.2.1 ▸ (by simpa [Nat.card_zmod] using addOrderOf_dvd_natCard u.1)
      rw [hn1_eq] at hd; norm_num at hd
    have hn1_eq : n₁ = 1 := by omega
    have hpow2 : p₂ ^ n₂ = p₂ * p₂ ^ (n₂ - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn₂]
    rw [Finset.card_union_of_disjoint hdisj, hA0, hA1_empty, Finset.card_empty, add_zero,
      hn1_eq, pow_one, hpow2] at hC_add
    have hpos : 1 ≤ p₂ ^ (n₂ - 1) := pow_pos hp₂.pos _
    change C = 2 * p₂ * (p₂ ^ (n₂ - 1) - 1)
    zify [hpos] at hC_add ⊢
    linarith

private lemma zero_set_adj_closed {p₂ n₁ n₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂)
    (hn₁ : 1 ≤ n₁) {u v : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)}
    (hadj : (poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))).Adj u v)
    (hu : 2 • u.1 = 0 ∧ p₂ • u.2 = 0) : 2 • v.1 = 0 ∧ p₂ • v.2 = 0 := by
  rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff hp₂ hp2 hn₁] at hadj
  rcases hadj with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hc : 2 • ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp
        (by rw [(addOrderOf_eq_two_zmod_two_pow_iff hn₁ _).mpr rfl])
    have hv1 : 2 • v.1 = 0 := by
      have : 2 • (u.1 + v.1) = 0 := h1 ▸ hc
      rwa [nsmul_add, hu.1, zero_add] at this
    exact ⟨hv1, by rw [eq_neg_of_add_eq_zero_right h2, smul_neg, hu.2, neg_zero]⟩
  · have hv2 : p₂ • v.2 = 0 := by
      have : p₂ • (u.2 + v.2) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [h2])
      rwa [nsmul_add, hu.2, zero_add] at this
    exact ⟨by rw [eq_neg_of_add_eq_zero_right h1, smul_neg, hu.1, neg_zero], hv2⟩

private lemma order_four_set_adj_closed {p₂ n₁ n₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂)
    (hn₁ : 1 ≤ n₁) {u v : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)}
    (hadj : (poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))).Adj u v)
    (hu : addOrderOf u.1 = 4 ∧ p₂ • u.2 = 0) : addOrderOf v.1 = 4 ∧ p₂ • v.2 = 0 := by
  by_cases hn2 : 2 ≤ n₁
  · have hu_ord : addOrderOf u = 4 ∨ addOrderOf u = 4 * p₂ := by
      rcases (hp₂.eq_one_or_self_of_dvd _ (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hu.2)) with
          h1 | hp
      · left
        have := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 0) hp₂ hp2 u).mpr
          ⟨by simpa using hu.1, by simpa using h1⟩
        simpa using this
      · right
        have := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 1) hp₂ hp2 u).mpr
          ⟨by simpa using hu.1, by simpa using hp⟩
        simpa using this
    have hv_ord : addOrderOf v = 4 ∨ addOrderOf v = 4 * p₂ := by
      rcases hu_ord with h4 | h4p
      · exact Or.inr (poeAddGraph_two_pow_prod_prime_pow_adj_of_order_four hp₂ hp2 hn2 h4 hadj)
      · exact poeAddGraph_two_pow_prod_prime_pow_adj_of_order_four_mul_prime hp₂ hp2 hn2 h4p hadj
    rcases hv_ord with h4 | h4p
    · have hv' := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 0)
        hp₂ hp2 v).mp (by simpa using h4)
      have hv2 : v.2 = 0 := AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hv'.2)
      exact ⟨by simpa using hv'.1, by rw [hv2, smul_zero]⟩
    · have hv' := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 1)
        hp₂ hp2 v).mp (by simpa using h4p)
      exact ⟨by simpa using hv'.1, addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hv'.2]; simp)⟩
  · have hn1_eq : n₁ = 1 := by omega
    have hd : 4 ∣ 2 ^ n₁ := hu.1 ▸ (by simpa [Nat.card_zmod] using addOrderOf_dvd_natCard u.1)
    rw [hn1_eq] at hd; norm_num at hd

private lemma higher_predicate_closed {p₂ n₁ n₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂)
    (hn₁ : 1 ≤ n₁) :
    ∀ u : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂),
      (¬ (2 • u.1 = 0 ∧ p₂ • u.2 = 0) ∧ ¬ (addOrderOf u.1 = 4 ∧ p₂ • u.2 = 0)) →
      ∀ v, (poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))).Adj u v →
        ¬ (2 • v.1 = 0 ∧ p₂ • v.2 = 0) ∧ ¬ (addOrderOf v.1 = 4 ∧ p₂ • v.2 = 0) := by
  rintro u ⟨hnot0, hnot4⟩ v hadj
  exact ⟨fun hv0 ↦ hnot0 (zero_set_adj_closed hp₂ hp2 hn₁ hadj.symm hv0),
    fun hv4 ↦ hnot4 (order_four_set_adj_closed hp₂ hp2 hn₁ hadj.symm hv4)⟩

/-- **Section 7 $k = 2$ Structure Theorem** (`POE_GROUP_WISE.tex`, lines 1582–1592):
for odd prime `p₂`, `2 ≤ n₁`, and `1 ≤ n₂`, `poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))`
is disconnected and decomposes into:
1. the `2 * p₂`-vertex component `c₀` of `0`, isomorphic to `poeAddGraph (ZMod (2 * p₂))`,
2. a unique `2 * p₂`-vertex component `c₁` consisting of all elements of orders `4` and `4 * p₂`,
3. `2 ^ (n₁ - 2) * p₂ ^ (n₂ - 1) - 1` `p₂`-regular components each of cardinality `4 * p₂`,
giving `2 ^ (n₁ - 2) * p₂ ^ (n₂ - 1) + 1` connected components in total. -/
theorem poeAddGraph_two_pow_prod_prime_pow_structure {p₂ n₁ n₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂] (hn₁ : 2 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
    let S₁ : Set (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)) :=
      {x | addOrderOf x = 4 ∨ addOrderOf x = 4 * p₂}
    let P : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂) → Prop :=
      fun u ↦ ¬ (2 • u.1 = 0 ∧ p₂ • u.2 = 0) ∧ ¬ (addOrderOf u.1 = 4 ∧ p₂ • u.2 = 0)
    ¬ G.Connected ∧
      (Nat.card (G.connectedComponentMk 0) = 2 * p₂ ∧
        Nonempty ((G.connectedComponentMk 0).toSimpleGraph ≃g poeAddGraph (ZMod (2 * p₂)))) ∧
      (∃! c₁ : G.ConnectedComponent,
        c₁.supp = S₁ ∧ Nat.card c₁ = 2 * p₂ ∧ c₁ ≠ G.connectedComponentMk 0) ∧
      Nat.card {c : G.ConnectedComponent // ∃ u, P u ∧ G.connectedComponentMk u = c} =
        2 ^ (n₁ - 2) * p₂ ^ (n₂ - 1) - 1 ∧
      (∀ u, P u → Nat.card (G.connectedComponentMk u) = 4 * p₂ ∧
        (∀ y ∈ (G.connectedComponentMk u).supp, G.degree y = p₂) ∧
        ∀ [(G.connectedComponentMk u).toSimpleGraph.LocallyFinite],
          (G.connectedComponentMk u).toSimpleGraph.IsRegularOfDegree p₂) ∧
      Nat.card G.ConnectedComponent = 2 ^ (n₁ - 2) * p₂ ^ (n₂ - 1) + 1 := by
  classical
  let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
  let S₁ : Set (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)) :=
    {x | addOrderOf x = 4 ∨ addOrderOf x = 4 * p₂}
  let P : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂) → Prop :=
    fun u ↦ ¬ (2 • u.1 = 0 ∧ p₂ • u.2 = 0) ∧ ¬ (addOrderOf u.1 = 4 ∧ p₂ • u.2 = 0)
  have hdisc := poeAddGraph_two_pow_prod_prime_pow_not_connected (n₁ := n₁) (n₂ := n₂)
    hp₂ hp2 (by omega) hn₂ (Or.inl hn₁)
  have hzero := poeAddGraph_two_pow_prod_prime_pow_zeroComponent (n₁ := n₁) (n₂ := n₂)
    hp₂ hp2 (by omega) hn₂
  have hord4 := poeAddGraph_two_pow_prod_prime_pow_order_four_component (n₁ := n₁) (n₂ := n₂)
    hp₂ hp2 hn₁ hn₂
  let a : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 2) : ℕ) : ZMod (2 ^ n₁))
  have ha4 : addOrderOf a = 4 := (addOrderOf_eq_four_zmod_two_pow_iff hn₁ a).mpr (Or.inl rfl)
  have ha0 : addOrderOf (a, (0 : ZMod (p₂ ^ n₂))) = 4 := by
    have := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 0) hp₂ hp2
      (a, (0 : ZMod (p₂ ^ n₂)))).mpr ⟨by simpa using ha4, by simp⟩
    simpa using this
  have ha_mem : (a, (0 : ZMod (p₂ ^ n₂))) ∈ S₁ := Or.inl ha0
  let c₁ := G.connectedComponentMk (a, 0)
  have hc₁_prop := hord4.1 (a, 0) ha_mem
  have hc₁_ne : c₁ ≠ G.connectedComponentMk 0 := fun h ↦ by
    have hmem : (a, (0 : ZMod (p₂ ^ n₂))) ∈ (G.connectedComponentMk 0).supp :=
      (ConnectedComponent.mem_supp_iff _ _).mpr h
    rw [hzero.1] at hmem
    have := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hmem.1
    rw [ha4] at this
    omega
  have hc₁_uniq : ∃! c : G.ConnectedComponent,
      c.supp = S₁ ∧ Nat.card c = 2 * p₂ ∧ c ≠ G.connectedComponentMk 0 := by
    refine ⟨c₁, ⟨hc₁_prop.1, hc₁_prop.2, hc₁_ne⟩, ?_⟩
    rintro c ⟨hsupp, _, _⟩
    have hmem : (a, (0 : ZMod (p₂ ^ n₂))) ∈ c.supp := by rw [hsupp]; exact ha_mem
    exact ((ConnectedComponent.mem_supp_iff c _).mp hmem).symm
  have hP_comp : ∀ u, P u → Nat.card (G.connectedComponentMk u) = 4 * p₂ ∧
      (∀ y ∈ (G.connectedComponentMk u).supp, G.degree y = p₂) ∧
      ∀ [(G.connectedComponentMk u).toSimpleGraph.LocallyFinite],
        (G.connectedComponentMk u).toSimpleGraph.IsRegularOfDegree p₂ := fun u hu ↦
    poeAddGraph_two_pow_prod_prime_pow_higher_component hp₂ hp2 (by omega) hn₂ hu.1 hu.2
  have hP_count := ncard_components_of_pred_uniform_card P (4 * p₂) (by positivity)
    (higher_predicate_closed hp₂ hp2 (by omega)) (fun u hu ↦ (hP_comp u hu).1)
  have hfilter_card : (Finset.univ.filter P).card =
      4 * p₂ * (2 ^ (n₁ - 2) * p₂ ^ (n₂ - 1) - 1) := by
    have hf := card_higher_filter_two_pow_prod_prime_pow (n₁ := n₁) (n₂ := n₂)
      hp₂ (by omega : 1 ≤ n₁) hn₂
    simp only [hn₁, ↓reduceIte] at hf
    exact hf
  have hP_eq : Nat.card {c : G.ConnectedComponent // ∃ u, P u ∧ G.connectedComponentMk u = c} =
      2 ^ (n₁ - 2) * p₂ ^ (n₂ - 1) - 1 := by
    rw [hP_count.2, hfilter_card, Nat.mul_div_cancel_left _ (by positivity)]
  have htotal : Nat.card G.ConnectedComponent = 2 ^ (n₁ - 2) * p₂ ^ (n₂ - 1) + 1 := by
    let c₀ := G.connectedComponentMk 0
    have hbij : {c : G.ConnectedComponent // c ≠ c₀ ∧ c ≠ c₁} ≃
        {c : G.ConnectedComponent // ∃ u, P u ∧ G.connectedComponentMk u = c} :=
      { toFun := fun ⟨c, hc0, hc1⟩ ↦ ⟨c, by
          obtain ⟨u, rfl⟩ := c.exists_rep
          refine ⟨u, ⟨?_, ?_⟩, rfl⟩
          · intro hu0
            have hmem0 : u ∈ c₀.supp := by rw [hzero.1]; exact hu0
            exact hc0 ((ConnectedComponent.mem_supp_iff _ _).mp hmem0)
          · intro ⟨hu1, hu2⟩
            have hu_mem : u ∈ S₁ := by
              rcases hp₂.eq_one_or_self_of_dvd _ (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hu2) with
                  h1 | hp
              · left; simpa using (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 0)
                  hp₂ hp2 u).mpr ⟨by simpa using hu1, by simpa using h1⟩
              · right; simpa using (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 1)
                  hp₂ hp2 u).mpr ⟨by simpa using hu1, by simpa using hp⟩
            have hc_mem : u ∈ c₁.supp := by rw [hc₁_prop.1]; exact hu_mem
            exact hc1 ((ConnectedComponent.mem_supp_iff _ _).mp hc_mem)⟩
        invFun := fun ⟨c, hc⟩ ↦ ⟨c,
          fun heq ↦ by
            obtain ⟨u, hu, hcu⟩ := hc
            have hmem0 : u ∈ c₀.supp := (ConnectedComponent.mem_supp_iff _ _).mpr (hcu.trans heq)
            rw [hzero.1] at hmem0; exact hu.1 hmem0,
          fun heq ↦ by
            obtain ⟨u, hu, hcu⟩ := hc
            have hmem1 : u ∈ c₁.supp := (ConnectedComponent.mem_supp_iff _ _).mpr (hcu.trans heq)
            rw [hc₁_prop.1] at hmem1
            rcases hmem1 with h4 | h4p
            · have h' := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 0)
                hp₂ hp2 u).mp (by simpa using h4)
              have hu2 : u.2 = 0 := AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using h'.2)
              exact hu.2 ⟨by simpa using h'.1, by rw [hu2, smul_zero]⟩
            · have h' := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 1)
                hp₂ hp2 u).mp (by simpa using h4p)
              exact hu.2 ⟨by simpa using h'.1,
                addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [h'.2]; simp)⟩⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hcard_rest : Fintype.card {c : G.ConnectedComponent // c ≠ c₀ ∧ c ≠ c₁} =
        2 ^ (n₁ - 2) * p₂ ^ (n₂ - 1) - 1 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_congr hbij, hP_eq]
    have hsplit : Fintype.card G.ConnectedComponent =
        2 + Fintype.card {c : G.ConnectedComponent // c ≠ c₀ ∧ c ≠ c₁} := by
      rw [Fintype.card_subtype, show (Finset.univ.filter fun c : G.ConnectedComponent ↦
          c ≠ c₀ ∧ c ≠ c₁) = (Finset.univ.erase c₀).erase c₁ by ext c; simp [and_comm]]
      have hc1_mem : c₁ ∈ Finset.univ.erase c₀ := Finset.mem_erase.mpr ⟨hc₁_ne, Finset.mem_univ _⟩
      have h1 := Finset.card_erase_add_one hc1_mem
      have h2 := Finset.card_erase_add_one (Finset.mem_univ c₀)
      rw [Finset.card_univ] at h2
      omega
    have hpos : 1 ≤ 2 ^ (n₁ - 2) * p₂ ^ (n₂ - 1) :=
      Nat.mul_pos (pow_pos two_pos _) (pow_pos hp₂.pos _)
    rw [Nat.card_eq_fintype_card, hsplit, hcard_rest]
    omega
  exact ⟨hdisc, ⟨hzero.2.1, hzero.2.2.2⟩, hc₁_uniq, hP_eq, hP_comp, htotal⟩

/-- Cyclic-group version of the Section 7 $k = 2$ Structure Theorem for
`poeAddGraph (ZMod (2 ^ n₁ * p₂ ^ n₂))` (`2 ≤ n₁, 1 ≤ n₂`). -/
theorem poeAddGraph_two_pow_mul_prime_pow_structure {p₂ n₁ n₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂] (hn₁ : 2 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    let H := poeAddGraph (ZMod (2 ^ n₁ * p₂ ^ n₂))
    let S₁ : Set (ZMod (2 ^ n₁ * p₂ ^ n₂)) :=
      {x | addOrderOf x = 4 ∨ addOrderOf x = 4 * p₂}
    ¬ H.Connected ∧
      (Nat.card (H.connectedComponentMk 0) = 2 * p₂ ∧
        Nonempty ((H.connectedComponentMk 0).toSimpleGraph ≃g poeAddGraph (ZMod (2 * p₂)))) ∧
      (∃! c₁ : H.ConnectedComponent,
        c₁.supp = S₁ ∧ Nat.card c₁ = 2 * p₂ ∧ c₁ ≠ H.connectedComponentMk 0) ∧
      (∀ c₁ : H.ConnectedComponent, c₁.supp = S₁ →
        Nat.card {c : H.ConnectedComponent // c ≠ H.connectedComponentMk 0 ∧ c ≠ c₁} =
          2 ^ (n₁ - 2) * p₂ ^ (n₂ - 1) - 1 ∧
        ∀ c : H.ConnectedComponent, c ≠ H.connectedComponentMk 0 → c ≠ c₁ →
          Nat.card c = 4 * p₂ ∧ (∀ y ∈ c.supp, H.degree y = p₂) ∧
            ∀ [c.toSimpleGraph.LocallyFinite], c.toSimpleGraph.IsRegularOfDegree p₂) ∧
      Nat.card H.ConnectedComponent = 2 ^ (n₁ - 2) * p₂ ^ (n₂ - 1) + 1 := by
  classical
  let hcop := coprime_two_pow_prime_pow hp₂ hp2 n₁ n₂
  let e := poeAddGraphZModProdIso hcop
  let eAdd := (ZMod.chineseRemainder hcop).toAddEquiv
  let H := poeAddGraph (ZMod (2 ^ n₁ * p₂ ^ n₂))
  let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
  let S₁ : Set (ZMod (2 ^ n₁ * p₂ ^ n₂)) :=
    {x | addOrderOf x = 4 ∨ addOrderOf x = 4 * p₂}
  have hst := poeAddGraph_two_pow_prod_prime_pow_structure (n₁ := n₁) (n₂ := n₂)
    hp₂ hp2 hn₁ hn₂
  have hzero := poeAddGraph_two_pow_mul_prime_pow_zeroComponent (n₁ := n₁) (n₂ := n₂)
    hp₂ hp2 (by omega) hn₂
  let eComp := compEquivOfIso e
  have heComp0 : eComp (H.connectedComponentMk 0) = G.connectedComponentMk 0 := by
    change ConnectedComponent.map e.toHom (H.connectedComponentMk 0) = G.connectedComponentMk 0
    rw [ConnectedComponent.map_mk]
    change G.connectedComponentMk (e 0) = G.connectedComponentMk 0
    rw [poeAddGraphZModProdIso_zero hcop]
  have he_ord : ∀ x : ZMod (2 ^ n₁ * p₂ ^ n₂), addOrderOf (e x) = addOrderOf x := fun x ↦ by
    rw [poeAddGraphZModProdIso_apply]; exact eAdd.addOrderOf_eq x
  obtain ⟨c₁G, ⟨hc₁G_supp, hc₁G_card, hc₁G_ne⟩, _⟩ := hst.2.2.1
  let c₁H := eComp.symm c₁G
  have hc₁H_supp : c₁H.supp = S₁ := by
    ext x
    have : x ∈ c₁H.supp ↔ e x ∈ c₁G.supp := by
      have h1 := compEquivOfIso_supp e c₁H
      change (eComp c₁H).supp = e '' c₁H.supp at h1
      rw [eComp.apply_symm_apply] at h1
      rw [h1]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ (e.injective hyx) ▸ hy⟩
    rw [this, hc₁G_supp]
    simp [S₁, he_ord]
  have hc₁H_ne : c₁H ≠ H.connectedComponentMk 0 := fun h ↦
    hc₁G_ne (by rw [← heComp0, ← h]; exact (eComp.apply_symm_apply c₁G).symm)
  have hc₁H_eq : ∀ c : H.ConnectedComponent, c.supp = S₁ → c = c₁H := fun c hc_supp ↦ by
    obtain ⟨x, rfl⟩ := c.exists_rep
    have hx : x ∈ c₁H.supp := by
      rw [hc₁H_supp, ← hc_supp]
      exact (ConnectedComponent.mem_supp_iff _ _).mpr rfl
    exact (ConnectedComponent.mem_supp_iff c₁H x).mp hx
  have hc₁H_uniq : ∃! c₁ : H.ConnectedComponent,
      c₁.supp = S₁ ∧ Nat.card c₁ = 2 * p₂ ∧ c₁ ≠ H.connectedComponentMk 0 := by
    refine ⟨c₁H, ⟨hc₁H_supp, (compEquivOfIso_card e c₁H).trans
      (by simpa [c₁H, eComp] using hc₁G_card), hc₁H_ne⟩, ?_⟩
    rintro c ⟨hc_supp, _, _⟩
    exact hc₁H_eq c hc_supp
  have hcard_H : Nat.card H.ConnectedComponent = 2 ^ (n₁ - 2) * p₂ ^ (n₂ - 1) + 1 := by
    rw [Nat.card_congr eComp]
    exact hst.2.2.2.2.2
  have hdisc_H : ¬ H.Connected :=
    poeAddGraph_two_pow_mul_prime_pow_not_connected (n₁ := n₁) (n₂ := n₂)
      hp₂ hp2 (by omega) hn₂ (Or.inl hn₁)
  refine ⟨hdisc_H, ⟨hzero.1, hzero.2⟩, hc₁H_uniq, ?_, hcard_H⟩
  intro c₁ hc₁_supp
  have hc₁_eq : c₁ = c₁H := hc₁H_eq c₁ hc₁_supp
  subst hc₁_eq
  let c₀H := H.connectedComponentMk 0
  have hrest_card :
      Nat.card {c : H.ConnectedComponent // c ≠ c₀H ∧ c ≠ c₁H} =
        2 ^ (n₁ - 2) * p₂ ^ (n₂ - 1) - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      show (Finset.univ.filter fun c : H.ConnectedComponent ↦ c ≠ c₀H ∧ c ≠ c₁H) =
        (Finset.univ.erase c₀H).erase c₁H by ext c; simp [and_comm]]
    have hc1_mem : c₁H ∈ Finset.univ.erase c₀H := Finset.mem_erase.mpr ⟨hc₁H_ne, Finset.mem_univ _⟩
    have h1 := Finset.card_erase_add_one hc1_mem
    have h2 := Finset.card_erase_add_one (Finset.mem_univ c₀H)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard_H] at h2
    set N := 2 ^ (n₁ - 2) * p₂ ^ (n₂ - 1)
    omega
  refine ⟨hrest_card, fun c hc0 hc1 ↦ ?_⟩
  obtain ⟨u, rfl⟩ := c.exists_rep
  have hzeroG := poeAddGraph_two_pow_prod_prime_pow_zeroComponent (n₁ := n₁) (n₂ := n₂)
    hp₂ hp2 (by omega) hn₂
  have hPu : ¬ (2 • (e u).1 = 0 ∧ p₂ • (e u).2 = 0) ∧
      ¬ (addOrderOf (e u).1 = 4 ∧ p₂ • (e u).2 = 0) := by
    constructor
    · intro h0
      have hmem : e u ∈ (G.connectedComponentMk 0).supp := by rw [hzeroG.1]; exact h0
      have hGeq : G.connectedComponentMk (e u) = G.connectedComponentMk 0 :=
        (ConnectedComponent.mem_supp_iff _ _).mp hmem
      have hHeq : eComp (H.connectedComponentMk u) = eComp c₀H := by
        rw [heComp0]
        change ConnectedComponent.map e.toHom (H.connectedComponentMk u) = G.connectedComponentMk 0
        rw [ConnectedComponent.map_mk]
        exact hGeq
      exact hc0 (eComp.injective hHeq)
    · rintro ⟨h4, hp⟩
      have hmemG : e u ∈ c₁G.supp := by
        rw [hc₁G_supp]
        rcases hp₂.eq_one_or_self_of_dvd _ (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hp) with h1 | hp'
        · left
          simpa using (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 0)
            hp₂ hp2 (e u)).mpr ⟨by simpa using h4, by simpa using h1⟩
        · right
          simpa using (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 1)
            hp₂ hp2 (e u)).mpr ⟨by simpa using h4, by simpa using hp'⟩
      have hGeq : G.connectedComponentMk (e u) = c₁G :=
        (ConnectedComponent.mem_supp_iff _ _).mp hmemG
      have hHeq : eComp (H.connectedComponentMk u) = eComp c₁H := by
        have hc1' : eComp c₁H = c₁G := eComp.apply_symm_apply c₁G
        rw [hc1']
        change ConnectedComponent.map e.toHom (H.connectedComponentMk u) = c₁G
        rw [ConnectedComponent.map_mk]
        exact hGeq
      exact hc1 (eComp.injective hHeq)
  have hGu := hst.2.2.2.2.1 (e u) hPu
  have hc_card : Nat.card (H.connectedComponentMk u) = 4 * p₂ := by
    rw [compEquivOfIso_card e]
    change Nat.card (ConnectedComponent.map e.toHom (H.connectedComponentMk u)) = 4 * p₂
    rw [ConnectedComponent.map_mk]
    exact hGu.1
  have hc_deg : ∀ y ∈ (H.connectedComponentMk u).supp, H.degree y = p₂ := by
    intro y hy
    rw [iso_degree_eq e y]
    have hey : e y ∈ (G.connectedComponentMk (e u)).supp := by
      have hs := compEquivOfIso_supp e (H.connectedComponentMk u)
      change (eComp (H.connectedComponentMk u)).supp = e '' (H.connectedComponentMk u).supp at hs
      change e y ∈ (eComp (H.connectedComponentMk u)).supp
      rw [hs]
      exact ⟨y, hy, rfl⟩
    exact hGu.2.1 (e y) hey
  refine ⟨hc_card, hc_deg, fun v ↦ ?_⟩
  rw [degree_connectedComponent_toSimpleGraph _ v]
  exact hc_deg v.1 v.2

/-- Section 7 companion theorem for `n₁ = 1, 2 ≤ n₂`: in `poeAddGraph (ZMod 2 × ZMod (p₂ ^ n₂))`,
there is no order-`4` component; besides the `2 * p₂`-vertex zero component isomorphic to
`poeAddGraph (ZMod (2 * p₂))`, there are `(p₂ ^ (n₂ - 1) - 1) / 2` `p₂`-regular components each of
cardinality `4 * p₂`, giving `(p₂ ^ (n₂ - 1) - 1) / 2 + 1` connected components in total. -/
theorem poeAddGraph_two_mul_prime_pow_structure {p₂ n₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂] (hn₂ : 2 ≤ n₂) :
    let G := poeAddGraph (ZMod 2 × ZMod (p₂ ^ n₂))
    ¬ G.Connected ∧
      (Nat.card (G.connectedComponentMk 0) = 2 * p₂ ∧
        Nonempty ((G.connectedComponentMk 0).toSimpleGraph ≃g poeAddGraph (ZMod (2 * p₂)))) ∧
      Nat.card {c : G.ConnectedComponent // c ≠ G.connectedComponentMk 0} =
        (p₂ ^ (n₂ - 1) - 1) / 2 ∧
      (∀ c : G.ConnectedComponent, c ≠ G.connectedComponentMk 0 →
        Nat.card c = 4 * p₂ ∧
          (∀ y ∈ c.supp, G.degree y = p₂) ∧
          ∀ [c.toSimpleGraph.LocallyFinite], c.toSimpleGraph.IsRegularOfDegree p₂) ∧
      Nat.card G.ConnectedComponent = (p₂ ^ (n₂ - 1) - 1) / 2 + 1 := by
  classical
  have hn1 : (1 : ℕ) ≤ 1 := le_rfl
  let G := poeAddGraph (ZMod (2 ^ 1) × ZMod (p₂ ^ n₂))
  let P : ZMod (2 ^ 1) × ZMod (p₂ ^ n₂) → Prop :=
    fun u ↦ ¬ (2 • u.1 = 0 ∧ p₂ • u.2 = 0) ∧ ¬ (addOrderOf u.1 = 4 ∧ p₂ • u.2 = 0)
  have hdisc := poeAddGraph_two_pow_prod_prime_pow_not_connected (n₁ := 1) (n₂ := n₂)
    hp₂ hp2 hn1 (by omega) (Or.inr hn₂)
  have hzero := poeAddGraph_two_pow_prod_prime_pow_zeroComponent (n₁ := 1) (n₂ := n₂)
    hp₂ hp2 hn1 (by omega)
  have hP_comp : ∀ u, P u → Nat.card (G.connectedComponentMk u) = 4 * p₂ ∧
      (∀ y ∈ (G.connectedComponentMk u).supp, G.degree y = p₂) ∧
      ∀ [(G.connectedComponentMk u).toSimpleGraph.LocallyFinite],
        (G.connectedComponentMk u).toSimpleGraph.IsRegularOfDegree p₂ := fun u hu ↦
    poeAddGraph_two_pow_prod_prime_pow_higher_component hp₂ hp2 hn1 (by omega) hu.1 hu.2
  have hP_count := ncard_components_of_pred_uniform_card P (4 * p₂) (by positivity)
    (higher_predicate_closed hp₂ hp2 hn1) (fun u hu ↦ (hP_comp u hu).1)
  have hfilter_card : (Finset.univ.filter P).card = 2 * p₂ * (p₂ ^ (n₂ - 1) - 1) := by
    have hf := card_higher_filter_two_pow_prod_prime_pow (n₁ := 1) (n₂ := n₂) hp₂ hn1 (by omega)
    have hnot2 : ¬ (2 ≤ (1 : ℕ)) := by decide
    simp only [hnot2, ↓reduceIte] at hf
    exact hf
  have hodd : p₂ % 2 = 1 := hp₂.eq_two_or_odd.resolve_left (by omega)
  have hpow_odd : p₂ ^ (n₂ - 1) % 2 = 1 := by
    rw [Nat.pow_mod, hodd, one_pow]; norm_num
  have hdiv2 : 2 * ((p₂ ^ (n₂ - 1) - 1) / 2) = p₂ ^ (n₂ - 1) - 1 := by omega
  have hfilter_mul : 2 * p₂ * (p₂ ^ (n₂ - 1) - 1) = 4 * p₂ * ((p₂ ^ (n₂ - 1) - 1) / 2) := by
    calc 2 * p₂ * (p₂ ^ (n₂ - 1) - 1)
        = 2 * p₂ * (2 * ((p₂ ^ (n₂ - 1) - 1) / 2)) := by rw [hdiv2]
      _ = 4 * p₂ * ((p₂ ^ (n₂ - 1) - 1) / 2) := by ring
  have hP_eq : Nat.card {c : G.ConnectedComponent // ∃ u, P u ∧ G.connectedComponentMk u = c} =
      (p₂ ^ (n₂ - 1) - 1) / 2 := by
    rw [hP_count.2, hfilter_card, hfilter_mul, Nat.mul_div_cancel_left _ (by positivity)]
  have hno4 : ∀ a : ZMod (2 ^ 1), addOrderOf a ≠ 4 := fun a h4 ↦ by
    have hd : 4 ∣ 2 ^ 1 := h4 ▸ (by simpa [Nat.card_zmod] using addOrderOf_dvd_natCard a)
    norm_num at hd
  let c₀ := G.connectedComponentMk 0
  have hbij : {c : G.ConnectedComponent // c ≠ c₀} ≃
      {c : G.ConnectedComponent // ∃ u, P u ∧ G.connectedComponentMk u = c} :=
    { toFun := fun ⟨c, hc0⟩ ↦ ⟨c, by
        obtain ⟨u, rfl⟩ := c.exists_rep
        refine ⟨u, ⟨fun h0 ↦ hc0 ?_, fun ⟨h4, _⟩ ↦ hno4 u.1 h4⟩, rfl⟩
        have hmem : u ∈ c₀.supp := by rw [hzero.1]; exact h0
        exact (ConnectedComponent.mem_supp_iff _ _).mp hmem⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨c, fun heq ↦ by
        obtain ⟨u, hu, hcu⟩ := hc
        have hmem : u ∈ c₀.supp := (ConnectedComponent.mem_supp_iff _ _).mpr (hcu.trans heq)
        rw [hzero.1] at hmem
        exact hu.1 hmem⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hne0_card : Nat.card {c : G.ConnectedComponent // c ≠ c₀} = (p₂ ^ (n₂ - 1) - 1) / 2 := by
    rw [Nat.card_congr hbij, hP_eq]
  have hne0_props : ∀ c : G.ConnectedComponent, c ≠ c₀ →
      Nat.card c = 4 * p₂ ∧ (∀ y ∈ c.supp, G.degree y = p₂) ∧
        ∀ [c.toSimpleGraph.LocallyFinite], c.toSimpleGraph.IsRegularOfDegree p₂ := by
    intro c hc0
    obtain ⟨u, rfl⟩ := c.exists_rep
    refine hP_comp u ⟨fun h0 ↦ hc0 ?_, fun ⟨h4, _⟩ ↦ hno4 u.1 h4⟩
    have hmem : u ∈ c₀.supp := by rw [hzero.1]; exact h0
    exact (ConnectedComponent.mem_supp_iff _ _).mp hmem
  have htotal : Nat.card G.ConnectedComponent = (p₂ ^ (n₂ - 1) - 1) / 2 + 1 := by
    rw [Nat.card_eq_fintype_card]
    have hsplit := Finset.card_erase_add_one (Finset.mem_univ c₀)
    have hsub : (Finset.univ.erase c₀).card =
        Nat.card {c : G.ConnectedComponent // c ≠ c₀} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext c; simp
    rw [Finset.card_univ] at hsplit
    rw [← hsplit, hsub, hne0_card]
  simpa [G, pow_one] using
    (show ¬ G.Connected ∧
      (Nat.card (G.connectedComponentMk 0) = 2 * p₂ ∧
        Nonempty ((G.connectedComponentMk 0).toSimpleGraph ≃g poeAddGraph (ZMod (2 * p₂)))) ∧
      Nat.card {c : G.ConnectedComponent // c ≠ G.connectedComponentMk 0} =
        (p₂ ^ (n₂ - 1) - 1) / 2 ∧
      (∀ c : G.ConnectedComponent, c ≠ G.connectedComponentMk 0 →
        Nat.card c = 4 * p₂ ∧ (∀ y ∈ c.supp, G.degree y = p₂) ∧
          ∀ [c.toSimpleGraph.LocallyFinite], c.toSimpleGraph.IsRegularOfDegree p₂) ∧
      Nat.card G.ConnectedComponent = (p₂ ^ (n₂ - 1) - 1) / 2 + 1 from
    ⟨hdisc, ⟨hzero.2.1, hzero.2.2.2⟩, hne0_card, hne0_props, htotal⟩)

/-- Cyclic-group version of the Section 7 companion theorem for `n₁ = 1, 2 ≤ n₂`:
`poeAddGraph (ZMod (2 * p₂ ^ n₂))`. -/
theorem poeAddGraph_two_mul_prime_pow_structure_zmod {p₂ n₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂] (hn₂ : 2 ≤ n₂) :
    let H := poeAddGraph (ZMod (2 * p₂ ^ n₂))
    ¬ H.Connected ∧
      (Nat.card (H.connectedComponentMk 0) = 2 * p₂ ∧
        Nonempty ((H.connectedComponentMk 0).toSimpleGraph ≃g poeAddGraph (ZMod (2 * p₂)))) ∧
      Nat.card {c : H.ConnectedComponent // c ≠ H.connectedComponentMk 0} =
        (p₂ ^ (n₂ - 1) - 1) / 2 ∧
      (∀ c : H.ConnectedComponent, c ≠ H.connectedComponentMk 0 →
        Nat.card c = 4 * p₂ ∧
          (∀ y ∈ c.supp, H.degree y = p₂) ∧
          ∀ [c.toSimpleGraph.LocallyFinite], c.toSimpleGraph.IsRegularOfDegree p₂) ∧
      Nat.card H.ConnectedComponent = (p₂ ^ (n₂ - 1) - 1) / 2 + 1 := by
  classical
  have hcop : Nat.Coprime 2 (p₂ ^ n₂) := by
    simpa using coprime_two_pow_prime_pow hp₂ hp2 1 n₂
  let e := poeAddGraphZModProdIso hcop
  let H := poeAddGraph (ZMod (2 * p₂ ^ n₂))
  let G := poeAddGraph (ZMod 2 × ZMod (p₂ ^ n₂))
  have hst := poeAddGraph_two_mul_prime_pow_structure hp₂ hp2 hn₂
  let eComp := compEquivOfIso e
  have heComp0 : eComp (H.connectedComponentMk 0) = G.connectedComponentMk 0 := by
    change ConnectedComponent.map e.toHom (H.connectedComponentMk 0) = G.connectedComponentMk 0
    rw [ConnectedComponent.map_mk]
    change G.connectedComponentMk (e 0) = G.connectedComponentMk 0
    rw [poeAddGraphZModProdIso_zero hcop]
  let iso0 := isoZeroComponentOfIso e (poeAddGraphZModProdIso_zero hcop)
  have hdisc : ¬ H.Connected := fun hconn ↦
    hst.1 ⟨fun x y ↦ by simpa using (hconn.preconnected (e.symm x) (e.symm y)).map e.toHom⟩
  have hzero_H : Nat.card (H.connectedComponentMk 0) = 2 * p₂ ∧
      Nonempty ((H.connectedComponentMk 0).toSimpleGraph ≃g poeAddGraph (ZMod (2 * p₂))) := by
    obtain ⟨hiso⟩ := hst.2.1.2
    exact ⟨by rw [Nat.card_congr iso0.toEquiv, hst.2.1.1], ⟨iso0.trans hiso⟩⟩
  have hbij_ne0 :
      {c : H.ConnectedComponent // c ≠ H.connectedComponentMk 0} ≃
        {c : G.ConnectedComponent // c ≠ G.connectedComponentMk 0} :=
    { toFun := fun ⟨c, hc⟩ ↦ ⟨eComp c, fun heq ↦ hc (eComp.injective (heq.trans heComp0.symm))⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨eComp.symm c, fun heq ↦ hc (by
        rw [← heComp0, ← heq, eComp.apply_symm_apply])⟩
      left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (eComp.left_inv c)
      right_inv := fun ⟨c, _⟩ ↦ Subtype.ext (eComp.right_inv c) }
  refine ⟨hdisc, hzero_H, ?_, ?_, ?_⟩
  · rw [Nat.card_congr hbij_ne0, hst.2.2.1]
  · intro c hc0
    have hcG0 : eComp c ≠ G.connectedComponentMk 0 := fun h ↦
      hc0 (eComp.injective (h.trans heComp0.symm))
    have hprops := hst.2.2.2.1 (eComp c) hcG0
    have hdeg : ∀ y ∈ c.supp, H.degree y = p₂ := fun y hy ↦ by
      rw [iso_degree_eq e y]
      have hs := compEquivOfIso_supp e c
      change (eComp c).supp = e '' c.supp at hs
      exact hprops.2.1 (e y) (by rw [hs]; exact ⟨y, hy, rfl⟩)
    refine ⟨(compEquivOfIso_card e c).trans hprops.1, hdeg, fun v ↦ ?_⟩
    rw [degree_connectedComponent_toSimpleGraph _ v]
    exact hdeg v.1 v.2
  · rw [Nat.card_congr eComp, hst.2.2.2.2]

/-- Concrete verification for Figure 5 (`\label{Z_2_2_3_2_POE_Graph}`, `POE_GROUP_WISE.tex`,
lines 1252–1389): `poeAddGraph (ZMod 4 × ZMod 9)` and `poeAddGraph (ZMod 36)` are disconnected with
`4` connected components — the `6`-vertex `0`-component isomorphic to `poeAddGraph (ZMod 6)`, the
`6`-vertex order-`{4, 12}` component of `(1, 0)`, and two `3`-regular `12`-vertex components at
`(0, 1)` (order `9` / `18`) and `(1, 1)` (order `36`) — plus concrete edge witnesses from Figure 5.
-/
theorem fig5_zmod_36_checks :
    let G := poeAddGraph (ZMod 4 × ZMod 9)
    let H := poeAddGraph (ZMod 36)
    ¬ G.Connected ∧ ¬ H.Connected ∧
      Nat.card G.ConnectedComponent = 4 ∧ Nat.card H.ConnectedComponent = 4 ∧
      Nat.card (G.connectedComponentMk (0, 0)) = 6 ∧
      Nonempty ((G.connectedComponentMk (0, 0)).toSimpleGraph ≃g poeAddGraph (ZMod 6)) ∧
      Nat.card (G.connectedComponentMk (1, 0)) = 6 ∧
      G.connectedComponentMk (1, 0) ≠ G.connectedComponentMk (0, 0) ∧
      Nat.card (G.connectedComponentMk (0, 1)) = 12 ∧
      (∀ y ∈ (G.connectedComponentMk (0, 1)).supp, G.degree y = 3) ∧
      Nat.card (G.connectedComponentMk (1, 1)) = 12 ∧
      (∀ y ∈ (G.connectedComponentMk (1, 1)).supp, G.degree y = 3) ∧
      G.connectedComponentMk (0, 1) ≠ G.connectedComponentMk (1, 1) ∧
      G.Adj (0, 0) (2, 0) ∧ G.Adj (1, 0) (3, 3) ∧
      G.Adj (1, 4) (3, 2) ∧ G.Adj (1, 8) (1, 1) := by
  have hp3 : Nat.Prime 3 := by decide
  have hp2 : 2 < 3 := by decide
  have hstG := poeAddGraph_two_pow_prod_prime_pow_structure (p₂ := 3) (n₁ := 2) (n₂ := 2)
    hp3 hp2 (by omega) (by omega)
  have hstH := poeAddGraph_two_pow_mul_prime_pow_structure (p₂ := 3) (n₁ := 2) (n₂ := 2)
    hp3 hp2 (by omega) (by omega)
  let G := poeAddGraph (ZMod 4 × ZMod 9)
  let H := poeAddGraph (ZMod 36)
  have hG4 : Nat.card G.ConnectedComponent = 4 := by
    simpa [show (2 : ℕ) ^ (2 - 2) * 3 ^ (2 - 1) + 1 = 4 by norm_num] using hstG.2.2.2.2.2
  have hH4 : Nat.card H.ConnectedComponent = 4 := by
    simpa [show (2 : ℕ) ^ (2 - 2) * 3 ^ (2 - 1) + 1 = 4 by norm_num] using hstH.2.2.2.2
  have h1_4 : addOrderOf (1 : ZMod (2 ^ 2)) = 2 ^ 2 := by simp
  have h0_4 : addOrderOf (0 : ZMod (2 ^ 2)) = 2 ^ 0 := by simp
  have h1_9 : addOrderOf (1 : ZMod (3 ^ 2)) = 3 ^ 2 := by simp
  have h0_9 : addOrderOf (0 : ZMod (3 ^ 2)) = 3 ^ 0 := by simp
  have hord10 : addOrderOf ((1, 0) : ZMod 4 × ZMod 9) = 4 := by
    have := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (n₁ := 2) (n₂ := 2)
      (k₁ := 2) (k₂ := 0) hp3 hp2 (1, 0)).mpr ⟨h1_4, h0_9⟩
    simpa using this
  have hord01 : addOrderOf ((0, 1) : ZMod 4 × ZMod 9) = 9 := by
    have := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (n₁ := 2) (n₂ := 2)
      (k₁ := 0) (k₂ := 2) hp3 hp2 (0, 1)).mpr ⟨h0_4, h1_9⟩
    simpa using this
  have hord11 : addOrderOf ((1, 1) : ZMod 4 × ZMod 9) = 36 := by
    have := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (n₁ := 2) (n₂ := 2)
      (k₁ := 2) (k₂ := 2) hp3 hp2 (1, 1)).mpr ⟨h1_4, h1_9⟩
    simpa using this
  have hc01 := poeAddGraph_two_pow_prod_prime_pow_component_order_prime_pow
    (p₂ := 3) (n₁ := 2) (n₂ := 2) (k₂ := 2) hp3 hp2 (by omega) (by omega) le_rfl
    (by simpa using hord01)
  have hc11 := poeAddGraph_two_pow_prod_prime_pow_component_order_two_pow_mul_prime_pow
    (p₂ := 3) (n₁ := 2) (n₂ := 2) (k₁ := 2) (k₂ := 2) hp3 hp2 (by omega) (by omega)
    le_rfl le_rfl (by simpa using hord11)
  have hord4 := poeAddGraph_two_pow_prod_prime_pow_order_four_component (p₂ := 3) (n₁ := 2)
    (n₂ := 2) hp3 hp2 (by omega) (by omega)
  have hc10_prop := hord4.1 (1, 0) (Or.inl hord10)
  have hc10_ne0 : G.connectedComponentMk (1, 0) ≠ G.connectedComponentMk (0, 0) := by
    obtain ⟨c₁, ⟨hc₁_supp, _, hc₁_ne⟩, _⟩ := hstG.2.2.1
    have hc_eq : G.connectedComponentMk (1, 0) = c₁ := by
      have hmem : (1, 0) ∈ c₁.supp := by rw [hc₁_supp]; exact Or.inl hord10
      exact (ConnectedComponent.mem_supp_iff _ _).mp hmem
    rw [hc_eq]; exact hc₁_ne
  have hc01_ne11 : G.connectedComponentMk (0, 1) ≠ G.connectedComponentMk (1, 1) := by
    intro h
    have hmem : (1, 1) ∈ (G.connectedComponentMk (0, 1)).supp :=
      (ConnectedComponent.mem_supp_iff _ _).mpr h.symm
    have := hc01.2.2.1 (1, 1) hmem
    rw [hord11] at this; norm_num at this
  have hadj1 : G.Adj (0, 0) (2, 0) := by
    change (poeAddGraph (ZMod (2 ^ 2) × ZMod (3 ^ 2))).Adj (0, 0) (2, 0)
    rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff (n₁ := 2) (n₂ := 2) hp3 hp2 (by omega)]
    exact ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩
  have hadj2 : G.Adj (1, 0) (3, 3) := by
    change (poeAddGraph (ZMod (2 ^ 2) × ZMod (3 ^ 2))).Adj (1, 0) (3, 3)
    rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff (n₁ := 2) (n₂ := 2) hp3 hp2 (by omega)]
    refine ⟨by decide, Or.inr ⟨by decide, (addOrderOf_eq_prime_iff_zmod hp3 _).mpr ?_⟩⟩
    exact ⟨by decide, by decide⟩
  have hadj3 : G.Adj (1, 4) (3, 2) := by
    change (poeAddGraph (ZMod (2 ^ 2) × ZMod (3 ^ 2))).Adj (1, 4) (3, 2)
    rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff (n₁ := 2) (n₂ := 2) hp3 hp2 (by omega)]
    refine ⟨by decide, Or.inr ⟨by decide, (addOrderOf_eq_prime_iff_zmod hp3 _).mpr ?_⟩⟩
    exact ⟨by decide, by decide⟩
  have hadj4 : G.Adj (1, 8) (1, 1) := by
    change (poeAddGraph (ZMod (2 ^ 2) × ZMod (3 ^ 2))).Adj (1, 8) (1, 1)
    rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff (n₁ := 2) (n₂ := 2) hp3 hp2 (by omega)]
    exact ⟨by decide, Or.inl ⟨by decide, by decide⟩⟩
  have hz0_card : Nat.card (G.connectedComponentMk (0, 0)) = 6 := hstG.2.1.1
  have hz0_iso : Nonempty ((G.connectedComponentMk (0, 0)).toSimpleGraph ≃g poeAddGraph (ZMod 6)) :=
    hstG.2.1.2
  exact ⟨hstG.1, hstH.1, hG4, hH4, hz0_card, hz0_iso,
    by simpa using hc10_prop.2, hc10_ne0,
    by simpa using hc01.2.1, hc01.2.2.2.2.2.1,
    by simpa using hc11.2.1, hc11.2.2.1,
    hc01_ne11, hadj1, hadj2, hadj3, hadj4⟩

end StructureTheoremsAndFig5

end Papers.arxiv_2603_19669
