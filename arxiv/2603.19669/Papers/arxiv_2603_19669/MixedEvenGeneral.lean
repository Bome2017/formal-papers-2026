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

public import Papers.arxiv_2603_19669.MixedEvenGeneralHigher

/-!
# Mixed Even Groups $\Gamma(\mathbb{Z}_{2^{n_1} p_2^{e_2} \cdots p_k^{e_k}})$: General-$k$ Structure

Final module of the Section 7 general-$k$ formalization of `arXiv:2603.19669v1` (*Structural and
Spectral Properties of Prime Order Element Graph of Finite Abelian Groups*) in both product form
`ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i))` and cyclic CRT form
`ZMod (2 ^ n₁ * ∏ i : Fin m, p i ^ e i)` (`1 ≤ m`, pairwise distinct odd primes `p : Fin m → ℕ`,
`∀ i, 1 ≤ e i`, `1 ≤ n₁`):

1. **General-$k$ Structure Theorem (`2 ≤ n₁`)**: `poeAddGraph_mixedEven_structure` and
   `poeAddGraph_mixedEven_zmod_structure` decompose the graph into $C^{(0)}$, $C^{(1)}$, and
   `2 ^ (n₁ - 2) * (∏ i, p i ^ (e i - 1)) - 1` higher `(∑ i, p i) + 1 - m`-regular components of
   cardinality `4 * ∏ i, p i`.
2. **Companion general-$k$ theorem (`n₁ = 1`, `∃ i, 2 ≤ e i`)**:
   `poeAddGraph_mixedEven_n1_one_structure` and `poeAddGraph_mixedEven_n1_one_zmod_structure` yield
   `((∏ i, p i ^ (e i - 1)) - 1) / 2` higher regular components beyond $C^{(0)}$.
3. **Concrete check (`ZMod 120`)**: `zmod_120_structure_check` verifies `n₁ = 3, p = ![3, 5]`
   with order `60 = 4 * 3 * 5` in $C^{(1)}$ and degree `7 = (3 + 5) + 1 - 2` in the higher
   component.

## Source correspondence

- `POE_GROUP_WISE.tex`, Section 1 lines 85–93 and Section 7 lines 1697–1708.
-/

public section

namespace Papers.arxiv_2603_19669

open SimpleGraph
open scoped Papers.arxiv_2603_19669

/-! ### 1. Component Transfer and Vertex Counting Helpers -/

section IsoTransferAndCounting

private def compEquivOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.ConnectedComponent ≃ H.ConnectedComponent where
  toFun := ConnectedComponent.map e.toHom
  invFun := ConnectedComponent.map e.symm.toHom
  left_inv c := c.ind fun u ↦ by
    change G.connectedComponentMk (e.symm (e u)) = G.connectedComponentMk u; rw [e.symm_apply_apply]
  right_inv c := c.ind fun v ↦ by
    change H.connectedComponentMk (e (e.symm v)) = H.connectedComponentMk v; rw [e.apply_symm_apply]

private lemma compEquivOfIso_supp {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : G.ConnectedComponent) : (compEquivOfIso e c).supp = e '' c.supp := by
  refine c.ind fun u ↦ ?_; ext v
  change H.connectedComponentMk v = ConnectedComponent.map e.toHom (G.connectedComponentMk u) ↔
    ∃ w, G.connectedComponentMk w = G.connectedComponentMk u ∧ e w = v
  simp only [ConnectedComponent.map_mk, ConnectedComponent.eq]
  exact ⟨fun hr ↦ ⟨e.symm v, by simpa using hr.map e.symm.toHom, e.apply_symm_apply v⟩,
    fun ⟨_, hw, hwv⟩ ↦ hwv ▸ hw.map e.toHom⟩

private lemma compEquivOfIso_card {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : G.ConnectedComponent) : Nat.card c = Nat.card (compEquivOfIso e c) := by
  obtain ⟨u, rfl⟩ := c.exists_rep
  refine Nat.card_congr
    { toFun := fun ⟨z, hz⟩ ↦ ⟨e z, by
        change z ∈ (G.connectedComponentMk u).supp at hz
        change e z ∈ (compEquivOfIso e (G.connectedComponentMk u)).supp
        rw [compEquivOfIso_supp]; exact ⟨z, hz, rfl⟩⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, by
        change w ∈ (compEquivOfIso e (G.connectedComponentMk u)).supp at hw
        rw [compEquivOfIso_supp] at hw; obtain ⟨z, hz, hzw⟩ := hw
        rwa [show e.symm w = z by rw [← hzw, e.symm_apply_apply]]⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.apply_symm_apply _) }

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
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.left_inv _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.right_inv _) }
  map_rel_iff' := fun {_ _} ↦ e.map_rel_iff

private lemma card_higher_filter_mixedEven {m n₁ : ℕ} (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) [∀ i, NeZero (p i)] (hn₁ : 1 ≤ n₁) (he : ∀ i, 1 ≤ e i) :
    (Finset.univ.filter fun u : ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i)) ↦
        ¬ (2 • u.1 = 0 ∧ ∀ i, p i • u.2 i = 0) ∧
          ¬ (addOrderOf u.1 = 4 ∧ ∀ i, p i • u.2 i = 0)).card =
      if 2 ≤ n₁ then
        4 * (∏ i : Fin m, p i) * (2 ^ (n₁ - 2) * (∏ i : Fin m, p i ^ (e i - 1)) - 1)
      else
        2 * (∏ i : Fin m, p i) * ((∏ i : Fin m, p i ^ (e i - 1)) - 1) := by
  classical
  have : ∀ i : Fin m, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  let P : ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i)) → Prop := fun u ↦
    ¬ (2 • u.1 = 0 ∧ ∀ i, p i • u.2 i = 0) ∧ ¬ (addOrderOf u.1 = 4 ∧ ∀ i, p i • u.2 i = 0)
  let C : ℕ := (Finset.univ.filter P).card
  change C = _
  let A₀ : Finset (ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i))) :=
    Finset.univ.filter fun u ↦ 2 • u.1 = 0 ∧ ∀ i, p i • u.2 i = 0
  let A₁ : Finset (ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i))) :=
    Finset.univ.filter fun u ↦ addOrderOf u.1 = 4 ∧ ∀ i, p i • u.2 i = 0
  have hdisj : Disjoint A₀ A₁ := Finset.disjoint_left.mpr fun u h0 h1 ↦ by
    simp only [A₀, A₁, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    have := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0.1; rw [h1.1] at this; omega
  have hC_add : C + (A₀ ∪ A₁).card = 2 ^ n₁ * ∏ i : Fin m, p i ^ e i := by
    have huniv : Finset.univ.filter P = (A₀ ∪ A₁)ᶜ := by ext u; simp [P, A₀, A₁]
    dsimp [C]; rw [huniv, Finset.card_compl_add_card, Fintype.card_prod, ZMod.card, Fintype.card_pi]
    simp [ZMod.card]
  have h2_card : (Finset.univ.filter fun a : ZMod (2 ^ n₁) ↦ 2 • a = 0).card = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    simpa using card_filter_prime_pow_nsmul_eq_zero_zmod (p := 2) (n := n₁) (k := 1) hn₁
  have hp_card : (Finset.univ.filter fun b : ∀ i : Fin m, ZMod (p i ^ e i) ↦
      ∀ i, p i • b i = 0).card = ∏ i : Fin m, p i := by
    have hpi : (Finset.univ.filter fun b : ∀ i : Fin m, ZMod (p i ^ e i) ↦
          ∀ i, p i • b i = 0) =
        Fintype.piFinset fun i : Fin m ↦
          Finset.univ.filter fun a : ZMod (p i ^ e i) ↦ p i • a = 0 := by
      ext b; simp [Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have : Fact (p i).Prime := ⟨hp i⟩
    simpa using card_filter_prime_pow_nsmul_eq_zero_zmod (p := p i) (n := e i) (k := 1) (he i)
  have hA0 : A₀.card = 2 * ∏ i : Fin m, p i := by
    have hpi : A₀ = (Finset.univ.filter fun a : ZMod (2 ^ n₁) ↦ 2 • a = 0) ×ˢ
        (Finset.univ.filter fun b : ∀ i : Fin m, ZMod (p i ^ e i) ↦ ∀ i, p i • b i = 0) := by
      ext ⟨a, b⟩; simp [A₀]
    rw [hpi, Finset.card_product, h2_card, hp_card]
  have hprod_split : ∏ i : Fin m, p i ^ e i =
      (∏ i : Fin m, p i) * ∏ i : Fin m, p i ^ (e i - 1) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [← pow_succ', Nat.sub_add_cancel (he i)]
  have hpos_M : 1 ≤ ∏ i : Fin m, p i ^ (e i - 1) :=
    Finset.prod_pos fun i _ ↦ pow_pos (hp i).pos _
  split_ifs with hn2
  · have hA1 : A₁.card = 2 * ∏ i : Fin m, p i := by
      have hpi : A₁ = (Finset.univ.filter fun a : ZMod (2 ^ n₁) ↦ addOrderOf a = 4) ×ˢ
          (Finset.univ.filter fun b : ∀ i : Fin m, ZMod (p i ^ e i) ↦ ∀ i, p i • b i = 0) := by
        ext ⟨a, b⟩; simp [A₁]
      have hdvd4 : 4 ∣ 2 ^ n₁ := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.pow_dvd_pow 2 hn2
      rw [hpi, Finset.card_product, card_filter_addOrderOf_zmod_eq_totient hdvd4,
        show Nat.totient 4 = 2 by decide, hp_card]
    have hpow1 : 2 ^ n₁ = 4 * 2 ^ (n₁ - 2) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.add_sub_of_le hn2]
    rw [Finset.card_union_of_disjoint hdisj, hA0, hA1, hpow1, hprod_split] at hC_add
    have hpos : 1 ≤ 2 ^ (n₁ - 2) * ∏ i : Fin m, p i ^ (e i - 1) :=
      Nat.mul_pos (pow_pos two_pos _) hpos_M
    change C = 4 * (∏ i : Fin m, p i) * (2 ^ (n₁ - 2) * (∏ i : Fin m, p i ^ (e i - 1)) - 1)
    zify [hpos] at hC_add ⊢; linarith
  · have hA1_empty : A₁ = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
      have hn1_eq : n₁ = 1 := by omega
      dsimp only [A₁] at hu; rw [Finset.mem_filter] at hu
      have hd : 4 ∣ 2 ^ n₁ := hu.2.1 ▸ (by simpa [Nat.card_zmod] using addOrderOf_dvd_natCard u.1)
      rw [hn1_eq] at hd; norm_num at hd
    have hn1_eq : n₁ = 1 := by omega
    rw [Finset.card_union_of_disjoint hdisj, hA0, hA1_empty, Finset.card_empty, add_zero,
      hn1_eq, pow_one, hprod_split] at hC_add
    change C = 2 * (∏ i : Fin m, p i) * ((∏ i : Fin m, p i ^ (e i - 1)) - 1)
    zify [hpos_M] at hC_add ⊢; linarith

private lemma higher_predicate_closed_gen {m n₁ : ℕ} (hm : 1 ≤ m) (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    (hn₁ : 1 ≤ n₁) (he : ∀ i, 1 ≤ e i) :
    ∀ u : ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i)),
      (¬ (2 • u.1 = 0 ∧ ∀ i, p i • u.2 i = 0) ∧
        ¬ (addOrderOf u.1 = 4 ∧ ∀ i, p i • u.2 i = 0)) →
      ∀ v, (poeAddGraph (ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i)))).Adj u v →
      ¬ (2 • v.1 = 0 ∧ ∀ i, p i • v.2 i = 0) ∧
        ¬ (addOrderOf v.1 = 4 ∧ ∀ i, p i • v.2 i = 0) := by
  intro u ⟨hu0, hu4⟩ v hadj
  refine ⟨fun hv0 ↦ hu0 ?_, fun hv4 ↦ hu4 ?_⟩
  · have hzero := poeAddGraph_mixedEven_zeroComponent (n₁ := n₁) p e hp hp2 hpair hn₁ he
    have hmem : u ∈ ((poeAddGraph _).connectedComponentMk 0).supp :=
      (ConnectedComponent.mem_supp_iff _ _).mpr
        ((ConnectedComponent.sound (Adj.reachable hadj)).trans
          ((ConnectedComponent.mem_supp_iff _ _).mp
            (hzero.1 ▸ (mem_zeroComponentSetGen_iff p e v).mpr hv0)))
    rw [hzero.1] at hmem; exact (mem_zeroComponentSetGen_iff p e u).mp hmem
  · by_cases hn2 : 2 ≤ n₁
    · have hord := poeAddGraph_mixedEven_order_four_component (m := m) (n₁ := n₁) hm
        p e hp hp2 hpair hn2 he
      have hmem : u ∈ ((poeAddGraph _).connectedComponentMk v).supp :=
        (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.sound (Adj.reachable hadj))
      rw [(hord.1 v ((mem_orderFourSetGen_iff p e v).mpr hv4)).1] at hmem
      exact (mem_orderFourSetGen_iff p e u).mp hmem
    · have hn1_eq : n₁ = 1 := by omega
      have hd : 4 ∣ 2 ^ n₁ := hv4.1 ▸ (by simpa [Nat.card_zmod] using addOrderOf_dvd_natCard v.1)
      rw [hn1_eq] at hd; norm_num at hd

end IsoTransferAndCounting

/-! ### 2. Section 7 General-$k$ Structure Theorems & `ZMod 120` Check -/

section GeneralStructureTheorems

/-- **Section 7 General-$k$ Structure Theorem (product form, `2 ≤ n₁`)**
(`POE_GROUP_WISE.tex`, lines 85–93 and 1697–1708): decomposes
`poeAddGraph (ZMod (2 ^ n₁) × ∀ i : Fin m, ZMod (p i ^ e i))` into `C^{(0)}`, `C^{(1)}`, and
`2 ^ (n₁ - 2) * (∏ i, p i ^ (e i - 1)) - 1` regular components of cardinality `4 * ∏ i, p i`
and degree `(∑ i, p i) + 1 - m` (repairing Erratum 4 and line 1701). -/
theorem poeAddGraph_mixedEven_structure {m n₁ : ℕ} (hm : 1 ≤ m) (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    [∀ i, NeZero (p i)] (hn₁ : 2 ≤ n₁) (he : ∀ i, 1 ≤ e i) :
    ¬ (poeAddGraph (ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i)))).Connected ∧
      (Nat.card ((poeAddGraph (ZMod (2 ^ n₁) ×
          (∀ i : Fin m, ZMod (p i ^ e i)))).connectedComponentMk 0) =
          2 * ∏ i : Fin m, p i ∧
        Nonempty (((poeAddGraph (ZMod (2 ^ n₁) ×
          (∀ i : Fin m, ZMod (p i ^ e i)))).connectedComponentMk 0).toSimpleGraph ≃g
            poeAddGraph (ZMod (2 * ∏ i : Fin m, p i)))) ∧
      (∃! c₁ : (poeAddGraph (ZMod (2 ^ n₁) ×
          (∀ i : Fin m, ZMod (p i ^ e i)))).ConnectedComponent,
        c₁.supp = orderFourSetGen p e ∧ Nat.card c₁ = 2 * ∏ i : Fin m, p i ∧
          c₁ ≠ (poeAddGraph (ZMod (2 ^ n₁) ×
            (∀ i : Fin m, ZMod (p i ^ e i)))).connectedComponentMk 0 ∧
          ∀ x, x ∈ c₁.supp ↔ ∃ s : Finset (Fin m), addOrderOf x = 4 * ∏ i ∈ s, p i) ∧
      Nat.card {c : (poeAddGraph (ZMod (2 ^ n₁) ×
          (∀ i : Fin m, ZMod (p i ^ e i)))).ConnectedComponent //
          ∃ u, (¬ (2 • u.1 = 0 ∧ ∀ i, p i • u.2 i = 0) ∧
              ¬ (addOrderOf u.1 = 4 ∧ ∀ i, p i • u.2 i = 0)) ∧
            (poeAddGraph (ZMod (2 ^ n₁) ×
              (∀ i : Fin m, ZMod (p i ^ e i)))).connectedComponentMk u = c} =
        2 ^ (n₁ - 2) * (∏ i : Fin m, p i ^ (e i - 1)) - 1 ∧
      (∀ u, ¬ (2 • u.1 = 0 ∧ ∀ i, p i • u.2 i = 0) →
          ¬ (addOrderOf u.1 = 4 ∧ ∀ i, p i • u.2 i = 0) →
        Nat.card ((poeAddGraph (ZMod (2 ^ n₁) ×
          (∀ i : Fin m, ZMod (p i ^ e i)))).connectedComponentMk u) = 4 * ∏ i : Fin m, p i ∧
        (∀ y ∈ ((poeAddGraph (ZMod (2 ^ n₁) ×
            (∀ i : Fin m, ZMod (p i ^ e i)))).connectedComponentMk u).supp,
          (poeAddGraph (ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i)))).degree y =
            (∑ i : Fin m, p i) + 1 - m) ∧
        ∀ [((poeAddGraph (ZMod (2 ^ n₁) ×
            (∀ i : Fin m, ZMod (p i ^ e i)))).connectedComponentMk u).toSimpleGraph.LocallyFinite],
          ((poeAddGraph (ZMod (2 ^ n₁) ×
            (∀ i : Fin m, ZMod (p i ^ e i)))).connectedComponentMk
              u).toSimpleGraph.IsRegularOfDegree ((∑ i : Fin m, p i) + 1 - m)) ∧
      Nat.card (poeAddGraph (ZMod (2 ^ n₁) ×
          (∀ i : Fin m, ZMod (p i ^ e i)))).ConnectedComponent =
        2 ^ (n₁ - 2) * (∏ i : Fin m, p i ^ (e i - 1)) + 1 := by
  classical
  have : ∀ i : Fin m, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  let G := poeAddGraph (ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i)))
  let P : ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i)) → Prop := fun u ↦
    ¬ (2 • u.1 = 0 ∧ ∀ i, p i • u.2 i = 0) ∧ ¬ (addOrderOf u.1 = 4 ∧ ∀ i, p i • u.2 i = 0)
  have hdisc := poeAddGraph_mixedEven_not_connected p e hp hp2 hpair (by omega) he (Or.inl hn₁)
  have hzero := poeAddGraph_mixedEven_zeroComponent (n₁ := n₁) p e hp hp2 hpair (by omega) he
  have hord4 := poeAddGraph_mixedEven_order_four_component hm p e hp hp2 hpair hn₁ he
  let a : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 2) : ℕ) : ZMod (2 ^ n₁))
  have ha4 : addOrderOf a = 4 := (addOrderOf_eq_four_zmod_two_pow_iff hn₁ a).mpr (Or.inl rfl)
  have ha_mem : (a, (0 : ∀ i : Fin m, ZMod (p i ^ e i))) ∈ orderFourSetGen p e :=
    (mem_orderFourSetGen_iff p e _).mpr ⟨ha4, fun _ ↦ smul_zero _⟩
  let c₁ := G.connectedComponentMk (a, 0)
  have hc₁_prop := hord4.1 (a, 0) ha_mem
  have hc₁_ne : c₁ ≠ G.connectedComponentMk 0 := fun h ↦ by
    have hmem : (a, (0 : ∀ i : Fin m, ZMod (p i ^ e i))) ∈ (G.connectedComponentMk 0).supp :=
      (ConnectedComponent.mem_supp_iff _ _).mpr h
    rw [hzero.1] at hmem
    have hmem' := (mem_zeroComponentSetGen_iff p e _).mp hmem
    have := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hmem'.1; rw [ha4] at this; omega
  have hc₁_uniq : ∃! c : G.ConnectedComponent,
      c.supp = orderFourSetGen p e ∧ Nat.card c = 2 * ∏ i : Fin m, p i ∧
        c ≠ G.connectedComponentMk 0 ∧
        ∀ x, x ∈ c.supp ↔ ∃ s : Finset (Fin m), addOrderOf x = 4 * ∏ i ∈ s, p i := by
    refine ⟨c₁, ⟨hc₁_prop.1, hc₁_prop.2, hc₁_ne, fun x ↦ by
      rw [hc₁_prop.1]; exact mem_orderFourSetGen_iff_exists_subset p e hp hp2 hpair x⟩, ?_⟩
    rintro c ⟨hsupp, _, _, _⟩
    exact ((ConnectedComponent.mem_supp_iff c _).mp (hsupp ▸ ha_mem)).symm
  have hP_comp : ∀ u, ¬ (2 • u.1 = 0 ∧ ∀ i, p i • u.2 i = 0) →
      ¬ (addOrderOf u.1 = 4 ∧ ∀ i, p i • u.2 i = 0) →
      Nat.card (G.connectedComponentMk u) = 4 * ∏ i : Fin m, p i ∧
        (∀ y ∈ (G.connectedComponentMk u).supp, G.degree y = (∑ i : Fin m, p i) + 1 - m) ∧
        ∀ [(G.connectedComponentMk u).toSimpleGraph.LocallyFinite],
          (G.connectedComponentMk u).toSimpleGraph.IsRegularOfDegree ((∑ i : Fin m, p i) + 1 - m) :=
    fun u h0 h4 ↦
      (poeAddGraph_mixedEven_higher_component (n₁ := n₁) hm p e hp hp2 hpair (by omega) he h0 h4).2
  have hm_pos : 0 < 4 * ∏ i : Fin m, p i :=
    Nat.mul_pos (by decide) (Finset.prod_pos fun i _ ↦ (hp i).pos)
  have hP_count := ncard_components_of_pred_uniform_card P (4 * ∏ i : Fin m, p i) hm_pos
    (higher_predicate_closed_gen hm p e hp hp2 hpair (by omega) he)
    (fun u hu ↦ (hP_comp u hu.1 hu.2).1)
  have hfilter_card := card_higher_filter_mixedEven p e hp (by omega : 1 ≤ n₁) he
  simp only [hn₁, ↓reduceIte] at hfilter_card
  have hP_eq : Nat.card {c : G.ConnectedComponent // ∃ u, P u ∧ G.connectedComponentMk u = c} =
      2 ^ (n₁ - 2) * (∏ i : Fin m, p i ^ (e i - 1)) - 1 := by
    rw [hP_count.2, hfilter_card, Nat.mul_div_cancel_left _ hm_pos]
  let c₀ := G.connectedComponentMk 0
  have hbij : {c : G.ConnectedComponent // c ≠ c₀ ∧ c ≠ c₁} ≃
      {c : G.ConnectedComponent // ∃ u, P u ∧ G.connectedComponentMk u = c} :=
    { toFun := fun ⟨c, hc0, hc1⟩ ↦ ⟨c, by
        obtain ⟨u, rfl⟩ := c.exists_rep
        exact ⟨u, ⟨fun h0 ↦ hc0 ((ConnectedComponent.mem_supp_iff _ _).mp
            (hzero.1 ▸ (mem_zeroComponentSetGen_iff p e u).mpr h0)),
          fun h4 ↦ hc1 ((ConnectedComponent.mem_supp_iff _ _).mp
            (hc₁_prop.1 ▸ (mem_orderFourSetGen_iff p e u).mpr h4))⟩, rfl⟩⟩
      invFun := fun x ↦ ⟨x.1,
        fun heq ↦ x.2.choose_spec.1.1 (by
          have h := (ConnectedComponent.mem_supp_iff _ _).mpr (x.2.choose_spec.2.trans heq)
          rw [hzero.1] at h; exact (mem_zeroComponentSetGen_iff p e _).mp h),
        fun heq ↦ x.2.choose_spec.1.2 (by
          have h := (ConnectedComponent.mem_supp_iff _ _).mpr (x.2.choose_spec.2.trans heq)
          rw [hc₁_prop.1] at h; exact (mem_orderFourSetGen_iff p e _).mp h)⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsplit : Fintype.card G.ConnectedComponent =
      2 + Fintype.card {c : G.ConnectedComponent // c ≠ c₀ ∧ c ≠ c₁} := by
    let s0 : Finset G.ConnectedComponent := Finset.univ.erase c₀
    let s1 : Finset G.ConnectedComponent := s0.erase c₁
    rw [Fintype.card_subtype,
      show (Finset.univ.filter fun c : G.ConnectedComponent ↦ c ≠ c₀ ∧ c ≠ c₁) = s1 by
        ext c; simp [s0, s1, and_comm]]
    have h1 : s1.card + 1 = s0.card :=
      Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hc₁_ne, Finset.mem_univ c₁⟩)
    have h2 : s0.card + 1 = Fintype.card G.ConnectedComponent := by
      simpa [s0, Finset.card_univ] using Finset.card_erase_add_one (Finset.mem_univ c₀)
    omega
  have hpos : 1 ≤ 2 ^ (n₁ - 2) * ∏ i : Fin m, p i ^ (e i - 1) :=
    Nat.mul_pos (pow_pos two_pos _) (Finset.prod_pos fun i _ ↦ pow_pos (hp i).pos _)
  have htotal : Nat.card G.ConnectedComponent =
      2 ^ (n₁ - 2) * (∏ i : Fin m, p i ^ (e i - 1)) + 1 := by
    rw [Nat.card_eq_fintype_card, hsplit, ← Nat.card_eq_fintype_card, Nat.card_congr hbij, hP_eq]
    omega
  exact ⟨hdisc, ⟨hzero.2.1, hzero.2.2.2⟩, hc₁_uniq, hP_eq, hP_comp, htotal⟩

/-- **Section 7 General-$k$ Structure Theorem (cyclic CRT form, `2 ≤ n₁`)**
(`POE_GROUP_WISE.tex`, lines 85–93 and 1697–1708): full decomposition of
`poeAddGraph (ZMod (2 ^ n₁ * ∏ i : Fin m, p i ^ e i))` across `poeAddGraph_mixedEvenIso`. -/
theorem poeAddGraph_mixedEven_zmod_structure {m n₁ : ℕ} (hm : 1 ≤ m) (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    [NeZero (2 ^ n₁ * ∏ i : Fin m, p i ^ e i)] (hn₁ : 2 ≤ n₁) (he : ∀ i, 1 ≤ e i) :
    ¬ (poeAddGraph (ZMod (2 ^ n₁ * ∏ i : Fin m, p i ^ e i))).Connected ∧
      (Nat.card ((poeAddGraph (ZMod (2 ^ n₁ * ∏ i : Fin m, p i ^ e i))).connectedComponentMk 0) =
          2 * ∏ i : Fin m, p i ∧
        Nonempty (((poeAddGraph (ZMod (2 ^ n₁ * ∏ i : Fin m, p i ^ e i))).connectedComponentMk
          0).toSimpleGraph ≃g poeAddGraph (ZMod (2 * ∏ i : Fin m, p i)))) ∧
      (∃! c₁ : (poeAddGraph (ZMod (2 ^ n₁ * ∏ i : Fin m, p i ^ e i))).ConnectedComponent,
        c₁.supp = {x | ∃ s : Finset (Fin m), addOrderOf x = 4 * ∏ i ∈ s, p i} ∧
          Nat.card c₁ = 2 * ∏ i : Fin m, p i ∧
          c₁ ≠ (poeAddGraph (ZMod (2 ^ n₁ * ∏ i : Fin m, p i ^ e i))).connectedComponentMk 0) ∧
      (∀ c₁ : (poeAddGraph (ZMod (2 ^ n₁ * ∏ i : Fin m, p i ^ e i))).ConnectedComponent,
        c₁.supp = {x | ∃ s : Finset (Fin m), addOrderOf x = 4 * ∏ i ∈ s, p i} →
          Nat.card {c : (poeAddGraph (ZMod (2 ^ n₁ *
              ∏ i : Fin m, p i ^ e i))).ConnectedComponent //
              c ≠ (poeAddGraph (ZMod (2 ^ n₁ * ∏ i : Fin m, p i ^ e i))).connectedComponentMk 0 ∧
                c ≠ c₁} =
            2 ^ (n₁ - 2) * (∏ i : Fin m, p i ^ (e i - 1)) - 1 ∧
          ∀ c : (poeAddGraph (ZMod (2 ^ n₁ * ∏ i : Fin m, p i ^ e i))).ConnectedComponent,
            c ≠ (poeAddGraph (ZMod (2 ^ n₁ * ∏ i : Fin m, p i ^ e i))).connectedComponentMk 0 →
            c ≠ c₁ →
              Nat.card c = 4 * ∏ i : Fin m, p i ∧
                (∀ y ∈ c.supp, (poeAddGraph (ZMod (2 ^ n₁ * ∏ i : Fin m, p i ^ e i))).degree y =
                  (∑ i : Fin m, p i) + 1 - m) ∧
                ∀ [c.toSimpleGraph.LocallyFinite],
                  c.toSimpleGraph.IsRegularOfDegree ((∑ i : Fin m, p i) + 1 - m)) ∧
      Nat.card (poeAddGraph (ZMod (2 ^ n₁ * ∏ i : Fin m, p i ^ e i))).ConnectedComponent =
        2 ^ (n₁ - 2) * (∏ i : Fin m, p i ^ (e i - 1)) + 1 := by
  classical
  have : ∀ i : Fin m, NeZero (p i) := fun i ↦ ⟨(hp i).ne_zero⟩
  let H := poeAddGraph (ZMod (2 ^ n₁ * ∏ i : Fin m, p i ^ e i))
  let G := poeAddGraph (ZMod (2 ^ n₁) × (∀ i : Fin m, ZMod (p i ^ e i)))
  let eG : H ≃g G := poeAddGraph_mixedEvenIso p e hp hp2 hpair n₁
  let eAdd := mixedEvenAddEquiv p e hp hp2 hpair n₁
  let S₁ : Set (ZMod (2 ^ n₁ * ∏ i : Fin m, p i ^ e i)) :=
    {x | ∃ s : Finset (Fin m), addOrderOf x = 4 * ∏ i ∈ s, p i}
  have hst := poeAddGraph_mixedEven_structure hm p e hp hp2 hpair hn₁ he
  have hzero := poeAddGraph_mixedEven_zmod_zeroComponent (n₁ := n₁) p e hp hp2 hpair (by omega) he
  let eComp := compEquivOfIso eG
  have heComp0 : eComp (H.connectedComponentMk 0) = G.connectedComponentMk 0 := by
    change ConnectedComponent.map eG.toHom (H.connectedComponentMk 0) = G.connectedComponentMk 0
    rw [ConnectedComponent.map_mk]
    change G.connectedComponentMk (eG 0) = G.connectedComponentMk 0
    rw [poeAddGraph_mixedEvenIso_zero]
  obtain ⟨c₁G, ⟨hc₁G_supp, hc₁G_card, hc₁G_ne, hc₁G_ord⟩, _⟩ := hst.2.2.1
  let c₁H := eComp.symm c₁G
  have hc₁H_supp : c₁H.supp = S₁ := by
    ext x
    have hx : x ∈ c₁H.supp ↔ eG x ∈ c₁G.supp := by
      have h1 := compEquivOfIso_supp eG c₁H; change (eComp c₁H).supp = eG '' c₁H.supp at h1
      rw [eComp.apply_symm_apply] at h1; rw [h1]
      exact ⟨fun h ↦ ⟨x, h, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ (eG.injective hyx) ▸ hy⟩
    rw [hx, hc₁G_ord, poeAddGraph_mixedEvenIso_apply, eAdd.addOrderOf_eq]; rfl
  have hc₁H_ne : c₁H ≠ H.connectedComponentMk 0 := fun h ↦
    hc₁G_ne (by rw [← heComp0, ← h]; exact (eComp.apply_symm_apply c₁G).symm)
  have hc₁H_eq : ∀ c : H.ConnectedComponent, c.supp = S₁ → c = c₁H := fun c hc_supp ↦ by
    obtain ⟨x, rfl⟩ := c.exists_rep
    exact (ConnectedComponent.mem_supp_iff c₁H x).mp
      (hc₁H_supp ▸ hc_supp ▸ (ConnectedComponent.mem_supp_iff _ _).mpr rfl)
  have hc₁H_uniq : ∃! c₁ : H.ConnectedComponent,
      c₁.supp = S₁ ∧ Nat.card c₁ = 2 * ∏ i : Fin m, p i ∧ c₁ ≠ H.connectedComponentMk 0 := by
    refine ⟨c₁H, ⟨hc₁H_supp, (compEquivOfIso_card eG c₁H).trans
      (by simpa [c₁H, eComp] using hc₁G_card), hc₁H_ne⟩, fun c ⟨hc, _, _⟩ ↦ hc₁H_eq c hc⟩
  have hcard_H : Nat.card H.ConnectedComponent =
      2 ^ (n₁ - 2) * (∏ i : Fin m, p i ^ (e i - 1)) + 1 :=
    (Nat.card_congr eComp).trans hst.2.2.2.2.2
  refine ⟨poeAddGraph_mixedEven_zmod_not_connected p e hp hp2 hpair (by omega) he (Or.inl hn₁),
    hzero, hc₁H_uniq, ?_, hcard_H⟩
  intro c₁ hc₁_supp; obtain rfl := hc₁H_eq c₁ hc₁_supp
  let c₀H := H.connectedComponentMk 0
  have hrest_card : Nat.card {c : H.ConnectedComponent // c ≠ c₀H ∧ c ≠ c₁H} =
      2 ^ (n₁ - 2) * (∏ i : Fin m, p i ^ (e i - 1)) - 1 := by
    let s0 : Finset H.ConnectedComponent := Finset.univ.erase c₀H
    let s1 : Finset H.ConnectedComponent := s0.erase c₁H
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      show (Finset.univ.filter fun c : H.ConnectedComponent ↦ c ≠ c₀H ∧ c ≠ c₁H) = s1 by
        ext c; simp [s0, s1, and_comm]]
    have h1 : s1.card + 1 = s0.card :=
      Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hc₁H_ne, Finset.mem_univ c₁H⟩)
    have h2 : s0.card + 1 = Fintype.card H.ConnectedComponent := by
      simpa [s0, Finset.card_univ] using Finset.card_erase_add_one (Finset.mem_univ c₀H)
    rw [← Nat.card_eq_fintype_card, hcard_H] at h2; omega
  refine ⟨hrest_card, fun c hc0 hc1 ↦ ?_⟩
  obtain ⟨u, rfl⟩ := c.exists_rep
  have hzeroG := poeAddGraph_mixedEven_zeroComponent (n₁ := n₁) p e hp hp2 hpair (by omega) he
  have hec_eq : ∀ {w₁ w₂ : H.ConnectedComponent}, eComp w₁ = eComp w₂ → w₁ = w₂ :=
    fun h ↦ eComp.injective h
  have hPu : ¬ (2 • (eG u).1 = 0 ∧ ∀ i, p i • (eG u).2 i = 0) ∧
      ¬ (addOrderOf (eG u).1 = 4 ∧ ∀ i, p i • (eG u).2 i = 0) :=
    ⟨fun h0 ↦ hc0 (hec_eq (by
        rw [heComp0]
        exact (ConnectedComponent.mem_supp_iff _ _).mp
          (hzeroG.1 ▸ (mem_zeroComponentSetGen_iff p e (eG u)).mpr h0))),
     fun h4 ↦ hc1 (hec_eq (by
        rw [eComp.apply_symm_apply]
        exact (ConnectedComponent.mem_supp_iff _ _).mp
          (hc₁G_supp ▸ (mem_orderFourSetGen_iff p e (eG u)).mpr h4)))⟩
  have hGu := hst.2.2.2.2.1 (eG u) hPu.1 hPu.2
  have hc_deg : ∀ y ∈ (H.connectedComponentMk u).supp, H.degree y = (∑ i : Fin m, p i) + 1 - m :=
    fun y hy ↦ by
      rw [iso_degree_eq eG y]
      have hs := compEquivOfIso_supp eG (H.connectedComponentMk u)
      change (eComp (H.connectedComponentMk u)).supp = eG '' (H.connectedComponentMk u).supp at hs
      exact hGu.2.1 (eG y)
        (by change eG y ∈ (eComp (H.connectedComponentMk u)).supp; rw [hs]; exact ⟨y, hy, rfl⟩)
  refine ⟨(compEquivOfIso_card eG _).trans hGu.1, hc_deg, fun v ↦ ?_⟩
  rw [degree_connectedComponent_toSimpleGraph _ v]; exact hc_deg v.1 v.2

private lemma poeAddGraph_mixedEven_n1_one_pow_structure {m : ℕ} (hm : 1 ≤ m) (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    [∀ i, NeZero (p i)] (he : ∀ i, 1 ≤ e i) (hex : ∃ i, 2 ≤ e i) :
    ¬ (poeAddGraph (ZMod (2 ^ 1) × (∀ i : Fin m, ZMod (p i ^ e i)))).Connected ∧
      (Nat.card ((poeAddGraph (ZMod (2 ^ 1) ×
          (∀ i : Fin m, ZMod (p i ^ e i)))).connectedComponentMk 0) = 2 * ∏ i : Fin m, p i ∧
        Nonempty (((poeAddGraph (ZMod (2 ^ 1) ×
          (∀ i : Fin m, ZMod (p i ^ e i)))).connectedComponentMk 0).toSimpleGraph ≃g
            poeAddGraph (ZMod (2 * ∏ i : Fin m, p i)))) ∧
      Nat.card {c : (poeAddGraph (ZMod (2 ^ 1) ×
          (∀ i : Fin m, ZMod (p i ^ e i)))).ConnectedComponent //
          c ≠ (poeAddGraph (ZMod (2 ^ 1) ×
            (∀ i : Fin m, ZMod (p i ^ e i)))).connectedComponentMk 0} =
        ((∏ i : Fin m, p i ^ (e i - 1)) - 1) / 2 ∧
      (∀ c : (poeAddGraph (ZMod (2 ^ 1) ×
          (∀ i : Fin m, ZMod (p i ^ e i)))).ConnectedComponent,
        c ≠ (poeAddGraph (ZMod (2 ^ 1) ×
            (∀ i : Fin m, ZMod (p i ^ e i)))).connectedComponentMk 0 →
          Nat.card c = 4 * ∏ i : Fin m, p i ∧
            (∀ y ∈ c.supp, (poeAddGraph (ZMod (2 ^ 1) ×
                (∀ i : Fin m, ZMod (p i ^ e i)))).degree y = (∑ i : Fin m, p i) + 1 - m) ∧
            ∀ [c.toSimpleGraph.LocallyFinite],
              c.toSimpleGraph.IsRegularOfDegree ((∑ i : Fin m, p i) + 1 - m)) ∧
      Nat.card (poeAddGraph (ZMod (2 ^ 1) ×
          (∀ i : Fin m, ZMod (p i ^ e i)))).ConnectedComponent =
        ((∏ i : Fin m, p i ^ (e i - 1)) - 1) / 2 + 1 := by
  classical
  have : ∀ i : Fin m, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  let G := poeAddGraph (ZMod (2 ^ 1) × (∀ i : Fin m, ZMod (p i ^ e i)))
  let P : ZMod (2 ^ 1) × (∀ i : Fin m, ZMod (p i ^ e i)) → Prop := fun u ↦
    ¬ (2 • u.1 = 0 ∧ ∀ i, p i • u.2 i = 0) ∧ ¬ (addOrderOf u.1 = 4 ∧ ∀ i, p i • u.2 i = 0)
  have hdisc := poeAddGraph_mixedEven_not_connected p e hp hp2 hpair le_rfl he (Or.inr hex)
  have hzero := poeAddGraph_mixedEven_zeroComponent (n₁ := 1) p e hp hp2 hpair le_rfl he
  have hP_comp : ∀ u, P u → Nat.card (G.connectedComponentMk u) = 4 * ∏ i : Fin m, p i ∧
      (∀ y ∈ (G.connectedComponentMk u).supp, G.degree y = (∑ i : Fin m, p i) + 1 - m) ∧
      ∀ [(G.connectedComponentMk u).toSimpleGraph.LocallyFinite],
        (G.connectedComponentMk u).toSimpleGraph.IsRegularOfDegree ((∑ i : Fin m, p i) + 1 - m) :=
    fun u hu ↦
      (poeAddGraph_mixedEven_higher_component (n₁ := 1) hm p e hp hp2 hpair le_rfl he
        hu.1 hu.2).2
  have hm_pos : 0 < 4 * ∏ i : Fin m, p i :=
    Nat.mul_pos (by decide) (Finset.prod_pos fun i _ ↦ (hp i).pos)
  have hP_count := ncard_components_of_pred_uniform_card P (4 * ∏ i : Fin m, p i) hm_pos
    (higher_predicate_closed_gen (n₁ := 1) hm p e hp hp2 hpair le_rfl he)
    (fun u hu ↦ (hP_comp u hu).1)
  have hfc : (Finset.univ.filter P).card =
      2 * (∏ i : Fin m, p i) * ((∏ i : Fin m, p i ^ (e i - 1)) - 1) := by
    have h := card_higher_filter_mixedEven (n₁ := 1) p e hp le_rfl he
    have hnot2 : ¬ (2 ≤ (1 : ℕ)) := by decide
    simp only [hnot2, ↓reduceIte] at h; exact h
  have hodd_M : Odd (∏ i : Fin m, p i ^ (e i - 1)) :=
    Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one
      fun i _ ↦ ((hp i).odd_of_ne_two (hp2 i).ne').pow
  obtain ⟨r, hr⟩ := hodd_M
  have hdiv2 : (∏ i : Fin m, p i ^ (e i - 1)) - 1 =
      2 * ((∏ i : Fin m, p i ^ (e i - 1) - 1) / 2) := by omega
  have hfc2 : (Finset.univ.filter P).card =
      4 * (∏ i : Fin m, p i) * ((∏ i : Fin m, p i ^ (e i - 1) - 1) / 2) := by
    conv_lhs => rw [hfc, hdiv2]
    ring
  have hP_eq : Nat.card {c : G.ConnectedComponent // ∃ u, P u ∧ G.connectedComponentMk u = c} =
      ((∏ i : Fin m, p i ^ (e i - 1)) - 1) / 2 := by
    rw [hP_count.2, hfc2, Nat.mul_div_cancel_left _ hm_pos]
  have hno4 : ∀ a : ZMod (2 ^ 1), addOrderOf a ≠ 4 := fun a h4 ↦ by
    have hd : 4 ∣ 2 ^ 1 := h4 ▸ (by simpa [Nat.card_zmod] using addOrderOf_dvd_natCard a)
    omega
  let c₀ := G.connectedComponentMk 0
  have hbij : {c : G.ConnectedComponent // c ≠ c₀} ≃
      {c : G.ConnectedComponent // ∃ u, P u ∧ G.connectedComponentMk u = c} :=
    { toFun := fun ⟨c, hc0⟩ ↦ ⟨c, by
        obtain ⟨u, rfl⟩ := c.exists_rep
        exact ⟨u, ⟨fun h0 ↦ hc0 ((ConnectedComponent.mem_supp_iff _ _).mp
            (hzero.1 ▸ (mem_zeroComponentSetGen_iff p e u).mpr h0)),
          fun ⟨h4, _⟩ ↦ hno4 u.1 h4⟩, rfl⟩⟩
      invFun := fun x ↦ ⟨x.1, fun heq ↦
        x.2.choose_spec.1.1 (by
          have h := (ConnectedComponent.mem_supp_iff _ _).mpr (x.2.choose_spec.2.trans heq)
          rw [hzero.1] at h; exact (mem_zeroComponentSetGen_iff p e _).mp h)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hne0_card : Nat.card {c : G.ConnectedComponent // c ≠ c₀} =
      ((∏ i : Fin m, p i ^ (e i - 1)) - 1) / 2 := by rw [Nat.card_congr hbij, hP_eq]
  have hne0_props : ∀ c : G.ConnectedComponent, c ≠ c₀ →
      Nat.card c = 4 * ∏ i : Fin m, p i ∧
        (∀ y ∈ c.supp, G.degree y = (∑ i : Fin m, p i) + 1 - m) ∧
        ∀ [c.toSimpleGraph.LocallyFinite],
          c.toSimpleGraph.IsRegularOfDegree ((∑ i : Fin m, p i) + 1 - m) := by
    intro c hc0; obtain ⟨u, rfl⟩ := c.exists_rep
    exact hP_comp u ⟨fun h0 ↦ hc0 ((ConnectedComponent.mem_supp_iff _ _).mp
        (hzero.1 ▸ (mem_zeroComponentSetGen_iff p e u).mpr h0)),
      fun ⟨h4, _⟩ ↦ hno4 u.1 h4⟩
  have htotal : Nat.card G.ConnectedComponent = ((∏ i : Fin m, p i ^ (e i - 1)) - 1) / 2 + 1 := by
    rw [Nat.card_eq_fintype_card]
    have h1 := Finset.card_erase_add_one (Finset.mem_univ c₀)
    have h2 : (Finset.univ.erase c₀).card = Nat.card {c : G.ConnectedComponent // c ≠ c₀} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext c; simp
    rw [Finset.card_univ] at h1; rw [← h1, h2, hne0_card]
  exact ⟨hdisc, ⟨hzero.2.1, hzero.2.2.2⟩, hne0_card, hne0_props, htotal⟩

private lemma structure_n1_transfer {V : Type*} [Fintype V] [Zero V]
    {m : ℕ} (hm : 1 ≤ m) (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    [∀ i, NeZero (p i)] (he : ∀ i, 1 ≤ e i) (hex : ∃ i, 2 ≤ e i)
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (eG : H ≃g poeAddGraph (ZMod (2 ^ 1) × (∀ i : Fin m, ZMod (p i ^ e i))))
    (he0 : eG 0 = 0) :
    ¬ H.Connected ∧
      (Nat.card (H.connectedComponentMk 0) = 2 * ∏ i : Fin m, p i ∧
        Nonempty ((H.connectedComponentMk 0).toSimpleGraph ≃g
          poeAddGraph (ZMod (2 * ∏ i : Fin m, p i)))) ∧
      Nat.card {c : H.ConnectedComponent // c ≠ H.connectedComponentMk 0} =
        ((∏ i : Fin m, p i ^ (e i - 1)) - 1) / 2 ∧
      (∀ c : H.ConnectedComponent, c ≠ H.connectedComponentMk 0 →
        Nat.card c = 4 * ∏ i : Fin m, p i ∧
          (∀ y ∈ c.supp, H.degree y = (∑ i : Fin m, p i) + 1 - m) ∧
          ∀ [c.toSimpleGraph.LocallyFinite],
            c.toSimpleGraph.IsRegularOfDegree ((∑ i : Fin m, p i) + 1 - m)) ∧
      Nat.card H.ConnectedComponent = ((∏ i : Fin m, p i ^ (e i - 1)) - 1) / 2 + 1 := by
  classical
  let G := poeAddGraph (ZMod (2 ^ 1) × (∀ i : Fin m, ZMod (p i ^ e i)))
  have hst := poeAddGraph_mixedEven_n1_one_pow_structure hm p e hp hp2 hpair he hex
  let eComp := compEquivOfIso eG
  have heComp0 : eComp (H.connectedComponentMk 0) = G.connectedComponentMk 0 := by
    change ConnectedComponent.map eG.toHom (H.connectedComponentMk 0) = G.connectedComponentMk 0
    rw [ConnectedComponent.map_mk]
    change G.connectedComponentMk (eG 0) = G.connectedComponentMk 0
    rw [he0]
  have hdisc : ¬ H.Connected := fun hc ↦ hst.1 ⟨fun x y ↦ by
    simpa [eG.apply_symm_apply] using (hc.preconnected (eG.symm x) (eG.symm y)).map eG.toHom⟩
  let iso0 := isoZeroComponentOfIso eG he0
  have hzero : Nat.card (H.connectedComponentMk 0) = 2 * ∏ i : Fin m, p i ∧
      Nonempty ((H.connectedComponentMk 0).toSimpleGraph ≃g
        poeAddGraph (ZMod (2 * ∏ i : Fin m, p i))) := by
    obtain ⟨hiso⟩ := hst.2.1.2
    exact ⟨by rw [Nat.card_congr iso0.toEquiv, hst.2.1.1], ⟨iso0.trans hiso⟩⟩
  have hbij : {c : H.ConnectedComponent // c ≠ H.connectedComponentMk 0} ≃
      {c : G.ConnectedComponent // c ≠ G.connectedComponentMk 0} :=
    { toFun := fun ⟨c, hc⟩ ↦ ⟨eComp c, fun heq ↦ hc (eComp.injective (heq.trans heComp0.symm))⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨eComp.symm c, fun heq ↦ hc (by
        rw [← heComp0, ← heq, eComp.apply_symm_apply])⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (eComp.left_inv _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (eComp.right_inv _) }
  refine ⟨hdisc, hzero, by rw [Nat.card_congr hbij, hst.2.2.1], ?_,
    by rw [Nat.card_congr eComp, hst.2.2.2.2]⟩
  intro c hc0
  have hprops := hst.2.2.2.1 (eComp c) (fun h ↦ hc0 (eComp.injective (h.trans heComp0.symm)))
  have hdeg : ∀ y ∈ c.supp, H.degree y = (∑ i : Fin m, p i) + 1 - m := fun y hy ↦ by
    rw [iso_degree_eq eG y]
    have hs := compEquivOfIso_supp eG c; change (eComp c).supp = eG '' c.supp at hs
    exact hprops.2.1 (eG y) (by rw [hs]; exact ⟨y, hy, rfl⟩)
  refine ⟨(compEquivOfIso_card eG c).trans hprops.1, hdeg, fun v ↦ ?_⟩
  rw [degree_connectedComponent_toSimpleGraph _ v]; exact hdeg v.1 v.2

/-- Companion general-$k$ theorem for `n₁ = 1` with `∃ i, 2 ≤ e i` (product form): there is no
$C^{(1)}$; besides $C^{(0)}$ of cardinality `2 * ∏ i, p i`, there are
`((∏ i, p i ^ (e i - 1)) - 1) / 2` regular components of cardinality `4 * ∏ i, p i` and degree
`(∑ i, p i) + 1 - m`. -/
theorem poeAddGraph_mixedEven_n1_one_structure {m : ℕ} (hm : 1 ≤ m) (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    [∀ i, NeZero (p i)] (he : ∀ i, 1 ≤ e i) (hex : ∃ i, 2 ≤ e i) :
    ¬ (poeAddGraph (ZMod 2 × (∀ i : Fin m, ZMod (p i ^ e i)))).Connected ∧
      (Nat.card ((poeAddGraph (ZMod 2 × (∀ i : Fin m, ZMod (p i ^ e i)))).connectedComponentMk 0) =
          2 * ∏ i : Fin m, p i ∧
        Nonempty (((poeAddGraph (ZMod 2 × (∀ i : Fin m, ZMod (p i ^ e i)))).connectedComponentMk
          0).toSimpleGraph ≃g poeAddGraph (ZMod (2 * ∏ i : Fin m, p i)))) ∧
      Nat.card {c : (poeAddGraph (ZMod 2 × (∀ i : Fin m, ZMod (p i ^ e i)))).ConnectedComponent //
          c ≠ (poeAddGraph (ZMod 2 × (∀ i : Fin m, ZMod (p i ^ e i)))).connectedComponentMk 0} =
        ((∏ i : Fin m, p i ^ (e i - 1)) - 1) / 2 ∧
      (∀ c : (poeAddGraph (ZMod 2 × (∀ i : Fin m, ZMod (p i ^ e i)))).ConnectedComponent,
        c ≠ (poeAddGraph (ZMod 2 × (∀ i : Fin m, ZMod (p i ^ e i)))).connectedComponentMk 0 →
          Nat.card c = 4 * ∏ i : Fin m, p i ∧
            (∀ y ∈ c.supp, (poeAddGraph (ZMod 2 × (∀ i : Fin m, ZMod (p i ^ e i)))).degree y =
              (∑ i : Fin m, p i) + 1 - m) ∧
            ∀ [c.toSimpleGraph.LocallyFinite],
              c.toSimpleGraph.IsRegularOfDegree ((∑ i : Fin m, p i) + 1 - m)) ∧
      Nat.card (poeAddGraph (ZMod 2 × (∀ i : Fin m, ZMod (p i ^ e i)))).ConnectedComponent =
        ((∏ i : Fin m, p i ^ (e i - 1)) - 1) / 2 + 1 := by
  have : ∀ i : Fin m, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  let eAdd : (ZMod 2 × (∀ i : Fin m, ZMod (p i ^ e i))) ≃+
      (ZMod (2 ^ 1) × (∀ i : Fin m, ZMod (p i ^ e i))) :=
    (ZMod.ringEquivCongr (pow_one 2).symm).toAddEquiv.prodCongr (AddEquiv.refl _)
  exact structure_n1_transfer hm p e hp hp2 hpair he hex
    (poeAddGraphIsoOfAddEquiv eAdd) (poeAddGraphIsoOfAddEquiv_zero eAdd)

/-- Companion general-$k$ theorem for `n₁ = 1` with `∃ i, 2 ≤ e i` (cyclic CRT form). -/
theorem poeAddGraph_mixedEven_n1_one_zmod_structure {m : ℕ} (hm : 1 ≤ m) (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hp2 : ∀ i, 2 < p i) (hpair : Pairwise fun i j ↦ p i ≠ p j)
    [NeZero (2 * ∏ i : Fin m, p i ^ e i)] (he : ∀ i, 1 ≤ e i) (hex : ∃ i, 2 ≤ e i) :
    ¬ (poeAddGraph (ZMod (2 * ∏ i : Fin m, p i ^ e i))).Connected ∧
      (Nat.card ((poeAddGraph (ZMod (2 * ∏ i : Fin m, p i ^ e i))).connectedComponentMk 0) =
          2 * ∏ i : Fin m, p i ∧
        Nonempty (((poeAddGraph (ZMod (2 * ∏ i : Fin m, p i ^ e i))).connectedComponentMk
          0).toSimpleGraph ≃g poeAddGraph (ZMod (2 * ∏ i : Fin m, p i)))) ∧
      Nat.card {c : (poeAddGraph (ZMod (2 * ∏ i : Fin m, p i ^ e i))).ConnectedComponent //
          c ≠ (poeAddGraph (ZMod (2 * ∏ i : Fin m, p i ^ e i))).connectedComponentMk 0} =
        ((∏ i : Fin m, p i ^ (e i - 1)) - 1) / 2 ∧
      (∀ c : (poeAddGraph (ZMod (2 * ∏ i : Fin m, p i ^ e i))).ConnectedComponent,
        c ≠ (poeAddGraph (ZMod (2 * ∏ i : Fin m, p i ^ e i))).connectedComponentMk 0 →
          Nat.card c = 4 * ∏ i : Fin m, p i ∧
            (∀ y ∈ c.supp, (poeAddGraph (ZMod (2 * ∏ i : Fin m, p i ^ e i))).degree y =
              (∑ i : Fin m, p i) + 1 - m) ∧
            ∀ [c.toSimpleGraph.LocallyFinite],
              c.toSimpleGraph.IsRegularOfDegree ((∑ i : Fin m, p i) + 1 - m)) ∧
      Nat.card (poeAddGraph (ZMod (2 * ∏ i : Fin m, p i ^ e i))).ConnectedComponent =
        ((∏ i : Fin m, p i ^ (e i - 1)) - 1) / 2 + 1 := by
  have : ∀ i : Fin m, NeZero (p i) := fun i ↦ ⟨(hp i).ne_zero⟩
  let eAdd : ZMod (2 * ∏ i : Fin m, p i ^ e i) ≃+
      (ZMod (2 ^ 1) × (∀ i : Fin m, ZMod (p i ^ e i))) :=
    (ZMod.ringEquivCongr (by rw [pow_one])).toAddEquiv.trans
      (mixedEvenAddEquiv p e hp hp2 hpair 1)
  exact structure_n1_transfer hm p e hp hp2 hpair he hex
    (poeAddGraphIsoOfAddEquiv eAdd) (poeAddGraphIsoOfAddEquiv_zero eAdd)

/-- Concrete witness for `n₁ = 3, m = 2, p = ![3, 5], e = ![1, 1]` (`ZMod 120`):
`3` connected components — `C^{(0)}` of size `30` isomorphic to `poeAddGraph (ZMod 30)`, `C^{(1)}`
of size `30` containing an element of order `60 = 4 * 3 * 5` (repairing line 1701), and `1`
higher `7`-regular component of size `60` (`7 = (3 + 5) + 1 - 2 ≠ 8`, witnessing Erratum 4). -/
theorem zmod_120_structure_check :
    ¬ (poeAddGraph (ZMod 120)).Connected ∧
      Nat.card (poeAddGraph (ZMod 120)).ConnectedComponent = 3 ∧
      (Nat.card ((poeAddGraph (ZMod 120)).connectedComponentMk 0) = 30 ∧
        Nonempty (((poeAddGraph (ZMod 120)).connectedComponentMk 0).toSimpleGraph ≃g
          poeAddGraph (ZMod 30))) ∧
      (∃ c₁ : (poeAddGraph (ZMod 120)).ConnectedComponent,
        Nat.card c₁ = 30 ∧ ∃ x ∈ c₁.supp, addOrderOf x = 60) ∧
      (∃ c₂ : (poeAddGraph (ZMod 120)).ConnectedComponent,
        Nat.card c₂ = 60 ∧ ∀ y ∈ c₂.supp, (poeAddGraph (ZMod 120)).degree y = 7) := by
  classical
  let p : Fin 2 → ℕ := ![3, 5]
  let e : Fin 2 → ℕ := ![1, 1]
  have hm : 1 ≤ 2 := by decide
  have hp : ∀ i, (p i).Prime := fun i ↦ by fin_cases i <;> decide
  have hp2 : ∀ i, 2 < p i := fun i ↦ by fin_cases i <;> decide
  have hpair : Pairwise fun i j ↦ p i ≠ p j := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [p]
  have he : ∀ i, 1 ≤ e i := fun i ↦ by fin_cases i <;> decide
  have hmod : 2 ^ 3 * ∏ i : Fin 2, p i ^ e i = 120 := by decide
  have hmod30 : 2 * ∏ i : Fin 2, p i = 30 := by decide
  have hprod : ∏ i : Fin 2, p i = 15 := by decide
  have hdeg : (∑ i : Fin 2, p i) + 1 - 2 = 7 := by decide
  have hm1 : ∏ i : Fin 2, p i ^ (e i - 1) = 1 := by decide
  have : NeZero (2 ^ 3 * ∏ i : Fin 2, p i ^ e i) := ⟨by decide⟩
  have hst := poeAddGraph_mixedEven_zmod_structure (m := 2) (n₁ := 3) hm p e hp hp2 hpair
    (by decide) he
  let H := poeAddGraph (ZMod (2 ^ 3 * ∏ i : Fin 2, p i ^ e i))
  let H120 := poeAddGraph (ZMod 120)
  let eAdd : ZMod (2 ^ 3 * ∏ i : Fin 2, p i ^ e i) ≃+ ZMod 120 :=
    (ZMod.ringEquivCongr hmod).toAddEquiv
  let e120 : H ≃g H120 := poeAddGraphIsoOfAddEquiv eAdd
  let eComp := compEquivOfIso e120
  have he0 : e120 0 = 0 := poeAddGraphIsoOfAddEquiv_zero eAdd
  have he0_symm : e120.symm 0 = 0 := poeAddGraphIsoOfAddEquiv_symm_zero eAdd
  have hdisc : ¬ H120.Connected := fun hc ↦ hst.1 ⟨fun x y ↦ by
    change H.Reachable x y
    simpa [e120.symm_apply_apply] using (hc.preconnected (e120 x) (e120 y)).map e120.symm.toHom⟩
  have hcard3 : Nat.card H120.ConnectedComponent = 3 := by
    have h' := hst.2.2.2.2
    change Nat.card H.ConnectedComponent =
      2 ^ (3 - 2) * (∏ i : Fin 2, p i ^ (e i - 1)) + 1 at h'
    have h : Nat.card H.ConnectedComponent = 3 := by rw [h', hm1]; norm_num
    exact (Nat.card_congr eComp.symm).trans h
  have hzero : Nat.card (H120.connectedComponentMk 0) = 30 ∧
      Nonempty ((H120.connectedComponentMk 0).toSimpleGraph ≃g poeAddGraph (ZMod 30)) := by
    let iso0 := isoZeroComponentOfIso e120.symm he0_symm
    obtain ⟨hiso⟩ := hst.2.1.2
    let e30 : poeAddGraph (ZMod (2 * ∏ i : Fin 2, p i)) ≃g poeAddGraph (ZMod 30) :=
      poeAddGraphIsoOfAddEquiv (ZMod.ringEquivCongr hmod30).toAddEquiv
    have h0card : Nat.card (H.connectedComponentMk 0) = 30 := by
      have := hst.2.1.1; rwa [hprod] at this
    exact ⟨by rw [Nat.card_congr iso0.toEquiv, h0card], ⟨(iso0.trans hiso).trans e30⟩⟩
  obtain ⟨c₁H, ⟨hc1_supp, hc1_card, hc1_ne⟩, _⟩ := hst.2.2.1
  let c₁ := eComp c₁H
  have hc1_card' : Nat.card c₁ = 30 := by
    rw [← compEquivOfIso_card e120 c₁H, hc1_card, hprod]
  have hc1_60 : ∃ x ∈ c₁.supp, addOrderOf x = 60 := by
    have h2_ord : addOrderOf (2 : ZMod 120) = 60 := by
      rw [show (2 : ZMod 120) = ((2 : ℕ) : ZMod 120) by norm_num, ZMod.addOrderOf_coe _ (by decide)]
      decide
    refine ⟨(2 : ZMod 120), ?_, h2_ord⟩
    have hs := compEquivOfIso_supp e120 c₁H
    change c₁.supp = e120 '' c₁H.supp at hs
    rw [hs]
    refine ⟨e120.symm 2, ?_, e120.apply_symm_apply 2⟩
    rw [hc1_supp]; refine ⟨Finset.univ, ?_⟩
    rw [show e120.symm 2 = eAdd.symm 2 from poeAddGraphIsoOfAddEquiv_symm_apply eAdd 2,
      eAdd.symm.addOrderOf_eq, h2_ord, hprod]
  obtain ⟨hrest_count, hrest_props⟩ := hst.2.2.2.1 c₁H hc1_supp
  have hrest_count' :
      Nat.card {c : H.ConnectedComponent // c ≠ H.connectedComponentMk 0 ∧ c ≠ c₁H} = 1 := by
    have h' := hrest_count
    change Nat.card {c : H.ConnectedComponent // c ≠ H.connectedComponentMk 0 ∧ c ≠ c₁H} =
      2 ^ (3 - 2) * (∏ i : Fin 2, p i ^ (e i - 1)) - 1 at h'
    rw [h', hm1]; norm_num
  have hne : Nonempty {c : H.ConnectedComponent // c ≠ H.connectedComponentMk 0 ∧ c ≠ c₁H} :=
    (Nat.card_pos_iff.mp (by rw [hrest_count']; decide)).1
  obtain ⟨⟨c₂H, hc2_0, hc2_1⟩⟩ := hne
  have hc2H_props := hrest_props c₂H hc2_0 hc2_1
  let c₂ := eComp c₂H
  have hc2_card : Nat.card c₂ = 60 := by
    rw [← compEquivOfIso_card e120 c₂H, hc2H_props.1, hprod]
  have hc2_deg : ∀ y ∈ c₂.supp, H120.degree y = 7 := fun y hy ↦ by
    have hs := compEquivOfIso_supp e120 c₂H
    change c₂.supp = e120 '' c₂H.supp at hs
    rw [hs] at hy; obtain ⟨z, hz, rfl⟩ := hy
    rw [← iso_degree_eq e120 z, hc2H_props.2.1 z hz, hdeg]
  exact ⟨hdisc, hcard3, hzero, ⟨c₁, hc1_card', hc1_60⟩, ⟨c₂, hc2_card, hc2_deg⟩⟩

end GeneralStructureTheorems

end Papers.arxiv_2603_19669
