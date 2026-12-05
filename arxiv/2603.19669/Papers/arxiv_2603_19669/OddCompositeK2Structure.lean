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

public import Papers.arxiv_2603_19669.OddCompositeK2

/-!
# Odd Composite Groups $\Gamma(\mathbb{Z}_{p_1^{n_1} p_2^{n_2}})$: $k = 2$ Theorem & Figure 6

Formalization of the Section 8 ($k = 2$) Structure Theorem and Figure 6 verification of
`arXiv:2603.19669v1` (*Structural and Spectral Properties of Prime Order Element Graph of Finite
Abelian Groups*):

1. **Graph-isomorphism component transfer**: `poeAddGraph_compEquivOfIso`,
   `poeAddGraph_isoZeroComponentOfIso`, and `poeAddGraph_component_structure_transfer`.
2. **Section 8 $k = 2$ Structure Theorem** (`POE_GROUP_WISE.tex`, lines 2215–2217): on both
   `poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))` and `poeAddGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂))`,
   when `2 ≤ n₁ ∨ 2 ≤ n₂`, the graph is disconnected and decomposes into `C^{(0)}` (cardinality
   `p₁ * p₂`, isomorphic to `poeAddGraph (ZMod (p₁ * p₂))`) plus
   `(p₁ ^ (n₁ - 1) * p₂ ^ (n₂ - 1) - 1) / 2` regular components of cardinality `2 * p₁ * p₂` and
   degree `p₁ + p₂ - 2` (together with the connected `n₁ = 1 ∧ n₂ = 1` boundary case).
3. **Figure 6 concrete check** (`\Gamma(\mathbb{Z}_{3^2 5})`, lines 1728–1987): `2` connected
   components (`C^{(0)}` of size `15` isomorphic to `poeAddGraph (ZMod 15)` and `C^{(1)}` of size
   `30`, `6`-regular with `6` order-`9` and `24` order-`45` vertices), plus sample edges and
   non-adjacency `(3, 2) ≁ (6, 3)`.

## Source correspondence

- `POE_GROUP_WISE.tex`, Section 8, lines 1728–1987 (Figure 6) and lines 2215–2220 ($k = 2$
  Theorem).
-/

public section

namespace Papers.arxiv_2603_19669

open SimpleGraph
open scoped Papers.arxiv_2603_19669

/-! ### 1. Component Transfer Across Graph Isomorphisms -/

section IsoComponentTransfer

/-- Graph isomorphism induces an equivalence on connected components. -/
def poeAddGraph_compEquivOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.ConnectedComponent ≃ H.ConnectedComponent where
  toFun := ConnectedComponent.map e.toHom
  invFun := ConnectedComponent.map e.symm.toHom
  left_inv c := c.ind fun u ↦ by
    change G.connectedComponentMk (e.symm (e u)) = G.connectedComponentMk u; rw [e.symm_apply_apply]
  right_inv c := c.ind fun v ↦ by
    change H.connectedComponentMk (e (e.symm v)) = H.connectedComponentMk v; rw [e.apply_symm_apply]

/-- Image of a connected component support under a graph isomorphism. -/
theorem poeAddGraph_compEquivOfIso_supp {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : G.ConnectedComponent) :
    (poeAddGraph_compEquivOfIso e c).supp = e '' c.supp := by
  refine c.ind fun u ↦ ?_; ext v
  change H.connectedComponentMk v = ConnectedComponent.map e.toHom (G.connectedComponentMk u) ↔
    ∃ w, G.connectedComponentMk w = G.connectedComponentMk u ∧ e w = v
  simp only [ConnectedComponent.map_mk, ConnectedComponent.eq]
  exact ⟨fun hr ↦ ⟨e.symm v, by simpa using hr.map e.symm.toHom, e.apply_symm_apply v⟩,
    fun ⟨_, hw, hwv⟩ ↦ hwv ▸ hw.map e.toHom⟩

/-- Connected component cardinality is invariant under graph isomorphism. -/
theorem poeAddGraph_compEquivOfIso_card {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : G.ConnectedComponent) :
    Nat.card c = Nat.card (poeAddGraph_compEquivOfIso e c) := by
  obtain ⟨u, rfl⟩ := c.exists_rep
  refine Nat.card_congr
    { toFun := fun ⟨z, hz⟩ ↦ ⟨e z, by
        change z ∈ (G.connectedComponentMk u).supp at hz
        change e z ∈ (poeAddGraph_compEquivOfIso e (G.connectedComponentMk u)).supp
        rw [poeAddGraph_compEquivOfIso_supp]; exact ⟨z, hz, rfl⟩⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, by
        change w ∈ (poeAddGraph_compEquivOfIso e (G.connectedComponentMk u)).supp at hw
        rw [poeAddGraph_compEquivOfIso_supp] at hw; obtain ⟨z, hz, hzw⟩ := hw
        rwa [show e.symm w = z by rw [← hzw, e.symm_apply_apply]]⟩
      left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (e.symm_apply_apply z)
      right_inv := fun ⟨w, _⟩ ↦ Subtype.ext (e.apply_symm_apply w) }

/-- Induced graph isomorphism between pointed connected components under `e v₀ = w₀`. -/
def poeAddGraph_isoZeroComponentOfIso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v₀ : V} {w₀ : W} (e : G ≃g H) (he0 : e v₀ = w₀) :
    (G.connectedComponentMk v₀).toSimpleGraph ≃g (H.connectedComponentMk w₀).toSimpleGraph where
  toEquiv :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨e u, by
        change u ∈ (G.connectedComponentMk v₀).supp at hu
        change e u ∈ (H.connectedComponentMk w₀).supp
        rw [ConnectedComponent.mem_supp_iff] at hu ⊢
        simpa [he0] using congrArg (ConnectedComponent.map e.toHom) hu⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨e.symm v, by
        change v ∈ (H.connectedComponentMk w₀).supp at hv
        change e.symm v ∈ (G.connectedComponentMk v₀).supp
        rw [ConnectedComponent.mem_supp_iff] at hv ⊢
        have hs0 : e.symm w₀ = v₀ := by rw [← he0, e.symm_apply_apply]
        simpa [hs0] using congrArg (ConnectedComponent.map e.symm.toHom) hv⟩
      left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (e.left_inv u)
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.right_inv v) }
  map_rel_iff' := fun {u v} ↦ e.map_rel_iff

/-- Transfer of component decomposition, zero-component isomorphism, and off-zero regularity
across a graph isomorphism `e : H ≃g G` sending `v₀ ↦ w₀`. -/
theorem poeAddGraph_component_structure_transfer {V W Z : Type*}
    [Fintype V] [Fintype W] {H : SimpleGraph V} {G : SimpleGraph W} {K : SimpleGraph Z}
    [DecidableRel H.Adj] [DecidableRel G.Adj] {v₀ : V} {w₀ : W} (e : H ≃g G) (he0 : e v₀ = w₀)
    {m₀ m d N : ℕ}
    (hG0 : Nat.card (G.connectedComponentMk w₀) = m₀ ∧
      Nonempty ((G.connectedComponentMk w₀).toSimpleGraph ≃g K))
    (hN : Nat.card {c : G.ConnectedComponent // c ≠ G.connectedComponentMk w₀} = N)
    (hGne : ∀ c : G.ConnectedComponent, c ≠ G.connectedComponentMk w₀ →
      Nat.card c = m ∧ (∀ y ∈ c.supp, G.degree y = d) ∧
        ∀ [c.toSimpleGraph.LocallyFinite], c.toSimpleGraph.IsRegularOfDegree d)
    (hTot : Nat.card G.ConnectedComponent = N + 1) :
    (H.Connected ↔ G.Connected) ∧
      (Nat.card (H.connectedComponentMk v₀) = m₀ ∧
        Nonempty ((H.connectedComponentMk v₀).toSimpleGraph ≃g K)) ∧
      Nat.card {c : H.ConnectedComponent // c ≠ H.connectedComponentMk v₀} = N ∧
      (∀ c : H.ConnectedComponent, c ≠ H.connectedComponentMk v₀ →
        Nat.card c = m ∧ (∀ y ∈ c.supp, H.degree y = d) ∧
          ∀ [c.toSimpleGraph.LocallyFinite], c.toSimpleGraph.IsRegularOfDegree d) ∧
      Nat.card H.ConnectedComponent = N + 1 := by
  classical
  let eComp := poeAddGraph_compEquivOfIso e
  have heComp0 : eComp (H.connectedComponentMk v₀) = G.connectedComponentMk w₀ := by
    change ConnectedComponent.map e.toHom (H.connectedComponentMk v₀) = G.connectedComponentMk w₀
    rw [ConnectedComponent.map_mk]; exact congrArg G.connectedComponentMk he0
  let iso0 := poeAddGraph_isoZeroComponentOfIso e he0
  have hconn : H.Connected ↔ G.Connected :=
    ⟨fun hc ↦ { preconnected := fun x y ↦ by
                  simpa using (hc.preconnected (e.symm x) (e.symm y)).map e.toHom
                nonempty := ⟨w₀⟩ },
     fun hc ↦ { preconnected := fun x y ↦ by
                  simpa using (hc.preconnected (e x) (e y)).map e.symm.toHom
                nonempty := ⟨v₀⟩ }⟩
  have hzero : Nat.card (H.connectedComponentMk v₀) = m₀ ∧
      Nonempty ((H.connectedComponentMk v₀).toSimpleGraph ≃g K) := by
    obtain ⟨hiso⟩ := hG0.2
    exact ⟨by rw [Nat.card_congr iso0.toEquiv, hG0.1], ⟨iso0.trans hiso⟩⟩
  have hbij : {c : H.ConnectedComponent // c ≠ H.connectedComponentMk v₀} ≃
      {c : G.ConnectedComponent // c ≠ G.connectedComponentMk w₀} :=
    { toFun := fun ⟨c, hc⟩ ↦ ⟨eComp c, fun heq ↦ hc (eComp.injective (heq.trans heComp0.symm))⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨eComp.symm c, fun heq ↦ hc (by
        rw [← heComp0, ← heq, eComp.apply_symm_apply])⟩
      left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (eComp.left_inv c)
      right_inv := fun ⟨c, _⟩ ↦ Subtype.ext (eComp.right_inv c) }
  refine ⟨hconn, hzero, by rw [Nat.card_congr hbij, hN], fun c hc0 ↦ ?_,
    by rw [Nat.card_congr eComp, hTot]⟩
  have hprops := hGne (eComp c) (fun h ↦ hc0 (eComp.injective (h.trans heComp0.symm)))
  have hdeg : ∀ y ∈ c.supp, H.degree y = d := fun y hy ↦ by
    rw [iso_degree_eq e y]
    exact hprops.2.1 (e y) (by rw [poeAddGraph_compEquivOfIso_supp]; exact ⟨y, hy, rfl⟩)
  exact ⟨(poeAddGraph_compEquivOfIso_card e c).trans hprops.1, hdeg,
    fun v ↦ by rw [degree_connectedComponent_toSimpleGraph _ v]; exact hdeg v.1 v.2⟩

end IsoComponentTransfer

/-! ### 2. Section 8 $k = 2$ Structure Theorems (Product and Cyclic CRT Forms) -/

section Section8K2Theorems

/-- Full connected-component decomposition of `poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))`
for distinct odd primes `p₁ ≠ p₂` and `1 ≤ n₁, 1 ≤ n₂`. -/
theorem poeAddGraph_prime_pow_prod_decomposition {p₁ p₂ n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp1_gt : 2 < p₁) (hp2_gt : 2 < p₂)
    [NeZero p₁] [NeZero p₂] (hne : p₁ ≠ p₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    let G := poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))
    (G.Connected ↔ n₁ = 1 ∧ n₂ = 1) ∧
      (Nat.card (G.connectedComponentMk 0) = p₁ * p₂ ∧
        Nonempty ((G.connectedComponentMk 0).toSimpleGraph ≃g poeAddGraph (ZMod (p₁ * p₂)))) ∧
      Nat.card {c : G.ConnectedComponent // c ≠ G.connectedComponentMk 0} =
        (p₁ ^ (n₁ - 1) * p₂ ^ (n₂ - 1) - 1) / 2 ∧
      (∀ c : G.ConnectedComponent, c ≠ G.connectedComponentMk 0 →
        Nat.card c = 2 * p₁ * p₂ ∧
          (∀ y ∈ c.supp, G.degree y = p₁ + p₂ - 2) ∧
          ∀ [c.toSimpleGraph.LocallyFinite], c.toSimpleGraph.IsRegularOfDegree (p₁ + p₂ - 2)) ∧
      Nat.card G.ConnectedComponent = (p₁ ^ (n₁ - 1) * p₂ ^ (n₂ - 1) - 1) / 2 + 1 := by
  classical
  let G := poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))
  let c₀ := G.connectedComponentMk 0
  let P : ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂) → Prop := fun u ↦ ¬ (p₁ • u.1 = 0 ∧ p₂ • u.2 = 0)
  have hzero := poeAddGraph_prime_pow_prod_zeroComponent hp₁ hp₂ hne hn₁ hn₂
  have hP_closed : ∀ u, P u → ∀ v, G.Adj u v → P v := fun u hu v hadj hv ↦ by
    have huv : G.connectedComponentMk u = G.connectedComponentMk v :=
      ConnectedComponent.sound (Adj.reachable hadj)
    have hu_mem : u ∈ c₀.supp := (ConnectedComponent.mem_supp_iff _ _).mpr
      (huv.trans ((ConnectedComponent.mem_supp_iff _ _).mp (hzero.1 ▸ hv)))
    rw [hzero.1] at hu_mem; exact hu hu_mem
  have hP_comp : ∀ u, P u → Nat.card (G.connectedComponentMk u) = 2 * p₁ * p₂ ∧
      (∀ y ∈ (G.connectedComponentMk u).supp, G.degree y = p₁ + p₂ - 2) ∧
      ∀ [(G.connectedComponentMk u).toSimpleGraph.LocallyFinite],
        (G.connectedComponentMk u).toSimpleGraph.IsRegularOfDegree (p₁ + p₂ - 2) :=
    fun u hu ↦ (poeAddGraph_prime_pow_prod_higher_component hp₁ hp₂ hp1_gt hp2_gt hne hn₁ hn₂ hu).2
  have hm_pos : 0 < 2 * p₁ * p₂ := by positivity
  have hcount := ncard_components_of_pred_uniform_card P (2 * p₁ * p₂) hm_pos
    hP_closed (fun u hu ↦ (hP_comp u hu).1)
  have hnotP_card : (Finset.univ.filter fun u : ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂) ↦ ¬ P u).card =
      p₁ * p₂ := by
    have heq : (Finset.univ.filter fun u : ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂) ↦ ¬ P u) =
        Finset.univ.filter fun u ↦ u ∈ c₀.supp := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, not_not]; rw [hzero.1]; rfl
    rw [heq, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact hzero.2.1
  have hP_card : (Finset.univ.filter P).card = p₁ ^ n₁ * p₂ ^ n₂ - p₁ * p₂ := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂)))) P
    rw [hnotP_card, Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card] at hsplit
    omega
  have hodd1 : Odd (p₁ ^ (n₁ - 1)) := (hp₁.odd_of_ne_two hp1_gt.ne').pow
  have hodd2 : Odd (p₂ ^ (n₂ - 1)) := (hp₂.odd_of_ne_two hp2_gt.ne').pow
  obtain ⟨m, hm⟩ := hodd1.mul hodd2
  have hm1 : p₁ ^ (n₁ - 1) * p₂ ^ (n₂ - 1) - 1 = 2 * m := by omega
  have hdiv : (p₁ ^ (n₁ - 1) * p₂ ^ (n₂ - 1) - 1) / 2 = m := by
    rw [hm1, Nat.mul_div_cancel_left _ (by decide)]
  have hpow : p₁ ^ n₁ * p₂ ^ n₂ - p₁ * p₂ =
      (2 * p₁ * p₂) * ((p₁ ^ (n₁ - 1) * p₂ ^ (n₂ - 1) - 1) / 2) := by
    have h1 : p₁ ^ n₁ = p₁ * p₁ ^ (n₁ - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn₁]
    have h2 : p₂ ^ n₂ = p₂ * p₂ ^ (n₂ - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn₂]
    calc p₁ ^ n₁ * p₂ ^ n₂ - p₁ * p₂
        = p₁ * p₂ * (p₁ ^ (n₁ - 1) * p₂ ^ (n₂ - 1)) - p₁ * p₂ * 1 := by
          rw [h1, h2, mul_mul_mul_comm, mul_one]
      _ = p₁ * p₂ * (p₁ ^ (n₁ - 1) * p₂ ^ (n₂ - 1) - 1) := (Nat.mul_sub _ _ _).symm
      _ = (2 * p₁ * p₂) * ((p₁ ^ (n₁ - 1) * p₂ ^ (n₂ - 1) - 1) / 2) := by
        rw [hdiv, hm1]; ring
  have hbij : {c : G.ConnectedComponent // c ≠ c₀} ≃
      {c : G.ConnectedComponent // ∃ u, P u ∧ G.connectedComponentMk u = c} :=
    { toFun := fun ⟨c, hc0⟩ ↦ ⟨c, by
        obtain ⟨u, rfl⟩ := c.exists_rep
        exact ⟨u, fun hu0 ↦ hc0 ((ConnectedComponent.mem_supp_iff _ _).mp (hzero.1 ▸ hu0)), rfl⟩⟩
      invFun := fun ⟨c, hc⟩ ↦ ⟨c, fun heq ↦ by
        obtain ⟨u, hu, hcu⟩ := hc
        have hmem : u ∈ c₀.supp := (ConnectedComponent.mem_supp_iff _ _).mpr (hcu.trans heq)
        rw [hzero.1] at hmem; exact hu hmem⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hne0_card : Nat.card {c : G.ConnectedComponent // c ≠ c₀} =
      (p₁ ^ (n₁ - 1) * p₂ ^ (n₂ - 1) - 1) / 2 := by
    rw [Nat.card_congr hbij, hcount.2, hP_card, hpow, Nat.mul_div_cancel_left _ hm_pos]
  have hne0_props : ∀ c : G.ConnectedComponent, c ≠ c₀ →
      Nat.card c = 2 * p₁ * p₂ ∧ (∀ y ∈ c.supp, G.degree y = p₁ + p₂ - 2) ∧
        ∀ [c.toSimpleGraph.LocallyFinite], c.toSimpleGraph.IsRegularOfDegree (p₁ + p₂ - 2) := by
    intro c hc0; obtain ⟨u, rfl⟩ := c.exists_rep
    exact hP_comp u (fun hu0 ↦ hc0 ((ConnectedComponent.mem_supp_iff _ _).mp (hzero.1 ▸ hu0)))
  have htotal : Nat.card G.ConnectedComponent = (p₁ ^ (n₁ - 1) * p₂ ^ (n₂ - 1) - 1) / 2 + 1 := by
    rw [Nat.card_eq_fintype_card]
    have hsplit := Finset.card_erase_add_one (Finset.mem_univ c₀)
    have hsub : (Finset.univ.erase c₀).card = Nat.card {c : G.ConnectedComponent // c ≠ c₀} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; congr 1; ext c; simp
    rw [Finset.card_univ] at hsplit; rw [← hsplit, hsub, hne0_card]
  exact ⟨poeAddGraph_prime_pow_prod_connected_iff hp₁ hp₂ hne hn₁ hn₂,
    ⟨hzero.2.1, hzero.2.2.2⟩, hne0_card, hne0_props, htotal⟩

/-- **Section 8 $k = 2$ Theorem (product form, `2 ≤ n₁ ∨ 2 ≤ n₂`)** (`POE_GROUP_WISE.tex`,
lines 2215–2217): `poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))` is disconnected and decomposes
into `C^{(0)} ≃g poeAddGraph (ZMod (p₁ * p₂))` and `(p₁ ^ (n₁ - 1) * p₂ ^ (n₂ - 1) - 1) / 2`
`(p₁ + p₂ - 2)`-regular components of size `2 * p₁ * p₂`. -/
theorem poeAddGraph_prime_pow_prod_structure {p₁ p₂ n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp1_gt : 2 < p₁) (hp2_gt : 2 < p₂)
    [NeZero p₁] [NeZero p₂] (hne : p₁ ≠ p₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hgt : 2 ≤ n₁ ∨ 2 ≤ n₂) :
    let G := poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))
    ¬ G.Connected ∧
      (Nat.card (G.connectedComponentMk 0) = p₁ * p₂ ∧
        Nonempty ((G.connectedComponentMk 0).toSimpleGraph ≃g poeAddGraph (ZMod (p₁ * p₂)))) ∧
      Nat.card {c : G.ConnectedComponent // c ≠ G.connectedComponentMk 0} =
        (p₁ ^ (n₁ - 1) * p₂ ^ (n₂ - 1) - 1) / 2 ∧
      (∀ c : G.ConnectedComponent, c ≠ G.connectedComponentMk 0 →
        Nat.card c = 2 * p₁ * p₂ ∧
          (∀ y ∈ c.supp, G.degree y = p₁ + p₂ - 2) ∧
          ∀ [c.toSimpleGraph.LocallyFinite], c.toSimpleGraph.IsRegularOfDegree (p₁ + p₂ - 2)) ∧
      Nat.card G.ConnectedComponent = (p₁ ^ (n₁ - 1) * p₂ ^ (n₂ - 1) - 1) / 2 + 1 :=
  let hd := poeAddGraph_prime_pow_prod_decomposition hp₁ hp₂ hp1_gt hp2_gt hne hn₁ hn₂
  ⟨poeAddGraph_prime_pow_prod_not_connected hp₁ hp₂ hne hn₁ hn₂ hgt, hd.2⟩

/-- **Section 8 $k = 2$ Theorem (cyclic CRT form, `2 ≤ n₁ ∨ 2 ≤ n₂`)** (`POE_GROUP_WISE.tex`,
lines 2215–2217): `poeAddGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂))` is disconnected and decomposes into
`C^{(0)} ≃g poeAddGraph (ZMod (p₁ * p₂))` and `(p₁ ^ (n₁ - 1) * p₂ ^ (n₂ - 1) - 1) / 2`
`(p₁ + p₂ - 2)`-regular components of size `2 * p₁ * p₂`. -/
theorem poeAddGraph_prime_pow_mul_structure {p₁ p₂ n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp1_gt : 2 < p₁) (hp2_gt : 2 < p₂)
    [NeZero p₁] [NeZero p₂] (hne : p₁ ≠ p₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hgt : 2 ≤ n₁ ∨ 2 ≤ n₂) :
    let H := poeAddGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂))
    ¬ H.Connected ∧
      (Nat.card (H.connectedComponentMk 0) = p₁ * p₂ ∧
        Nonempty ((H.connectedComponentMk 0).toSimpleGraph ≃g poeAddGraph (ZMod (p₁ * p₂)))) ∧
      Nat.card {c : H.ConnectedComponent // c ≠ H.connectedComponentMk 0} =
        (p₁ ^ (n₁ - 1) * p₂ ^ (n₂ - 1) - 1) / 2 ∧
      (∀ c : H.ConnectedComponent, c ≠ H.connectedComponentMk 0 →
        Nat.card c = 2 * p₁ * p₂ ∧
          (∀ y ∈ c.supp, H.degree y = p₁ + p₂ - 2) ∧
          ∀ [c.toSimpleGraph.LocallyFinite], c.toSimpleGraph.IsRegularOfDegree (p₁ + p₂ - 2)) ∧
      Nat.card H.ConnectedComponent = (p₁ ^ (n₁ - 1) * p₂ ^ (n₂ - 1) - 1) / 2 + 1 := by
  classical
  have hcop : Nat.Coprime (p₁ ^ n₁) (p₂ ^ n₂) :=
    Nat.Coprime.pow n₁ n₂ ((Nat.coprime_primes hp₁ hp₂).mpr hne)
  have hst := poeAddGraph_prime_pow_prod_structure hp₁ hp₂ hp1_gt hp2_gt hne hn₁ hn₂ hgt
  have ht := poeAddGraph_component_structure_transfer (poeAddGraphZModProdIso hcop)
    (poeAddGraphZModProdIso_zero hcop) hst.2.1 hst.2.2.1 hst.2.2.2.1 hst.2.2.2.2
  exact ⟨(ht.1.not).mpr hst.1, ht.2⟩

/-- Boundary case `n₁ = 1 ∧ n₂ = 1`: `poeAddGraph (ZMod p₁ × ZMod p₂)` and
`poeAddGraph (ZMod (p₁ * p₂))` are connected (`1` component isomorphic to
`poeAddGraph (ZMod (p₁ * p₂))`). -/
theorem poeAddGraph_prime_prod_connected_structure {p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp1_gt : 2 < p₁) (hp2_gt : 2 < p₂)
    [NeZero p₁] [NeZero p₂] (hne : p₁ ≠ p₂) :
    let G := poeAddGraph (ZMod p₁ × ZMod p₂)
    let H := poeAddGraph (ZMod (p₁ * p₂))
    G.Connected ∧ H.Connected ∧
      Nat.card G.ConnectedComponent = 1 ∧ Nat.card H.ConnectedComponent = 1 ∧
      Nonempty (G ≃g H) := by
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  let e := (poeAddGraphZModProdIso hcop).symm
  let ePow : poeAddGraph (ZMod p₁ × ZMod p₂) ≃g poeAddGraph (ZMod (p₁ ^ 1) × ZMod (p₂ ^ 1)) :=
    poeAddGraphIsoOfAddEquiv
      ((ZMod.ringEquivCongr (pow_one p₁).symm).toAddEquiv.prodCongr
        (ZMod.ringEquivCongr (pow_one p₂).symm).toAddEquiv)
  have hd := poeAddGraph_prime_pow_prod_decomposition (n₁ := 1) (n₂ := 1)
    hp₁ hp₂ hp1_gt hp2_gt hne le_rfl le_rfl
  dsimp only at hd
  have hPowC : (poeAddGraph (ZMod (p₁ ^ 1) × ZMod (p₂ ^ 1))).Connected := hd.1.mpr ⟨rfl, rfl⟩
  have hGc : (poeAddGraph (ZMod p₁ × ZMod p₂)).Connected :=
    { preconnected := fun x y ↦ by
        simpa using (hPowC.preconnected (ePow x) (ePow y)).map ePow.symm.toHom
      nonempty := ⟨0⟩ }
  have hHc : (poeAddGraph (ZMod (p₁ * p₂))).Connected :=
    { preconnected := fun x y ↦ by simpa using (hGc.preconnected (e.symm x) (e.symm y)).map e.toHom
      nonempty := ⟨0⟩ }
  have hG1 : Nat.card (poeAddGraph (ZMod p₁ × ZMod p₂)).ConnectedComponent = 1 := by
    rw [Nat.card_congr (poeAddGraph_compEquivOfIso ePow)]
    simpa using hd.2.2.2.2
  have hH1 : Nat.card (poeAddGraph (ZMod (p₁ * p₂))).ConnectedComponent = 1 := by
    rw [Nat.card_congr (poeAddGraph_compEquivOfIso e.symm), hG1]
  exact ⟨hGc, hHc, hG1, hH1, ⟨e⟩⟩

end Section8K2Theorems

/-! ### 3. Concrete Verification: Figure 6 ($\Gamma(\mathbb{Z}_{3^2 \cdot 5})$) -/

section Figure6Checks

/-- Concrete verification for Figure 6 (`POE_GROUP_WISE.tex`, lines 1728–1987):
`poeAddGraph (ZMod 9 × ZMod 5)` and `poeAddGraph (ZMod 45)` are disconnected with `2` connected
components — the `15`-vertex `0`-component isomorphic to `poeAddGraph (ZMod 15)` and one
`6`-regular `30`-vertex component at `(1, 0)` (`6` elements of order `9`, `24` elements of order
`45`) — together with concrete Figure 6 edges and non-adjacency `(3, 2) ≁ (6, 3)`. -/
theorem fig6_zmod_45_checks :
    let G := poeAddGraph (ZMod 9 × ZMod 5)
    let H := poeAddGraph (ZMod 45)
    ¬ G.Connected ∧ ¬ H.Connected ∧
      Nat.card G.ConnectedComponent = 2 ∧ Nat.card H.ConnectedComponent = 2 ∧
      Nat.card (G.connectedComponentMk (0, 0)) = 15 ∧
      Nonempty ((G.connectedComponentMk (0, 0)).toSimpleGraph ≃g poeAddGraph (ZMod 15)) ∧
      Nat.card (G.connectedComponentMk (1, 0)) = 30 ∧
      G.connectedComponentMk (1, 0) ≠ G.connectedComponentMk (0, 0) ∧
      (∀ y ∈ (G.connectedComponentMk (1, 0)).supp, G.degree y = 6) ∧
      (∀ [((G.connectedComponentMk (1, 0)).toSimpleGraph).LocallyFinite],
        (G.connectedComponentMk (1, 0)).toSimpleGraph.IsRegularOfDegree 6) ∧
      Nat.card {z // z ∈ (G.connectedComponentMk (1, 0)).supp ∧ addOrderOf z = 9} = 6 ∧
      Nat.card {z // z ∈ (G.connectedComponentMk (1, 0)).supp ∧ addOrderOf z = 45} = 24 ∧
      G.Adj (0, 0) (3, 0) ∧ G.Adj (0, 0) (0, 1) ∧ G.Adj (3, 1) (6, 3) ∧
      G.Adj (3, 2) (6, 4) ∧ ¬ G.Adj (3, 2) (6, 3) ∧
      G.Adj (1, 0) (5, 0) ∧ G.Adj (1, 0) (8, 1) ∧ G.Adj (7, 4) (2, 4) := by
  have hp3 : Nat.Prime 3 := by decide
  have hp5 : Nat.Prime 5 := by decide
  have hstG := poeAddGraph_prime_pow_prod_structure (p₁ := 3) (p₂ := 5) (n₁ := 2) (n₂ := 1)
    hp3 hp5 (by decide) (by decide) (by decide) (by omega) (by omega) (Or.inl le_rfl)
  dsimp only at hstG
  have hstH := poeAddGraph_prime_pow_mul_structure (p₁ := 3) (p₂ := 5) (n₁ := 2) (n₂ := 1)
    hp3 hp5 (by decide) (by decide) (by decide) (by omega) (by omega) (Or.inl le_rfl)
  dsimp only at hstH
  let G := poeAddGraph (ZMod 9 × ZMod 5)
  let H := poeAddGraph (ZMod 45)
  have hG2 : Nat.card G.ConnectedComponent = 2 := hstG.2.2.2.2
  have hH2 : Nat.card H.ConnectedComponent = 2 := hstH.2.2.2.2
  have hord10 : addOrderOf ((1, 0) : ZMod (3 ^ 2) × ZMod (5 ^ 1)) = 3 ^ 2 := by
    have h1 : addOrderOf (1 : ZMod (3 ^ 2)) = 3 ^ 2 := by simp
    have h0 : addOrderOf (0 : ZMod (5 ^ 1)) = 5 ^ 0 := by simp
    simpa using (addOrderOf_prod_eq_prime_pow_mul_iff (n₁ := 2) (n₂ := 1) (k₁ := 2) (k₂ := 0)
      hp3 hp5 (by decide) (1, 0)).mpr ⟨h1, h0⟩
  have hc1 := poeAddGraph_prime_pow_prod_component_order_fst_pow (p₁ := 3) (p₂ := 5) (n₁ := 2)
    (n₂ := 1) (k₁ := 2) hp3 hp5 (by decide) (by decide) (by decide) le_rfl le_rfl (Or.inl hord10)
  dsimp only at hc1
  have hc1_ne0 : G.connectedComponentMk (1, 0) ≠ G.connectedComponentMk (0, 0) := by
    intro heq
    have hmem : (1, 0) ∈ (G.connectedComponentMk (0, 0)).supp :=
      (ConnectedComponent.mem_supp_iff _ _).mpr heq
    have h0 := (poeAddGraph_prime_pow_prod_zeroComponent (p₁ := 3) (p₂ := 5) (n₁ := 2) (n₂ := 1)
      hp3 hp5 (by decide) (by omega) le_rfl).1
    have hmem' : ((1, 0) : ZMod (3 ^ 2) × ZMod (5 ^ 1)) ∈
        {u : ZMod (3 ^ 2) × ZMod (5 ^ 1) | 3 • u.1 = 0 ∧ 5 • u.2 = 0} := h0 ▸ hmem
    exact absurd hmem'.1 (by decide)
  have mk_p1 : ∀ x y : ZMod 9 × ZMod 5, x ≠ y → (x.1 + y.1 : ZMod 9) ≠ 0 →
      (3 : ℕ) • (x.1 + y.1 : ZMod 9) = 0 → x.2 + y.2 = 0 → G.Adj x y := fun x y hne hnz h3 h2 ↦ by
    change (poeAddGraph (ZMod (3 ^ 2) × ZMod (5 ^ 1))).Adj x y
    rw [poeAddGraph_prime_pow_prod_adj_iff (n₁ := 2) (n₂ := 1) hp3 hp5 (by decide)]
    exact ⟨hne, Or.inl ⟨(addOrderOf_eq_prime_iff_zmod (n := 2) hp3 _).mpr ⟨hnz, h3⟩, h2⟩⟩
  have mk_p2 : ∀ x y : ZMod 9 × ZMod 5, x ≠ y → x.1 + y.1 = 0 → (x.2 + y.2 : ZMod 5) ≠ 0 →
      (5 : ℕ) • (x.2 + y.2 : ZMod 5) = 0 → G.Adj x y := fun x y hne h1 hnz h5 ↦ by
    change (poeAddGraph (ZMod (3 ^ 2) × ZMod (5 ^ 1))).Adj x y
    rw [poeAddGraph_prime_pow_prod_adj_iff (n₁ := 2) (n₂ := 1) hp3 hp5 (by decide)]
    exact ⟨hne, Or.inr ⟨h1, (addOrderOf_eq_prime_iff_zmod (n := 1) hp5 _).mpr ⟨hnz, h5⟩⟩⟩
  have hn32_63 : ¬ G.Adj (3, 2) (6, 3) := by
    change ¬ (poeAddGraph (ZMod (3 ^ 2) × ZMod (5 ^ 1))).Adj (3, 2) (6, 3)
    rw [poeAddGraph_prime_pow_prod_adj_iff (n₁ := 2) (n₂ := 1) hp3 hp5 (by decide)]
    rintro ⟨_, ⟨h1, _⟩ | ⟨_, h2⟩⟩
    · rw [show ((3, 2) : ZMod (3 ^ 2) × ZMod (5 ^ 1)).1 + (6, 3).1 = 0 by decide,
        addOrderOf_zero] at h1
      omega
    · rw [show ((3, 2) : ZMod (3 ^ 2) × ZMod (5 ^ 1)).2 + (6, 3).2 = 0 by decide,
        addOrderOf_zero] at h2
      omega
  exact ⟨hstG.1, hstH.1, hG2, hH2, hstG.2.1.1, hstG.2.1.2, by simpa using hc1.2.1, hc1_ne0,
    by simpa using hc1.2.2.1, fun v ↦ by simpa using hc1.2.2.2.1 v,
    by simpa using hc1.2.2.2.2.1, by simpa using hc1.2.2.2.2.2.1,
    mk_p1 _ _ (by decide) (by decide) (by decide) (by decide),
    mk_p2 _ _ (by decide) (by decide) (by decide) (by decide),
    mk_p2 _ _ (by decide) (by decide) (by decide) (by decide),
    mk_p2 _ _ (by decide) (by decide) (by decide) (by decide),
    hn32_63,
    mk_p1 _ _ (by decide) (by decide) (by decide) (by decide),
    mk_p2 _ _ (by decide) (by decide) (by decide) (by decide),
    mk_p2 _ _ (by decide) (by decide) (by decide) (by decide)⟩

end Figure6Checks

end Papers.arxiv_2603_19669
