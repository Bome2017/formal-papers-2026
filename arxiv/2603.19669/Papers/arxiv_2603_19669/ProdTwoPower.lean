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

public import Papers.arxiv_2603_19669.Defs

/-!
# Prime Order Element Graphs of Direct Products of Cyclic $2$-Power Groups

Formalization of Section 6 of `arXiv:2603.19669v1` (*Structural and Spectral Properties of Prime
Order Element Graph of Finite Abelian Groups*) on
`poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))` (`∀ i, 1 ≤ n i`):

- **2-torsion component & connectedness**:
  `poeAddGraph_pi_zmod_two_eq_top`, `poeAddGraph_pi_zmod_two_pow_card_two_torsion`,
  `poeAddGraph_pi_zmod_two_pow_component_zero` (`K_{2^k}` at `0`),
  `poeAddGraph_pi_zmod_two_pow_connected_iff`, `poeAddGraph_pi_zmod_two_pow_not_connected_iff`.
- **Element-order counts**:
  `card_addOrderOf_eq_two_pow_pi_zmod`, `card_addOrderOf_eq_four_pi_zmod` (with the true exponents
  `min (n i) t` and `min (n i) (t - 1)`).
- **Order-4 coset components**:
  `poeAddGraph_pi_zmod_two_pow_component_order_four`,
  `poeAddGraph_pi_zmod_two_pow_isRegularOfDegree_order_four` (`(2 ^ k - 2)`-regular),
  `poeAddGraph_pi_zmod_two_pow_card_components_order_four`.
- **Order-`2 ^ t` bicoset components (`3 ≤ t`)**:
  `poeAddGraph_pi_zmod_two_pow_component_order_two_pow`,
  `poeAddGraph_pi_zmod_two_pow_isRegularOfDegree_order_two_pow` (`(2 ^ k - 1)`-regular),
  `poeAddGraph_pi_zmod_two_pow_card_components_order_two_pow`.
- **Combined structural theorem & concrete check** (Section 6 Theorem and Figure 4):
  `poeAddGraph_pi_zmod_two_pow_structure`,
  `poeAddGraph_pi_zmod_two_pow_component_partition`,
  `fig4_zmod_two_prod_eight_checks` (`ZMod 2 × ZMod 8`).

Note that `2 ≤ k` is required in `\label{Third 2-group}`, and the
Section 6 Theorem: the single-factor case `k = 1` reduces to Section 5 (`ZMod (2 ^ n)`), where
order-`4` elements are isolated vertices (component size `1 ≠ 2 ^ 1`) and order-`2 ^ t` (`t ≥ 3`)
components are edges `K_2` (component size `2 ≠ 2 ^ 2`).

## Formalization Notes

- **Erratum 2** (`POE_GROUP_WISE.tex`, lines 1174–1176): states the
  number of elements of order `2 ^ t` (`t ≥ 2`) in `∏ i, ZMod (2 ^ (n i))` as `2 ^ c - 2 ^ d`
  with `c = ∑ i, min (n i) (2 ^ t)` and `d = ∑ i, min (n i) (2 ^ (t - 1))`, whereas the proof
  itself (line 1197) derives the true exponents `min (n i) t` and `min (n i) (t - 1)`. Formalized
  with `min (n i) t` and `min (n i) (t - 1)` in `card_addOrderOf_eq_two_pow_pi_zmod`.
- **Erratum 3** (`POE_GROUP_WISE.tex`, `\label{Forth 2-group}` and Section 6 Theorem item 3,
  lines 1214–1228): repeats `min (n i) (2 ^ t)` and `min (n i) (2 ^ (t - 1))` in the count of
  components containing elements of order `2 ^ t` (`t ≥ 3`). Repaired using `min (n i) t` and
  `min (n i) (t - 1)` in `poeAddGraph_pi_zmod_two_pow_card_components_order_two_pow` and
  `poeAddGraph_pi_zmod_two_pow_structure`.
-/

public section

namespace Papers.arxiv_2603_19669

open scoped Papers.arxiv_2603_19669

private lemma ncard_components_of_filter_uniform_card {V : Type*} [Fintype V]
    {G : SimpleGraph V} (P : V → Prop) [DecidablePred P] (m : ℕ) (hm : 0 < m)
    (hclosed : ∀ u, P u → ∀ v, G.Adj u v → P v)
    (hcard : ∀ u, P u → Nat.card (G.connectedComponentMk u) = m) :
    m ∣ (Finset.univ.filter P).card ∧
      Nat.card {c : G.ConnectedComponent // ∃ u, P u ∧ G.connectedComponentMk u = c} =
        (Finset.univ.filter P).card / m := by
  let T := Finset.univ.filter P
  have hc := ncard_components_of_closed_uniform_card T m hm
    (fun u hu v hadj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hclosed u (Finset.mem_filter.mp hu).2 v hadj⟩)
    (fun u hu ↦ hcard u (Finset.mem_filter.mp hu).2)
  have heq : {c : G.ConnectedComponent // ∃ u ∈ T, G.connectedComponentMk u = c} ≃
      {c : G.ConnectedComponent // ∃ u, P u ∧ G.connectedComponentMk u = c} :=
    { toFun := fun ⟨c, hc'⟩ ↦ ⟨c, by
        obtain ⟨u, hu, rfl⟩ := hc'; exact ⟨u, (Finset.mem_filter.mp hu).2, rfl⟩⟩
      invFun := fun ⟨c, hc'⟩ ↦ ⟨c, by
        obtain ⟨u, hu, rfl⟩ := hc'
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact ⟨hc.1, by rw [← Nat.card_congr heq, hc.2]⟩

/-! ### 1. Section 6: Prime Order Element Graphs of $\prod_{i=1}^k \mathbb{Z}_{2^{n_i}}$ -/

section ProdTwoPow

private lemma isAddPGroup_two_pi_zmod_two_pow {k : ℕ} (n : Fin k → ℕ) :
    IsAddPGroup 2 (∀ i : Fin k, ZMod (2 ^ n i)) := by
  refine IsAddPGroup.of_card (n := ∑ i : Fin k, n i) ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  simp [ZMod.card, Finset.prod_pow_eq_pow_sum]

private lemma two_pow_nsmul_eq_zero_of_two {A : Type*} [AddCommMonoid A] {u : A}
    (hu : 2 • u = 0) {m : ℕ} (hm : 1 ≤ m) :
    (2 ^ m) • u = 0 := by
  rw [show m = 1 + (m - 1) by omega, pow_add, pow_one, mul_nsmul, hu, nsmul_zero]

private lemma addOrderOf_eq_two_pow_iff {A : Type*} [AddMonoid A] {t : ℕ} (ht : 1 ≤ t) (x : A) :
    addOrderOf x = 2 ^ t ↔ (2 ^ t) • x = 0 ∧ (2 ^ (t - 1)) • x ≠ 0 := by
  refine ⟨fun h ↦ ⟨h ▸ addOrderOf_nsmul_eq_zero x, fun h0 ↦ ?_⟩, fun ⟨ht0, ht1⟩ ↦ ?_⟩
  · have hle : 2 ^ t ≤ 2 ^ (t - 1) :=
      Nat.le_of_dvd (pow_pos two_pos _) (h ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0)
    have hlt : 2 ^ (t - 1) < 2 ^ t :=
      Nat.pow_lt_pow_right (by omega) (Nat.sub_lt ht Nat.zero_lt_one)
    omega
  · obtain ⟨m, hm, hord⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).mp (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ht0)
    have hmt : m = t := by
      by_contra hne
      exact ht1 (by
        rw [← addOrderOf_dvd_iff_nsmul_eq_zero, hord]; exact Nat.pow_dvd_pow 2 (by omega))
    simpa [hmt] using hord

private lemma card_filter_two_pow_nsmul_eq_zero_pi_zmod {k : ℕ} (n : Fin k → ℕ) (s : ℕ) :
    (Finset.univ.filter fun x : (∀ i : Fin k, ZMod (2 ^ n i)) ↦ (2 ^ s) • x = 0).card =
      2 ^ (∑ i : Fin k, min (n i) s) := by
  have hpi :
      (Finset.univ.filter fun x : (∀ i : Fin k, ZMod (2 ^ n i)) ↦ (2 ^ s) • x = 0) =
        Fintype.piFinset fun i : Fin k ↦
          Finset.univ.filter fun a : ZMod (2 ^ n i) ↦ (2 ^ s) • a = 0 := by
    ext x; simp [Fintype.mem_piFinset, funext_iff]
  rw [hpi, Fintype.card_piFinset]
  have hfac : ∀ i : Fin k,
      (Finset.univ.filter fun a : ZMod (2 ^ n i) ↦ (2 ^ s) • a = 0).card = 2 ^ min (n i) s := by
    intro i
    by_cases hle : s ≤ n i
    · have _hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [min_eq_right hle, card_filter_prime_pow_nsmul_eq_zero_zmod hle]
    · have hge : n i ≤ s := by omega
      rw [min_eq_left hge]
      have huniv :
          (Finset.univ.filter fun a : ZMod (2 ^ n i) ↦ (2 ^ s) • a = 0) = Finset.univ := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hni : (2 ^ n i) • a = 0 := by
          rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
          simpa [Nat.card_eq_fintype_card, ZMod.card] using addOrderOf_dvd_natCard a
        rw [show s = n i + (s - n i) by omega, pow_add, mul_nsmul, hni, nsmul_zero]
      rw [huniv, Finset.card_univ, ZMod.card]
  simp_rw [hfac, Finset.prod_pow_eq_pow_sum]

private lemma two_torsion_eq_neg {A : Type*} [AddCommGroup A] {u : A} (hu : 2 • u = 0) :
    -u = u := by
  rw [eq_comm, eq_neg_iff_add_eq_zero, ← two_nsmul]; exact hu

private lemma poeAddGraph_pi_zmod_two_pow_adj_two_torsion_iff {k : ℕ} (n : Fin k → ℕ)
    {x y : ∀ i : Fin k, ZMod (2 ^ n i)} :
    (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).Adj x y ↔
      x ≠ y ∧ x + y ≠ 0 ∧ 2 • (x + y) = 0 := by
  rw [poeAddGraph_adj]
  refine and_congr Iff.rfl ⟨fun hp ↦ ?_, fun ⟨hne0, h2⟩ ↦ ?_⟩
  · obtain ⟨m, hm⟩ := (isAddPGroup_two_pi_zmod_two_pow n).exists_addOrderOf_eq_pow (x + y)
    have hp2 : addOrderOf (x + y) = 2 := by
      rw [hm] at hp ⊢
      rcases m with _ | _ | m
      · simp only [pow_zero] at hp; exact absurd hp Nat.not_prime_one
      · simp
      · exfalso
        rcases hp.eq_one_or_self_of_dvd 2 (dvd_pow_self 2 (by omega)) with h1 | h2
        · omega
        · have hlt : 2 ^ 1 < 2 ^ (m + 2) := Nat.pow_lt_pow_right (by omega) (by omega); omega
    refine ⟨fun h0 ↦ ?_, addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hp2])⟩
    rw [h0, addOrderOf_zero] at hp2; omega
  · have hord : addOrderOf (x + y) = 2 :=
      (Nat.prime_two.eq_one_or_self_of_dvd _
        (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2)).resolve_left
        (fun h1 ↦ hne0 (AddMonoid.addOrderOf_eq_one_iff.mp h1))
    rw [hord]; exact Nat.prime_two

/-- `poeAddGraph (Fin k → ZMod 2)` is the complete graph `⊤` (`K_{2^k}`). -/
theorem poeAddGraph_pi_zmod_two_eq_top (k : ℕ) :
    poeAddGraph (Fin k → ZMod 2) = ⊤ := by
  ext x y
  rw [SimpleGraph.top_adj, poeAddGraph_adj]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
  have h2 : 2 • (x + y) = 0 := funext fun i ↦ (by decide : ∀ a : ZMod 2, 2 • a = 0) (x i + y i)
  have hxy0 : x + y ≠ 0 := fun h0 ↦ hne <|
    (eq_neg_iff_add_eq_zero.mpr h0).trans
      (funext fun i ↦ (by decide : ∀ a : ZMod 2, -a = a) (y i))
  have hord : addOrderOf (x + y) = 2 :=
    (Nat.prime_two.eq_one_or_self_of_dvd _ (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2)).resolve_left
      (fun h1 ↦ hxy0 (AddMonoid.addOrderOf_eq_one_iff.mp h1))
  rw [hord]; exact Nat.prime_two

/-- In `∀ i : Fin k, ZMod (2 ^ n i)` (`∀ i, 1 ≤ n i`), the `2`-torsion subgroup `{x | 2 • x = 0}`
has cardinality `2 ^ k` and contains `2 ^ k - 1` elements of order `2`. -/
theorem poeAddGraph_pi_zmod_two_pow_card_two_torsion {k : ℕ} (n : Fin k → ℕ)
    (hn : ∀ i, 1 ≤ n i) :
    (Finset.univ.filter fun x : (∀ i : Fin k, ZMod (2 ^ n i)) ↦ 2 • x = 0).card = 2 ^ k ∧
      (Finset.univ.filter fun x : (∀ i : Fin k, ZMod (2 ^ n i)) ↦ addOrderOf x = 2).card =
        2 ^ k - 1 := by
  have hsum : (∑ i : Fin k, min (n i) 1) = k := by
    have hmin : ∀ i : Fin k, min (n i) 1 = 1 := fun i ↦ min_eq_right (hn i); simp [hmin]
  have hcard :
      (Finset.univ.filter fun x : (∀ i : Fin k, ZMod (2 ^ n i)) ↦ 2 • x = 0).card = 2 ^ k := by
    simpa [hsum] using card_filter_two_pow_nsmul_eq_zero_pi_zmod n 1
  have hord2 :
      (Finset.univ.filter fun x : (∀ i : Fin k, ZMod (2 ^ n i)) ↦ addOrderOf x = 2) =
        (Finset.univ.filter fun x : (∀ i : Fin k, ZMod (2 ^ n i)) ↦ 2 • x = 0).erase 0 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    refine ⟨fun hx ↦ ⟨fun hx0 ↦ by rw [hx0, addOrderOf_zero] at hx; omega,
        addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hx])⟩,
      fun ⟨hx0, h2x⟩ ↦ (Nat.prime_two.eq_one_or_self_of_dvd _
        (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2x)).resolve_left
        (fun h1 ↦ hx0 (AddMonoid.addOrderOf_eq_one_iff.mp h1))⟩
  refine ⟨hcard, ?_⟩
  rw [hord2, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp⟩), hcard]

/-- In `poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))` (`∀ i, 1 ≤ n i`), the connected component of
`0` is `{x | 2 • x = 0}` of cardinality `2 ^ k`, isomorphic to `poeAddGraph (Fin k → ZMod 2)` and
to the complete graph `⊤ : SimpleGraph (Fin k → ZMod 2)`. -/
theorem poeAddGraph_pi_zmod_two_pow_component_zero {k : ℕ} (n : Fin k → ℕ)
    (hn : ∀ i, 1 ≤ n i) :
    ((poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk 0).supp =
        {x | 2 • x = 0} ∧
      Nat.card ((poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk 0) = 2 ^ k ∧
        Nonempty
          (((poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk 0).toSimpleGraph
            ≃g poeAddGraph (Fin k → ZMod 2)) ∧
        Nonempty
          (((poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk 0).toSimpleGraph
            ≃g (⊤ : SimpleGraph (Fin k → ZMod 2))) := by
  let G := poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))
  let S : Set (∀ i : Fin k, ZMod (2 ^ n i)) := {x | 2 • x = 0}
  have hclosed : ∀ ⦃u v : ∀ i : Fin k, ZMod (2 ^ n i)⦄, u ∈ S → G.Adj u v → v ∈ S := by
    intro u v hu hadj
    obtain ⟨_, _, h2uv⟩ := (poeAddGraph_pi_zmod_two_pow_adj_two_torsion_iff n).mp hadj
    have h2u : 2 • u = 0 := hu
    have hv : 2 • v = 2 • (u + v) - 2 • u := by rw [nsmul_add, add_sub_cancel_left]
    change 2 • v = 0; rw [hv, h2uv, h2u, sub_zero]
  have hconn : (G.induce S).Connected :=
    { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
        by_cases huv : u = v
        · subst huv; exact SimpleGraph.Reachable.refl _
        · refine SimpleGraph.Adj.reachable ?_
          change G.Adj u v
          rw [poeAddGraph_pi_zmod_two_pow_adj_two_torsion_iff]
          exact ⟨huv,
            fun h0 ↦ huv ((eq_neg_iff_add_eq_zero.mpr h0).trans (two_torsion_eq_neg hv)),
            by rw [nsmul_add, hu, hv, add_zero]⟩
      nonempty := ⟨⟨0, by simp [S]⟩⟩ }
  have hc_ne : ∀ i : Fin k, ((2 ^ (n i - 1) : ℕ) : ZMod (2 ^ n i)) ≠ 0 := fun i h0 ↦ by
    have hord := (addOrderOf_eq_two_zmod_two_pow_iff (hn i) _).mpr rfl
    rw [h0, addOrderOf_zero] at hord; omega
  let eS : S ≃ (Fin k → ZMod 2) :=
    { toFun := fun u i ↦ if u.1 i = 0 then 0 else 1
      invFun := fun ε ↦
        ⟨fun i ↦ if ε i = 0 then 0 else ((2 ^ (n i - 1) : ℕ) : ZMod (2 ^ n i)), by
          ext i
          by_cases hε : ε i = 0
          · simp [hε]
          · simp only [Pi.smul_apply, hε, ↓reduceIte]
            exact addOrderOf_dvd_iff_nsmul_eq_zero.mp
              (by rw [(addOrderOf_eq_two_zmod_two_pow_iff (hn i) _).mpr rfl])⟩
      left_inv := fun ⟨u, hu⟩ ↦ Subtype.ext (funext fun i ↦ by
        rcases (two_nsmul_eq_zero_zmod_two_pow_iff (hn i) (u i)).mp (congrFun hu i) with h0 | h1
        · simp [h0]
        · simp only [h1, hc_ne i, ite_false, show (1 : ZMod 2) ≠ 0 by decide])
      right_inv := fun ε ↦ funext fun i ↦ by
        by_cases hε : ε i = 0
        · simp [hε]
        · have h1 : ε i = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) (ε i) hε
          simp only [h1, show (1 : ZMod 2) ≠ 0 by decide, ite_false, hc_ne i] }
  have hisoTop :
      (G.connectedComponentMk 0).toSimpleGraph ≃g (⊤ : SimpleGraph (Fin k → ZMod 2)) := by
    refine (connectedComponentToSimpleGraphIsoOfClosed hconn hclosed (by simp [S])).trans ⟨eS, ?_⟩
    intro ⟨u, hu⟩ ⟨v, hv⟩
    change (⊤ : SimpleGraph (Fin k → ZMod 2)).Adj (eS ⟨u, hu⟩) (eS ⟨v, hv⟩) ↔ G.Adj u v
    rw [SimpleGraph.top_adj, poeAddGraph_pi_zmod_two_pow_adj_two_torsion_iff]
    refine ⟨fun hne ↦ ?_, fun h ↦ eS.injective.ne (fun heq ↦ h.1 (congrArg Subtype.val heq))⟩
    have huv : u ≠ v := fun heq ↦ hne (congrArg eS (Subtype.ext heq))
    exact ⟨huv, fun h0 ↦ huv ((eq_neg_iff_add_eq_zero.mpr h0).trans (two_torsion_eq_neg hv)),
      by rw [nsmul_add, hu, hv, add_zero]⟩
  have hcard : Nat.card (G.connectedComponentMk 0) = 2 ^ k := by
    rw [Nat.card_congr hisoTop.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  have hisoPoe : (G.connectedComponentMk 0).toSimpleGraph ≃g poeAddGraph (Fin k → ZMod 2) := by
    rw [poeAddGraph_pi_zmod_two_eq_top k]; exact hisoTop
  exact ⟨connectedComponent_supp_eq_of_closed hconn hclosed (by simp [S]),
    hcard, ⟨hisoPoe⟩, ⟨hisoTop⟩⟩

/-- `poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))` (`∀ i, 1 ≤ n i`) is connected iff every
`n i = 1`. -/
theorem poeAddGraph_pi_zmod_two_pow_connected_iff {k : ℕ} (n : Fin k → ℕ)
    (hn : ∀ i, 1 ≤ n i) :
    (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).Connected ↔ ∀ i, n i = 1 := by
  let G := poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))
  constructor
  · intro hconn i₀
    by_contra hne
    have h2 : 2 ≤ n i₀ := by have := hn i₀; omega
    let x : ∀ i : Fin k, ZMod (2 ^ n i) := Pi.single i₀ 1
    have hx_mem : x ∈ (G.connectedComponentMk 0).supp :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
        (SimpleGraph.ConnectedComponent.sound (hconn 0 x).symm)
    rw [(poeAddGraph_pi_zmod_two_pow_component_zero n hn).1] at hx_mem
    have h2x : (2 • x) i₀ = 0 := congrFun hx_mem i₀
    have h2z : ((2 : ℕ) : ZMod (2 ^ n i₀)) = 0 := by simpa [x, nsmul_eq_mul] using h2x
    rw [ZMod.natCast_eq_zero_iff] at h2z
    have h4 : 4 ≤ 2 ^ n i₀ := le_trans (by decide) (Nat.pow_le_pow_right (by omega) h2)
    have hle : 2 ^ n i₀ ≤ 2 := Nat.le_of_dvd (by omega) h2z
    omega
  · intro hn1
    refine ⟨fun x y ↦ ?_⟩
    have hcomp := (poeAddGraph_pi_zmod_two_pow_component_zero n hn).1
    have htwo : ∀ z : ∀ i : Fin k, ZMod (2 ^ n i), 2 • z = 0 := fun z ↦ by
      ext i
      have hpow : (2 ^ n i) • z i = 0 := by
        rw [← addOrderOf_dvd_iff_nsmul_eq_zero]
        simpa [Nat.card_eq_fintype_card, ZMod.card] using addOrderOf_dvd_natCard (z i)
      have h2eq : 2 ^ n i = 2 := by rw [hn1 i, pow_one]
      have h2pow : (2 ^ n i) • z i = 2 • z i := congrArg (fun m : ℕ ↦ m • z i) h2eq
      exact h2pow.symm.trans hpow
    exact (G.connectedComponentMk 0).reachable_of_mem_supp (hcomp ▸ htwo x) (hcomp ▸ htwo y)

/-- `poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))` (`∀ i, 1 ≤ n i`) is disconnected iff
`∃ i, 2 ≤ n i`. -/
theorem poeAddGraph_pi_zmod_two_pow_not_connected_iff {k : ℕ} (n : Fin k → ℕ)
    (hn : ∀ i, 1 ≤ n i) :
    ¬ (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).Connected ↔ ∃ i, 2 ≤ n i := by
  rw [poeAddGraph_pi_zmod_two_pow_connected_iff n hn]
  refine ⟨fun h ↦ by
      by_contra hno; push Not at hno; exact h fun i ↦ by have := hn i; have := hno i; omega,
    fun ⟨i, hi⟩ hall ↦ by have := hall i; omega⟩

/-- Number of elements of additive order `2 ^ t` (`1 ≤ t`) in
`∀ i : Fin k, ZMod (2 ^ n i)`:
`2 ^ (∑ i, min (n i) t) - 2 ^ (∑ i, min (n i) (t - 1))`. -/
theorem card_addOrderOf_eq_two_pow_pi_zmod {k : ℕ} (n : Fin k → ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (Finset.univ.filter fun x : (∀ i : Fin k, ZMod (2 ^ n i)) ↦ addOrderOf x = 2 ^ t).card =
      2 ^ (∑ i : Fin k, min (n i) t) - 2 ^ (∑ i : Fin k, min (n i) (t - 1)) := by
  let A := Finset.univ.filter fun x : (∀ i : Fin k, ZMod (2 ^ n i)) ↦ (2 ^ t) • x = 0
  let B := Finset.univ.filter fun x : (∀ i : Fin k, ZMod (2 ^ n i)) ↦ (2 ^ (t - 1)) • x = 0
  have hsub : B ⊆ A := fun x hx ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [show t = (t - 1) + 1 by omega, pow_add, pow_one, mul_nsmul, hx, nsmul_zero]
  have hsdiff :
      (Finset.univ.filter fun x : (∀ i : Fin k, ZMod (2 ^ n i)) ↦ addOrderOf x = 2 ^ t) =
        A \ B := by
    ext x
    simp only [A, B, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact addOrderOf_eq_two_pow_iff ht x
  rw [hsdiff, Finset.card_sdiff_of_subset hsub,
    card_filter_two_pow_nsmul_eq_zero_pi_zmod n t,
    card_filter_two_pow_nsmul_eq_zero_pi_zmod n (t - 1)]

/-- Number of elements of additive order `4` in `∀ i : Fin k, ZMod (2 ^ n i)` (`∀ i, 1 ≤ n i`):
`2 ^ (∑ i, min (n i) 2) - 2 ^ k`. -/
theorem card_addOrderOf_eq_four_pi_zmod {k : ℕ} (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i) :
    (Finset.univ.filter fun x : (∀ i : Fin k, ZMod (2 ^ n i)) ↦ addOrderOf x = 4).card =
      2 ^ (∑ i : Fin k, min (n i) 2) - 2 ^ k := by
  have hsum : (∑ i : Fin k, min (n i) 1) = k := by
    have hmin : ∀ i : Fin k, min (n i) 1 = 1 := fun i ↦ min_eq_right (hn i); simp [hmin]
  simpa [hsum] using card_addOrderOf_eq_two_pow_pi_zmod n (t := 2) (by omega)

private lemma addOrderOf_eq_two_pow_add_two_torsion {A : Type*} [AddCommGroup A]
    {t : ℕ} (ht : 2 ≤ t) {x u : A} (hx : addOrderOf x = 2 ^ t) (hu : 2 • u = 0) :
    addOrderOf (x + u) = 2 ^ t := by
  rw [addOrderOf_eq_two_pow_iff (by omega)]
  have hx0 : (2 ^ t) • x = 0 := hx ▸ addOrderOf_nsmul_eq_zero x
  refine ⟨by rw [nsmul_add, hx0, two_pow_nsmul_eq_zero_of_two hu (by omega), add_zero], ?_⟩
  intro h0
  rw [nsmul_add, two_pow_nsmul_eq_zero_of_two hu (by omega), add_zero] at h0
  have hle : 2 ^ t ≤ 2 ^ (t - 1) :=
    Nat.le_of_dvd (pow_pos two_pos _) (hx ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0)
  have hlt : 2 ^ (t - 1) < 2 ^ t :=
    Nat.pow_lt_pow_right (by omega) (Nat.sub_lt (by omega) Nat.zero_lt_one)
  omega

private lemma order_four_coset_closed {k : ℕ} (n : Fin k → ℕ)
    {x : ∀ i : Fin k, ZMod (2 ^ n i)} (hx : addOrderOf x = 4) :
    ∀ ⦃y z⦄, (∃ u, 2 • u = 0 ∧ y = x + u) →
      (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).Adj y z →
      ∃ u, 2 • u = 0 ∧ z = x + u := by
  rintro y z ⟨u, hu, rfl⟩ hadj
  obtain ⟨_, _, h2⟩ := (poeAddGraph_pi_zmod_two_pow_adj_two_torsion_iff n).mp hadj
  have h4x : (4 : ℕ) • x = 0 := hx ▸ addOrderOf_nsmul_eq_zero x
  have h2x_neg : -((2 : ℕ) • x) = (2 : ℕ) • x :=
    neg_eq_iff_add_eq_zero.mpr
      (by rw [← add_nsmul, show (2 + 2 : ℕ) = 4 by norm_num]; exact h4x)
  have hsum : (2 : ℕ) • x + (2 : ℕ) • z = 0 := by
    rw [nsmul_add, nsmul_add, hu, add_zero] at h2; exact h2
  have h2z : 2 • (z - x) = 0 := by
    rw [smul_sub, sub_eq_zero]
    exact (eq_neg_of_add_eq_zero_right hsum).trans h2x_neg
  exact ⟨z - x, h2z, (add_sub_cancel x z).symm⟩

private lemma order_four_coset_degree {k : ℕ} (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i)
    {x : ∀ i : Fin k, ZMod (2 ^ n i)} (hx : addOrderOf x = 4)
    {y : ∀ i : Fin k, ZMod (2 ^ n i)} (hy : ∃ u, 2 • u = 0 ∧ y = x + u) :
    (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).degree y = 2 ^ k - 2 := by
  rcases hy with ⟨u, hu, rfl⟩
  let Ω₂ := Finset.univ.filter fun w : (∀ i : Fin k, ZMod (2 ^ n i)) ↦ 2 • w = 0
  have hΩ₂_card : Ω₂.card = 2 ^ k := (poeAddGraph_pi_zmod_two_pow_card_two_torsion n hn).1
  have h4x : 4 • x = 0 := hx ▸ addOrderOf_nsmul_eq_zero x
  have h2x_0 : 2 • (2 • x) = 0 := by rw [← mul_nsmul, show 2 * 2 = 4 by norm_num]; exact h4x
  have h2x_ne : 2 • x ≠ 0 := fun h0 ↦ by
    have := hx ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0; omega
  have hu_mem : u ∈ Ω₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  have h2xu_0 : 2 • (2 • x + u) = 0 := by rw [nsmul_add, h2x_0, hu, add_zero]
  have h2xu_mem : 2 • x + u ∈ Ω₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2xu_0⟩
  have hne_u : 2 • x + u ≠ u := fun h ↦ h2x_ne (by simpa using h)
  have hnbr :
      (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).neighborFinset (x + u) =
        ((Ω₂.erase u).erase (2 • x + u)).image (fun v ↦ x + v) := by
    ext z
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
    constructor
    · intro hadj
      obtain ⟨v, hv, rfl⟩ := order_four_coset_closed n hx ⟨u, hu, rfl⟩ hadj
      obtain ⟨hne, hsum0, _⟩ := (poeAddGraph_pi_zmod_two_pow_adj_two_torsion_iff n).mp hadj
      refine ⟨v, Finset.mem_erase.mpr ⟨fun heq ↦ hsum0 ?_, Finset.mem_erase.mpr
        ⟨fun heq ↦ hne (by rw [heq]), Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩⟩, rfl⟩
      rw [heq]
      have h2x_sum : 2 • x + 2 • x = 0 := by rw [← add_nsmul]; exact h4x
      have h2u : u + u = 0 := by rw [← two_nsmul, hu]
      calc (x + u) + (x + (2 • x + u)) = (2 • x + 2 • x) + (u + u) := by rw [two_nsmul]; abel
        _ = 0 := by rw [h2x_sum, h2u, add_zero]
    · rintro ⟨v, hv, rfl⟩
      rcases Finset.mem_erase.mp hv with ⟨hv2, hv'⟩
      rcases Finset.mem_erase.mp hv' with ⟨hvu, hvΩ⟩
      have hv2_0 : 2 • v = 0 := (Finset.mem_filter.mp hvΩ).2
      rw [poeAddGraph_pi_zmod_two_pow_adj_two_torsion_iff]
      refine ⟨fun heq ↦ hvu (add_left_cancel heq).symm, fun h0 ↦ hv2 ?_, ?_⟩
      · have hsum : (2 • x + u) + v = 0 := by
          rw [two_nsmul]
          calc x + x + u + v = (x + u) + (x + v) := by abel
            _ = 0 := h0
        exact (eq_neg_of_add_eq_zero_right hsum).trans (two_torsion_eq_neg h2xu_0)
      · simp_rw [nsmul_add]; rw [hu, hv2_0, add_zero, ← add_nsmul]; exact h4x
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr,
    Finset.card_image_of_injective _ (add_right_injective x),
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_u, h2xu_mem⟩),
    Finset.card_erase_of_mem hu_mem, hΩ₂_card]
  omega

private lemma exists_mem_two_torsion_ne_two {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hn : ∀ i, 1 ≤ n i) (a b : ∀ i : Fin k, ZMod (2 ^ n i)) :
    ∃ u : ∀ i : Fin k, ZMod (2 ^ n i), 2 • u = 0 ∧ u ≠ a ∧ u ≠ b := by
  let Ω₂ := Finset.univ.filter fun w : (∀ i : Fin k, ZMod (2 ^ n i)) ↦ 2 • w = 0
  have hΩ₂_card : Ω₂.card = 2 ^ k := (poeAddGraph_pi_zmod_two_pow_card_two_torsion n hn).1
  have h4k : 4 ≤ Ω₂.card := hΩ₂_card ▸ le_trans (by decide) (Nat.pow_le_pow_right (by omega) hk)
  have hne : (Ω₂ \ {a, b}).Nonempty := by
    rw [← Finset.card_pos]
    have hle : ({a, b} : Finset _).card ≤ 2 := Finset.card_le_two
    have hge : Ω₂.card ≤ (Ω₂ \ {a, b}).card + ({a, b} : Finset _).card :=
      Finset.card_le_card_sdiff_add_card
    omega
  obtain ⟨u, hu⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  exact ⟨u, (Finset.mem_filter.mp hu.1).2, hu.2.1, hu.2.2⟩

/-- For `2 ≤ k`, `∀ i, 1 ≤ n i`, and an element `x` of order `4` in
`∀ i : Fin k, ZMod (2 ^ n i)`, the connected component of `x` is the coset `x + Ω₂` of exact
cardinality `2 ^ k`, and every vertex in the component has degree `2 ^ k - 2`. -/
theorem poeAddGraph_pi_zmod_two_pow_component_order_four {k : ℕ} (hk : 2 ≤ k)
    (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i) {x : ∀ i : Fin k, ZMod (2 ^ n i)}
    (hx : addOrderOf x = 4) :
    ((poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk x).supp =
        {y | ∃ u, 2 • u = 0 ∧ y = x + u} ∧
      Nat.card ((poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk x) = 2 ^ k ∧
      ∀ y ∈ ((poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk x).supp,
        (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).degree y = 2 ^ k - 2 := by
  let G := poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))
  let S : Set (∀ i : Fin k, ZMod (2 ^ n i)) := {y | ∃ u, 2 • u = 0 ∧ y = x + u}
  let Ω₂ := Finset.univ.filter fun w : (∀ i : Fin k, ZMod (2 ^ n i)) ↦ 2 • w = 0
  have hΩ₂_card : Ω₂.card = 2 ^ k := (poeAddGraph_pi_zmod_two_pow_card_two_torsion n hn).1
  have h4x : 4 • x = 0 := hx ▸ addOrderOf_nsmul_eq_zero x
  have hadj_coset : ∀ {v₁ v₂ : ∀ i : Fin k, ZMod (2 ^ n i)},
      2 • v₁ = 0 → 2 • v₂ = 0 → v₁ ≠ v₂ → v₂ ≠ 2 • x + v₁ → G.Adj (x + v₁) (x + v₂) := by
    intro v₁ v₂ hv₁ hv₂ hne hopp
    rw [poeAddGraph_pi_zmod_two_pow_adj_two_torsion_iff]
    refine ⟨fun h ↦ hne (add_left_cancel h), fun h0 ↦ hopp ?_, ?_⟩
    · have hsum : (2 • x + v₁) + v₂ = 0 := by
        rw [two_nsmul]; calc x + x + v₁ + v₂ = (x + v₁) + (x + v₂) := by abel
          _ = 0 := h0
      have h2xu : 2 • (2 • x + v₁) = 0 := by
        rw [nsmul_add, ← mul_nsmul, show 2 * 2 = 4 by norm_num, h4x, hv₁, add_zero]
      exact (eq_neg_of_add_eq_zero_right hsum).trans (two_torsion_eq_neg h2xu)
    · simp_rw [nsmul_add]; rw [hv₁, hv₂, add_zero, ← add_nsmul]; exact h4x
  have hreach_base : ∀ (u : ∀ i : Fin k, ZMod (2 ^ n i)) (hu : 2 • u = 0),
      (G.induce S).Reachable ⟨x, 0, nsmul_zero 2, (add_zero x).symm⟩ ⟨x + u, u, hu, rfl⟩ := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; simp
    · by_cases hopp : u = 2 • x
      · obtain ⟨v, hv0, hv1, hv2⟩ := exists_mem_two_torsion_ne_two hk n hn 0 (2 • x)
        have h1 : (G.induce S).Adj ⟨x, 0, nsmul_zero 2, (add_zero x).symm⟩
            ⟨x + v, v, hv0, rfl⟩ := by
          have h := hadj_coset (nsmul_zero 2) hv0 hv1.symm (by simpa using hv2)
          change G.Adj x (x + v); rwa [add_zero] at h
        have h2 : (G.induce S).Adj ⟨x + v, v, hv0, rfl⟩ ⟨x + u, u, hu, rfl⟩ := by
          refine hadj_coset hv0 hu (fun h ↦ hv2 (hopp ▸ h)) fun h ↦ hv1 ?_
          have hv_eq : 4 • x + v = 0 := by
            calc 4 • x + v = (2 • x + v) + 2 • x := by
                  rw [show (4 : ℕ) = 2 + 2 by norm_num, add_nsmul]; abel
              _ = u + u := by rw [← h, ← hopp]
              _ = 2 • u := (two_nsmul u).symm
              _ = 0 := hu
          rwa [h4x, zero_add] at hv_eq
        exact (SimpleGraph.Adj.reachable h1).trans (SimpleGraph.Adj.reachable h2)
      · exact SimpleGraph.Adj.reachable (by
          have h := hadj_coset (nsmul_zero 2) hu (fun h ↦ hu0 h.symm) (by simpa using hopp)
          change G.Adj x (x + u); rwa [add_zero] at h)
  have hconn : (G.induce S).Connected :=
    { preconnected := fun ⟨_, _, hu₁, rfl⟩ ⟨_, _, hu₂, rfl⟩ ↦
        (hreach_base _ hu₁).symm.trans (hreach_base _ hu₂)
      nonempty := ⟨⟨x, 0, nsmul_zero 2, (add_zero x).symm⟩⟩ }
  have hsupp : (G.connectedComponentMk x).supp = S :=
    connectedComponent_supp_eq_of_closed hconn (order_four_coset_closed n hx)
      ⟨0, nsmul_zero 2, (add_zero x).symm⟩
  let eΩ : Ω₂ ≃ S :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨x + u, u, (Finset.mem_filter.mp hu).2, rfl⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨y - x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rcases hy with ⟨u, hu, rfl⟩; simpa [add_sub_cancel_left] using hu⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (add_sub_cancel_left x _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (add_sub_cancel x _) }
  have hcast : ↥(G.connectedComponentMk x) ≃ S :=
    (connectedComponentToSimpleGraphIsoOfClosed hconn (order_four_coset_closed n hx)
      ⟨0, nsmul_zero 2, (add_zero x).symm⟩).toEquiv
  have hcard : Nat.card (G.connectedComponentMk x) = 2 ^ k := by
    rw [Nat.card_congr (hcast.trans eΩ.symm), Nat.card_eq_fintype_card, Fintype.card_coe,
      hΩ₂_card]
  exact ⟨hsupp, hcard, fun y hy ↦ order_four_coset_degree n hn hx (by rw [hsupp] at hy; exact hy)⟩

private lemma degree_toSimpleGraph_eq_of_closed {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (C : G.ConnectedComponent) [C.toSimpleGraph.LocallyFinite] (v : C) :
    C.toSimpleGraph.degree v = G.degree v.1 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr
    { toFun := fun w ↦ ⟨w.1.1, w.2⟩
      invFun := fun z ↦ ⟨⟨z.1, C.mem_supp_of_adj_mem_supp v.2 z.2⟩, z.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- For `2 ≤ k`, `∀ i, 1 ≤ n i`, and `x` of order `4` in `∀ i : Fin k, ZMod (2 ^ n i)`, the
connected component `connectedComponentMk x` is `(2 ^ k - 2)`-regular. -/
theorem poeAddGraph_pi_zmod_two_pow_isRegularOfDegree_order_four {k : ℕ} (hk : 2 ≤ k)
    (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i) {x : ∀ i : Fin k, ZMod (2 ^ n i)}
    (hx : addOrderOf x = 4)
    [(((poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk
      x).toSimpleGraph).LocallyFinite] :
    (((poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk
      x).toSimpleGraph).IsRegularOfDegree (2 ^ k - 2) := fun v ↦ by
  rw [degree_toSimpleGraph_eq_of_closed _ v]
  exact (poeAddGraph_pi_zmod_two_pow_component_order_four hk n hn hx).2.2 v.1 v.2

/-- For `2 ≤ k` and `∀ i, 1 ≤ n i`, `2 ^ k` divides `2 ^ (∑ i, min (n i) 2) - 2 ^ k`, and the
number of connected components containing elements of order `4` is
`(2 ^ (∑ i, min (n i) 2) - 2 ^ k) / 2 ^ k`. -/
theorem poeAddGraph_pi_zmod_two_pow_card_components_order_four {k : ℕ} (hk : 2 ≤ k)
    (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i) :
    2 ^ k ∣ (2 ^ (∑ i : Fin k, min (n i) 2) - 2 ^ k) ∧
      Nat.card {c : (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).ConnectedComponent //
          ∃ u, addOrderOf u = 4 ∧
            (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk u = c} =
        (2 ^ (∑ i : Fin k, min (n i) 2) - 2 ^ k) / 2 ^ k := by
  classical
  have hc := ncard_components_of_filter_uniform_card
    (G := poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i)))
    (fun u ↦ addOrderOf u = 4) (2 ^ k) (pow_pos two_pos k)
    (fun u hu4 v hadj ↦ by
      have hv_supp := SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp _
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl) hadj
      rw [(poeAddGraph_pi_zmod_two_pow_component_order_four hk n hn hu4).1] at hv_supp
      rcases hv_supp with ⟨w, hw, rfl⟩
      have hu4' : addOrderOf u = 2 ^ 2 := by norm_num; exact hu4
      simpa using addOrderOf_eq_two_pow_add_two_torsion (t := 2) (by omega) hu4' hw)
    (fun u hu ↦ (poeAddGraph_pi_zmod_two_pow_component_order_four hk n hn hu).2.1)
  rwa [card_addOrderOf_eq_four_pi_zmod n hn] at hc

private lemma bicoset_disjoint {A : Type*} [AddCommGroup A] {t : ℕ} (ht : 3 ≤ t)
    {x : A} (hx : addOrderOf x = 2 ^ t) :
    Disjoint {y : A | ∃ u, 2 • u = 0 ∧ y = x + u}
      {y : A | ∃ u, 2 • u = 0 ∧ y = -x + u} := by
  rw [Set.disjoint_left]
  rintro y ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, hy⟩
  have h2x : 2 • x = u₂ - u₁ := by
    rw [two_nsmul]; exact eq_sub_of_add_eq (by rw [add_assoc, hy]; abel)
  have h4x : 4 • x = 0 := by
    rw [show 4 = 2 * 2 by norm_num, mul_nsmul, h2x, nsmul_sub, hu₁, hu₂, sub_self]
  have hle : 2 ^ t ≤ 2 ^ 2 :=
    Nat.le_of_dvd (by norm_num) (hx ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr h4x)
  have hlt : 2 ^ 2 < 2 ^ t := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

private lemma bicoset_closed {k : ℕ} (n : Fin k → ℕ) (x : ∀ i : Fin k, ZMod (2 ^ n i)) :
    ∀ ⦃y z⦄, (∃ u, 2 • u = 0 ∧ (y = x + u ∨ y = -x + u)) →
      (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).Adj y z →
      ∃ u, 2 • u = 0 ∧ (z = x + u ∨ z = -x + u) := by
  rintro y z ⟨u, hu, hy⟩ hadj
  obtain ⟨_, _, h2w⟩ := (poeAddGraph_pi_zmod_two_pow_adj_two_torsion_iff n).mp hadj
  rcases hy with rfl | rfl
  · exact ⟨(x + u + z) - u, by rw [nsmul_sub, h2w, hu, sub_self], Or.inr (by abel)⟩
  · exact ⟨(-x + u + z) - u, by rw [nsmul_sub, h2w, hu, sub_self], Or.inl (by abel)⟩

private lemma bicoset_adj_opp {k : ℕ} (n : Fin k → ℕ) {t : ℕ} (ht : 3 ≤ t)
    {a u₁ u₂ : ∀ i : Fin k, ZMod (2 ^ n i)} (ha : addOrderOf a = 2 ^ t)
    (hu₁ : 2 • u₁ = 0) (hu₂ : 2 • u₂ = 0) (hne : u₁ ≠ u₂) :
    (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).Adj (a + u₁) (-a + u₂) := by
  rw [poeAddGraph_pi_zmod_two_pow_adj_two_torsion_iff]
  have hne_pt : a + u₁ ≠ -a + u₂ := fun h ↦
    (Set.disjoint_left.mp (bicoset_disjoint ht ha) ⟨u₁, hu₁, rfl⟩) ⟨u₂, hu₂, h⟩
  have hsum_eq : (a + u₁) + (-a + u₂) = u₁ + u₂ := by abel
  refine ⟨hne_pt, fun h0 ↦ hne ?_, by rw [hsum_eq, nsmul_add, hu₁, hu₂, add_zero]⟩
  rw [hsum_eq] at h0
  exact (eq_neg_iff_add_eq_zero.mpr h0).trans (two_torsion_eq_neg hu₂)

private lemma bicoset_not_adj_same {k : ℕ} (n : Fin k → ℕ) {t : ℕ} (ht : 3 ≤ t)
    {a u₁ u₂ : ∀ i : Fin k, ZMod (2 ^ n i)} (ha : addOrderOf a = 2 ^ t)
    (hu₁ : 2 • u₁ = 0) (hu₂ : 2 • u₂ = 0) :
    ¬ (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).Adj (a + u₁) (a + u₂) := by
  intro hadj
  obtain ⟨_, _, h2⟩ := (poeAddGraph_pi_zmod_two_pow_adj_two_torsion_iff n).mp hadj
  have h4a : 4 • a = 0 := by
    have hsum : 2 • ((a + u₁) + (a + u₂)) = 4 • a := by
      simp_rw [nsmul_add]; rw [hu₁, hu₂, add_zero, ← add_nsmul]
    rwa [hsum] at h2
  have hle : 2 ^ t ≤ 2 ^ 2 :=
    Nat.le_of_dvd (by norm_num) (ha ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr h4a)
  have hlt : 2 ^ 2 < 2 ^ t := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

private lemma bicoset_degree_plus {k : ℕ} (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i)
    {t : ℕ} (ht : 3 ≤ t) {a u : ∀ i : Fin k, ZMod (2 ^ n i)} (ha : addOrderOf a = 2 ^ t)
    (hu : 2 • u = 0) :
    (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).degree (a + u) = 2 ^ k - 1 := by
  let Ω₂ := Finset.univ.filter fun w : (∀ i : Fin k, ZMod (2 ^ n i)) ↦ 2 • w = 0
  have hΩ₂_card : Ω₂.card = 2 ^ k := (poeAddGraph_pi_zmod_two_pow_card_two_torsion n hn).1
  have hu_mem : u ∈ Ω₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  have hnbr :
      (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).neighborFinset (a + u) =
        (Ω₂.erase u).image (fun v ↦ -a + v) := by
    ext z
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
    constructor
    · intro hadj
      rcases bicoset_closed n a ⟨u, hu, Or.inl rfl⟩ hadj with ⟨v, hv, rfl | rfl⟩
      · exact absurd hadj (bicoset_not_adj_same n ht ha hu hv)
      · refine ⟨v, Finset.mem_erase.mpr ⟨fun hvu ↦ ?_, Finset.mem_filter.mpr
          ⟨Finset.mem_univ v, hv⟩⟩, rfl⟩
        subst hvu
        obtain ⟨_, hsum0, _⟩ := (poeAddGraph_pi_zmod_two_pow_adj_two_torsion_iff n).mp hadj
        exact hsum0 (by calc (a + v) + (-a + v) = 2 • v := by rw [two_nsmul]; abel
          _ = 0 := hv)
    · rintro ⟨v, hv, rfl⟩
      rw [Finset.mem_erase, Finset.mem_filter] at hv
      exact bicoset_adj_opp n ht ha hu hv.2.2 hv.1.symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr,
    Finset.card_image_of_injective _ (add_right_injective (-a)),
    Finset.card_erase_of_mem hu_mem, hΩ₂_card]

/-- For `2 ≤ k`, `∀ i, 1 ≤ n i`, `3 ≤ t`, and an element `x` of order `2 ^ t` in
`∀ i : Fin k, ZMod (2 ^ n i)`, the connected component of `x` is the disjoint union of two
cosets `(x + Ω₂) ∪ (-x + Ω₂)` of exact cardinality `2 ^ (k + 1)`, and every vertex in the
component has degree `2 ^ k - 1`. -/
theorem poeAddGraph_pi_zmod_two_pow_component_order_two_pow {k : ℕ} (hk : 2 ≤ k)
    (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i) {t : ℕ} (ht : 3 ≤ t)
    {x : ∀ i : Fin k, ZMod (2 ^ n i)} (hx : addOrderOf x = 2 ^ t) :
    ((poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk x).supp =
        {y | ∃ u, 2 • u = 0 ∧ (y = x + u ∨ y = -x + u)} ∧
      Disjoint {y | ∃ u, 2 • u = 0 ∧ y = x + u} {y | ∃ u, 2 • u = 0 ∧ y = -x + u} ∧
      Nat.card ((poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk x) =
        2 ^ (k + 1) ∧
      ∀ y ∈ ((poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk x).supp,
        (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).degree y = 2 ^ k - 1 := by
  let G := poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))
  let S : Set (∀ i : Fin k, ZMod (2 ^ n i)) := {y | ∃ u, 2 • u = 0 ∧ (y = x + u ∨ y = -x + u)}
  let Ω₂ := Finset.univ.filter fun w : (∀ i : Fin k, ZMod (2 ^ n i)) ↦ 2 • w = 0
  have hΩ₂_card : Ω₂.card = 2 ^ k := (poeAddGraph_pi_zmod_two_pow_card_two_torsion n hn).1
  have hnx : addOrderOf (-x) = 2 ^ t := by simpa using hx
  have hdisj := bicoset_disjoint ht hx
  have hreach_base : ∀ (y : ∀ i : Fin k, ZMod (2 ^ n i)) (hy : y ∈ S),
      (G.induce S).Reachable ⟨x, 0, nsmul_zero 2, Or.inl (add_zero x).symm⟩ ⟨y, hy⟩ := by
    rintro y ⟨u, hu, rfl | rfl⟩
    · by_cases hu0 : u = 0
      · subst hu0; simp
      · obtain ⟨v, hv, hv0, hvu⟩ := exists_mem_two_torsion_ne_two hk n hn 0 u
        have h1 : (G.induce S).Adj ⟨x, 0, nsmul_zero 2, Or.inl (add_zero x).symm⟩
            ⟨-x + v, v, hv, Or.inr rfl⟩ := by
          have h := bicoset_adj_opp n ht hx (nsmul_zero 2) hv hv0.symm
          change G.Adj x (-x + v); rwa [add_zero] at h
        have h2 : (G.induce S).Adj ⟨-x + v, v, hv, Or.inr rfl⟩ ⟨x + u, u, hu, Or.inl rfl⟩ := by
          have h := bicoset_adj_opp n ht hnx hv hu hvu
          change G.Adj (-x + v) (x + u); rwa [neg_neg] at h
        exact (SimpleGraph.Adj.reachable h1).trans (SimpleGraph.Adj.reachable h2)
    · by_cases hu0 : u = 0
      · subst hu0
        obtain ⟨v, hv, hv0, _⟩ := exists_mem_two_torsion_ne_two hk n hn 0 0
        obtain ⟨w, hw, hw0, hwv⟩ := exists_mem_two_torsion_ne_two hk n hn 0 v
        have h1 : (G.induce S).Adj ⟨x, 0, nsmul_zero 2, Or.inl (add_zero x).symm⟩
            ⟨-x + v, v, hv, Or.inr rfl⟩ := by
          have h := bicoset_adj_opp n ht hx (nsmul_zero 2) hv hv0.symm
          change G.Adj x (-x + v); rwa [add_zero] at h
        have h2 : (G.induce S).Adj ⟨-x + v, v, hv, Or.inr rfl⟩ ⟨x + w, w, hw, Or.inl rfl⟩ := by
          have h := bicoset_adj_opp n ht hnx hv hw hwv.symm
          change G.Adj (-x + v) (x + w); rwa [neg_neg] at h
        have h3 : (G.induce S).Adj ⟨x + w, w, hw, Or.inl rfl⟩
            ⟨-x + 0, 0, nsmul_zero 2, Or.inr rfl⟩ :=
          bicoset_adj_opp n ht hx hw (nsmul_zero 2) hw0
        exact (SimpleGraph.Adj.reachable h1).trans
          ((SimpleGraph.Adj.reachable h2).trans (SimpleGraph.Adj.reachable h3))
      · exact SimpleGraph.Adj.reachable (by
          have h := bicoset_adj_opp n ht hx (nsmul_zero 2) hu (fun h ↦ hu0 h.symm)
          change G.Adj x (-x + u); rwa [add_zero] at h)
  have hconn : (G.induce S).Connected :=
    { preconnected := fun ⟨_, hy₁⟩ ⟨_, hy₂⟩ ↦ (hreach_base _ hy₁).symm.trans (hreach_base _ hy₂)
      nonempty := ⟨⟨x, 0, nsmul_zero 2, Or.inl (add_zero x).symm⟩⟩ }
  have hsupp : (G.connectedComponentMk x).supp = S :=
    connectedComponent_supp_eq_of_closed hconn (bicoset_closed n x)
      ⟨0, nsmul_zero 2, Or.inl (add_zero x).symm⟩
  let eΩ : Ω₂ ⊕ Ω₂ ≃ S :=
    { toFun := fun
        | .inl ⟨u, hu⟩ => ⟨x + u, u, (Finset.mem_filter.mp hu).2, Or.inl rfl⟩
        | .inr ⟨u, hu⟩ => ⟨-x + u, u, (Finset.mem_filter.mp hu).2, Or.inr rfl⟩
      invFun := fun ⟨y, hy⟩ ↦ by
        classical
        exact if h : ∃ u, 2 • u = 0 ∧ y = x + u then
          .inl ⟨y - x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            obtain ⟨u, hu, rfl⟩ := h; simpa [add_sub_cancel_left] using hu⟩⟩
        else
          .inr ⟨y - (-x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rcases hy with ⟨u, hu, h1 | h2⟩
            · exact absurd ⟨u, hu, h1⟩ h
            · rw [h2]; simpa [add_sub_cancel_left] using hu⟩⟩
      left_inv := fun
        | .inl ⟨u, hu⟩ => by
          have h : ∃ u', 2 • u' = 0 ∧ x + u = x + u' := ⟨u, (Finset.mem_filter.mp hu).2, rfl⟩
          simp only [h, ↓reduceDIte, Sum.inl.injEq]; exact Subtype.ext (add_sub_cancel_left x u)
        | .inr ⟨u, hu⟩ => by
          have h : ¬ ∃ u', 2 • u' = 0 ∧ -x + u = x + u' := fun ⟨u', hu', heq⟩ ↦
            (Set.disjoint_left.mp hdisj ⟨u', hu', rfl⟩)
              ⟨u, (Finset.mem_filter.mp hu).2, heq.symm⟩
          simp only [h, ↓reduceDIte, Sum.inr.injEq]
          exact Subtype.ext (add_sub_cancel_left (-x) u)
      right_inv := fun ⟨y, _⟩ ↦ by
        by_cases h : ∃ u, 2 • u = 0 ∧ y = x + u <;>
          simp only [h, ↓reduceDIte] <;> exact Subtype.ext (add_sub_cancel _ y) }
  have hcast : ↥(G.connectedComponentMk x) ≃ S :=
    (connectedComponentToSimpleGraphIsoOfClosed hconn (bicoset_closed n x)
      ⟨0, nsmul_zero 2, Or.inl (add_zero x).symm⟩).toEquiv
  have hcard : Nat.card (G.connectedComponentMk x) = 2 ^ (k + 1) := by
    rw [Nat.card_congr (hcast.trans eΩ.symm), Nat.card_eq_fintype_card, Fintype.card_sum,
      Fintype.card_coe, hΩ₂_card, ← two_mul, mul_comm, pow_succ]
  refine ⟨hsupp, hdisj, hcard, fun y hy ↦ ?_⟩
  rw [hsupp] at hy
  rcases hy with ⟨u, hu, rfl | rfl⟩
  · exact bicoset_degree_plus n hn ht hx hu
  · exact bicoset_degree_plus n hn ht hnx hu

/-- For `2 ≤ k`, `∀ i, 1 ≤ n i`, `3 ≤ t`, and `x` of order `2 ^ t` in
`∀ i : Fin k, ZMod (2 ^ n i)`, the connected component `connectedComponentMk x` is
`(2 ^ k - 1)`-regular. -/
theorem poeAddGraph_pi_zmod_two_pow_isRegularOfDegree_order_two_pow {k : ℕ} (hk : 2 ≤ k)
    (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i) {t : ℕ} (ht : 3 ≤ t)
    {x : ∀ i : Fin k, ZMod (2 ^ n i)} (hx : addOrderOf x = 2 ^ t)
    [(((poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk
      x).toSimpleGraph).LocallyFinite] :
    (((poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk
      x).toSimpleGraph).IsRegularOfDegree (2 ^ k - 1) := fun v ↦ by
  rw [degree_toSimpleGraph_eq_of_closed _ v]
  exact (poeAddGraph_pi_zmod_two_pow_component_order_two_pow hk n hn ht hx).2.2.2 v.1 v.2

/-- For `2 ≤ k`, `∀ i, 1 ≤ n i`, and `3 ≤ t`, `2 ^ (k + 1)` divides
`2 ^ (∑ i, min (n i) t) - 2 ^ (∑ i, min (n i) (t - 1))`, and the number of connected components
containing elements of order `2 ^ t` is
`(2 ^ (∑ i, min (n i) t) - 2 ^ (∑ i, min (n i) (t - 1))) / 2 ^ (k + 1)`. -/
theorem poeAddGraph_pi_zmod_two_pow_card_components_order_two_pow {k : ℕ} (hk : 2 ≤ k)
    (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i) {t : ℕ} (ht : 3 ≤ t) :
    2 ^ (k + 1) ∣ (2 ^ (∑ i : Fin k, min (n i) t) - 2 ^ (∑ i : Fin k, min (n i) (t - 1))) ∧
      Nat.card {c : (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).ConnectedComponent //
          ∃ u, addOrderOf u = 2 ^ t ∧
            (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk u = c} =
        (2 ^ (∑ i : Fin k, min (n i) t) - 2 ^ (∑ i : Fin k, min (n i) (t - 1))) /
          2 ^ (k + 1) := by
  classical
  have hc := ncard_components_of_filter_uniform_card
    (G := poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i)))
    (fun u ↦ addOrderOf u = 2 ^ t) (2 ^ (k + 1)) (pow_pos two_pos _)
    (fun u hu_ord v hadj ↦ by
      have hv_supp := SimpleGraph.ConnectedComponent.mem_supp_of_adj_mem_supp _
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl) hadj
      rw [(poeAddGraph_pi_zmod_two_pow_component_order_two_pow hk n hn ht hu_ord).1] at hv_supp
      rcases hv_supp with ⟨w, hw, rfl | rfl⟩
      · exact addOrderOf_eq_two_pow_add_two_torsion (by omega) hu_ord hw
      · exact addOrderOf_eq_two_pow_add_two_torsion (by omega) (by simpa using hu_ord) hw)
    (fun u hu ↦ (poeAddGraph_pi_zmod_two_pow_component_order_two_pow hk n hn ht hu).2.2.1)
  rwa [card_addOrderOf_eq_two_pow_pi_zmod n (by omega)] at hc

/-- Combined structural theorem for `poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))` (`2 ≤ k`,
`∀ i, 1 ≤ n i`, `∃ i, 2 ≤ n i`): the graph is disconnected and decomposes into the `K_{2^k}`
component of `0`, `(2 ^ (∑ i, min (n i) 2) - 2 ^ k) / 2 ^ k` `(2 ^ k - 2)`-regular components
of order-`4` elements (size `2 ^ k`), and for each `t ≥ 3`,
`(2 ^ (∑ i, min (n i) t) - 2 ^ (∑ i, min (n i) (t - 1))) / 2 ^ (k + 1)` `(2 ^ k - 1)`-regular
components of order-`2 ^ t` elements (size `2 ^ (k + 1)`). -/
theorem poeAddGraph_pi_zmod_two_pow_structure {k : ℕ} (hk : 2 ≤ k) (n : Fin k → ℕ)
    (hn : ∀ i, 1 ≤ n i) (hgt : ∃ i, 2 ≤ n i) :
    ¬ (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).Connected ∧
      (Nat.card ((poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk 0) = 2 ^ k ∧
        Nonempty
          (((poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk 0).toSimpleGraph
            ≃g poeAddGraph (Fin k → ZMod 2))) ∧
      (Nat.card {c : (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).ConnectedComponent //
          ∃ u, addOrderOf u = 4 ∧
            (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk u = c} =
          (2 ^ (∑ i : Fin k, min (n i) 2) - 2 ^ k) / 2 ^ k ∧
        ∀ x : ∀ i : Fin k, ZMod (2 ^ n i), addOrderOf x = 4 →
          Nat.card ((poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk x) = 2 ^ k ∧
          ∀ y ∈ ((poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk x).supp,
            (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).degree y = 2 ^ k - 2) ∧
      (∀ t : ℕ, 3 ≤ t →
        Nat.card {c : (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).ConnectedComponent //
            ∃ u, addOrderOf u = 2 ^ t ∧
              (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk u = c} =
            (2 ^ (∑ i : Fin k, min (n i) t) - 2 ^ (∑ i : Fin k, min (n i) (t - 1))) /
              2 ^ (k + 1) ∧
          ∀ x : ∀ i : Fin k, ZMod (2 ^ n i), addOrderOf x = 2 ^ t →
            Nat.card ((poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk x) =
                2 ^ (k + 1) ∧
              ∀ y ∈ ((poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk x).supp,
                (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).degree y = 2 ^ k - 1) := by
  have hzero := poeAddGraph_pi_zmod_two_pow_component_zero n hn
  refine ⟨(poeAddGraph_pi_zmod_two_pow_not_connected_iff n hn).mpr hgt, ⟨hzero.2.1, hzero.2.2.1⟩,
    ⟨(poeAddGraph_pi_zmod_two_pow_card_components_order_four hk n hn).2, fun x hx ↦
      ⟨(poeAddGraph_pi_zmod_two_pow_component_order_four hk n hn hx).2.1,
        (poeAddGraph_pi_zmod_two_pow_component_order_four hk n hn hx).2.2⟩⟩,
    fun t ht ↦ ⟨(poeAddGraph_pi_zmod_two_pow_card_components_order_two_pow hk n hn ht).2,
      fun x hx ↦ ⟨(poeAddGraph_pi_zmod_two_pow_component_order_two_pow hk n hn ht hx).2.2.1,
        (poeAddGraph_pi_zmod_two_pow_component_order_two_pow hk n hn ht hx).2.2.2⟩⟩⟩

/-- Component-partition exhaustiveness for `poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))` (`2 ≤ k`,
`∀ i, 1 ≤ n i`): every connected component `c` falls into exactly one of three pairwise disjoint
families:
1. the `2`-torsion component `connectedComponentMk 0`,
2. a component whose vertices all have additive order `4`, or
3. a component whose vertices all have additive order `2 ^ t` for a unique `t ≥ 3`. -/
theorem poeAddGraph_pi_zmod_two_pow_component_partition {k : ℕ} (hk : 2 ≤ k)
    (n : Fin k → ℕ) (hn : ∀ i, 1 ≤ n i)
    (c : (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).ConnectedComponent) :
    (c = (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk 0 ∨
        (∀ x ∈ c.supp, addOrderOf x = 4) ∨
        (∃! t : ℕ, 3 ≤ t ∧ ∀ x ∈ c.supp, addOrderOf x = 2 ^ t)) ∧
      ¬ (c = (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk 0 ∧
        ∀ x ∈ c.supp, addOrderOf x = 4) ∧
      ¬ (c = (poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))).connectedComponentMk 0 ∧
        ∃ t ≥ 3, ∀ x ∈ c.supp, addOrderOf x = 2 ^ t) ∧
      ¬ ((∀ x ∈ c.supp, addOrderOf x = 4) ∧
        ∃ t ≥ 3, ∀ x ∈ c.supp, addOrderOf x = 2 ^ t) := by
  let G := poeAddGraph (∀ i : Fin k, ZMod (2 ^ n i))
  obtain ⟨y, hy⟩ := c.exists_rep
  have hc : c = G.connectedComponentMk y := hy.symm
  subst hc
  have hy_mem : y ∈ (G.connectedComponentMk y).supp :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
  have h0_mem : (0 : ∀ i : Fin k, ZMod (2 ^ n i)) ∈ (G.connectedComponentMk 0).supp :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
  have hzero := (poeAddGraph_pi_zmod_two_pow_component_zero n hn).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨m, hm⟩ := (isAddPGroup_two_pi_zmod_two_pow n).exists_addOrderOf_eq_pow y
    rcases m with _ | _ | _ | m
    · left
      have hy0 : y = 0 := AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hm)
      subst hy0; rfl
    · left
      have h2y : 2 • y = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hm]; norm_num)
      exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (hzero ▸ h2y)
    · right; left
      have hy4 : addOrderOf y = 4 := by simpa using hm
      intro x hx
      rw [(poeAddGraph_pi_zmod_two_pow_component_order_four hk n hn hy4).1] at hx
      rcases hx with ⟨u, hu, rfl⟩
      simpa using addOrderOf_eq_two_pow_add_two_torsion (t := 2) (by omega) hm hu
    · right; right
      refine ⟨m + 3, ⟨by omega, fun x hx ↦ ?_⟩, fun t' ⟨_, ht'⟩ ↦ ?_⟩
      · rw [(poeAddGraph_pi_zmod_two_pow_component_order_two_pow hk n hn (by omega) hm).1] at hx
        rcases hx with ⟨u, hu, rfl | rfl⟩
        · exact addOrderOf_eq_two_pow_add_two_torsion (by omega) hm hu
        · exact addOrderOf_eq_two_pow_add_two_torsion (by omega) (by simpa using hm) hu
      · have hpow : 2 ^ t' = 2 ^ (m + 3) := (ht' y hy_mem).symm.trans hm
        exact Nat.pow_right_injective (by omega : 2 ≤ 2) hpow
  · rintro ⟨hc0, h4⟩
    have h1 : addOrderOf (0 : ∀ i : Fin k, ZMod (2 ^ n i)) = 4 := h4 0 (hc0 ▸ h0_mem)
    rw [addOrderOf_zero] at h1; omega
  · rintro ⟨hc0, t, ht, h2t⟩
    have h1 : addOrderOf (0 : ∀ i : Fin k, ZMod (2 ^ n i)) = 2 ^ t := h2t 0 (hc0 ▸ h0_mem)
    rw [addOrderOf_zero] at h1
    have h8 : 8 ≤ 2 ^ t := le_trans (by decide) (Nat.pow_le_pow_right (by omega) ht)
    omega
  · rintro ⟨h4, t, ht, h2t⟩
    have h4y : addOrderOf y = 4 := h4 y hy_mem
    have h2ty : addOrderOf y = 2 ^ t := h2t y hy_mem
    have h8 : 8 ≤ 2 ^ t := le_trans (by decide) (Nat.pow_le_pow_right (by omega) ht)
    omega

/-- Concrete verification for `ZMod 2 × ZMod 8`: the graph is disconnected with `3` components:
a `K_4` component of size `4` at `0`, one `2`-regular component of order-`4` elements of size `4`,
and one `3`-regular component of order-`8` elements of size `8`. -/
theorem fig4_zmod_two_prod_eight_checks :
    let n : Fin 2 → ℕ := ![1, 3]
    let G := poeAddGraph (∀ i : Fin 2, ZMod (2 ^ n i))
    let x₄ : ∀ i : Fin 2, ZMod (2 ^ n i) := fun i ↦ if i = 0 then 0 else 2
    let x₈ : ∀ i : Fin 2, ZMod (2 ^ n i) := fun i ↦ if i = 0 then 0 else 1
    ¬ G.Connected ∧
      Nat.card (G.connectedComponentMk 0) = 4 ∧
      Nonempty ((G.connectedComponentMk 0).toSimpleGraph ≃g (⊤ : SimpleGraph (Fin 2 → ZMod 2))) ∧
      Nat.card {c : G.ConnectedComponent // ∃ u, addOrderOf u = 4 ∧
        G.connectedComponentMk u = c} = 1 ∧
      addOrderOf x₄ = 4 ∧ Nat.card (G.connectedComponentMk x₄) = 4 ∧
      (∀ y ∈ (G.connectedComponentMk x₄).supp, G.degree y = 2) ∧
      Nat.card {c : G.ConnectedComponent // ∃ u, addOrderOf u = 8 ∧
        G.connectedComponentMk u = c} = 1 ∧
      addOrderOf x₈ = 8 ∧ Nat.card (G.connectedComponentMk x₈) = 8 ∧
      (∀ y ∈ (G.connectedComponentMk x₈).supp, G.degree y = 3) ∧
      Nat.card G.ConnectedComponent = 3 := by
  classical
  let n : Fin 2 → ℕ := ![1, 3]
  let G := poeAddGraph (∀ i : Fin 2, ZMod (2 ^ n i))
  let x₄ : ∀ i : Fin 2, ZMod (2 ^ n i) := fun i ↦ if i = 0 then 0 else 2
  let x₈ : ∀ i : Fin 2, ZMod (2 ^ n i) := fun i ↦ if i = 0 then 0 else 1
  have hn : ∀ i : Fin 2, 1 ≤ n i := fun i ↦ by fin_cases i <;> decide
  have hst := poeAddGraph_pi_zmod_two_pow_structure (by omega : 2 ≤ 2) n hn ⟨1, by decide⟩
  have hzero := poeAddGraph_pi_zmod_two_pow_component_zero n hn
  have hsum2 : (∑ i : Fin 2, min (n i) 2) = 3 := by rw [Fin.sum_univ_two]; decide
  have hsum3 : (∑ i : Fin 2, min (n i) 3) = 4 := by rw [Fin.sum_univ_two]; decide
  have hx₄ : addOrderOf x₄ = 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, addOrderOf_eq_two_pow_iff (by omega)]
    exact ⟨by ext i; fin_cases i <;> decide,
      fun h0 ↦ by have h1 := congrFun h0 1; revert h1; decide⟩
  have hx₈ : addOrderOf x₈ = 8 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, addOrderOf_eq_two_pow_iff (by omega)]
    exact ⟨by ext i; fin_cases i <;> decide,
      fun h0 ↦ by have h1 := congrFun h0 1; revert h1; decide⟩
  have hc₄ := hst.2.2.1.2 x₄ hx₄
  have hc₈ := (hst.2.2.2 3 (by omega)).2 x₈ hx₈
  have hcount₄ : Nat.card {c : G.ConnectedComponent // ∃ u, addOrderOf u = 4 ∧
      G.connectedComponentMk u = c} = 1 := by simpa [hsum2] using hst.2.2.1.1
  have hcount₈ : Nat.card {c : G.ConnectedComponent // ∃ u, addOrderOf u = 8 ∧
      G.connectedComponentMk u = c} = 1 := by
    simpa [hsum2, hsum3] using (hst.2.2.2 3 (by omega)).1
  have hcomp3 : Nat.card G.ConnectedComponent = 3 := by
    have hcomp_all : ∀ c : G.ConnectedComponent,
        c = G.connectedComponentMk 0 ∨ c = G.connectedComponentMk x₄ ∨
          c = G.connectedComponentMk x₈ := fun c ↦ by
      obtain ⟨y, rfl⟩ := c.exists_rep
      have h8y : (8 : ℕ) • y = 0 := by
        ext i; rw [Pi.smul_apply, Pi.zero_apply, ← addOrderOf_dvd_iff_nsmul_eq_zero]
        have hd := addOrderOf_dvd_natCard (y i)
        rw [Nat.card_eq_fintype_card, ZMod.card] at hd
        fin_cases i
        · exact hd.trans (by decide)
        · exact hd
      obtain ⟨m, hm, hord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (show addOrderOf y ∣ 2 ^ 3 by simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mpr h8y)
      rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
      · left; have hy0 : y = 0 := AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hord)
        subst hy0; rfl
      · left
        have h2y : 2 • y = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hord]; norm_num)
        exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp (hzero.1 ▸ h2y)
      · right; left
        have hsub : Subsingleton {c : G.ConnectedComponent // ∃ u, addOrderOf u = 4 ∧
            G.connectedComponentMk u = c} := Fintype.card_le_one_iff_subsingleton.mp
          (by rw [← Nat.card_eq_fintype_card]; exact hcount₄.le)
        exact congrArg Subtype.val (@Subsingleton.elim _ hsub
          ⟨G.connectedComponentMk y, y, by simpa using hord, rfl⟩
          ⟨G.connectedComponentMk x₄, x₄, hx₄, rfl⟩)
      · right; right
        have hsub : Subsingleton {c : G.ConnectedComponent // ∃ u, addOrderOf u = 8 ∧
            G.connectedComponentMk u = c} := Fintype.card_le_one_iff_subsingleton.mp
          (by rw [← Nat.card_eq_fintype_card]; exact hcount₈.le)
        exact congrArg Subtype.val (@Subsingleton.elim _ hsub
          ⟨G.connectedComponentMk y, y, by simpa using hord, rfl⟩
          ⟨G.connectedComponentMk x₈, x₈, hx₈, rfl⟩)
    have hne0 (z : ∀ i : Fin 2, ZMod (2 ^ n i)) (hz : 2 < addOrderOf z) :
        G.connectedComponentMk 0 ≠ G.connectedComponentMk z := fun heq ↦ by
      have hx_supp := (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr heq.symm
      rw [hzero.1] at hx_supp
      have hle : addOrderOf z ≤ 2 :=
        Nat.le_of_dvd (by decide) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx_supp)
      omega
    have h48 : G.connectedComponentMk x₄ ≠ G.connectedComponentMk x₈ := fun heq ↦ by
      have h4 : Nat.card (G.connectedComponentMk x₄) = 4 := by simpa using hc₄.1
      have h8 : Nat.card (G.connectedComponentMk x₈) = 8 := by simpa using hc₈.1
      rw [heq, h8] at h4; omega
    have huniv : (Finset.univ : Finset G.ConnectedComponent) =
        {G.connectedComponentMk 0, G.connectedComponentMk x₄, G.connectedComponentMk x₈} := by
      ext c; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hcomp_all c
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, huniv,
      Finset.card_insert_of_notMem (by simp [hne0 x₄ (by omega), hne0 x₈ (by omega)]),
      Finset.card_pair h48]
  refine ⟨hst.1, by simpa using hzero.2.1, hzero.2.2.2, hcount₄, hx₄, by simpa using hc₄.1,
    by simpa using hc₄.2, hcount₈, hx₈, by simpa using hc₈.1, by simpa using hc₈.2, hcomp3⟩

end ProdTwoPow

end Papers.arxiv_2603_19669
