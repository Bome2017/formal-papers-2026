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

public import Papers.arxiv_2603_19669.MixedEven

/-!
# Mixed Even Groups $\Gamma(\mathbb{Z}_{2^{n_1} p_2^{n_2}})$: $C^{(3)}$ and $C^{(4)}$

Formalization of the higher-component analysis in Section 7 ($k = 2$) of `arXiv:2603.19669v1`
(*Structural and Spectral Properties of Prime Order Element Graph of Finite Abelian Groups*) for
`poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))` (`p₂` an odd prime, `1 ≤ n₁`, `1 ≤ n₂`):

1. **Unified four-piece higher component carrier**: `4 * p₂`-vertex, `p₂`-regular connected
   components for all vertices outside $C^{(0)} \cup C^{(1)}$.
2. **Higher odd-prime and mixed components $C^{(3)}, C^{(4)}$**: neighbor order
characterizations, vertex counts,
   and `p₂`-regularity (covering both `k₁ = 2` and `3 ≤ k₁`).

## Source correspondence

- `POE_GROUP_WISE.tex`, Section 7, lines 1500–1577.
-/

public section

namespace Papers.arxiv_2603_19669

open SimpleGraph
open scoped Papers.arxiv_2603_19669

/-! ### 1. Unified Four-Piece Higher Component Carrier Outside $C^{(0)} \cup C^{(1)}$ -/

section UnifiedHigherComponent

private lemma prime_pow_coset_disjoint {p₂ n₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂)
    {y : ZMod (p₂ ^ n₂)} (hy : p₂ • y ≠ 0) :
    Disjoint {z : ZMod (p₂ ^ n₂) | ∃ w, p₂ • w = 0 ∧ z = y + w}
      {z : ZMod (p₂ ^ n₂) | ∃ w, p₂ • w = 0 ∧ z = -y + w} := by
  rw [Set.disjoint_left]
  rintro z ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hz⟩
  have h2y : 2 • y = w₂ - w₁ := by
    rw [two_nsmul]; exact eq_sub_of_add_eq (by rw [add_assoc, hz]; abel)
  have hp2y : p₂ • (2 • y) = 0 := by rw [h2y, smul_sub, hw₂, hw₁, sub_zero]
  exact hy ((odd_prime_nsmul_two_nsmul_eq_zero_iff hp₂ hp2 y).mp hp2y)

private lemma exists_prime_order_avoiding {p₂ n₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂)
    (hn₂ : 1 ≤ n₂) (d : ZMod (p₂ ^ n₂)) :
    ∃ w : ZMod (p₂ ^ n₂), addOrderOf w = p₂ ∧ w + d ≠ 0 := by
  have : NeZero (p₂ ^ n₂) := ⟨pow_ne_zero n₂ hp₂.ne_zero⟩
  let W := Finset.univ.filter fun w : ZMod (p₂ ^ n₂) ↦ addOrderOf w = p₂
  have hW_card : W.card = p₂ - 1 := by
    have hdvdp : p₂ ∣ p₂ ^ n₂ := by simpa using Nat.pow_dvd_pow p₂ hn₂
    dsimp [W]
    rw [card_filter_addOrderOf_zmod_eq_totient hdvdp, Nat.totient_prime hp₂]
  have he_pos : 0 < (W.erase (-d)).card := by
    have hle := Finset.pred_card_le_card_erase (s := W) (a := -d)
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp he_pos
  dsimp [W] at hw
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  exact ⟨w, hw.2, fun h0 ↦ hw.1 (eq_neg_of_add_eq_zero_left h0)⟩

private def higherMixSet (p₂ n₁ n₂ : ℕ) (u : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)) :
    Set (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)) :=
  let c₂ : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁))
  {z | (z.1 = u.1 ∧ ∃ w, p₂ • w = 0 ∧ z.2 = u.2 + w) ∨
       (z.1 = -u.1 ∧ ∃ w, p₂ • w = 0 ∧ z.2 = -u.2 + w) ∨
       (z.1 = c₂ - u.1 ∧ ∃ w, p₂ • w = 0 ∧ z.2 = -u.2 + w) ∨
       (z.1 = c₂ + u.1 ∧ ∃ w, p₂ • w = 0 ∧ z.2 = u.2 + w)}

private lemma mem_higherMixSet_self (p₂ n₁ n₂ : ℕ) (u : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)) :
    u ∈ higherMixSet p₂ n₁ n₂ u :=
  Or.inl ⟨rfl, 0, smul_zero p₂, (add_zero u.2).symm⟩

private lemma higherMixSet_closed {p₂ n₁ n₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂)
    (hn₁ : 1 ≤ n₁) (u : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)) :
    ∀ ⦃a b : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)⦄,
      a ∈ higherMixSet p₂ n₁ n₂ u →
      (poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))).Adj a b →
      b ∈ higherMixSet p₂ n₁ n₂ u := by
  let c₂ : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁))
  have hc₂_ord : addOrderOf c₂ = 2 := (addOrderOf_eq_two_zmod_two_pow_iff hn₁ c₂).mpr rfl
  have hc₂_neg : -c₂ = c₂ := neg_eq_iff_add_eq_zero.mpr
    (by rw [← two_nsmul]; exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hc₂_ord]))
  rintro a b ha hadj
  rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff hp₂ hp2 hn₁] at hadj
  rcases hadj with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hb1 : b.1 = c₂ - a.1 := eq_sub_of_add_eq' h1
    have hb2 : b.2 = -a.2 := eq_neg_of_add_eq_zero_right h2
    rcases ha with ⟨ha1, w, hw, ha2⟩ | ⟨ha1, w, hw, ha2⟩ | ⟨ha1, w, hw, ha2⟩ |
        ⟨ha1, w, hw, ha2⟩
    · refine Or.inr (Or.inr (Or.inl ⟨by rw [hb1, ha1], -w, by rw [smul_neg, hw, neg_zero], ?_⟩))
      rw [hb2, ha2]; ring
    · refine Or.inr (Or.inr (Or.inr ⟨by rw [hb1, ha1, sub_neg_eq_add], -w,
        by rw [smul_neg, hw, neg_zero], ?_⟩))
      rw [hb2, ha2]; ring
    · refine Or.inl ⟨by rw [hb1, ha1, sub_sub_cancel], -w,
        by rw [smul_neg, hw, neg_zero], ?_⟩
      rw [hb2, ha2]; ring
    · refine Or.inr (Or.inl ⟨by rw [hb1, ha1]; ring, -w,
        by rw [smul_neg, hw, neg_zero], ?_⟩)
      rw [hb2, ha2]; ring
  · have hb1 : b.1 = -a.1 := eq_neg_of_add_eq_zero_right h1
    have hpw : p₂ • (a.2 + b.2) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [h2])
    rcases ha with ⟨ha1, w, hw, ha2⟩ | ⟨ha1, w, hw, ha2⟩ | ⟨ha1, w, hw, ha2⟩ |
        ⟨ha1, w, hw, ha2⟩
    · refine Or.inr (Or.inl ⟨by rw [hb1, ha1], a.2 + b.2 - w, ?_, ?_⟩)
      · rw [smul_sub, hpw, hw, sub_zero]
      · rw [show b.2 = -a.2 + (a.2 + b.2) by ring, ha2]; ring
    · refine Or.inl ⟨by rw [hb1, ha1, neg_neg], a.2 + b.2 - w, ?_, ?_⟩
      · rw [smul_sub, hpw, hw, sub_zero]
      · rw [show b.2 = -a.2 + (a.2 + b.2) by ring, ha2]; ring
    · refine Or.inr (Or.inr (Or.inr ⟨by
        rw [hb1, ha1, show -(c₂ - u.1) = -c₂ + u.1 by ring, hc₂_neg], a.2 + b.2 - w, ?_, ?_⟩))
      · rw [smul_sub, hpw, hw, sub_zero]
      · rw [show b.2 = -a.2 + (a.2 + b.2) by ring, ha2]; ring
    · refine Or.inr (Or.inr (Or.inl ⟨by
        rw [hb1, ha1, show -(c₂ + u.1) = -c₂ - u.1 by ring, hc₂_neg], a.2 + b.2 - w, ?_, ?_⟩))
      · rw [smul_sub, hpw, hw, sub_zero]
      · rw [show b.2 = -a.2 + (a.2 + b.2) by ring, ha2]; ring

private lemma two_edge_step {p₂ n₁ n₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂) (hn₁ : 1 ≤ n₁)
    {u1 : ZMod (2 ^ n₁)} {u2 : ZMod (p₂ ^ n₂)}
    (hnot4 : ¬ (addOrderOf u1 = 4 ∧ p₂ • u2 = 0))
    (a : ZMod (2 ^ n₁)) (b : ZMod (p₂ ^ n₂))
    (ha : a = u1 ∨ a = -u1 ∨
      a = ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) - u1 ∨
      a = ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) + u1)
    (hb : ∃ w, p₂ • w = 0 ∧ (b = u2 + w ∨ b = -u2 + w)) :
    (poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))).Adj (a, b)
      (((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) - a, -b) := by
  let c₂ : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁))
  have hc₂_ord : addOrderOf c₂ = 2 := (addOrderOf_eq_two_zmod_two_pow_iff hn₁ c₂).mpr rfl
  have hc₂_ne : c₂ ≠ 0 := fun h0 ↦ by rw [h0, addOrderOf_zero] at hc₂_ord; omega
  have hc₂_neg : -c₂ = c₂ := neg_eq_iff_add_eq_zero.mpr
    (by rw [← two_nsmul]; exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hc₂_ord]))
  rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff_isAddPEdge hp₂ hp2]
  refine Or.inl ((poeAddGraph_two_pow_prod_prime_pow_isAddPEdge_two_iff hp₂ hp2 hn₁ _ _).mpr ?_)
  refine ⟨fun heq ↦ ?_, by ring, by simp⟩
  have h1 : a = c₂ - a := congrArg Prod.fst heq
  have h2 : b = -b := congrArg Prod.snd heq
  have hb0 : b = 0 := (odd_prime_two_nsmul_eq_zero_iff hp₂ hp2 b).mp
    (by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp h2)
  have hpu2 : p₂ • u2 = 0 := by
    obtain ⟨w, hw, hb'⟩ := hb
    rw [hb0] at hb'
    rcases hb' with huw | huw
    · have : u2 = -w := eq_neg_of_add_eq_zero_left huw.symm
      rw [this, smul_neg, hw, neg_zero]
    · exact (eq_of_neg_add_eq_zero huw.symm) ▸ hw
  have h2a : 2 • a = c₂ := by rw [two_nsmul]; exact eq_sub_iff_add_eq.mp h1
  have h2c : 2 • c₂ = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hc₂_ord])
  have h2u1 : 2 • u1 = c₂ := by
    rcases ha with rfl | rfl | rfl | rfl
    · exact h2a
    · rw [smul_neg] at h2a
      have : 2 • u1 = -c₂ := neg_eq_iff_eq_neg.mp h2a
      rwa [hc₂_neg] at this
    · rw [smul_sub, h2c, zero_sub] at h2a
      have : 2 • u1 = -c₂ := neg_eq_iff_eq_neg.mp h2a
      rwa [hc₂_neg] at this
    · rwa [smul_add, h2c, zero_add] at h2a
  have h4u1 : 4 • u1 = 0 := by
    rw [show 4 = 2 * 2 by norm_num, mul_nsmul, h2u1]
    exact h2c
  have hu1_ord : addOrderOf u1 = 4 := by
    obtain ⟨m, _, hm⟩ := exists_addOrderOf_two_pow u1
    have hd : 2 ^ m ∣ 2 ^ 2 := by
      rw [← hm, show (2 ^ 2 : ℕ) = 4 by norm_num]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr h4u1
    have hm_le : m ≤ 2 := (Nat.pow_dvd_pow_iff_le_right Nat.one_lt_two).mp hd
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl
    · have : u1 = 0 := AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hm)
      rw [this, smul_zero] at h2u1; exact absurd h2u1.symm hc₂_ne
    · have : 2 • u1 = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hm]; norm_num)
      rw [this] at h2u1; exact absurd h2u1.symm hc₂_ne
    · simpa using hm
  exact hnot4 ⟨hu1_ord, hpu2⟩

private lemma higherMixSet_connected {p₂ n₁ n₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) {u : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)}
    (hnot0 : ¬ (2 • u.1 = 0 ∧ p₂ • u.2 = 0)) (hnot4 : ¬ (addOrderOf u.1 = 4 ∧ p₂ • u.2 = 0)) :
    ((poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))).induce
      (higherMixSet p₂ n₁ n₂ u)).Connected := by
  let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
  let S := higherMixSet p₂ n₁ n₂ u
  let c₂ : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁))
  have hmem_self := mem_higherMixSet_self p₂ n₁ n₂ u
  have hp_edge : ∀ (a : ZMod (2 ^ n₁)) (b : ZMod (p₂ ^ n₂)), a = u.1 ∨ a = -u.1 →
      (∃ w, p₂ • w = 0 ∧ (b = u.2 + w ∨ b = -u.2 + w)) → ∀ w : ZMod (p₂ ^ n₂),
      addOrderOf w = p₂ → G.Adj (a, b) (-a, w - b) := by
    intro a b ha hb w hw
    rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff_isAddPEdge hp₂ hp2]
    refine Or.inr ((poeAddGraph_two_pow_prod_prime_pow_isAddPEdge_prime_iff hp₂ hp2 _ _).mpr ?_)
    refine ⟨fun heq ↦ ?_, by simp, by simpa [add_sub_cancel] using hw⟩
    have h1 : a = -a := congrArg Prod.fst heq
    have h2 : b = w - b := congrArg Prod.snd heq
    have h2a : 2 • a = 0 := by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp h1
    have h2u1 : 2 • u.1 = 0 := by
      rcases ha with rfl | rfl
      · exact h2a
      · rwa [smul_neg, neg_eq_zero] at h2a
    have h2b : 2 • b = w := by rw [two_nsmul]; exact eq_sub_iff_add_eq.mp h2
    have hpb : p₂ • b = 0 := (odd_prime_nsmul_two_nsmul_eq_zero_iff hp₂ hp2 b).mp
      (by rw [h2b]; exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hw]))
    have hpu2 : p₂ • u.2 = 0 := by
      obtain ⟨w', hw', hb'⟩ := hb
      rcases hb' with rfl | rfl
      · rw [smul_add, hw', add_zero] at hpb; exact hpb
      · rw [smul_add, hw', add_zero, smul_neg, neg_eq_zero] at hpb; exact hpb
    exact hnot0 ⟨h2u1, hpu2⟩
  have hreach_base : ∀ (d : ZMod (p₂ ^ n₂)) (hd : p₂ • d = 0),
      (G.induce S).Reachable ⟨u, hmem_self⟩
        ⟨(u.1, u.2 + d), Or.inl ⟨rfl, d, hd, rfl⟩⟩ := by
    intro d hd
    obtain ⟨w, hw, hwd⟩ := exists_prime_order_avoiding hp₂ hp2 hn₂ d
    have hwd_ord : addOrderOf (w + d) = p₂ := by
      rw [addOrderOf_eq_prime_iff_zmod hp₂]
      exact ⟨hwd, by rw [smul_add, addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hw]), hd, add_zero]⟩
    have hmid_mem : (-u.1, w - u.2) ∈ S :=
      Or.inr (Or.inl ⟨rfl, w, addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hw]), by ring⟩)
    have h1 : (G.induce S).Adj ⟨u, hmem_self⟩ ⟨(-u.1, w - u.2), hmid_mem⟩ :=
      hp_edge u.1 u.2 (Or.inl rfl) ⟨0, smul_zero p₂, Or.inl (add_zero u.2).symm⟩ w hw
    have h2 : (G.induce S).Adj ⟨(-u.1, w - u.2), hmid_mem⟩
        ⟨(u.1, u.2 + d), Or.inl ⟨rfl, d, hd, rfl⟩⟩ := by
      have hadj := hp_edge (-u.1) (w - u.2) (Or.inr rfl)
        ⟨w, addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hw]), Or.inr (by ring)⟩
        (w + d) hwd_ord
      have heq1 : -(-u.1) = u.1 := neg_neg u.1
      have heq2 : (w + d) - (w - u.2) = u.2 + d := by ring
      change G.Adj (-u.1, w - u.2) (u.1, u.2 + d)
      rwa [heq1, heq2] at hadj
    exact (Adj.reachable h1).trans (Adj.reachable h2)
  have hreach_all : ∀ z (hz : z ∈ S), (G.induce S).Reachable ⟨u, hmem_self⟩ ⟨z, hz⟩ := by
    rintro ⟨z1, z2⟩ hz
    rcases hz with ⟨hz1, w, hw, hz2⟩ | ⟨hz1, w, hw, hz2⟩ | ⟨hz1, w, hw, hz2⟩ |
        ⟨hz1, w, hw, hz2⟩ <;> dsimp only at hz1 hz2 <;> subst hz1 hz2
    · exact hreach_base w hw
    · obtain ⟨w₀, hw₀, _⟩ := exists_prime_order_avoiding hp₂ hp2 hn₂ (0 : ZMod (p₂ ^ n₂))
      have hpw₀ : p₂ • w₀ = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hw₀])
      have hadj := hp_edge u.1 (u.2 + (w₀ - w)) (Or.inl rfl)
        ⟨w₀ - w, by rw [smul_sub, hpw₀, hw, sub_zero], Or.inl rfl⟩ w₀ hw₀
      have heq2 : w₀ - (u.2 + (w₀ - w)) = -u.2 + w := by ring
      rw [heq2] at hadj
      have hstep : (G.induce S).Adj ⟨(u.1, u.2 + (w₀ - w)),
            Or.inl ⟨rfl, w₀ - w, by rw [smul_sub, hpw₀, hw, sub_zero], rfl⟩⟩
          ⟨(-u.1, -u.2 + w), Or.inr (Or.inl ⟨rfl, w, hw, rfl⟩)⟩ := hadj
      exact (hreach_base (w₀ - w) (by rw [smul_sub, hpw₀, hw, sub_zero])).trans
        (Adj.reachable hstep)
    · have hadj := two_edge_step hp₂ hp2 hn₁ hnot4 u.1 (u.2 + (-w)) (Or.inl rfl)
        ⟨-w, by rw [smul_neg, hw, neg_zero], Or.inl rfl⟩
      have heq : -(u.2 + -w) = -u.2 + w := by ring
      change G.Adj (u.1, u.2 + -w) (c₂ - u.1, -(u.2 + -w)) at hadj
      rw [heq] at hadj
      have hstep : (G.induce S).Adj ⟨(u.1, u.2 + -w),
            Or.inl ⟨rfl, -w, by rw [smul_neg, hw, neg_zero], rfl⟩⟩
          ⟨(c₂ - u.1, -u.2 + w), Or.inr (Or.inr (Or.inl ⟨rfl, w, hw, rfl⟩))⟩ := hadj
      exact (hreach_base (-w) (by rw [smul_neg, hw, neg_zero])).trans (Adj.reachable hstep)
    · obtain ⟨w₀, hw₀, _⟩ := exists_prime_order_avoiding hp₂ hp2 hn₂ (0 : ZMod (p₂ ^ n₂))
      have hpw₀ : p₂ • w₀ = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hw₀])
      have hmid_w : p₂ • (-w) = 0 := by rw [smul_neg, hw, neg_zero]
      have hmid_mem : (-u.1, -u.2 + -w) ∈ S := Or.inr (Or.inl ⟨rfl, -w, hmid_w, rfl⟩)
      have hadj1 := hp_edge u.1 (u.2 + (w₀ + w)) (Or.inl rfl)
        ⟨w₀ + w, by rw [smul_add, hpw₀, hw, add_zero], Or.inl rfl⟩ w₀ hw₀
      have heq1 : w₀ - (u.2 + (w₀ + w)) = -u.2 + (-w) := by ring
      rw [heq1] at hadj1
      have hadj2 := two_edge_step hp₂ hp2 hn₁ hnot4 (-u.1) (-u.2 + (-w)) (Or.inr (Or.inl rfl))
        ⟨-w, hmid_w, Or.inr rfl⟩
      have heq21 : c₂ - (-u.1) = c₂ + u.1 := sub_neg_eq_add c₂ u.1
      have heq22 : -(-u.2 + -w) = u.2 + w := by ring
      change G.Adj (-u.1, -u.2 + -w) (c₂ - -u.1, -(-u.2 + -w)) at hadj2
      rw [heq21, heq22] at hadj2
      have hstep1 : (G.induce S).Adj ⟨(u.1, u.2 + (w₀ + w)),
            Or.inl ⟨rfl, w₀ + w, by rw [smul_add, hpw₀, hw, add_zero], rfl⟩⟩
          ⟨(-u.1, -u.2 + -w), hmid_mem⟩ := hadj1
      have hstep2 : (G.induce S).Adj ⟨(-u.1, -u.2 + -w), hmid_mem⟩
          ⟨(c₂ + u.1, u.2 + w), Or.inr (Or.inr (Or.inr ⟨rfl, w, hw, rfl⟩))⟩ := hadj2
      exact ((hreach_base (w₀ + w) (by rw [smul_add, hpw₀, hw, add_zero])).trans
        (Adj.reachable hstep1)).trans (Adj.reachable hstep2)
  exact
    { preconnected := fun a b ↦ (hreach_all a.1 a.2).symm.trans (hreach_all b.1 b.2)
      nonempty := ⟨⟨u, hmem_self⟩⟩ }

private lemma higherMixSet_card {p₂ n₁ n₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂)
    [NeZero p₂] (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) {u : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)}
    (hnot0 : ¬ (2 • u.1 = 0 ∧ p₂ • u.2 = 0)) (hnot4 : ¬ (addOrderOf u.1 = 4 ∧ p₂ • u.2 = 0)) :
    Nat.card {z // z ∈ higherMixSet p₂ n₁ n₂ u} = 4 * p₂ := by
  classical
  let c₂ : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁))
  have hc₂_ord : addOrderOf c₂ = 2 := (addOrderOf_eq_two_zmod_two_pow_iff hn₁ c₂).mpr rfl
  have hc₂_ne : c₂ ≠ 0 := fun h0 ↦ by rw [h0, addOrderOf_zero] at hc₂_ord; omega
  let Ω := {w : ZMod (p₂ ^ n₂) // p₂ • w = 0}
  have hΩ_card : Nat.card Ω = p₂ := by
    have : Fact p₂.Prime := ⟨hp₂⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simpa using card_filter_prime_pow_nsmul_eq_zero_zmod (p := p₂) (n := n₂) (k := 1) hn₂
  let f : (Bool × Bool) × Ω → {z // z ∈ higherMixSet p₂ n₁ n₂ u} := fun ⟨s, w⟩ ↦
    match s with
    | (false, false) => ⟨(u.1, u.2 + w.1), Or.inl ⟨rfl, w.1, w.2, rfl⟩⟩
    | (false, true) => ⟨(-u.1, -u.2 + w.1), Or.inr (Or.inl ⟨rfl, w.1, w.2, rfl⟩)⟩
    | (true, false) => ⟨(c₂ - u.1, -u.2 + w.1), Or.inr (Or.inr (Or.inl ⟨rfl, w.1, w.2, rfl⟩))⟩
    | (true, true) => ⟨(c₂ + u.1, u.2 + w.1), Or.inr (Or.inr (Or.inr ⟨rfl, w.1, w.2, rfl⟩))⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨a₁, b₁⟩, ⟨w₁, hw₁⟩⟩ ⟨⟨a₂, b₂⟩, ⟨w₂, hw₂⟩⟩ heq
    have hval := congrArg Subtype.val heq
    by_cases hpu2 : p₂ • u.2 = 0
    · have hu1_ge3 : ∃ k₁, 3 ≤ k₁ ∧ addOrderOf u.1 = 2 ^ k₁ := by
        obtain ⟨k₁, _, hk⟩ := exists_addOrderOf_two_pow u.1
        refine ⟨k₁, ?_, hk⟩
        by_contra hlt
        have hk_le : k₁ = 0 ∨ k₁ = 1 ∨ k₁ = 2 := by omega
        rcases hk_le with rfl | rfl | rfl
        · have hu10 : u.1 = 0 := AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hk)
          exact hnot0 ⟨by simp [hu10], hpu2⟩
        · have hu12 : 2 • u.1 = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hk]; norm_num)
          exact hnot0 ⟨hu12, hpu2⟩
        · exact hnot4 ⟨by simpa using hk, hpu2⟩
      obtain ⟨k₁, hk₁, hk_ord⟩ := hu1_ge3
      obtain ⟨d12, d13, d14, d23, d24, d34⟩ := order_two_pow_four_distinct hn₁ hk₁ hk_ord
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
        simp only [f] at hval <;>
        first
        | exact absurd (congrArg Prod.fst hval) d12
        | exact absurd (congrArg Prod.fst hval) d13
        | exact absurd (congrArg Prod.fst hval) d14
        | exact absurd (congrArg Prod.fst hval) d23
        | exact absurd (congrArg Prod.fst hval) d24
        | exact absurd (congrArg Prod.fst hval) d34
        | exact absurd (congrArg Prod.fst hval).symm d12
        | exact absurd (congrArg Prod.fst hval).symm d13
        | exact absurd (congrArg Prod.fst hval).symm d14
        | exact absurd (congrArg Prod.fst hval).symm d23
        | exact absurd (congrArg Prod.fst hval).symm d24
        | exact absurd (congrArg Prod.fst hval).symm d34
        | (have hsnd : w₁ = w₂ := add_left_cancel (congrArg Prod.snd hval)
           subst hsnd; rfl)
    · have hdisj := prime_pow_coset_disjoint hp₂ hp2 hpu2
      have hnot_same : ∀ x y : ZMod (p₂ ^ n₂), p₂ • x = 0 → p₂ • y = 0 →
          u.2 + x ≠ -u.2 + y := fun x y hx hy hxy ↦
        (Set.disjoint_left.mp hdisj ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩)
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
        simp only [f] at hval
      · exact congrArg (Prod.mk (false, false))
          (Subtype.ext (add_left_cancel (congrArg Prod.snd hval)))
      · exact absurd (congrArg Prod.snd hval) (hnot_same w₁ w₂ hw₁ hw₂)
      · exact absurd (congrArg Prod.snd hval) (hnot_same w₁ w₂ hw₁ hw₂)
      · have h1 := congrArg Prod.fst hval
        exact absurd (add_right_cancel ((zero_add u.1).trans h1).symm : c₂ = 0) hc₂_ne
      · exact absurd (congrArg Prod.snd hval).symm (hnot_same w₂ w₁ hw₂ hw₁)
      · exact congrArg (Prod.mk (false, true))
          (Subtype.ext (add_left_cancel (congrArg Prod.snd hval)))
      · have h1 : -u.1 = c₂ - u.1 := congrArg Prod.fst hval
        have hsum : c₂ + (-u.1) = 0 + (-u.1) := by
          rw [← sub_eq_add_neg c₂ u.1, zero_add]; exact h1.symm
        exact absurd (add_right_cancel hsum : c₂ = 0) hc₂_ne
      · exact absurd (congrArg Prod.snd hval).symm (hnot_same w₂ w₁ hw₂ hw₁)
      · exact absurd (congrArg Prod.snd hval).symm (hnot_same w₂ w₁ hw₂ hw₁)
      · have h1 : c₂ - u.1 = -u.1 := congrArg Prod.fst hval
        have hsum : c₂ + (-u.1) = 0 + (-u.1) := by
          rw [← sub_eq_add_neg c₂ u.1, zero_add]; exact h1
        exact absurd (add_right_cancel hsum : c₂ = 0) hc₂_ne
      · exact congrArg (Prod.mk (true, false))
          (Subtype.ext (add_left_cancel (congrArg Prod.snd hval)))
      · exact absurd (congrArg Prod.snd hval).symm (hnot_same w₂ w₁ hw₂ hw₁)
      · have h1 := congrArg Prod.fst hval
        exact absurd (add_right_cancel (h1.trans (zero_add u.1).symm) : c₂ = 0) hc₂_ne
      · exact absurd (congrArg Prod.snd hval) (hnot_same w₁ w₂ hw₁ hw₂)
      · exact absurd (congrArg Prod.snd hval) (hnot_same w₁ w₂ hw₁ hw₂)
      · exact congrArg (Prod.mk (true, true))
          (Subtype.ext (add_left_cancel (congrArg Prod.snd hval)))
  have hf_surj : Function.Surjective f := by
    rintro ⟨⟨z1, z2⟩, hz⟩
    rcases hz with ⟨hz1, w, hw, hz2⟩ | ⟨hz1, w, hw, hz2⟩ | ⟨hz1, w, hw, hz2⟩ |
        ⟨hz1, w, hw, hz2⟩ <;> dsimp only at hz1 hz2
    · exact ⟨((false, false), ⟨w, hw⟩), Subtype.ext (Prod.ext hz1.symm hz2.symm)⟩
    · exact ⟨((false, true), ⟨w, hw⟩), Subtype.ext (Prod.ext hz1.symm hz2.symm)⟩
    · exact ⟨((true, false), ⟨w, hw⟩), Subtype.ext (Prod.ext hz1.symm hz2.symm)⟩
    · exact ⟨((true, true), ⟨w, hw⟩), Subtype.ext (Prod.ext hz1.symm hz2.symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_prod,
    Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, hΩ_card]

private lemma higherMixSet_component_props {p₂ n₁ n₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂)
    [NeZero p₂] (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) {u : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)}
    (hnot0 : ¬ (2 • u.1 = 0 ∧ p₂ • u.2 = 0)) (hnot4 : ¬ (addOrderOf u.1 = 4 ∧ p₂ • u.2 = 0)) :
    let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
    (G.connectedComponentMk u).supp = higherMixSet p₂ n₁ n₂ u ∧
      Nat.card (G.connectedComponentMk u) = 4 * p₂ ∧
      (∀ y ∈ (G.connectedComponentMk u).supp, G.degree y = p₂) ∧
      ∀ [(G.connectedComponentMk u).toSimpleGraph.LocallyFinite],
        (G.connectedComponentMk u).toSimpleGraph.IsRegularOfDegree p₂ := by
  classical
  let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
  have hsupp : (G.connectedComponentMk u).supp = higherMixSet p₂ n₁ n₂ u :=
    connectedComponent_supp_eq_of_closed
      (higherMixSet_connected hp₂ hp2 hn₁ hn₂ hnot0 hnot4)
      (higherMixSet_closed hp₂ hp2 hn₁ u) (mem_higherMixSet_self p₂ n₁ n₂ u)
  have hcard : Nat.card (G.connectedComponentMk u) = 4 * p₂ := by
    change Nat.card {z // z ∈ (G.connectedComponentMk u).supp} = 4 * p₂
    rw [hsupp]
    exact higherMixSet_card hp₂ hp2 hn₁ hn₂ hnot0 hnot4
  have hdeg : ∀ y ∈ (G.connectedComponentMk u).supp, G.degree y = p₂ := by
    intro y hy
    have hnot0y : ¬ (2 • y.1 = 0 ∧ p₂ • y.2 = 0) := by
      rintro ⟨h1, h2⟩
      rw [hsupp] at hy
      rcases hy with ⟨hy1, w, hw, hy2⟩ | ⟨hy1, w, hw, hy2⟩ | ⟨hy1, w, hw, hy2⟩ |
          ⟨hy1, w, hw, hy2⟩
      · rw [hy1] at h1; rw [hy2, smul_add, hw, add_zero] at h2; exact hnot0 ⟨h1, h2⟩
      · rw [hy1, smul_neg, neg_eq_zero] at h1
        rw [hy2, smul_add, hw, add_zero, smul_neg, neg_eq_zero] at h2
        exact hnot0 ⟨h1, h2⟩
      · let c₂ : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁))
        have h2c : 2 • c₂ = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
          (by rw [(addOrderOf_eq_two_zmod_two_pow_iff hn₁ c₂).mpr rfl])
        rw [hy1, smul_sub, h2c, zero_sub, neg_eq_zero] at h1
        rw [hy2, smul_add, hw, add_zero, smul_neg, neg_eq_zero] at h2
        exact hnot0 ⟨h1, h2⟩
      · let c₂ : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁))
        have h2c : 2 • c₂ = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
          (by rw [(addOrderOf_eq_two_zmod_two_pow_iff hn₁ c₂).mpr rfl])
        rw [hy1, smul_add, h2c, zero_add] at h1
        rw [hy2, smul_add, hw, add_zero] at h2
        exact hnot0 ⟨h1, h2⟩
    have hnot4y : addOrderOf y ≠ 4 := by
      intro h4
      have hy' := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 0)
        hp₂ hp2 y).mp (by simpa using h4)
      have hy2 : y.2 = 0 := AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hy'.2)
      rw [hsupp] at hy
      rcases hy with ⟨hy1, w, hw, hy2'⟩ | ⟨hy1, w, hw, hy2'⟩ | ⟨hy1, w, hw, hy2'⟩ |
          ⟨hy1, w, hw, hy2'⟩
      · have hu2 : p₂ • u.2 = 0 := by
          have : u.2 = -w := eq_neg_of_add_eq_zero_left (by rw [← hy2', hy2])
          rw [this, smul_neg, hw, neg_zero]
        have hu1 : addOrderOf u.1 = 4 := by simpa [hy1] using hy'.1
        exact hnot4 ⟨hu1, hu2⟩
      · have hu2 : p₂ • u.2 = 0 := by
          have : u.2 = w := eq_of_neg_add_eq_zero (by rw [← hy2', hy2])
          rw [this]; exact hw
        have hu1 : addOrderOf u.1 = 4 := by simpa [hy1] using hy'.1
        exact hnot4 ⟨hu1, hu2⟩
      · have hu2 : p₂ • u.2 = 0 := by
          have : u.2 = w := eq_of_neg_add_eq_zero (by rw [← hy2', hy2])
          rw [this]; exact hw
        have hu1 : addOrderOf u.1 = 4 := by
          have h1 : addOrderOf (((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) - u.1) = 4 := by
            simpa [hy1] using hy'.1
          have hord2 := (order_two_add_eq_order_self hn₁ le_rfl (by simpa using h1)).2
          simpa [sub_sub_cancel] using hord2
        exact hnot4 ⟨hu1, hu2⟩
      · have hu2 : p₂ • u.2 = 0 := by
          have : u.2 = -w := eq_neg_of_add_eq_zero_left (by rw [← hy2', hy2])
          rw [this, smul_neg, hw, neg_zero]
        have hu1 : addOrderOf u.1 = 4 := by
          have h1 : addOrderOf (((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) + u.1) = 4 := by
            simpa [hy1] using hy'.1
          let c₂ : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁))
          have h2c : 2 • c₂ = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
            (by rw [(addOrderOf_eq_two_zmod_two_pow_iff hn₁ c₂).mpr rfl])
          have hcs : c₂ + (c₂ + u.1) = u.1 := by
            rw [← add_assoc, ← two_nsmul, h2c, zero_add]
          have hord2 := (order_two_add_eq_order_self hn₁ le_rfl (by simpa using h1)).1
          have hord2' : addOrderOf (c₂ + (c₂ + u.1)) = 4 := by simpa [c₂] using hord2
          rwa [hcs] at hord2'
        exact hnot4 ⟨hu1, hu2⟩
    exact poeAddGraph_two_pow_prod_prime_pow_degree_eq_prime hp₂ hp2 hn₁ hn₂ hnot0y hnot4y
  have hreg : ∀ [(G.connectedComponentMk u).toSimpleGraph.LocallyFinite],
      (G.connectedComponentMk u).toSimpleGraph.IsRegularOfDegree p₂ := fun v ↦ by
    rw [degree_connectedComponent_toSimpleGraph _ v]
    exact hdeg v.1 v.2
  exact ⟨hsupp, hcard, hdeg, hreg⟩

end UnifiedHigherComponent

/-! ### 2. Higher Odd-Prime (`C^{(3)}`) and Mixed (`C^{(4)}`) Lemmas -/

section HigherOddAndMixed

private lemma addOrderOf_snd_eq_of_p_edge {p₂ n₂ k₂ : ℕ} (hp₂ : p₂.Prime) (hk₂ : 2 ≤ k₂)
    {x₂ y₂ : ZMod (p₂ ^ n₂)} (hx₂ : addOrderOf x₂ = p₂ ^ k₂) (h2 : addOrderOf (x₂ + y₂) = p₂) :
    addOrderOf y₂ = p₂ ^ k₂ := by
  have hy_eq : y₂ = -x₂ + (x₂ + y₂) := by ring
  rw [hy_eq]
  have hlcm := addOrderOf_add_eq_lcm_of_prime_pow_ne (AddCommute.all (-x₂) (x₂ + y₂)) hp₂
    (by simpa using hx₂) (by simpa using h2) (by omega : k₂ ≠ 1)
  rw [hlcm, addOrderOf_neg, hx₂, h2,
    Nat.lcm_eq_left (by simpa using Nat.pow_dvd_pow p₂ (by omega : 1 ≤ k₂))]

/-- `\label{adjacency 5}` neighbor characterization (`POE_GROUP_WISE.tex`, lines 1500–1529):
any neighbor of an element of order `p₂ ^ k₂` (`2 ≤ k₂`) has order `p₂ ^ k₂` or `2 * p₂ ^ k₂`. -/
theorem poeAddGraph_two_pow_prod_prime_pow_adj_of_order_prime_pow {p₂ n₁ n₂ k₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) (hn₁ : 1 ≤ n₁) (hk₂ : 2 ≤ k₂)
    {x y : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)} (hx : addOrderOf x = p₂ ^ k₂)
    (hadj : (poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))).Adj x y) :
    addOrderOf y = p₂ ^ k₂ ∨ addOrderOf y = 2 * p₂ ^ k₂ := by
  have hx' := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 0) (k₂ := k₂) hp₂ hp2 x).mp
    (by simpa using hx)
  rcases hx' with ⟨hx1, hx2⟩
  rw [pow_zero, AddMonoid.addOrderOf_eq_one_iff] at hx1
  rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff hp₂ hp2 hn₁] at hadj
  rcases hadj with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hy1 : y.1 = ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) := by simpa [hx1] using h1
    have hy2 : y.2 = -x.2 := eq_neg_of_add_eq_zero_right h2
    refine Or.inr ?_
    have hy1_ord : addOrderOf y.1 = 2 :=
      (addOrderOf_eq_two_zmod_two_pow_iff hn₁ y.1).mpr hy1
    have hord := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 1) (k₂ := k₂) hp₂ hp2 y).mpr
      ⟨by simpa using hy1_ord, by rw [hy2, addOrderOf_neg]; exact hx2⟩
    simpa using hord
  · have hy1 : y.1 = 0 := by simpa [hx1] using h1
    have hy2_ord := addOrderOf_snd_eq_of_p_edge hp₂ hk₂ hx2 h2
    refine Or.inl ?_
    have hord := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 0) (k₂ := k₂) hp₂ hp2 y).mpr
      ⟨by simp [hy1], hy2_ord⟩
    simpa using hord

/-- `\label{adjacency 5}` companion (`POE_GROUP_WISE.tex`, lines 1500–1529):
any neighbor of an element of order `2 * p₂ ^ k₂` (`2 ≤ k₂`) has order `p₂ ^ k₂` or
`2 * p₂ ^ k₂`. -/
theorem poeAddGraph_two_pow_prod_prime_pow_adj_of_order_two_mul_prime_pow {p₂ n₁ n₂ k₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) (hn₁ : 1 ≤ n₁) (hk₂ : 2 ≤ k₂)
    {x y : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)} (hx : addOrderOf x = 2 * p₂ ^ k₂)
    (hadj : (poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))).Adj x y) :
    addOrderOf y = p₂ ^ k₂ ∨ addOrderOf y = 2 * p₂ ^ k₂ := by
  have hx' := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 1) (k₂ := k₂) hp₂ hp2 x).mp
    (by simpa using hx)
  rcases hx' with ⟨hx1, hx2⟩
  have hx1_val : x.1 = ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) :=
    (addOrderOf_eq_two_zmod_two_pow_iff hn₁ x.1).mp (by simpa using hx1)
  rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff hp₂ hp2 hn₁] at hadj
  rcases hadj with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hy1 : y.1 = 0 := by
      have : x.1 + y.1 = x.1 + 0 := h1.trans (by rw [hx1_val, add_zero])
      exact add_left_cancel this
    have hy2 : y.2 = -x.2 := eq_neg_of_add_eq_zero_right h2
    refine Or.inl ?_
    have hord := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 0) (k₂ := k₂) hp₂ hp2 y).mpr
      ⟨by simp [hy1], by rw [hy2, addOrderOf_neg]; exact hx2⟩
    simpa using hord
  · have hy1 : y.1 = -x.1 := eq_neg_of_add_eq_zero_right h1
    have hy2_ord := addOrderOf_snd_eq_of_p_edge hp₂ hk₂ hx2 h2
    refine Or.inr ?_
    have hord := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 1) (k₂ := k₂) hp₂ hp2 y).mpr
      ⟨by rw [hy1, addOrderOf_neg]; exact hx1, hy2_ord⟩
    simpa using hord

/-- `\label{adjacency 5}` (`POE_GROUP_WISE.tex`, lines 1500–1529):
a connected component containing an element `x` of order `p₂ ^ k₂` (`2 ≤ k₂`) contains only
elements of orders `p₂ ^ k₂` and `2 * p₂ ^ k₂` (`2 * p₂` of each), has cardinality `4 * p₂`,
and is `p₂`-regular. -/
theorem poeAddGraph_two_pow_prod_prime_pow_component_order_prime_pow {p₂ n₁ n₂ k₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂] (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hk₂ : 2 ≤ k₂)
    {x : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)} (hx : addOrderOf x = p₂ ^ k₂) :
    let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
    let c₂ : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁))
    (G.connectedComponentMk x).supp =
        {z | (z.1 = 0 ∨ z.1 = c₂) ∧ ∃ w, p₂ • w = 0 ∧ (z.2 = x.2 + w ∨ z.2 = -x.2 + w)} ∧
      Nat.card (G.connectedComponentMk x) = 4 * p₂ ∧
      (∀ z ∈ (G.connectedComponentMk x).supp,
        addOrderOf z = p₂ ^ k₂ ∨ addOrderOf z = 2 * p₂ ^ k₂) ∧
      Nat.card {z // z ∈ (G.connectedComponentMk x).supp ∧ addOrderOf z = p₂ ^ k₂} = 2 * p₂ ∧
      Nat.card {z // z ∈ (G.connectedComponentMk x).supp ∧ addOrderOf z = 2 * p₂ ^ k₂} =
        2 * p₂ ∧
      (∀ y ∈ (G.connectedComponentMk x).supp, G.degree y = p₂) ∧
      ∀ [(G.connectedComponentMk x).toSimpleGraph.LocallyFinite],
        (G.connectedComponentMk x).toSimpleGraph.IsRegularOfDegree p₂ := by
  classical
  have hx' := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 0) (k₂ := k₂) hp₂ hp2 x).mp
    (by simpa using hx)
  have hx1 : x.1 = 0 := AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hx'.1)
  have hx2 : addOrderOf x.2 = p₂ ^ k₂ := hx'.2
  have hpx2 : p₂ • x.2 ≠ 0 := fun h0 ↦ by
    have hd := hx2 ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0
    have hle : p₂ ^ k₂ ≤ p₂ ^ 1 := by simpa using Nat.le_of_dvd hp₂.pos hd
    have hlt : p₂ ^ 1 < p₂ ^ k₂ := Nat.pow_lt_pow_right hp₂.one_lt (by omega)
    omega
  have hnot0 : ¬ (2 • x.1 = 0 ∧ p₂ • x.2 = 0) := fun ⟨_, h⟩ ↦ hpx2 h
  have hnot4 : ¬ (addOrderOf x.1 = 4 ∧ p₂ • x.2 = 0) := fun ⟨_, h⟩ ↦ hpx2 h
  obtain ⟨hsupp_mix, hcard, hdeg, hreg⟩ :=
    higherMixSet_component_props hp₂ hp2 hn₁ hn₂ hnot0 hnot4
  let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
  let c₂ : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁))
  let T : Set (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)) :=
    {z | (z.1 = 0 ∨ z.1 = c₂) ∧ ∃ w, p₂ • w = 0 ∧ (z.2 = x.2 + w ∨ z.2 = -x.2 + w)}
  have hsupp : (G.connectedComponentMk x).supp = T := by
    rw [hsupp_mix]
    ext ⟨z1, z2⟩
    simp only [higherMixSet, T, Set.mem_ofPred, hx1, neg_zero, sub_zero, add_zero]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨Or.inl h1, by obtain ⟨w, hw, hz⟩ := h2; exact ⟨w, hw, Or.inl hz⟩⟩
      · exact ⟨Or.inl h1, by obtain ⟨w, hw, hz⟩ := h2; exact ⟨w, hw, Or.inr hz⟩⟩
      · exact ⟨Or.inr h1, by obtain ⟨w, hw, hz⟩ := h2; exact ⟨w, hw, Or.inr hz⟩⟩
      · exact ⟨Or.inr h1, by obtain ⟨w, hw, hz⟩ := h2; exact ⟨w, hw, Or.inl hz⟩⟩
    · rintro ⟨rfl | rfl, w, hw, hz | hz⟩
      · exact Or.inl ⟨rfl, w, hw, hz⟩
      · exact Or.inr (Or.inl ⟨rfl, w, hw, hz⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, w, hw, hz⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, w, hw, hz⟩))
  have hord_coset : ∀ (z2 w : ZMod (p₂ ^ n₂)),
      p₂ • w = 0 → (z2 = x.2 + w ∨ z2 = -x.2 + w) → addOrderOf z2 = p₂ ^ k₂ := by
    intro z2 w hw hz2
    have hadd : ∀ a : ZMod (p₂ ^ n₂), addOrderOf a = p₂ ^ k₂ → addOrderOf (a + w) = p₂ ^ k₂ := by
      intro a ha
      have hd : addOrderOf w ∣ p₂ := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hw
      rcases hp₂.eq_one_or_self_of_dvd _ hd with h1 | hp
      · rw [AddMonoid.addOrderOf_eq_one_iff.mp h1, add_zero]; exact ha
      · have hlcm := addOrderOf_add_eq_lcm_of_prime_pow_ne (AddCommute.all a w) hp₂ ha
          (by simpa using hp) (by omega : k₂ ≠ 1)
        have hdvd : p₂ ∣ p₂ ^ k₂ := by simpa using Nat.pow_dvd_pow p₂ (by omega : 1 ≤ k₂)
        rw [hlcm, ha, hp, Nat.lcm_eq_left hdvd]
    rcases hz2 with rfl | rfl
    · exact hadd x.2 hx2
    · exact hadd (-x.2) (by simpa using hx2)
  have hord_all : ∀ z ∈ (G.connectedComponentMk x).supp,
      addOrderOf z = p₂ ^ k₂ ∨ addOrderOf z = 2 * p₂ ^ k₂ := by
    intro z hz
    rw [hsupp] at hz
    rcases hz with ⟨hz1, w, hw, hz2⟩
    have hz2_ord := hord_coset z.2 w hw hz2
    rcases hz1 with hz0 | hzc
    · left
      have := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 0) (k₂ := k₂)
        hp₂ hp2 z).mpr ⟨by simp [hz0], hz2_ord⟩
      simpa using this
    · right
      have hzc_ord : addOrderOf z.1 = 2 := (addOrderOf_eq_two_zmod_two_pow_iff hn₁ z.1).mpr hzc
      have := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 1) (k₂ := k₂)
        hp₂ hp2 z).mpr ⟨by simpa using hzc_ord, hz2_ord⟩
      simpa using this
  let Ω : Finset (ZMod (p₂ ^ n₂)) := Finset.univ.filter fun w ↦ p₂ • w = 0
  have hΩ_card : Ω.card = p₂ := by
    have : Fact p₂.Prime := ⟨hp₂⟩
    simpa [Ω] using card_filter_prime_pow_nsmul_eq_zero_zmod (p := p₂) (n := n₂) (k := 1) hn₂
  let C : Finset (ZMod (p₂ ^ n₂)) := (Ω.image (fun w ↦ x.2 + w)) ∪ (Ω.image (fun w ↦ -x.2 + w))
  have hdisj : Disjoint (Ω.image (fun w ↦ x.2 + w)) (Ω.image (fun w ↦ -x.2 + w)) := by
    rw [Finset.disjoint_left]
    rintro z hz1 hz2
    rw [Finset.mem_image] at hz1 hz2
    obtain ⟨w₁, hw₁, rfl⟩ := hz1
    obtain ⟨w₂, hw₂, hw_eq⟩ := hz2
    exact Set.disjoint_left.mp (prime_pow_coset_disjoint hp₂ hp2 hpx2)
      ⟨w₁, (Finset.mem_filter.mp hw₁).2, rfl⟩ ⟨w₂, (Finset.mem_filter.mp hw₂).2, hw_eq.symm⟩
  have hC_card : C.card = 2 * p₂ := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (add_right_injective x.2),
      Finset.card_image_of_injective _ (add_right_injective (-x.2)), hΩ_card]
    ring
  have hC_mem : ∀ z2 : ZMod (p₂ ^ n₂),
      z2 ∈ C ↔ ∃ w, p₂ • w = 0 ∧ (z2 = x.2 + w ∨ z2 = -x.2 + w) := fun z2 ↦ by
    simp only [C, Finset.mem_union, Finset.mem_image, Ω, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact ⟨w, hw, Or.inl rfl⟩
      · exact ⟨w, hw, Or.inr rfl⟩
    · rintro ⟨w, hw, rfl | rfl⟩
      · exact Or.inl ⟨w, hw, rfl⟩
      · exact Or.inr ⟨w, hw, rfl⟩
  have hcard1 :
      Nat.card {z // z ∈ (G.connectedComponentMk x).supp ∧ addOrderOf z = p₂ ^ k₂} = 2 * p₂ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have heq : (Finset.univ.filter fun z ↦
          z ∈ (G.connectedComponentMk x).supp ∧ addOrderOf z = p₂ ^ k₂) =
        ({0} : Finset (ZMod (2 ^ n₁))) ×ˢ C := by
      ext ⟨z1, z2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, hsupp, T, hC_mem]
      constructor
      · rintro ⟨⟨_, hwz2⟩, hord⟩
        have hz' := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 0) (k₂ := k₂)
          hp₂ hp2 (z1, z2)).mp (by simpa using hord)
        exact ⟨AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hz'.1), hwz2⟩
      · rintro ⟨rfl, w, hw, hz2⟩
        refine ⟨⟨Or.inl rfl, w, hw, hz2⟩, ?_⟩
        have := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 0) (k₂ := k₂)
          hp₂ hp2 ((0 : ZMod (2 ^ n₁)), z2)).mpr ⟨by simp, hord_coset z2 w hw hz2⟩
        simpa using this
    rw [heq, Finset.card_product, Finset.card_singleton, one_mul, hC_card]
  have hcard2 :
      Nat.card {z // z ∈ (G.connectedComponentMk x).supp ∧ addOrderOf z = 2 * p₂ ^ k₂} =
        2 * p₂ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have heq : (Finset.univ.filter fun z ↦
          z ∈ (G.connectedComponentMk x).supp ∧ addOrderOf z = 2 * p₂ ^ k₂) =
        ({c₂} : Finset (ZMod (2 ^ n₁))) ×ˢ C := by
      ext ⟨z1, z2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, hsupp, T, hC_mem]
      constructor
      · rintro ⟨⟨_, hwz2⟩, hord⟩
        have hz' := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 1) (k₂ := k₂)
          hp₂ hp2 (z1, z2)).mp (by simpa using hord)
        exact ⟨(addOrderOf_eq_two_zmod_two_pow_iff hn₁ z1).mp (by simpa using hz'.1), hwz2⟩
      · rintro ⟨rfl, w, hw, hz2⟩
        refine ⟨⟨Or.inr rfl, w, hw, hz2⟩, ?_⟩
        have hc₂_ord : addOrderOf c₂ = 2 := (addOrderOf_eq_two_zmod_two_pow_iff hn₁ c₂).mpr rfl
        have := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 1) (k₂ := k₂)
          hp₂ hp2 (c₂, z2)).mpr ⟨by simpa using hc₂_ord, hord_coset z2 w hw hz2⟩
        simpa using this
    rw [heq, Finset.card_product, Finset.card_singleton, one_mul, hC_card]
  exact ⟨hsupp, hcard, hord_all, hcard1, hcard2, hdeg, hreg⟩

/-- `\label{adjacency 6}` (`POE_GROUP_WISE.tex`, lines 1533–1546):
for `2 ≤ k₁` and `2 ≤ k₂`, any neighbor of an element of order `2 ^ k₁ * p₂ ^ k₂` also has order
`2 ^ k₁ * p₂ ^ k₂`. -/
theorem poeAddGraph_two_pow_prod_prime_pow_adj_of_order_two_pow_mul_prime_pow
    {p₂ n₁ n₂ k₁ k₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂) (hn₁ : 1 ≤ n₁)
    (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) {x y : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)}
    (hx : addOrderOf x = 2 ^ k₁ * p₂ ^ k₂)
    (hadj : (poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))).Adj x y) :
    addOrderOf y = 2 ^ k₁ * p₂ ^ k₂ := by
  have hx' := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := k₁) (k₂ := k₂) hp₂ hp2 x).mp hx
  rcases hx' with ⟨hx1, hx2⟩
  rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff hp₂ hp2 hn₁] at hadj
  rcases hadj with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hy1 : y.1 = ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) - x.1 := eq_sub_of_add_eq' h1
    have hy2 : y.2 = -x.2 := eq_neg_of_add_eq_zero_right h2
    refine (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := k₁) (k₂ := k₂) hp₂ hp2 y).mpr
      ⟨hy1 ▸ (order_two_add_eq_order_self hn₁ hk₁ hx1).2, by rw [hy2, addOrderOf_neg]; exact hx2⟩
  · have hy1 : y.1 = -x.1 := eq_neg_of_add_eq_zero_right h1
    have hy2_ord := addOrderOf_snd_eq_of_p_edge hp₂ hk₂ hx2 h2
    exact (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := k₁) (k₂ := k₂) hp₂ hp2 y).mpr
      ⟨by rw [hy1, addOrderOf_neg]; exact hx1, hy2_ord⟩

/-- `\label{only elements}` (`POE_GROUP_WISE.tex`, lines 1549–1577):
for `2 ≤ k₁` and `2 ≤ k₂` (covering both `k₁ = 2` and `3 ≤ k₁`), a connected component containing
an element `x` of order `2 ^ k₁ * p₂ ^ k₂` contains only elements of order `2 ^ k₁ * p₂ ^ k₂`,
has cardinality `4 * p₂`, and is `p₂`-regular. -/
theorem poeAddGraph_two_pow_prod_prime_pow_component_order_two_pow_mul_prime_pow
    {p₂ n₁ n₂ k₁ k₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂] (hn₁ : 1 ≤ n₁)
    (hn₂ : 1 ≤ n₂) (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂) {x : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)}
    (hx : addOrderOf x = 2 ^ k₁ * p₂ ^ k₂) :
    let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
    (∀ z ∈ (G.connectedComponentMk x).supp, addOrderOf z = 2 ^ k₁ * p₂ ^ k₂) ∧
      Nat.card (G.connectedComponentMk x) = 4 * p₂ ∧
      (∀ y ∈ (G.connectedComponentMk x).supp, G.degree y = p₂) ∧
      ∀ [(G.connectedComponentMk x).toSimpleGraph.LocallyFinite],
        (G.connectedComponentMk x).toSimpleGraph.IsRegularOfDegree p₂ := by
  have hx' := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := k₁) (k₂ := k₂) hp₂ hp2 x).mp hx
  have hpx2 : p₂ • x.2 ≠ 0 := fun h0 ↦ by
    have hd := hx'.2 ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0
    have hle : p₂ ^ k₂ ≤ p₂ ^ 1 := by simpa using Nat.le_of_dvd hp₂.pos hd
    have hlt : p₂ ^ 1 < p₂ ^ k₂ := Nat.pow_lt_pow_right hp₂.one_lt (by omega)
    omega
  have hnot0 : ¬ (2 • x.1 = 0 ∧ p₂ • x.2 = 0) := fun ⟨_, h⟩ ↦ hpx2 h
  have hnot4 : ¬ (addOrderOf x.1 = 4 ∧ p₂ • x.2 = 0) := fun ⟨_, h⟩ ↦ hpx2 h
  obtain ⟨_, hcard, hdeg, hreg⟩ := higherMixSet_component_props hp₂ hp2 hn₁ hn₂ hnot0 hnot4
  refine ⟨fun z hz ↦ ?_, hcard, hdeg, hreg⟩
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hz
  obtain ⟨w⟩ := hz.symm
  suffices ∀ {u v} (q : (poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))).Walk u v),
      addOrderOf u = 2 ^ k₁ * p₂ ^ k₂ → addOrderOf v = 2 ^ k₁ * p₂ ^ k₂ from
    this w hx
  intro u v q hu
  induction q with
  | nil => exact hu
  | @cons a b _ hadj _ ih =>
    exact ih (poeAddGraph_two_pow_prod_prime_pow_adj_of_order_two_pow_mul_prime_pow
      hp₂ hp2 hn₁ hk₁ hk₂ hu hadj)

/-- Every vertex `u` outside the `0`- and order-`4` components generates a `4 * p₂`-vertex,
`p₂`-regular connected component in `poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))`. -/
theorem poeAddGraph_two_pow_prod_prime_pow_higher_component {p₂ n₁ n₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂] (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {u : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)} (hnot0 : ¬ (2 • u.1 = 0 ∧ p₂ • u.2 = 0))
    (hnot4 : ¬ (addOrderOf u.1 = 4 ∧ p₂ • u.2 = 0)) :
    let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
    Nat.card (G.connectedComponentMk u) = 4 * p₂ ∧
      (∀ y ∈ (G.connectedComponentMk u).supp, G.degree y = p₂) ∧
      ∀ [(G.connectedComponentMk u).toSimpleGraph.LocallyFinite],
        (G.connectedComponentMk u).toSimpleGraph.IsRegularOfDegree p₂ :=
  (higherMixSet_component_props hp₂ hp2 hn₁ hn₂ hnot0 hnot4).2

end HigherOddAndMixed

end Papers.arxiv_2603_19669
