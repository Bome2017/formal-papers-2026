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
# Odd Composite Groups $\Gamma(\mathbb{Z}_{p_1^{n_1} p_2^{n_2}})$: Basics and $C^{(0)}$

Formalization of the first half of Section 8 ($k = 2$) of `arXiv:2603.19669v1` (*Structural and
Spectral Properties of Prime Order Element Graph of Finite Abelian Groups*) for
`poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))` and `poeAddGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂))`
(`p₁ ≠ p₂` distinct primes, `2 < p₁, 2 < p₂` for vertex degrees, `1 ≤ n₁, 1 ≤ n₂`):

1. **Product orders & adjacency**: characterization of `addOrderOf` splitting, `IsAddPEdge p₁`,
   `IsAddPEdge p₂`, and `Adj` in `ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂)`.
2. **Disconnection & zero component $C^{(0)}$**: connectedness iff
   `n₁ = 1 ∧ n₂ = 1`, disconnectedness whenever `2 ≤ n₁ ∨ 2 ≤ n₂`, and isomorphism of the
   `0`-component with `poeAddGraph (ZMod (p₁ * p₂))` of cardinality `p₁ * p₂`.
3. **Neighbor order characterizations**: closed order classes `{p₁ ^ k₁, p₁ ^ k₁ * p₂}` (`2 ≤ k₁`),
   `{p₂ ^ k₂, p₁ * p₂ ^ k₂}` (`2 ≤ k₂`), and `{p₁ ^ k₁ * p₂ ^ k₂}` (`2 ≤ k₁, 2 ≤ k₂`).
4. **Vertex degree outside $C^{(0)}$**: every vertex `u` outside $C^{(0)}$ has degree
   `p₁ + p₂ - 2`.

## Source correspondence

- `POE_GROUP_WISE.tex`, Section 8, lines 1713–1726 (adjacency criteria), lines 1989–2062,
  lines 2115–2141.
-/

public section

namespace Papers.arxiv_2603_19669

open SimpleGraph
open scoped Papers.arxiv_2603_19669

/-! ### 1. Product Orders and Adjacency Characterization -/

section ProductOrdersAndAdj

private lemma coprime_prime_pow_of_ne {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hne : p₁ ≠ p₂) (n₁ n₂ : ℕ) : Nat.Coprime (p₁ ^ n₁) (p₂ ^ n₂) :=
  Nat.Coprime.pow n₁ n₂ ((Nat.coprime_primes hp₁ hp₂).mpr hne)

private lemma exists_addOrderOf_prime_pow_zmod {p n : ℕ} (hp : p.Prime) (x : ZMod (p ^ n)) :
    ∃ a ≤ n, addOrderOf x = p ^ a := by
  have hd : addOrderOf x ∣ p ^ n := by
    simpa [Nat.card_zmod] using addOrderOf_dvd_natCard x
  exact (Nat.dvd_prime_pow hp).mp hd

/-- Additive order of `(x₁, x₂) : ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂)` equals
`addOrderOf x₁ * addOrderOf x₂` when `p₁ ≠ p₂` are distinct primes. -/
theorem addOrderOf_prime_pow_prod_eq_mul {p₁ p₂ n₁ n₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hne : p₁ ≠ p₂) (x : ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂)) :
    addOrderOf x = addOrderOf x.1 * addOrderOf x.2 := by
  have h1 : addOrderOf x.1 ∣ p₁ ^ n₁ := by
    simpa [Nat.card_zmod] using addOrderOf_dvd_natCard x.1
  have h2 : addOrderOf x.2 ∣ p₂ ^ n₂ := by
    simpa [Nat.card_zmod] using addOrderOf_dvd_natCard x.2
  have hcop : Nat.Coprime (addOrderOf x.1) (addOrderOf x.2) :=
    (coprime_prime_pow_of_ne hp₁ hp₂ hne n₁ n₂).coprime_dvd_left h1 |>.coprime_dvd_right h2
  have hpos1 : 0 < addOrderOf x.1 := Nat.pos_of_dvd_of_pos h1 (pow_pos hp₁.pos n₁)
  have hpos2 : 0 < addOrderOf x.2 := Nat.pos_of_dvd_of_pos h2 (pow_pos hp₂.pos n₂)
  have hm : 0 < addOrderOf x.1 * addOrderOf x.2 := Nat.mul_pos hpos1 hpos2
  have hdvd : (addOrderOf x.1 * addOrderOf x.2) • x = 0 := by
    ext
    · change (addOrderOf x.1 * addOrderOf x.2) • x.1 = 0
      rw [mul_nsmul, addOrderOf_nsmul_eq_zero, nsmul_zero]
    · change (addOrderOf x.1 * addOrderOf x.2) • x.2 = 0
      rw [mul_nsmul', addOrderOf_nsmul_eq_zero, nsmul_zero]
  refine (addOrderOf_eq_iff hm).mpr ⟨hdvd, fun m hm_lt hm_pos hm_zero ↦ ?_⟩
  have hm1 : addOrderOf x.1 ∣ m :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (congrArg Prod.fst hm_zero)
  have hm2 : addOrderOf x.2 ∣ m :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mpr (congrArg Prod.snd hm_zero)
  have hle := Nat.le_of_dvd hm_pos (hcop.mul_dvd_of_dvd_of_dvd hm1 hm2)
  omega

/-- Splitting of `addOrderOf x = p₁ ^ k₁ * p₂ ^ k₂` into coordinate orders in
`ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂)` for distinct primes `p₁ ≠ p₂`. -/
theorem addOrderOf_prod_eq_prime_pow_mul_iff {p₁ p₂ n₁ n₂ k₁ k₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (x : ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂)) :
    addOrderOf x = p₁ ^ k₁ * p₂ ^ k₂ ↔
      addOrderOf x.1 = p₁ ^ k₁ ∧ addOrderOf x.2 = p₂ ^ k₂ := by
  constructor
  · intro hx
    rw [addOrderOf_prime_pow_prod_eq_mul hp₁ hp₂ hne] at hx
    obtain ⟨a, _, ha⟩ := exists_addOrderOf_prime_pow_zmod hp₁ x.1
    obtain ⟨b, _, hb⟩ := exists_addOrderOf_prime_pow_zmod hp₂ x.2
    rw [ha, hb] at hx
    have hcop_ak : Nat.Coprime (p₁ ^ a) (p₂ ^ k₂) := coprime_prime_pow_of_ne hp₁ hp₂ hne a k₂
    have hcop_kb : Nat.Coprime (p₁ ^ k₁) (p₂ ^ b) := coprime_prime_pow_of_ne hp₁ hp₂ hne k₁ b
    have hd1 : p₁ ^ a ∣ p₁ ^ k₁ := hcop_ak.dvd_of_dvd_mul_right ⟨p₂ ^ b, hx.symm⟩
    have hd2 : p₁ ^ k₁ ∣ p₁ ^ a := hcop_kb.dvd_of_dvd_mul_right ⟨p₂ ^ k₂, hx⟩
    have h1 : p₁ ^ a = p₁ ^ k₁ := Nat.dvd_antisymm hd1 hd2
    rw [h1] at hx
    have h2 : p₂ ^ b = p₂ ^ k₂ := Nat.mul_left_cancel (pow_pos hp₁.pos k₁) hx
    exact ⟨ha.trans h1, hb.trans h2⟩
  · rintro ⟨h1, h2⟩
    rw [addOrderOf_prime_pow_prod_eq_mul hp₁ hp₂ hne, h1, h2]

/-- Characterization of `p₁`-edges in `poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))`. -/
theorem poeAddGraph_prime_pow_prod_isAddPEdge_fst_iff {p₁ p₂ n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (x y : ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂)) :
    IsAddPEdge p₁ x y ↔
      x ≠ y ∧ addOrderOf (x.1 + y.1) = p₁ ∧ x.2 + y.2 = 0 := by
  rw [isAddPEdge_iff]
  refine and_congr Iff.rfl ?_
  have hiff := addOrderOf_prod_eq_prime_pow_mul_iff (n₁ := n₁) (n₂ := n₂)
    (k₁ := 1) (k₂ := 0) hp₁ hp₂ hne (x + y)
  simp only [pow_one, pow_zero, mul_one, Prod.fst_add, Prod.snd_add,
    AddMonoid.addOrderOf_eq_one_iff] at hiff
  exact hiff

/-- Characterization of `p₂`-edges in `poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))`. -/
theorem poeAddGraph_prime_pow_prod_isAddPEdge_snd_iff {p₁ p₂ n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (x y : ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂)) :
    IsAddPEdge p₂ x y ↔
      x ≠ y ∧ x.1 + y.1 = 0 ∧ addOrderOf (x.2 + y.2) = p₂ := by
  rw [isAddPEdge_iff]
  refine and_congr Iff.rfl ?_
  have hiff := addOrderOf_prod_eq_prime_pow_mul_iff (n₁ := n₁) (n₂ := n₂)
    (k₁ := 0) (k₂ := 1) hp₁ hp₂ hne (x + y)
  simp only [pow_zero, pow_one, one_mul, Prod.fst_add, Prod.snd_add,
    AddMonoid.addOrderOf_eq_one_iff] at hiff
  exact hiff

/-- Edge decomposition into `p₁`-edges and `p₂`-edges in
`poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))`. -/
theorem poeAddGraph_prime_pow_prod_adj_iff_isAddPEdge {p₁ p₂ n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (x y : ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂)) :
    (poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))).Adj x y ↔
      IsAddPEdge p₁ x y ∨ IsAddPEdge p₂ x y := by
  rw [poeAddGraph_adj, isAddPEdge_iff, isAddPEdge_iff]
  constructor
  · rintro ⟨hne_xy, hpr⟩
    have hprod := addOrderOf_prime_pow_prod_eq_mul hp₁ hp₂ hne (x + y)
    have hpr' : Nat.Prime (addOrderOf (x + y).1 * addOrderOf (x + y).2) := hprod ▸ hpr
    rcases hpr'.eq_one_or_self_of_dvd _ (dvd_mul_right _ _) with h1 | hself
    · rw [h1, one_mul] at hpr'
      have hp2_eq : addOrderOf (x + y).2 = p₂ := by
        obtain ⟨b, _, hb⟩ := exists_addOrderOf_prime_pow_zmod hp₂ (x + y).2
        rw [hb] at hpr' ⊢
        rcases Nat.eq_zero_or_pos b with rfl | hbpos
        · simp only [pow_zero] at hpr'; exact absurd hpr' Nat.not_prime_one
        · exact ((hpr'.eq_one_or_self_of_dvd p₂ (dvd_pow_self p₂ hbpos.ne')).resolve_left
            hp₂.ne_one).symm
      exact Or.inr ⟨hne_xy, by rw [hprod, h1, one_mul, hp2_eq]⟩
    · have hd1 : addOrderOf (x + y).1 ∣ p₁ ^ n₁ := by
        simpa [Nat.card_zmod] using addOrderOf_dvd_natCard (x + y).1
      have hpos1 : 0 < addOrderOf (x + y).1 := Nat.pos_of_dvd_of_pos hd1 (pow_pos hp₁.pos n₁)
      have hmul : addOrderOf (x + y).1 * 1 = addOrderOf (x + y).1 * addOrderOf (x + y).2 := by
        simpa using hself
      have h2 : addOrderOf (x + y).2 = 1 := (Nat.mul_left_cancel hpos1 hmul).symm
      rw [h2, mul_one] at hpr'
      have hp1_eq : addOrderOf (x + y).1 = p₁ := by
        obtain ⟨a, _, ha⟩ := exists_addOrderOf_prime_pow_zmod hp₁ (x + y).1
        rw [ha] at hpr' ⊢
        rcases Nat.eq_zero_or_pos a with rfl | hapos
        · simp only [pow_zero] at hpr'; exact absurd hpr' Nat.not_prime_one
        · exact ((hpr'.eq_one_or_self_of_dvd p₁ (dvd_pow_self p₁ hapos.ne')).resolve_left
            hp₁.ne_one).symm
      exact Or.inl ⟨hne_xy, by rw [hprod, h2, mul_one, hp1_eq]⟩
  · rintro (⟨hne_xy, hord⟩ | ⟨hne_xy, hord⟩)
    · exact ⟨hne_xy, by rw [hord]; exact hp₁⟩
    · exact ⟨hne_xy, by rw [hord]; exact hp₂⟩

/-- Adjacency characterization (`POE_GROUP_WISE.tex`, lines 1722–1726) in
`poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))`: `x ~ y` iff `x ≠ y` and either
`addOrderOf (x.1 + y.1) = p₁ ∧ x.2 + y.2 = 0` or `x.1 + y.1 = 0 ∧ addOrderOf (x.2 + y.2) = p₂`. -/
theorem poeAddGraph_prime_pow_prod_adj_iff {p₁ p₂ n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂)
    (x y : ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂)) :
    (poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))).Adj x y ↔
      x ≠ y ∧
        ((addOrderOf (x.1 + y.1) = p₁ ∧ x.2 + y.2 = 0) ∨
          (x.1 + y.1 = 0 ∧ addOrderOf (x.2 + y.2) = p₂)) := by
  rw [poeAddGraph_prime_pow_prod_adj_iff_isAddPEdge hp₁ hp₂ hne,
    poeAddGraph_prime_pow_prod_isAddPEdge_fst_iff hp₁ hp₂ hne,
    poeAddGraph_prime_pow_prod_isAddPEdge_snd_iff hp₁ hp₂ hne]
  tauto

end ProductOrdersAndAdj

/-! ### 2. `Disconnected_Lemma_2` and Zero Component $C^{(0)}$ -/

section DisconnectedAndZeroComponent

private def primeSubgroupHom {p n : ℕ} (hn : 1 ≤ n) : ZMod p →+ ZMod (p ^ n) :=
  let c : ZMod (p ^ n) := ((p ^ (n - 1) : ℕ) : ZMod (p ^ n))
  ZMod.lift p
    ⟨{ toFun := fun m : ℤ ↦ (m : ZMod (p ^ n)) * c
       map_zero' := by simp
       map_add' := fun a b ↦ by push_cast; ring }, by
      have h : ((p * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) = 0 := by
        rw [← pow_succ', Nat.sub_add_cancel hn, ZMod.natCast_self]
      simpa [c] using h⟩

private lemma primeSubgroupHom_injective {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    Function.Injective (primeSubgroupHom (p := p) hn) := by
  rw [primeSubgroupHom, ZMod.lift_injective]
  intro m hm
  have hm' : ((m * (p ^ (n - 1) : ℤ) : ℤ) : ZMod (p ^ n)) = 0 := by simpa using hm
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_pow] at hm'
  have hpow : (p : ℤ) ^ n = (p : ℤ) ^ (n - 1) * p := by
    norm_cast; rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [hpow, mul_comm m] at hm'
  have hppos : (0 : ℤ) < (p : ℤ) ^ (n - 1) := by exact_mod_cast pow_pos hp.pos (n - 1)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr
    (Int.dvd_of_mul_dvd_mul_left hppos.ne' hm')

private lemma prime_nsmul_eq_zero_iff_exists_hom {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (y : ZMod (p ^ n)) :
    p • y = 0 ↔ ∃ a : ZMod p, primeSubgroupHom hn a = y := by
  refine ⟨fun hy ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ ?_⟩
  · have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have hdvd : p ^ n ∣ p * y.val := by
      have hz : ((p * y.val : ℕ) : ZMod (p ^ n)) = 0 := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]; exact hy
      exact (ZMod.natCast_eq_zero_iff (p * y.val) (p ^ n)).mp hz
    have hdvd' : p ^ (n - 1) ∣ y.val := by
      have hdvd2 : p * p ^ (n - 1) ∣ p * y.val := by rwa [← pow_succ', Nat.sub_add_cancel hn]
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd2
    obtain ⟨k, hk⟩ := hdvd'
    refine ⟨(k : ZMod p), ?_⟩
    have hlift : primeSubgroupHom hn ((k : ℤ) : ZMod p) =
        ((k : ℤ) : ZMod (p ^ n)) * ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) := by
      rw [primeSubgroupHom, ZMod.lift_coe]; rfl
    have hcast : ((k : ZMod p)) = ((k : ℤ) : ZMod p) := by simp
    rw [hcast, hlift]
    have hnat : ((k : ℤ) : ZMod (p ^ n)) * ((p ^ (n - 1) : ℕ) : ZMod (p ^ n)) =
        ((p ^ (n - 1) * k : ℕ) : ZMod (p ^ n)) := by
      push_cast; ring
    rw [hnat, ← hk, ZMod.natCast_zmod_val]
  · have ha : p • a = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (by simpa [Nat.card_zmod] using addOrderOf_dvd_natCard a)
    rw [← map_nsmul, ha, map_zero]

private lemma poeAddGraph_zmod_prime_prod_connected {p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) :
    (poeAddGraph (ZMod p₁ × ZMod p₂)).Connected := by
  have : NeZero p₁ := ⟨hp₁.ne_zero⟩
  have : NeZero p₂ := ⟨hp₂.ne_zero⟩
  let G := poeAddGraph (ZMod p₁ × ZMod p₂)
  have ord_fst : ∀ a : ZMod p₁, a ≠ 0 → addOrderOf ((a, (0 : ZMod p₂))) = p₁ := fun a ha ↦ by
    have hpa : p₁ • a = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (by simpa [Nat.card_zmod] using addOrderOf_dvd_natCard a)
    have hoa : addOrderOf a = p₁ :=
      (hp₁.eq_one_or_self_of_dvd _ (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpa)).resolve_left
        (fun h1 ↦ ha (AddMonoid.addOrderOf_eq_one_iff.mp h1))
    rw [show (a, (0 : ZMod p₂)) = AddMonoidHom.inl (ZMod p₁) (ZMod p₂) a from rfl,
      addOrderOf_injective (AddMonoidHom.inl (ZMod p₁) (ZMod p₂))
        (fun _ _ h ↦ congrArg Prod.fst h), hoa]
  have ord_snd : ∀ b : ZMod p₂, b ≠ 0 → addOrderOf (((0 : ZMod p₁), b)) = p₂ := fun b hb ↦ by
    have hpb : p₂ • b = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
      (by simpa [Nat.card_zmod] using addOrderOf_dvd_natCard b)
    have hob : addOrderOf b = p₂ :=
      (hp₂.eq_one_or_self_of_dvd _ (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpb)).resolve_left
        (fun h1 ↦ hb (AddMonoid.addOrderOf_eq_one_iff.mp h1))
    rw [show ((0 : ZMod p₁), b) = AddMonoidHom.inr (ZMod p₁) (ZMod p₂) b from rfl,
      addOrderOf_injective (AddMonoidHom.inr (ZMod p₁) (ZMod p₂))
        (fun _ _ h ↦ congrArg Prod.snd h), hob]
  have hreach0 : ∀ u : ZMod p₁ × ZMod p₂, G.Reachable (0, 0) u := fun ⟨a, b⟩ ↦ by
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · subst ha hb; exact Reachable.refl _
      · subst ha; refine Adj.reachable ?_
        change G.Adj 0 (0, b)
        rw [poeAddGraph_adj_zero_iff, ord_snd b hb]; exact hp₂
    · by_cases hb : b = 0
      · subst hb; refine Adj.reachable ?_
        change G.Adj 0 (a, 0)
        rw [poeAddGraph_adj_zero_iff, ord_fst a ha]; exact hp₁
      · have h1 : G.Adj (0, 0) (-a, 0) := by
          change G.Adj 0 (-a, 0)
          rw [poeAddGraph_adj_zero_iff, ord_fst (-a) (neg_ne_zero.mpr ha)]; exact hp₁
        have h2 : G.Adj (-a, 0) (a, b) := by
          rw [poeAddGraph_adj]
          refine ⟨fun h ↦ hb (congrArg Prod.snd h).symm, ?_⟩
          have hsum : ((-a, 0) + (a, b) : ZMod p₁ × ZMod p₂) = (0, b) :=
            Prod.ext (neg_add_cancel a) (zero_add b)
          rw [hsum, ord_snd b hb]; exact hp₂
        exact (Adj.reachable h1).trans (Adj.reachable h2)
  exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩

/-- **`Disconnected_Lemma_2` (zero component $C^{(0)}$)** (`POE_GROUP_WISE.tex`, lines 1989–2007):
in `poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))`, the connected component of `0` has support
`{u | p₁ • u.1 = 0 ∧ p₂ • u.2 = 0}`, cardinality `p₁ * p₂`, and is isomorphic to both
`poeAddGraph (ZMod p₁ × ZMod p₂)` and `poeAddGraph (ZMod (p₁ * p₂))`. -/
theorem poeAddGraph_prime_pow_prod_zeroComponent {p₁ p₂ n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    ((poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))).connectedComponentMk 0).supp =
        {u | p₁ • u.1 = 0 ∧ p₂ • u.2 = 0} ∧
      Nat.card ((poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))).connectedComponentMk 0) =
        p₁ * p₂ ∧
      Nonempty (((poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))).connectedComponentMk
        0).toSimpleGraph ≃g poeAddGraph (ZMod p₁ × ZMod p₂)) ∧
      Nonempty (((poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))).connectedComponentMk
        0).toSimpleGraph ≃g poeAddGraph (ZMod (p₁ * p₂))) := by
  have : NeZero p₁ := ⟨hp₁.ne_zero⟩
  have : NeZero p₂ := ⟨hp₂.ne_zero⟩
  let G := poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))
  let S : Set (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂)) := {u | p₁ • u.1 = 0 ∧ p₂ • u.2 = 0}
  have hclosed : ∀ ⦃u v : ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂)⦄, u ∈ S → G.Adj u v → v ∈ S := by
    rintro u v ⟨hu1, hu2⟩ hadj
    rw [poeAddGraph_prime_pow_prod_adj_iff hp₁ hp₂ hne] at hadj
    rcases hadj with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hpv1 : p₁ • (u.1 + v.1) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [h1])
      have hv1 : p₁ • v.1 = 0 := by rwa [nsmul_add, hu1, zero_add] at hpv1
      exact ⟨hv1, by rw [eq_neg_of_add_eq_zero_right h2, smul_neg, hu2, neg_zero]⟩
    · have hpv2 : p₂ • (u.2 + v.2) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [h2])
      have hv2 : p₂ • v.2 = 0 := by rwa [nsmul_add, hu2, zero_add] at hpv2
      exact ⟨by rw [eq_neg_of_add_eq_zero_right h1, smul_neg, hu1, neg_zero], hv2⟩
  let φ : ZMod p₁ × ZMod p₂ →+ ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂) :=
    (primeSubgroupHom hn₁).prodMap (primeSubgroupHom hn₂)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    exact Prod.ext
      (primeSubgroupHom_injective hp₁ hn₁ (congrArg Prod.fst heq))
      (primeSubgroupHom_injective hp₂ hn₂ (congrArg Prod.snd heq))
  have hφ_range : ∀ x : ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂), (∃ u, φ u = x) ↔ x ∈ S := fun x ↦ by
    constructor
    · rintro ⟨⟨a, b⟩, rfl⟩
      exact ⟨(prime_nsmul_eq_zero_iff_exists_hom hp₁ hn₁ _).mpr ⟨a, rfl⟩,
        (prime_nsmul_eq_zero_iff_exists_hom hp₂ hn₂ _).mpr ⟨b, rfl⟩⟩
    · rintro ⟨hx1, hx2⟩
      obtain ⟨a, ha⟩ := (prime_nsmul_eq_zero_iff_exists_hom hp₁ hn₁ x.1).mp hx1
      obtain ⟨b, hb⟩ := (prime_nsmul_eq_zero_iff_exists_hom hp₂ hn₂ x.2).mp hx2
      exact ⟨(a, b), Prod.ext ha hb⟩
  let eInd : poeAddGraph (ZMod p₁ × ZMod p₂) ≃g G.induce S :=
    { toEquiv := Equiv.ofBijective (fun u ↦ ⟨φ u, (hφ_range (φ u)).mp ⟨u, rfl⟩⟩)
        ⟨fun _ _ h ↦ hφ_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
          obtain ⟨u, hu⟩ := (hφ_range y).mpr hy
          exact ⟨u, Subtype.ext hu⟩⟩
      map_rel_iff' := fun {u v} ↦ by
        change G.Adj (φ u) (φ v) ↔ (poeAddGraph (ZMod p₁ × ZMod p₂)).Adj u v
        rw [poeAddGraph_adj, poeAddGraph_adj, hφ_inj.ne_iff, ← map_add,
          addOrderOf_injective φ hφ_inj (u + v)] }
  have hconn : (G.induce S).Connected := by
    have h0 := poeAddGraph_zmod_prime_prod_connected hp₁ hp₂
    exact
      { preconnected := fun a b ↦ by
          have hr := (h0.preconnected (eInd.symm a) (eInd.symm b)).map eInd.toHom
          simpa using hr
        nonempty := ⟨⟨0, by simp [S]⟩⟩ }
  have h0S : (0 : ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂)) ∈ S := ⟨by simp, by simp⟩
  have hisoProd : (G.connectedComponentMk 0).toSimpleGraph ≃g poeAddGraph (ZMod p₁ × ZMod p₂) :=
    (connectedComponentToSimpleGraphIsoOfClosed hconn hclosed h0S).trans eInd.symm
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr hne
  have hisoZMod : (G.connectedComponentMk 0).toSimpleGraph ≃g poeAddGraph (ZMod (p₁ * p₂)) :=
    hisoProd.trans (poeAddGraphZModProdIso hcop).symm
  have hcard : Nat.card (G.connectedComponentMk 0) = p₁ * p₂ := by
    rw [Nat.card_congr hisoProd.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  exact ⟨connectedComponent_supp_eq_of_closed hconn hclosed h0S, hcard, ⟨hisoProd⟩, ⟨hisoZMod⟩⟩

/-- Connectedness characterization for `poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))`:
connected iff `n₁ = 1 ∧ n₂ = 1`. -/
theorem poeAddGraph_prime_pow_prod_connected_iff {p₁ p₂ n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    (poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))).Connected ↔ n₁ = 1 ∧ n₂ = 1 := by
  let G := poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))
  have hzero := poeAddGraph_prime_pow_prod_zeroComponent hp₁ hp₂ hne hn₁ hn₂
  constructor
  · intro hconn
    have h1 : n₁ = 1 := by
      by_contra hne1
      have hge : 2 ≤ n₁ := by omega
      have hmem : ((1 : ZMod (p₁ ^ n₁)), (0 : ZMod (p₂ ^ n₂))) ∈
          (G.connectedComponentMk 0).supp :=
        (ConnectedComponent.mem_supp_iff _ _).mpr
          (ConnectedComponent.sound (hconn 0 _).symm)
      rw [hzero.1] at hmem
      have hz : ((p₁ : ℕ) : ZMod (p₁ ^ n₁)) = 0 := by simpa [nsmul_eq_mul] using hmem.1
      rw [ZMod.natCast_eq_zero_iff] at hz
      have hle : p₁ ^ n₁ ≤ p₁ := Nat.le_of_dvd hp₁.pos hz
      have hpow : p₁ ^ 2 ≤ p₁ ^ n₁ := Nat.pow_le_pow_right hp₁.pos hge
      have hp1_gt : 1 < p₁ := hp₁.one_lt
      nlinarith
    have h2 : n₂ = 1 := by
      by_contra hne2
      have hge : 2 ≤ n₂ := by omega
      have hmem : ((0 : ZMod (p₁ ^ n₁)), (1 : ZMod (p₂ ^ n₂))) ∈
          (G.connectedComponentMk 0).supp :=
        (ConnectedComponent.mem_supp_iff _ _).mpr
          (ConnectedComponent.sound (hconn 0 _).symm)
      rw [hzero.1] at hmem
      have hz : ((p₂ : ℕ) : ZMod (p₂ ^ n₂)) = 0 := by simpa [nsmul_eq_mul] using hmem.2
      rw [ZMod.natCast_eq_zero_iff] at hz
      have hle : p₂ ^ n₂ ≤ p₂ := Nat.le_of_dvd hp₂.pos hz
      have hpow : p₂ ^ 2 ≤ p₂ ^ n₂ := Nat.pow_le_pow_right hp₂.pos hge
      have hp2_gt : 1 < p₂ := hp₂.one_lt
      nlinarith
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    suffices ∀ a b : ℕ, a = p₁ → b = p₂ → (poeAddGraph (ZMod a × ZMod b)).Connected from
      this (p₁ ^ 1) (p₂ ^ 1) (pow_one p₁) (pow_one p₂)
    rintro _ _ rfl rfl
    exact poeAddGraph_zmod_prime_prod_connected hp₁ hp₂

/-- **`Disconnected_Lemma_2` (product form)** (`POE_GROUP_WISE.tex`, lines 1989–1991):
`poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))` is disconnected whenever `2 ≤ n₁ ∨ 2 ≤ n₂`. -/
theorem poeAddGraph_prime_pow_prod_not_connected {p₁ p₂ n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hgt : 2 ≤ n₁ ∨ 2 ≤ n₂) :
    ¬ (poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))).Connected := by
  rw [poeAddGraph_prime_pow_prod_connected_iff hp₁ hp₂ hne hn₁ hn₂]
  omega

/-- **`Disconnected_Lemma_2` (cyclic form)** (`POE_GROUP_WISE.tex`, lines 1989–1991):
`poeAddGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂))` is disconnected whenever `2 ≤ n₁ ∨ 2 ≤ n₂`. -/
theorem poeAddGraph_prime_pow_mul_not_connected {p₁ p₂ n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hgt : 2 ≤ n₁ ∨ 2 ≤ n₂) :
    ¬ (poeAddGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂))).Connected := by
  intro hconn
  have e := poeAddGraphZModProdIso (coprime_prime_pow_of_ne hp₁ hp₂ hne n₁ n₂)
  exact poeAddGraph_prime_pow_prod_not_connected hp₁ hp₂ hne hn₁ hn₂ hgt
    ⟨fun x y ↦ by simpa using (hconn.preconnected (e.symm x) (e.symm y)).map e.toHom⟩

/-- **`Disconnected_Lemma_2` (cyclic zero component)**: in `poeAddGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂))`,
the connected component of `0` has cardinality `p₁ * p₂` and is isomorphic to
`poeAddGraph (ZMod (p₁ * p₂))`. -/
theorem poeAddGraph_prime_pow_mul_zeroComponent {p₁ p₂ n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    Nat.card ((poeAddGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂))).connectedComponentMk 0) = p₁ * p₂ ∧
      Nonempty (((poeAddGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂))).connectedComponentMk
        0).toSimpleGraph ≃g poeAddGraph (ZMod (p₁ * p₂))) := by
  let hcop := coprime_prime_pow_of_ne hp₁ hp₂ hne n₁ n₂
  let eG := poeAddGraphZModProdIso hcop
  let H := poeAddGraph (ZMod (p₁ ^ n₁ * p₂ ^ n₂))
  let G := poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))
  have he0 : eG 0 = 0 := poeAddGraphZModProdIso_zero hcop
  have hs0 : eG.symm 0 = 0 := poeAddGraphZModProdIso_symm_zero hcop
  let iso0 : (H.connectedComponentMk 0).toSimpleGraph ≃g
      (G.connectedComponentMk 0).toSimpleGraph :=
    { toEquiv :=
        { toFun := fun ⟨u, hu⟩ ↦ ⟨eG u, by
            change u ∈ (H.connectedComponentMk 0).supp at hu
            change eG u ∈ (G.connectedComponentMk 0).supp
            rw [ConnectedComponent.mem_supp_iff] at hu ⊢
            have hu' := congrArg (ConnectedComponent.map eG.toHom) hu
            rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk] at hu'
            exact hu'.trans (congrArg G.connectedComponentMk he0)⟩
          invFun := fun ⟨v, hv⟩ ↦ ⟨eG.symm v, by
            change v ∈ (G.connectedComponentMk 0).supp at hv
            change eG.symm v ∈ (H.connectedComponentMk 0).supp
            rw [ConnectedComponent.mem_supp_iff] at hv ⊢
            have hv' := congrArg (ConnectedComponent.map eG.symm.toHom) hv
            rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk] at hv'
            exact hv'.trans (congrArg H.connectedComponentMk hs0)⟩
          left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (eG.left_inv u)
          right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (eG.right_inv v) }
      map_rel_iff' := fun {u v} ↦ by
        change G.Adj (eG u.1) (eG v.1) ↔ H.Adj u.1 v.1
        exact eG.map_rel_iff }
  have hzero := poeAddGraph_prime_pow_prod_zeroComponent hp₁ hp₂ hne hn₁ hn₂
  obtain ⟨hiso⟩ := hzero.2.2.2
  exact ⟨by rw [Nat.card_congr iso0.toEquiv, hzero.2.1], ⟨iso0.trans hiso⟩⟩

end DisconnectedAndZeroComponent

/-! ### 3. Neighbor Order Lemmas (`adjacency_lemma_3`, `adjacency_4`, `same_order_lemma_3`) -/

section NeighborOrderLemmas

private lemma addOrderOf_eq_of_p_edge_zmod {p n k : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    {x y : ZMod (p ^ n)} (hx : addOrderOf x = p ^ k) (hxy : addOrderOf (x + y) = p) :
    addOrderOf y = p ^ k := by
  have hy_eq : y = -x + (x + y) := by ring
  rw [hy_eq]
  have hlcm := addOrderOf_add_eq_lcm_of_prime_pow_ne (AddCommute.all (-x) (x + y)) hp
    (by simpa using hx) (by simpa using hxy) (by omega : k ≠ 1)
  rw [hlcm, addOrderOf_neg, hx, hxy,
    Nat.lcm_eq_left (by simpa using Nat.pow_dvd_pow p (by omega : 1 ≤ k))]

/-- **`\label{adjacency_lemma_3}` (`p₁ ^ k₁` case)** (`POE_GROUP_WISE.tex`, lines 2009–2011):
any neighbor of an element of order `p₁ ^ k₁` (`2 ≤ k₁`) in
`poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))` has order `p₁ ^ k₁` or `p₁ ^ k₁ * p₂`. -/
theorem poeAddGraph_prime_pow_prod_adj_of_order_fst_pow {p₁ p₂ n₁ n₂ k₁ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (hk₁ : 2 ≤ k₁)
    {x y : ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂)} (hx : addOrderOf x = p₁ ^ k₁)
    (hadj : (poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))).Adj x y) :
    addOrderOf y = p₁ ^ k₁ ∨ addOrderOf y = p₁ ^ k₁ * p₂ := by
  have hx' := (addOrderOf_prod_eq_prime_pow_mul_iff (k₁ := k₁) (k₂ := 0) hp₁ hp₂ hne x).mp
    (by simpa using hx)
  rcases hx' with ⟨hx1, hx2⟩
  rw [pow_zero, AddMonoid.addOrderOf_eq_one_iff] at hx2
  rw [poeAddGraph_prime_pow_prod_adj_iff hp₁ hp₂ hne] at hadj
  rcases hadj with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hy1 := addOrderOf_eq_of_p_edge_zmod hp₁ hk₁ hx1 h1
    have hy2 : y.2 = 0 := by rw [hx2, zero_add] at h2; exact h2
    refine Or.inl ?_
    have hord := (addOrderOf_prod_eq_prime_pow_mul_iff (k₁ := k₁) (k₂ := 0) hp₁ hp₂ hne y).mpr
      ⟨hy1, by simp [hy2]⟩
    simpa using hord
  · have hy1 : y.1 = -x.1 := eq_neg_of_add_eq_zero_right h1
    have hy2 : addOrderOf y.2 = p₂ := by simpa [hx2] using h2
    refine Or.inr ?_
    have hord := (addOrderOf_prod_eq_prime_pow_mul_iff (k₁ := k₁) (k₂ := 1) hp₁ hp₂ hne y).mpr
      ⟨by rw [hy1, addOrderOf_neg]; exact hx1, by simpa using hy2⟩
    simpa using hord

/-- **`\label{adjacency_4}` (`p₁ ^ k₁ * p₂` case)** (`POE_GROUP_WISE.tex`, lines 2044–2046):
any neighbor of an element of order `p₁ ^ k₁ * p₂` (`2 ≤ k₁`) in
`poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))` has order `p₁ ^ k₁` or `p₁ ^ k₁ * p₂`. -/
theorem poeAddGraph_prime_pow_prod_adj_of_order_fst_pow_mul_snd {p₁ p₂ n₁ n₂ k₁ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (hk₁ : 2 ≤ k₁)
    {x y : ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂)} (hx : addOrderOf x = p₁ ^ k₁ * p₂)
    (hadj : (poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))).Adj x y) :
    addOrderOf y = p₁ ^ k₁ ∨ addOrderOf y = p₁ ^ k₁ * p₂ := by
  have hx' := (addOrderOf_prod_eq_prime_pow_mul_iff (k₁ := k₁) (k₂ := 1) hp₁ hp₂ hne x).mp
    (by simpa using hx)
  rcases hx' with ⟨hx1, hx2⟩
  rw [pow_one] at hx2
  rw [poeAddGraph_prime_pow_prod_adj_iff hp₁ hp₂ hne] at hadj
  rcases hadj with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hy1 := addOrderOf_eq_of_p_edge_zmod hp₁ hk₁ hx1 h1
    have hy2 : y.2 = -x.2 := eq_neg_of_add_eq_zero_right h2
    refine Or.inr ?_
    have hord := (addOrderOf_prod_eq_prime_pow_mul_iff (k₁ := k₁) (k₂ := 1) hp₁ hp₂ hne y).mpr
      ⟨hy1, by rw [hy2, addOrderOf_neg]; simpa using hx2⟩
    simpa using hord
  · have hy1 : y.1 = -x.1 := eq_neg_of_add_eq_zero_right h1
    have hpy : p₂ • y.2 = 0 := by
      have hpx2 : p₂ • x.2 = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hx2])
      have hp_sum : p₂ • (x.2 + y.2) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [h2])
      rwa [nsmul_add, hpx2, zero_add] at hp_sum
    have hdvd : addOrderOf y.2 ∣ p₂ := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpy
    rcases hp₂.eq_one_or_self_of_dvd _ hdvd with h1' | hp'
    · refine Or.inl ?_
      have hord := (addOrderOf_prod_eq_prime_pow_mul_iff (k₁ := k₁) (k₂ := 0) hp₁ hp₂ hne y).mpr
        ⟨by rw [hy1, addOrderOf_neg]; exact hx1, by simpa using h1'⟩
      simpa using hord
    · refine Or.inr ?_
      have hord := (addOrderOf_prod_eq_prime_pow_mul_iff (k₁ := k₁) (k₂ := 1) hp₁ hp₂ hne y).mpr
        ⟨by rw [hy1, addOrderOf_neg]; exact hx1, by simpa using hp'⟩
      simpa using hord

/-- **`\label{adjacency_lemma_3}` (`p₂ ^ k₂` case)** (`POE_GROUP_WISE.tex`, lines 2009–2011):
any neighbor of an element of order `p₂ ^ k₂` (`2 ≤ k₂`) in
`poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))` has order `p₂ ^ k₂` or `p₁ * p₂ ^ k₂`. -/
theorem poeAddGraph_prime_pow_prod_adj_of_order_snd_pow {p₁ p₂ n₁ n₂ k₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (hk₂ : 2 ≤ k₂)
    {x y : ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂)} (hx : addOrderOf x = p₂ ^ k₂)
    (hadj : (poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))).Adj x y) :
    addOrderOf y = p₂ ^ k₂ ∨ addOrderOf y = p₁ * p₂ ^ k₂ := by
  let eAdd : ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂) ≃+ ZMod (p₂ ^ n₂) × ZMod (p₁ ^ n₁) :=
    AddEquiv.prodComm
  let e := poeAddGraphIsoOfAddEquiv eAdd
  have hord : ∀ z : ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂), addOrderOf (e z) = addOrderOf z := fun z ↦ by
    rw [poeAddGraphIsoOfAddEquiv_apply]; exact eAdd.addOrderOf_eq z
  have hres := poeAddGraph_prime_pow_prod_adj_of_order_fst_pow hp₂ hp₁ hne.symm hk₂
    (x := e x) (y := e y) ((hord x).trans hx) (e.map_rel_iff.mpr hadj)
  rw [hord y, mul_comm (p₂ ^ k₂) p₁] at hres
  exact hres

/-- **`\label{adjacency_4}` (`p₁ * p₂ ^ k₂` case)** (`POE_GROUP_WISE.tex`, lines 2044–2046):
any neighbor of an element of order `p₁ * p₂ ^ k₂` (`2 ≤ k₂`) in
`poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))` has order `p₂ ^ k₂` or `p₁ * p₂ ^ k₂`. -/
theorem poeAddGraph_prime_pow_prod_adj_of_order_fst_mul_snd_pow {p₁ p₂ n₁ n₂ k₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (hk₂ : 2 ≤ k₂)
    {x y : ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂)} (hx : addOrderOf x = p₁ * p₂ ^ k₂)
    (hadj : (poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))).Adj x y) :
    addOrderOf y = p₂ ^ k₂ ∨ addOrderOf y = p₁ * p₂ ^ k₂ := by
  let eAdd : ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂) ≃+ ZMod (p₂ ^ n₂) × ZMod (p₁ ^ n₁) :=
    AddEquiv.prodComm
  let e := poeAddGraphIsoOfAddEquiv eAdd
  have hord : ∀ z : ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂), addOrderOf (e z) = addOrderOf z := fun z ↦ by
    rw [poeAddGraphIsoOfAddEquiv_apply]; exact eAdd.addOrderOf_eq z
  have hres := poeAddGraph_prime_pow_prod_adj_of_order_fst_pow_mul_snd hp₂ hp₁ hne.symm hk₂
    (x := e x) (y := e y) ((hord x).trans (hx.trans (mul_comm p₁ (p₂ ^ k₂))))
    (e.map_rel_iff.mpr hadj)
  rw [hord y, mul_comm (p₂ ^ k₂) p₁] at hres
  exact hres

/-- **`\label{same_order_lemma_3}`** (`POE_GROUP_WISE.tex`, lines 2115–2117):
for `2 ≤ k₁` and `2 ≤ k₂`, any neighbor of an element of order `p₁ ^ k₁ * p₂ ^ k₂` in
`poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))` also has order `p₁ ^ k₁ * p₂ ^ k₂`. -/
theorem poeAddGraph_prime_pow_prod_adj_of_order_prod_pow {p₁ p₂ n₁ n₂ k₁ k₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (hk₁ : 2 ≤ k₁) (hk₂ : 2 ≤ k₂)
    {x y : ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂)} (hx : addOrderOf x = p₁ ^ k₁ * p₂ ^ k₂)
    (hadj : (poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))).Adj x y) :
    addOrderOf y = p₁ ^ k₁ * p₂ ^ k₂ := by
  have hx' := (addOrderOf_prod_eq_prime_pow_mul_iff (k₁ := k₁) (k₂ := k₂) hp₁ hp₂ hne x).mp hx
  rcases hx' with ⟨hx1, hx2⟩
  rw [poeAddGraph_prime_pow_prod_adj_iff hp₁ hp₂ hne] at hadj
  rcases hadj with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hy1 := addOrderOf_eq_of_p_edge_zmod hp₁ hk₁ hx1 h1
    have hy2 : y.2 = -x.2 := eq_neg_of_add_eq_zero_right h2
    exact (addOrderOf_prod_eq_prime_pow_mul_iff (k₁ := k₁) (k₂ := k₂) hp₁ hp₂ hne y).mpr
      ⟨hy1, by rw [hy2, addOrderOf_neg]; exact hx2⟩
  · have hy1 : y.1 = -x.1 := eq_neg_of_add_eq_zero_right h1
    have hy2 := addOrderOf_eq_of_p_edge_zmod hp₂ hk₂ hx2 h2
    exact (addOrderOf_prod_eq_prime_pow_mul_iff (k₁ := k₁) (k₂ := k₂) hp₁ hp₂ hne y).mpr
      ⟨by rw [hy1, addOrderOf_neg]; exact hx1, hy2⟩

end NeighborOrderLemmas

/-! ### 4. Degree Outside $C^{(0)}$ -/

section DegreeOutsideZero

private lemma odd_prime_two_nsmul_eq_zero_iff {p n : ℕ} (hp : p.Prime) (hp_gt : 2 < p)
    (y : ZMod (p ^ n)) : 2 • y = 0 ↔ y = 0 := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ by simp [hy]⟩
  obtain ⟨b, _, hb⟩ := exists_addOrderOf_prime_pow_zmod hp y
  have hdvd : p ^ b ∣ 2 := hb ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hy
  rcases Nat.eq_zero_or_pos b with rfl | hpos
  · exact AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hb)
  · have := Nat.le_of_dvd (by decide) ((dvd_pow_self p hpos.ne').trans hdvd)
    omega

private lemma odd_prime_nsmul_two_nsmul_eq_zero_iff {p n : ℕ} (hp : p.Prime) (hp_gt : 2 < p)
    (y : ZMod (p ^ n)) : p • (2 • y) = 0 ↔ p • y = 0 := by
  rw [nsmul_left_comm]
  exact odd_prime_two_nsmul_eq_zero_iff hp hp_gt (p • y)

/-- For distinct odd primes `p₁ ≠ p₂`, `1 ≤ n₁`, `1 ≤ n₂`, every vertex `u` outside the zero
component (`¬ (p₁ • u.1 = 0 ∧ p₂ • u.2 = 0)`) has exact degree `p₁ + p₂ - 2` in
`poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))`. -/
theorem poeAddGraph_prime_pow_prod_degree_eq {p₁ p₂ n₁ n₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp1_gt : 2 < p₁) (hp2_gt : 2 < p₂)
    [NeZero p₁] [NeZero p₂] (hne : p₁ ≠ p₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {u : ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂)} (hnot0 : ¬ (p₁ • u.1 = 0 ∧ p₂ • u.2 = 0)) :
    (poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))).degree u = p₁ + p₂ - 2 := by
  classical
  let G := poeAddGraph (ZMod (p₁ ^ n₁) × ZMod (p₂ ^ n₂))
  let W₁ := Finset.univ.filter fun w : ZMod (p₁ ^ n₁) ↦ addOrderOf w = p₁
  let W₂ := Finset.univ.filter fun w : ZMod (p₂ ^ n₂) ↦ addOrderOf w = p₂
  have hW₁_card : W₁.card = p₁ - 1 := by
    have hdvd : p₁ ∣ p₁ ^ n₁ := by simpa using Nat.pow_dvd_pow p₁ hn₁
    dsimp [W₁]
    rw [card_filter_addOrderOf_zmod_eq_totient hdvd, Nat.totient_prime hp₁]
  have hW₂_card : W₂.card = p₂ - 1 := by
    have hdvd : p₂ ∣ p₂ ^ n₂ := by simpa using Nat.pow_dvd_pow p₂ hn₂
    dsimp [W₂]
    rw [card_filter_addOrderOf_zmod_eq_totient hdvd, Nat.totient_prime hp₂]
  have hne1 : ∀ w ∈ W₁, (w - u.1, -u.2) ≠ u := fun w hw h ↦ by
    have hw_ord : addOrderOf w = p₁ := (Finset.mem_filter.mp hw).2
    have h2u1 : 2 • u.1 = w := by
      rw [two_nsmul]; exact eq_sub_iff_add_eq.mp (congrArg Prod.fst h).symm
    have h2u2 : 2 • u.2 = 0 := by
      rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp (congrArg Prod.snd h).symm
    have hp1u1 : p₁ • u.1 = 0 := (odd_prime_nsmul_two_nsmul_eq_zero_iff hp₁ hp1_gt u.1).mp
      (by rw [h2u1]; exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hw_ord]))
    have hp2u2 : p₂ • u.2 = 0 := by
      rw [(odd_prime_two_nsmul_eq_zero_iff hp₂ hp2_gt u.2).mp h2u2, smul_zero]
    exact hnot0 ⟨hp1u1, hp2u2⟩
  have hne2 : ∀ w ∈ W₂, (-u.1, w - u.2) ≠ u := fun w hw h ↦ by
    have hw_ord : addOrderOf w = p₂ := (Finset.mem_filter.mp hw).2
    have h2u1 : 2 • u.1 = 0 := by
      rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp (congrArg Prod.fst h).symm
    have h2u2 : 2 • u.2 = w := by
      rw [two_nsmul]; exact eq_sub_iff_add_eq.mp (congrArg Prod.snd h).symm
    have hp1u1 : p₁ • u.1 = 0 := by
      rw [(odd_prime_two_nsmul_eq_zero_iff hp₁ hp1_gt u.1).mp h2u1, smul_zero]
    have hp2u2 : p₂ • u.2 = 0 := (odd_prime_nsmul_two_nsmul_eq_zero_iff hp₂ hp2_gt u.2).mp
      (by rw [h2u2]; exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hw_ord]))
    exact hnot0 ⟨hp1u1, hp2u2⟩
  have hnbr : G.neighborFinset u =
      (W₁.image fun w ↦ (w - u.1, -u.2)) ∪ (W₂.image fun w ↦ (-u.1, w - u.2)) := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image, Finset.mem_image,
      poeAddGraph_prime_pow_prod_adj_iff hp₁ hp₂ hne]
    constructor
    · rintro ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · left
        refine ⟨u.1 + v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, ?_⟩
        exact Prod.ext (by ring) (eq_neg_of_add_eq_zero_right h2).symm
      · right
        refine ⟨u.2 + v.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, ?_⟩
        exact Prod.ext (eq_neg_of_add_eq_zero_right h1).symm (by ring)
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact ⟨(hne1 w hw).symm, Or.inl ⟨by simpa using (Finset.mem_filter.mp hw).2, by simp⟩⟩
      · exact ⟨(hne2 w hw).symm, Or.inr ⟨by simp, by simpa using (Finset.mem_filter.mp hw).2⟩⟩
  have hdisj : Disjoint
      (W₁.image fun w ↦ (w - u.1, -u.2)) (W₂.image fun w ↦ (-u.1, w - u.2)) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases Finset.mem_image.mp hv1 with ⟨w₁, hw₁, rfl⟩
    rcases Finset.mem_image.mp hv2 with ⟨w₂, _, heq⟩
    have hw1_ord : addOrderOf w₁ = p₁ := (Finset.mem_filter.mp hw₁).2
    have hw1_0 : w₁ = 0 := by
      have hfst : w₁ - u.1 = -u.1 := congrArg Prod.fst heq.symm
      have hadd : w₁ + (-u.1) = 0 + (-u.1) := by rwa [← sub_eq_add_neg, zero_add]
      exact add_right_cancel hadd
    rw [hw1_0, addOrderOf_zero] at hw1_ord
    omega
  have hinj1 : Function.Injective (fun w : ZMod (p₁ ^ n₁) ↦ (w - u.1, -u.2)) :=
    fun _ _ h ↦ sub_left_inj.mp (congrArg Prod.fst h)
  have hinj2 : Function.Injective (fun w : ZMod (p₂ ^ n₂) ↦ (-u.1, w - u.2)) :=
    fun _ _ h ↦ sub_left_inj.mp (congrArg Prod.snd h)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr,
    Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ hinj1,
    Finset.card_image_of_injective _ hinj2, hW₁_card, hW₂_card]
  omega

end DegreeOutsideZero

end Papers.arxiv_2603_19669
