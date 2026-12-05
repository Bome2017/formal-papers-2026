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
# Mixed Even Groups $\Gamma(\mathbb{Z}_{2^{n_1} p_2^{n_2}})$: Basics and $C^{(0)}, C^{(1)}, C^{(2)}$

Formalization of the first half of Section 7 ($k = 2$) of `arXiv:2603.19669v1` (*Structural and
Spectral Properties of Prime Order Element Graph of Finite Abelian Groups*) for
`poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))` and `poeAddGraph (ZMod (2 ^ n₁ * p₂ ^ n₂))`
(`p₂` an odd prime, `1 ≤ n₁`, `1 ≤ n₂`):

1. **Adjacency & orders**: characterization of `Adj`, `IsAddPEdge 2`, and `IsAddPEdge p₂` in
   `ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)`, and order splitting for products `2 ^ k₁ * p₂ ^ k₂`.
2. **Disconnection & zero component**: connectedness iff
   `n₁ = 1 ∧ n₂ = 1`, disconnectedness whenever `2 ≤ n₁ ∨ 2 ≤ n₂`, and isomorphism of the
   `0`-component with `poeAddGraph (ZMod (2 * p₂))` of cardinality `2 * p₂`.
3. **Order-`4` and order-`4 * p₂` component $C^{(1)}$** (`2 ≤ n₁`): reachability of `x` and
   `-x`, neighbor order bounds, and uniqueness of the `2 * p₂`-element component of orders `4` and
   `4 * p₂`.
4. **Universal degree lemma & order-`2 ^ k₁` components $C^{(2)}$**: exact degree `p₂` outside
$C^{(0)} \cup C^{(1)}$ and full structure of
   components containing elements of order `2 ^ k₁` (`3 ≤ k₁`).

## Source correspondence

- `POE_GROUP_WISE.tex`, Section 7, lines 1392–1497.
-/

public section

namespace Papers.arxiv_2603_19669

open SimpleGraph
open scoped Papers.arxiv_2603_19669

/-! ### 1. Product Orders and Adjacency Characterization -/

section ProductOrdersAndAdj

/-- For an odd prime `p₂`, `2 ^ n₁` and `p₂ ^ n₂` are coprime. -/
theorem coprime_two_pow_prime_pow {p₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂)
    (n₁ n₂ : ℕ) : Nat.Coprime (2 ^ n₁) (p₂ ^ n₂) := by
  refine Nat.Coprime.pow n₁ n₂ ?_
  exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr fun h ↦ by
    have := (hp₂.eq_one_or_self_of_dvd 2 h).resolve_left (by decide)
    omega

/-- Additive order of `(x₁, x₂) : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)` equals `addOrderOf x₁ *
addOrderOf x₂`. -/
theorem addOrderOf_two_pow_prod_prime_pow_eq_mul {p₂ n₁ n₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂)
    (x : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)) :
    addOrderOf x = addOrderOf x.1 * addOrderOf x.2 := by
  have h1 : addOrderOf x.1 ∣ 2 ^ n₁ := by
    simpa [Nat.card_zmod] using addOrderOf_dvd_natCard x.1
  have h2 : addOrderOf x.2 ∣ p₂ ^ n₂ := by
    simpa [Nat.card_zmod] using addOrderOf_dvd_natCard x.2
  have hcop : Nat.Coprime (addOrderOf x.1) (addOrderOf x.2) :=
    (coprime_two_pow_prime_pow hp₂ hp2 n₁ n₂).coprime_dvd_left h1 |>.coprime_dvd_right h2
  have hpos1 : 0 < addOrderOf x.1 := Nat.pos_of_dvd_of_pos h1 (pow_pos two_pos n₁)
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
  have hmul : addOrderOf x.1 * addOrderOf x.2 ∣ m := hcop.mul_dvd_of_dvd_of_dvd hm1 hm2
  have hle := Nat.le_of_dvd hm_pos hmul
  omega

/-- Every element `x : ZMod (2 ^ n₁)` has order `2 ^ a` for some `a ≤ n₁`. -/
theorem exists_addOrderOf_two_pow {n₁ : ℕ} (x : ZMod (2 ^ n₁)) :
    ∃ a ≤ n₁, addOrderOf x = 2 ^ a := by
  have hd : addOrderOf x ∣ 2 ^ n₁ := by
    simpa [Nat.card_zmod] using addOrderOf_dvd_natCard x
  exact (Nat.dvd_prime_pow Nat.prime_two).mp hd

/-- Every element `x : ZMod (p₂ ^ n₂)` (`p₂` prime) has order `p₂ ^ b` for some `b ≤ n₂`. -/
theorem exists_addOrderOf_prime_pow {p₂ n₂ : ℕ} (hp₂ : p₂.Prime) (x : ZMod (p₂ ^ n₂)) :
    ∃ b ≤ n₂, addOrderOf x = p₂ ^ b := by
  have hd : addOrderOf x ∣ p₂ ^ n₂ := by
    simpa [Nat.card_zmod] using addOrderOf_dvd_natCard x
  exact (Nat.dvd_prime_pow hp₂).mp hd

/-- Splitting of `addOrderOf x = 2 ^ k₁ * p₂ ^ k₂` into coordinate orders in
`ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)`. -/
theorem addOrderOf_prod_eq_two_pow_mul_prime_pow_iff {p₂ n₁ n₂ k₁ k₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) (x : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)) :
    addOrderOf x = 2 ^ k₁ * p₂ ^ k₂ ↔
      addOrderOf x.1 = 2 ^ k₁ ∧ addOrderOf x.2 = p₂ ^ k₂ := by
  constructor
  · intro hx
    rw [addOrderOf_two_pow_prod_prime_pow_eq_mul hp₂ hp2] at hx
    obtain ⟨a, _, ha⟩ := exists_addOrderOf_two_pow x.1
    obtain ⟨b, _, hb⟩ := exists_addOrderOf_prime_pow hp₂ x.2
    rw [ha, hb] at hx
    have hcop_ak : Nat.Coprime (2 ^ a) (p₂ ^ k₂) := coprime_two_pow_prime_pow hp₂ hp2 a k₂
    have hcop_kb : Nat.Coprime (2 ^ k₁) (p₂ ^ b) := coprime_two_pow_prime_pow hp₂ hp2 k₁ b
    have hd1 : 2 ^ a ∣ 2 ^ k₁ := hcop_ak.dvd_of_dvd_mul_right ⟨p₂ ^ b, hx.symm⟩
    have hd2 : 2 ^ k₁ ∣ 2 ^ a := hcop_kb.dvd_of_dvd_mul_right ⟨p₂ ^ k₂, hx⟩
    have h2 : 2 ^ a = 2 ^ k₁ := Nat.dvd_antisymm hd1 hd2
    rw [h2] at hx
    have hp : p₂ ^ b = p₂ ^ k₂ := Nat.mul_left_cancel (pow_pos two_pos k₁) hx
    exact ⟨ha.trans h2, hb.trans hp⟩
  · rintro ⟨h1, h2⟩
    rw [addOrderOf_two_pow_prod_prime_pow_eq_mul hp₂ hp2, h1, h2]

/-- In `ZMod (p₂ ^ n₂)` (`p₂` odd prime), `2 • y = 0` iff `y = 0`. -/
theorem odd_prime_two_nsmul_eq_zero_iff {p₂ n₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂)
    (y : ZMod (p₂ ^ n₂)) : 2 • y = 0 ↔ y = 0 := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ by simp [hy]⟩
  obtain ⟨b, _, hb⟩ := exists_addOrderOf_prime_pow hp₂ y
  have hdvd : p₂ ^ b ∣ 2 := hb ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hy
  rcases Nat.eq_zero_or_pos b with rfl | hpos
  · exact AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hb)
  · have := Nat.le_of_dvd (by decide) ((dvd_pow_self p₂ hpos.ne').trans hdvd)
    omega

/-- In `ZMod (p₂ ^ n₂)` (`p₂` odd prime), `p₂ • (2 • y) = 0` iff `p₂ • y = 0`. -/
theorem odd_prime_nsmul_two_nsmul_eq_zero_iff {p₂ n₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂)
    (y : ZMod (p₂ ^ n₂)) : p₂ • (2 • y) = 0 ↔ p₂ • y = 0 := by
  rw [nsmul_left_comm]
  exact odd_prime_two_nsmul_eq_zero_iff hp₂ hp2 (p₂ • y)

/-- Doubling an element of odd prime order `p₂` in `ZMod (p₂ ^ n₂)` preserves order `p₂`. -/
theorem addOrderOf_two_nsmul_of_prime {p₂ n₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂)
    {y : ZMod (p₂ ^ n₂)} (hy : addOrderOf y = p₂) : addOrderOf (2 • y) = p₂ := by
  rw [addOrderOf_eq_prime_iff_zmod hp₂] at hy ⊢
  refine ⟨fun h0 ↦ hy.1 ((odd_prime_two_nsmul_eq_zero_iff hp₂ hp2 y).mp h0), ?_⟩
  rw [nsmul_left_comm, hy.2, nsmul_zero]

private lemma prime_pow_nsmul_cancel_prime {p₂ n₂ : ℕ} (hp₂ : p₂.Prime) (hn₂ : 1 ≤ n₂)
    {y : ZMod (p₂ ^ n₂)} (hy : p₂ • y = 0) :
    ∃ q : ZMod p₂, (q.val : ZMod (p₂ ^ n₂)) * ((p₂ ^ (n₂ - 1) : ℕ) : ZMod (p₂ ^ n₂)) = y := by
  have : NeZero (p₂ ^ n₂) := ⟨pow_ne_zero n₂ hp₂.ne_zero⟩
  have hdvd : p₂ ^ n₂ ∣ p₂ * y.val := by
    have hz : ((p₂ * y.val : ℕ) : ZMod (p₂ ^ n₂)) = 0 := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
      exact hy
    exact (ZMod.natCast_eq_zero_iff (p₂ * y.val) (p₂ ^ n₂)).mp hz
  have hdvd' : p₂ ^ (n₂ - 1) ∣ y.val := by
    have hdvd2 : p₂ * p₂ ^ (n₂ - 1) ∣ p₂ * y.val := by
      rwa [← pow_succ', Nat.sub_add_cancel hn₂]
    exact Nat.dvd_of_mul_dvd_mul_left hp₂.pos hdvd2
  obtain ⟨k, hk⟩ := hdvd'
  have hlt : k < p₂ := by
    have hy_lt : y.val < p₂ ^ n₂ := ZMod.val_lt y
    rw [hk, show p₂ ^ n₂ = p₂ ^ (n₂ - 1) * p₂ by
      rw [← pow_succ, Nat.sub_add_cancel hn₂]] at hy_lt
    exact Nat.lt_of_mul_lt_mul_left hy_lt
  have : NeZero p₂ := ⟨hp₂.ne_zero⟩
  refine ⟨(k : ZMod p₂), ?_⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hcast : ((k : ℕ) : ZMod (p₂ ^ n₂)) * ((p₂ ^ (n₂ - 1) : ℕ) : ZMod (p₂ ^ n₂)) =
      ((p₂ ^ (n₂ - 1) * k : ℕ) : ZMod (p₂ ^ n₂)) := by
    push_cast; ring
  rw [hcast, ← hk, ZMod.natCast_zmod_val]

/-- Characterization of `2`-edges in `poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))`. -/
theorem poeAddGraph_two_pow_prod_prime_pow_isAddPEdge_two_iff {p₂ n₁ n₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) (hn₁ : 1 ≤ n₁) (x y : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)) :
    IsAddPEdge 2 x y ↔
      x ≠ y ∧ x.1 + y.1 = ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) ∧ x.2 + y.2 = 0 := by
  rw [isAddPEdge_iff]
  refine and_congr Iff.rfl ?_
  have hiff := addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (n₁ := n₁) (n₂ := n₂)
    (k₁ := 1) (k₂ := 0) hp₂ hp2 (x + y)
  simp only [pow_one, pow_zero, mul_one, Prod.fst_add, Prod.snd_add,
    addOrderOf_eq_two_zmod_two_pow_iff hn₁, AddMonoid.addOrderOf_eq_one_iff] at hiff
  exact hiff

/-- Characterization of `p₂`-edges in `poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))`. -/
theorem poeAddGraph_two_pow_prod_prime_pow_isAddPEdge_prime_iff {p₂ n₁ n₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) (x y : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)) :
    IsAddPEdge p₂ x y ↔
      x ≠ y ∧ x.1 + y.1 = 0 ∧ addOrderOf (x.2 + y.2) = p₂ := by
  rw [isAddPEdge_iff]
  refine and_congr Iff.rfl ?_
  have hiff := addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (n₁ := n₁) (n₂ := n₂)
    (k₁ := 0) (k₂ := 1) hp₂ hp2 (x + y)
  simp only [pow_zero, pow_one, one_mul, Prod.fst_add, Prod.snd_add,
    AddMonoid.addOrderOf_eq_one_iff] at hiff
  exact hiff

/-- Edge decomposition into `2`-edges and `p₂`-edges in
`poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))`. -/
theorem poeAddGraph_two_pow_prod_prime_pow_adj_iff_isAddPEdge {p₂ n₁ n₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) (x y : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)) :
    (poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))).Adj x y ↔
      IsAddPEdge 2 x y ∨ IsAddPEdge p₂ x y := by
  rw [poeAddGraph_adj, isAddPEdge_iff, isAddPEdge_iff]
  constructor
  · rintro ⟨hne, hpr⟩
    have hprod := addOrderOf_two_pow_prod_prime_pow_eq_mul hp₂ hp2 (x + y)
    have hpr' : Nat.Prime (addOrderOf (x + y).1 * addOrderOf (x + y).2) := hprod ▸ hpr
    rcases hpr'.eq_one_or_self_of_dvd _ (dvd_mul_right _ _) with h1 | hself
    · rw [h1, one_mul] at hpr'
      have hp_eq : addOrderOf (x + y).2 = p₂ := by
        obtain ⟨b, _, hb⟩ := exists_addOrderOf_prime_pow hp₂ (x + y).2
        rw [hb] at hpr' ⊢
        rcases Nat.eq_zero_or_pos b with rfl | hbpos
        · simp only [pow_zero] at hpr'; exact absurd hpr' Nat.not_prime_one
        · exact ((hpr'.eq_one_or_self_of_dvd p₂ (dvd_pow_self p₂ hbpos.ne')).resolve_left
            hp₂.ne_one).symm
      exact Or.inr ⟨hne, by rw [hprod, h1, one_mul, hp_eq]⟩
    · have hd1 : addOrderOf (x + y).1 ∣ 2 ^ n₁ := by
        simpa [Nat.card_zmod] using addOrderOf_dvd_natCard (x + y).1
      have hpos1 : 0 < addOrderOf (x + y).1 := Nat.pos_of_dvd_of_pos hd1 (pow_pos two_pos n₁)
      have hmul : addOrderOf (x + y).1 * 1 = addOrderOf (x + y).1 * addOrderOf (x + y).2 := by
        simpa using hself
      have h2 : addOrderOf (x + y).2 = 1 := (Nat.mul_left_cancel hpos1 hmul).symm
      rw [h2, mul_one] at hpr'
      have h2_eq : addOrderOf (x + y).1 = 2 := by
        obtain ⟨a, _, ha⟩ := exists_addOrderOf_two_pow (x + y).1
        rw [ha] at hpr' ⊢
        rcases Nat.eq_zero_or_pos a with rfl | hapos
        · simp only [pow_zero] at hpr'; exact absurd hpr' Nat.not_prime_one
        · exact ((hpr'.eq_one_or_self_of_dvd 2 (dvd_pow_self 2 hapos.ne')).resolve_left
            Nat.prime_two.ne_one).symm
      exact Or.inl ⟨hne, by rw [hprod, h2, mul_one, h2_eq]⟩
  · rintro (⟨hne, hord⟩ | ⟨hne, hord⟩)
    · exact ⟨hne, by rw [hord]; exact Nat.prime_two⟩
    · exact ⟨hne, by rw [hord]; exact hp₂⟩

/-- Adjacency characterization in `poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))` for odd prime
`p₂` and `1 ≤ n₁`. Note the looplessness condition `x ≠ y`, which cannot be dropped because
`(1, 0)` satisfies `(1 + 1, 0 + 0) = (2, 0)` in `ZMod 4 × ZMod p₂`. -/
theorem poeAddGraph_two_pow_prod_prime_pow_adj_iff {p₂ n₁ n₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) (hn₁ : 1 ≤ n₁) (x y : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)) :
    (poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))).Adj x y ↔
      x ≠ y ∧
        ((x.1 + y.1 = ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) ∧ x.2 + y.2 = 0) ∨
          (x.1 + y.1 = 0 ∧ addOrderOf (x.2 + y.2) = p₂)) := by
  rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff_isAddPEdge hp₂ hp2,
    poeAddGraph_two_pow_prod_prime_pow_isAddPEdge_two_iff hp₂ hp2 hn₁,
    poeAddGraph_two_pow_prod_prime_pow_isAddPEdge_prime_iff hp₂ hp2]
  tauto

end ProductOrdersAndAdj

/-! ### 2. `Disconnected lemma 2` and Zero Component $C^{(0)}$ -/

section DisconnectedAndZeroComponent

private def zeroComponentFst {n₁ : ℕ} (hn₁ : 1 ≤ n₁) : ZMod 2 →+ ZMod (2 ^ n₁) :=
  let c₁ : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁))
  ZMod.lift 2
    ⟨{ toFun := fun m : ℤ ↦ (m : ZMod (2 ^ n₁)) * c₁
       map_zero' := by simp
       map_add' := fun a b ↦ by push_cast; ring }, by
      have h : ((2 * 2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) = 0 := by
        rw [← pow_succ', Nat.sub_add_cancel hn₁, ZMod.natCast_self]
      simpa [c₁] using h⟩

private def zeroComponentSnd {p₂ n₂ : ℕ} (hn₂ : 1 ≤ n₂) :
    ZMod p₂ →+ ZMod (p₂ ^ n₂) :=
  let c₂ : ZMod (p₂ ^ n₂) := ((p₂ ^ (n₂ - 1) : ℕ) : ZMod (p₂ ^ n₂))
  ZMod.lift p₂
    ⟨{ toFun := fun m : ℤ ↦ (m : ZMod (p₂ ^ n₂)) * c₂
       map_zero' := by simp
       map_add' := fun a b ↦ by push_cast; ring }, by
      have h : ((p₂ * p₂ ^ (n₂ - 1) : ℕ) : ZMod (p₂ ^ n₂)) = 0 := by
        rw [← pow_succ', Nat.sub_add_cancel hn₂, ZMod.natCast_self]
      simpa [c₂] using h⟩

private def zeroComponentEmbedding {p₂ n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁)
    (hn₂ : 1 ≤ n₂) : ZMod 2 × ZMod p₂ →+ ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂) :=
  (zeroComponentFst hn₁).prodMap (zeroComponentSnd hn₂)

private lemma zeroComponentEmbedding_injective {p₂ n₁ n₂ : ℕ} (hp₂ : p₂.Prime) (hn₁ : 1 ≤ n₁)
    (hn₂ : 1 ≤ n₂) : Function.Injective (zeroComponentEmbedding (p₂ := p₂) hn₁ hn₂) := by
  have h1 : Function.Injective (zeroComponentFst hn₁) := by
    rw [zeroComponentFst, ZMod.lift_injective]
    intro m hm
    have hm' : ((m * (2 ^ (n₁ - 1) : ℤ) : ℤ) : ZMod (2 ^ n₁)) = 0 := by simpa using hm
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_pow] at hm'
    have hpow : ((2 : ℕ) : ℤ) ^ n₁ = (2 : ℤ) ^ (n₁ - 1) * 2 := by
      norm_cast; rw [← pow_succ, Nat.sub_add_cancel hn₁]
    rw [hpow, mul_comm m] at hm'
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd m 2).mpr
      (Int.dvd_of_mul_dvd_mul_left (by positivity) hm')
  have h2 : Function.Injective (zeroComponentSnd (p₂ := p₂) hn₂) := by
    rw [zeroComponentSnd, ZMod.lift_injective]
    intro m hm
    have hm' : ((m * (p₂ ^ (n₂ - 1) : ℤ) : ℤ) : ZMod (p₂ ^ n₂)) = 0 := by simpa using hm
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_pow] at hm'
    have hpow : (p₂ : ℤ) ^ n₂ = (p₂ : ℤ) ^ (n₂ - 1) * p₂ := by
      norm_cast; rw [← pow_succ, Nat.sub_add_cancel hn₂]
    rw [hpow, mul_comm m] at hm'
    have hppos : (0 : ℤ) < (p₂ : ℤ) ^ (n₂ - 1) := by exact_mod_cast pow_pos hp₂.pos (n₂ - 1)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd m p₂).mpr
      (Int.dvd_of_mul_dvd_mul_left hppos.ne' hm')
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
  exact Prod.ext (h1 (congrArg Prod.fst heq)) (h2 (congrArg Prod.snd heq))

private lemma mem_range_zeroComponentEmbedding_iff {p₂ n₁ n₂ : ℕ} (hp₂ : p₂.Prime)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (x : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)) :
    (∃ u, zeroComponentEmbedding (p₂ := p₂) hn₁ hn₂ u = x) ↔
      2 • x.1 = 0 ∧ p₂ • x.2 = 0 := by
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    constructor
    · change 2 • zeroComponentFst hn₁ a = 0
      have ha : 2 • a = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by
        simpa [Nat.card_zmod] using addOrderOf_dvd_natCard a)
      rw [← map_nsmul, ha, map_zero]
    · change p₂ • zeroComponentSnd hn₂ b = 0
      have hb : p₂ • b = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by
        simpa [Nat.card_zmod] using addOrderOf_dvd_natCard b)
      rw [← map_nsmul, hb, map_zero]
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha⟩ : ∃ a : ZMod 2, zeroComponentFst hn₁ a = x.1 := by
      rcases (two_nsmul_eq_zero_zmod_two_pow_iff hn₁ x.1).mp h1 with hx0 | hx2
      · exact ⟨0, by simp [hx0]⟩
      · refine ⟨1, ?_⟩
        rw [zeroComponentFst, ← Int.cast_one (R := ZMod 2), ZMod.lift_coe]
        simp [hx2]
    obtain ⟨b, hb⟩ := prime_pow_nsmul_cancel_prime hp₂ hn₂ h2
    refine ⟨(a, b), Prod.ext ha ?_⟩
    change zeroComponentSnd hn₂ b = x.2
    have hb_coe : ((b.val : ℤ) : ZMod p₂) = b := by
      have : NeZero p₂ := ⟨hp₂.ne_zero⟩
      simp
    nth_rw 1 [← hb_coe]
    rw [zeroComponentSnd, ZMod.lift_coe]
    simpa using hb

private lemma poeAddGraph_zmod_two_prod_prime_connected {p₂ : ℕ} (hp₂ : p₂.Prime) :
    (poeAddGraph (ZMod 2 × ZMod p₂)).Connected := by
  let G := poeAddGraph (ZMod 2 × ZMod p₂)
  have h1_two : addOrderOf (1 : ZMod 2) = 2 := by
    have h2 : (2 : ℕ) • (1 : ZMod 2) = 0 := by decide
    exact (Nat.prime_two.eq_one_or_self_of_dvd _
      (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2)).resolve_left fun h1 ↦ by
        have : (1 : ZMod 2) = 0 := AddMonoid.addOrderOf_eq_one_iff.mp h1
        revert this; decide
  have hadj10 : G.Adj (0, 0) (1, 0) := by
    change G.Adj 0 (1, 0)
    rw [poeAddGraph_adj_zero_iff]
    have h1 : addOrderOf ((1, 0) : ZMod 2 × ZMod p₂) = 2 := by
      rw [show ((1, 0) : ZMod 2 × ZMod p₂) = AddMonoidHom.inl (ZMod 2) (ZMod p₂) 1 from rfl,
        addOrderOf_injective (AddMonoidHom.inl (ZMod 2) (ZMod p₂))
          (fun _ _ h ↦ congrArg Prod.fst h), h1_two]
    rw [h1]
    exact Nat.prime_two
  have hreach0 : ∀ u : ZMod 2 × ZMod p₂, G.Reachable (0, 0) u := fun ⟨a, b⟩ ↦ by
    have ha : a = 0 ∨ a = 1 := by
      fin_cases a
      · exact Or.inl rfl
      · exact Or.inr rfl
    by_cases hb0 : b = 0
    · subst hb0
      rcases ha with rfl | rfl
      · exact Reachable.refl _
      · exact Adj.reachable hadj10
    · have hp_b : p₂ • b = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp
        (by simpa [Nat.card_zmod] using addOrderOf_dvd_natCard b)
      have hb_ord : addOrderOf b = p₂ :=
        (hp₂.eq_one_or_self_of_dvd _ (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hp_b)).resolve_left
          (fun h1 ↦ hb0 (AddMonoid.addOrderOf_eq_one_iff.mp h1))
      have h0b : addOrderOf ((0, b) : ZMod 2 × ZMod p₂) = p₂ := by
        rw [show ((0, b) : ZMod 2 × ZMod p₂) = AddMonoidHom.inr (ZMod 2) (ZMod p₂) b from rfl,
          addOrderOf_injective (AddMonoidHom.inr (ZMod 2) (ZMod p₂))
            (fun _ _ h ↦ congrArg Prod.snd h), hb_ord]
      rcases ha with rfl | rfl
      · refine Adj.reachable ?_
        change G.Adj 0 (0, b)
        rw [poeAddGraph_adj_zero_iff, h0b]
        exact hp₂
      · refine (Adj.reachable hadj10).trans (Adj.reachable ?_)
        rw [poeAddGraph_adj]
        refine ⟨fun h ↦ hb0 (congrArg Prod.snd h).symm, ?_⟩
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        have hsum : ((1, 0) + (1, b) : ZMod 2 × ZMod p₂) = (0, b) :=
          Prod.ext h11 (zero_add b)
        rw [hsum, h0b]
        exact hp₂
  exact ⟨fun u v ↦ (hreach0 u).symm.trans (hreach0 v)⟩

/-- **Disconnected lemma 2 (zero component)** (`POE_GROUP_WISE.tex`, lines 1392–1420): in
`poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))`, the connected component of `0` has support
`{x | 2 • x.1 = 0 ∧ p₂ • x.2 = 0}`, cardinality `2 * p₂`, and is isomorphic to both
`poeAddGraph (ZMod 2 × ZMod p₂)` and `poeAddGraph (ZMod (2 * p₂))`. -/
theorem poeAddGraph_two_pow_prod_prime_pow_zeroComponent {p₂ n₁ n₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
    (G.connectedComponentMk 0).supp = {x | 2 • x.1 = 0 ∧ p₂ • x.2 = 0} ∧
      Nat.card (G.connectedComponentMk 0) = 2 * p₂ ∧
      Nonempty ((G.connectedComponentMk 0).toSimpleGraph ≃g poeAddGraph (ZMod 2 × ZMod p₂)) ∧
      Nonempty ((G.connectedComponentMk 0).toSimpleGraph ≃g poeAddGraph (ZMod (2 * p₂))) := by
  let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
  let S : Set (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)) := {x | 2 • x.1 = 0 ∧ p₂ • x.2 = 0}
  have hclosed : ∀ ⦃u v : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)⦄, u ∈ S → G.Adj u v → v ∈ S := by
    rintro u v ⟨hu1, hu2⟩ hadj
    rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff hp₂ hp2 hn₁] at hadj
    rcases hadj with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · have hc1 : 2 • ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) = 0 :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mp
          (by rw [(addOrderOf_eq_two_zmod_two_pow_iff hn₁ _).mpr rfl])
      have hv1 : 2 • v.1 = 0 := by
        have : 2 • (u.1 + v.1) = 0 := h1 ▸ hc1
        rw [nsmul_add, hu1, zero_add] at this
        exact this
      have hv2 : p₂ • v.2 = 0 := by
        rw [eq_neg_of_add_eq_zero_right h2, smul_neg, hu2, neg_zero]
      exact ⟨hv1, hv2⟩
    · have hv1 : 2 • v.1 = 0 := by
        rw [eq_neg_of_add_eq_zero_right h1, smul_neg, hu1, neg_zero]
      have hpv : p₂ • (u.2 + v.2) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [h2])
      have hv2 : p₂ • v.2 = 0 := by
        rw [nsmul_add, hu2, zero_add] at hpv
        exact hpv
      exact ⟨hv1, hv2⟩
  let φ := zeroComponentEmbedding (p₂ := p₂) hn₁ hn₂
  have hφ_inj := zeroComponentEmbedding_injective (p₂ := p₂) hp₂ hn₁ hn₂
  have hφ_mem : ∀ u, φ u ∈ S := fun u ↦
    (mem_range_zeroComponentEmbedding_iff hp₂ hn₁ hn₂ (φ u)).mp ⟨u, rfl⟩
  let eInd : poeAddGraph (ZMod 2 × ZMod p₂) ≃g G.induce S :=
    { toEquiv := Equiv.ofBijective (fun u ↦ ⟨φ u, hφ_mem u⟩)
        ⟨fun u v h ↦ hφ_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
          obtain ⟨u, hu⟩ := (mem_range_zeroComponentEmbedding_iff hp₂ hn₁ hn₂ y).mpr hy
          exact ⟨u, Subtype.ext hu⟩⟩
      map_rel_iff' := fun {u v} ↦ by
        change G.Adj (φ u) (φ v) ↔ (poeAddGraph (ZMod 2 × ZMod p₂)).Adj u v
        rw [poeAddGraph_adj, poeAddGraph_adj, hφ_inj.ne_iff, ← map_add,
          addOrderOf_injective φ hφ_inj (u + v)] }
  have hconn : (G.induce S).Connected := by
    have h0 := poeAddGraph_zmod_two_prod_prime_connected hp₂
    exact
      { preconnected := fun a b ↦ by
          have hr := (h0.preconnected (eInd.symm a) (eInd.symm b)).map eInd.toHom
          simpa using hr
        nonempty := ⟨⟨0, by simp [S]⟩⟩ }
  have h0S : (0 : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)) ∈ S := ⟨by simp, by simp⟩
  have hisoProd : (G.connectedComponentMk 0).toSimpleGraph ≃g poeAddGraph (ZMod 2 × ZMod p₂) :=
    (connectedComponentToSimpleGraphIsoOfClosed hconn hclosed h0S).trans eInd.symm
  have hcop : Nat.Coprime 2 p₂ := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr fun h ↦ by
    have := (hp₂.eq_one_or_self_of_dvd 2 h).resolve_left (by decide)
    omega
  have hisoZMod : (G.connectedComponentMk 0).toSimpleGraph ≃g poeAddGraph (ZMod (2 * p₂)) :=
    hisoProd.trans (poeAddGraphZModProdIso hcop).symm
  have hcard : Nat.card (G.connectedComponentMk 0) = 2 * p₂ := by
    rw [Nat.card_congr hisoProd.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  exact ⟨connectedComponent_supp_eq_of_closed hconn hclosed h0S, hcard, ⟨hisoProd⟩, ⟨hisoZMod⟩⟩

/-- Connectedness characterization for `poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))`:
connected iff `n₁ = 1 ∧ n₂ = 1`. -/
theorem poeAddGraph_two_pow_prod_prime_pow_connected_iff {p₂ n₁ n₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    (poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))).Connected ↔ n₁ = 1 ∧ n₂ = 1 := by
  let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
  have hzero := poeAddGraph_two_pow_prod_prime_pow_zeroComponent hp₂ hp2 hn₁ hn₂
  constructor
  · intro hconn
    have h1 : n₁ = 1 := by
      by_contra hne
      have hge : 2 ≤ n₁ := by omega
      have hmem : ((1 : ZMod (2 ^ n₁)), (0 : ZMod (p₂ ^ n₂))) ∈
          (G.connectedComponentMk 0).supp :=
        (ConnectedComponent.mem_supp_iff _ _).mpr
          (ConnectedComponent.sound (hconn 0 _).symm)
      rw [hzero.1] at hmem
      have hz : ((2 : ℕ) : ZMod (2 ^ n₁)) = 0 := by simpa [nsmul_eq_mul] using hmem.1
      rw [ZMod.natCast_eq_zero_iff] at hz
      have h4 : 4 ≤ 2 ^ n₁ := le_trans (by decide) (Nat.pow_le_pow_right (by omega) hge)
      have hle : 2 ^ n₁ ≤ 2 := Nat.le_of_dvd (by omega) hz
      omega
    have h2 : n₂ = 1 := by
      by_contra hne
      have hge : 2 ≤ n₂ := by omega
      have hmem : ((0 : ZMod (2 ^ n₁)), (1 : ZMod (p₂ ^ n₂))) ∈
          (G.connectedComponentMk 0).supp :=
        (ConnectedComponent.mem_supp_iff _ _).mpr
          (ConnectedComponent.sound (hconn 0 _).symm)
      rw [hzero.1] at hmem
      have hz : ((p₂ : ℕ) : ZMod (p₂ ^ n₂)) = 0 := by simpa [nsmul_eq_mul] using hmem.2
      rw [ZMod.natCast_eq_zero_iff] at hz
      have hp2_le : p₂ ^ 2 ≤ p₂ ^ n₂ := Nat.pow_le_pow_right hp₂.pos hge
      have hle : p₂ ^ n₂ ≤ p₂ := Nat.le_of_dvd hp₂.pos hz
      nlinarith
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    suffices ∀ a b : ℕ, a = 2 → b = p₂ → (poeAddGraph (ZMod a × ZMod b)).Connected from
      this (2 ^ 1) (p₂ ^ 1) (pow_one 2) (pow_one p₂)
    rintro _ _ rfl rfl
    exact poeAddGraph_zmod_two_prod_prime_connected hp₂

/-- **Disconnected lemma 2** (`POE_GROUP_WISE.tex`, lines 1392–1394):
`poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))` is disconnected when `2 ≤ n₁ ∨ 2 ≤ n₂`. -/
theorem poeAddGraph_two_pow_prod_prime_pow_not_connected {p₂ n₁ n₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hgt : 2 ≤ n₁ ∨ 2 ≤ n₂) :
    ¬ (poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))).Connected := by
  rw [poeAddGraph_two_pow_prod_prime_pow_connected_iff hp₂ hp2 hn₁ hn₂]
  omega

/-- **Disconnected lemma 2 (cyclic group form)**: `poeAddGraph (ZMod (2 ^ n₁ * p₂ ^ n₂))` is
disconnected when `2 ≤ n₁ ∨ 2 ≤ n₂`. -/
theorem poeAddGraph_two_pow_mul_prime_pow_not_connected {p₂ n₁ n₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (hgt : 2 ≤ n₁ ∨ 2 ≤ n₂) :
    ¬ (poeAddGraph (ZMod (2 ^ n₁ * p₂ ^ n₂))).Connected := by
  intro hconn
  have e := poeAddGraphZModProdIso (coprime_two_pow_prime_pow hp₂ hp2 n₁ n₂)
  exact poeAddGraph_two_pow_prod_prime_pow_not_connected hp₂ hp2 hn₁ hn₂ hgt
    ⟨fun x y ↦ by simpa using (hconn.preconnected (e.symm x) (e.symm y)).map e.toHom⟩

/-- **Disconnected lemma 2 (zero component, cyclic group form)**: in
`poeAddGraph (ZMod (2 ^ n₁ * p₂ ^ n₂))`, the connected component of `0` has cardinality `2 * p₂`
and is isomorphic to `poeAddGraph (ZMod (2 * p₂))`. -/
theorem poeAddGraph_two_pow_mul_prime_pow_zeroComponent {p₂ n₁ n₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    let H := poeAddGraph (ZMod (2 ^ n₁ * p₂ ^ n₂))
    Nat.card (H.connectedComponentMk 0) = 2 * p₂ ∧
      Nonempty ((H.connectedComponentMk 0).toSimpleGraph ≃g poeAddGraph (ZMod (2 * p₂))) := by
  let hcop := coprime_two_pow_prime_pow hp₂ hp2 n₁ n₂
  let eG := poeAddGraphZModProdIso hcop
  let H := poeAddGraph (ZMod (2 ^ n₁ * p₂ ^ n₂))
  let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
  have he0 : eG 0 = 0 := poeAddGraphZModProdIso_zero hcop
  have hs0 : eG.symm 0 = 0 := poeAddGraphZModProdIso_symm_zero hcop
  let iso0 : (H.connectedComponentMk 0).toSimpleGraph ≃g (G.connectedComponentMk 0).toSimpleGraph :=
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
  have hzero := poeAddGraph_two_pow_prod_prime_pow_zeroComponent hp₂ hp2 hn₁ hn₂
  obtain ⟨hiso⟩ := hzero.2.2.2
  exact ⟨by rw [Nat.card_congr iso0.toEquiv, hzero.2.1], ⟨iso0.trans hiso⟩⟩

end DisconnectedAndZeroComponent

/-! ### 3. Order-$4$ and Order-$4p_2$ Component $C^{(1)}$ -/

section OrderFourComponent

/-- In `ZMod (2 ^ n₁)` (`2 ≤ n₁`), an element of order `4` doubles to `2 ^ (n₁ - 1)`. -/
theorem two_nsmul_eq_order_two_of_order_four {n₁ : ℕ} (hn₁ : 2 ≤ n₁)
    {x : ZMod (2 ^ n₁)} (hx : addOrderOf x = 4) :
    2 • x = ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) := by
  have h2ne : 2 • x ≠ 0 := fun h0 ↦ by
    have := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0
    rw [hx] at this
    omega
  have h4 : 2 • (2 • x) = 0 := by
    rw [← mul_nsmul, show 2 * 2 = 4 by norm_num, ← hx]
    exact addOrderOf_nsmul_eq_zero x
  rcases (two_nsmul_eq_zero_zmod_two_pow_iff (by omega) (2 • x)).mp h4 with h0 | hc
  · exact absurd h0 h2ne
  · exact hc

private lemma neg_ne_self_of_order_four {n₁ : ℕ} {x : ZMod (2 ^ n₁)} (hx : addOrderOf x = 4) :
    -x ≠ x := fun h ↦ by
  have h2 : 2 • x = 0 := by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp h.symm
  have := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2
  rw [hx] at this
  omega

/-- `\label{order 4 element and its inverse}` (`POE_GROUP_WISE.tex`, lines 1422–1429):
an element of order `4` and its additive inverse belong to the same connected component of
`poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))`. -/
theorem poeAddGraph_two_pow_prod_prime_pow_reachable_neg_of_order_four {p₂ n₁ n₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) (hn₂ : 1 ≤ n₂)
    {x : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)} (hx : addOrderOf x = 4) :
    (poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))).Reachable x (-x) := by
  have hx' := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 0) hp₂ hp2 x).mp
    (by simpa using hx)
  rcases hx' with ⟨hx1, hx2⟩
  rw [pow_zero, AddMonoid.addOrderOf_eq_one_iff] at hx2
  let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
  let y : ZMod (p₂ ^ n₂) := ((p₂ ^ (n₂ - 1) : ℕ) : ZMod (p₂ ^ n₂))
  have hy_ord : addOrderOf y = p₂ := by
    dsimp [y]
    rw [ZMod.addOrderOf_coe _ (pow_ne_zero n₂ hp₂.ne_zero),
      Nat.gcd_eq_right (Nat.pow_dvd_pow p₂ (Nat.sub_le n₂ 1)),
      show p₂ ^ n₂ = p₂ ^ (n₂ - 1) * p₂ by rw [← pow_succ, Nat.sub_add_cancel hn₂],
      Nat.mul_div_cancel_left _ (pow_pos hp₂.pos _)]
  have hy0 : y ≠ 0 := fun h0 ↦ by rw [h0, addOrderOf_zero] at hy_ord; exact hp₂.ne_one hy_ord.symm
  have h1 : G.Adj (x.1, (0 : ZMod (p₂ ^ n₂))) (-x.1, y) := by
    rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff_isAddPEdge hp₂ hp2]
    refine Or.inr ((poeAddGraph_two_pow_prod_prime_pow_isAddPEdge_prime_iff hp₂ hp2 _ _).mpr ?_)
    exact ⟨fun h ↦ hy0 (congrArg Prod.snd h).symm, by simp, by simpa using hy_ord⟩
  have h2 : G.Adj (-x.1, y) (x.1, y) := by
    rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff_isAddPEdge hp₂ hp2]
    refine Or.inr ((poeAddGraph_two_pow_prod_prime_pow_isAddPEdge_prime_iff hp₂ hp2 _ _).mpr ?_)
    refine ⟨fun h ↦ neg_ne_self_of_order_four hx1 (congrArg Prod.fst h), by simp, ?_⟩
    rw [← two_nsmul]
    exact addOrderOf_two_nsmul_of_prime hp₂ hp2 hy_ord
  have h3 : G.Adj (x.1, y) (-x.1, (0 : ZMod (p₂ ^ n₂))) := by
    rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff_isAddPEdge hp₂ hp2]
    refine Or.inr ((poeAddGraph_two_pow_prod_prime_pow_isAddPEdge_prime_iff hp₂ hp2 _ _).mpr ?_)
    exact ⟨fun h ↦ hy0 (congrArg Prod.snd h), by simp, by simpa using hy_ord⟩
  have hpath : G.Reachable (x.1, (0 : ZMod (p₂ ^ n₂))) (-x.1, (0 : ZMod (p₂ ^ n₂))) :=
    (Adj.reachable h1).trans ((Adj.reachable h2).trans (Adj.reachable h3))
  have hx_eq : x = (x.1, 0) := Prod.ext rfl hx2
  have hnx_eq : -x = (-x.1, 0) := Prod.ext rfl (by simp [hx2])
  rwa [← hx_eq, ← hnx_eq] at hpath

/-- `\label{order 4 element adjacency}` (`POE_GROUP_WISE.tex`, lines 1431–1437):
elements of order `4` are adjacent only to elements of order `4 * p₂` (via `p₂`-edges). -/
theorem poeAddGraph_two_pow_prod_prime_pow_adj_of_order_four {p₂ n₁ n₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) (hn₁ : 2 ≤ n₁)
    {x y : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)} (hx : addOrderOf x = 4)
    (hadj : (poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))).Adj x y) :
    addOrderOf y = 4 * p₂ := by
  have hx' := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 0) hp₂ hp2 x).mp
    (by simpa using hx)
  rcases hx' with ⟨hx1, hx2⟩
  rw [pow_zero, AddMonoid.addOrderOf_eq_one_iff] at hx2
  rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff hp₂ hp2 (by omega)] at hadj
  rcases hadj with ⟨hne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have h2x : 2 • x.1 = ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) :=
      two_nsmul_eq_order_two_of_order_four hn₁ hx1
    have hy1 : x.1 = y.1 := by
      have : x.1 + y.1 = x.1 + x.1 := h1.trans (two_nsmul x.1 ▸ h2x).symm
      exact (add_left_cancel this).symm
    have hy2 : x.2 = y.2 := by
      rw [hx2, zero_add] at h2
      exact hx2.trans h2.symm
    exact absurd (Prod.ext hy1 hy2) hne
  · have hy1 : y.1 = -x.1 := eq_neg_of_add_eq_zero_right h1
    have hy2 : x.2 + y.2 = y.2 := by rw [hx2, zero_add]
    rw [hy2] at h2
    have hord := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 1) hp₂ hp2 y).mpr
      ⟨by rw [hy1, addOrderOf_neg]; exact hx1, by simpa using h2⟩
    simpa using hord

/-- `\label{order $4p_2$ adjacency}` (`POE_GROUP_WISE.tex`, lines 1439–1445):
any neighbor of an element of order `4 * p₂` has order `4` or `4 * p₂`. -/
theorem poeAddGraph_two_pow_prod_prime_pow_adj_of_order_four_mul_prime {p₂ n₁ n₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) (hn₁ : 2 ≤ n₁)
    {x y : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)} (hx : addOrderOf x = 4 * p₂)
    (hadj : (poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))).Adj x y) :
    addOrderOf y = 4 ∨ addOrderOf y = 4 * p₂ := by
  have hx' := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 1) hp₂ hp2 x).mp
    (by simpa using hx)
  rcases hx' with ⟨hx1, hx2⟩
  rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff hp₂ hp2 (by omega)] at hadj
  rcases hadj with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have h2x : 2 • x.1 = ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) :=
      two_nsmul_eq_order_two_of_order_four hn₁ hx1
    have hy1 : y.1 = x.1 := by
      have : x.1 + y.1 = x.1 + x.1 := h1.trans (two_nsmul x.1 ▸ h2x).symm
      exact add_left_cancel this
    have hy2 : y.2 = -x.2 := eq_neg_of_add_eq_zero_right h2
    refine Or.inr ?_
    have hord := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 1) hp₂ hp2 y).mpr
      ⟨by rw [hy1]; exact hx1, by rw [hy2, addOrderOf_neg]; simpa using hx2⟩
    simpa using hord
  · have hy1 : y.1 = -x.1 := eq_neg_of_add_eq_zero_right h1
    have hpy : p₂ • y.2 = 0 := by
      have hpx2 : p₂ • x.2 = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hx2]; simp)
      have hp_sum : p₂ • (x.2 + y.2) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [h2])
      rw [nsmul_add, hpx2, zero_add] at hp_sum
      exact hp_sum
    have hdvd : addOrderOf y.2 ∣ p₂ := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpy
    rcases hp₂.eq_one_or_self_of_dvd _ hdvd with h1' | hp'
    · refine Or.inl ?_
      have hord := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 0) hp₂ hp2 y).mpr
        ⟨by rw [hy1, addOrderOf_neg]; exact hx1, by simpa using h1'⟩
      simpa using hord
    · refine Or.inr ?_
      have hord := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 1) hp₂ hp2 y).mpr
        ⟨by rw [hy1, addOrderOf_neg]; exact hx1, by simpa using hp'⟩
      simpa using hord

private lemma order_four_induce_connected {p₂ n₁ n₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) (hn₁ : 2 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
    let S₁ : Set (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)) :=
      {x | addOrderOf x = 4 ∨ addOrderOf x = 4 * p₂}
    (G.induce S₁).Connected := by
  let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
  let S₁ : Set (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)) :=
    {x | addOrderOf x = 4 ∨ addOrderOf x = 4 * p₂}
  let a : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 2) : ℕ) : ZMod (2 ^ n₁))
  have ha4 : addOrderOf a = 4 := (addOrderOf_eq_four_zmod_two_pow_iff hn₁ a).mpr (Or.inl rfl)
  have ha0 : addOrderOf (a, (0 : ZMod (p₂ ^ n₂))) = 4 := by
    have := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 0) hp₂ hp2
      (a, (0 : ZMod (p₂ ^ n₂)))).mpr ⟨by simpa using ha4, by simp⟩
    simpa using this
  have hna0 : addOrderOf (-a, (0 : ZMod (p₂ ^ n₂))) = 4 := by
    rw [show (-a, (0 : ZMod (p₂ ^ n₂))) = -(a, (0 : ZMod (p₂ ^ n₂))) by simp, addOrderOf_neg]
    exact ha0
  have ha_mem : (a, (0 : ZMod (p₂ ^ n₂))) ∈ S₁ := Or.inl ha0
  have hna_mem : (-a, (0 : ZMod (p₂ ^ n₂))) ∈ S₁ := Or.inl hna0
  have hwalk_a_na : (G.induce S₁).Reachable ⟨(a, 0), ha_mem⟩ ⟨(-a, 0), hna_mem⟩ := by
    let y : ZMod (p₂ ^ n₂) := ((p₂ ^ (n₂ - 1) : ℕ) : ZMod (p₂ ^ n₂))
    have hy_ord : addOrderOf y = p₂ := by
      dsimp [y]
      rw [ZMod.addOrderOf_coe _ (pow_ne_zero n₂ hp₂.ne_zero),
        Nat.gcd_eq_right (Nat.pow_dvd_pow p₂ (Nat.sub_le n₂ 1)),
        show p₂ ^ n₂ = p₂ ^ (n₂ - 1) * p₂ by rw [← pow_succ, Nat.sub_add_cancel hn₂],
        Nat.mul_div_cancel_left _ (pow_pos hp₂.pos _)]
    have hy0 : y ≠ 0 := fun h0 ↦ by rw [h0, addOrderOf_zero] at hy_ord; exact hp₂.ne_one hy_ord.symm
    have hna_y_ord : addOrderOf (-a, y) = 4 * p₂ := by
      have := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 1) hp₂ hp2
        (-a, y)).mpr ⟨by simpa using ha4, by simpa using hy_ord⟩
      simpa using this
    have ha_y_ord : addOrderOf (a, y) = 4 * p₂ := by
      have := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 1) hp₂ hp2
        (a, y)).mpr ⟨by simpa using ha4, by simpa using hy_ord⟩
      simpa using this
    have h1 : (G.induce S₁).Adj ⟨(a, 0), ha_mem⟩ ⟨(-a, y), Or.inr hna_y_ord⟩ := by
      change G.Adj (a, 0) (-a, y)
      rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff_isAddPEdge hp₂ hp2]
      refine Or.inr ((poeAddGraph_two_pow_prod_prime_pow_isAddPEdge_prime_iff hp₂ hp2 _ _).mpr ?_)
      exact ⟨fun h ↦ hy0 (congrArg Prod.snd h).symm, by simp, by simpa using hy_ord⟩
    have h2 : (G.induce S₁).Adj ⟨(-a, y), Or.inr hna_y_ord⟩ ⟨(a, y), Or.inr ha_y_ord⟩ := by
      change G.Adj (-a, y) (a, y)
      rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff_isAddPEdge hp₂ hp2]
      refine Or.inr ((poeAddGraph_two_pow_prod_prime_pow_isAddPEdge_prime_iff hp₂ hp2 _ _).mpr ?_)
      refine ⟨fun h ↦ neg_ne_self_of_order_four ha4 (congrArg Prod.fst h), by simp, ?_⟩
      rw [← two_nsmul]
      exact addOrderOf_two_nsmul_of_prime hp₂ hp2 hy_ord
    have h3 : (G.induce S₁).Adj ⟨(a, y), Or.inr ha_y_ord⟩ ⟨(-a, 0), hna_mem⟩ := by
      change G.Adj (a, y) (-a, 0)
      rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff_isAddPEdge hp₂ hp2]
      refine Or.inr ((poeAddGraph_two_pow_prod_prime_pow_isAddPEdge_prime_iff hp₂ hp2 _ _).mpr ?_)
      exact ⟨fun h ↦ hy0 (congrArg Prod.snd h), by simp, by simpa using hy_ord⟩
    exact (Adj.reachable h1).trans ((Adj.reachable h2).trans (Adj.reachable h3))
  have hreach_base : ∀ z (hz : z ∈ S₁),
      (G.induce S₁).Reachable ⟨(a, 0), ha_mem⟩ ⟨z, hz⟩ := by
    rintro ⟨z1, z2⟩ (hz4 | hz4p)
    · have hz' := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 0) hp₂ hp2
        (z1, z2)).mp (by simpa using hz4)
      have hz2 : z2 = 0 := AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hz'.2)
      subst hz2
      rcases (addOrderOf_eq_four_zmod_two_pow_iff hn₁ z1).mp (by simpa using hz'.1) with
        rfl | rfl
      · exact Reachable.refl _
      · exact hwalk_a_na
    · have hz' := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 1) hp₂ hp2
        (z1, z2)).mp (by simpa using hz4p)
      have hz2_ne : z2 ≠ 0 := fun h0 ↦ by
        have := hz'.2; rw [h0, addOrderOf_zero] at this; simp only [pow_one] at this
        exact hp₂.ne_one this.symm
      rcases (addOrderOf_eq_four_zmod_two_pow_iff hn₁ z1).mp (by simpa using hz'.1) with
        rfl | rfl
      · refine hwalk_a_na.trans (Adj.reachable ?_)
        change G.Adj (-a, 0) (a, z2)
        rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff_isAddPEdge hp₂ hp2]
        refine Or.inr ((poeAddGraph_two_pow_prod_prime_pow_isAddPEdge_prime_iff hp₂ hp2 _ _).mpr ?_)
        exact ⟨fun h ↦ hz2_ne (congrArg Prod.snd h).symm, by simp, by simpa using hz'.2⟩
      · refine Adj.reachable ?_
        change G.Adj (a, 0) (-a, z2)
        rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff_isAddPEdge hp₂ hp2]
        refine Or.inr ((poeAddGraph_two_pow_prod_prime_pow_isAddPEdge_prime_iff hp₂ hp2 _ _).mpr ?_)
        exact ⟨fun h ↦ hz2_ne (congrArg Prod.snd h).symm, by simp, by simpa using hz'.2⟩
  exact
    { preconnected := fun ⟨_, hu⟩ ⟨_, hv⟩ ↦ (hreach_base _ hu).symm.trans (hreach_base _ hv)
      nonempty := ⟨⟨(a, 0), ha_mem⟩⟩ }

/-- `\label{only elements of two orders}` (`POE_GROUP_WISE.tex`, lines 1447–1453):
for `2 ≤ n₁` and `1 ≤ n₂`, all elements of orders `4` and `4 * p₂` in
`poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))` form a single connected component of cardinality
`2 * p₂` containing `2` elements of order `4` and `2 * (p₂ - 1)` elements of order `4 * p₂`. -/
theorem poeAddGraph_two_pow_prod_prime_pow_order_four_component {p₂ n₁ n₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂] (hn₁ : 2 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
    let S₁ : Set (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)) :=
      {x | addOrderOf x = 4 ∨ addOrderOf x = 4 * p₂}
    (∀ x ∈ S₁, (G.connectedComponentMk x).supp = S₁ ∧
        Nat.card (G.connectedComponentMk x) = 2 * p₂) ∧
      Nat.card {c : G.ConnectedComponent // ∃ x ∈ S₁, G.connectedComponentMk x = c} = 1 ∧
      (Finset.univ.filter fun x : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂) ↦ addOrderOf x = 4).card = 2 ∧
      (Finset.univ.filter fun x : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂) ↦
        addOrderOf x = 4 * p₂).card = 2 * (p₂ - 1) := by
  classical
  let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
  let S₁ : Set (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)) :=
    {x | addOrderOf x = 4 ∨ addOrderOf x = 4 * p₂}
  have hclosed : ∀ ⦃u v : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)⦄, u ∈ S₁ → G.Adj u v → v ∈ S₁ := by
    rintro u v (hu4 | hu4p) hadj
    · exact Or.inr (poeAddGraph_two_pow_prod_prime_pow_adj_of_order_four hp₂ hp2 hn₁ hu4 hadj)
    · exact poeAddGraph_two_pow_prod_prime_pow_adj_of_order_four_mul_prime hp₂ hp2 hn₁ hu4p hadj
  have hconn := order_four_induce_connected hp₂ hp2 hn₁ hn₂
  have hF4 : (Finset.univ.filter fun x : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂) ↦
      addOrderOf x = 4).card = 2 := by
    have heq : (Finset.univ.filter fun x : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂) ↦ addOrderOf x = 4) =
        (Finset.univ.filter fun x₁ : ZMod (2 ^ n₁) ↦ addOrderOf x₁ = 4) ×ˢ
          ({(0 : ZMod (p₂ ^ n₂))} : Finset (ZMod (p₂ ^ n₂))) := by
      ext ⟨x₁, x₂⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton]
      have hiff := addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (n₁ := n₁) (n₂ := n₂)
        (k₁ := 2) (k₂ := 0) hp₂ hp2 (x₁, x₂)
      simpa [AddMonoid.addOrderOf_eq_one_iff] using hiff
    have hdvd4 : 4 ∣ 2 ^ n₁ := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.pow_dvd_pow 2 hn₁
    rw [heq, Finset.card_product, Finset.card_singleton, mul_one,
      card_filter_addOrderOf_zmod_eq_totient hdvd4]
    decide
  have hF4p : (Finset.univ.filter fun x : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂) ↦
      addOrderOf x = 4 * p₂).card = 2 * (p₂ - 1) := by
    have heq : (Finset.univ.filter fun x : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂) ↦
          addOrderOf x = 4 * p₂) =
        (Finset.univ.filter fun x₁ : ZMod (2 ^ n₁) ↦ addOrderOf x₁ = 4) ×ˢ
          (Finset.univ.filter fun x₂ : ZMod (p₂ ^ n₂) ↦ addOrderOf x₂ = p₂) := by
      ext ⟨x₁, x₂⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
      simpa using addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (n₁ := n₁) (n₂ := n₂)
        (k₁ := 2) (k₂ := 1) hp₂ hp2 (x₁, x₂)
    have hdvd4 : 4 ∣ 2 ^ n₁ := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.pow_dvd_pow 2 hn₁
    have hdvdp : p₂ ∣ p₂ ^ n₂ := by simpa using Nat.pow_dvd_pow p₂ hn₂
    rw [heq, Finset.card_product, card_filter_addOrderOf_zmod_eq_totient hdvd4,
      card_filter_addOrderOf_zmod_eq_totient hdvdp, Nat.totient_prime hp₂,
      show Nat.totient 4 = 2 by decide]
  have hS₁_card : (Finset.univ.filter fun x : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂) ↦ x ∈ S₁).card =
      2 * p₂ := by
    have hdisj : Disjoint
        (Finset.univ.filter fun x : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂) ↦ addOrderOf x = 4)
        (Finset.univ.filter fun x : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂) ↦ addOrderOf x = 4 * p₂) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      nlinarith
    have hunion : (Finset.univ.filter fun x : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂) ↦ x ∈ S₁) =
        (Finset.univ.filter fun x : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂) ↦ addOrderOf x = 4) ∪
          (Finset.univ.filter fun x : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂) ↦
            addOrderOf x = 4 * p₂) := by
      ext x; simp [S₁]
    rw [hunion, Finset.card_union_of_disjoint hdisj, hF4, hF4p]
    have hp1 : 1 ≤ p₂ := hp₂.one_le
    omega
  have hcomp_prop : ∀ x ∈ S₁, (G.connectedComponentMk x).supp = S₁ ∧
      Nat.card (G.connectedComponentMk x) = 2 * p₂ := by
    intro x hx
    have hsupp := connectedComponent_supp_eq_of_closed hconn hclosed hx
    refine ⟨hsupp, ?_⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have : (Finset.univ.filter fun z ↦ z ∈ G.connectedComponentMk x) =
        Finset.univ.filter (fun z : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂) ↦ z ∈ S₁) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change z ∈ (G.connectedComponentMk x).supp ↔ z ∈ S₁
      rw [hsupp]
    rw [this, hS₁_card]
  have hunique : Nat.card {c : G.ConnectedComponent // ∃ x ∈ S₁, G.connectedComponentMk x = c} =
      1 := by
    obtain ⟨⟨x₀, hx₀⟩⟩ := hconn.nonempty
    have heq_sub : ∀ c : {c : G.ConnectedComponent // ∃ x ∈ S₁, G.connectedComponentMk x = c},
        c = ⟨G.connectedComponentMk x₀, x₀, hx₀, rfl⟩ := by
      rintro ⟨c, x, hx, rfl⟩
      apply Subtype.ext
      rw [← ConnectedComponent.mem_supp_iff, (hcomp_prop x₀ hx₀).1]
      exact hx
    have : Unique {c : G.ConnectedComponent // ∃ x ∈ S₁, G.connectedComponentMk x = c} :=
      ⟨⟨⟨G.connectedComponentMk x₀, x₀, hx₀, rfl⟩⟩, heq_sub⟩
    exact Nat.card_unique
  exact ⟨hcomp_prop, hunique, hF4, hF4p⟩

end OrderFourComponent

/-! ### 4. Universal Degree Lemma and Order-$2^{k_1}$ Components $C^{(2)}$ -/

section HigherOrderComponents

/-- Adding or subtracting the unique order-`2` element `2 ^ (n₁ - 1)` in `ZMod (2 ^ n₁)` preserves
additive order `2 ^ k₁` for `2 ≤ k₁`. -/
theorem order_two_add_eq_order_self {n₁ k₁ : ℕ} (hn₁ : 1 ≤ n₁) (hk₁ : 2 ≤ k₁)
    {x : ZMod (2 ^ n₁)} (hx : addOrderOf x = 2 ^ k₁) :
    addOrderOf (((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) + x) = 2 ^ k₁ ∧
      addOrderOf (((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) - x) = 2 ^ k₁ := by
  let c : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁))
  have hc_ord : addOrderOf c = 2 := (addOrderOf_eq_two_zmod_two_pow_iff hn₁ c).mpr rfl
  rcases eq_or_lt_of_le hk₁ with rfl | hk3
  · have hn2 : 2 ≤ n₁ := by
      have hd : 2 ^ 2 ∣ 2 ^ n₁ := by
        rw [← hx]; simpa [Nat.card_zmod] using addOrderOf_dvd_natCard x
      exact (Nat.pow_dvd_pow_iff_le_right Nat.one_lt_two).mp hd
    have h2x : 2 • x = c := two_nsmul_eq_order_two_of_order_four hn2 (by simpa using hx)
    have hc_sub : c - x = x := by
      rw [← h2x, two_nsmul, add_sub_cancel_right]
    have hc_add : c + x = -x := by
      rw [← h2x, two_nsmul]
      have h4 : 4 • x = 0 := by simpa [hx] using addOrderOf_nsmul_eq_zero x
      rw [eq_neg_iff_add_eq_zero]
      calc x + x + x + x = (1 + 1 + 1 + 1) • x := by
            simp only [add_nsmul, one_nsmul, add_assoc]
        _ = 4 • x := rfl
        _ = 0 := h4
    rw [hc_add, hc_sub, addOrderOf_neg]
    exact ⟨hx, hx⟩
  · have hadd : addOrderOf (c + x) = 2 ^ k₁ := by
      have hlcm := addOrderOf_add_eq_lcm_of_prime_pow_ne (AddCommute.all c x) Nat.prime_two
        (by simpa using hc_ord) hx (by omega : 1 ≠ k₁)
      rw [hlcm, hc_ord, hx, Nat.lcm_eq_right (by
        simpa using Nat.pow_dvd_pow 2 (by omega : 1 ≤ k₁))]
    have hsub : addOrderOf (c - x) = 2 ^ k₁ := by
      rw [sub_eq_add_neg]
      have hlcm := addOrderOf_add_eq_lcm_of_prime_pow_ne (AddCommute.all c (-x)) Nat.prime_two
        (by simpa using hc_ord) (by simpa using hx) (by omega : 1 ≠ k₁)
      rw [hlcm, hc_ord, addOrderOf_neg, hx, Nat.lcm_eq_right (by
        simpa using Nat.pow_dvd_pow 2 (by omega : 1 ≤ k₁))]
    exact ⟨hadd, hsub⟩

/-- Every vertex `u` of `poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))` outside the zero component
and not of order `4` has exact degree `p₂` (`1` `2`-edge neighbor and `p₂ - 1` `p₂`-edge
neighbors). -/
theorem poeAddGraph_two_pow_prod_prime_pow_degree_eq_prime {p₂ n₁ n₂ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂] (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {u : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)}
    (hnot0 : ¬ (2 • u.1 = 0 ∧ p₂ • u.2 = 0)) (hnot4 : addOrderOf u ≠ 4) :
    (poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))).degree u = p₂ := by
  classical
  let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
  let c : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁))
  have hc_ord : addOrderOf c = 2 := (addOrderOf_eq_two_zmod_two_pow_iff hn₁ c).mpr rfl
  have hc_ne0 : c ≠ 0 := fun h0 ↦ by rw [h0, addOrderOf_zero] at hc_ord; omega
  let W := Finset.univ.filter fun w : ZMod (p₂ ^ n₂) ↦ addOrderOf w = p₂
  have hW_card : W.card = p₂ - 1 := by
    have hdvdp : p₂ ∣ p₂ ^ n₂ := by simpa using Nat.pow_dvd_pow p₂ hn₂
    dsimp [W]
    rw [card_filter_addOrderOf_zmod_eq_totient hdvdp, Nat.totient_prime hp₂]
  have hne_two_edge : (c - u.1, -u.2) ≠ u := by
    intro h
    have h1 : c - u.1 = u.1 := congrArg Prod.fst h
    have h2 : -u.2 = u.2 := congrArg Prod.snd h
    have hu2 : u.2 = 0 := (odd_prime_two_nsmul_eq_zero_iff hp₂ hp2 u.2).mp
      (by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp h2.symm)
    have h2u1 : 2 • u.1 = c := by rw [two_nsmul]; exact eq_sub_iff_add_eq.mp h1.symm
    have h4u1 : 4 • u.1 = 0 := by
      rw [show 4 = 2 * 2 by norm_num, mul_nsmul, h2u1]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hc_ord])
    have hu1_ord : addOrderOf u.1 = 4 := by
      obtain ⟨a, _, ha⟩ := exists_addOrderOf_two_pow u.1
      have hd : 2 ^ a ∣ 2 ^ 2 := by
        rw [← ha, show (2 ^ 2 : ℕ) = 4 by norm_num]
        exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr h4u1
      have ha_le : a ≤ 2 := (Nat.pow_dvd_pow_iff_le_right Nat.one_lt_two).mp hd
      rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
      · have : u.1 = 0 := AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using ha)
        rw [this, smul_zero] at h2u1
        exact absurd h2u1.symm hc_ne0
      · have : 2 • u.1 = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [ha]; norm_num)
        rw [this] at h2u1
        exact absurd h2u1.symm hc_ne0
      · simpa using ha
    exact hnot4 ((addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 0) hp₂ hp2 u).mpr
      ⟨by simpa using hu1_ord, by simp [hu2]⟩)
  have hne_p_edge : ∀ w ∈ W, (-u.1, w - u.2) ≠ u := by
    intro w hw h
    have hw_ord : addOrderOf w = p₂ := (Finset.mem_filter.mp hw).2
    have h1 : -u.1 = u.1 := congrArg Prod.fst h
    have h2 : w - u.2 = u.2 := congrArg Prod.snd h
    have hu1 : 2 • u.1 = 0 := by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp h1.symm
    have hw_eq : 2 • u.2 = w := by rw [two_nsmul]; exact eq_sub_iff_add_eq.mp h2.symm
    have hpu2 : p₂ • u.2 = 0 := (odd_prime_nsmul_two_nsmul_eq_zero_iff hp₂ hp2 u.2).mp
      (by rw [hw_eq]; exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hw_ord]))
    exact hnot0 ⟨hu1, hpu2⟩
  have hnbr : G.neighborFinset u =
      insert (c - u.1, -u.2) (W.image fun w ↦ (-u.1, w - u.2)) := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image,
      poeAddGraph_two_pow_prod_prime_pow_adj_iff hp₂ hp2 hn₁]
    constructor
    · rintro ⟨hne, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · left
        exact Prod.ext (eq_sub_of_add_eq' h1) (eq_neg_of_add_eq_zero_right h2)
      · right
        refine ⟨u.2 + v.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, ?_⟩
        exact Prod.ext (eq_neg_of_add_eq_zero_right h1).symm (by ring)
    · rintro (rfl | ⟨w, hw, rfl⟩)
      · exact ⟨hne_two_edge.symm, Or.inl ⟨by ring, by simp⟩⟩
      · have hw_ord : addOrderOf w = p₂ := (Finset.mem_filter.mp hw).2
        refine ⟨(hne_p_edge w hw).symm, Or.inr ⟨by simp, ?_⟩⟩
        simpa using hw_ord
  have hnotmem : (c - u.1, -u.2) ∉ W.image (fun w ↦ (-u.1, w - u.2)) := by
    rw [Finset.mem_image]
    rintro ⟨w, _, h⟩
    have h1 : -u.1 = c - u.1 := congrArg Prod.fst h
    exact hc_ne0 (by
      have : c + (-u.1) = 0 + (-u.1) := by
        calc c + (-u.1) = c - u.1 := (sub_eq_add_neg c u.1).symm
          _ = -u.1 := h1.symm
          _ = 0 + (-u.1) := (zero_add _).symm
      exact add_right_cancel this)
  have hinj : Function.Injective (fun w : ZMod (p₂ ^ n₂) ↦ (-u.1, w - u.2)) := by
    intro w₁ w₂ h
    have : w₁ - u.2 = w₂ - u.2 := congrArg Prod.snd h
    exact sub_left_inj.mp this
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr,
    Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ hinj, hW_card]
  have hp1 : 1 ≤ p₂ := hp₂.one_le
  omega

/-- `\label{adjacency 3}` (`POE_GROUP_WISE.tex`, lines 1455–1461):
elements of order `2 ^ k₁` (`3 ≤ k₁`) are adjacent only to elements of order `2 ^ k₁` or
`2 ^ k₁ * p₂`. -/
theorem poeAddGraph_two_pow_prod_prime_pow_adj_of_order_two_pow {p₂ n₁ n₂ k₁ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) (hn₁ : 1 ≤ n₁) (hk₁ : 3 ≤ k₁)
    {x y : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)} (hx : addOrderOf x = 2 ^ k₁)
    (hadj : (poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))).Adj x y) :
    addOrderOf y = 2 ^ k₁ ∨ addOrderOf y = 2 ^ k₁ * p₂ := by
  have hx' := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := k₁) (k₂ := 0) hp₂ hp2 x).mp
    (by simpa using hx)
  rcases hx' with ⟨hx1, hx2⟩
  rw [pow_zero, AddMonoid.addOrderOf_eq_one_iff] at hx2
  rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff hp₂ hp2 hn₁] at hadj
  rcases hadj with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hy1 : y.1 = ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) - x.1 := eq_sub_of_add_eq' h1
    have hy2 : y.2 = 0 := by rw [hx2, zero_add] at h2; exact h2
    have hord1 : addOrderOf y.1 = 2 ^ k₁ := by
      rw [hy1]
      exact (order_two_add_eq_order_self hn₁ (by omega : 2 ≤ k₁) hx1).2
    refine Or.inl ?_
    have := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := k₁) (k₂ := 0) hp₂ hp2 y).mpr
      ⟨hord1, by simp [hy2]⟩
    simpa using this
  · have hy1 : y.1 = -x.1 := eq_neg_of_add_eq_zero_right h1
    have hy2_ord : addOrderOf y.2 = p₂ := by simpa [hx2] using h2
    refine Or.inr ?_
    have := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := k₁) (k₂ := 1) hp₂ hp2 y).mpr
      ⟨by rw [hy1, addOrderOf_neg]; exact hx1, by simpa using hy2_ord⟩
    simpa using this

/-- In `ZMod (2 ^ n₁)` (`1 ≤ n₁`), an element `x₁` of order `2 ^ k₁` (`3 ≤ k₁`) produces four
pairwise distinct vertices `x₁`, `-x₁`, `2 ^ (n₁ - 1) - x₁`, and `2 ^ (n₁ - 1) + x₁`. -/
theorem order_two_pow_four_distinct {n₁ k₁ : ℕ} (hn₁ : 1 ≤ n₁) (hk₁ : 3 ≤ k₁)
    {x₁ : ZMod (2 ^ n₁)} (hx₁ : addOrderOf x₁ = 2 ^ k₁) :
    let c₂ : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁))
    x₁ ≠ -x₁ ∧ x₁ ≠ c₂ - x₁ ∧ x₁ ≠ c₂ + x₁ ∧
      -x₁ ≠ c₂ - x₁ ∧ -x₁ ≠ c₂ + x₁ ∧ c₂ - x₁ ≠ c₂ + x₁ := by
  let c₂ : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁))
  have hc₂_ord : addOrderOf c₂ = 2 := (addOrderOf_eq_two_zmod_two_pow_iff hn₁ c₂).mpr rfl
  have hc₂_ne : c₂ ≠ 0 := fun h0 ↦ by rw [h0, addOrderOf_zero] at hc₂_ord; omega
  have hc₂_neg : -c₂ = c₂ := neg_eq_iff_add_eq_zero.mpr
    (by rw [← two_nsmul]; exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hc₂_ord]))
  have h2x_ne0 : 2 • x₁ ≠ 0 := fun h0 ↦ by
    have hd := hx₁ ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0
    have hle : 2 ^ k₁ ≤ 2 ^ 1 := by simpa using Nat.le_of_dvd (by decide) hd
    have hlt : 2 ^ 1 < 2 ^ k₁ := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have h2x_nec : 2 • x₁ ≠ c₂ := fun hc ↦ by
    have h4 : 4 • x₁ = 0 := by
      rw [show 4 = 2 * 2 by norm_num, mul_nsmul, hc]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hc₂_ord])
    have hd := hx₁ ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr h4
    have hle : 2 ^ k₁ ≤ 2 ^ 2 := by simpa using Nat.le_of_dvd (by decide) hd
    have hlt : 2 ^ 2 < 2 ^ k₁ := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have h12 : x₁ ≠ -x₁ := fun h ↦ h2x_ne0 (by
    rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp h)
  have h13 : x₁ ≠ c₂ - x₁ := fun h ↦ h2x_nec (by
    rw [two_nsmul]; exact eq_sub_iff_add_eq.mp h)
  have h14 : x₁ ≠ c₂ + x₁ := fun h ↦ hc₂_ne (by
    have : 0 + x₁ = c₂ + x₁ := (zero_add x₁).trans h
    exact (add_right_cancel this).symm)
  have h23 : -x₁ ≠ c₂ - x₁ := fun h ↦ hc₂_ne (by
    have : 0 + (-x₁) = c₂ + (-x₁) := by simpa [sub_eq_add_neg] using h
    exact (add_right_cancel this).symm)
  have h24 : -x₁ ≠ c₂ + x₁ := fun h ↦ h2x_nec (by
    rw [two_nsmul, ← hc₂_neg]
    exact eq_neg_iff_add_eq_zero.mpr (by
      calc x₁ + x₁ + c₂ = x₁ + (c₂ + x₁) := by ring
        _ = x₁ + (-x₁) := by rw [← h]
        _ = 0 := add_neg_cancel _))
  have h34 : c₂ - x₁ ≠ c₂ + x₁ := fun h ↦
    h12 ((add_left_cancel (by rw [sub_eq_add_neg] at h; exact h) : -x₁ = x₁).symm)
  exact ⟨h12, h13, h14, h23, h24, h34⟩

private lemma order_two_pow_supp_closed {p₂ n₁ n₂ : ℕ} (hp₂ : p₂.Prime) (hp2 : 2 < p₂)
    (hn₁ : 1 ≤ n₁) (x₁ : ZMod (2 ^ n₁)) :
    ∀ ⦃u v : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)⦄,
      u ∈ {z : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂) |
        z.1 ∈ ({x₁, -x₁, ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) - x₁,
          ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) + x₁} : Set (ZMod (2 ^ n₁))) ∧
        p₂ • z.2 = 0} →
      (poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))).Adj u v →
      v ∈ {z : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂) |
        z.1 ∈ ({x₁, -x₁, ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) - x₁,
          ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) + x₁} : Set (ZMod (2 ^ n₁))) ∧
        p₂ • z.2 = 0} := by
  let c₂ : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁))
  have hc₂_ord : addOrderOf c₂ = 2 := (addOrderOf_eq_two_zmod_two_pow_iff hn₁ c₂).mpr rfl
  have hc₂_neg : -c₂ = c₂ := neg_eq_iff_add_eq_zero.mpr
    (by rw [← two_nsmul]; exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hc₂_ord]))
  rintro u v ⟨hu1, hu2⟩ hadj
  rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff hp₂ hp2 hn₁] at hadj
  rcases hadj with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · have hv1 : v.1 = c₂ - u.1 := eq_sub_of_add_eq' h1
    have hv2 : v.2 = -u.2 := eq_neg_of_add_eq_zero_right h2
    refine ⟨?_, by rw [hv2, smul_neg, hu2, neg_zero]⟩
    rw [hv1]
    rcases hu1 with h | h | h | h
    · rw [h]; exact Or.inr (Or.inr (Or.inl rfl))
    · rw [h, sub_neg_eq_add]; exact Or.inr (Or.inr (Or.inr rfl))
    · rw [h, sub_sub_cancel]; exact Or.inl rfl
    · rw [h, show c₂ - (c₂ + x₁) = -x₁ by ring]; exact Or.inr (Or.inl rfl)
  · have hv1 : v.1 = -u.1 := eq_neg_of_add_eq_zero_right h1
    have hpv : p₂ • (u.2 + v.2) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [h2])
    have hv2 : p₂ • v.2 = 0 := by rw [nsmul_add, hu2, zero_add] at hpv; exact hpv
    refine ⟨?_, hv2⟩
    rw [hv1]
    rcases hu1 with h | h | h | h
    · rw [h]; exact Or.inr (Or.inl rfl)
    · rw [h, neg_neg]; exact Or.inl rfl
    · rw [h, show -(c₂ - x₁) = -c₂ + x₁ by ring, hc₂_neg]
      exact Or.inr (Or.inr (Or.inr rfl))
    · rw [h, show -(c₂ + x₁) = -c₂ - x₁ by ring, hc₂_neg]
      exact Or.inr (Or.inr (Or.inl rfl))

private lemma order_two_pow_induce_connected {p₂ n₁ n₂ k₁ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hk₁ : 3 ≤ k₁)
    {x : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)} (hx : addOrderOf x = 2 ^ k₁) :
    let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
    let c₂ : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁))
    let S : Set (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)) :=
      {z | z.1 ∈ ({x.1, -x.1, c₂ - x.1, c₂ + x.1} : Set (ZMod (2 ^ n₁))) ∧ p₂ • z.2 = 0}
    (G.induce S).Connected := by
  have hx' := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := k₁) (k₂ := 0) hp₂ hp2 x).mp
    (by simpa using hx)
  rcases hx' with ⟨hx1, hx2⟩
  rw [pow_zero, AddMonoid.addOrderOf_eq_one_iff] at hx2
  let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
  let c₂ : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁))
  let A : Set (ZMod (2 ^ n₁)) := {x.1, -x.1, c₂ - x.1, c₂ + x.1}
  let S : Set (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)) := {z | z.1 ∈ A ∧ p₂ • z.2 = 0}
  have hc₂_ord : addOrderOf c₂ = 2 := (addOrderOf_eq_two_zmod_two_pow_iff hn₁ c₂).mpr rfl
  have hc₂_neg : -c₂ = c₂ := neg_eq_iff_add_eq_zero.mpr
    (by rw [← two_nsmul]; exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hc₂_ord]))
  obtain ⟨h12, h13, _, _, _, h34⟩ := order_two_pow_four_distinct hn₁ hk₁ hx1
  have hA1 : x.1 ∈ A := Or.inl rfl
  have hA2 : -x.1 ∈ A := Or.inr (Or.inl rfl)
  have hA3 : c₂ - x.1 ∈ A := Or.inr (Or.inr (Or.inl rfl))
  have hA4 : c₂ + x.1 ∈ A := Or.inr (Or.inr (Or.inr rfl))
  let y₀ : ZMod (p₂ ^ n₂) := ((p₂ ^ (n₂ - 1) : ℕ) : ZMod (p₂ ^ n₂))
  have hy₀_ord : addOrderOf y₀ = p₂ := by
    dsimp [y₀]
    rw [ZMod.addOrderOf_coe _ (pow_ne_zero n₂ hp₂.ne_zero),
      Nat.gcd_eq_right (Nat.pow_dvd_pow p₂ (Nat.sub_le n₂ 1)),
      show p₂ ^ n₂ = p₂ ^ (n₂ - 1) * p₂ by rw [← pow_succ, Nat.sub_add_cancel hn₂],
      Nat.mul_div_cancel_left _ (pow_pos hp₂.pos _)]
  have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ by
    rw [h0, addOrderOf_zero] at hy₀_ord; exact hp₂.ne_one hy₀_ord.symm
  have hy₀_smul : p₂ • y₀ = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hy₀_ord])
  have hadj_pair : ∀ (a : ZMod (2 ^ n₁)) (ha : a ∈ A) (hna : -a ∈ A), a ≠ -a →
      (G.induce S).Reachable ⟨(a, 0), ha, smul_zero p₂⟩ ⟨(-a, 0), hna, smul_zero p₂⟩ := by
    intro a ha hna hne
    have h1 : (G.induce S).Adj ⟨(a, 0), ha, smul_zero p₂⟩ ⟨(-a, y₀), hna, hy₀_smul⟩ := by
      change G.Adj (a, 0) (-a, y₀)
      rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff_isAddPEdge hp₂ hp2]
      refine Or.inr ((poeAddGraph_two_pow_prod_prime_pow_isAddPEdge_prime_iff hp₂ hp2 _ _).mpr ?_)
      exact ⟨fun h ↦ hy₀_ne (congrArg Prod.snd h).symm, by simp, by simpa using hy₀_ord⟩
    have h2 : (G.induce S).Adj ⟨(-a, y₀), hna, hy₀_smul⟩ ⟨(a, y₀), ha, hy₀_smul⟩ := by
      change G.Adj (-a, y₀) (a, y₀)
      rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff_isAddPEdge hp₂ hp2]
      refine Or.inr ((poeAddGraph_two_pow_prod_prime_pow_isAddPEdge_prime_iff hp₂ hp2 _ _).mpr ?_)
      refine ⟨fun h ↦ hne.symm (congrArg Prod.fst h), by simp, ?_⟩
      rw [← two_nsmul]
      exact addOrderOf_two_nsmul_of_prime hp₂ hp2 hy₀_ord
    have h3 : (G.induce S).Adj ⟨(a, y₀), ha, hy₀_smul⟩ ⟨(-a, 0), hna, smul_zero p₂⟩ := by
      change G.Adj (a, y₀) (-a, 0)
      rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff_isAddPEdge hp₂ hp2]
      refine Or.inr ((poeAddGraph_two_pow_prod_prime_pow_isAddPEdge_prime_iff hp₂ hp2 _ _).mpr ?_)
      exact ⟨fun h ↦ hy₀_ne (congrArg Prod.snd h), by simp, by simpa using hy₀_ord⟩
    exact (Adj.reachable h1).trans ((Adj.reachable h2).trans (Adj.reachable h3))
  have r_x_nx : (G.induce S).Reachable ⟨(x.1, 0), hA1, smul_zero p₂⟩
      ⟨(-x.1, 0), hA2, smul_zero p₂⟩ := hadj_pair x.1 hA1 hA2 h12
  have r_x_cx : (G.induce S).Reachable ⟨(x.1, 0), hA1, smul_zero p₂⟩
      ⟨(c₂ - x.1, 0), hA3, smul_zero p₂⟩ := by
    refine Adj.reachable ?_
    change G.Adj (x.1, 0) (c₂ - x.1, 0)
    rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff_isAddPEdge hp₂ hp2]
    refine Or.inl ((poeAddGraph_two_pow_prod_prime_pow_isAddPEdge_two_iff hp₂ hp2 hn₁ _ _).mpr
      ⟨fun h ↦ h13 (congrArg Prod.fst h), by ring, by simp⟩)
  have r_cx_ncx : (G.induce S).Reachable ⟨(c₂ - x.1, 0), hA3, smul_zero p₂⟩
      ⟨(c₂ + x.1, 0), hA4, smul_zero p₂⟩ := by
    have hneg3 : -(c₂ - x.1) = c₂ + x.1 := by
      rw [show -(c₂ - x.1) = -c₂ + x.1 by ring, hc₂_neg]
    have hr := hadj_pair (c₂ - x.1) hA3 (by rw [hneg3]; exact hA4) (by rw [hneg3]; exact h34)
    simpa [hneg3] using hr
  have r_x_cax := r_x_cx.trans r_cx_ncx
  have hreach_base : ∀ z (hz : z ∈ S),
      (G.induce S).Reachable ⟨(x.1, 0), hA1, smul_zero p₂⟩ ⟨z, hz⟩ := by
    rintro ⟨z1, z2⟩ ⟨hz1, hz2⟩
    dsimp only [A] at hz1
    by_cases hz20 : z2 = 0
    · subst hz20
      rcases hz1 with rfl | rfl | rfl | rfl
      · exact Reachable.refl _
      · exact r_x_nx
      · exact r_x_cx
      · exact r_x_cax
    · have hz2_ord : addOrderOf z2 = p₂ :=
        (addOrderOf_eq_prime_iff_zmod hp₂ z2).mpr ⟨hz20, hz2⟩
      have step : ∀ (a b : ZMod (2 ^ n₁)) (ha : a ∈ A) (hb : b ∈ A), b = -a →
          (G.induce S).Adj ⟨(a, 0), ha, smul_zero p₂⟩ ⟨(b, z2), hb, hz2⟩ := by
        intro a b _ _ rfl
        change G.Adj (a, 0) (-a, z2)
        rw [poeAddGraph_two_pow_prod_prime_pow_adj_iff_isAddPEdge hp₂ hp2]
        refine Or.inr ((poeAddGraph_two_pow_prod_prime_pow_isAddPEdge_prime_iff hp₂ hp2 _ _).mpr
          ⟨fun h ↦ hz20 (congrArg Prod.snd h).symm, by simp, by simpa using hz2_ord⟩)
      rcases hz1 with rfl | rfl | rfl | rfl
      · exact r_x_nx.trans (Adj.reachable (step (-x.1) x.1 hA2 hA1 (neg_neg x.1).symm))
      · exact Adj.reachable (step x.1 (-x.1) hA1 hA2 rfl)
      · exact r_x_cax.trans (Adj.reachable (step (c₂ + x.1) (c₂ - x.1) hA4 hA3 (by
          rw [show -(c₂ + x.1) = -c₂ - x.1 by ring, hc₂_neg])))
      · exact r_x_cx.trans (Adj.reachable (step (c₂ - x.1) (c₂ + x.1) hA3 hA4 (by
          rw [show -(c₂ - x.1) = -c₂ + x.1 by ring, hc₂_neg])))
  exact
    { preconnected := fun a b ↦ (hreach_base a.1 a.2).symm.trans (hreach_base b.1 b.2)
      nonempty := ⟨⟨x, hA1, by simp [hx2]⟩⟩ }

private lemma order_two_pow_component_counts {p₂ n₁ n₂ k₁ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂] (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hk₁ : 3 ≤ k₁)
    {x : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)} (hx : addOrderOf x = 2 ^ k₁)
    (hsupp : ((poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))).connectedComponentMk x).supp =
      {z | z.1 ∈ ({x.1, -x.1, ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) - x.1,
        ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁)) + x.1} : Set (ZMod (2 ^ n₁))) ∧ p₂ • z.2 = 0}) :
    let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
    Nat.card (G.connectedComponentMk x) = 4 * p₂ ∧
      Nat.card {z // z ∈ (G.connectedComponentMk x).supp ∧ addOrderOf z = 2 ^ k₁} = 4 ∧
      Nat.card {z // z ∈ (G.connectedComponentMk x).supp ∧ addOrderOf z = 2 ^ k₁ * p₂} =
        4 * (p₂ - 1) ∧
      (∀ y ∈ (G.connectedComponentMk x).supp, G.degree y = p₂) := by
  classical
  have hx' := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := k₁) (k₂ := 0) hp₂ hp2 x).mp
    (by simpa using hx)
  rcases hx' with ⟨hx1, _⟩
  let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
  let c₂ : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁))
  let A : Set (ZMod (2 ^ n₁)) := {x.1, -x.1, c₂ - x.1, c₂ + x.1}
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := order_two_pow_four_distinct hn₁ hk₁ hx1
  let Af : Finset (ZMod (2 ^ n₁)) := {x.1, -x.1, c₂ - x.1, c₂ + x.1}
  have hAf_card : Af.card = 4 := by
    rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13, h14⟩),
      Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h23, h24⟩),
      Finset.card_pair h34]
  let Ωp : Finset (ZMod (p₂ ^ n₂)) := Finset.univ.filter fun w ↦ p₂ • w = 0
  have hΩp_card : Ωp.card = p₂ := by
    have : Fact p₂.Prime := ⟨hp₂⟩
    simpa [Ωp] using card_filter_prime_pow_nsmul_eq_zero_zmod (p := p₂) (n := n₂) (k := 1) hn₂
  let Wp : Finset (ZMod (p₂ ^ n₂)) := Finset.univ.filter fun w ↦ addOrderOf w = p₂
  have hWp_card : Wp.card = p₂ - 1 := by
    have hdvdp : p₂ ∣ p₂ ^ n₂ := by simpa using Nat.pow_dvd_pow p₂ hn₂
    dsimp [Wp]
    rw [card_filter_addOrderOf_zmod_eq_totient hdvdp, Nat.totient_prime hp₂]
  have hAf_ord : ∀ a ∈ Af, addOrderOf a = 2 ^ k₁ := by
    intro a ha
    simp only [Af, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact hx1
    · simpa using hx1
    · exact (order_two_add_eq_order_self hn₁ (by omega : 2 ≤ k₁) hx1).2
    · exact (order_two_add_eq_order_self hn₁ (by omega : 2 ≤ k₁) hx1).1
  have hcard : Nat.card (G.connectedComponentMk x) = 4 * p₂ := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have heq : (Finset.univ.filter fun z ↦ z ∈ G.connectedComponentMk x) = Af ×ˢ Ωp := by
      ext ⟨z1, z2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Af, Ωp]
      change (z1, z2) ∈ (G.connectedComponentMk x).supp ↔ _
      rw [hsupp]
      simp [c₂]
    rw [heq, Finset.card_product, hAf_card, hΩp_card]
  have hcard_ord1 :
      Nat.card {z // z ∈ (G.connectedComponentMk x).supp ∧ addOrderOf z = 2 ^ k₁} = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have heq : (Finset.univ.filter fun z ↦
          z ∈ (G.connectedComponentMk x).supp ∧ addOrderOf z = 2 ^ k₁) =
        Af ×ˢ ({(0 : ZMod (p₂ ^ n₂))} : Finset (ZMod (p₂ ^ n₂))) := by
      ext ⟨z1, z2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton]
      rw [hsupp]
      constructor
      · rintro ⟨⟨hz1, _⟩, hord⟩
        have hz' := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := k₁) (k₂ := 0) hp₂ hp2
          (z1, z2)).mp (by simpa using hord)
        exact ⟨by simpa [Af, c₂] using hz1,
          AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hz'.2)⟩
      · rintro ⟨hz1, rfl⟩
        refine ⟨⟨by simpa [Af, c₂] using hz1, smul_zero p₂⟩, ?_⟩
        have := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := k₁) (k₂ := 0) hp₂ hp2
          (z1, (0 : ZMod (p₂ ^ n₂)))).mpr ⟨hAf_ord z1 hz1, by simp⟩
        simpa using this
    rw [heq, Finset.card_product, Finset.card_singleton, mul_one, hAf_card]
  have hcard_ord2 :
      Nat.card {z // z ∈ (G.connectedComponentMk x).supp ∧ addOrderOf z = 2 ^ k₁ * p₂} =
        4 * (p₂ - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have heq : (Finset.univ.filter fun z ↦
          z ∈ (G.connectedComponentMk x).supp ∧ addOrderOf z = 2 ^ k₁ * p₂) =
        Af ×ˢ Wp := by
      ext ⟨z1, z2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Wp]
      rw [hsupp]
      constructor
      · rintro ⟨⟨hz1, _⟩, hord⟩
        have hz' := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := k₁) (k₂ := 1) hp₂ hp2
          (z1, z2)).mp (by simpa using hord)
        exact ⟨by simpa [Af, c₂] using hz1, by simpa using hz'.2⟩
      · rintro ⟨hz1, hz2⟩
        refine ⟨⟨by simpa [Af, c₂] using hz1,
          addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rw [hz2])⟩, ?_⟩
        have := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := k₁) (k₂ := 1) hp₂ hp2
          (z1, z2)).mpr ⟨hAf_ord z1 hz1, by simpa using hz2⟩
        simpa using this
    rw [heq, Finset.card_product, hAf_card, hWp_card]
  have hdeg : ∀ y ∈ (G.connectedComponentMk x).supp, G.degree y = p₂ := by
    intro y hy
    rw [hsupp] at hy
    rcases hy with ⟨hy1, _⟩
    have hy1_ord : addOrderOf y.1 = 2 ^ k₁ := hAf_ord y.1 (by simpa [Af, c₂] using hy1)
    have hnot0 : ¬ (2 • y.1 = 0 ∧ p₂ • y.2 = 0) := fun ⟨h2, _⟩ ↦ by
      have hd := hy1_ord ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2
      have hle : 2 ^ k₁ ≤ 2 ^ 1 := by simpa using Nat.le_of_dvd (by decide) hd
      have hlt : 2 ^ 1 < 2 ^ k₁ := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have hnot4 : addOrderOf y ≠ 4 := fun h4 ↦ by
      have h4' := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := 2) (k₂ := 0) hp₂ hp2
        y).mp (by simpa using h4)
      rw [hy1_ord] at h4'
      have hinj := Nat.pow_right_injective (by omega : 1 < 2) h4'.1
      omega
    exact poeAddGraph_two_pow_prod_prime_pow_degree_eq_prime hp₂ hp2 hn₁ hn₂ hnot0 hnot4
  exact ⟨hcard, hcard_ord1, hcard_ord2, hdeg⟩

/-- `\label{adjacency 4}` (`POE_GROUP_WISE.tex`, lines 1467–1497):
for `3 ≤ k₁`, every connected component of `poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))`
contains either `0` or `4` elements of order `2 ^ k₁`; any component containing an element `x`
of order `2 ^ k₁` has support `{x.1, -x.1, 2^(n₁-1) - x.1, 2^(n₁-1) + x.1} × {w | p₂ • w = 0}`,
cardinality `4 * p₂`, contains `4` elements of order `2 ^ k₁` and `4 * (p₂ - 1)` elements of
order `2 ^ k₁ * p₂`, and is `p₂`-regular. -/
theorem poeAddGraph_two_pow_prod_prime_pow_component_order_two_pow {p₂ n₁ n₂ k₁ : ℕ}
    (hp₂ : p₂.Prime) (hp2 : 2 < p₂) [NeZero p₂] (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hk₁ : 3 ≤ k₁) :
    let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
    let c₂ : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁))
    (∀ c : G.ConnectedComponent,
        Nat.card {z // z ∈ c.supp ∧ addOrderOf z = 2 ^ k₁} = 0 ∨
          Nat.card {z // z ∈ c.supp ∧ addOrderOf z = 2 ^ k₁} = 4) ∧
      (∀ {x : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)}, addOrderOf x = 2 ^ k₁ →
        (G.connectedComponentMk x).supp =
            {z | z.1 ∈ ({x.1, -x.1, c₂ - x.1, c₂ + x.1} : Set (ZMod (2 ^ n₁))) ∧
              p₂ • z.2 = 0} ∧
          Nat.card (G.connectedComponentMk x) = 4 * p₂ ∧
          Nat.card {z // z ∈ (G.connectedComponentMk x).supp ∧ addOrderOf z = 2 ^ k₁} = 4 ∧
          Nat.card {z // z ∈ (G.connectedComponentMk x).supp ∧ addOrderOf z = 2 ^ k₁ * p₂} =
            4 * (p₂ - 1) ∧
          (∀ y ∈ (G.connectedComponentMk x).supp, G.degree y = p₂) ∧
          ∀ [(G.connectedComponentMk x).toSimpleGraph.LocallyFinite],
            (G.connectedComponentMk x).toSimpleGraph.IsRegularOfDegree p₂) := by
  classical
  let G := poeAddGraph (ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂))
  let c₂ : ZMod (2 ^ n₁) := ((2 ^ (n₁ - 1) : ℕ) : ZMod (2 ^ n₁))
  have hcomp_x : ∀ {x : ZMod (2 ^ n₁) × ZMod (p₂ ^ n₂)}, addOrderOf x = 2 ^ k₁ →
      (G.connectedComponentMk x).supp =
          {z | z.1 ∈ ({x.1, -x.1, c₂ - x.1, c₂ + x.1} : Set (ZMod (2 ^ n₁))) ∧
            p₂ • z.2 = 0} ∧
        Nat.card (G.connectedComponentMk x) = 4 * p₂ ∧
        Nat.card {z // z ∈ (G.connectedComponentMk x).supp ∧ addOrderOf z = 2 ^ k₁} = 4 ∧
        Nat.card {z // z ∈ (G.connectedComponentMk x).supp ∧ addOrderOf z = 2 ^ k₁ * p₂} =
          4 * (p₂ - 1) ∧
        (∀ y ∈ (G.connectedComponentMk x).supp, G.degree y = p₂) ∧
        ∀ [(G.connectedComponentMk x).toSimpleGraph.LocallyFinite],
          (G.connectedComponentMk x).toSimpleGraph.IsRegularOfDegree p₂ := by
    intro x hx
    have hx' := (addOrderOf_prod_eq_two_pow_mul_prime_pow_iff (k₁ := k₁) (k₂ := 0) hp₂ hp2 x).mp
      (by simpa using hx)
    have hx2 : x.2 = 0 := AddMonoid.addOrderOf_eq_one_iff.mp (by simpa using hx'.2)
    have hx_mem : x ∈ {z | z.1 ∈ ({x.1, -x.1, c₂ - x.1, c₂ + x.1} : Set (ZMod (2 ^ n₁))) ∧
        p₂ • z.2 = 0} := ⟨Or.inl rfl, by simp [hx2]⟩
    have hsupp := connectedComponent_supp_eq_of_closed
      (order_two_pow_induce_connected hp₂ hp2 hn₁ hn₂ hk₁ hx)
      (order_two_pow_supp_closed hp₂ hp2 hn₁ x.1) hx_mem
    obtain ⟨hcard, h1, h2, hdeg⟩ :=
      order_two_pow_component_counts hp₂ hp2 hn₁ hn₂ hk₁ hx hsupp
    have hreg : ∀ [(G.connectedComponentMk x).toSimpleGraph.LocallyFinite],
        (G.connectedComponentMk x).toSimpleGraph.IsRegularOfDegree p₂ := fun v ↦ by
      rw [degree_connectedComponent_toSimpleGraph _ v]
      exact hdeg v.1 v.2
    exact ⟨hsupp, hcard, h1, h2, hdeg, hreg⟩
  refine ⟨fun c ↦ ?_, fun hx ↦ hcomp_x hx⟩
  by_cases hne : ∃ z, z ∈ c.supp ∧ addOrderOf z = 2 ^ k₁
  · obtain ⟨x, hx1, hx2⟩ := hne
    have hceq : c = G.connectedComponentMk x := ((ConnectedComponent.mem_supp_iff c x).mp hx1).symm
    rw [hceq]
    exact Or.inr (hcomp_x hx2).2.2.1
  · have : IsEmpty {z // z ∈ c.supp ∧ addOrderOf z = 2 ^ k₁} := ⟨fun ⟨z, hz⟩ ↦ hne ⟨z, hz⟩⟩
    exact Or.inl Nat.card_of_isEmpty

end HigherOrderComponents

end Papers.arxiv_2603_19669
