module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai-Silviu Lazorec, "On the strong
   domination relation of order sequences for some group extensions", arXiv:2610.24950v1,
   https://arxiv.org/abs/2610.24950v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Order.OrderSequence
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Strong Order Domination for Coprime Abelian Extensions and Section 2 Lemmas

This module formalizes Theorem 1.1 (Cameron–Dey [4, Theorem 8], recalled in Section 1 to frame
Question 31) and records the exact paper-level entrypoints for Lemmas 2.2, 2.3, and 2.4 of
Mihai-Silviu Lazorec, *On the strong domination relation of order sequences for some group
extensions* (`arXiv:2610.24950`):

* `theorem_1_1`: if $G$ and $H$ are finite groups of coprime orders, $G$ is abelian, and
  $1 \to G \xrightarrow{\iota} K \xrightarrow{\pi} H \to 1$ is any group extension of $G$ by $H$,
  then $\mathrm{os}(G \times H)$ strongly dominates $\mathrm{os}(K)$.
* `theorem_1_1_semidirect`: specialization of Theorem 1.1 to any semidirect product
  $G \rtimes_\varphi H$ with $G$ finite abelian and $\gcd(|G|, |H|) = 1$.
* `lemma_2_2_i`, `lemma_2_2_ii`, `lemma_2_3`, `lemma_2_4`: exact Section 2 lemmas on commuting
  coprime-order products and obstructions to strong order-sequence domination.

## Source correspondence

* `arXiv:2610.24950`
  `On_the_strong_domination_relation_of_order_sequences_for_some_group_extensions.tex`:
  * Section 1, Theorem 1.1 (line 46): `theorem_1_1`, `theorem_1_1_semidirect`.
  * Section 2, Lemma 2.2(i)–(ii) (lines 77–81): `lemma_2_2_i`, `lemma_2_2_ii`.
  * Section 2, Lemma 2.3 (line 85): `lemma_2_3`.
  * Section 2, Lemma 2.4 (lines 90–94): `lemma_2_4`.
-/

@[expose] public section

namespace Papers.arxiv_2610_24950

section CoprimeAbelianExtensions

private def conjProdWord {K : Type*} [Group K] (a b : K) : ℕ → K
  | 0 => 1
  | t + 1 => conjProdWord a b t * (b ^ t * a * (b ^ t)⁻¹)

private lemma mul_pow_eq_conjProdWord {K : Type*} [Group K] (a b : K) :
    ∀ t : ℕ, (a * b) ^ t = conjProdWord a b t * b ^ t
  | 0 => by simp [conjProdWord]
  | t + 1 => by
    rw [pow_succ, mul_pow_eq_conjProdWord a b t, conjProdWord, pow_succ]
    calc conjProdWord a b t * b ^ t * (a * b)
        = conjProdWord a b t * (b ^ t * a * ((b ^ t)⁻¹ * b ^ t)) * b := by simp [mul_assoc]
      _ = conjProdWord a b t * (b ^ t * a * (b ^ t)⁻¹) * (b ^ t * b) := by simp [mul_assoc]

private lemma conjProdWord_mem {K : Type*} [Group K] {N : Subgroup K} [hN : N.Normal]
    {a : K} (ha : a ∈ N) (b : K) :
    ∀ t : ℕ, conjProdWord a b t ∈ N
  | 0 => N.one_mem
  | t + 1 => N.mul_mem (conjProdWord_mem ha b t) (hN.conj_mem a ha (b ^ t))

private lemma conjProdWord_pow_eq_one {K : Type*} [Group K] {N : Subgroup K} [hN : N.Normal]
    (hcomm : ∀ x ∈ N, ∀ y ∈ N, Commute x y) {a : K} (ha : a ∈ N) {d : ℕ} (had : a ^ d = 1)
    (b : K) :
    ∀ t : ℕ, (conjProdWord a b t) ^ d = 1
  | 0 => one_pow d
  | t + 1 => by
    have hw : conjProdWord a b t ∈ N := conjProdWord_mem ha b t
    have hc : b ^ t * a * (b ^ t)⁻¹ ∈ N := hN.conj_mem a ha (b ^ t)
    rw [conjProdWord, (hcomm _ hw _ hc).mul_pow, conjProdWord_pow_eq_one hcomm ha had b t,
      one_mul, ← MulAut.conj_apply, ← map_pow, had, map_one]

/-- **Theorem 1.1** (Cameron–Dey [4, Theorem 8]): Let $G$ and $H$ be finite groups of coprime
orders with $G$ abelian, and let $1 \to G \xrightarrow{\iota} K \xrightarrow{\pi} H \to 1$ be any
extension of $G$ by $H$. Then $\mathrm{os}(G \times H)$ strongly dominates $\mathrm{os}(K)$. -/
theorem theorem_1_1 {G H K : Type*} [CommGroup G] [Group H] [Group K]
    [Finite G] [Finite H]
    (hcop : Nat.Coprime (Nat.card G) (Nat.card H))
    (ι : G →* K) (π : K →* H) (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hexact : π.ker = ι.range) :
    Group.osStronglyDominates (G × H) K := by
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite H
  have hpowG : ∀ x : G, x ^ Nat.card G = 1 := fun x ↦ by
    rw [Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  have hcomm_ker : ∀ x ∈ π.ker, ∀ y ∈ π.ker, Commute x y := by
    intro x hx y hy
    rw [hexact] at hx hy
    obtain ⟨gx, rfl⟩ := hx
    obtain ⟨gy, rfl⟩ := hy
    change ι gx * ι gy = ι gy * ι gx
    rw [← map_mul, ← map_mul, mul_comm]
  let liftH : H → K := fun h ↦
    let k₀ := Classical.choose (hπ h)
    let u : ℤ := Nat.gcdA (Nat.card G) (orderOf h)
    k₀ ^ ((Nat.card G : ℤ) * u)
  have hπ_lift : ∀ h : H, π (liftH h) = h := fun h ↦ by
    dsimp only [liftH]
    set k₀ := Classical.choose (hπ h)
    have hk₀ : π k₀ = h := Classical.choose_spec (hπ h)
    have hdvd : orderOf h ∣ Nat.card H := by
      rw [Nat.card_eq_fintype_card]
      exact orderOf_dvd_card
    have hcop_h : Nat.Coprime (Nat.card G) (orderOf h) := hcop.coprime_dvd_right hdvd
    have hbez : (1 : ℤ) = (Nat.card G : ℤ) * Nat.gcdA (Nat.card G) (orderOf h) +
        (orderOf h : ℤ) * Nat.gcdB (Nat.card G) (orderOf h) := by
      have h0 := Nat.gcd_eq_gcd_ab (Nat.card G) (orderOf h)
      rwa [hcop_h.gcd_eq_one, Nat.cast_one] at h0
    rw [map_zpow, hk₀]
    calc
      h ^ ((Nat.card G : ℤ) * Nat.gcdA (Nat.card G) (orderOf h))
        = h ^ ((Nat.card G : ℤ) * Nat.gcdA (Nat.card G) (orderOf h)) *
            (h ^ (orderOf h : ℤ)) ^ Nat.gcdB (Nat.card G) (orderOf h) := by
          rw [zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
      _ = h ^ ((Nat.card G : ℤ) * Nat.gcdA (Nat.card G) (orderOf h) +
            (orderOf h : ℤ) * Nat.gcdB (Nat.card G) (orderOf h)) := by
          rw [← zpow_mul, ← zpow_add]
      _ = h := by rw [← hbez, zpow_one]
  have hpow_lift : ∀ h : H, (liftH h) ^ orderOf h = 1 := fun h ↦ by
    dsimp only [liftH]
    set k₀ := Classical.choose (hπ h)
    have hk₀ : π k₀ = h := Classical.choose_spec (hπ h)
    have hmem : k₀ ^ orderOf h ∈ ι.range := by
      rw [← hexact, MonoidHom.mem_ker, map_pow, hk₀, pow_orderOf_eq_one]
    obtain ⟨g₀, hg₀⟩ := hmem
    have hk₀_pow : k₀ ^ (Nat.card G * orderOf h) = 1 := by
      rw [mul_comm, pow_mul, ← hg₀, ← map_pow, hpowG g₀, map_one]
    rw [← zpow_natCast, ← zpow_mul,
      show (Nat.card G : ℤ) * Nat.gcdA (Nat.card G) (orderOf h) * (orderOf h : ℤ) =
        ((Nat.card G * orderOf h : ℕ) : ℤ) * Nat.gcdA (Nat.card G) (orderOf h) by push_cast; ring,
      zpow_mul, zpow_natCast, hk₀_pow, one_zpow]
  have hleft_mem : ∀ k : K, k * (liftH (π k))⁻¹ ∈ ι.range := fun k ↦ by
    rw [← hexact, MonoidHom.mem_ker, map_mul, map_inv, hπ_lift, mul_inv_cancel]
  let f : G × H ≃ K :=
    { toFun := fun p ↦ ι p.1 * liftH p.2
      invFun := fun k ↦ (Classical.choose (hleft_mem k), π k)
      left_inv := fun ⟨g, h⟩ ↦ by
        have hπ_gh : π (ι g * liftH h) = h := by
          have hιg : ι g ∈ π.ker := hexact.symm ▸ ⟨g, rfl⟩
          rw [map_mul, MonoidHom.mem_ker.mp hιg, one_mul, hπ_lift]
        refine Prod.ext ?_ hπ_gh
        apply hι
        have hspec := Classical.choose_spec (hleft_mem (ι g * liftH h))
        calc ι (Classical.choose (hleft_mem (ι g * liftH h)))
            = ι g * liftH h * (liftH (π (ι g * liftH h)))⁻¹ := hspec
          _ = ι g * liftH h * (liftH h)⁻¹ := by rw [hπ_gh]
          _ = ι g := by rw [mul_inv_cancel_right]
      right_inv := fun k ↦ by
        dsimp only
        rw [Classical.choose_spec (hleft_mem k), inv_mul_cancel_right] }
  refine ⟨f, fun ⟨g, h⟩ ↦ ?_⟩
  have hd_dvd : orderOf g ∣ Nat.card G := by
    rw [Nat.card_eq_fintype_card]
    exact orderOf_dvd_card
  have hm_dvd : orderOf h ∣ Nat.card H := by
    rw [Nat.card_eq_fintype_card]
    exact orderOf_dvd_card
  have hcop_dm : Nat.Coprime (orderOf g) (orderOf h) :=
    (hcop.coprime_dvd_left hd_dvd).coprime_dvd_right hm_dvd
  have hord_prod : orderOf (g, h) = orderOf g * orderOf h := by
    rw [Prod.orderOf_mk, hcop_dm.lcm_eq_mul]
  rw [hord_prod]
  refine orderOf_dvd_of_pow_eq_one ?_
  change (ι g * liftH h) ^ (orderOf g * orderOf h) = 1
  have hιg_ker : ι g ∈ π.ker := hexact.symm ▸ ⟨g, rfl⟩
  have hιg_pow : (ι g) ^ orderOf g = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
  rw [mul_comm (orderOf g) (orderOf h), pow_mul, mul_pow_eq_conjProdWord, hpow_lift h, mul_one]
  exact conjProdWord_pow_eq_one hcomm_ker hιg_ker hιg_pow (liftH h) (orderOf h)

/-- Semidirect-product specialization of Theorem 1.1: for any finite abelian group $G$, finite
group $H$ of order coprime to $|G|$, and action $\varphi : H \to^* \mathrm{Aut}(G)$, the order
sequence of $G \times H$ strongly dominates that of $G \rtimes_\varphi H$. -/
theorem theorem_1_1_semidirect {G H : Type*} [CommGroup G] [Group H] [Finite G] [Finite H]
    (hcop : Nat.Coprime (Nat.card G) (Nat.card H)) (φ : H →* MulAut G) :
    Group.osStronglyDominates (G × H) (G ⋊[φ] H) :=
  theorem_1_1 hcop SemidirectProduct.inl SemidirectProduct.rightHom
    SemidirectProduct.inl_injective SemidirectProduct.rightHom_surjective
    SemidirectProduct.range_inl_eq_ker_rightHom.symm

end CoprimeAbelianExtensions

section SectionTwoGeneralLemmas

/-- **Lemma 2.2(i)**: If $x, y \in G$ commute and have coprime orders $m$ and $n$, then
$\mathrm{ord}(x y) = m n$. -/
theorem lemma_2_2_i {G : Type*} [Group G] {m n : ℕ} (hcop : Nat.Coprime m n) {x y : G}
    (hcomm : x * y = y * x) (hx : orderOf x = m) (hy : orderOf y = n) :
    orderOf (x * y) = m * n :=
  (Commute.orderOf_mul_eq_mul_orderOf_of_coprime hcomm (by rwa [hx, hy])).trans (by rw [hx, hy])

/-- **Lemma 2.2(ii)**: If $\gcd(m, n) = 1$ and $\mathrm{ord}(g) = m n$ in a group $G$, then there
exist unique $x, y \in G$ such that $g = x y = y x$, $\mathrm{ord}(x) = m$, and
$\mathrm{ord}(y) = n$. -/
theorem lemma_2_2_ii {G : Type*} [Group G] {m n : ℕ} (hcop : Nat.Coprime m n) {g : G}
    (hg : orderOf g = m * n) :
    ∃! p : G × G, g = p.1 * p.2 ∧ p.1 * p.2 = p.2 * p.1 ∧ orderOf p.1 = m ∧ orderOf p.2 = n :=
  Group.existsUnique_mul_of_orderOf_eq_mul_of_coprime hcop hg

/-- **Lemma 2.3**: If $\mathrm{os}(G)$ does not dominate $\mathrm{os}(H)$, then $\mathrm{os}(G)$
does not strongly dominate $\mathrm{os}(H)$. -/
theorem lemma_2_3 {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hnot : ¬ Group.osDominates G H) :
    ¬ Group.osStronglyDominates G H :=
  Group.not_osStronglyDominates_of_not_osDominates hnot

/-- **Lemma 2.4**: If $|G| = |H|$ and $|M_d(G)| < |M_d(H)|$ for some $d \in \mathbb{N}$ (in
particular for any divisor $d \mid |G|$), then $\mathrm{os}(G)$ does not strongly dominate
$\mathrm{os}(H)$. -/
theorem lemma_2_4 {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (hcard : Nat.card G = Nat.card H) {d : ℕ}
    (hlt : Nat.card {x : G // d ∣ orderOf x} < Nat.card {y : H // d ∣ orderOf y}) :
    ¬ Group.osStronglyDominates G H :=
  Group.not_osStronglyDominates_of_orderMultipleCount_lt hcard hlt

end SectionTwoGeneralLemmas

end Papers.arxiv_2610_24950

end
