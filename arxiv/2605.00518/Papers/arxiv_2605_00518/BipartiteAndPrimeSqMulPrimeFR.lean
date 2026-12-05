module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bui Phuoc Minh, Songpon Sriwongsa, "Quantum
   fractional revival on zero-divisor graphs over $\mathbb{Z}_n$", arXiv:2605.00518,
   https://arxiv.org/abs/2605.00518. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00518.ZeroDivisorFractionalRevival

/-!
# Fractional Revival in Bipartite Zero-Divisor Graphs and $\Gamma(\mathbb{Z}_{p^2 q})$

This module formalizes Theorem 5.18 (`\label{fr-bipartite}`) and Theorem 5.20
(`\label{no-fr-p2q}`) of Bui Phuoc Minh and Songpon Sriwongsa's *"Quantum fractional revival on
zero-divisor graphs over $\mathbb{Z}_n$"* (`arXiv:2605.00518v1`) under standard Lean axioms:

1. **Absence of fractional revival in `Γ(ℤ_{p^2 q})` (`\label{no-fr-p2q}`)**:
   - `isConnected_zeroDivisorGraph_prime_sq_mul_prime`: connectedness of `Γ(ℤ_{p^2 q})` for
     distinct primes `p, q`.
   - `not_isPeriodicAt_zeroDivisorGraph_prime_sq_mul_prime`: no vertex of `Γ(ℤ_{p^2 q})` is
     periodic.
   - `not_hasProperFractionalRevival_zeroDivisorGraph_prime_sq_mul_prime`: no pair of vertices of
     `Γ(ℤ_{p^2 q})` admits proper fractional revival.
   - `not_hasFractionalRevival_zeroDivisorGraph_prime_sq_mul_prime`: for distinct primes `p, q`,
     `Γ(ℤ_{p^2 q})` does not admit fractional revival between any pair of distinct vertices.
2. **Bipartite zero-divisor graph FR classification (`\label{fr-bipartite}`)**:
   - `isPeriodicGraph_zeroDivisorGraph_of_isBipartite_iff`: for composite `n > 4` with
     `Γ(ℤ_n)` bipartite, `Γ(ℤ_n)` is periodic if and only if `n ≠ 4q` for an odd prime `q`.
   - `exists_hasProperFractionalRevival_zeroDivisorGraph_of_isBipartite_iff`: for composite `n > 4`
     with `Γ(ℤ_n)` bipartite, `Γ(ℤ_n)` exhibits proper fractional revival if and only if
     `n ∈ {8, 9, 3q}` (`q ≠ 3` prime).

## Main declarations

- `isConnected_zeroDivisorGraph_prime_sq_mul_prime`
- `not_isPeriodicAt_zeroDivisorGraph_prime_sq_mul_prime`
- `not_hasProperFractionalRevival_zeroDivisorGraph_prime_sq_mul_prime`
- `not_hasFractionalRevival_zeroDivisorGraph_prime_sq_mul_prime`
- `isPeriodicGraph_zeroDivisorGraph_of_isBipartite_iff`
- `exists_hasProperFractionalRevival_zeroDivisorGraph_of_isBipartite_iff`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.00518v1`):
- Theorem 5.18 (`\label{fr-bipartite}`, lines 1107–1125):
  `isPeriodicGraph_zeroDivisorGraph_of_isBipartite_iff`,
  `exists_hasProperFractionalRevival_zeroDivisorGraph_of_isBipartite_iff`.
- Theorem 5.20 (`\label{no-fr-p2q}`, lines 1415–1432):
  `not_hasFractionalRevival_zeroDivisorGraph_prime_sq_mul_prime`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2605_00518

section PrimeSqMulPrimeAndBipartiteFR

private lemma not_isBipartite_of_triangle {V : Type*} {G : SimpleGraph V}
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x) :
    ¬ G.IsBipartite := by
  rintro ⟨c⟩
  have h1 := c.valid hxy
  have h2 := c.valid hyz
  have h3 := c.valid hzx
  generalize c x = cx, c y = cy, c z = cz at h1 h2 h3
  fin_cases cx <;> fin_cases cy <;> fin_cases cz <;> simp_all

private lemma zdg_adj_of_gcd_and_dvd_mul {n a b : ℕ} [NeZero n]
    (ha1 : 1 < Nat.gcd a n) (han_gcd : Nat.gcd a n < n) (han : a < n)
    (hb1 : 1 < Nat.gcd b n) (hbn_gcd : Nat.gcd b n < n) (hbn : b < n)
    (hab : a ≠ b) (hmul : n ∣ a * b) :
    (SimpleGraph.zeroDivisorGraph (ZMod n)).Adj
      ⟨(a : ZMod n), by
        rw [ZMod.mem_nonZeroZeroDivisors_iff_gcd, ZMod.val_natCast_of_lt han]
        exact ⟨ha1, han_gcd⟩⟩
      ⟨(b : ZMod n), by
        rw [ZMod.mem_nonZeroZeroDivisors_iff_gcd, ZMod.val_natCast_of_lt hbn]
        exact ⟨hb1, hbn_gcd⟩⟩ := by
  have hne_mod : (a : ZMod n) ≠ (b : ZMod n) := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt han, ZMod.val_natCast_of_lt hbn] at hval
    exact hab hval
  rw [SimpleGraph.zeroDivisorGraph_adj]
  refine ⟨fun h ↦ hne_mod (congrArg Subtype.val h), ?_⟩
  dsimp; norm_cast
  exact (ZMod.natCast_eq_zero_iff (a * b) n).mpr hmul

private lemma not_isBipartite_zeroDivisorGraph_of_prime_pow_mul_other {p k m : ℕ}
    (hp : p.Prime) (hk_pos : 1 ≤ k) (hm_gt1 : 1 < m) (hcop : Nat.Coprime p m)
    (hbip : (SimpleGraph.zeroDivisorGraph (ZMod (p ^ k * m))).IsBipartite) :
    (∃ q : ℕ, q.Prime ∧ p ≠ q ∧ p ^ k * m = p * q) ∨
      (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ p ^ k * m = 4 * q) := by
  set q := m.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : m ≠ 1)
  have hq_dvd_m : q ∣ m := Nat.minFac_dvd m
  have hpq : p ≠ q := fun heq ↦ by
    rw [heq] at hcop
    exact hq.ne_one (hcop.eq_one_of_dvd hq_dvd_m)
  by_cases hmq : m = q
  · clear_value q
    have hqm : q = m := hmq.symm
    subst hqm
    rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
    · rw [pow_one]
      exact Or.inl ⟨q, hq, hpq, rfl⟩
    · by_cases hp2 : p = 2
      · subst hp2
        exact Or.inr ⟨q, hq, hpq.symm, rfl⟩
      · exfalso
        have hnz : NeZero (p ^ 2 * q) := ⟨mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero⟩
        have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hpq_lt : p * q < p ^ 2 * q :=
          Nat.mul_lt_mul_of_pos_right (by nlinarith) hq.pos
        have h2pq_lt : 2 * p * q < p ^ 2 * q :=
          Nat.mul_lt_mul_of_pos_right (by nlinarith) hq.pos
        have hp2_lt : p ^ 2 < p ^ 2 * q := lt_mul_of_one_lt_right (pow_pos hp.pos 2) hq.one_lt
        have hgcd_pq : Nat.gcd (p * q) (p ^ 2 * q) = p * q := Nat.gcd_eq_left ⟨p, by ring⟩
        have hgcd_2pq : Nat.gcd (2 * p * q) (p ^ 2 * q) = p * q := by
          rw [show 2 * p * q = 2 * (p * q) by ring, show p ^ 2 * q = p * (p * q) by ring,
            Nat.gcd_mul_right,
            (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2p ↦
              hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p).symm).gcd_eq_one,
            one_mul]
        have hgcd_p2 : Nat.gcd (p ^ 2) (p ^ 2 * q) = p ^ 2 := Nat.gcd_eq_left ⟨q, rfl⟩
        have h1_pq : 1 < Nat.gcd (p * q) (p ^ 2 * q) := by
          rw [hgcd_pq]; nlinarith [hp.two_le, hq.two_le]
        have h2_pq : Nat.gcd (p * q) (p ^ 2 * q) < p ^ 2 * q := by
          rw [hgcd_pq]; exact hpq_lt
        have h1_2pq : 1 < Nat.gcd (2 * p * q) (p ^ 2 * q) := by
          rw [hgcd_2pq]; nlinarith [hp.two_le, hq.two_le]
        have h2_2pq : Nat.gcd (2 * p * q) (p ^ 2 * q) < p ^ 2 * q := by
          rw [hgcd_2pq]; exact hpq_lt
        have h1_p2 : 1 < Nat.gcd (p ^ 2) (p ^ 2 * q) := by
          rw [hgcd_p2]; exact Nat.one_lt_pow (by decide) hp.one_lt
        have h2_p2 : Nat.gcd (p ^ 2) (p ^ 2 * q) < p ^ 2 * q := by
          rw [hgcd_p2]; exact hp2_lt
        refine not_isBipartite_of_triangle
          (zdg_adj_of_gcd_and_dvd_mul h1_pq h2_pq hpq_lt h1_2pq h2_2pq h2pq_lt
            (by nlinarith [hp.pos, hq.pos]) ⟨2 * q, by ring⟩)
          (zdg_adj_of_gcd_and_dvd_mul h1_2pq h2_2pq h2pq_lt h1_p2 h2_p2 hp2_lt
            (fun h ↦ by
              have : q ∣ p ^ 2 := h ▸ dvd_mul_left q (2 * p)
              exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow this)).symm)
            ⟨2 * p, by ring⟩)
          (zdg_adj_of_gcd_and_dvd_mul h1_p2 h2_p2 hp2_lt h1_pq h2_pq hpq_lt
            (fun h ↦ by
              have : q ∣ p ^ 2 := h ▸ dvd_mul_left q p
              exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow this)).symm)
            ⟨p, by ring⟩) hbip
    · exfalso
      have hnz : NeZero (p ^ k * q) := ⟨mul_ne_zero (pow_ne_zero k hp.ne_zero) hq.ne_zero⟩
      have hpk1_dvd : p ^ (k - 1) * q ∣ p ^ k * q :=
        Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p (by omega)) q
      have hpk2_dvd : p ^ (k - 2) * q ∣ p ^ k * q :=
        Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p (by omega)) q
      have hpk1_lt : p ^ (k - 1) * q < p ^ k * q :=
        Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt (by omega)) hq.pos
      have hpk2_lt : p ^ (k - 2) * q < p ^ k * q :=
        Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt (by omega)) hq.pos
      have hpk_lt : p ^ k < p ^ k * q := lt_mul_of_one_lt_right (pow_pos hp.pos k) hq.one_lt
      have hne_1p : p ^ (k - 1) * q ≠ p ^ k := fun h ↦ by
        have : q ∣ p ^ k := h ▸ dvd_mul_left q _
        exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow this)).symm
      have hne_2p : p ^ (k - 2) * q ≠ p ^ k := fun h ↦ by
        have : q ∣ p ^ k := h ▸ dvd_mul_left q _
        exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow this)).symm
      refine not_isBipartite_of_triangle
        (zdg_adj_of_dvd_mul hpk1_dvd (by nlinarith [Nat.one_le_pow (k - 1) p hp.pos, hq.two_le])
          hpk1_lt hpk2_dvd (by nlinarith [Nat.one_le_pow (k - 2) p hp.pos, hq.two_le]) hpk2_lt
          (by have := Nat.pow_lt_pow_right hp.one_lt (by omega : k - 2 < k - 1); nlinarith [hq.pos])
          (by
            rw [show (p ^ (k - 1) * q) * (p ^ (k - 2) * q) =
              (p ^ k * q) * (p ^ (k - 3) * q) by
                have h1 : p ^ (k - 1) * p ^ (k - 2) = p ^ k * p ^ (k - 3) := by
                  rw [← pow_add, ← pow_add]; congr 1; omega
                calc (p ^ (k - 1) * q) * (p ^ (k - 2) * q)
                    = (p ^ (k - 1) * p ^ (k - 2)) * q * q := by ring
                  _ = (p ^ k * p ^ (k - 3)) * q * q := by rw [h1]
                  _ = (p ^ k * q) * (p ^ (k - 3) * q) := by ring]
            exact dvd_mul_right _ _))
        (zdg_adj_of_dvd_mul hpk2_dvd (by nlinarith [Nat.one_le_pow (k - 2) p hp.pos, hq.two_le])
          hpk2_lt ⟨q, rfl⟩ (Nat.one_lt_pow (by omega) hp.one_lt) hpk_lt hne_2p
          (by
            rw [show (p ^ (k - 2) * q) * p ^ k = (p ^ k * q) * p ^ (k - 2) by ring]
            exact dvd_mul_right _ _))
        (zdg_adj_of_dvd_mul ⟨q, rfl⟩ (Nat.one_lt_pow (by omega) hp.one_lt) hpk_lt
          hpk1_dvd (by nlinarith [Nat.one_le_pow (k - 1) p hp.pos, hq.two_le]) hpk1_lt
          hne_1p.symm
          (by
            rw [show p ^ k * (p ^ (k - 1) * q) = (p ^ k * q) * p ^ (k - 1) by ring]
            exact dvd_mul_right _ _)) hbip
  · clear_value q
    obtain ⟨r, rfl⟩ := hq_dvd_m
    have hr_gt1 : 1 < r := by
      rcases (by omega : r = 0 ∨ r = 1 ∨ 1 < r) with h0 | h1 | hr
      · subst h0; simp at hm_gt1
      · subst h1; simp at hmq
      · exact hr
    by_cases hqr_eq : q = r
    · subst hqr_eq
      rw [← sq] at hbip
      rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
      · by_cases hq2 : q = 2
        · subst hq2
          exact Or.inr ⟨p, hp, hpq, by ring⟩
        · exfalso
          have hnz : NeZero (p ^ 1 * q ^ 2) :=
            ⟨mul_ne_zero (pow_ne_zero 1 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
          have hq3 : 3 ≤ q := by have := hq.two_le; omega
          have hpq_lt : p * q < p ^ 1 * q ^ 2 := by
            rw [pow_one, sq]
            exact Nat.mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left hq.pos hq.one_lt) hp.pos
          have h2pq_lt : 2 * p * q < p ^ 1 * q ^ 2 := by
            rw [pow_one, sq, mul_assoc 2 p q, mul_comm 2 (p * q), ← mul_assoc p q q]
            exact Nat.mul_lt_mul_of_pos_left (by omega : 2 < q) (Nat.mul_pos hp.pos hq.pos)
          have hq2_lt : q ^ 2 < p ^ 1 * q ^ 2 := by
            rw [pow_one]; exact lt_mul_of_one_lt_left (pow_pos hq.pos 2) hp.one_lt
          have hgcd_pq : Nat.gcd (p * q) (p ^ 1 * q ^ 2) = p * q :=
            Nat.gcd_eq_left ⟨q, by rw [pow_one]; ring⟩
          have hgcd_2pq : Nat.gcd (2 * p * q) (p ^ 1 * q ^ 2) = p * q := by
            rw [pow_one, show 2 * p * q = (p * q) * 2 by ring,
              show p * q ^ 2 = (p * q) * q by ring, Nat.gcd_mul_left,
              (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2q ↦
                hq2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2q).symm).gcd_eq_one,
              mul_one]
          have hgcd_q2 : Nat.gcd (q ^ 2) (p ^ 1 * q ^ 2) = q ^ 2 :=
            Nat.gcd_eq_left ⟨p, by rw [pow_one]; ring⟩
          have h1_pq : 1 < Nat.gcd (p * q) (p ^ 1 * q ^ 2) := by
            rw [hgcd_pq]; nlinarith [hp.two_le, hq.two_le]
          have h2_pq : Nat.gcd (p * q) (p ^ 1 * q ^ 2) < p ^ 1 * q ^ 2 := by
            rw [hgcd_pq]; exact hpq_lt
          have h1_2pq : 1 < Nat.gcd (2 * p * q) (p ^ 1 * q ^ 2) := by
            rw [hgcd_2pq]; nlinarith [hp.two_le, hq.two_le]
          have h2_2pq : Nat.gcd (2 * p * q) (p ^ 1 * q ^ 2) < p ^ 1 * q ^ 2 := by
            rw [hgcd_2pq]; exact hpq_lt
          have h1_q2 : 1 < Nat.gcd (q ^ 2) (p ^ 1 * q ^ 2) := by
            rw [hgcd_q2]; exact Nat.one_lt_pow (by decide) hq.one_lt
          have h2_q2 : Nat.gcd (q ^ 2) (p ^ 1 * q ^ 2) < p ^ 1 * q ^ 2 := by
            rw [hgcd_q2]; exact hq2_lt
          refine not_isBipartite_of_triangle
            (zdg_adj_of_gcd_and_dvd_mul h1_pq h2_pq hpq_lt h1_2pq h2_2pq h2pq_lt (by nlinarith)
              (by rw [pow_one]; exact ⟨2 * p, by ring⟩))
            (zdg_adj_of_gcd_and_dvd_mul h1_2pq h2_2pq h2pq_lt h1_q2 h2_q2 hq2_lt
              (fun h ↦ by
                rw [sq] at h
                have h2p_eq : 2 * p = q := Nat.mul_right_cancel hq.pos h
                have hqdvd : q ∣ 2 * p := ⟨1, by omega⟩
                rcases hq.dvd_mul.mp hqdvd with hq2' | hqp
                · rcases Nat.prime_two.eq_one_or_self_of_dvd q hq2' with hq1 | hq2_eq
                  · exact hq.ne_one hq1
                  · exact hq2 hq2_eq
                · exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm)
              (by rw [pow_one]; exact ⟨2 * q, by ring⟩))
            (zdg_adj_of_gcd_and_dvd_mul h1_q2 h2_q2 hq2_lt h1_pq h2_pq hpq_lt
              (fun h ↦ by
                rw [sq] at h
                exact hpq (Nat.mul_right_cancel hq.pos h.symm))
              (by rw [pow_one]; exact ⟨q, by ring⟩)) hbip
      · exfalso
        have hnz : NeZero (p ^ k * q ^ 2) :=
          ⟨mul_ne_zero (pow_ne_zero k hp.ne_zero) (pow_ne_zero 2 hq.ne_zero)⟩
        have h1_dvd : p ^ (k - 1) * q ^ 2 ∣ p ^ k * q ^ 2 :=
          Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p (by omega)) _
        have h2_dvd : p ^ k * q ∣ p ^ k * q ^ 2 :=
          Nat.mul_dvd_mul_left _ ⟨q, sq q⟩
        have h3_dvd : p ^ (k - 1) * q ∣ p ^ k * q ^ 2 :=
          Nat.mul_dvd_mul (Nat.pow_dvd_pow p (by omega)) ⟨q, sq q⟩
        have h1_lt : p ^ (k - 1) * q ^ 2 < p ^ k * q ^ 2 :=
          Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt (by omega)) (pow_pos hq.pos 2)
        have h2_lt : p ^ k * q < p ^ k * q ^ 2 :=
          Nat.mul_lt_mul_of_pos_left (by rw [sq]; exact lt_mul_of_one_lt_left hq.pos hq.one_lt)
            (pow_pos hp.pos k)
        have h3_lt : p ^ (k - 1) * q < p ^ k * q ^ 2 :=
          lt_trans (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt (by omega)) hq.pos)
            h2_lt
        have hne_12 : p ^ (k - 1) * q ^ 2 ≠ p ^ k * q := fun h ↦ by
          have : q ^ 2 ∣ p ^ k * q := h ▸ dvd_mul_left (q ^ 2) _
          have hq_dvd : q ∣ p ^ k := by
            rw [sq, mul_comm (p ^ k) q] at this
            exact (Nat.mul_dvd_mul_iff_left hq.pos).mp this
          exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq_dvd)).symm
        have hne_23 : p ^ k * q ≠ p ^ (k - 1) * q := fun h ↦ by
          have h1 := Nat.mul_right_cancel hq.pos h
          exact (Nat.pow_lt_pow_right hp.one_lt (by omega : k - 1 < k)).ne' h1
        have hne_31 : p ^ (k - 1) * q ≠ p ^ (k - 1) * q ^ 2 := fun h ↦ by
          have h1 := Nat.mul_left_cancel (pow_pos hp.pos (k - 1)) h
          rw [sq] at h1; nlinarith [hq.two_le]
        refine not_isBipartite_of_triangle
          (zdg_adj_of_dvd_mul h1_dvd
            (by nlinarith [Nat.one_le_pow (k - 1) p hp.pos,
              Nat.one_lt_pow (by decide : 2 ≠ 0) hq.one_lt])
            h1_lt h2_dvd
            (by nlinarith [Nat.one_le_pow k p hp.pos, hq.two_le]) h2_lt hne_12
            (by
              rw [show (p ^ (k - 1) * q ^ 2) * (p ^ k * q) =
                (p ^ k * q ^ 2) * (p ^ (k - 1) * q) by ring]
              exact dvd_mul_right _ _))
          (zdg_adj_of_dvd_mul h2_dvd
            (by nlinarith [Nat.one_le_pow k p hp.pos, hq.two_le]) h2_lt h3_dvd
            (by nlinarith [Nat.one_le_pow (k - 1) p hp.pos, hq.two_le]) h3_lt hne_23
            (by
              rw [show (p ^ k * q) * (p ^ (k - 1) * q) =
                (p ^ k * q ^ 2) * p ^ (k - 1) by ring]
              exact dvd_mul_right _ _))
          (zdg_adj_of_dvd_mul h3_dvd
            (by nlinarith [Nat.one_le_pow (k - 1) p hp.pos, hq.two_le]) h3_lt h1_dvd
            (by nlinarith [Nat.one_le_pow (k - 1) p hp.pos,
              Nat.one_lt_pow (by decide : 2 ≠ 0) hq.one_lt])
            h1_lt hne_31
            (by
              rw [show (p ^ (k - 1) * q) * (p ^ (k - 1) * q ^ 2) =
                (p ^ k * q ^ 2) * (p ^ (k - 2) * q) by
                  have h1 : p ^ (k - 1) * p ^ (k - 1) = p ^ k * p ^ (k - 2) := by
                    rw [← pow_add, ← pow_add]; congr 1; omega
                  calc (p ^ (k - 1) * q) * (p ^ (k - 1) * q ^ 2)
                      = (p ^ (k - 1) * p ^ (k - 1)) * q ^ 2 * q := by ring
                    _ = (p ^ k * p ^ (k - 2)) * q ^ 2 * q := by rw [h1]
                    _ = (p ^ k * q ^ 2) * (p ^ (k - 2) * q) := by ring]
              exact dvd_mul_right _ _)) hbip
    · exfalso
      have hnz : NeZero (p ^ k * (q * r)) :=
        ⟨mul_ne_zero (pow_ne_zero k hp.ne_zero) (mul_ne_zero hq.ne_zero (by omega))⟩
      have h1_lt : p ^ (k - 1) * (q * r) < p ^ k * (q * r) :=
        Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hp.one_lt (by omega))
          (mul_pos hq.pos (by omega))
      have h2_lt : p ^ k * r < p ^ k * (q * r) :=
        Nat.mul_lt_mul_of_pos_left (lt_mul_of_one_lt_left (by omega) hq.one_lt) (pow_pos hp.pos k)
      have h3_lt : p ^ k * q < p ^ k * (q * r) :=
        Nat.mul_lt_mul_of_pos_left (lt_mul_of_one_lt_right hq.pos hr_gt1) (pow_pos hp.pos k)
      have hne_12 : p ^ (k - 1) * (q * r) ≠ p ^ k * r := fun h ↦ by
        have h1 : (p ^ (k - 1) * r) * q = (p ^ (k - 1) * r) * p := by
          calc (p ^ (k - 1) * r) * q = p ^ (k - 1) * (q * r) := by ring
            _ = p ^ k * r := h
            _ = (p ^ (k - 1) * p) * r := by
                rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
            _ = (p ^ (k - 1) * r) * p := by ring
        exact hpq (Nat.mul_left_cancel (mul_pos (pow_pos hp.pos (k - 1)) (by omega)) h1).symm
      have hne_13 : p ^ (k - 1) * (q * r) ≠ p ^ k * q := fun h ↦ by
        have : p ^ k ∣ p ^ (k - 1) * (q * r) := h ▸ dvd_mul_right (p ^ k) q
        have h1 : p ^ k = p ^ (k - 1) * p := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
        rw [h1] at this
        have hp_dvd_qr : p ∣ q * r :=
          (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (k - 1))).mp this
        exact hp.ne_one (hcop.eq_one_of_dvd hp_dvd_qr)
      refine not_isBipartite_of_triangle
        (zdg_adj_of_dvd_mul (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p (by omega)) _)
          (by nlinarith [Nat.one_le_pow (k - 1) p hp.pos, hq.two_le, hr_gt1]) h1_lt
          (Nat.mul_dvd_mul_left _ ⟨q, mul_comm q r⟩)
          (by nlinarith [Nat.one_le_pow k p hp.pos, hr_gt1]) h2_lt hne_12
          (by
            rw [show (p ^ (k - 1) * (q * r)) * (p ^ k * r) =
              (p ^ k * (q * r)) * (p ^ (k - 1) * r) by ring]
            exact dvd_mul_right _ _))
        (zdg_adj_of_dvd_mul (Nat.mul_dvd_mul_left _ ⟨q, mul_comm q r⟩)
          (by nlinarith [Nat.one_le_pow k p hp.pos, hr_gt1]) h2_lt
          (Nat.mul_dvd_mul_left _ ⟨r, rfl⟩)
          (by nlinarith [Nat.one_le_pow k p hp.pos, hq.two_le]) h3_lt
          (fun h ↦ hqr_eq (Nat.mul_left_cancel (pow_pos hp.pos k) h).symm)
          (by
            rw [show (p ^ k * r) * (p ^ k * q) =
              (p ^ k * (q * r)) * p ^ k by ring]
            exact dvd_mul_right _ _))
        (zdg_adj_of_dvd_mul (Nat.mul_dvd_mul_left _ ⟨r, rfl⟩)
          (by nlinarith [Nat.one_le_pow k p hp.pos, hq.two_le]) h3_lt
          (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p (by omega)) _)
          (by nlinarith [Nat.one_le_pow (k - 1) p hp.pos, hq.two_le, hr_gt1]) h1_lt
          hne_13.symm
          (by
            rw [show (p ^ k * q) * (p ^ (k - 1) * (q * r)) =
              (p ^ k * (q * r)) * (p ^ (k - 1) * q) by ring]
            exact dvd_mul_right _ _)) hbip

/-- **Bajaj–Panigrahi Theorem 2.3 (`main.tex` lines 1068–1069, 1114–1115)**: for composite `n > 4`
(`4 < n`, `¬ n.Prime`, i.e., `|V(Γ(ℤ_n))| ≥ 2`), `Γ(ℤ_n)` is bipartite if and only if
`n ∈ {8, 9, pq, 4q}` where `p, q` are distinct primes and `q ≠ 2`. -/
theorem isBipartite_zeroDivisorGraph_iff {n : ℕ} (hn4 : 4 < n) (hnp : ¬ n.Prime) [NeZero n] :
    (SimpleGraph.zeroDivisorGraph (ZMod n)).IsBipartite ↔
      n = 8 ∨ n = 9 ∨
        (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ n = p * q) ∨
        (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ n = 4 * q) := by
  constructor
  · intro hbip
    set p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
    set k := n.factorization p
    have hk_pos : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp (by omega) (Nat.minFac_dvd n)
    have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
    have hcop_all : Nat.Coprime p (n / p ^ k) := Nat.coprime_ordCompl hp (by omega : n ≠ 0)
    clear_value p k
    clear ‹NeZero n›
    obtain ⟨m, rfl⟩ := hpk_dvd
    have hm_pos : 0 < m := by
      by_contra! hm0
      have : m = 0 := by omega
      subst this; simp at hn4
    have hcop : Nat.Coprime p m := by
      rwa [Nat.mul_div_cancel_left m (pow_pos hp.pos k)] at hcop_all
    by_cases hm1 : m = 1
    · subst hm1
      rw [mul_one] at hbip hnp hn4
      rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | hk4
      · rw [pow_one] at hnp; exact absurd hp hnp
      · by_cases hp3 : p ≤ 3
        · have hp23 : p = 2 ∨ p = 3 := by have := hp.two_le; omega
          rcases hp23 with rfl | rfl
          · omega
          · exact Or.inr (Or.inl rfl)
        · exfalso
          have hnz : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
          have hp5 : 5 ≤ p := by
            rcases (by omega : p = 4 ∨ 5 ≤ p) with rfl | h5
            · exact absurd hp (by decide)
            · exact h5
          have hp2_lt : p < p ^ 2 := by rw [sq]; nlinarith
          have h2p_lt : 2 * p < p ^ 2 := by rw [sq]; nlinarith
          have h3p_lt : 3 * p < p ^ 2 := by rw [sq]; nlinarith
          have hgcd_p : Nat.gcd p (p ^ 2) = p := Nat.gcd_eq_left ⟨p, sq p⟩
          have hgcd_2p : Nat.gcd (2 * p) (p ^ 2) = p := by
            rw [sq, Nat.gcd_mul_right,
              (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2p ↦ by
                have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p; omega).gcd_eq_one,
              one_mul]
          have hgcd_3p : Nat.gcd (3 * p) (p ^ 2) = p := by
            rw [sq, Nat.gcd_mul_right,
              ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr fun h3p ↦ by
                have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h3p
                omega).gcd_eq_one, one_mul]
          have h1_p : 1 < Nat.gcd p (p ^ 2) := by rw [hgcd_p]; exact hp.one_lt
          have h2_p : Nat.gcd p (p ^ 2) < p ^ 2 := by rw [hgcd_p]; exact hp2_lt
          have h1_2p : 1 < Nat.gcd (2 * p) (p ^ 2) := by rw [hgcd_2p]; exact hp.one_lt
          have h2_2p : Nat.gcd (2 * p) (p ^ 2) < p ^ 2 := by rw [hgcd_2p]; exact hp2_lt
          have h1_3p : 1 < Nat.gcd (3 * p) (p ^ 2) := by rw [hgcd_3p]; exact hp.one_lt
          have h2_3p : Nat.gcd (3 * p) (p ^ 2) < p ^ 2 := by rw [hgcd_3p]; exact hp2_lt
          refine not_isBipartite_of_triangle
            (zdg_adj_of_gcd_and_dvd_mul h1_p h2_p hp2_lt h1_2p h2_2p h2p_lt (by omega) ⟨2, by ring⟩)
            (zdg_adj_of_gcd_and_dvd_mul h1_2p h2_2p h2p_lt h1_3p h2_3p h3p_lt
              (by omega) ⟨6, by ring⟩)
            (zdg_adj_of_gcd_and_dvd_mul h1_3p h2_3p h3p_lt h1_p h2_p hp2_lt (by omega) ⟨3, by ring⟩)
            hbip
      · by_cases hp2 : p = 2
        · subst hp2; exact Or.inl rfl
        · exfalso
          have hnz : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
          have hp3 : 3 ≤ p := by have := hp.two_le; omega
          have hp_lt : p < p ^ 3 := by
            rw [show p ^ 3 = p * p ^ 2 by ring]
            exact lt_mul_of_one_lt_right hp.pos (Nat.one_lt_pow (by decide) hp.one_lt)
          have hp2_lt : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right hp.one_lt (by omega)
          have h2p2_lt : 2 * p ^ 2 < p ^ 3 := by
            calc 2 * p ^ 2 < p * p ^ 2 := Nat.mul_lt_mul_of_pos_right hp3 (pow_pos hp.pos 2)
              _ = p ^ 3 := by ring
          have hgcd_p : Nat.gcd p (p ^ 3) = p := Nat.gcd_eq_left ⟨p ^ 2, by ring⟩
          have hgcd_p2 : Nat.gcd (p ^ 2) (p ^ 3) = p ^ 2 := Nat.gcd_eq_left ⟨p, by ring⟩
          have hgcd_2p2 : Nat.gcd (2 * p ^ 2) (p ^ 3) = p ^ 2 := by
            rw [show p ^ 3 = p * p ^ 2 by ring, Nat.gcd_mul_right,
              (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2p ↦ by
                have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p; omega).gcd_eq_one,
              one_mul]
          have h1_p : 1 < Nat.gcd p (p ^ 3) := by rw [hgcd_p]; exact hp.one_lt
          have h2_p : Nat.gcd p (p ^ 3) < p ^ 3 := by rw [hgcd_p]; exact hp_lt
          have h1_p2 : 1 < Nat.gcd (p ^ 2) (p ^ 3) := by
            rw [hgcd_p2]; exact Nat.one_lt_pow (by decide) hp.one_lt
          have h2_p2 : Nat.gcd (p ^ 2) (p ^ 3) < p ^ 3 := by rw [hgcd_p2]; exact hp2_lt
          have h1_2p2 : 1 < Nat.gcd (2 * p ^ 2) (p ^ 3) := by
            rw [hgcd_2p2]; exact Nat.one_lt_pow (by decide) hp.one_lt
          have h2_2p2 : Nat.gcd (2 * p ^ 2) (p ^ 3) < p ^ 3 := by rw [hgcd_2p2]; exact hp2_lt
          refine not_isBipartite_of_triangle
            (zdg_adj_of_gcd_and_dvd_mul h1_p h2_p hp_lt h1_p2 h2_p2 hp2_lt
              (by nlinarith) ⟨1, by ring⟩)
            (zdg_adj_of_gcd_and_dvd_mul h1_p2 h2_p2 hp2_lt h1_2p2 h2_2p2 h2p2_lt
              (by nlinarith) ⟨2 * p, by ring⟩)
            (zdg_adj_of_gcd_and_dvd_mul h1_2p2 h2_2p2 h2p2_lt h1_p h2_p hp_lt
              (by nlinarith) ⟨2, by ring⟩) hbip
      · exfalso
        have hnz : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
        have hk2_pos : 1 ≤ k - 2 := by omega
        have hpk2_gt1 : 1 < p ^ (k - 2) := Nat.one_lt_pow (by omega) hp.one_lt
        have hpk1_gt : p ^ (k - 2) < p ^ (k - 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
        have hpk1_lt : p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
        have hsum_lt : p ^ (k - 1) + p ^ (k - 2) < p ^ k := by
          have h2le : 2 * p ^ (k - 1) ≤ p ^ k := by
            calc 2 * p ^ (k - 1) ≤ p * p ^ (k - 1) :=
                  Nat.mul_le_mul_right _ hp.two_le
              _ = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
          omega
        have hsum_mem : ((p ^ (k - 1) + p ^ (k - 2) : ℕ) : ZMod (p ^ k)) ∈
            Ring.nonZeroZeroDivisors (ZMod (p ^ k)) := by
          rw [ZMod.mem_nonZeroZeroDivisors_iff_gcd, ZMod.val_natCast_of_lt hsum_lt]
          have hgcd_eq : Nat.gcd (p ^ (k - 1) + p ^ (k - 2)) (p ^ k) = p ^ (k - 2) := by
            have h1 : p ^ (k - 1) + p ^ (k - 2) = p ^ (k - 2) * (p + 1) := by
              rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]; ring
            have h2 : p ^ k = p ^ (k - 2) * p ^ 2 := by
              rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ k)]
            rw [h1, h2, Nat.gcd_mul_left]
            have hcop_p1 : Nat.Coprime (p + 1) (p ^ 2) :=
              (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left p)).pow_right 2
            rw [hcop_p1.gcd_eq_one, mul_one]
          rw [hgcd_eq]
          exact ⟨hpk2_gt1, lt_trans hpk1_gt hpk1_lt⟩
        let a : Ring.nonZeroZeroDivisors (ZMod (p ^ k)) :=
          ⟨((p ^ (k - 1) : ℕ) : ZMod (p ^ k)), ZMod.natCast_mem_nonZeroZeroDivisors
            (Nat.pow_dvd_pow p (by omega)) (lt_trans hpk2_gt1 hpk1_gt) hpk1_lt⟩
        let b : Ring.nonZeroZeroDivisors (ZMod (p ^ k)) :=
          ⟨((p ^ (k - 2) : ℕ) : ZMod (p ^ k)), ZMod.natCast_mem_nonZeroZeroDivisors
            (Nat.pow_dvd_pow p (by omega)) hpk2_gt1 (lt_trans hpk1_gt hpk1_lt)⟩
        let c : Ring.nonZeroZeroDivisors (ZMod (p ^ k)) :=
          ⟨((p ^ (k - 1) + p ^ (k - 2) : ℕ) : ZMod (p ^ k)), hsum_mem⟩
        have hab : (SimpleGraph.zeroDivisorGraph (ZMod (p ^ k))).Adj a b :=
          zdg_adj_of_dvd_mul (Nat.pow_dvd_pow p (by omega)) (lt_trans hpk2_gt1 hpk1_gt) hpk1_lt
            (Nat.pow_dvd_pow p (by omega)) hpk2_gt1 (lt_trans hpk1_gt hpk1_lt)
            (by omega) (by
              rw [← pow_add]
              exact Nat.pow_dvd_pow p (by omega))
        have hbc : (SimpleGraph.zeroDivisorGraph (ZMod (p ^ k))).Adj b c := by
          have hne_bc : b ≠ c := fun h ↦ by
            have hv := congrArg (fun x : Ring.nonZeroZeroDivisors (ZMod (p ^ k)) ↦ x.1.val) h
            dsimp [b, c] at hv
            rw [ZMod.val_natCast_of_lt (lt_trans hpk1_gt hpk1_lt),
              ZMod.val_natCast_of_lt hsum_lt] at hv
            omega
          rw [SimpleGraph.zeroDivisorGraph_adj]
          refine ⟨hne_bc, ?_⟩
          dsimp [b, c]
          norm_cast
          rw [ZMod.natCast_eq_zero_iff, show p ^ (k - 2) * (p ^ (k - 1) + p ^ (k - 2)) =
            p ^ k * (p ^ (k - 3) + p ^ (k - 4)) by
              have h1 : p ^ (k - 2) * p ^ (k - 1) = p ^ k * p ^ (k - 3) := by
                rw [← pow_add, ← pow_add]; congr 1; omega
              have h2 : p ^ (k - 2) * p ^ (k - 2) = p ^ k * p ^ (k - 4) := by
                rw [← pow_add, ← pow_add]; congr 1; omega
              linarith]
          exact dvd_mul_right _ _
        have hca : (SimpleGraph.zeroDivisorGraph (ZMod (p ^ k))).Adj c a := by
          have hne_ca : c ≠ a := fun h ↦ by
            have hv := congrArg (fun x : Ring.nonZeroZeroDivisors (ZMod (p ^ k)) ↦ x.1.val) h
            dsimp [c, a] at hv
            rw [ZMod.val_natCast_of_lt hsum_lt, ZMod.val_natCast_of_lt hpk1_lt] at hv
            omega
          rw [SimpleGraph.zeroDivisorGraph_adj]
          refine ⟨hne_ca, ?_⟩
          dsimp [c, a]
          norm_cast
          rw [ZMod.natCast_eq_zero_iff, show (p ^ (k - 1) + p ^ (k - 2)) * p ^ (k - 1) =
            p ^ k * (p ^ (k - 2) + p ^ (k - 3)) by
              have h1 : p ^ (k - 1) * p ^ (k - 1) = p ^ k * p ^ (k - 2) := by
                rw [← pow_add, ← pow_add]; congr 1; omega
              have h2 : p ^ (k - 2) * p ^ (k - 1) = p ^ k * p ^ (k - 3) := by
                rw [← pow_add, ← pow_add]; congr 1; omega
              linarith]
          exact dvd_mul_right _ _
        exact not_isBipartite_of_triangle hab hbc hca hbip
    · rcases not_isBipartite_zeroDivisorGraph_of_prime_pow_mul_other
        hp hk_pos (by omega : 1 < m) hcop hbip with h1 | h2
      · obtain ⟨q, hq, hpq, hmul⟩ := h1
        exact Or.inr (Or.inr (Or.inl ⟨p, q, hp, hq, hpq, hmul⟩))
      · exact Or.inr (Or.inr (Or.inr h2))
  · rintro (rfl | rfl | ⟨p, q, hp, hq, hpq, rfl⟩ | ⟨q, hq, hq2, rfl⟩)
    · obtain ⟨c⟩ : (SimpleGraph.pathGraph 3).IsBipartite :=
        ⟨SimpleGraph.Coloring.mk (fun i : Fin 3 ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩)
          fun {i j} hadj ↦ by
            rw [SimpleGraph.pathGraph_adj] at hadj
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega⟩
      exact ⟨SimpleGraph.Coloring.mk (fun v ↦ c (zeroDivisorGraphEightIsoPathGraphThree v))
        fun hadj ↦ c.valid (zeroDivisorGraphEightIsoPathGraphThree.map_rel_iff.mpr hadj)⟩
    · obtain ⟨c⟩ : (SimpleGraph.pathGraph 2).IsBipartite :=
        ⟨SimpleGraph.Coloring.mk (fun i : Fin 2 ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩)
          fun {i j} hadj ↦ by
            rw [SimpleGraph.pathGraph_adj] at hadj
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega⟩
      exact ⟨SimpleGraph.Coloring.mk (fun v ↦ c (zeroDivisorGraphNineIsoPathGraphTwo v))
        fun hadj ↦ c.valid (zeroDivisorGraphNineIsoPathGraphTwo.map_rel_iff.mpr hadj)⟩
    · exact SimpleGraph.zeroDivisorGraph_zmod_mul_primes_isBipartite hp hq hpq
    · exact isBipartite_zeroDivisorGraph_four_mul_prime hq hq2

/-- For distinct primes `p` and `q`, `Γ(ℤ_{p^2 q})` is connected. -/
theorem isConnected_zeroDivisorGraph_prime_sq_mul_prime {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) [NeZero (p ^ 2 * q)] :
    (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2 * q))).Connected := by
  let G := SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2 * q))
  have hpq_lt : p * q < p ^ 2 * q :=
    Nat.mul_lt_mul_of_pos_right (by rw [sq]; exact lt_mul_of_one_lt_left hp.pos hp.one_lt) hq.pos
  have hp2_lt : p ^ 2 < p ^ 2 * q := lt_mul_of_one_lt_right (pow_pos hp.pos 2) hq.one_lt
  let u_pq : Ring.nonZeroZeroDivisors (ZMod (p ^ 2 * q)) :=
    ⟨((p * q : ℕ) : ZMod (p ^ 2 * q)), ZMod.natCast_mem_nonZeroZeroDivisors
      ⟨p, by ring⟩ (by nlinarith [hp.two_le, hq.two_le]) hpq_lt⟩
  let u_p2 : Ring.nonZeroZeroDivisors (ZMod (p ^ 2 * q)) :=
    ⟨((p ^ 2 : ℕ) : ZMod (p ^ 2 * q)), ZMod.natCast_mem_nonZeroZeroDivisors
      ⟨q, rfl⟩ (Nat.one_lt_pow (by decide) hp.one_lt) hp2_lt⟩
  have hadj_base : G.Adj u_pq u_p2 :=
    zdg_adj_of_dvd_mul ⟨p, by ring⟩ (by nlinarith [hp.two_le, hq.two_le]) hpq_lt
      ⟨q, rfl⟩ (Nat.one_lt_pow (by decide) hp.one_lt) hp2_lt
      (fun h ↦ by
        have : q ∣ p ^ 2 := h ▸ dvd_mul_left q p
        exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow this)).symm)
      ⟨p, by ring⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨u_pq, fun x ↦ ?_⟩
  have hmem_d := (zdgDivisor (p ^ 2 * q) x).2
  rw [mem_properDivisorsFinset_prime_sq_mul_prime_iff hp hq hpq] at hmem_d
  have hdvd_x : (zdgDivisor (p ^ 2 * q) x).1 ∣ x.1.val := Nat.gcd_dvd_left _ _
  generalize (zdgDivisor (p ^ 2 * q) x).1 = d at hmem_d hdvd_x
  rcases hmem_d with rfl | rfl | rfl | rfl
  · by_cases hxeq : x = u_pq
    · rw [hxeq]
    · have hadj : G.Adj u_pq x := by
        rw [ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul (Ne.symm hxeq)]
        dsimp [u_pq]; rw [ZMod.val_natCast_of_lt hpq_lt]
        obtain ⟨k, hk⟩ := hdvd_x
        exact ⟨k, by rw [hk]; ring⟩
      exact hadj.reachable
  · by_cases hxeq : x = u_p2
    · rw [hxeq]; exact hadj_base.reachable
    · have hadj : G.Adj u_p2 x := by
        rw [ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul (Ne.symm hxeq)]
        dsimp [u_p2]; rw [ZMod.val_natCast_of_lt hp2_lt]
        obtain ⟨k, hk⟩ := hdvd_x
        exact ⟨k, by rw [hk]; ring⟩
      exact hadj_base.reachable.trans hadj.reachable
  · by_cases hxeq : x = u_pq
    · rw [hxeq]
    · have hadj : G.Adj u_pq x := by
        rw [ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul (Ne.symm hxeq)]
        dsimp [u_pq]; rw [ZMod.val_natCast_of_lt hpq_lt]
        obtain ⟨k, hk⟩ := hdvd_x
        exact ⟨p * k, by rw [hk]; ring⟩
      exact hadj.reachable
  · by_cases hxeq : x = u_pq
    · rw [hxeq]
    · have hadj : G.Adj u_pq x := by
        rw [ZMod.zeroDivisorGraph_adj_iff_dvd_val_mul (Ne.symm hxeq)]
        dsimp [u_pq]; rw [ZMod.val_natCast_of_lt hpq_lt]
        obtain ⟨k, hk⟩ := hdvd_x
        exact ⟨q * k, by rw [hk]; ring⟩
      exact hadj.reachable

private lemma isRoot_p2qQuotientIntPoly_of_ne_zero_neg_one {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) [NeZero (p ^ 2 * q)]
    {u : Ring.nonZeroZeroDivisors (ZMod (p ^ 2 * q))} {θ : ℝ}
    (hθ : θ ∈ (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2 * q))).eigenvalueSupport u)
    (hθ0 : θ ≠ 0) (hθm1 : θ ≠ -1) :
    ((p2qQuotientIntPoly p q).map (Int.castRingHom ℝ)).IsRoot θ := by
  have hr := Multiset.mem_toFinset.mp
    ((SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2 * q))).eigenvalueSupport_subset_roots u hθ)
  rw [roots_charpoly_adjMatrix_zeroDivisorGraph (p ^ 2 * q)] at hr
  simp only [Multiset.mem_add, Multiset.mem_replicate] at hr
  rcases hr with (⟨_, rfl⟩ | ⟨_, rfl⟩) | hroot_C
  · exact absurd rfl hθ0
  · exact absurd rfl hθm1
  · have hev : (upsilonSymQuotMatrix (p ^ 2 * q)).charpoly.eval θ = 0 :=
      (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hroot_C
    rw [charpoly_upsilonSymQuotMatrix_prime_sq_mul_prime hp hq hpq] at hev
    exact hev

private lemma two_le_card_eigenvalueSupport_of_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V)
    (u : V) : 2 ≤ (G.eigenvalueSupport u).card := by
  by_contra! hlt
  have hne : (G.eigenvalueSupport u).Nonempty := G.eigenvalueSupport_nonempty u
  have hcard1 : (G.eigenvalueSupport u).card = 1 := by
    have := hne.card_pos; omega
  obtain ⟨θ, hθ_eq⟩ := Finset.card_eq_one.mp hcard1
  have h0 : G.quantumWalk 0 u u = 1 := by simp [G.quantumWalk_zero]
  rw [G.quantumWalk_apply_eq_sum_eigenvalueSupport 0 u u, hθ_eq, Finset.sum_singleton] at h0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    Complex.ofReal_eq_one] at h0
  have hsum_sq : ∑ w : V, (G.spectralProj θ u w) ^ 2 = 1 := by
    have hmul : (G.spectralProj θ * G.spectralProj θ) u u = G.spectralProj θ u u := by
      rw [G.spectralProj_mul_self]
    rw [Matrix.mul_apply] at hmul
    simpa only [sq, (G.spectralProj_isSymm θ).apply, h0] using hmul
  have hcol : G.spectralProj θ *ᵥ Pi.single u 1 = Pi.single u 1 := by
    ext w
    by_cases hwu : w = u
    · subst hwu
      simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_eq_same]
      exact h0
    · simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_eq_of_ne hwu]
      have hle : (G.spectralProj θ u w) ^ 2 ≤ 0 := by
        have hmem : w ∈ (Finset.univ.erase u) := Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ w⟩
        have hsum' := Finset.add_sum_erase Finset.univ (fun x ↦ (G.spectralProj θ u x) ^ 2)
          (Finset.mem_univ u)
        rw [h0, one_pow, hsum_sq] at hsum'
        have hsingle := Finset.single_le_sum (fun x _ ↦ sq_nonneg (G.spectralProj θ u x)) hmem
        linarith
      rw [(G.spectralProj_isSymm θ).apply]
      exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  have heig : G.adjMatrix ℝ *ᵥ Pi.single u 1 = θ • Pi.single u 1 := by
    rw [← hcol, Matrix.mulVec_mulVec, G.adjMatrix_mul_spectralProj θ, Matrix.smul_mulVec]
  have hdiag := congrFun heig u
  simp only [Matrix.mulVec_single_one, Matrix.col_apply, SimpleGraph.adjMatrix_apply,
    SimpleGraph.irrefl, ↓reduceIte, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
    mul_one] at hdiag
  symm at hdiag
  subst hdiag
  rw [zero_smul] at heig
  have ⟨v, hv_ne⟩ : ∃ v : V, v ≠ u := by
    by_contra! hall
    have : Fintype.card V ≤ 1 := Fintype.card_le_one_iff.mpr fun a b ↦ by
      rw [hall a, hall b]
    omega
  obtain ⟨p⟩ := hconn u v
  rcases p with _ | @⟨_, w, _, hadj, _⟩
  · exact hv_ne rfl
  · have hw := congrFun heig w
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, SimpleGraph.adjMatrix_apply,
      hadj.symm, ↓reduceIte, Pi.zero_apply, one_ne_zero] at hw

/-- **Theorem 5.20 (`\label{no-fr-p2q}`, periodicity exclusion)**: for distinct primes `p` and
`q`, no vertex of `Γ(ℤ_{p^2 q})` is periodic. -/
theorem not_isPeriodicAt_zeroDivisorGraph_prime_sq_mul_prime {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) [NeZero (p ^ 2 * q)]
    (u : Ring.nonZeroZeroDivisors (ZMod (p ^ 2 * q))) (τ : ℝ) :
    ¬ (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2 * q))).IsPeriodicAt u τ := by
  intro hper
  let G := SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2 * q))
  have hn9 : 9 < p ^ 2 * q := by
    have := hp.two_le; have := hq.two_le
    rcases (by omega : p = 2 ∨ 3 ≤ p) with rfl | hp3
    · have hq3 : 3 ≤ q := by omega
      nlinarith
    · nlinarith
  have hnp : ¬ (p ^ 2 * q).Prime := by
    intro hpr
    have : p ∣ p ^ 2 * q := ⟨p * q, by ring⟩
    rcases hpr.eq_one_or_self_of_dvd p this with hp1 | hp_eq
    · exact hp.ne_one hp1
    · have := hp.two_le; have := hq.two_le; nlinarith
  have hcardV : 3 ≤ Fintype.card (Ring.nonZeroZeroDivisors (ZMod (p ^ 2 * q))) :=
    three_le_card_nonZeroZeroDivisors_of_nine_lt hn9 hnp
  have hconn := isConnected_zeroDivisorGraph_prime_sq_mul_prime hp hq hpq
  have hsupp_ge2 := two_le_card_eigenvalueSupport_of_connected hconn hcardV u
  obtain ⟨a, Δ, hΔ_case, hquad⟩ := exists_quadratic_of_isPeriodicAt hper hsupp_ge2
  have hΔ_pos : 0 < Δ := by rcases hΔ_case with rfl | ⟨hgt, _⟩ <;> omega
  have hsf : Squarefree Δ := by
    rcases hΔ_case with rfl | ⟨_, hsf⟩
    · exact squarefree_one
    · exact hsf
  have hneg1 : ¬ (upsilonSymQuotMatrix (p ^ 2 * q)).charpoly.IsRoot (-1) :=
    not_isRoot_neg_one_charpoly_upsilonSymQuotMatrix_prime_sq_mul_prime hp hq hpq
  have hzero : ¬ (upsilonSymQuotMatrix (p ^ 2 * q)).charpoly.IsRoot 0 :=
    not_isRoot_zero_charpoly_upsilonSymQuotMatrix (p ^ 2 * q) (by omega)
  let S := Finset.univ.filter (fun z ↦ zdgDivisor (p ^ 2 * q) z = zdgDivisor (p ^ 2 * q) u)
  by_cases hcell1 : S.card = 1
  · have h0_not : (0 : ℝ) ∉ G.eigenvalueSupport u := by
      by_cases hdvd : p ^ 2 * q ∣ (zdgDivisor (p ^ 2 * q) u).1 ^ 2
      · exact (zero_notMem_eigenvalueSupport_of_dvd_sq hdvd hzero rfl).2
      · intro hmem
        have hproj := spectralProj_zero_mulVec_single_of_not_dvd_sq (by omega) hdvd rfl
        rw [hcell1] at hproj
        have hz : G.spectralProj 0 *ᵥ Pi.single u 1 = 0 := by
          ext x
          have hx := congrFun hproj x
          simp only [Pi.zero_apply]
          by_cases hxu : x = u
          · subst hxu
            simp only [Pi.sub_apply, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul,
              zdgCellVec_apply, ↓reduceIte] at hx
            linarith
          · have hne_d : zdgDivisor (p ^ 2 * q) x ≠ zdgDivisor (p ^ 2 * q) u := by
              intro heq
              have hsub : ({x, u} : Finset _) ⊆ S := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
              have hle := Finset.card_le_card hsub
              rw [Finset.card_pair hxu, hcell1] at hle; omega
            simp only [Pi.sub_apply, Pi.single_eq_of_ne hxu, Pi.smul_apply, smul_eq_mul,
              zdgCellVec_apply, hne_d, ↓reduceIte] at hx
            linarith
        exact ((G.mem_eigenvalueSupport_iff u 0).mp hmem) hz
    have hm1_not : (-1 : ℝ) ∉ G.eigenvalueSupport u := by
      by_cases hdvd : p ^ 2 * q ∣ (zdgDivisor (p ^ 2 * q) u).1 ^ 2
      · intro hmem
        have hproj := spectralProj_neg_one_mulVec_single_of_dvd_sq hneg1 hdvd rfl
        rw [hcell1] at hproj
        have hz : G.spectralProj (-1) *ᵥ Pi.single u 1 = 0 := by
          ext x
          have hx := congrFun hproj x
          simp only [Pi.zero_apply]
          by_cases hxu : x = u
          · subst hxu
            simp only [Pi.sub_apply, Pi.single_eq_same, Pi.smul_apply, smul_eq_mul,
              zdgCellVec_apply, ↓reduceIte] at hx
            linarith
          · have hne_d : zdgDivisor (p ^ 2 * q) x ≠ zdgDivisor (p ^ 2 * q) u := by
              intro heq
              have hsub : ({x, u} : Finset _) ⊆ S := by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
              have hle := Finset.card_le_card hsub
              rw [Finset.card_pair hxu, hcell1] at hle; omega
            simp only [Pi.sub_apply, Pi.single_eq_of_ne hxu, Pi.smul_apply, smul_eq_mul,
              zdgCellVec_apply, hne_d, ↓reduceIte] at hx
            linarith
        exact ((G.mem_eigenvalueSupport_iff u (-1)).mp hmem) hz
      · exact (neg_one_notMem_eigenvalueSupport_of_not_dvd_sq hdvd hneg1 rfl).2
    change 2 ≤ (G.eigenvalueSupport u).card at hsupp_ge2
    obtain ⟨lam₁, hlam₁, lam₂, hlam₂, hne12⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (G.eigenvalueSupport u).card)
    obtain ⟨b₁, hb₁⟩ := hquad lam₁ hlam₁
    obtain ⟨b₂, hb₂⟩ := hquad lam₂ hlam₂
    exact not_exists_quadratic_roots_p2qQuotientIntPoly hp hq hpq
      ⟨a, b₁, b₂, Δ, lam₁, lam₂, hΔ_pos, hsf, hne12,
        isRoot_p2qQuotientIntPoly_of_ne_zero_neg_one hp hq hpq hlam₁
          (fun h0 ↦ h0_not (h0 ▸ hlam₁)) (fun hm1 ↦ hm1_not (hm1 ▸ hlam₁)),
        isRoot_p2qQuotientIntPoly_of_ne_zero_neg_one hp hq hpq hlam₂
          (fun h0 ↦ h0_not (h0 ▸ hlam₂)) (fun hm1 ↦ hm1_not (hm1 ▸ hlam₂)),
        hb₁, hb₂⟩
  · have hcell_pos : 1 ≤ S.card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩
    obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
    obtain ⟨v, huv⟩ : ∃ v, AreTwins G u v := by
      by_cases hux₁ : u = x₁
      · subst hux₁
        exact ⟨x₂, hx12, (forall_adj_iff_gcd_eq u x₂).mpr
          (congrArg Subtype.val (Finset.mem_filter.mp hx₂).2.symm)⟩
      · exact ⟨x₁, hux₁, (forall_adj_iff_gcd_eq u x₁).mpr
          (congrArg Subtype.val (Finset.mem_filter.mp hx₁).2.symm)⟩
    set μ := twinEigenvalue G u v
    have hμ_zero_or_m1 : μ = 0 ∨ μ = -1 := by
      by_cases hadj : G.Adj u v
      · exact Or.inr (twinEigenvalue_of_adj G hadj)
      · exact Or.inl (twinEigenvalue_of_not_adj G hadj)
    have hμ_mem : μ ∈ G.eigenvalueSupport u := twinEigenvalue_mem_eigenvalueSupport huv
    change 2 ≤ (G.eigenvalueSupport u).card at hsupp_ge2
    have herase_ge2 : 2 ≤ ((G.eigenvalueSupport u).erase μ).card := by
      by_contra! hlt
      have hcard2 : (G.eigenvalueSupport u).card = 2 := by
        have := Finset.card_erase_of_mem hμ_mem; omega
      have hSymm : Matrix.IsSymm (G.adjMatrix ℝ) := G.isSymm_adjMatrix
      have hA : (G.adjMatrix ℝ).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
      set lmax := Matrix.IsSymm.maxEigenvalue hSymm
      have hlmax_mem : lmax ∈ G.eigenvalueSupport u :=
        maxEigenvalue_mem_eigenvalueSupport_of_connected hconn hA u
      have hlmax_pos : 0 < lmax := by
        obtain ⟨p0⟩ := hconn u v
        cases p0 with
        | nil => exact absurd rfl huv.1
        | @cons _ z0 _ hxz0 _ =>
          have hne0 : u ≠ z0 := hxz0.ne
          let w0 : Ring.nonZeroZeroDivisors (ZMod (p ^ 2 * q)) → ℝ :=
            Pi.single u 1 + Pi.single z0 1
          have hww0 : w0 ⬝ᵥ w0 = 2 := by
            simp only [w0, dotProduct_add, dotProduct_single, Pi.add_apply, Pi.single_eq_same,
              Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne0.symm, mul_one]
            norm_num
          have hwAw0 : w0 ⬝ᵥ (G.adjMatrix ℝ *ᵥ w0) = 2 := by
            change G.Adj u z0 at hxz0
            simp only [w0, add_dotProduct, single_dotProduct, Matrix.mulVec_apply, dotProduct_add,
              dotProduct_single, mul_one]
            simp [hxz0, hxz0.symm]
            norm_num
          have hray := Matrix.IsSymm.dotProduct_mulVec_le_maxEigenvalue_mul hSymm w0
          rw [hww0, hwAw0] at hray
          linarith
      have hne_μ : μ ≠ lmax := by rcases hμ_zero_or_m1 with h0 | hm1 <;> linarith
      have hsupp_eq : G.eigenvalueSupport u = {μ, lmax} := by
        refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by
          rw [Finset.card_pair hne_μ, hcard2])).symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hμ_mem
        · exact hlmax_mem
      have hwalk0 : ∀ y : Ring.nonZeroZeroDivisors (ZMod (p ^ 2 * q)),
          G.spectralProj μ y u + G.spectralProj lmax y u =
            (Pi.single u (1 : ℝ) : Ring.nonZeroZeroDivisors (ZMod (p ^ 2 * q)) → ℝ) y := by
        intro y
        have h0 := G.quantumWalk_apply_eq_sum_eigenvalueSupport 0 u y
        rw [G.quantumWalk_zero, Matrix.one_apply, hsupp_eq, Finset.sum_pair hne_μ] at h0
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul] at h0
        have hre := congrArg Complex.re h0
        split_ifs at hre with huy
        · subst huy; simpa [(G.spectralProj_isSymm μ).apply, (G.spectralProj_isSymm lmax).apply]
            using hre.symm
        · simpa [Ne.symm huy, (G.spectralProj_isSymm μ).apply, (G.spectralProj_isSymm lmax).apply]
            using hre.symm
      have heig_lmax : ∀ y, ∑ x ∈ G.neighborFinset y, G.spectralProj lmax x u =
          lmax * G.spectralProj lmax y u := by
        intro y
        have hsp := congrFun (congrArg (fun M ↦ M *ᵥ Pi.single u 1)
          (G.adjMatrix_mul_spectralProj lmax)) y
        simp only [Matrix.mulVec_single_one, Matrix.col_apply] at hsp
        simpa [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply] using hsp
      have heig_μ : ∀ y, ∑ x ∈ G.neighborFinset y, G.spectralProj μ x u =
          μ * G.spectralProj μ y u := by
        intro y
        have hsp := congrFun (congrArg (fun M ↦ M *ᵥ Pi.single u 1)
          (G.adjMatrix_mul_spectralProj μ)) y
        simp only [Matrix.mulVec_single_one, Matrix.col_apply] at hsp
        simpa [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply] using hsp
      have hrel : ∀ y, y ≠ u → (lmax - μ) * G.spectralProj lmax y u = G.adjMatrix ℝ y u := by
        intro y hyu
        have h1 := heig_μ y
        have h2 := heig_lmax y
        have h3 : ∑ x ∈ G.neighborFinset y, (G.spectralProj μ x u + G.spectralProj lmax x u) =
            ∑ x ∈ G.neighborFinset y, Pi.single u (1 : ℝ) x :=
          Finset.sum_congr rfl fun x _ ↦ hwalk0 x
        rw [Finset.sum_add_distrib, h1, h2, Finset.sum_pi_single'] at h3
        simp only [SimpleGraph.mem_neighborFinset, G.adj_comm] at h3
        have hwy := hwalk0 y
        simp only [Pi.single_eq_of_ne hyu] at hwy
        have hμy : G.spectralProj μ y u = -G.spectralProj lmax y u := by linarith
        rw [hμy] at h3
        simp only [SimpleGraph.adjMatrix_apply, G.adj_comm] at h3 ⊢
        linarith
      have hnonneg : ∀ y, 0 ≤ G.spectralProj lmax y u := by
        intro y
        by_cases hyu : y = u
        · subst hyu
          exact ((G.mem_eigenvalueSupport_iff_spectralProj_diag_pos y lmax).mp hlmax_mem).le
        · have hr := hrel y hyu
          have hpos_diff : 0 < lmax - μ := by rcases hμ_zero_or_m1 with h0 | hm1 <;> linarith
          have hadj_nn : 0 ≤ G.adjMatrix ℝ y u := by
            simp only [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
          nlinarith
      have hex_nonadj : ∃ z, z ≠ u ∧ ¬ G.Adj z u := by
        have hpq_lt : p * q < p ^ 2 * q :=
          Nat.mul_lt_mul_of_pos_right (by rw [sq]; exact lt_mul_of_one_lt_left hp.pos hp.one_lt)
            hq.pos
        have hp_lt : p < p ^ 2 * q :=
          lt_trans (lt_mul_of_one_lt_left hp.pos hq.one_lt) (by rw [mul_comm]; exact hpq_lt)
        have hq_lt : q < p ^ 2 * q :=
          lt_mul_of_one_lt_left hq.pos (Nat.one_lt_pow (by decide) hp.one_lt)
        let vp : Ring.nonZeroZeroDivisors (ZMod (p ^ 2 * q)) :=
          ⟨((p : ℕ) : ZMod (p ^ 2 * q)),
            ZMod.natCast_mem_nonZeroZeroDivisors ⟨p * q, by ring⟩ hp.one_lt hp_lt⟩
        let vq : Ring.nonZeroZeroDivisors (ZMod (p ^ 2 * q)) :=
          ⟨((q : ℕ) : ZMod (p ^ 2 * q)),
            ZMod.natCast_mem_nonZeroZeroDivisors ⟨p ^ 2, by ring⟩ hq.one_lt hq_lt⟩
        have hvp_d : (zdgDivisor (p ^ 2 * q) vp).1 = p := by
          change Nat.gcd vp.1.val (p ^ 2 * q) = p
          dsimp [vp]
          rw [ZMod.val_natCast_of_lt hp_lt, Nat.gcd_eq_left ⟨p * q, by ring⟩]
        have hvq_d : (zdgDivisor (p ^ 2 * q) vq).1 = q := by
          change Nat.gcd vq.1.val (p ^ 2 * q) = q
          dsimp [vq]
          rw [ZMod.val_natCast_of_lt hq_lt, Nat.gcd_eq_left ⟨p ^ 2, by ring⟩]
        have hdu := (zdgDivisor (p ^ 2 * q) u).2
        rw [mem_properDivisorsFinset_prime_sq_mul_prime_iff hp hq hpq] at hdu
        rcases hdu with hu1 | hu2 | hu3 | hu4
        · have hvq_ne : vq ≠ u := fun heq ↦ by
            have h1 := congrArg (fun x ↦ (zdgDivisor (p ^ 2 * q) x).1) heq
            rw [hvq_d, hu1] at h1
            exact hpq h1.symm
          refine ⟨vq, hvq_ne, fun hadj ↦ ?_⟩
          have hdvd : p ^ 2 * q ∣ q * p :=
            (ZMod.zeroDivisorGraph_adj_iff_dvd_mul hvq_d hu1 hvq_ne).mp hadj
          have hle := Nat.le_of_dvd (Nat.mul_pos hq.pos hp.pos) hdvd
          have := hp.two_le; have := hq.two_le; nlinarith
        · have hvp_ne : vp ≠ u := fun heq ↦ by
            have h1 := congrArg (fun x ↦ (zdgDivisor (p ^ 2 * q) x).1) heq
            rw [hvp_d, hu2] at h1
            exact hpq h1
          refine ⟨vp, hvp_ne, fun hadj ↦ ?_⟩
          have hdvd : p ^ 2 * q ∣ p * q :=
            (ZMod.zeroDivisorGraph_adj_iff_dvd_mul hvp_d hu2 hvp_ne).mp hadj
          have hle := Nat.le_of_dvd (Nat.mul_pos hp.pos hq.pos) hdvd
          have := hp.two_le; have := hq.two_le; nlinarith
        · have hvp_ne : vp ≠ u := fun heq ↦ by
            have h1 := congrArg (fun x ↦ (zdgDivisor (p ^ 2 * q) x).1) heq
            rw [hvp_d, hu3, sq] at h1
            nlinarith [hp.two_le]
          refine ⟨vp, hvp_ne, fun hadj ↦ ?_⟩
          have hdvd : p ^ 2 * q ∣ p * p ^ 2 :=
            (ZMod.zeroDivisorGraph_adj_iff_dvd_mul hvp_d hu3 hvp_ne).mp hadj
          have hdvd3 : p ^ 2 * q ∣ p ^ 3 := by
            convert hdvd using 1; ring
          have hq_dvd : q ∣ p ^ 3 := dvd_trans ⟨p ^ 2, by ring⟩ hdvd3
          exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq_dvd)).symm
        · have hvq_ne : vq ≠ u := fun heq ↦ by
            have h1 := congrArg (fun x ↦ (zdgDivisor (p ^ 2 * q) x).1) heq
            rw [hvq_d, hu4] at h1
            nlinarith [hp.two_le, hq.pos]
          refine ⟨vq, hvq_ne, fun hadj ↦ ?_⟩
          have hdvd : p ^ 2 * q ∣ q * (p * q) :=
            (ZMod.zeroDivisorGraph_adj_iff_dvd_mul hvq_d hu4 hvq_ne).mp hadj
          have hp_dvd : p ∣ q ^ 2 := by
            have h1 : p * (p * q) ∣ q * (p * q) := by
              convert hdvd using 1; ring
            have h2 : p ∣ q := (Nat.mul_dvd_mul_iff_right (Nat.mul_pos hp.pos hq.pos)).mp h1
            exact dvd_trans h2 (dvd_pow_self q (by decide))
          exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hp_dvd))
      obtain ⟨z0, hz0u, hnot_adj0⟩ := hex_nonadj
      have hw_z0 : G.spectralProj lmax z0 u = 0 := by
        have hr := hrel z0 hz0u
        simp only [SimpleGraph.adjMatrix_apply, ite_eq_right hnot_adj0] at hr
        have hpos_diff : 0 < lmax - μ := by rcases hμ_zero_or_m1 with h0 | hm1 <;> linarith
        exact (mul_eq_zero.mp hr).resolve_left hpos_diff.ne'
      have hwalk_zero : ∀ a b, G.Walk a b → G.spectralProj lmax a u = 0 →
          G.spectralProj lmax b u = 0 := by
        intro a b pwalk ha0
        induction pwalk with
        | nil => exact ha0
        | @cons a' b' c' hab _ ih =>
          apply ih
          have hsum0 : ∑ x ∈ G.neighborFinset a', G.spectralProj lmax x u = 0 := by
            rw [heig_lmax a', ha0, mul_zero]
          exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hnonneg x).mp hsum0 b'
            ((SimpleGraph.mem_neighborFinset G a' b').mpr hab)
      obtain ⟨pwalk⟩ := hconn z0 u
      have hwu0 := hwalk_zero z0 u pwalk hw_z0
      exact ((G.mem_eigenvalueSupport_iff_spectralProj_diag_pos u lmax).mp hlmax_mem).ne' hwu0
    obtain ⟨lam₁, hlam₁, lam₂, hlam₂, hne12⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < ((G.eigenvalueSupport u).erase μ).card)
    rw [Finset.mem_erase] at hlam₁ hlam₂
    have hne_zero_m1 : ∀ θ ∈ G.eigenvalueSupport u, θ ≠ μ → θ ≠ 0 ∧ θ ≠ -1 := by
      intro θ hθ hne_tw
      by_cases hdvd : p ^ 2 * q ∣ (zdgDivisor (p ^ 2 * q) u).1 ^ 2
      · have hadj : G.Adj u v :=
          (ZMod.zeroDivisorGraph_adj_iff_dvd_mul
            (d := (zdgDivisor (p ^ 2 * q) u).1) (d' := (zdgDivisor (p ^ 2 * q) u).1)
            (rfl : u ∈ ZMod.zeroDivisorStratum (p ^ 2 * q) (zdgDivisor (p ^ 2 * q) u).1)
            ((forall_adj_iff_gcd_eq u v).mp huv.2).symm huv.1).mpr
            (by rw [← sq]; exact hdvd)
        have hμ_eq : μ = -1 := twinEigenvalue_of_adj G hadj
        exact ⟨fun h0 ↦ (zero_notMem_eigenvalueSupport_of_dvd_sq hdvd hzero rfl).2 (h0 ▸ hθ),
          hμ_eq ▸ hne_tw⟩
      · have hnot_adj : ¬ G.Adj u v := by
          intro hadj
          apply hdvd
          rw [sq (zdgDivisor (p ^ 2 * q) u).1]
          exact (ZMod.zeroDivisorGraph_adj_iff_dvd_mul
            (d := (zdgDivisor (p ^ 2 * q) u).1) (d' := (zdgDivisor (p ^ 2 * q) u).1)
            (rfl : u ∈ ZMod.zeroDivisorStratum (p ^ 2 * q) (zdgDivisor (p ^ 2 * q) u).1)
            ((forall_adj_iff_gcd_eq u v).mp huv.2).symm huv.1).mp hadj
        have hμ_eq : μ = 0 := twinEigenvalue_of_not_adj G hnot_adj
        exact ⟨hμ_eq ▸ hne_tw,
          fun hm1 ↦ (neg_one_notMem_eigenvalueSupport_of_not_dvd_sq hdvd hneg1 rfl).2
            (hm1 ▸ hθ)⟩
    obtain ⟨b₁, hb₁⟩ := hquad lam₁ hlam₁.2
    obtain ⟨b₂, hb₂⟩ := hquad lam₂ hlam₂.2
    exact not_exists_quadratic_roots_p2qQuotientIntPoly hp hq hpq
      ⟨a, b₁, b₂, Δ, lam₁, lam₂, hΔ_pos, hsf, hne12,
        isRoot_p2qQuotientIntPoly_of_ne_zero_neg_one hp hq hpq hlam₁.2
          (hne_zero_m1 lam₁ hlam₁.2 hlam₁.1).1 (hne_zero_m1 lam₁ hlam₁.2 hlam₁.1).2,
        isRoot_p2qQuotientIntPoly_of_ne_zero_neg_one hp hq hpq hlam₂.2
          (hne_zero_m1 lam₂ hlam₂.2 hlam₂.1).1 (hne_zero_m1 lam₂ hlam₂.2 hlam₂.1).2,
        hb₁, hb₂⟩

/-- **Theorem 5.20 (`\label{no-fr-p2q}`, proper fractional revival exclusion)**: for distinct primes
`p` and `q`, `Γ(ℤ_{p^2 q})` admits no proper fractional revival between any two vertices. -/
theorem not_hasProperFractionalRevival_zeroDivisorGraph_prime_sq_mul_prime {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) [NeZero (p ^ 2 * q)]
    (u v : Ring.nonZeroZeroDivisors (ZMod (p ^ 2 * q))) :
    ¬ HasProperFractionalRevival (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2 * q))) u v := by
  intro hfr
  let G := SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2 * q))
  have hn9 : 9 < p ^ 2 * q := by
    have := hp.two_le; have := hq.two_le
    rcases (by omega : p = 2 ∨ 3 ≤ p) with rfl | hp3
    · have hq3 : 3 ≤ q := by omega
      nlinarith
    · nlinarith
  have hnp : ¬ (p ^ 2 * q).Prime := by
    intro hpr
    have : p ∣ p ^ 2 * q := ⟨p * q, by ring⟩
    rcases hpr.eq_one_or_self_of_dvd p this with hp1 | hp_eq
    · exact hp.ne_one hp1
    · have := hp.two_le; have := hq.two_le; nlinarith
  have hcardV : 3 ≤ Fintype.card (Ring.nonZeroZeroDivisors (ZMod (p ^ 2 * q))) :=
    three_le_card_nonZeroZeroDivisors_of_nine_lt hn9 hnp
  have hconn := isConnected_zeroDivisorGraph_prime_sq_mul_prime hp hq hpq
  have hneg1 : ¬ (upsilonSymQuotMatrix (p ^ 2 * q)).charpoly.IsRoot (-1) :=
    not_isRoot_neg_one_charpoly_upsilonSymQuotMatrix_prime_sq_mul_prime hp hq hpq
  have hzero : ¬ (upsilonSymQuotMatrix (p ^ 2 * q)).charpoly.IsRoot 0 :=
    not_isRoot_zero_charpoly_upsilonSymQuotMatrix (p ^ 2 * q) (by omega)
  have hsame : zdgDivisor (p ^ 2 * q) u = zdgDivisor (p ^ 2 * q) v := by
    by_contra hdiff
    have hex_ge2 :
        2 ≤ (Finset.univ.filter
          (fun z ↦ zdgDivisor (p ^ 2 * q) z = zdgDivisor (p ^ 2 * q) u)).card ∨
        2 ≤ (Finset.univ.filter
          (fun z ↦ zdgDivisor (p ^ 2 * q) z = zdgDivisor (p ^ 2 * q) v)).card := by
      rw [card_filter_zdgDivisor_eq, card_filter_zdgDivisor_eq]
      have hdu := (zdgDivisor (p ^ 2 * q) u).2
      have hdv := (zdgDivisor (p ^ 2 * q) v).2
      rw [mem_properDivisorsFinset_prime_sq_mul_prime_iff hp hq hpq] at hdu hdv
      have hp_ge2 := hp.two_le; have hq_ge2 := hq.two_le
      have hp_phi : 2 ≤ p * (p - 1) := by
        have : 1 ≤ p - 1 := by omega
        nlinarith
      have hpq_phi : 2 ≤ (p - 1) * (q - 1) := by
        rcases (by omega : p = 2 ∨ 3 ≤ p) with rfl | hp3
        · have : 1 ≤ 2 - 1 := by decide
          have : 2 ≤ q - 1 := by omega
          nlinarith
        · have : 2 ≤ p - 1 := by omega
          have : 1 ≤ q - 1 := by omega
          nlinarith
      have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
      rcases hdu with hu1 | hu2 | hu3 | hu4 <;> rcases hdv with hv1 | hv2 | hv3 | hv4
      · exact absurd (Subtype.ext (hu1.trans hv1.symm)) hdiff
      · left; rw [hu1, show p ^ 2 * q / p = p * q by
          rw [sq, mul_assoc, Nat.mul_div_cancel_left _ hp.pos], Nat.totient_mul hcop_pq,
          Nat.totient_prime hp, Nat.totient_prime hq]; exact hpq_phi
      · left; rw [hu1, show p ^ 2 * q / p = p * q by
          rw [sq, mul_assoc, Nat.mul_div_cancel_left _ hp.pos], Nat.totient_mul hcop_pq,
          Nat.totient_prime hp, Nat.totient_prime hq]; exact hpq_phi
      · left; rw [hu1, show p ^ 2 * q / p = p * q by
          rw [sq, mul_assoc, Nat.mul_div_cancel_left _ hp.pos], Nat.totient_mul hcop_pq,
          Nat.totient_prime hp, Nat.totient_prime hq]; exact hpq_phi
      · right; rw [hv1, show p ^ 2 * q / p = p * q by
          rw [sq, mul_assoc, Nat.mul_div_cancel_left _ hp.pos], Nat.totient_mul hcop_pq,
          Nat.totient_prime hp, Nat.totient_prime hq]; exact hpq_phi
      · exact absurd (Subtype.ext (hu2.trans hv2.symm)) hdiff
      · left; rw [hu2, Nat.mul_div_cancel _ hq.pos, Nat.totient_prime_pow hp (by decide),
          show 2 - 1 = 1 from rfl, pow_one]; exact hp_phi
      · left; rw [hu2, Nat.mul_div_cancel _ hq.pos, Nat.totient_prime_pow hp (by decide),
          show 2 - 1 = 1 from rfl, pow_one]; exact hp_phi
      · right; rw [hv1, show p ^ 2 * q / p = p * q by
          rw [sq, mul_assoc, Nat.mul_div_cancel_left _ hp.pos], Nat.totient_mul hcop_pq,
          Nat.totient_prime hp, Nat.totient_prime hq]; exact hpq_phi
      · right; rw [hv2, Nat.mul_div_cancel _ hq.pos, Nat.totient_prime_pow hp (by decide),
          show 2 - 1 = 1 from rfl, pow_one]; exact hp_phi
      · exact absurd (Subtype.ext (hu3.trans hv3.symm)) hdiff
      · rw [hu3, hv4, Nat.mul_div_cancel_left q (pow_pos hp.pos 2), Nat.totient_prime hq,
          show p ^ 2 * q / (p * q) = p by
            rw [sq, show p * p * q = (p * q) * p by ring,
              Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hq.pos)], Nat.totient_prime hp]
        omega
      · right; rw [hv1, show p ^ 2 * q / p = p * q by
          rw [sq, mul_assoc, Nat.mul_div_cancel_left _ hp.pos], Nat.totient_mul hcop_pq,
          Nat.totient_prime hp, Nat.totient_prime hq]; exact hpq_phi
      · right; rw [hv2, Nat.mul_div_cancel _ hq.pos, Nat.totient_prime_pow hp (by decide),
          show 2 - 1 = 1 from rfl, pow_one]; exact hp_phi
      · rw [hu4, hv3, Nat.mul_div_cancel_left q (pow_pos hp.pos 2), Nat.totient_prime hq,
          show p ^ 2 * q / (p * q) = p by
            rw [sq, show p * p * q = (p * q) * p by ring,
              Nat.mul_div_cancel_left _ (Nat.mul_pos hp.pos hq.pos)], Nat.totient_prime hp]
        omega
      · exact absurd (Subtype.ext (hu4.trans hv4.symm)) hdiff
    have hex_twin_elim : ∀ a b : Ring.nonZeroZeroDivisors (ZMod (p ^ 2 * q)),
        zdgDivisor (p ^ 2 * q) a ≠ zdgDivisor (p ^ 2 * q) b →
        2 ≤ (Finset.univ.filter
          (fun z ↦ zdgDivisor (p ^ 2 * q) z = zdgDivisor (p ^ 2 * q) a)).card →
        HasProperFractionalRevival G a b → False := by
      intro a b hab_d ha_ge2 hab_fr
      let Sa := Finset.univ.filter (fun z ↦ zdgDivisor (p ^ 2 * q) z = zdgDivisor (p ^ 2 * q) a)
      change 2 ≤ Sa.card at ha_ge2
      obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < Sa.card)
      obtain ⟨w, haw⟩ : ∃ w, AreTwins G a w := by
        by_cases hax₁ : a = x₁
        · subst hax₁
          exact ⟨x₂, hx12, (forall_adj_iff_gcd_eq a x₂).mpr
            (congrArg Subtype.val (Finset.mem_filter.mp hx₂).2.symm)⟩
        · exact ⟨x₁, hax₁, (forall_adj_iff_gcd_eq a x₁).mpr
            (congrArg Subtype.val (Finset.mem_filter.mp hx₁).2.symm)⟩
      have hb_not : b ∉ ({a, w} : Set (Ring.nonZeroZeroDivisors (ZMod (p ^ 2 * q)))) := by
        rintro (rfl | rfl)
        · exact hab_d rfl
        · apply hab_d
          ext
          change Nat.gcd a.1.val (p ^ 2 * q) = Nat.gcd b.1.val (p ^ 2 * q)
          exact (forall_adj_iff_gcd_eq a b).mp haw.2
      exact not_hasProperFractionalRevival_of_areTwins_notMem haw hb_not hab_fr
    rcases hex_ge2 with hu_ge2 | hv_ge2
    · exact False.elim (hex_twin_elim u v hdiff hu_ge2 hfr)
    · exact False.elim (hex_twin_elim v u (Ne.symm hdiff) hv_ge2 hfr.symm)
  have huv : AreTwins G u v :=
    ⟨hfr.ne, (forall_adj_iff_gcd_eq u v).mpr (congrArg Subtype.val hsame)⟩
  have hsc := areStronglyCospectral_of_areTwins_of_hasProperFractionalRevival huv hfr
  have hplus_ge2 := two_le_card_strongCospectralPlusSupport hconn hcardV huv hsc
  change 2 ≤ (strongCospectralPlusSupport G u v).card at hplus_ge2
  have ⟨μ₀, hμ₀⟩ : ∃ μ₀ : ℤ, twinEigenvalue G u v = (μ₀ : ℝ) := by
    rw [twinEigenvalue_def]; split_ifs
    · exact ⟨-1, by simp⟩
    · exact ⟨0, by simp⟩
  obtain ⟨_, hcases⟩ := (hasProperFractionalRevival_iff_of_areTwins hconn hcardV huv).mp hfr
  obtain ⟨a, Δ, hΔ_pos, hsf, hquad⟩ :
      ∃ (a : ℤ) (Δ : ℕ), 0 < Δ ∧ Squarefree Δ ∧
        ∀ θ ∈ strongCospectralPlusSupport G u v,
          ∃ b : ℤ, θ = ((a : ℝ) + (b : ℝ) * Real.sqrt Δ) / 2 := by
    rcases hcases with ⟨Δ, hΔ_case, hquad1, _⟩ | ⟨a, Δ, hgt, hsf, _, hquad2⟩
    · refine ⟨2 * μ₀, Δ, ?_, ?_, fun θ hθ ↦ ?_⟩
      · rcases hΔ_case with rfl | ⟨hgt, _⟩ <;> omega
      · rcases hΔ_case with rfl | ⟨_, hsf⟩
        · exact squarefree_one
        · exact hsf
      · obtain ⟨b, _, hb⟩ := hquad1 θ hθ
        refine ⟨b, ?_⟩
        rw [hb, hμ₀]
        push_cast
        ring
    · exact ⟨a, Δ, by omega, hsf, hquad2⟩
  obtain ⟨lam₁, hlam₁, lam₂, hlam₂, hne12⟩ :=
    Finset.one_lt_card.mp (by omega : 1 < (strongCospectralPlusSupport G u v).card)
  have hne_zero_m1 : ∀ θ ∈ strongCospectralPlusSupport G u v, θ ≠ 0 ∧ θ ≠ -1 := by
    intro θ hθ
    have hθ_er := hθ
    rw [strongCospectralPlusSupport_eq_erase_of_areTwins huv, Finset.mem_erase] at hθ_er
    have hne_tw := hθ_er.1
    have hsupp := hθ_er.2
    by_cases hdvd : p ^ 2 * q ∣ (zdgDivisor (p ^ 2 * q) u).1 ^ 2
    · have hadj : G.Adj u v :=
        (ZMod.zeroDivisorGraph_adj_iff_dvd_mul
          (d := (zdgDivisor (p ^ 2 * q) u).1) (d' := (zdgDivisor (p ^ 2 * q) u).1)
          (rfl : u ∈ ZMod.zeroDivisorStratum (p ^ 2 * q) (zdgDivisor (p ^ 2 * q) u).1)
          ((forall_adj_iff_gcd_eq u v).mp huv.2).symm huv.1).mpr
          (by rw [← sq]; exact hdvd)
      rw [twinEigenvalue_of_adj G hadj] at hne_tw
      exact ⟨fun h0 ↦ (zero_notMem_eigenvalueSupport_of_dvd_sq hdvd hzero rfl).2 (h0 ▸ hsupp),
        hne_tw⟩
    · have hnot_adj : ¬ G.Adj u v := by
        intro hadj
        apply hdvd
        rw [sq (zdgDivisor (p ^ 2 * q) u).1]
        exact (ZMod.zeroDivisorGraph_adj_iff_dvd_mul
          (d := (zdgDivisor (p ^ 2 * q) u).1) (d' := (zdgDivisor (p ^ 2 * q) u).1)
          (rfl : u ∈ ZMod.zeroDivisorStratum (p ^ 2 * q) (zdgDivisor (p ^ 2 * q) u).1)
          ((forall_adj_iff_gcd_eq u v).mp huv.2).symm huv.1).mp hadj
      rw [twinEigenvalue_of_not_adj G hnot_adj] at hne_tw
      exact ⟨hne_tw,
        fun hm1 ↦ (neg_one_notMem_eigenvalueSupport_of_not_dvd_sq hdvd hneg1 rfl).2
          (hm1 ▸ hsupp)⟩
  obtain ⟨b₁, hb₁⟩ := hquad lam₁ hlam₁
  obtain ⟨b₂, hb₂⟩ := hquad lam₂ hlam₂
  exact not_exists_quadratic_roots_p2qQuotientIntPoly hp hq hpq
    ⟨a, b₁, b₂, Δ, lam₁, lam₂, hΔ_pos, hsf, hne12,
      isRoot_p2qQuotientIntPoly_of_ne_zero_neg_one hp hq hpq
        (mem_eigenvalueSupport_of_mem_plus huv hlam₁)
        (hne_zero_m1 lam₁ hlam₁).1 (hne_zero_m1 lam₁ hlam₁).2,
      isRoot_p2qQuotientIntPoly_of_ne_zero_neg_one hp hq hpq
        (mem_eigenvalueSupport_of_mem_plus huv hlam₂)
        (hne_zero_m1 lam₂ hlam₂).1 (hne_zero_m1 lam₂ hlam₂).2,
      hb₁, hb₂⟩

/-- **Theorem 5.20 (`\label{no-fr-p2q}`)**: let `p` and `q` be distinct primes. Then the
zero-divisor graph `Γ(ℤ_{p^2 q})` does not admit fractional revival between any pair of distinct
vertices. -/
theorem not_hasFractionalRevival_zeroDivisorGraph_prime_sq_mul_prime {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) [NeZero (p ^ 2 * q)]
    (u v : Ring.nonZeroZeroDivisors (ZMod (p ^ 2 * q))) :
    ¬ HasFractionalRevival (SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2 * q))) u v := by
  rintro ⟨τ, α, β, hfr⟩
  by_cases hβ : β = 0
  · subst hβ
    have hper := ((hasFractionalRevivalAt_zero_right_iff
      (G := SimpleGraph.zeroDivisorGraph (ZMod (p ^ 2 * q)))).mp hfr).2.2
    exact not_isPeriodicAt_zeroDivisorGraph_prime_sq_mul_prime hp hq hpq u τ hper
  · exact not_hasProperFractionalRevival_zeroDivisorGraph_prime_sq_mul_prime hp hq hpq u v
      ⟨α, β, τ, hfr, hβ⟩

/-- **Theorem 5.18 (`\label{fr-bipartite}`, periodicity)**: suppose `Γ(ℤ_n)` is bipartite (`n > 4`
composite). Then `Γ(ℤ_n)` is periodic if and only if `n ≠ 4q` for an odd prime `q`. -/
theorem isPeriodicGraph_zeroDivisorGraph_of_isBipartite_iff {n : ℕ}
    (hn4 : 4 < n) (hnp : ¬ n.Prime) [NeZero n]
    (hbip : (SimpleGraph.zeroDivisorGraph (ZMod n)).IsBipartite) :
    (SimpleGraph.zeroDivisorGraph (ZMod n)).IsPeriodicGraph ↔
      ¬ ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ n = 4 * q := by
  rw [isBipartite_zeroDivisorGraph_iff hn4 hnp] at hbip
  constructor
  · rintro hper ⟨q, hq, hq2, rfl⟩
    let u₀ : Ring.nonZeroZeroDivisors (ZMod (4 * q)) :=
      ⟨(q : ZMod (4 * q)), ZMod.natCast_mem_nonZeroZeroDivisors
        (dvd_mul_left q 4) hq.one_lt (lt_mul_of_one_lt_left hq.pos (by decide))⟩
    rw [SimpleGraph.isPeriodicGraph_def] at hper
    obtain ⟨τ, hper_u⟩ := hper
    exact not_isPeriodicAt_zeroDivisorGraph_prime_sq_mul_prime Nat.prime_two hq hq2.symm u₀ τ
      (hper_u u₀)
  · intro hnot4q
    rcases hbip with rfl | rfl | ⟨p, q, hp, hq, hpq, rfl⟩ | h4q
    · have hper3 : (SimpleGraph.pathGraph 3).IsPeriodicGraph := by
        refine isPeriodicGraph_of_quadratic_spectrum
          ⟨0, 2, by decide, Nat.prime_two.squarefree, fun θ hθ ↦ ?_⟩
        rw [SimpleGraph.spectrumMultiset_def] at hθ
        have hcp3 : ((SimpleGraph.pathGraph 3).adjMatrix ℝ).charpoly =
            Polynomial.X * (Polynomial.X - Polynomial.C (Real.sqrt 2)) *
              (Polynomial.X - Polynomial.C (-Real.sqrt 2)) := by
          rw [Matrix.charpoly, Matrix.det_fin_three]
          simp [SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj, Polynomial.C_neg]
          have hsqrtC : Polynomial.C (Real.sqrt 2) ^ 2 = 2 := by
            rw [← Polynomial.C_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), map_ofNat]
          linear_combination Polynomial.X * hsqrtC
        have hne1 : Polynomial.X * (Polynomial.X - Polynomial.C (Real.sqrt 2)) ≠ 0 :=
          mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_sub_C_ne_zero _)
        have hne2 : Polynomial.X * (Polynomial.X - Polynomial.C (Real.sqrt 2)) *
            (Polynomial.X - Polynomial.C (-Real.sqrt 2)) ≠ 0 :=
          mul_ne_zero hne1 (Polynomial.X_sub_C_ne_zero _)
        rw [hcp3, Polynomial.roots_mul hne2, Polynomial.roots_mul hne1,
          Polynomial.roots_X, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C] at hθ
        simp only [Multiset.mem_add, Multiset.mem_singleton] at hθ
        rcases hθ with (rfl | rfl) | rfl
        · exact ⟨0, fun _ ↦ Even.zero, by simp⟩
        · exact ⟨2, fun _ ↦ ⟨1, by ring⟩, by push_cast; ring⟩
        · exact ⟨-2, fun _ ↦ ⟨-1, by ring⟩, by push_cast; ring⟩
      rw [SimpleGraph.isPeriodicGraph_def] at hper3 ⊢
      obtain ⟨τ, hτ⟩ := hper3
      exact ⟨τ, fun u ↦ (zeroDivisorGraphEightIsoPathGraphThree.isPeriodicAt_iff u τ).mp (hτ _)⟩
    · exact isPeriodicGraph_zeroDivisorGraph_prime_sq Nat.prime_three
    · exact isPeriodicGraph_zeroDivisorGraph_prime_mul_prime hp hq hpq
    · exact absurd h4q hnot4q

/-- **Theorem 5.18 (`\label{fr-bipartite}`, proper fractional revival)**: suppose `Γ(ℤ_n)` is
bipartite (`n > 4` composite). Then `Γ(ℤ_n)` exhibits proper fractional revival between some pair
of vertices if and only if `n ∈ {8, 9, 3q}` (`q ≠ 3` prime). -/
theorem exists_hasProperFractionalRevival_zeroDivisorGraph_of_isBipartite_iff {n : ℕ}
    (hn4 : 4 < n) (hnp : ¬ n.Prime) [NeZero n]
    (hbip : (SimpleGraph.zeroDivisorGraph (ZMod n)).IsBipartite) :
    (∃ u v : Ring.nonZeroZeroDivisors (ZMod n),
      HasProperFractionalRevival (SimpleGraph.zeroDivisorGraph (ZMod n)) u v) ↔
      n = 8 ∨ n = 9 ∨ ∃ q : ℕ, q.Prime ∧ q ≠ 3 ∧ n = 3 * q := by
  rw [isBipartite_zeroDivisorGraph_iff hn4 hnp] at hbip
  constructor
  · rintro ⟨u, v, hfr⟩
    rcases hbip with rfl | rfl | ⟨p, q, hp, hq, hpq, rfl⟩ | ⟨q, hq, hq2, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · have hp3q3 :=
        (exists_hasProperFractionalRevival_zeroDivisorGraph_prime_mul_prime_iff hp hq hpq).mp
          ⟨u, v, hfr⟩
      rcases hp3q3 with rfl | rfl
      · exact Or.inr (Or.inr ⟨q, hq, hpq.symm, rfl⟩)
      · exact Or.inr (Or.inr ⟨p, hp, hpq, mul_comm p 3⟩)
    · exact False.elim (not_hasProperFractionalRevival_zeroDivisorGraph_prime_sq_mul_prime
        Nat.prime_two hq hq2.symm u v hfr)
  · rintro (rfl | rfl | ⟨q, hq, hq3, rfl⟩)
    · exact ⟨_, _, _, _, _, hasProperFractionalRevivalAt_of_hasPerfectStateTransferAt
        hasPerfectStateTransferAt_zeroDivisorGraph_eight⟩
    · exact ⟨_, _, _, _, _, hasProperFractionalRevivalAt_of_hasPerfectStateTransferAt
        hasPerfectStateTransferAt_zeroDivisorGraph_nine⟩
    · exact (exists_hasProperFractionalRevival_zeroDivisorGraph_prime_mul_prime_iff
        Nat.prime_three hq hq3.symm).mpr (Or.inl rfl)

end PrimeSqMulPrimeAndBipartiteFR

end Papers.arxiv_2605_00518
